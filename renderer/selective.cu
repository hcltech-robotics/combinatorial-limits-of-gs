#include "static.cuh"
#include "guard.cuh"
#include "phi8.cuh"

#define ALL 0xffffffffu
__device__ __forceinline__ float scan(float v, int l) {
#pragma unroll
    for (int a = 1; a < 32; a <<= 1) {
        float b = __shfl_up_sync(ALL, v, a);
        if (l >= a)
            v += b;
    }
    return v;
}
__device__ __forceinline__ float sum32(float v) {
#pragma unroll
    for (int a = 16; a > 0; a >>= 1)
        v += __shfl_xor_sync(ALL, v, a);
    return v;
}
// The second moment and the first moment use the same colour and optical mass.
struct Series {
    float m, inv, t, x, y, z, alpha, delta;
};
struct Pt {
    float z, a;
    Vec c, u;
};
struct Cell {
    Vec c, q;
};
__device__ __forceinline__ Vec sq(Vec v) { return {v.x * v.x, v.y * v.y, v.z * v.z}; }
__device__ __forceinline__ Vec root(Vec v) {
    return {sqrtf(fmaxf(v.x, 0)), sqrtf(fmaxf(v.y, 0)), sqrtf(fmaxf(v.z, 0))};
}
__device__ __forceinline__ Vec total(Vec v) { return {sum32(v.x), sum32(v.y), sum32(v.z)}; }
__device__ __forceinline__ float sorted(float x, int l) {
#pragma unroll
    for (int b = 2; b <= 32; b <<= 1) {
#pragma unroll
        for (int step = b >> 1; step; step >>= 1) {
            float y = __shfl_xor_sync(ALL, x, step);
            x = ((l & b) != 0) ^ ((l & step) != 0) ? fmaxf(x, y) : fminf(x, y);
        }
    }
    return x;
}
__device__ __forceinline__ Pt evaluate(float z, const Series *s, int n) {
    Pt p = {};
    p.z = z;
#pragma unroll 4
    for (int j = 0; j < n; j++) {
        auto u = s[j];
        float d = fmaf(z - u.m, u.inv, u.delta);
        float F = tail8(d);
        Vec dot = {u.x, u.y, u.z};
        p.a += u.t * F;
        p.c = p.c + dot * (F * u.t);
        p.u = p.u + sq(dot) * (F * u.t);
    }
    return p;
}

__device__ __forceinline__ Vec variance_charge(Vec delta, Vec square, float d, float pad,
                                               float du) {
    float r = __fdividef(1, fmaxf(1e-16f, d));
    Vec h = delta * r;
    h = {__saturatef(h.x), __saturatef(h.y), __saturatef(h.z)};
    float maxvar = .25001f * du;
#define UPPER(j)                                                                                   \
    fminf(maxvar, fmaxf(0.f, (square.j + h.j * (h.j * d - 2.f * delta.j)) +                        \
                                 (1.f + h.j) * (1.f + h.j) * pad))
    return {UPPER(x), UPPER(y), UPPER(z)};
#undef UPPER
}
__device__ __forceinline__ Cell cell(Pt left, Pt right, guard::Pad pad) {
    float d = fmaxf(0, right.a - left.a), T = guard::decay(left.a);
    float f = guard::mean_decay(d);
    Vec delta = right.c - left.c;
    float err = pad.at(left.a) + pad.at(right.a) + 1e-6f * (left.a + right.a) + 2e-8f;
    float du = d + err;
    Vec V = variance_charge(delta, right.u - left.u, d, err, du);
    float k2 = du < 2.f ? __fdividef(du * du * du * guard::decay(du), 12.f - .8f * du * du) : .5f;
    Vec charge = root(V) * (guard::decay(left.a - pad.at(left.a)) * sqrtf(k2) * 1.0001f);
    if (right.a < left.a)
        charge = {1, 1, 1};
    return {delta * (T * f), charge};
}
__device__ __forceinline__ Pt prev(Pt a) {
    Pt b;
#pragma unroll
    for (int j = 0; j < 8; j++)
        ((float *)&b)[j] = __shfl_up_sync(ALL, ((float *)&a)[j], 1);
    return b;
}
// Split 32 cells, retire the 32 smaller child errors. Each lane keeps one cell.
__device__ __forceinline__ int choose(float a, float b, int lane) {
    unsigned x = (__float_as_uint(a) & ~63u) | unsigned(lane);
    unsigned y = (__float_as_uint(b) & ~63u) | unsigned(lane + 32);
// Sort two sets of 32 keys into opposite directions.
#pragma unroll
    for (int d = 2; d <= 32; d *= 2) {
#pragma unroll
        for (int k = d / 2; k; k /= 2) {
            unsigned u = __shfl_xor_sync(ALL, x, k), v = __shfl_xor_sync(ALL, y, k);
            bool hi = ((lane & d) != 0) ^ ((lane & k) != 0);
            x = hi ? max(x, u) : min(x, u);
            y = (hi ^ (d == 32)) ? max(y, v) : min(y, v);
        }
    }
    return int(max(x, y) & 63u);
}
__device__ __forceinline__ Pt fetch(Pt a, int id) {
    Pt b;
#pragma unroll
    for (int j = 0; j < 8; j++)
        ((float *)&b)[j] = __shfl_sync(ALL, ((float *)&a)[j], id & 31);
    return b;
}

__device__ __forceinline__ float packed_score(float priority, int i) {
    unsigned k = __float_as_uint(priority);
    return __uint_as_float(((k ^ (int(k) < 0 ? 0xffffffffu : 0x80000000u)) & ~1023u) | (1023 - i));
}
template <int U>
__device__ __forceinline__ Vec compose(const Series *layers, const float *keys, int l, int n) {
    Vec v = {};
    for (int b = l; b < n; b += 32 * U) {
        float order[U] = {}, depth[U] = {};
#pragma unroll
        for (int u = 0; u < U; u++)
            order[u] = (b + 32 * u < n) ? keys[b + 32 * u] : 0;
#pragma unroll 4
        for (int j = 0; j < n; j++) {
            float t = layers[j].t, s = keys[j];
#pragma unroll
            for (int u = 0; u < U; u++)
                depth[u] += (__float_as_uint(s) > __float_as_uint(order[u])) ? t : 0;
        }
#pragma unroll
        for (int u = 0; u < U; u++)
            if (b + 32 * u < n) {
                auto i = layers[b + 32 * u];
                v = v + Vec{i.x, i.y, i.z} * (i.alpha * __expf(-depth[u]));
            }
    }
    return total(v);
}

// Project on every nonempty face of the active simplex, in parallel.
__device__ __forceinline__ void small_project(State &s, Vec goal, int count, int l) {
    int mask = l + 1;
    float error = 1e20f;
    float4 weights = {};
    if (mask < (1 << count)) {
        int n = __popc(mask);
        int i = __ffs(mask) - 1;
        mask &= mask - 1;
        int j = mask ? __ffs(mask) - 1 : i;
        mask &= mask - 1;
        int k = mask ? __ffs(mask) - 1 : i;
        mask &= mask - 1;
        int h = mask ? __ffs(mask) - 1 : i;
        D a = wide(s.color[i]) - wide(goal), b = wide(s.color[j]) - wide(s.color[i]);
        D c = wide(s.color[k]) - wide(s.color[i]), d = wide(s.color[h]) - wide(s.color[i]);
        double x = 0, y = 0, z = 0;
        if (n == 2) {
            double denom = b.dot(b);
            x = -a.dot(b) / denom;
        } else if (n == 3) {
            D norm = b.cross(c);
            double sq = norm.dot(norm);
            x = -a.cross(c).dot(norm) / sq;
            y = -b.cross(a).dot(norm) / sq;
        } else if (n == 4) {
            double det = b.dot(c.cross(d));
            x = -a.dot(c.cross(d)) / det;
            y = -b.dot(a.cross(d)) / det;
            z = -b.dot(c.cross(a)) / det;
        }
        double w = 1 - x - y - z;
        if (w >= 0 && x >= 0 && y >= 0 && z >= 0) {
            D r = a + b * x + c * y + d * z;
            error = float(r.dot(r));
#define VALUE(I)                                                                                   \
    (i == (I) ? float(w) : j == (I) ? float(x) : k == (I) ? float(y) : h == (I) ? float(z) : 0.f)
            weights = {VALUE(0), VALUE(1), VALUE(2), VALUE(3)};
#undef VALUE
        }
    }
    unsigned best = __reduce_min_sync(ALL, __float_as_uint(error));
    int winner = __ffs(__ballot_sync(ALL, __float_as_uint(error) == best)) - 1;
    weights.x = __shfl_sync(ALL, weights.x, winner);
    weights.y = __shfl_sync(ALL, weights.y, winner);
    weights.z = __shfl_sync(ALL, weights.z, winner);
    weights.w = __shfl_sync(ALL, weights.w, winner);
    if (l == 0) {
        int size = 0;
        Vec out = {};
#pragma unroll
        for (int i = 0; i < 4; i++) {
            float w = i == 0 ? weights.x : i == 1 ? weights.y : i == 2 ? weights.z : weights.w;
            if (w > 0) {
                s.color[size] = s.color[i];
                s.dir[size] = s.dir[i];
                s.weights[size] = w;
                out = out + s.color[size] * w;
                size++;
            }
        }
        s.size = size;
        s.result = out;
        s.residual = goal - out;
        s.done = (size == 4 || s.residual.norm() < 2e-6f);
    }
}

template <int G, int U>
__device__ __forceinline__ void blend(int p, int l, int w, int n, Series *a, float *s, Vec goal,
                                      Vec base, Vec suffix, float Q, Vec *frame, int *mark,
                                      float *journal, float gate, float stop, int limit) {
    float budget = .00970f - Q, first = fminf(budget, gate);
    if ((base - goal).norm() <= first || n <= 1 || limit < 0) {
        if (!l) {
            frame[p] = base;
            mark[p] = 0;
        }
        return;
    }
    __shared__ State state[G];
    auto &work = state[w];
    for (int i = l; i < n; i += 32)
        s[i] = packed_score((a[0].m - a[i].m) + a[i].delta / a[i].inv, i);
    __syncwarp();
    Vec other = compose<U>(a, s, l, n) + suffix;
    bool alt = (other - goal).norm() < (base - goal).norm();
    Vec x = alt ? other : base;
    if ((x - goal).norm() <= first || limit == 0) {
        if (!l) {
            frame[p] = x;
            mark[p] = alt ? 1 : 0;
        }
        return;
    }
    if (!l) {
        work.size = 1;
        work.color[0] = work.result = x;
        work.dir[0] = {};
        work.weights[0] = 1;
        work.residual = goal - x;
        work.done = 0;
    }
    __syncwarp();
    int iter = 0;
    for (; iter < limit && !work.done; iter++) {
        int sz = work.size;
        Vec d = work.residual;
        for (int i = l; i < n; i += 32)
            s[i] = packed_score(d.dot({a[i].x, a[i].y, a[i].z}), i);
        __syncwarp();
        Vec q = compose<U>(a, s, l, n) + suffix;
        Vec old = work.result;
        if (!l) {
            work.color[sz] = q;
            work.dir[sz] = d;
        }
        __syncwarp();
        small_project(work, goal, sz + 1, l);
        if (!l) {
            if (work.residual.norm() <= fminf(stop, budget) || (old - work.result).norm() < 2e-8f)
                work.done = 1;
        }
        __syncwarp();
    }
    if (l == 0) {
        frame[p] = work.result;
        mark[p] = work.size;
        if (journal) {
            float *z = journal + p * 20;
            for (int i = 0; i < work.size; i++) {
                Vec d = work.dir[i];
                z[4 * i] = work.weights[i];
                z[4 * i + 1] = d.x;
                z[4 * i + 2] = d.y;
                z[4 * i + 3] = d.z;
            }
            z[16] = iter;
            z[17] = alt;
        }
    }
}

namespace packed {

#ifdef CHECK_STACKS
// A separate validation build taps the same accepted labels and active order keys.
// This code and its buffers are absent from the ordinary renderer.
struct Witness {
    const int *starts;
    const Hit *expected;
    unsigned *keys;
    int *differences;
};
__device__ __constant__ Witness audit;
extern "C" int bind_audit(const int *starts, const Hit *expected, unsigned *keys,
                          int *differences) {
    Witness w = {starts, expected, keys, differences};
    return int(cudaMemcpyToSymbol(audit, &w, sizeof(w)));
}
#endif

// Record one bit per candidate and group rays into queues according to hit count.
__global__ void bins(int W, int H, int size, const float *view, const float *K, const int *offset,
                     const Plan *input, int *count, unsigned *bits) {
    const int tile = blockIdx.x, k = threadIdx.x;
    int x = tile % (W / 16) * 16 + (k & 15), y = tile / (W / 16) * 16 + (k >> 4), p = y * W + x;
    int begin = offset[tile], end = (tile + 1 < W * H / 256) ? offset[tile + 1] : size;
    auto r = ray(W, H, x, y, view, K);
    int n = 0;
    unsigned *dst = bits + (begin / 32 + tile) * 256 + k;
    __shared__ Plan block[256];
    for (int j = begin; j < end; j += 256) {
        __syncthreads();
        block[k] = j + k < end ? input[j + k] : Plan{};
        __syncthreads();
        for (int b = 0; b < min(end - j, 256); b += 32) {
            unsigned mask = 0;
#pragma unroll 4
            for (int t = 0; t < 32; t++) {
                vec3 v, o;
                auto a = response(block[b + t], r.ray_dir, v, o);
                if (a >= 1.f / 255.f && j + b + t < end)
                    mask |= 1u << t;
            }
            *dst = mask;
            dst += 256;
            n += __popc(mask);
        }
    }
    n = r.valid_flag ? n : 0;
    count[p] = n;
    int bin = n <= 64 ? 0 : n <= 128 ? 1 : n <= 192 ? 2 : n <= 288 ? 3 : n <= 448 ? 4 : 5;
    int *jobs = count + W * H;
    unsigned tag = __match_any_sync(ALL, bin);
    int l = k & 31, leader = __ffs(tag) - 1, loc = 0;
    if (l == leader)
        loc = atomicAdd(jobs + bin, __popc(tag));
    loc = __shfl_sync(tag, loc, leader) + __popc(tag & ((1u << l) - 1));
    jobs[8 + bin * (W * H) + loc] = tile * 256 + k;
}
extern "C" int tilemask(int W, int H, int size, const float *view, const float *K,
                        const int *offset, const int *ids, const Plan *input, int *count,
                        unsigned *bits, cudaStream_t stream) {
    cudaMemsetAsync(count + W * H, 0, 8 * sizeof(int), stream);
    bins<<<W * H / 256, 256, 0, stream>>>(W, H, size, view, K, offset, input, count, bits);
    return int(cudaGetLastError());
}

template <int C, int G, int phase>
__global__ void draw(int W, int H, int size, const float *view, const float *K, const int *offset,
                     const int *ids, const Plan *input, Vec *frame, Vec *target, float *quality,
                     int *depth, int *mark, int *counts, const unsigned *bits, float *journal,
                     float tol, float gate, float stop, int limit) {
    int l = threadIdx.x, w = threadIdx.y;
    auto jobs = counts + W * H;
    for (int job = blockIdx.x * G + w; job < jobs[phase]; job += G * gridDim.x) {
        int unit = jobs[8 + phase * (W * H) + job];
        int tile = unit >> 8, k = unit & 255;
        int x = tile % (W / 16) * 16 + (k & 15), y = tile / (W / 16) * 16 + (k >> 4), p = y * W + x;

        int n = counts[p];
        if (phase == 0 && n == 0) {
            if (!l) {
                target[p] = {};
                frame[p] = {};
                mark[p] = depth[p] = 0;
                quality[p] = 0;
            }
            continue;
        }
        if (phase == 5 && n > 1024) {
            if (!l) {
                depth[p] = -3;
                mark[p] = -1;
                quality[p] = 2.f;
                frame[p] = {};
                atomicAdd(jobs + 6, 1);
            }
            continue;
        }

        int j0 = offset[tile], end = (tile + 1 < W * H / 256) ? offset[tile + 1] : size;
        auto r = ray(W, H, x, y, view, K);
        __shared__ Series data[G][C];
        __shared__ float prefix[G][C];
        auto s = data[w];
        auto a = prefix[w];
#ifdef CHECK_STACKS
        int h0 = audit.starts[p];
        if (audit.starts[p + 1] - h0 != n) {
            if (!l)
                atomicAdd(audit.differences, 1);
            continue;
        }
#endif
        int pos = 0;
        const unsigned *src = bits + (j0 / 32 + tile) * 256 + k;
        for (int j = j0; j < end; j += 1024) {
            int base = j + 32 * l;
            unsigned mask = base < end ? src[l * 256] : 0;
            src += 8192;
            int c = __popc(mask), acc = c;
#pragma unroll
            for (int step = 1; step < 32; step *= 2) {
                int t = __shfl_up_sync(ALL, acc, step);
                if (l >= step)
                    acc += t;
            }
            int dst = pos + acc - c;
            while (mask) {
                a[dst++] = __int_as_float(base + __ffs(mask) - 1);
                mask &= mask - 1;
            }
            pos += __shfl_sync(ALL, acc, 31);
        }
        __syncwarp();
        bool bad = false;
        float mass = 0, lower = 1000.f, upper = 0.f, cap = 0.f;
        Vec initial = {};
        for (int k = 0; k < n; k += 32) {
            int i = k + l;
            float t = 0, alpha = 0;
            Vec color = {};
            float sd = 1;
            vec3 v{}, o{};
            if (i < n) {
                auto g = input[__float_as_int(a[i])];
                alpha = response(g, r.ray_dir, v, o);
#ifdef CHECK_STACKS
                int label = ids[__float_as_int(a[i])];
                auto h = audit.expected[h0 + i];
                double sigma;
                double mu = center(v, o, sigma);
                if (label != h.id || alpha != h.a || mu != h.mu || sigma != h.sd)
                    atomicAdd(audit.differences + 1, 1);
#endif
                sd = __fsqrt_rn(glm::dot(v, v));
                color = {g.c.x, g.c.y, g.c.z};
                t = guard::tau(alpha);
            }
            float u = scan(t, l);
            if (i < n) {
                float inv = sd;
                float m = __fdiv_rn(-glm::dot(o, v), glm::dot(v, v));
                vec3 rel(fmaf(v.x, m, o.x), fmaf(v.y, m, o.y), fmaf(v.z, m, o.z));
                float corr = __fdiv_rn(glm::dot(rel, v), inv);
                bad |=
                    !(glm::dot(o, o) < 9.9e15f && glm::dot(rel, rel) < 24.999f && inv > .1f &&
                      inv < 1e8f && m * inv - corr >= 7.52f && (1000.f - m) * inv + corr >= 7.52f &&
                      alpha >= .003f && alpha < .9995f && color.x >= 0 && color.x <= 1 &&
                      color.y >= 0 && color.y <= 1 && color.z >= 0 && color.z <= 1);
                s[i] = {m, inv, t, color.x, color.y, color.z, alpha, corr};
                float reach = (7.f + fabsf(corr)) / inv;
                lower = fminf(lower, m - reach);
                upper = fmaxf(upper, m + reach);
                if (mass + u - t < 8.2f)
                    cap = fmaxf(cap, m + (1.65f - corr) / inv);
                a[i] = mass + u;
                initial = initial + color * (alpha * __expf(t - (mass + u)));
            }
            mass += __shfl_sync(ALL, u, 31);
        }
        __syncwarp();
        Vec full = total(initial);
        if (limit == -3) {
            if (!l) {
                frame[p] = full;
                depth[p] = 0;
                mark[p] = 0;
            }
            continue;
        }
        Vec best = {};
        float Q = 0, beta = .58f;
        int rounds = 22;
        float refine = n <= 12 ? fminf(tol, .0010f) : n <= 20 ? fminf(tol, .0025f) : tol;
        bad = __any_sync(ALL, bad) || mass > 200;
        guard::Pad pad{4.2e-6f * mass + 2.e-8f, (n + 40) * 6.2e-8f};
#pragma unroll
        for (int j = 16; j > 0; j >>= 1) {
            cap = fmaxf(cap, __shfl_xor_sync(ALL, cap, j));
            lower = fminf(lower, __shfl_xor_sync(ALL, lower, j));
            upper = fmaxf(upper, __shfl_xor_sync(ALL, upper, j));
        }
        // The prefix only proposes the cutoff. The actual remaining transmission is charged below.
        cap = mass > 8.21f ? fminf(1000.f, cap) : 1000.f;
        int nv = 0;
        for (int i = l; i < n; i += 32)
            if (fmaf(cap - s[i].m, s[i].inv, s[i].delta) > -6.f)
                nv = i + 1;
        nv = __reduce_max_sync(ALL, nv);
        nv = max(1, nv);
        // Prefix permutations leave the transmittance at the start of the suffix invariant.
        Vec suffix = {};
        for (int i = nv + l; i < n; i += 32) {
            auto u = s[i];
            suffix = suffix + Vec{u.x, u.y, u.z} * (u.alpha * __expf(u.t - a[i]));
        }
        suffix = total(suffix);
        if (journal && !l)
            journal[20 * p + 16] = 0;
        // Quantiles of the supplied order propose cuts. Accuracy of this heuristic is immaterial.
        float wanted = -__logf(1 - (1 - __expf(-mass * beta)) * ((l + 1.f) / 32)) / beta;
        int lo = 0, hi = nv - 1;
        while (lo < hi) {
            int mid = (lo + hi) / 2;
            if (a[mid] < wanted)
                lo = mid + 1;
            else
                hi = mid;
        }
        float f = 1 + (wanted - a[lo]) / s[lo].t;
        float z = s[lo].m + normcdfinvf(fminf(.99998f, fmaxf(.00002f, f))) / s[lo].inv;
        z = sorted(l == 31 ? cap : fmaxf(0.f, fminf(cap, z)), l);
        Pt R = evaluate(z, s, nv), L = prev(R);
        // All omitted labels are at least six computed standard deviations behind this cut.
        float terminal = __shfl_sync(ALL, R.a, 31);
        float tail = cap == 1000.f ? 0.f : 1.0001f * guard::decay(terminal - pad.at(terminal));
        if (l == 0)
            L = {0};
        Vec v = {}, q = {};
        int it = 0;
        for (;;) {
            Cell c = cell(L, R, pad);
            Vec bound = total(q + c.q);
            float e = bound.norm() + pad.total() + tail;
            if (e <= refine || it >= rounds || total(q).norm() + pad.total() > refine) {
                Vec ans = total(v + c.c);
                if (bad)
                    e = 2.f;
                if (!l) {
                    target[p] = ans;
                    quality[p] = e;
                    depth[p] = 1 + it;
                }
                best = ans;
                Q = e;
                break;
            }
            float split = .5f * (fmaxf(L.z, lower) + fminf(R.z, upper));
            Pt M = evaluate(fminf(R.z, fmaxf(L.z, split)), s, nv);
            auto a = cell(L, M, pad), b = cell(M, R, pad);
            int j = choose(a.q.norm(), b.q.norm(), l);
            // One retained child for each lane of the bitonic join.
            // Reverse lookup via integer OR reduction of 32 unique tags.
            unsigned mask = __reduce_or_sync(ALL, j < 32 ? 1u << j : 0u);
            unsigned tail = __reduce_or_sync(ALL, j >= 32 ? 1u << (j - 32) : 0u);
            if (!(mask & (1u << l))) {
                v = v + a.c;
                q = q + a.q;
            }
            if (!(tail & (1u << l))) {
                v = v + b.c;
                q = q + b.q;
            }
            auto x = fetch(L, j), y = fetch(M, j), r = fetch(R, j);
            L = j < 32 ? x : y;
            R = j < 32 ? y : r;
            ++it;
        }

        // The final acceptance test below uses the full Q even when search tolerances are clipped.
        blend<G, 4>(p, l, w, nv, s, a, best, full, suffix, fminf(Q, .0075f), frame, mark, journal,
                    n <= 12   ? fminf(gate, .0012f)
                    : n <= 20 ? fminf(gate, .0030f)
                              : gate,
                    n <= 12   ? fminf(stop, .00008f)
                    : n <= 20 ? fminf(stop, .0010f)
                              : stop,
                    limit);
        __syncwarp();
#ifdef CHECK_STACKS
        if (mark[p] >= 0 && journal) {
            float *log = journal + 20 * p;
            if (!l) {
                log[18] = float(nv);
                log[19] = cap;
            }
            // The original suffix is common to all stacks.
            for (int i = l; i < nv; i += 32) {
                for (int j = 0; j < max(1, mark[p]); j++) {
                    Vec d = {log[4 * j + 1], log[4 * j + 2], log[4 * j + 3]};
                    float score = d.dot({s[i].x, s[i].y, s[i].z});
                    bool initial = log[16] == 0 || d.norm() == 0;
                    bool alt = log[16] == 0 ? mark[p] == 1 : log[17] > 0;
                    if (initial)
                        score = alt ? (s[0].m - s[i].m) + s[i].delta / s[i].inv : 0.f;
                    audit.keys[4 * (h0 + i) + j] = __float_as_uint(packed_score(score, i));
                }
            }
        }
        __syncwarp();
#endif
        if (l == 0 && limit > 0) {
            Vec y = frame[p];
            float u = Q + (y - best).norm();
            if (!(u < .00994f && isfinite(y.x) && isfinite(y.y) && isfinite(y.z) && mark[p] >= 0 &&
                  mark[p] <= 4)) {
                mark[p] = -2;
                atomicAdd(jobs + 6, 1);
            }
        }
        __syncwarp();
    }
}
extern "C" int scene(int W, int H, int size, const float *view, const float *K, const int *offset,
                     const int *ids, const Plan *input, Vec *frame, Vec *target, float *quality,
                     int *depth, int *mark, int *counts, const unsigned *bits, float *journal,
                     float tol, float gate, float stop, int limit, cudaStream_t stream) {
#define LAUNCH(C, G, P)                                                                            \
    draw<C, G, P><<<1024, dim3(32, G), 0, stream>>>(W, H, size, view, K, offset, ids, input,       \
                                                    frame, target, quality, depth, mark, counts,   \
                                                    bits, journal, tol, gate, stop, limit)
    LAUNCH(64, 4, 0);
    LAUNCH(128, 4, 1);
    LAUNCH(192, 4, 2);
    LAUNCH(288, 2, 3);
    LAUNCH(448, 2, 4);
    LAUNCH(1024, 1, 5);
    return int(cudaGetLastError());
}
} // namespace packed
