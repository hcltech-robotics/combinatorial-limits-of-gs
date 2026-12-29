#pragma once

namespace guard {
__device__ __forceinline__ float tau(float a) {
    // 2 atanh(a/(2-a)). For t=1-a<1/2, extract powers of two first.
    int shifts = 0;
    if (a > .5f) {
        unsigned u = __float_as_uint(1.f - a);
        shifts = 126 - int(u >> 23);
        a = 1.f - __uint_as_float((u & 0x7fffffu) | (126u << 23));
    }
    float q = __fdiv_rn(a, 2.f - a), x = q * q;
    float z = 1.f / 15;
#pragma unroll
    for (int i = 13; i >= 1; i -= 2)
        z = fmaf(z, x, 1.f / i);
    return fmaf(2 * q, z, shifts * .6931471805599453f);
}
__device__ __forceinline__ float decay(float x) {
    x = fminf(fmaxf(x, 0.f), 80.f);
    int n = __float2int_rn(x * 1.4426950408889634f);
    float r = fmaf(float(n), .6931471805599453f, -x);
    r = fmaf(float(n), -1.904654323148236e-9f, r);
    float z = 1.f / 40320;
    z = fmaf(z, r, 1.f / 5040);
    z = fmaf(z, r, 1.f / 720);
    z = fmaf(z, r, 1.f / 120);
    z = fmaf(z, r, 1.f / 24);
    z = fmaf(z, r, 1.f / 6);
    z = fmaf(z, r, .5f);
    z = fmaf(z, r, 1.f);
    z = fmaf(z, r, 1.f);
    return z * __uint_as_float(unsigned(127 - n) << 23);
}
__device__ __forceinline__ float mean_decay(float x) {
    if (x > .5f)
        return __fdiv_rn(1.f - decay(x), x);
    float z = 1.f / 362880;
    z = fmaf(-z, x, 1.f / 40320);
    z = fmaf(-z, x, 1.f / 5040);
    z = fmaf(-z, x, 1.f / 720);
    z = fmaf(-z, x, 1.f / 120);
    z = fmaf(-z, x, 1.f / 24);
    z = fmaf(-z, x, 1.f / 6);
    z = fmaf(-z, x, .5f);
    return fmaf(-z, x, 1.f);
}
struct Pad {
    float add, rel;
    __device__ float at(float a) const { return add + rel * a; }
    __device__ float total() const { return 2.10f * (add + rel) + .00005f; }
};
} // namespace guard
