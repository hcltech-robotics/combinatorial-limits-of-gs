#pragma once
#include <cuda_runtime.h>
#include <cooperative_groups.h>
#include "Common.h"
#include "Cameras.cuh"
#include "Utils.cuh"
#include "core.cuh"
namespace packed {
using namespace gsplat;
// Three inverse rotation-scale rows and a linear RGB/opacity tuple.
// Scene storage uses row.w for the mean. Per-view storage uses the transformed ray origin.
struct Plan {
    float4 r0, r1, r2, c;
};
static_assert(sizeof(Plan) == 64);
__device__ __forceinline__ WorldRay ray(int W, int H, int x, int y, const float *view,
                                        const float *K) {
    auto rs = RollingShutterParameters(view, nullptr);
    PerfectPinholeCameraModel::Parameters prm = {};
    prm.resolution = {unsigned(W), unsigned(H)};
    prm.shutter_type = ShutterType::GLOBAL;
    prm.principal_point = {K[2], K[5]};
    prm.focal_length = {K[0], K[4]};
    PerfectPinholeCameraModel camera(prm);
    return camera.image_point_to_world_ray_shutter_pose(vec2(float(x) + .5f, float(y) + .5f), rs);
}
__global__ void precalc(int n, const vec3 *means, const vec4 *quat, const vec3 *scales,
                        const float *op, const Vec *rgb, Plan *out) {
    int i = threadIdx.x + blockIdx.x * blockDim.x;
    if (i >= n)
        return;
    vec3 s = scales[i];
    mat3 R = quat_to_rotmat(quat[i]);
    mat3 S = mat3(1.f / s.x, 0.f, 0.f, 0.f, 1.f / s.y, 0.f, 0.f, 0.f, 1.f / s.z);
    mat3 A = S * glm::transpose(R);
    vec3 o = means[i];
    Vec c = rgb[i];
    out[i] = {{A[0][0], A[1][0], A[2][0], o.x},
              {A[0][1], A[1][1], A[2][1], o.y},
              {A[0][2], A[1][2], A[2][2], o.z},
              {c.x, c.y, c.z, op[i]}};
}

__global__ void prepare(int W, int H, int n, const float *view, const float *K, const Plan *data,
                        const int *ids, Plan *out) {
    int k = threadIdx.x + blockIdx.x * blockDim.x;
    if (k >= n)
        return;
    auto g = data[ids[k]];
    auto a = g.r0, b = g.r1, c = g.r2;
    mat3 A(a.x, b.x, c.x, a.y, b.y, c.y, a.z, b.z, c.z);
    vec3 o = A * (ray(W, H, 0, 0, view, K).ray_org - vec3(a.w, b.w, c.w));
    g.r0.w = o.x;
    g.r1.w = o.y;
    g.r2.w = o.z;
    out[k] = g;
}
extern "C" int stage(int n, const vec3 *means, const vec4 *quat, const vec3 *scales,
                     const float *op, const Vec *rgb, Plan *out, cudaStream_t stream) {
    precalc<<<(n + 255) / 256, 256, 0, stream>>>(n, means, quat, scales, op, rgb, out);
    return int(cudaGetLastError());
}
__device__ __forceinline__ float response(const Plan &p, const vec3 &d, vec3 &v, vec3 &o) {
    auto a = p.r0, b = p.r1, c = p.r2;
    mat3 A(a.x, b.x, c.x, a.y, b.y, c.y, a.z, b.z, c.z);
    v = A * d;
    o = {a.w, b.w, c.w};
    vec3 dir = safe_normalize(v);
    vec3 cross = glm::cross(dir, o);
    float power = -.5f * glm::dot(cross, cross);
    return fminf(.999f, p.c.w * __expf(power));
}
__device__ __forceinline__ double center(vec3 v, vec3 o, double &sigma) {
    double vv = double(v.x) * v.x + double(v.y) * v.y + double(v.z) * v.z;
    double uv = double(o.x) * v.x + double(o.y) * v.y + double(o.z) * v.z;
    sigma = 1. / sqrt(vv);
    return -uv / vv;
}
extern "C" int plan(int W, int H, int n, const float *view, const float *K, const Plan *data,
                    const int *ids, Plan *out, cudaStream_t stream) {
    if (n)
        prepare<<<(n + 255) / 256, 256, 0, stream>>>(W, H, n, view, K, data, ids, out);
    return int(cudaGetLastError());
}
} // namespace packed
