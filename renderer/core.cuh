#pragma once
#include <cuda_runtime.h>
#include <cmath>
struct Hit {
    int id;
    float a;
    double mu, sd;
};
static_assert(sizeof(Hit) == 24);

struct Vec {
    float x, y, z;
    __device__ inline Vec operator+(Vec c) const { return {x + c.x, y + c.y, z + c.z}; }
    __device__ inline Vec operator-(Vec c) const { return {x - c.x, y - c.y, z - c.z}; }
    __device__ inline Vec operator*(float a) const { return {x * a, y * a, z * a}; }
    __device__ inline float dot(Vec c) const { return x * c.x + y * c.y + z * c.z; }
    __device__ inline float norm() const { return fmaxf(fabsf(x), fmaxf(fabsf(y), fabsf(z))); }
};
namespace {

// Fully corrective support-point search in linear RGB.
// Keep only an active simplex, so a rendered pixel uses at most four orders.
struct D {
    double x, y, z;
    __device__ D operator+(D b) const { return {x + b.x, y + b.y, z + b.z}; }
    __device__ D operator-(D b) const { return {x - b.x, y - b.y, z - b.z}; }
    __device__ D operator*(double t) const { return {x * t, y * t, z * t}; }
    __device__ double dot(D b) const { return x * b.x + y * b.y + z * b.z; }
    __device__ D cross(D b) const {
        return {y * b.z - z * b.y, z * b.x - x * b.z, x * b.y - y * b.x};
    }
};
__device__ D wide(Vec x) { return {x.x, x.y, x.z}; }
struct State {
    Vec color[4], dir[4], result, residual;
    float weights[4];
    int size, done;
};
} // namespace
