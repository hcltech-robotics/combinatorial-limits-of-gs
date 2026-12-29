#pragma once
#include <algorithm>
#include <cmath>
#include <vector>
#include <cstdint>
#include <array>
#include <numeric>
#include <limits>
using namespace std;
struct Hit {
    int id;
    float a;
    double mu, s;
};
static_assert(sizeof(Hit) == 24);
struct Color {
    double x, y, z;
    Color operator+(Color b) const { return {x + b.x, y + b.y, z + b.z}; }
    Color operator-(Color b) const { return {x - b.x, y - b.y, z - b.z}; }
    Color operator*(double b) const { return {x * b, y * b, z * b}; }
    double dot(Color b) const { return x * b.x + y * b.y + z * b.z; }
    double norm() const { return max({fabs(x), fabs(y), fabs(z)}); }
    double operator[](int k) const { return k == 0 ? x : (k == 1 ? y : z); }
};
inline Color color(const float *c, int k) { return {c[k * 3], c[k * 3 + 1], c[k * 3 + 2]}; }
inline double cdf(double z) { return .5 * erfc(-.7071067811865475244 * z); }
