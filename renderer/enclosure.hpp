#include "profile.hpp"
#include <bit>
#include <cfenv>
#include <mpfr.h>
#include <cassert>
// Offline, outward audit. See CERTIFICATE.md for the precise arithmetic contract.
// Binary64 operations, nearest even, no fast math, no contraction, no FTZ.
// All next-neighbour helpers are used on nonnegative quantities only.
static_assert(numeric_limits<double>::is_iec559 && sizeof(double) == 8);
namespace {
double down(double x) { return x <= 0 ? 0 : bit_cast<double>(bit_cast<uint64_t>(x) - 1); }
double up(double x) { return bit_cast<double>(bit_cast<uint64_t>(x) + 1); }
struct Bounds {
    double lo, hi;
};
struct Band {
    Bounds channel[3];
};
struct Normal {
    double cdf, pdf;
};
constexpr int G = 1024;
struct Tables {
    double neglog[G + 1], negative_exp[8 * G + 1], ln2;
    Normal norm[8 * G + 1];
    Tables() {
        const auto R = MPFR_RNDN;
        mpfr_t x, y, z, rt, sc;
        mpfr_inits2(160, x, y, z, rt, sc, (mpfr_ptr) nullptr);
        mpfr_const_log2(x, R);
        ln2 = mpfr_get_d(x, R);
        mpfr_sqrt_ui(rt, 2, R);
        mpfr_const_pi(sc, R);
        mpfr_mul_ui(sc, sc, 2, R);
        mpfr_sqrt(sc, sc, R);
        for (int j = 0; j <= 8 * G; j++) {
            mpfr_set_d(x, double(j) / G, R);
            if (j >= G / 2 && j <= G) {
                mpfr_log(y, x, R);
                neglog[j] = -mpfr_get_d(y, R);
            }
            mpfr_neg(y, x, R);
            mpfr_exp(y, y, R);
            negative_exp[j] = mpfr_get_d(y, R);
            mpfr_div(y, x, rt, R);
            mpfr_erf(y, y, R);
            mpfr_add_ui(y, y, 1, R);
            mpfr_div_2ui(y, y, 1, R);
            mpfr_sqr(z, x, R);
            mpfr_div_2ui(z, z, 1, R);
            mpfr_neg(z, z, R);
            mpfr_exp(z, z, R);
            mpfr_div(z, z, sc, R);
            norm[j] = {mpfr_get_d(y, R), mpfr_get_d(z, R)};
        }
        mpfr_clears(x, y, z, rt, sc, (mpfr_ptr) nullptr);
    }
    double depth(double s) const {
        int e = 0;
        double m = frexp(s, &e);
        int j = int(m * G + .5);
        double r = (m * G - j) / j;
        return neglog[j] - e * ln2 - r * (1. - r * (.5 - r * (1. / 3. - .25 * r)));
    }
    double phi(double x) const {
        double u = fabs(x);
        if (u >= 8.)
            return x > 0 ? 1. : 0.;
        int j = int(u * G + .5);
        double z = double(j) / G, h = u - z;
        auto t = norm[j];
        double v = t.cdf + t.pdf * h * (1. + h * (-.5 * z + h * ((z * z - 1.) / 6.)));
        return x < 0 ? 1. - v : v;
    }
    double atten(double u) const {
        u = clamp(u, 0., 8.);
        int j = int(u * G + .5);
        double h = u - double(j) / G;
        return negative_exp[j] * (1. + h * (-1. + h * (.5 - h / 6.)));
    }
    Bounds survival(double cut, const Hit &k, double tau) const {
        double x = (cut - k.mu) / k.s;
        double edge = 1. - double(k.a);
        if (x <= -8)
            return {1. - 1.e-13, 1.};
        if (x >= 8)
            return {edge, edge + 1.e-13};
        double t = atten(tau * phi(x));
        return {max(edge, t - 5.e-11), min(1., t + 5.e-11)};
    }
};
const Tables tab;
struct Node {
    double x, w;
    bool operator<(const Node &v) const { return x < v.x; }
};
struct Audit {
    vector<double> tau, cuts;
    vector<Node> nodes;
    vector<Color> color_map;
    vector<Bounds> prev, p;
    vector<int> order[3];
    vector<int> perm;
    // Quantile proposals need not be accurate. They only supply a sorted partition.
    void partition(int n, const Hit *h, int K) {
        nodes.clear();
        cuts.clear();
        for (int i = 0; i < n; i++) {
            int m = max(2, int(ceil(tau[i] * K * .60)));
            double shift = .20 + .60 * ((i * 173) % 509) / 509.;
            for (int j = 0; j < m; j++) {
                double f = (j + shift) / m, u = max(f, 1 - f);
                int l = 0, r = 8 * G;
                while (l < r) {
                    int c = (l + r) / 2;
                    if (tab.norm[c].cdf < u)
                        l = c + 1;
                    else
                        r = c;
                }
                double z = h[i].mu + h[i].s * (f > .5 ? l : -l) / G;
                nodes.push_back({z, tau[i] / m});
            }
        }
        sort(nodes.begin(), nodes.end());
        double depth = 0;
        int k = 1;
        double level = -2 * log1p(-1. / K);
        for (auto v : nodes) {
            depth += v.w;
            if (depth >= level) {
                if (v.x > 0 && v.x < 1000. && (cuts.empty() || cuts.back() < v.x))
                    cuts.push_back(v.x);
                if (++k == K)
                    break;
                level = -2 * log1p(-double(k) / K);
            }
        }
        cuts.push_back(1000.);
    }
    Band field(int n, const Hit *h, int K) {
        partition(n, h, K);
        Band result = {};
        Bounds T = {1., 1.};
        prev.assign(n, {1., 1.});
        p.resize(n);
        for (double end : cuts) {
            Bounds U = {1., 1.};
            for (int i = 0; i < n; i++) {
                double last = 1. - double(h[i].a);
                Bounds a = prev[i],
                       b = end == 1000. ? Bounds{last, last} : tab.survival(end, h[i], tau[i]);
                assert(b.lo <= b.hi && b.lo > 0 && b.lo <= a.hi);
                p[i] = {down(b.lo / a.hi), min(1., up(b.hi / a.lo))};
                U.lo = down(U.lo * b.lo);
                U.hi = up(U.hi * b.hi);
                prev[i] = b;
            }
            // The minimum of a scalar channel is the ascending order within
            // each cell. The maximum is the descending order in that cell.
            for (int ch = 0; ch < 3; ch++) {
                double lo = T.lo, hi = T.hi;
                auto &y = result.channel[ch];
                auto &s = order[ch];
                for (int pos = 0; pos < n; pos++) {
                    int i = s[pos], j = s[n - 1 - pos];
                    double l = down(down(lo * down(1. - p[i].hi)) * color_map[i][ch]);
                    double u = up(up(hi * up(1. - p[j].lo)) * color_map[j][ch]);
                    y.lo = down(y.lo + l);
                    y.hi = up(y.hi + u);
                    lo = down(lo * p[i].lo);
                    hi = up(hi * p[j].hi);
                }
            }
            T = U;
            if (T.hi < 1.e-9) {
                for (auto &c : result.channel)
                    c.hi = up(c.hi + T.hi);
                break;
            }
        }
        return result;
    }
};
} // namespace
