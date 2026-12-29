#include "enclosure.hpp"
// Reconstruct every recorded permutation in double, enclosing the result with
// directed endpoints. Normalize the recorded positive weights as exact numbers.
extern "C" void replay(int N, const int *start, const Hit *hit, const float *rgb, const int *mark,
                       const float *record, const unsigned *keys, const float *actual,
                       double *radius, int workers) {
#pragma omp parallel num_threads(workers)
    {
        assert(fegetround() == FE_TONEAREST);
        vector<int> order;
#pragma omp for schedule(dynamic, 32)
        for (int p = 0; p < N; p++) {
            int n = start[p + 1] - start[p], k = max(mark[p], 1);
            auto h = hit + start[p];
            auto log = record + 20 * p;
            int m = static_cast<int>(log[18]);
            assert(0 <= m && m <= n && mark[p] >= 0 && mark[p] <= 4);
            if (n > 0)
                assert(m > 0);
            auto a = keys + 4LL * start[p];
            order.resize(n);
            Bounds sum = {};
            Band mixed = {};
            for (int r = 0; r < k; r++) {
                double w = k == 1 ? 1. : log[4 * r];
                assert(isfinite(w) && w > 0 && w <= 1);
                sum.lo = down(sum.lo + w);
                sum.hi = up(sum.hi + w);
                iota(order.begin(), order.end(), 0);
                if (mark[p] != 0) {
                    sort(order.begin(), order.begin() + m,
                         [&](int i, int j) { return a[i * 4 + r] > a[j * 4 + r]; });
                    for (int j = 1; j < m; j++)
                        assert(a[4 * order[j - 1] + r] > a[4 * order[j] + r]);
                }
                Band layer = {};
                Bounds t = {1, 1};
                for (int i : order) {
                    double alpha = h[i].a;
                    double lo = down(t.lo * alpha), hi = up(t.hi * alpha);
                    auto c = color(rgb, h[i].id);
                    for (int ch = 0; ch < 3; ch++) {
                        auto &b = layer.channel[ch];
                        b.lo = down(b.lo + down(c[ch] * lo));
                        b.hi = up(b.hi + up(c[ch] * hi));
                    }
                    t = {down(t.lo * (1 - alpha)), up(t.hi * (1 - alpha))};
                }
                for (int ch = 0; ch < 3; ch++) {
                    auto &b = mixed.channel[ch];
                    auto d = layer.channel[ch];
                    b.lo = down(b.lo + down(w * d.lo));
                    b.hi = up(b.hi + up(w * d.hi));
                }
            }
            assert(sum.lo > .999999 && sum.hi < 1.000001);
            double err = 0;
            for (int ch = 0; ch < 3; ch++) {
                auto b = mixed.channel[ch];
                double v = actual[3 * p + ch];
                err = max({err, v - down(b.lo / sum.hi), up(b.hi / sum.lo) - v});
            }
            radius[p] = up(err);
        }
    }
}
