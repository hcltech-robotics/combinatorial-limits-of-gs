#include "enclosure.hpp"
// Reuse the original scalar-cell audit, force one partition size.
extern "C" void fieldbox(int N, const int *ids, const int *start, const Hit *hits, const float *rgb,
                         int K, Band *target, int threads) {
#pragma omp parallel num_threads(threads)
    {
        assert(fegetround() == FE_TONEAREST);
        volatile double tiny = numeric_limits<double>::min();
        assert(tiny * .5 > 0.);
        Audit a;
#pragma omp for schedule(dynamic, 8)
        for (int j = 0; j < N; j++) {
            const int p = ids[j], n = start[p + 1] - start[p];
            auto h = hits + start[p];
            assert(n >= 1 && n <= 1024);
            a.tau.resize(n);
            a.color_map.resize(n);
            for (int i = 0; i < n; i++) {
                assert(h[i].a >= .003 && h[i].a < .9995 && h[i].s > 1e-8 && h[i].s < 10 &&
                       h[i].mu > 7.51 * h[i].s && 1000. - h[i].mu > 7.51 * h[i].s);
                a.tau[i] = tab.depth(1. - double(h[i].a));
                assert(a.tau[i] > 0 && a.tau[i] < 8);
                a.color_map[i] = color(rgb, h[i].id);
                for (int k = 0; k < 3; k++)
                    assert(a.color_map[i][k] >= 0 && a.color_map[i][k] <= 1);
            }
            for (int k = 0; k < 3; k++) {
                auto &s = a.order[k];
                s.resize(n);
                iota(s.begin(), s.end(), 0);
                sort(s.begin(), s.end(),
                     [&](int i, int j) { return a.color_map[i][k] < a.color_map[j][k]; });
            }
            target[j] = a.field(n, h, K);
        }
    }
}
