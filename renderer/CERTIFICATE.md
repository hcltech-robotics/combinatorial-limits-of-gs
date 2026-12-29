# What the benchmark checks

The benchmark measures the colour of a pixel in linear RGB. A check passes when the absolute error in **every channel of every audited pixel** is strictly below 0.01. The reference is the continuous emission–absorption integral of the accepted Gaussian profiles on that ray.

## One ray

[tracegen.py](tracegen.py) builds a separate observer from the pinned gsplat source. It retains the stock tile list, ray transform, per-hit opacity calculation and cutoff. It records both the normal early exit and the complete hit list. [records.py](records.py) compares the stopped replay with the actual stock image and opacity. A discrepancy above `2e-6` aborts verification.

For each accepted label $i$, take its stored isolated opacity $a_i$, axial mean $\mu_i$, standard deviation $\sigma_i$ and linear colour $c_i$ as the inputs. Let $F_i$ be its Gaussian CDF normalised on $[0,1000]$. We set

$$
\tau_i=-\log(1-a_i),\qquad A_i(z)=\tau_i F_i(z),\qquad A(z)=\sum_i A_i(z).
$$

The background is black. The colour of the volume and the colour of a whole order $\pi$ are

$$
C=\sum_i c_i\int_0^{1000}e^{-A(z)}\,dA_i(z),\qquad
L_\pi=\sum_k c_{\pi_k}a_{\pi_k}\prod_{j<k}(1-a_{\pi_j}).
$$

An isolated hit contributes exactly $a_i c_i$ in both models. The same Gaussian may acquire a different peak density on different rays. The check concerns the retained ray profiles, with no claim about culled primitives, a shared 3D extinction field or agreement with a photograph.

## Output verification

With `--verify`, [benchmark.py](benchmark.py) keeps the last timed RGB array from each method. A separate stock pass constructs the trace for independent checks. The check never replaces pixels in the timed image.

1. [integral.cpp](integral.cpp) computes a numerical reference by composite Gauss–Legendre integration. The driver reports the mean, 95th percentile and maximum of the largest absolute channel error per pixel. The count above tolerance uses strict inequality against this numerical reference. It also computes `completed_stock_order` by compositing the complete hit list in the stock order. This comparison separates the effect of the stock early exit from the remaining discrepancy.
2. For the optimised outputs, [interval.cpp](interval.cpp) and [enclosure.hpp](enclosure.hpp) bound $C$ independently. In each depth cell $[l,r]$, the isolated opacity of label $i$ is $1-\exp(A_i(l)-A_i(r))$. Conditional on reaching the cell, independent Poisson processes with these optical masses give the probabilities of nonempty labels. The label of the first event has a channel value between the minimum and maximum of the nonempty labels. Sorting the cell by increasing and decreasing channel value therefore gives lower and upper composites. Multiply both by survival to $l$ and sum over the cells. Each channel gets its own bounds.
3. [validation.py](validation.py) starts with 16 cells and intersects successive enclosures, doubling the cell budget up to 8,192 for unresolved pixels. For an output $y$ and a box $[l_k,u_k]$ the error is at most $\max_k\max(|y_k-l_k|,|y_k-u_k|)$. The driver rounds the upper bound outwards and reserves a further margin of `1e-13` below 0.01. A failed check or an unresolved pixel makes the verified run exit unsuccessfully.

The reported maximum numerical error and the maximum interval upper bound answer different questions. An upper bound can be close to 0.01 even for a much smaller error because refinement stops when the test passes.

## Arithmetic and scope

The CPU audit expects at most 1,024 accepted hits per ray, $0.003\le a_i<0.9995$, $10^{-8}<\sigma_i<10$, means over $7.51\sigma_i$ from both endpoints and colours in $[0,1]$. It rejects inputs outside this domain. Empty rays must return black.

The enclosure code uses IEEE binary64 with round-to-nearest, gradual underflow, disabled contraction and no fast math. It expands nonnegative interval products and sums towards the appropriate floating-point neighbour. The survival calculation uses 160-bit MPFR tables, local polynomial expansions and explicit padding. The source records the constants and endpoint rules. The numerical quadrature value does not enter the pass criterion.

The CUDA guard is a fast decision made during rendering. On a flagged pixel the selective and hybrid renderers call the CPU fallback, which must find a representation and bound its error or raise an error. Its time is included in the render. The optional full-frame CPU audit runs separately. It checks the returned RGB arrays for the chosen inputs. A passing frame does not prove that each split was necessary, that every whole order fails, or that any compiler and GPU will produce the same output.

The [Lean development](../formal/) covers the mathematical ray model. The [recorded ray checker](../docs/rays/captured-rays.zip) separately tests finite witnesses and exclusions on two fixed crops.
