# A second approach in dimension three

**Work in progress** · The target is a strict improvement over the [proved bound](ThreeDimensions.lean).

Paper 28.5, *A strict improvement on the Conway–Sloane quantization bound in dimension three*, measures error per vector. Its benchmark is three times the per-coordinate value in this project. The [benchmark proof](P285Benchmark.lean) gives

$$
0.2336249541074657 < 3C_3 < 0.2336249541074659.
$$

The stronger target is $3G_3>0.23364143$. The reduction below does **not** establish that inequality unconditionally. It uses no appeal to the completed angle-sum theorem.

## The current theorem

In [P285Conclusion.lean](P285Conclusion.lean), Lean checks this implication.

```lean
import P285Conclusion

open ConwaySloane ConwaySloane.Paper285

example (geo : GeometricEstimate) (grid : RadialGrid paperProfile) :
    0.233641430047290206 ≤ 3 * G 3 :=
  coefficient_of_estimates geo grid
```

The same two hypotheses yield the strict comparison at every positive output budget and for every measurable assignment to a nonempty finite codebook. See `budget_of_estimates` and `assignment_of_estimates`. Both hypotheses appear as arguments. Neither is declared as an axiom.

## What still needs a proof

1. **Geometry.** [`GeometricEstimate`](P285Conclusion.lean) requires a suitable separated periodic configuration and local data for every cubic motif. A proof must connect the actual periodic distortion to the short-range and angular integrals after omitting sites. It must also supply [`RegionalData`](P285Geometry.lean), including the spherical area and side-count estimates and the inequality for each winning region in equation (6). The finite packing and integral lemmas below establish parts of this construction. The spherical geometry, the reduction of the side integral to the knot tests and the assembly of the periodic estimate remain incomplete.
2. **Radial certificates.** [`RadialGrid paperProfile`](P285Radial.lean) requires three sets of 413 adjoining intervals for the exact profiles. Each interval needs polynomial identities for the Gaussian approximation and the short-range terms, the coefficient enclosure and a positive integer partial-sum test. Lean proves that such data suffice. The Python calculation below checks the numerical instances separately. It supplies no Lean proof of this hypothesis.

The project works with cubic periods, which suffice for the uniform cube problem. [P285Cubic.lean](P285Cubic.lean) proves $3G_3=\inf_M\operatorname{periodicQ}(M)$ over cubic motifs. Here the infimum is over motifs, and $M$ does not denote a budget. Extensions to all period lattices, stationary point processes and deterministic spatial means are outside this result.

## Why the Fourier calculation matters

A retained site with at most 13 selected competitors has weight $1$. A site with at least 14 has weight $\rho$. Let $y_1,y_2$ be their densities after normalization to unit total density, and let $y_0=1-y_1-y_2$ be the omitted density.

The radial test function is $f(x)=e^{-t\lVert x\rVert^2}P(t\lVert x\rVert^2)$ with a degree-21 polynomial $P$. The project proves that its Fourier transform is positive. Weighted Poisson summation therefore gives a lower bound from the zero frequency alone. Removing the untranslated self-pairs costs $P(0)(y_1+\rho^2y_2)$. The resulting estimate for the mean per-vector distortion $J$ is

$$
J\ge y_0 B_0+y_1 B_1+y_2 B_2+\widehat f(0)(y_1+\rho y_2)^2.
$$

Here $B_0,B_1,B_2$ are the three scalar coefficients of Paper 28.5. They are unrelated to the dimension-indexed sphere bound in the asymptotic argument. Since $z^2\ge 2z-1$, a tangent at $z=1$ converts the last term into a linear bound. The smallest of the three resulting certified coefficients is $0.233641430047290206$. This common margin survives the infimum over codebooks.

## What Lean checks

| Step | Verified content | Source |
| --- | --- | --- |
| Finite and periodic errors | Cubic periodization in both directions, including the boundary overhead $(1+2/k)^2$ | [Cubic](P285Cubic.lean) |
| Separated sites | A maximum-cardinality separated subset and periodic witnesses for omitted sites | [Thinning](P285Thinning.lean) |
| Short rays | Equation (2) along one ray and averaged over a finite measure of rays | [Rays](P285Rays.lean) |
| Packing | Occupancy bounds for the four bands, using coordinate moments for the last bound | [Gram](P285Gram.lean), [Packing](P285Packing.lean) |
| Lenses and omissions | Lens volume, the integrated finite-family bound, shared witnesses and the scalar omission term | [Lens](P285Lens.lean), [Witness](P285Witness.lean), [Omission](P285Omission.lean) |
| Angular estimates | The full charge integral, linear interpolation error under the stated derivative bound, and summation given the regional estimates | [Reward](P285Reward.lean), [Interpolation](P285Interpolation.lean), [Regions](P285Regions.lean) |
| Profiles | All 408 knots, ordering, endpoints and the bounds $12j<q(d)<\gamma$ for both interpolants | [Knots](P285Knots.lean) |
| Gaussian transform | Schwartz decay, differentiation under the integral, polynomial recurrence, positivity of $Q$ and negativity of $P$ on the tail | [Gaussian](P285Gaussian.lean), [Fourier](P285Fourier.lean), [Polynomial](P285Polynomial.lean) |
| Poisson summation | Shifted cubic formula, weighted inequality and removal of exactly the untranslated diagonal | [Schwartz](P285Schwartz.lean), [Pairs](P285Pairs.lean), [Energy](P285Energy.lean) |
| Radial comparison | Taylor and rounding errors, half-line signs, and pointwise comparison given the grid data | [Radial](P285Radial.lean) |
| Final implication | Symmetrization, class counts, scalar tangent and the lower bound given the two remaining hypotheses | [Geometry](P285Geometry.lean), [Densities](P285Densities.lean), [Scalar](P285Scalar.lean), [Conclusion](P285Conclusion.lean) |

## Reproduce the checks

```sh
lake exe cache get
lake build
lake env lean Check285.lean
lake env lean Replay.lean
python3 -B checks/verify.py
```

[Check285.lean](Check285.lean) prints the remaining hypotheses and audits the declared dependencies. [The Python check](checks/verify.py) uses the standard library from Python 3.10 or later, exact rational arithmetic and directed integer bounds. The build and kernel replay are independent of Python.

| Supplementary calculation | Result |
| --- | ---: |
| Long-distance comparisons | 32 |
| Missing-axis comparisons | 652 |
| Side tests | 1,572 |
| Zero-deficit cases | 433 |
| Derivative brackets | 1,139 |
| Smallest certified bracket slack | at least $2.3099723\times10^{-11}$ |
| Radial intervals for each of three mark pairs | 413 |
| Positive radial polynomials | 1,239 |

The [numerical report](verification/Numerical.json) records the least margins. Entries ending in `in_1e_18` are integer lower bounds in units of $10^{-18}$. Supplementary calculations check finite inequalities, leaving the mathematical reduction to those inequalities and the Lean certificates as separate obligations.

[Return to the project introduction](README.md)
