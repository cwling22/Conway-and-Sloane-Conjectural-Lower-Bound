# Module guide for the Conway–Sloane lower bound

## Main statements

| Scope | Lean name | Status |
| --- | --- | --- |
| All positive dimensions | `Conjecture` | Open in this project |
| All sufficiently large dimensions | `large_dimensions_of_gExpansion` | Proved under the hypothesis `GExpansion` |
| Dimension 3 | `conjectureThree` | Proved unconditionally for the uniform cube |

The separate [strict improvement](StrictImprovement.md) remains conditional. The names in the table are in the namespace `ConwaySloane`. In each case `lowerBound n` denotes the right side of equation (4).

## Dimension three

[Read the five-page proof note](ThreeDimensions.pdf) or open [the final Lean module](ThreeDimensions.lean). The dimension-three proof uses Sections 2, 4 and 5 of *An angle-sum bound for quantization in three dimensions*, Paper 29, Review Edition B. It is independent of the large-dimension results. The target in `DimensionThree.lean` is

```lean
def ConjectureThree : Prop := lowerBound 3 ≤ G 3
```

Lean proves the following exact evaluation in `lowerBound_three_closed`.

$$
C_3=\frac{43}{1440}\left(\frac{24(3\arccos(1/3)-\pi)}{\pi}\right)^{2/3}.
$$

The decimal approximation 0.0778749847 is given for orientation. The proof uses the exact constant. The Schläfli integral in this dimension has antiderivative $\arccos(1/t)$ before division by $\pi$, with endpoints 2 and 3.

For statements written entirely in standard Lean and Mathlib notation, see [CheckThree.lean](CheckThree.lean). `CheckThree.assignment` states the inequality for every measurable quantizer with a finite alphabet. `CheckThree.highRate` takes the infimum over exactly M distinct points in ℝ³ and lets M tend to infinity.

The normalization in the manuscript is per vector. Its benchmark 0.2336249541… is three times the per-coordinate benchmark used here. The proof covers arbitrary nonempty finite codebooks in ℝ³ and measurable assignments into them, with no requirement of equal cells, congruence, or a lattice. The source is uniform on the unit cube. The project proves the high-rate limit at fixed dimension and the lower bound for each positive budget. The stronger numerical inequality in Section 9 and BCC optimality lie outside the scope of this formalization.

```lean
import ThreeDimensions

open ConwaySloane

example : lowerBound 3 ≤ G 3 := conjectureThree

example (C : Codebook 3) : lowerBound 3 ≤ nsm C :=
  lowerBound_three_le_nsm C

#check three_dimensional_bound
#check three_dimensional_assignment
#check three_dimensional_limit
#print axioms conjectureThree
```

The theorem `Three.conjectureThree_of_geometry` isolates the role of the two signed transfers and the spatial average. The theorem `Three.periodicConeDecomposition` supplies its hypothesis by constructing the measures from the actual periodic Voronoi faces. Their composition `conjectureThree` takes no hypotheses.

### Reading the dimension-three proof

| Step | Files or declarations |
| --- | --- |
| Start with a hypothetical violating codebook. Periodize after refining the grid and perturbing the labels. | `ThreePeriodic`, `ThreeGrid`, `ThreeGeneric`, `ThreePerturb` |
| Describe the Voronoi cells, their common faces and the finite translation classes. | `ThreeCells`, `ThreeIncident`, `ThreeDual`, `ThreeOrbits` |
| Integrate signed cones with an arbitrary apex. The sign counts entries and exits of a ray. | `ThreeMultiplicity`, `ThreePyramidSum`, `ThreeSlice`, `ThreeDisintegration` |
| Construct the intrinsic measures, signed heights and barycentric weights. | `ThreePatch`, `ThreeAltitude`, `ThreeBaryHeight`, `ThreeChartFace` |
| Count each flag once and use the same measures at consecutive levels. | `ThreeAverageShift`, `ThreeFaceTransfer`, `ThreeAssemble`, `ThreeDimensions` |
| Prove the moment estimates. The inverse moment only requires an upper bound, obtained from a union of small balls. | `ThreeBall`, `ThreeMoments`, `ThreeSpatial` |
| Verify the angular integral and the analytic continuation in Section 5. | `ThreeIntegral`, `ThreeChecks`, `ThreeTangent`, `ThreeHigh`, `ThreeFields` |
| Integrate the pointwise tests and rescale to the exact constant. | `ThreeCone`, `ThreeRays`, `ThreeTransfer`, `ThreeNormalization`, `ThreeComparison` |

The formal argument uses one-dimensional integration along signed cones in place of a general divergence theorem on polytopes. It also proves the lower-interval estimate directly in dimension three. Pages 3–4 of the proof note explain both steps.

## Large dimensions

See [the three-page proof note](LargeDimensions.pdf) for the asymptotic argument.

* `ConwaySloane.cExpansion` proves
  `Cₙ/Bₙ = 1 + 2(1−γ)/n − 2(log n)²/n² + O(log n/n²)` unconditionally.
* `ConwaySloane.GExpansion` denotes the remaining proposition
  `Gₙ/Bₙ = 1 + 2(1−γ)/n + O(log n log log n/n²)`. This project leaves it open.
* Given a proof of that proposition, `normalized_gap_tendsto_two` gives
  `n²(Gₙ−Cₙ)/(Bₙ(log n)²) → 2` and `large_dimensions_of_gExpansion` gives `Cₙ < Gₙ` for all sufficiently large n.
* `finite_reduction` isolates the remaining dimensions. There is no numerical cutoff or proof for every positive dimension here.

The first limit, in the definition of the quantization problem, sends the codebook budget to infinity at fixed dimension. The asymptotic theorems then send the dimension to infinity. The source is uniform on the unit cube. Codebooks are arbitrary finite nonempty subsets of real coordinate space. There are no assumptions on cell volumes or shapes. The equivalence with a formulation using measurable assignments is proved in `conjecture_iff_assignments`.

### Using the large-dimension implication

Import `LargeDimensions` in a new Lean file. The intended interface is

```lean
import LargeDimensions

open ConwaySloane

example (hG : GExpansion) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → lowerBound n < G n :=
  large_dimensions_of_gExpansion hG
```

The definition of `GExpansion` is in `AsymptoticComparison.lean`. The last two examples in `Verify.lean` check the mathematical formulas with all rate functions written out. For strictness alone, `eventual_of_lower_estimate` accepts a one-sided bound with a loss of `b(log n)²/n²` for any fixed `b < 2`.

## Reproducing the checks

Use Lean and Mathlib v4.37.0. With Git and elan installed, run these commands inside the extracted project directory.

```sh
lake exe cache get
lake build
lake env lean CheckThree.lean
lake env lean Verify.lean
lake env lean Check285.lean
lake env lean Replay.lean
```

To build just the dimension-three result, run `lake build ThreeDimensions`. After that build, `lake env lean CheckThree.lean` works independently of the large-dimension results. The other checks use the full build. `Verify.lean` checks the explicit bound, finite budgets, arbitrary assignments, and the limit with exactly M outputs. `Replay.lean` invokes Lean's `replayFromImports` for every library in `lakefile.toml`, using the pinned dependencies. The [verification records](verification/) include the separate audit of assumptions for the second proof in `Check285.lean`.

The audited proofs depend only on `propext`, `Classical.choice` and `Quot.sound`. There are no proof placeholders or added axioms. The package includes source and version pins. Dependencies and compiled files are fetched or built locally.

## General definitions and large-dimension modules

| Module | Contents |
| --- | --- |
| ConwaySloane | Equations (1) and (4), general quantizers and the high-rate limit |
| DimensionThree | Fixed-dimension target, equivalent formulations and exact value of C₃ |
| AsymptoticComparison | Sphere bound, asymptotic statements and subtraction |
| SchlafliEstimate | Differential inequalities for the Schläfli recurrence and an explicit relative error bound |
| AnalyticEstimates | Harmonic numbers, Stirling bounds and the logarithmic identity |
| AppendixC | Second-order expansion, including the quadratic logarithm term |
| LargeDimensions | Limit, strict margin and reduction to a finite range |

## References

* Gersho Project, Paper 28.5, *A strict improvement on the Conway–Sloane quantization bound in dimension three*, 14 December 2026. Sections 2–6 and Appendix A.
* Gersho Project, Paper 29, Review Edition B, *An angle-sum bound for quantization in three dimensions*, 16 December 2026. Supplied manuscript, Sections 1–2, 4.1–4.3 and 5. The proof note uses the per-coordinate convention for C₃.
* J. H. Conway and N. J. A. Sloane, [A Lower Bound on the Average Error of Vector Quantizers](https://doi.org/10.1109/TIT.1985.1056993), IEEE Transactions on Information Theory 31 (1985), 106–109. See equations (1), (2), (4), (5) and Section II.
* O. Ordentlich, [The Voronoi Spherical CDF for Lattices and Linear Codes](https://arxiv.org/pdf/2506.19791v4#page=15), Lemma II.9 and Appendix C. The proof here compares directly with the sphere bound and retains the quadratic term absorbed in the remainder in equation (172).

