# The Conway–Sloane quantization bound in dimensions 4 through 15

**Lean 4 proves the strict lower bound for all twelve dimensions, including the quantitative improvement in dimension 15.** This local project is part of our continuing effort to prove the Conway–Sloane conjecture in every dimension. The all-dimensional conjecture remains open in this project.

The main theorem is `ConwaySloane.Dim.complete_target` in CSFullRange.lean. It has no mathematical hypotheses. For dimensions 4–12 the proof uses only the standard Lean axioms. Dimensions 13–15 additionally use Lean’s `native_decide` for 17 exact rational polynomial checks. These checks rely on Lean’s compiler. See [Verification and trust](#verification-and-trust) for the audit and a separate way to check the arithmetic.

See the [two-page proof guide](Proof-guide.pdf) for a short account of the normalization and strictness argument.

## Result

Let $D_{n,N}$ denote the infimum of total mean squared error for a uniform point in the unit $n$-cube, with at most $N$ reproduction points anywhere in $\mathbb R^n$. Put $q_n=\lim_{N\to\infty}N^{2/n}D_{n,N}$. The formalization proves that this limit exists. For every integer $4\le n\le15$ and every $N\ge1$ it proves

$$
N^{2/n}D_{n,N}\ \ge\ q_n\ >\ C_n.
$$

Here $C_n$ is the **total-error** benchmark used in the draft. It is $n$ times equation (4) of Conway and Sloane. In the original **per-coordinate** convention, the result is

$$
G_n=\frac{q_n}{n}\ >\ \frac{C_n}{n}
=\frac{n+3-2H_{n+2}}{4n(n+1)}
(n+1)^{1/n}(n!)^{4/n}\bigl(F_n(n)\bigr)^{2/n}.
$$

$H_m$ is the harmonic number and $F_n$ is Schläfli’s function in the convention of Conway and Sloane. See `H`, `schlafli` and `lowerBound` in ConwaySloane.lean. The infimum `G n` ranges over all nonempty finite codebooks. Cell volumes and shapes may vary, and there is no lattice restriction. The theorem for measurable encoders permits arbitrary assignments into the codebook almost everywhere.

For dimension 15 the formalization gives the additional estimates

$$
q_{15}>(1+1.5\times10^{-9})C_{15}>1.0189723212802320,
\qquad G_{15}>0.0679314880853488.
$$

The result concerns unrestricted fixed-rate quantization of the uniform cube. It does not identify an optimal quantizer. The draft’s separate spatial statements about stationary processes and infinite deterministic configurations are outside this theorem.

## Where to start

Open CSFullRange.lean for the final deductions and CSMain.lean for `Target`, `FixedRateClaim` and `Gap15`. The following declarations are in `ConwaySloane.Dim`.

```lean
theorem complete_target : Target

theorem conway_sloane_four_to_fifteen {n : ℕ} (hn : 4 ≤ n) (hu : n ≤ 15) :
    lowerBound n < G n

theorem all_budgets_four_to_fifteen {n : ℕ} (hn : 4 ≤ n) (hu : n ≤ 15)
    (N : ℕ) (hN : 1 ≤ N) : C n < q n ∧ q n ≤ budget n N
```

`limit_four_to_fifteen` states convergence together with strictness. `codebooks_four_to_fifteen` compares the infimum with each codebook. `assignments_four_to_fifteen` gives the integrated inequality for a measurable encoder. `gap_fifteen` gives both numerical bounds in dimension 15. The intermediate theorem `Fifteen.margin` retains the slightly stronger inequality $q_{15}\ge(1+1.501\times10^{-9})C_{15}$ before rounding.

The library also contains intermediate results with hypotheses such as `LowFaces` or `VerifiedTargets`. Their role is to separate the geometric and arithmetic parts. The final theorem supplies all needed inputs. For dimension 15 it proves the rounded inequalities directly by weighted polynomial identities, without requiring the older abstract `Span.Evaluates` comparison.

## How strictness is proved

The benchmark comes from the error one would obtain from an idealized tessellation by regular simplices. Ruling out an exact tessellation alone would leave open the possibility of a sequence approaching that error. The proof transfers moments between Delaunay and Voronoi faces. For dimensions 4–14 a compactness argument turns a hypothetical sequence approaching equality into a configuration of sites separated by at least two units, with five consecutive regular simplices of side two around a common ridge. The two end vertices would be distinct and less than two units apart. The lemma `no_regular_chain` formalizes this local contradiction. For dimension 15, integrating the residual over disjoint cones and applying the Fourier estimate gives a positive numerical margin.

| Part | Lean entry points |
| --- | --- |
| General codebooks | `q_eq`, `q_le_budget`, `tendsto_budget`, `q_le_assignment` and `q_eq_iInf_simplicial` give the normalization, finite-budget inequality, limit and reduction to simplicial periodic approximants. |
| Geometric identities | `Faces.atlas_exists` and `Faces.Atlas.Represents.conditions` give the local laws. `face_data` supplies the geometry in the whole range. `Moments.simplex_moments` and `Transfer.telescope` handle the signed moments and cancellation. |
| Passing to the infimum | `edge_list_exists`, `area_of_coverage`, `strict_comparison` and `no_limit_set_except` implement the area bound, compactness and strict comparison. |
| Normalization and scalar bounds | `Cone.normalization` gives the exact inverse-moment identity by the Schläfli recurrence. `Inverse.terminal` handles the terminal face. `Panel.bounds` and `Panel.width` control the polynomial enclosures. `benchmark_table` bounds the dimension-15 benchmark. |
| Dimensions 4–5 | `four` and `five` combine the edge tests, continuation inequalities and strict comparison. |
| Dimensions 6–10 | `Beta.edges`, `Quad.cutoff`, `Quad.middle` and `six_to_ten` use quadratic fields and the geometric variance bounds. |
| Dimensions 11–12 | `CubicTri.triangle`, `Mixed.tetra_middle` and `Quad.Large.middle` prove the required face signs. `through_twelve` collects the first nine dimensions. |
| Dimensions 13–14 | `CubicTri.triangle14`, `OrbitPoly.middle` and `OrbitPoly.checked_face` convert the triangle and nine higher-face checks into `thirteen` and `fourteen`. `through_fourteen` collects all eleven dimensions that use the compactness argument. |
| Dimension 15 | `Fifteen.paper_edge`, `Fifteen.triangle`, `Fifteen.outer` and the eight checks in `Fifteen.complete` supply the signs. `Weighted.lemma62`, `Weighted.single_integral_exact` and `Weighted.Laguerre.fourier_laguerre` support the margin. |

In this namespace `Dim.B` denotes the draft’s chamber coefficient. The classical sphere bound is `ConwaySloane.sphereBound`. The asymptotic expansions discussed elsewhere in the project play no role in this proof.

## Verification and trust

The project pins Lean and Mathlib to v4.37.0. With Elan installed, run the following from the extracted directory.

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build
lake env lean Audit.lean
```

The first command needs network access. The initial build includes large exact polynomial computations and may take a while. The build and audit require no manuscript, external certificate archive, Python or JavaScript. The source archive includes `SHA256SUMS` for checking the extracted files with `sha256sum -c SHA256SUMS`.

Audit.lean prints the definitions and theorem types, checks the axiom dependencies of the imported project declarations and inspects all 17 native computations. [AXIOMS.txt](AXIOMS.txt) is the recorded output. Each extra dependency must come from the corresponding `CSOrbitTest_*` module and assert precisely that the decision procedure for that closed test returns true. The audit rejects other dependencies apart from `propext`, `Classical.choice` and `Quot.sound`. It also checks that every one of the 17 tests occurs in the final proof.

To verify just the result through dimension 12, the following commands avoid the native certificate modules.

```sh
lake build CSTwelve
printf '%s\n' 'import CSTwelve' '#print axioms ConwaySloane.Dim.through_twelve' | lake env lean --stdin
```

The command `lake build CSFourteen` also checks the nine identities for dimensions 13–14 and their use in `through_fourteen`.

### The 17 polynomial checks

| Dimension | Faces tested | Identities | Weights |
| --- | --- | ---: | ---: |
| 13 | Tetrahedra and 4-simplices | 4 | 227 |
| 14 | Tetrahedra and 4-simplices | 5 | 308 |
| 15 | Tetrahedra, 4-simplices and 5-simplices | 8 | 682 |
| **Total** | | **17** | **1,217** |

A file `CSOrbitData_n_j_b.lean` contains the rational weights and polynomial generators for ambient dimension $n$, face dimension $j$ and branch $b$. Branch 0 is the first lower test, branch 1 is the upper test and branch 2 is the additional lower test. The data are integers decoded by CSOrbitPacked.lean. For dimensions 13 and 14 the weights were solved again over the rationals using the supports in the supplied evidence and the exact targets used in Lean. In dimension 15 the weights account for the normalization of the supplied rows and targets.

1. `OrbitPoly.Row.nonneg` proves nonnegativity of each generator with its multipliers on a scaled simplex. The proof includes the rank and projection constraints.
2. `OrbitPoly.perm_avg` and `OrbitPoly.avg_shrink` prove that individually relabelling terms by checked permutations preserves their sum over all vertex labels. This justifies grouping monomials by symmetry.
3. CSOrbitCheckData.lean defines the Boolean computation. It verifies nonnegative rational weights and an empty exact coefficient remainder. CSOrbitCheck.lean proves `check_sound`, which gives pointwise nonnegativity for an invariant target.
4. Only the closed arithmetic tests use `native_decide`. CSOrbitFinish14.lean and CSOrbitFinish15.lean apply the soundness theorem to the geometric targets. The proof of `check_sound` itself uses only the standard Lean axioms.

The separate Python checker reads the packed Lean data and repeats the 17 checks using integer and rational arithmetic and its own orbit enumeration. Run it from the extracted directory with Python 3.9 or later.

```sh
python3 tools/orbit_audit.py .
```

This provides an independent arithmetic cross-check. It does not remove Lean’s native computation dependencies. [REPLAY.md](REPLAY.md) records the separate replay of the supplied evidence, including the hashes and commands. The eight normalized dimension-15 matrix systems are also checked in Lean by `Span.all_eight` using kernel reduction. The original manuscripts and evidence archives are excluded. [ORBIT-CHECKS.txt](ORBIT-CHECKS.txt) records the arithmetic cross-check.

## References

* J. H. Conway and N. J. A. Sloane, [A Lower Bound on the Average Error of Vector Quantizers](https://doi.org/10.1109/TIT.1985.1056993), *IEEE Transactions on Information Theory* 31 (1985), 106–109. Equation (4) is the proposed per-coordinate benchmark.
* Chih Wei Ling, *The Conway–Sloane quantization bound in dimensions four through fifteen*, working draft dated 17 December 2026. The formalized results are the fixed-rate main theorem on the first page and its quantitative dimension-15 refinement.

