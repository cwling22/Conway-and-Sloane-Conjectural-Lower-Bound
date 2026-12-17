# The Conway–Sloane lower bound in dimension three

**Proof 1 · analytic local obstruction · Lean 4**

[Download the standalone Lean 4 project](Conway-Sloane-n-3-First-Lean4.zip?raw=true) · [Read the axiom audit](AXIOMS.txt)

ZIP SHA-256 `ab528be21c70fd8d179f14d0e0c0baae0a0d52dcd8ceb2b277c5d3f0a2708524`

This project proves Theorem 1.1 of Chih Wei Ling’s *A local proof of the Conway–Sloane bound in three dimensions*, working draft of 17 December 2026. The main statement has no unproved hypotheses. The proof uses no external numerical certificate.

For a uniform source on the unit cube, let $D_N$ be the infimum of total squared error over nonempty codebooks of at most $N$ reproduction points anywhere in $\mathbb R^3$. For every integer $N\geq 1$ the project proves

$$
N^{2/3}D_N\ \geq\ \lim_{m\to\infty}m^{2/3}D_m
= q_3 = \inf_{m\ge1} m^{2/3}D_m
> C_3+10^{-100}.
$$

Here $\Omega=3\arccos(1/3)-\pi$ and $C_3=\tfrac{43}{120}(3\Omega/\pi)^{2/3}$. The benchmark is equation (4) of J. H. Conway and N. J. A. Sloane, *A lower bound on the average error of vector quantizers*, in total squared-error units. In the earlier projects’ per-coordinate normalization, $q_3=3G_3$ and Lean proves $G_3>C_3/3+10^{-100}/3$. The theorem allows arbitrary cell shapes and unequal volumes.

## Where to start

All names below have the prefix `ConwaySloane.`. The shortest route through the project is to open `First.lean`, then `FirstMain.lean`.

| Lean declaration | Mathematical content |
|---|---|
| `First.theorem_1_1_full` | Main bound, limit, finite-budget infimum and all three spatial infima |
| `First.strict_gap` | The single inequality $C_3+10^{-100}<q_3$ |
| `First.per_coordinate` | Per-coordinate version |
| `First.measurable_assignment` | The bound also holds for any measurable assignment taking values almost everywhere in the codebook |
| `First.proposition_A_1` | Original $\delta\ge 10^{-90}$, explicit comparison and strict gap |
| `First.theorem_2_1_comparison` | Positivity of the original infimum and both comparisons in (2.3) |
| `First.explicit_comparison` | Formula (2.3) with the explicit substitution $10^{-90}$ |
| `Quantization3.spatial_infima` | Arbitrary full-rank periods, stationary processes and deterministic lower cube means |
| `First.representations` | Equivalent forms expressed as lower bounds |

## Why the local argument gives a global result

1. A window with at most 38 sites either has a hole or has Voronoi patches whose weighted area is bounded below. A cylinder crossing forces a collection of these patches to project onto a disk. Merging nearby sites gives a separated local cover if the bound fails. See `FirstCylinder`, `FirstCrossing`, `FirstProjection`, `FirstSurface` and `FirstMerge`.
2. In that cover every relevant nearest-site tie has length almost two. The radial description of a single polygon forces consecutive turns that cannot sum to a full turn. The proof handles ties without assuming general position. See `FirstFacet`, `FirstTurns`, `FirstPolygon` and `FirstWindowBound`.
3. Signed transfer controls the uncovered volume and the weighted areas. Integrating over the location of the window accounts for configurations with more than 38 local sites. The motif itself may contain arbitrarily many sites. See `FirstResidual`, `FirstFacets` and `FirstAverage`.
4. Periodization and a boundary estimate connect arbitrary codebooks to the periodic infimum. The spatial proofs use stationary random translates for the converse. The stationary model uses nonempty locally finite simple configurations, jointly measurable cost, translation invariance and finite positive intensity. Infinite expected cost is allowed. Deterministic configurations have finite positive limiting density. See `Quantization3` and the `Spatial` modules.

## Relation to the manuscript

The main proof uses a direct area version of Appendix A. In `FirstPatch.lean` the local defect uses the actual uncovered volume and full two-dimensional Hausdorff area of each clipped patch. The factor $1/6$ in the ordered sum accounts for both orders of a pair. This avoids a maximal-triangle optimization in the proof of the main result. The separation scale is $10^{-24}$ and the crossing argument uses explicit finite bounds. A second derivation in `FirstAppendix.lean` handles the manuscript’s own triangle functional. `FirstHeight` proves (2.4) for the supremum of clipped excess distances, including the empty configuration. `FirstTriangle` and `FirstTriangleLower` prove attainment and (2.5) using the Gram determinant. `First.triangle_obstruction` proves the uniform bound on $\Delta(P)$ and `First.proposition_A_1` proves the resulting bound on the infimum. The algebraicity claim about this auxiliary infimum in Theorem 2.1 remains unformalized. None of the quantitative results depends on it.

The earlier three-dimensional development supplies periodic geometry, signed integration and the cubic comparison. `P285Benchmark` and `P285Cubic` supply the benchmark normalization and the equality of coefficients. The local argument is independent of the angle supplement and of any Fourier certificate.

## Reproduce the verification

Use elan with a working Internet connection for the first dependency download. Extract the ZIP and run these commands from the directory containing `lakefile.toml`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The project pins Lean and Mathlib to v4.37.0. The archive omits build products and dependency caches. `AXIOMS.txt` records the successful audit. `Audit.lean` prints the main types and dependencies and fails if a loaded local declaration uses an axiom outside `propext`, `Classical.choice` and `Quot.sound`. This includes checking for placeholders such as `sorryAx`. On Linux, `sha256sum -c SHA256SUMS` checks the distributed files.

Source manuscript SHA-256  
`486351201d5c1be759554f3d3324972c8f95a1467c1d2bbd69a126ca981ac70e`
