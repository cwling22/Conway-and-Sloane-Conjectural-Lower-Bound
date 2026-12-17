# A local proof of the Conway–Sloane bound in three dimensions

**Chih Wei Ling** · Working draft of 17 December 2026

[**Read the manuscript (PDF, 15 pages)**](ConwaySloaneLB_n%3D3_1stproof.pdf) · [Compare the three proofs](../README.md)

We prove that the optimal three-dimensional quantization coefficient exceeds the Conway–Sloane bound by more than $10^{-100}$. **The proof is analytical throughout.** The manuscript derives the explicit constant without a numerical verification program or an external certificate.

## Theorem 1.1

For a uniform point in the unit cube, let $D_N$ be the infimum of the total mean squared error over codebooks of at most $N$ reproduction points in $\mathbb R^3$. For every integer $N\ge 1$,

```math
N^{2/3}D_N \geq \lim_{m\to\infty} m^{2/3}D_m = q_3 = \inf_{m\geq 1} m^{2/3}D_m > C_3+10^{-100}.
```

Here $\Omega=3\arccos(1/3)-\pi$ and $C_3=\tfrac{43}{120}(3\Omega/\pi)^{2/3}$. These are total-error units. The per-coordinate bound is $G_3>C_3/3+10^{-100}/3$.

## Why one polygon suffices

Suppose balls of radius $\sqrt{3/2}$ cover a region and every pair of sites sharing a Voronoi facet there is exactly two units apart. In the interior, a facet would have to be a cyclic polygon whose sides all subtend the angle $\theta=\arccos(1/3)$ at its center. The sides must make one full turn. Yet

$$
5\theta<2\pi<6\theta.
$$

Five sides are too few and six are too many. Figure 1 on page 5 illustrates this contradiction.

The difficulty is to exclude configurations that come arbitrarily close to these conditions. Sites may merge, and a large facet may break into many small ones. Section 2 shows that the intervening facets must still project onto a whole disk. This keeps their combined contribution visible in the limit.

## How a local estimate controls all codebooks

**Theorem 2.1, page 3.** For a local set of sites $P$, the quantity $\Delta(P)$ measures both a gap in the covering and departures from the preferred separation across facets. Let $\delta$ be its infimum over sets of at most 38 sites in a fixed ball. The polygon argument gives $\delta>0$.

**Sections 3–5, pages 5–11.** A signed divergence identity relates the local quantities to squared error. The averaging step uses the elementary inequality

$$
\Delta(P)+\frac{\lvert P\rvert}{39}\,\delta\ \ge\ \delta.
$$

For at most 38 sites, the first term suffices. For 39 or more, the second term suffices. Averaging over translations of the ball turns the site count into a density term. This is why the proof places **no limit on the number of sites in a period**.

**Proposition A.1, pages 12–14.** The appendix makes the obstruction quantitative. It proves $\delta\ge10^{-90}$ and deduces the stated gap of $10^{-100}$.

Section 1.3 treats boundary effects. The same infimum is obtained from arbitrary periodic motifs and stationary simple point processes of finite positive intensity $\lambda$. For a stationary process $X$, the quantity being minimized is

$$
\lambda^{2/3}\mathbb{E}\left[\mathrm{dist}(0,X)^2\right].
$$

## Separate Lean 4 formalization

[Lean 4 project (ZIP)](Conway-Sloane-n-3-First-Lean4.zip?raw=true) · [Recorded axiom audit](AXIOMS.txt)

The declaration `ConwaySloane.First.theorem_1_1_full` establishes the main theorem, including its finite-budget, limiting and spatial statements. The manuscript can be read independently of the formalization. Independent human review is pending.

<details>
<summary>Correspondence with the manuscript and audit details</summary>

Start with `First.lean` and `FirstMain.lean` in the archive. The declarations below are in the namespace `ConwaySloane`.

| Declaration | Mathematical content |
| --- | --- |
| `First.strict_gap` and `First.per_coordinate` | Strict bound in the two normalizations |
| `First.measurable_assignment` | Arbitrary measurable encoders into the codebook |
| `First.theorem_2_1_comparison` | Positivity of $\delta$ and both comparisons in (2.3) |
| `First.proposition_A_1` | $\delta\ge 10^{-90}$ and the explicit improvement |
| `Quantization3.spatial_infima` | Periodic sets, stationary processes and deterministic lower cube means |

One formal argument uses the full area of each clipped facet. A second derivation in `FirstAppendix.lean` treats the manuscript’s largest-inscribed-triangle functional. The auxiliary assertion in Theorem 2.1 that $\delta$ is algebraic lies outside the formalization. The quantitative comparison does not depend on that assertion.

The project pins Lean and Mathlib to v4.37.0. Its README gives the build and audit instructions. The recorded audit lists only `propext`, `Classical.choice` and `Quot.sound`.

| File | SHA-256 |
| --- | --- |
| Manuscript | `486351201d5c1be759554f3d3324972c8f95a1467c1d2bbd69a126ca981ac70e` |
| Lean archive | `ab528be21c70fd8d179f14d0e0c0baae0a0d52dcd8ceb2b277c5d3f0a2708524` |

</details>

[Proof 2 · Weighted Fourier bounds](../Proof%202%20-%20Weighted%20Fourier%20bounds%20for%20three-dimensional%20vector%20quantization/README.md) · [Proof 3 · Facets and angles](../Proof%203%20-%20Voronoi%20facets%20and%20dihedral%20angles%20in%20three-dimensional%20quantization/README.md)
