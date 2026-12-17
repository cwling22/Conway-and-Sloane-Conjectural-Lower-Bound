# A proof of the Conway–Sloane lower bound in dimensions four through fifteen

**Chih Wei Ling** · Working draft of 18 December 2026

[**The Conway–Sloane quantization bound in dimensions four through fifteen**](Conway_Sloane_Dimensions_4_to_15.pdf)<br>
*Computer-assisted geometric and Fourier-analytic proof · PDF, 53 pages*

[Verification programs and LaTeX source (ZIP)](Conway_Sloane_Dimensions_4_to_15_Verification.zip)

We prove that the optimal fixed-rate quantization coefficient is **strictly greater than the Conway–Sloane regular-simplex bound in every dimension from 4 through 15**. The result holds for arbitrary finite codebooks. The cells may have different shapes and volumes.

## Theorem 1.1

Let $D_{n,N}$ be the infimum of the expected **total squared error** for a uniform point in the unit cube in $\mathbb R^n$, with at most $N$ reproduction points anywhere in $\mathbb R^n$. For every $4\le n\le 15$ and every positive integer $N$,

$$
N^{2/n}D_{n,N}\ \ge\ q_n
:=\lim_{M\to\infty}M^{2/n}D_{n,M}\ >\ C_n.
$$

Here $C_n$ is the regular-simplex value in the manuscript’s total-error convention. Divide both sides by $n$ to obtain the per-coordinate comparison $G_n=q_n/n>C_n/n$. The quantity called $C_n$ in the [repository introduction](../README.md) is $C_n/n$ in the manuscript, the expression in [Conway and Sloane, equation (4)](https://doi.org/10.1109/TIT.1985.1056993).

In dimension 15 we obtain the explicit improvement

$$
q_{15}>(1+1.5\times10^{-9})C_{15}>1.0189723212802320,
\qquad G_{15}>0.0679314880853488.
$$

## Why the inequality is strict

Regular simplices cannot tile space in these dimensions. That observation alone leaves open a sequence of quantizers whose errors approach the proposed bound. The proof rules out such a sequence, even as the number of sites in a period grows.

In dimensions **4–14**, a divergence identity expresses the excess error as a sum of contributions from dual Delaunay and Voronoi faces. Near equality would force a limiting configuration containing five consecutive regular simplices around a common ridge. Their two end vertices would be distinct yet closer than the minimum distance between sites. Figure 1 on page 2 shows the contradiction.

In **dimension 15**, we integrate a positive contribution over disjoint cones of directions from the sites. A weighted Fourier inequality forces enough of these contributions to give the numerical gap above.

In the [manuscript](Conway_Sloane_Dimensions_4_to_15.pdf), pages 1–2 give the theorem and proof idea. Table 1 on page 5 lists both normalizations and directs readers to the proof for each dimension. Section 6 gives the quantitative argument in dimension 15. Page 52 explains the finite checks. Independent human review is pending.

## Reproduce the finite calculations

Download the [verification archive](Conway_Sloane_Dimensions_4_to_15_Verification.zip) and extract it into its own directory. From that directory, run

```sh
python3 -B supplement/verify.py
```

The programs use Python 3 and Node.js with their standard libraries. They check the finite inequalities, polynomial identities and numerical rounding used in the proof. The geometric reductions and the passage to the infimum are given in the manuscript.

The archive includes the PDF, editable LaTeX, input data, reference transcripts and a checksum manifest. See `supplement/README.md` inside the archive for the correspondence between proof steps and programs. To compare all outputs with the recorded run, use `python3 -B supplement/verify.py --compare --jobs 3`.

## Lean 4 formalization

The [separate Lean 4 project](Conway-Sloane-n-4-to-15-Lean4.zip) formalizes Theorem 1.1, including the finite-budget inequality, the limit and the quantitative bound in dimension 15. The main declaration is `ConwaySloane.Dim.complete_target` in `CSFullRange.lean`. A [two-page guide to the Lean formalization](lean-formalization-guide.pdf) and the [recorded axiom audit](AXIOMS.txt) accompany the project.

<details>
<summary>Rebuild the formalization and check the polynomial certificates</summary>

Extract the Lean archive separately. From the project directory containing `lakefile.toml`, run

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build
lake env lean Audit.lean
```

The project pins Lean and Mathlib to v4.37.0. Dimensions 4–12 use the standard Lean axioms. Dimensions 13–15 additionally use `native_decide` for 17 exact polynomial checks. The project includes a separate rational-arithmetic check of the 17 systems and their 1,217 positive weights.

```sh
python3 tools/orbit_audit.py .
```

The project’s own README gives the declaration names and full audit instructions.

</details>
