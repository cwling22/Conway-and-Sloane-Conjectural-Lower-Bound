# The Conway–Sloane Conjecture on Vector Quantization

**Work in progress**

This project is our continuing effort to prove the full Conway–Sloane conjecture for every positive integer $n$. For **$n=3$**, we present our first proof by angle sums and two stronger Fourier bounds. Lean 4 verifies all three results for the uniform cube.

[**Download the Lean 4 proofs and notes for n = 3**](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/raw/refs/heads/main/Conway-Sloane-n%20equal%203-Lean4.zip)

## What does the conjecture say?

A vector quantizer represents each input vector by one of $M$ output points. How small can the average squared error be if we choose those points as well as possible?

For an input uniformly distributed on the unit cube in $\mathbb{R}^n$, let $D_n(M)$ be the infimum of the mean squared error per coordinate over all quantizers with at most $M$ output points. As $M$ grows, the error decreases. The high-rate quantization constant $G_n$ measures what remains after scaling out that decrease. For the uniform cube, equation (1) of [Conway and Sloane (1985)](https://doi.org/10.1109/TIT.1985.1056993) gives

$$
G_n=\lim_{M\to\infty}M^{2/n}D_n(M).
$$

On page 107, Conway and Sloane proposed a lower bound for $G_n$. Writing $C_n$ for the expression in their equation (4), the conjecture is

$$
G_n\ge C_n
=\frac{n+3-2H_{n+2}}{4n(n+1)}
(n+1)^{1/n}(n!)^{4/n} f_n(n)^{2/n}
\qquad (n\ge 1).
$$

Here $H_m=\sum_{i=1}^{m}1/i$ is the harmonic sum in equation (5), and $f_n$ is Schläfli’s function as defined in Section II of the paper.

## Where does the bound come from?

Conway and Sloane imagined filling space with congruent regular simplices whose vertices serve as output points. In two dimensions, equilateral triangles tile the plane. In three dimensions, regular tetrahedra leave gaps. The authors proposed that even when the ideal arrangement is impossible, its calculated error should still bound the error of every realizable quantizer from below.

> “the mean-squared error of this hypothetical quantizer should be a lower bound on the error of any quantizer”
>
> — J. H. Conway and N. J. A. Sloane, Section II, p. 108

This makes $n=3$ the first dimension in which the proposed tiling cannot exist.

## Our first proof for $n=3$

We prove that for every positive integer $M$,

$$
M^{2/3}D_3(M)\ge G_3\ge C_3
=\frac{43}{1440}\left(\frac{24(3\arccos(1/3)-\pi)}{\pi}\right)^{2/3}
\approx 0.0778749847.
$$

This proof uses angle sums on the faces of Voronoi cells. It allows arbitrary finite codebooks and measurable assignments. The cells may differ in shape and volume, and the output points need not form a lattice.

## Two Fourier bounds for $n=3$

Lean verifies $G_3\ge 0.077885696494631$ per coordinate. The Fourier approach gives a strict improvement for every $M\ge 1$. We state these results in **per-vector** units, so the benchmark is $3C_3\approx 0.2336249541$.

$$
3M^{2/3}D_3(M)\ \ge\ 3G_3\ \ge\ 0.233657089483893
\ >\ 0.2336570837\ >\ 3C_3.
$$

**Paper 28.5, Theorem 1.1.** The degree-21 proof gives $3G_3\ge 0.233641430047290206$. Start by selecting a well-separated subset of the output points and accounting for the points left out. Group the retained points by the number of nearby competitors. Angular estimates for each group and weighted Poisson summation give a lower bound that holds for every mixture of the groups.

**Paper 28, Theorem 2.2 and Corollary 2.3.** A sharper geometric estimate handles the case of exactly thirteen neighbors. With a new degree-37 polynomial, this gives the stronger bound displayed above. Lean verifies the numerical conclusion of Theorem 2.2 for cubic periodic configurations and the fixed-rate result of Corollary 2.3 for the uniform cube. Here $q_F=3G_3$ and the paper’s total squared error $D_M$ equals $3D_3(M)$. The proof covers arbitrary measurable assignments to at most $M$ outputs.

The degree-37 proof needs no packing assumption. The archive also includes the original degree-29 calculation from Paper 28. Its final two-distance improvement uses the Kepler packing bound as an explicit hypothesis. The additional stationary-process and general infinite-configuration results of the manuscript remain outside this formalization.

## How to verify the proofs

Start with `Introduction.pdf` in the archive. The following files contain the main results.

| Argument | Lean source | Guide |
| --- | --- | --- |
| Angle sums | `ThreeDimensions.lean` | `ThreeDimensions.pdf` |
| Degree-21 Fourier bound | `P285Strict.lean` | `StrictImprovement.md` |
| Degree-37 Fourier bound | `P28Ordinary.lean` | `FourierBound.md` |
| Original degree-29 calculation | `P28Original.lean` | `FourierBound.md` |

With [Lean installed via elan](https://leanprover-community.github.io/get_started.html), extract the archive and run these commands from the directory containing `lakefile.toml`.

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build
lake env lean CheckThree.lean
lake env lean Check285.lean
lake env lean Audit285.lean
lake env lean Check28.lean
lake env lean Audit28.lean
```

The checks give the finite-budget and high-rate statements directly in terms of squared distances on the unit cube. The audits inspect the dependencies of the two Fourier proofs. Lean reports only `propext`, `Classical.choice` and `Quot.sound`.

## Reference

J. H. Conway and N. J. A. Sloane, [“A Lower Bound on the Average Error of Vector Quantizers”](https://doi.org/10.1109/TIT.1985.1056993), *IEEE Transactions on Information Theory*, vol. 31, no. 1, pp. 106–109, January 1985. See p. 107, equations (1), (4) and (5), and Section II, pp. 107–109.
