# The Conway–Sloane Conjecture on Vector Quantization

**Work in progress**

Our continuing goal is to prove the Conway–Sloane conjecture for every positive integer $n$. In dimension three we have a Lean 4 proof by angle sums and stronger estimates from Fourier analysis. The results apply to arbitrary finite codebooks and measurable assignments for the uniform cube.

## Download one proof at a time

Each ZIP is a standalone Lean 4 project with its own one-page introduction, source files, build instructions and verification records. The Fourier bounds below are in per-vector units, with $3C_3\approx 0.2336249541$.

| Download for $n=3$ | Unconditional result | Main Lean file |
| --- | --- | --- |
| [Paper 29B · Angle sums](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/raw/refs/heads/main/Conway-Sloane-n%20equal%203-Lean4.zip) | $G_3\ge C_3$ | `ThreeDimensions.lean` |
| [Paper 28.5 · Degree 21](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/raw/refs/heads/main/Conway-Sloane-n%20equal%203-Paper28.5-degree21-Lean4.zip) | $3G_3\ge 0.233641430047290206$ | `P285Strict.lean` |
| [Paper 28 · Original degree 29](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/raw/refs/heads/main/Conway-Sloane-n%20equal%203-Paper28-degree29-Lean4.zip) | $3G_3\ge 0.2336569288555623$ | `P28Original.lean` |
| [Paper 28 · Alternative degree 37](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/raw/refs/heads/main/Conway-Sloane-n%20equal%203-Paper28-degree37-Lean4.zip) | $3G_3\ge 0.233657089483893$ | `P28Ordinary.lean` |

The degree-29 project also proves $3G_3\ge 0.2336570837021$ **assuming** the periodic Kepler packing bound. The degree-37 proof reaches the higher threshold without that hypothesis. Each project includes its own copy of any shared lemmas. You can build any one of them on its own.

**Separate asymptotic work.** [Download the large-dimension project](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/raw/refs/heads/main/Conway-Sloane-large-dimensions-Lean4.zip). Lean verifies the expansion of the conjectured constant relative to the sphere bound. The implication for all sufficiently large $n$ assumes the proposed expansion of $G_n/B_n$.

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

## The Fourier results for $n=3$

Lean verifies $G_3\ge 0.077885696494631$ per coordinate. The Fourier approach gives a strict improvement for every $M\ge 1$. We state these results in **per-vector** units, so the benchmark is $3C_3\approx 0.2336249541$.

$$
3M^{2/3}D_3(M)\ \ge\ 3G_3\ \ge\ 0.233657089483893
\ >\ 0.2336570837\ >\ 3C_3.
$$

**Paper 28.5, Theorem 1.1.** The degree-21 proof gives $3G_3\ge 0.233641430047290206$. Start by selecting a well-separated subset of the output points and accounting for the points left out. Group the retained points by the number of nearby competitors. Angular estimates for each group and weighted Poisson summation give a lower bound that holds for every mixture of the groups.

**Paper 28, Theorem 2.2 and Corollary 2.3.** A sharper geometric estimate handles the case of exactly thirteen neighbors. With a new degree-37 polynomial, this gives the stronger bound displayed above. Lean verifies the numerical conclusion of Theorem 2.2 for cubic periodic configurations and the fixed-rate result of Corollary 2.3 for the uniform cube. Here $q_F=3G_3$ and the paper’s total squared error $D_M$ equals $3D_3(M)$. The proof covers arbitrary measurable assignments to at most $M$ outputs.

The original degree-29 calculation and the new degree-37 proof have separate projects and separate checks. The stationary-process and general infinite-configuration assertions in Paper 28 remain outside this formalization.

## How to verify a proof

Install [Lean via elan](https://leanprover-community.github.io/get_started.html). Extract the chosen ZIP into its own directory and run these commands next to `lakefile.toml`.

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build
lake env lean ReplaySelected.lean
```

The project README gives the commands for the mathematical statements and dependency checks. The `verification` directory contains the outputs for comparison. Each dimension-three ZIP includes `Introduction.pdf`.

## Reference

J. H. Conway and N. J. A. Sloane, [“A Lower Bound on the Average Error of Vector Quantizers”](https://doi.org/10.1109/TIT.1985.1056993), *IEEE Transactions on Information Theory*, vol. 31, no. 1, pp. 106–109, January 1985. See p. 107, equations (1), (4) and (5), and Section II, pp. 107–109.
