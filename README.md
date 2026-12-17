# cwling22’s Proof of the Conway–Sloane Lower Bound for n = 3

> **Work in progress** · Lean 4.37.0 and Mathlib v4.37.0
>
> The case **$n=3$** is proved in Lean. The conjecture for every positive dimension remains open in this project.

[One-page introduction](Introduction.pdf) · [Proof in Lean](ThreeDimensions.lean) · [Proof note](ThreeDimensions.pdf) · [Verification](#verify-the-results)

## What is the least error a quantizer can achieve?

A vector quantizer represents each input by one of a finite set of output points. For a source uniform on the unit cube in $\mathbb R^n$, let $D_n(M)$ be the infimum of the mean squared error **per coordinate** when at most $M$ outputs are available. At fixed dimension, the high-rate quantization constant is

$$
G_n=\lim_{M\to\infty} M^{2/n}D_n(M)
=\inf_{0<|A|<\infty}\frac{|A|^{2/n}}{n}
\int_{[0,1]^n}\min_{a\in A}\lVert x-a\rVert^2\,dx .
$$

Here $A$ ranges over finite subsets of $\mathbb R^n$. The [formalization](ConwaySloane.lean) proves the equality and covers arbitrary measurable assignments to the outputs. The cells may differ in shape and volume.

Conway and Sloane proposed a lower bound $G_n\ge C_n$ for every positive integer $n$. The number $C_n$ is the right-hand side of [equation (4) of their 1985 paper](https://doi.org/10.1109/TIT.1985.1056993). Their calculation uses a hypothetical tiling by regular simplices. The inequality makes sense even in dimensions where those simplices cannot tile space.

## The theorem in dimension three

For **every** positive output budget $M$, Lean proves

$$
M^{2/3} D_3(M)\ \ge\ G_3\ \ge\ C_3
=\frac{43}{1440}\left(\frac{24\bigl(3\arccos(1/3)-\pi\bigr)}{\pi}\right)^{2/3}
\approx 0.0778749847.
$$

The result applies to every nonempty finite codebook, including nonlattice configurations. In the per-vector convention, the benchmark is $3C_3\approx 0.2336249541$. The formal proof uses the exact expression.

```lean
import ThreeDimensions

open ConwaySloane

example : lowerBound 3 ≤ G 3 := conjectureThree

example (M : ℕ) (hM : 0 < M) : lowerBound 3 ≤ scaledOptimal 3 M :=
  lowerBound_three_le_scaledOptimal M hM

#print axioms conjectureThree
```

**How the proof works.** The angle-sum argument starts with an arbitrary finite codebook and passes to a periodic configuration. It integrates over Voronoi cells using signed cones, relates the resulting angular measures on consecutive faces, and bounds the moments that enter the distortion. The last step recovers the exact constant above. See the [five-page proof note](ThreeDimensions.pdf) and the [module guide](GUIDE.md#reading-the-dimension-three-proof).

## Other results and open steps

| Question | Status in this project |
| --- | --- |
| What are $C_1$ and $C_2$? | Lean evaluates them as $1/12$ and $5\sqrt{3}/108$. The classical optimality results in these dimensions are separate. |
| Can a different argument prove $3G_3>0.23364143$? | [Partially formalized](StrictImprovement.md). Two hypotheses remain. |
| What happens as the dimension grows? | Lean proves the expansion of $C_n/B_n$. The eventual strict bound assumes the expansion of $G_n/B_n$. |
| Does $G_n\ge C_n$ hold for every $n\ge1$? | Open here. The project makes no claim of optimality for the body-centered cubic lattice. |

### A second proof in progress

The second approach uses the number of nearby competitors to divide retained sites into two classes. It estimates the angular contribution of each class and then applies a weighted Poisson summation inequality. Its proposed strict improvement, in **per-vector** units, is

$
3G_3 > 0.23364143 > 3C_3.
$

Lean proves the right-hand inequality. The [left-hand inequality](P285Conclusion.lean) still requires a geometric estimate for periodic configurations and a proof of the radial certificates for the two profiles. The [progress report](StrictImprovement.md) distinguishes the Lean proofs from the separate rational-arithmetic checks.

### Why the asymptotic comparison is conditional

Write $B_n$ for the sphere bound and $\gamma$ for Euler’s constant. [AppendixC.lean](AppendixC.lean) proves

$$
\frac{C_n}{B_n}=1+\frac{2(1-\gamma)}n-\frac{2(\log n)^2}{n^2}
+O\!\left(\frac{\log n}{n^2}\right).
$$

If the separate hypothesis [`GExpansion`](AsymptoticComparison.lean) holds,

$$
\frac{G_n}{B_n}=1+\frac{2(1-\gamma)}n+
O\!\left(\frac{\log n\,\log\log n}{n^2}\right),
$$

then [LargeDimensions.lean](LargeDimensions.lean) proves that $n^2(G_n-C_n)/(B_n(\log n)^2)$ tends to $2$. This gives $G_n>C_n$ for all sufficiently large $n$. The expansion of $G_n/B_n$ remains to be proved. The three-dimensional proof is independent of it. [Read the asymptotic proof note](LargeDimensions.pdf).

## Verify the results

Install [Lean via elan](https://leanprover-community.github.io/get_started.html). From the repository root, run

```sh
lake exe cache get
lake build
lake env lean CheckThree.lean
lake env lean Verify.lean
lake env lean Check285.lean
lake env lean Replay.lean
```

For just the three-dimensional theorem, run `lake build ThreeDimensions` followed by `lake env lean CheckThree.lean`. The [verification records](verification/) show the standard dependencies `propext`, `Classical.choice` and `Quot.sound`. The replay script rechecks the project libraries against the pinned dependencies. For the supplementary checks, run `python3 -B checks/verify.py` with Python 3.10 or later.

[Detailed module guide and references](GUIDE.md) · [Lean version](lean-toolchain) · [Dependency pins](lake-manifest.json)
