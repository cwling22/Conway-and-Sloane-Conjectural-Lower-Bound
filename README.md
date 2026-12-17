# The Conway–Sloane Conjecture on Vector Quantization

**Work in progress**

This project is our continuing effort to prove the full Conway–Sloane conjecture for every positive integer $n$. In this first release, we present our proof for **$n=3$**, formally verified in **Lean 4**.

Conway and Sloane conjectured that $G_n \geq C_n$, where $G_n$ is the optimal high-rate mean squared error per coordinate after normalization and $C_n$ is the lower bound proposed in equation (4) of their [1985 paper](https://doi.org/10.1109/TIT.1985.1056993).

## Our first result

For a source uniformly distributed on the unit cube, let $D_3(M)$ be the infimum of the mean squared error per coordinate over all quantizers with at most $M$ output points. We prove that for every positive integer $M$,

$$
M^{2/3}D_3(M) \geq G_3 \geq C_3 \approx 0.0778749847.
$$

The proof allows arbitrary finite codebooks and measurable assignments. The cells may differ in shape and volume, and the output points need not form a lattice.

[**Download the Lean 4 proof and accompanying notes for n = 3**](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/raw/refs/heads/main/Conway-Sloane-n%20equal%203-Lean4.zip)

## How to verify the proof

The archive includes a one-page introduction (`Introduction.pdf`), a proof outline (`ThreeDimensions.pdf`) and the Lean source. The main theorem is `ConwaySloane.conjectureThree` in `ThreeDimensions.lean`.

With [Lean installed via elan](https://leanprover-community.github.io/get_started.html), extract the archive and run these commands from the directory containing `lakefile.toml`.

```sh
lake exe cache get
lake build ThreeDimensions
lake env lean CheckThree.lean
```
