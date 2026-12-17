# Weighted Fourier bounds for three-dimensional vector quantization

**Chih Wei Ling** · [Compare the three proofs](../README.md)

We prove that the optimal fixed-rate quantization coefficient in three dimensions satisfies

$$
q_3>0.2336570837>C_3.
$$

This is **Theorem 1.1** of the manuscript. Here $C_3=0.2336249541074657\ldots$ is the Conway–Sloane value in total squared-error units. For a uniform point in the unit cube and any budget of $N\ge1$ reproduction points, the optimal total mean squared error satisfies $D_N\ge q_3N^{-2/3}$.

## From a ray to a Fourier inequality

Start at a site and follow a ray until it leaves the Voronoi cell. Which neighboring site cuts the ray off first? As the direction varies, the answer partitions the unit sphere into regions. Their areas and numbers of sides constrain how much the neighbors can reduce the error.

Write $\ell(u)$ for the distance to the boundary in direction $u$ from a site $a$ with cell $V_a$. Polar integration gives two different moments of the same function,

```math
\operatorname{vol}(V_a)=\frac13\int_{S^2}\ell(u)^3\,du,
\qquad
\int_{V_a}\lVert x-a\rVert^2\,dx=\frac15\int_{S^2}\ell(u)^5\,du,
```

where $du$ is ordinary surface area. The proof uses the volume constraint to bound the error by a sum over pairs of sites.

Each retained site receives one of two weights according to its local neighbor count. A radial function with nonnegative Fourier transform bounds the pair interaction from below. Weighted Poisson summation then gives a bound that holds for every period and every number of sites in it.

## Where the improvements come from

| Step in the manuscript | Strict lower bound for $q_3$ |
| --- | ---: |
| Sections 2–5 · Degree-21 polynomial | $0.23364143$ |
| Section 6 · Extra angular constraint at thirteen competitors | $0.23365573$ |
| Proposition 6.1 · Degree-29 polynomial | $0.23365692$ |
| Lemma 7.1 and Theorem 7.2 · Packing at two separations | $0.2336570837$ |

The first step already proves the strict Conway–Sloane comparison. The last step recovers part of the loss at short distances. It counts close pairs at two thresholds together, using the fact that isolated pairs can be moved apart in one of two copies of the configuration. Section 8 transfers the resulting estimate to finite codebooks and the limiting coefficient.

## Verification and formalization

The manuscript’s computer-assisted proof uses exact arithmetic to check the angular estimates, radial inequalities and Fourier signs. The geometry explaining why those inequalities suffice is developed in the manuscript.

A separate Lean 4 argument for the uniform cube uses a degree-37 polynomial and gives $q_3\ge0.233657089483893$. It bypasses the packing step in Section 7. The table above follows the written proof.

*The edited manuscript will be added to this folder.*

[Proof 1 · Local geometry](../Proof%201/README.md) · [Proof 3 · Facets and angles](../Proof%203/README.md)
