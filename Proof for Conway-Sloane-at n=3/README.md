# Three proofs of the Conway–Sloane lower bound in dimension three

**Chih Wei Ling** · Working draft of 17 December 2026

We present three independent proofs of the Conway–Sloane conjectural lower bound in dimension three, each using a different mathematical approach. All three main results have been formalized in Lean 4.

**Proof 1.** [A local proof of the Conway–Sloane bound in three dimensions](Proof%201%20-%20A%20local%20proof%20of%20the%20Conway%E2%80%93Sloane%20bound%20in%20three%20dimensions/ConwaySloaneLB_n%3D3_1stproof.pdf)<br>
*Purely analytical proof · PDF, 15 pages*

**Proof 2.** [Weighted Fourier bounds for three-dimensional vector quantization](Proof%202%20-%20Weighted%20Fourier%20bounds%20for%20three-dimensional%20vector%20quantization/ConwaySloaneLB_n%3D3_2ndproof.pdf)<br>
*Fourier-analytic approach · PDF, 24 pages*

**Proof 3.** [Voronoi facets and dihedral angles in three-dimensional quantization](Proof%203%20-%20Voronoi%20facets%20and%20dihedral%20angles%20in%20three-dimensional%20quantization/ConwaySloaneLB_n%3D3_3rdproof.pdf)<br>
*Computer-assisted geometric proof · PDF, 32 pages*

We prove that the optimal fixed-rate quantization coefficient in three dimensions is **strictly greater than the regular-tetrahedron value proposed by Conway and Sloane**. The gap holds for arbitrarily large codebooks, with no restriction on the shapes or volumes of the cells.

## The common theorem

Let $D_N$ be the infimum of the expected total squared error for a uniform point in the unit cube, using at most $N$ reproduction points anywhere in $\mathbb R^3$. For every positive integer $N$,

$$
N^{2/3}D_N \ \ge\ q_3
:= \lim_{m\to\infty}m^{2/3}D_m
= \inf_{m\ge 1}m^{2/3}D_m
\ >\ C_3.
$$

Here $\Omega=3\arccos(1/3)-\pi$ is the solid angle at a vertex of a regular tetrahedron, and

$$
C_3=\frac{43}{120}\left(\frac{3\Omega}{\pi}\right)^{2/3}
=0.2336249541074657\ldots .
$$

The three manuscripts use **total squared error per vector**. In the per-coordinate convention of the [repository introduction](../README.md), the optimum is $G_3=q_3/3$ and the benchmark in [Conway and Sloane, equation (4)](https://doi.org/10.1109/TIT.1985.1056993) is $C_3/3$.

## Three ways to prove strictness

| Manuscript | Main bound, in total-error units | Method |
| --- | --- | --- |
| [Proof 1 · A local proof](Proof%201%20-%20A%20local%20proof%20of%20the%20Conway%E2%80%93Sloane%20bound%20in%20three%20dimensions/README.md) | $q_3>C_3+10^{-100}$ | Analytical |
| [Proof 2 · Weighted Fourier bounds](Proof%202%20-%20Weighted%20Fourier%20bounds%20for%20three-dimensional%20vector%20quantization/README.md) | $q_3>0.2336570837$ | Computer-assisted |
| [Proof 3 · Voronoi facets and dihedral angles](Proof%203%20-%20Voronoi%20facets%20and%20dihedral%20angles%20in%20three-dimensional%20quantization/README.md) | $q_3>0.233745491716$ | Computer-assisted |

A regular tetrahedron has dihedral angle $\theta=\arccos(1/3)$. Five such angles fall short of a full turn and six exceed it. This rules out a tiling by regular tetrahedra. The harder question is whether a sequence of increasingly complicated quantizers could approach the error of that hypothetical tiling.

**Proof 1** finds an obstruction in a single Voronoi polygon. A local estimate involving at most 38 sites survives averaging over the entire configuration. This gives a fully analytical proof, including an explicit gap.

**Proof 2** starts with a ray from a site and asks which neighbor first cuts it off. A weighted Fourier inequality converts the resulting information about pairs of sites into a lower bound for the mean squared error.

**Proof 3** uses the full turn around each Delaunay edge to measure how much the incident tetrahedra must depart from regularity. Integrals over the corresponding Voronoi facets give the strongest of the three bounds.

Proofs 1 and 3 share a signed divergence identity. They use the angle obstruction in different ways. Proof 2 takes a separate Fourier approach.

## What remains open

The [Lean formalization of Proof 3](Proof%203%20-%20Voronoi%20facets%20and%20dihedral%20angles%20in%20three-dimensional%20quantization/README.md#a-stronger-disk-estimate-in-lean-4) strengthens the disk estimate beyond the manuscript’s two bounds. Together with the upper bound from the body-centered cubic lattice, it gives

$$
0.233745504293 < q_3 \le \frac{19}{64\sqrt[3]{2}}
=0.2356298436\ldots .
$$

The strict Conway–Sloane comparison leaves open whether the body-centered cubic lattice minimizes the error among all arrangements.

[Dimensions 4 through 15](../A%20proof%20of%20the%20Conway%E2%80%93Sloane%20lower%20bound%20in%20dimensions%20four%20through%20fifteen/README.md)
