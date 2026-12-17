# Voronoi facets and dihedral angles in three-dimensional quantization

**Chih Wei Ling** · Working draft of 17 December 2026

[Compare the three proofs](../README.md)

We prove the strongest lower bound of the three manuscripts. For every budget of $N\ge1$ reproduction points and a uniform point in the unit cube, **Theorem 1.1** gives

$$
N^{2/3}D_N\ \ge\ q_3\ >\ 0.233745491716\ >\ C_3.
$$

Here $D_N$ is the infimum of total squared error, and $C_3=0.2336249541074657\ldots$ is the Conway–Sloane benchmark. In per-coordinate units the result gives $G_3=q_3/3>0.0779151639053$.

## Why neighboring tetrahedra matter

A regular tetrahedron can attain equality in the local comparison. But the tetrahedra meeting along a Delaunay edge must fit together. Their dihedral angles sum to $2\pi$, while the angle $\theta=\arccos(1/3)$ of a regular tetrahedron satisfies

$$
5\theta<2\pi<6\theta.
$$

Thus every edge forces some departure from regularity. To improve the quantization bound, we need to measure how much squared error that departure costs.

The proof pairs each Delaunay edge with its dual Voronoi facet. When we sum the tetrahedral inequalities around the edge, the full turn controls the angular terms. Integrating over disks contained in the facet compensates for the remaining negative terms. This converts the geometric incompatibility into a uniform gain in the mean squared error.

## Two bounds from the same angular inequality

| Estimate in Theorem 6.1 | Strict lower bound for $q_3$ |
| --- | ---: |
| Disk estimate on Voronoi facets, Lemma 5.3 | $0.233742353538$ |
| Disk estimate with the local annulus inequality, Lemma 5.4 | $0.233745491716$ |

The disk argument alone proves the strict Conway–Sloane comparison. The second estimate uses an additional packing constraint on neighbors in a spherical shell. Section 7 studies a further restriction on tetrahedra sharing a face. Neither bound in the table requires that additional argument.

## Verification and scope

Section 6 proves the required inequality over a continuous family of tetrahedra by subdividing the parameter domain and bounding each expression with outward-rounded integer arithmetic. The argument allows arbitrarily small positive tetrahedral volumes. Section 8 describes the verification programs for the two estimates.

The separate Fourier formalization establishes the strict Conway–Sloane comparison for the uniform cube. The sharper numerical bounds above belong to the computer-assisted geometric proof.

*The edited manuscript will be added to this folder.*

[Proof 1 · Local geometry](../Proof%201/README.md) · [Proof 2 · Weighted Fourier bounds](../Proof%202/README.md)
