# Voronoi facets and dihedral angles in three-dimensional quantization

**Chih Wei Ling** · Working draft of 17 December 2026

[**Read the manuscript (PDF, 32 pages)**](ConwaySloaneLB_n%3D3_3rdproof.pdf) · [Compare the three proofs](../README.md)

We prove the strongest lower bound of the three manuscripts. For a uniform point in the unit cube and any budget of $N\ge1$ reproduction points, **Theorem 1.1** gives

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

## Reproduce the calculations

[Download the verification programs and data](Conway-Sloane-n-3-Third-Verification.zip?raw=true)

Section 8 lists the programs used in the paper. Extract the ZIP and run the following commands from the directory containing `verify.py`. Use Python 3, Node.js and a C++20 compiler supporting signed 128-bit integers. Keep assertions enabled. The programs use only the standard libraries and run independently of Lean.

| Command | Calculation | Strict lower bound for $q_3$ |
| --- | --- | ---: |
| `python3 -B verify.py --disk-only` | Manuscript, disk estimate | $0.233742353538$ |
| `python3 -B verify.py` | Manuscript, full calculation including the annulus estimate | $0.233745491716$ |
| `python3 -B verify_strengthened.py` | Additional disk calculation from the Lean project | $0.233745504293$ |

Each command regenerates the tables and checks the six-dimensional subdivision from its initial box. The two manuscript calculations visit 31,243,409 nodes each. The stronger disk calculation visits 38,901,361. The full manuscript command also checks the arithmetic for Section 7. The local annulus inequality used in Lemma 5.4 is a cited geometric input.

## A stronger disk estimate in Lean 4

[Lean 4 project](Conway-Sloane-n-3-Third-Lean4.zip?raw=true) · [Core axiom audit](AXIOMS.txt) · [Numerical audit](NATIVE-AXIOMS.txt)

Increasing the fixed term in (5.16) from $0.001662$ to $0.0017066$ while retaining the multiplier $0.01084$ gives

$$
q_3 > 0.233745504293.
$$

This disk estimate exceeds both explicit bounds in Theorem 6.1 without using the local annulus inequality. The third command above checks its arithmetic. The first two commands retain the constants printed in the manuscript.

In `optional-native/ReplayFull.lean`, the declarations `theorem_1_1_native` and `theorem_6_1_native` give the manuscript’s main conclusions. The declaration `all_quantizers` gives the stronger result for every positive budget, arbitrary periods, stationary simple processes and deterministic lower cube means under the density assumptions of Theorem 1.1.

The core project proves the mathematical implications of the finite checks. The final application uses 33 computations by `native_decide`, one for the table and 32 for groups of subtrees. These computations also rely on the Lean compiler and runtime. Reproduction instructions are in the Lean archive.

The formalization proves Proposition 4.1 for cubic tori, which suffice for the unrestricted coefficient. The separate shared-face result in Proposition 7.1 falls outside this formalization. Independent human review is pending.

<details>
<summary>Edition and file checksums</summary>

The Lean project records the checksum of an earlier typesetting of the 17 December draft. The posted PDF removes a duplicated disclosure on page 32. The mathematical text, theorem numbers and references are unchanged. The verification ZIP preserves the manuscript’s programs and adds a driver and reference log for the stronger disk calculation.

| File | SHA-256 |
| --- | --- |
| Manuscript | `3232c7ed13bfec8a7fa1662665bd0f88e791b6ec88550c1313d1edc8d456465e` |
| Verification programs | `79fcfd72f11c80616a1e280149d362d5313e8731a9733c325393afcedf40063b` |
| Lean project | `b08d6a56ba6a1e83ae1b822b37134818dfc4fd9ae60d612186d98099f321feb5` |

</details>

[Proof 1 · Local geometry](../Proof%201%20-%20A%20local%20proof%20of%20the%20Conway%E2%80%93Sloane%20bound%20in%20three%20dimensions/README.md) · [Proof 2 · Weighted Fourier bounds](../Proof%202%20-%20Weighted%20Fourier%20bounds%20for%20three-dimensional%20vector%20quantization/README.md)
