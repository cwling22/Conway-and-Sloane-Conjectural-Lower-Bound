# Weighted Fourier bounds for three-dimensional vector quantization

**Chih Wei Ling** · Working draft of 17 December 2026

[Read the manuscript (PDF, 24 pages)](ConwaySloaneLB_n%3D3_2ndproof.pdf) · [Compare the three proofs](../README.md)

We prove that the optimal fixed-rate quantization coefficient in three dimensions satisfies

$$
q_3>0.2336570837>C_3.
$$

This is **Theorem 1.1** of the manuscript. Here $C_3=0.2336249541074657\ldots$ is the Conway–Sloane value in total squared-error units. For a uniform point in the unit cube and any budget of $N\ge1$ reproduction points, the optimal total mean squared error satisfies $D_N\ge q_3N^{-2/3}$.

## From a ray to a Fourier inequality

Start at a site and follow a ray until it leaves the Voronoi cell. Which neighboring site cuts the ray off first? As the direction varies, the answer partitions the unit sphere into regions. Their areas and numbers of sides constrain how much the neighbors can reduce the error.

Let $\ell(u)$ be the distance from the site $a$ to the boundary of its Voronoi cell $V_a$ in direction $u$. Write $du$ for surface area measure on the unit sphere. Polar integration gives the cell volume

$$
\mathrm{vol}(V_a) = \frac{1}{3}\int_{S^2} \ell(u)^3\,du.
$$

The same calculation gives the cell’s contribution to the total squared error,

$$
\int_{V_a} \Vert x-a\Vert^2\,dx = \frac{1}{5}\int_{S^2} \ell(u)^5\,du.
$$

The proof uses the volume constraint to bound the error by a sum over pairs of sites.

Each retained site receives one of two weights according to its local neighbor count. A radial function with nonnegative Fourier transform bounds the pair interaction from below. Weighted Poisson summation then gives a bound that holds for every period and every number of sites in it.

## Where the improvements come from

| Step in the manuscript | Strict lower bound for $q_3$ |
| --- | ---: |
| Sections 2–5 · Degree-21 polynomial | $0.23364143$ |
| Section 6 · Extra angular constraint at thirteen competitors | $0.23365573$ |
| Proposition 6.1 · Degree-29 polynomial | $0.23365692$ |
| Lemma 7.1 and Theorem 7.2 · Packing at two separations | $0.2336570837$ |

The first step already proves the strict Conway–Sloane comparison. The last step recovers part of the loss at short distances. It counts close pairs at two thresholds together, using the fact that isolated pairs can be moved apart in one of two copies of the configuration. Section 8 transfers the resulting estimate to finite codebooks and the limiting coefficient.

## Reproduce the calculations

[Download the Python verification programs and data](Conway-Sloane-n-3-Second-Verification.zip?raw=true)

The computational supplement on page 19 explains which inequalities the programs check. Extract the ZIP into its own directory and run the commands below from the directory containing `verify.py`. Use Python 3.10 or later with assertions enabled.

The short calculation checks Sections 2–5 using only the Python standard library. It already gives $q_3>0.23364143$.

```sh
python3 -B verify.py --short
```

The full calculation includes the short one, both refinements in Section 6 and the two-distance improvement in Section 7. It uses SymPy for an additional polynomial check.

```sh
python3 -m pip install -r requirements.txt
python3 -B verify.py
```

The final line of a successful run reads `PASS all Fourier thresholds and remaining arithmetic for the paired increment.` The driver regenerates the intermediate data in temporary directories. The geometric reduction, the application of the Kepler theorem and the passage to finite codebooks are explained in the manuscript. Both Python commands run independently of Lean.

## Lean 4 formalization

[Lean 4 project](Conway-Sloane-n-3-Second-Lean4.zip?raw=true) · [Theorem statements and axiom audit](AXIOMS.txt)

In `Second.lean`, `ConwaySloane.Second.theorem_1_1` gives the manuscript’s main inequality for every positive budget and identifies the limit with $q_3$. The project includes two ways to reach the numerical bound.

- **Section 7.** The degree-29 argument uses the Kepler packing theorem cited in the manuscript. The formal statement `degree29_paired` takes the required periodic packing bound as the explicit hypothesis `Paper28.CubicKepler`.
- **Alternative in the abstract.** The degree-37 argument gives $q_3\ge 0.233657089483893$ without a packing hypothesis. This is the route used for `theorem_1_1`. The stronger statement `theorem_1_1_full` also gives the per-coordinate improvement and the spatial formulations related to Corollary 8.1.

The verification ZIP above repackages the original Python programs and numerical data with installation instructions and file checksums. Its ZIP checksum differs from the original supplement checksum recorded in the Lean project. To compare the three sets of polynomial coefficients, profile data and parameters, run the following command from the extracted Lean project, supplying the directory containing `verify.py`.

```sh
python3 CompareInputs.py /path/to/extracted/verification
```

[Proof 1 · Local geometry](../Proof%201%20-%20A%20local%20proof%20of%20the%20Conway%E2%80%93Sloane%20bound%20in%20three%20dimensions/README.md) · [Proof 3 · Facets and angles](../Proof%203%20-%20Voronoi%20facets%20and%20dihedral%20angles%20in%20three-dimensional%20quantization/README.md)
