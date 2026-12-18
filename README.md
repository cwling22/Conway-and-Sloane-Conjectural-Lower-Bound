# The Conway–Sloane Conjectural Lower Bound for Vector Quantization

**Chih Wei Ling** · Working draft of 17 December 2026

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

## Our results in dimensions 3 through 15

We prove the **strict Conway–Sloane inequality** $G_n > C_n$ for every $3 \le n \le 15$. The bounds hold for arbitrary finite codebooks, even when cells differ in shape and volume. The [three proofs in dimension 3](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/tree/main/Proof%20for%20Conway-Sloane-at%20n%3D3) use different methods. The [fourth paper](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/tree/main/Proof%20of%20the%20Conway%E2%80%93Sloane%20lower%20bound%20in%20dimensions%20four%20through%20fifteen) treats dimensions 4 through 15.

The manuscripts measure total squared error per vector. In the notation above, the corresponding coefficient is $q_n = nG_n$ and the benchmark is $nC_n$. In dimension 3, $3C_3 = 0.2336249541074657\ldots$.

| Manuscript and proof folder | Main bound (total error) | Method | Files |
| --- | --- | --- | --- |
| [Proof 1 · A local proof of the Conway–Sloane bound in three dimensions](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/tree/main/Proof%20for%20Conway-Sloane-at%20n%3D3/Proof%201%20-%20A%20local%20proof%20of%20the%20Conway%E2%80%93Sloane%20bound%20in%20three%20dimensions) | $q_3 > 3C_3 + 10^{-100}$ | Analytical | [PDF](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/blob/main/Proof%20for%20Conway-Sloane-at%20n%3D3/Proof%201%20-%20A%20local%20proof%20of%20the%20Conway%E2%80%93Sloane%20bound%20in%20three%20dimensions/ConwaySloaneLB_n%3D3_1stproof.pdf) · [Lean 4 ZIP](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/raw/refs/heads/main/Proof%20for%20Conway-Sloane-at%20n%3D3/Proof%201%20-%20A%20local%20proof%20of%20the%20Conway%E2%80%93Sloane%20bound%20in%20three%20dimensions/Conway-Sloane-n-3-First-Lean4.zip) |
| [Proof 2 · Weighted Fourier bounds for three-dimensional vector quantization](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/tree/main/Proof%20for%20Conway-Sloane-at%20n%3D3/Proof%202%20-%20Weighted%20Fourier%20bounds%20for%20three-dimensional%20vector%20quantization) | $q_3 > 0.2336570837$ | Computer-assisted Fourier analysis | [PDF](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/blob/main/Proof%20for%20Conway-Sloane-at%20n%3D3/Proof%202%20-%20Weighted%20Fourier%20bounds%20for%20three-dimensional%20vector%20quantization/ConwaySloaneLB_n%3D3_2ndproof.pdf) · [Lean 4 ZIP](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/raw/refs/heads/main/Proof%20for%20Conway-Sloane-at%20n%3D3/Proof%202%20-%20Weighted%20Fourier%20bounds%20for%20three-dimensional%20vector%20quantization/Conway-Sloane-n-3-Second-Lean4.zip) |
| [Proof 3 · Voronoi facets and dihedral angles in three-dimensional quantization](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/tree/main/Proof%20for%20Conway-Sloane-at%20n%3D3/Proof%203%20-%20Voronoi%20facets%20and%20dihedral%20angles%20in%20three-dimensional%20quantization) | $q_3 > 0.233745491716$ | Computer-assisted geometry | [PDF](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/blob/main/Proof%20for%20Conway-Sloane-at%20n%3D3/Proof%203%20-%20Voronoi%20facets%20and%20dihedral%20angles%20in%20three-dimensional%20quantization/ConwaySloaneLB_n%3D3_3rdproof.pdf) · [Lean 4 ZIP](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/raw/refs/heads/main/Proof%20for%20Conway-Sloane-at%20n%3D3/Proof%203%20-%20Voronoi%20facets%20and%20dihedral%20angles%20in%20three-dimensional%20quantization/Conway-Sloane-n-3-Third-Lean4.zip) |
| [The Conway–Sloane quantization bound in dimensions four through fifteen](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/tree/main/Proof%20of%20the%20Conway%E2%80%93Sloane%20lower%20bound%20in%20dimensions%20four%20through%20fifteen) | $q_n > nC_n$ for $4 \le n \le 15$ | Computer-assisted geometry and Fourier analysis | [PDF](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/blob/main/Proof%20of%20the%20Conway%E2%80%93Sloane%20lower%20bound%20in%20dimensions%20four%20through%20fifteen/Conway_Sloane_Dimensions_4_to_15.pdf) · [Lean 4 ZIP](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/raw/refs/heads/main/Proof%20of%20the%20Conway%E2%80%93Sloane%20lower%20bound%20in%20dimensions%20four%20through%20fifteen/Conway-Sloane-n-4-to-15-Lean4.zip) |

All four main results have been formalized in **Lean 4**. The [stronger disk estimate in Proof 3](https://github.com/cwling22/Conway-and-Sloane-Conjectural-Lower-Bound/blob/main/Proof%20for%20Conway-Sloane-at%20n%3D3/Proof%203%20-%20Voronoi%20facets%20and%20dihedral%20angles%20in%20three-dimensional%20quantization/README.md#a-stronger-disk-estimate-in-lean-4) gives $q_3 > 0.233745504293$. In dimension 15, we obtain the sharper bound $G_{15} > (1 + 1.5 \times 10^{-9})C_{15}$.

The numerical checks for Proof 3 and dimensions 13–15 use `native_decide` and also rely on the Lean compiler and runtime. Independent human review is pending.

Our goal is to settle the Conway–Sloane conjecture in all dimensions and to share the key insights behind our proofs with the mathematical community through clear, rigorous talks and manuscripts.

## Reference

J. H. Conway and N. J. A. Sloane, [“A Lower Bound on the Average Error of Vector Quantizers”](https://doi.org/10.1109/TIT.1985.1056993), *IEEE Transactions on Information Theory*, vol. 31, no. 1, pp. 106–109, January 1985. See p. 107, equations (1), (4) and (5), and Section II, pp. 107–109.
