# The Conway–Sloane Conjecture on Vector Quantization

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

## Reference

J. H. Conway and N. J. A. Sloane, [“A Lower Bound on the Average Error of Vector Quantizers”](https://doi.org/10.1109/TIT.1985.1056993), *IEEE Transactions on Information Theory*, vol. 31, no. 1, pp. 106–109, January 1985. See p. 107, equations (1), (4) and (5), and Section II, pp. 107–109.
