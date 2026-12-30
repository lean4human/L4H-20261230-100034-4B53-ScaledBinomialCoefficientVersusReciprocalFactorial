# Comparing a scaled binomial coefficient with the reciprocal factorial

## Original statement

For all integers $n\ge1$ and $r\ge0$, $$0\le\frac{1}{r!}-\binom{n-1}{r}n^{-r}\le\frac{r(r+1)}{2n\,r!}.$$

## Source or original work

Weiming Kong states this two sided bound inside the proof of Lemma 2 in a 2026 arXiv preprint on Lev's conjecture and derives it from a product formula.

## Definitions and assumptions

The edition uses the bound for $r\le R_0+1$ with $n$ large, where $r<n$. The statement is made for all $n\ge1$ and all $r\ge0$. When $r\ge n$ the binomial coefficient is zero and the upper bound still holds because $r(r+1)\ge 2n$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On Lev's conjecture on random partial sums in finite abelian groups

https://arxiv.org/pdf/2612.33544v1

Paper 6b335e97735b7ec69de28586 / 13 / root

SHA-256: 30f7a7a938ab5f87a97e87a5f21339713e4330844a0919084c99f50be8e5bac9

Section 3 Quantitative inclusion-exclusion, page 3, proof of Lemma 2, two-sided display after the word Also

Also $$0 \le \frac{1}{r!} - \binom{n - 1}{r} n^{-r} \le \frac{r(r + 1)}{2n\, r!},$$ as follows from the product $\prod_{j=1}^{r}(1 - j/n)$. At order zero the formula is exact.
