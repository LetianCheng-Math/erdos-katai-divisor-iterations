# Mean and maximal stopping times for the divisor function

**Letian Cheng** · Research draft · December 2026

[Paper](divisor-iterations.pdf) · [LaTeX](divisor-iterations.tex) · [Proof review](AUDIT.md) · [Lean scope and build](LEAN.md) · [Finite checks](verify.py) · [Sources](NOTES.md)

Start with an integer above 1. Replace it by its number of positive divisors until it reaches 2. Let $K(n)$ count the steps. For example, $12 \to 6 \to 4 \to 3 \to 2$ takes four steps.

In the [last paragraph of their 1969 paper, p. 274](https://fq.math.ca/Scanned/7-3/erdos.pdf#page=8), Paul Erdős and Imre Kátai conjectured that the mean grows like the number of successive natural logarithms needed to drop below 1. Write $L(x)$ for this iterated logarithm.

**Lean 4 verifies the mean conjecture unconditionally.** The [expanded theorem](DivisorIterations/ErdosKatai.lean#L58) defines both stopping times directly as minima. It includes all integers from 2 through the floor of a real endpoint. [Verification details](LEAN.md) explain how to check the proof.

## Results

**Theorem 1** gives the mean with leading coefficient one.

$$
\frac{1}{x}\sum_{2\le n\le x} K(n)
= L(x)+O(1+\log\log(L(x)+10)).
$$

The same argument bounds every fixed absolute moment of the deviation on each interval of at least $\sqrt{x}$ consecutive integers in $[1,2x]$. In particular, $K(n)/L(n)$ tends to 1 in natural density.

**Theorem 5** gives the longest stopping time up to a bounded error. With $\rho=(1+\sqrt{5})/2$,

$$
\max_{2\le n\le x}K(n)
=\frac{\log\log\log x}{\log\rho}+O(1).
$$

For the mean, two steps send a squarefree integer to one plus its number of distinct prime factors. Section 2 extends this observation to arbitrary integers with a multiplier. Sections 3–5 bound the resulting distribution on short intervals and control the error through a growing number of iterations. Section 6 treats the maximum separately by following chains backwards.

## Status and reproduction

The formal proof includes the [short-interval estimates](DivisorIterations/ShortIntervals.lean), the [block cover](DivisorIterations/Distribution.lean), [Theorem 1](DivisorIterations/ErdosKatai.lean) and its [natural density corollary](DivisorIterations/Density.lean). The separate maximum result, Theorem 5, has a paper proof and several verified lemmas. Its full asymptotic is still outside the Lean proof.

For the Lean build and kernel replay, see [LEAN.md](LEAN.md).

Run `python verify.py` with Python 3.10 or newer. No external packages are required. To rebuild the paper, run `pdflatex divisor-iterations.tex` twice in this directory.
