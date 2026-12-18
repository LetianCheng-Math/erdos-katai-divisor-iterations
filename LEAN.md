# Lean proof of the mean stopping-time theorem

[**Read the statement in Lean**](DivisorIterations/ErdosKatai.lean#L58) · [Local distribution](DivisorIterations/Distribution.lean) · [Short intervals](DivisorIterations/ShortIntervals.lean) · [Verification log](verification.txt)

For $n\ge 2$ let $K(n)$ be the first time repeated application of the divisor-counting function reaches 2. Let $L(x)$ be the first time repeated natural logarithms give a value strictly below 1. The unconditional theorem `EK.erdos_katai_explicit` states

$$
\lim_{x\to\infty}
\frac{1}{xL(x)}\sum_{n=2}^{\lfloor x\rfloor}K(n)=1.
$$

The statement expands both minima in terms of standard Lean and mathlib operations. It has no parameters, hypotheses or project-specific definitions. [Orbit](DivisorIterations/Orbit.lean) proves that the first hit exists, including zero steps at 2. [LogStar](DivisorIterations/LogStar.lean) verifies the strict stopping rule, including equality at a logarithmic threshold. The sum in the final statement starts at 2.

## Results

| Declaration in `EK` | What it proves |
| --- | --- |
| [`erdos_katai_explicit`](DivisorIterations/ErdosKatai.lean#L58) | The limit above for real $x$ with both stopping times expanded |
| [`erdos_katai`](DivisorIterations/ErdosKatai.lean#L9) | The integer endpoint version of the conjecture |
| [`real_mean_error`](DivisorIterations/ErdosKatai.lean#L17) | The additive error $O(1+\log\log(L(x)+10))$ with denominator $x$ |
| [`uniform_moments`](DivisorIterations/ErdosKatai.lean#L12) | Equation (1) of the draft for **every fixed real** $p>0$ |
| [`density_one`](DivisorIterations/Density.lean) | For every $\varepsilon>0$, the proportion with $\lvert K(n)/L(n)-1\rvert\ge\varepsilon$ tends to zero |
| [`short_interval_distribution`](DivisorIterations/ShortIntervals.lean) | Lemma 3 with total mass, variation and exponential tail bounds, for intervals of length at least $X^{1/3}$ |
| [`local_distribution`](DivisorIterations/Distribution.lean) | The good set and finite block cover that imply Proposition 2 |

[Reduction](DivisorIterations/Reduction.lean) isolates the implication from the local estimate to the mean. [Distribution](DivisorIterations/Distribution.lean) proves its premise. [ErdosKatai](DivisorIterations/ErdosKatai.lean) combines the two, so none of the results in the table assumes an estimate on the divisor function.

## Sections 3–4 in Lean

1. [Sieve](DivisorIterations/Sieve.lean), [Rough](DivisorIterations/Rough.lean) and [SieveSize](DivisorIterations/SieveSize.lean) give the finite Selberg weights, the exact quadratic form, the rounding error on an interval, and the lower bound on the normalizing sum. A prescribed divisor can stay in the count throughout.
2. [Mertens](DivisorIterations/Mertens.lean) uses Chebyshev's bound for $\vartheta$ to prove $\sum_{p\le x}1/p\le\log\log x+10$. The coefficient of $\log\log x$ is essential. [Prefix](DivisorIterations/Prefix.lean), [Rankin](DivisorIterations/Rankin.lean) and [Local](DivisorIterations/Local.lean) give a pointwise bound before summing over the prime ranges.
3. [Poisson](DivisorIterations/Poisson.lean) proves a finite second-moment estimate by telescoping. This controls the cost of using the largest weight on each block. [Tails](DivisorIterations/Tails.lean), [Weights](DivisorIterations/Weights.lean) and [ShortIntervals](DivisorIterations/ShortIntervals.lean) also prove the stronger exponential tail statement on the integer line. The same weights work for every interval at scale $X$.
4. [Assembly](DivisorIterations/Assembly.lean), [Blocks](DivisorIterations/Blocks.lean) and [Bands](DivisorIterations/Bands.lean) keep separate bounds on discarded points and the mass of the interval cover. [DivisorBound](DivisorIterations/DivisorBound.lean), [Multiplier](DivisorIterations/Multiplier.lean) and [Roots](DivisorIterations/Roots.lean) sum those bounds over the remaining arithmetic parameters.
5. [Distribution](DivisorIterations/Distribution.lean) adds the large-square exception. [Transfer](DivisorIterations/Transfer.lean) turns the resulting cover into the estimate for all nonnegative test functions.

The proof uses every positive integer band $r$ and a cutoff $\exp((\log X)/(64r))$. It allows an empty remainder, so the short-interval count holds even for $u\le X^{1/8}$. The cover proof uses the second moment directly. The stronger exponential tail for Lemma 3 is checked separately. See the [proof review](AUDIT.md) for the comparison with the paper.

## The iteration and its scope

[Worst](DivisorIterations/Worst.lean) proves the two-step contraction and the resulting uniform estimate for $K(Bv)$. [Counting](DivisorIterations/Counting.lean), [Squares](DivisorIterations/Squares.lean), [PrimeSums](DivisorIterations/PrimeSums.lean), [Omega](DivisorIterations/Omega.lean) and [Terminal](DivisorIterations/Terminal.lean) prove the estimates used at the final scale. [Excess](DivisorIterations/Excess.lean), [Iteration](DivisorIterations/Iteration.lean) and [Mean](DivisorIterations/Mean.lean) carry out the induction, control large multipliers and prove the limit. The auxiliary excess bound for $B=1$ has decay $e^{-k^2/24}$, sufficient for the conclusions of Theorem 1.

**The separate maximum theorem in Section 6 is only partially formalized.** [Inverse](DivisorIterations/Inverse.lean) and [Heavy](DivisorIterations/Heavy.lean) verify the split preimage, the propagation of large prime factors with multiplicity, peak selection and recurrence bounds. The global chain estimates and the final inversion remain on paper. No part of the sharp maximum theorem is required for the mean.

## Reproduce

The toolchain is Lean 4.35.0-rc2. [Lake](lakefile.toml) pins mathlib at [0653561](https://github.com/leanprover-community/mathlib4/commit/065356127b1dc0016f66b7283ce0ce2c4055aa55).

The [recorded run](verification.txt) passed all 36 module replays and all 54 axiom checks. The local `Mathlib` source tree matched Git tree `af29b290634fdec5b977c3476f2fb7d633b6c6d8` at that revision. The mathlib manifest and toolchain file matched as well.

```sh
lake update
lake exe cache get
lake build
lake env python3 recheck.py --replay
python3 verify.py
```

The audit used the installed compiler with a prebuilt mathlib on `LEAN_PATH`. [recheck.py](recheck.py) compiles all 36 project files in a fresh directory with warnings treated as errors. It checks the 54 axiom reports against `propext`, `Classical.choice` and `Quot.sound`. The optional `--replay` step uses `leanchecker` to replay the compiled project declarations against their imports. [verify.py](verify.py) runs the independent finite checks with Python 3.10 or later.
