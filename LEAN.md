# Lean verification

The [review entry point](DivisorIterations.lean) imports the project, displays the main propositions and prints axiom reports. The result for the mean is a **conditional reduction**. The maximum has several checked lemmas and no formal theorem giving its asymptotic.

## What remains

[Reduction.lean](DivisorIterations/Reduction.lean) defines `EK.LocalDistribution`. For all sufficiently large $X$, put $Y=\log\log X$. Uniformly over integers $1\le B\le Y$ and intervals $I$ of at least $\sqrt X$ consecutive positive integers in $[1,2X]$, it asks for a subset $G$ such that

1. $d(Bv)>2$ on $G$.
2. At most $A|I|Y^{-1/3}$ integers lie outside $G$.
3. The fibers of $v\mapsto d_2(Bv)$ on $G$ are bounded by a finite weighted family of blocks at scale $Y$, with total cost at most $AB|I|$.

Here $A$ is absolute. A block with factor $b$, interval $J$ and weight $w$ contributes $w$ at each integer $bj$ for $j\in J$. Its cost is $wb|J|$. The definition uses no stopping times. The proof in Sections 3–4 of the [paper](divisor-iterations.pdf) constructs this family. The [review](AUDIT.md) spells out the weights.

The Lean proof of this input is still missing. It requires the interval sieve estimate with its error, the tilted prime reciprocal estimate with the correct leading coefficient, the Poisson bounds, and the assembly and summation of the shifted blocks. The elementary reciprocal estimate in `PrimeSums.lean` suffices at the terminal scale only.

## What follows in Lean

The final theorems take `h : EK.LocalDistribution` as an ordinary hypothesis. No axiom asserting it is added.

| Declaration in `EK` | Conclusion |
| --- | --- |
| `moments_of_local` | Uniform bound for the sum of $\lvert K(n)-L(x)\rvert^p$ over every allowed interval, for each real $p>0$ |
| `mean_of_local` | The mean divided by $L(n)$ tends to one through integer endpoints |
| `real_mean_error_of_local` | Equation (2) with real $x$, sum through $\lfloor x\rfloor$, denominator $x$ and error $O(1+\log\log(L(x)+10))$ |
| `real_mean_of_local` | The ratio in (2) tends to one as real $x$ tends to infinity |

The elementary and analytic arguments below are proved in Lean without the local distribution hypothesis, except for the explicit inputs to the iteration.

| Sources | Scope |
| --- | --- |
| [Orbit](DivisorIterations/Orbit.lean), [LogStar](DivisorIterations/LogStar.lean) | Actual divisor count, first hit of 2, squarefree and multiplier identities, exact first logarithm below 1 |
| [Sieve](DivisorIterations/Sieve.lean) | Finite Möbius inversion, normalization, absolute weight bound, diagonalization and the exact $1/G_z$ main term |
| [Transfer](DivisorIterations/Transfer.lean) | From a finite block cover to the inequality for every nonnegative test function |
| [Worst](DivisorIterations/Worst.lean) | Two-step contraction by $2/3$ above a fixed threshold and the uniform bound on $K(Bv)$ |
| [Counting](DivisorIterations/Counting.lean), [Squares](DivisorIterations/Squares.lean), [PrimeSums](DivisorIterations/PrimeSums.lean), [Omega](DivisorIterations/Omega.lean), [Terminal](DivisorIterations/Terminal.lean) | Square-divisor and prime-factor estimates, the deterministic terminal inequality and the union bound. `final_scale` in [Reduction](DivisorIterations/Reduction.lean) gives exceptional proportion at most $56 e^{-u/6}$ for $u\ge6$ |
| [Excess](DivisorIterations/Excess.lean), [Iteration](DivisorIterations/Iteration.lean), [Mean](DivisorIterations/Mean.lean) | Truncation, large multipliers, induction on $L$, moment bounds and integer limit under the intermediate `Estimates` structure. [Reduction](DivisorIterations/Reduction.lean) derives it from the single remaining input. The auxiliary normalized excess for $B=1$ uses $e^{-k^2/24}$, sufficient for (1) and (2) |
| [Inverse](DivisorIterations/Inverse.lean), [Heavy](DivisorIterations/Heavy.lean) | Split preimages, propagation of large prime factors counted with multiplicity, peak selection and two bounds for recurrences with linear errors |

For the maximum, assembling the chains, bounding the size of the constructed preimages, controlling the initial data and losses uniformly at the chosen peak, and inverting the height bounds remain on paper. The natural density corollary is also on paper.

## Reproduce

The toolchain is Lean 4.35.0-rc2. [Lake](lakefile.toml) pins mathlib at [0653561](https://github.com/leanprover-community/mathlib4/commit/065356127b1dc0016f66b7283ce0ce2c4055aa55).

```sh
lake update
lake exe cache get
lake build
lake env python3 recheck.py
python3 verify.py
```

The audit run used the installed Lean compiler and a prebuilt mathlib on `LEAN_PATH`. It ran [recheck.py](recheck.py) with a fresh directory for every project build. The script compiles all 17 Lean files with warnings treated as errors. It checks the 25 printed axiom reports against `propext`, `Classical.choice` and `Quot.sound`. This checks the declarations with their stated hypotheses. It cannot discharge those hypotheses. The separate [finite tests](verify.py) require Python 3.10 or newer.
