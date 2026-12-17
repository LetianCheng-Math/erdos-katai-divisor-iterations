# Sources and proof checks

## Historical scope

- [Erdős and Kátai, *On the growth of dₖ(n)* (1969), pp. 267–274](https://fq.math.ca/Scanned/7-3/erdos.pdf). Page 268 defines the stopping time and gives a positive finite limsup on the triple-logarithm scale. Page 274 conjectures the order of its **mean**. The paper here uses zero steps for 2 and sets the value at 1 to zero. Changing either convention at those two integers has no effect on the asymptotic formula.
- [Erdős, *Ramanujan and I* (1989), p. 11](https://users.renyi.hu/~p_erdos/1989-29.pdf#page=11), and [Erdős and Ivić (1989), p. 15](https://users.renyi.hu/~p_erdos/1989-23.pdf#page=3) return to the difficulty of estimating the sum of the stopping times. The second paper also studies a different function counting finite abelian groups.
- [Ramanujan, *Highly composite numbers* (1915), §52](https://ramanujan.sirinudi.org/Volumes/published/ram15.pdf#page=66) considers large values of the second and third iterates. The stopping-time conjecture is dated to 1969. The [Bellman–Shapiro question discussed by Erdős and Kátai](https://users.renyi.hu/~p_erdos/1969-11.pdf#page=1) asks for the mean value of a fixed iterate. Its higher cases are outside the scope of this draft.
- [OEIS A036459](https://oeis.org/A036459) tabulates the stopping time. [A251483](https://oeis.org/A251483) gives first occurrences. Successively choosing the smallest inverse image can miss the first occurrence, as illustrated by the eighth step. Section 6 needs only an upper bound from one construction and a lower bound for every chain.

## Points to verify in the proof

1. **Dependence on the multiplier.** In (3), the common prime factors of the squarefree part of the variable and the multiplier must be removed. The factor called $t$ removes them. The normalization in (4) pays for the next multiplier after summing over $s$ and $t$.
2. **A pointwise bound.** In Lemma 3 the prime factors are taken in increasing order. Once the next prime crosses the product cutoff, sieving the remaining factor gives (10). The lower bound for the initial product when $r$ is large pays for the growing number of possible shifts in (12). The Poisson weights are upper bounds. No local limit theorem or independence assumption enters the proof. Compare [Tenenbaum, Theorem 1](https://tenenb.perso.math.cnrs.fr/PPP/omegas-conjoints.pdf).
3. **Uniformity over many steps.** Every interval in (13) has length at least $X^{1/3}$. After translation, the blocks in Section 4 have at least $\sqrt{Y}$ integers and lie in $[1,2Y]$. The factor $C$ in (7) is independent of the scale. The proof of (19) applies it to the excess above the allowed deviation, with errors exponentially small in $k^2$ before summing over at most $k/2$ stages.
4. **Extremes.** In Section 6 several factors of one integer can come from the same exponent of its preimage. The count uses an upper bound for how many factors any exponent can contribute. Choosing the maximizing index in (21) bounds the cumulative loss in the Fibonacci recurrence.

## Computational scope

The script checks the orbit recurrence through 1,000,000, the two-step identity for 131,072 multiplier and argument pairs, and the sieve identities in rational arithmetic for integer cutoffs up to 40. It also tests explicit preimages and the factor-counting argument for inverse steps. These checks are independent of the asymptotic conclusions.

## Literature search

A December 2026 search covered the original sources above, the [later preprint on the repeated divisor function](https://arxiv.org/abs/1704.00007), the OEIS entries, and public GitHub code, repositories, issues and commit descriptions. Search terms included both authors' names, stopping time, number of iterations, repeated divisor function, iterated logarithm, and the sequence identifiers. The survey included [MathNotSlop](https://github.com/alexlegeartis/MathNotSlop/tree/e2bbe437d3b7b46fea997ce0022f329753b8a96d), [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/66011b0f6f3f049f730395861fbfef963a824fca) and [kiwi-math-slopdrop](https://github.com/aadrianvv/kiwi-math-slopdrop/tree/571eec0e8145a80d891a1ed5501ad810d8a87c27).

No earlier proof of the stated mean asymptotic was located in this search. Index coverage is incomplete, particularly for PDF-only or recently posted work. Priority remains subject to further bibliographic verification.
