# Proof review

This review concerns the [draft at 8bdd039](https://github.com/LetianCheng-Math/erdos-katai-divisor-iterations/blob/8bdd039077730a2744eb6ac57382e4c026836554/divisor-iterations.pdf). The two arguments are independent. I found no step requiring a change to either statement. The [Lean proof](LEAN.md) now includes the local distribution estimates and the unconditional mean theorem. The sharp maximum remains partially formalized.

## 1. Arithmetic of a pair of steps

Only primes of exponent one in $v$ go into $r=v/s$. Thus $r$ is squarefree and coprime to $s$. Put $t=(r,B)$ and $u=r/t$. Each prime of $r$ dividing $B$ is removed exactly once. In particular $(u,Bst)=1$ even if $(B,s)>1$. For $D=d(Bst)=2^b w$ with $w$ odd, multiplicativity gives

$$
d_2(Bv)=d(w)(\omega(u)+b+1).
$$

The equality $K(n)=2+K(d_2(n))$ needs $d(n)>2$. It fails at primes. The central range for $\omega(u)$ enforces this condition on the good set. The last scale uses only the inequality $K(n)\le 2+K(d_2(n))$.

## 2. Uniformity of the local estimate

* **Sieve.** Swapping the divisor sums in the weight transform gives $\sum_{d:t\mid d\mid r}\mu(r/d)=\mathbf 1_{r=t}$. It is zero also when $t$ does not divide $r$. The expansion of $(d,e)$ by totients then gives $1/G_z$ for the quadratic form. The interval count at each least common multiple differs from its length prediction by at most a constant, so the error is at most a constant times $(\sum_{d\le z}d)^2$. The decomposition into a square and a squarefree factor gives $G_z\gg\log(2z)$, including bounded $z>1$.
* **Cutoffs.** At a dyadic boundary take the band with the closed upper endpoint. For $q>\sqrt X$ there is no need to assume $q\le X$. The bound on the number of remaining factors uses only the lower endpoint and $u\le2X$. Uniformly in the band, $h/a\ge X^{5/24}$ and $z^4\le X^{1/8}$. Their ratio leaves a factor $X^{1/12}$, enough to absorb $\log X$. Also $1/\log(2z)\le 32r/\log X$.
* **Rankin factor.** For $r\ge16$, the next prime satisfies $q\le X^{1/r}$, so $aq>X^{1/8}$ gives $a>X^{1/16}$. The tilted prime sum costs $O(1)$ above $\sum_{p\le X^{1/r}}1/p$, since $(r/\log X)\log(X^{1/r})=1$. The implied constant is independent of $r$. A fixed exponential factor covers all $r<16$. The coefficient one in the upper bound $Y+O(1)$ for the prime reciprocal sum matters here. A bound of order $O(Y)$ alone would lose the normalization of the Poisson mass.
* **Tails and variation.** The sum of $r(4r+1)e^{-r/16}$ over dyadic $r$ converges. Extending each Poisson law by zero to negative indices includes the jump at the origin. Its total variation is twice its largest atom. For $r\le Y/32$ the shift is at most $Y/8$, so the stated tail lies at distance greater than $Y/4$ from the Poisson mean for large $Y$. The larger dyadic bands contribute exponentially little even after summing all shifts.

## 3. From short intervals to a block majorant

For fixed $s,t$ the input interval for $u$ has length at least $\sqrt X/Y^2$. Removing coprimality restrictions only enlarges the count. The discarded tail has mass $O((1+\log Y)e^{-cY})$. The small-$u$ contribution is at most $Y^2 X^{1/8}/\sqrt X$. The squarefull tail is $O(Y^{-1/3})$.

There is a useful detail in matching the paper to the formal hypothesis. For each admissible triple $(s,t,J)$ take a block with factor $B'=d(w)$, interval $J+b+1$ and weight

$$
\frac{C_1 |I|}{st}\max_{j\in J} W_j .
$$

Use the same absolute local constant $C_1$ for every triple. Every good preimage of an integer $n$ occurs in one triple. Summing these weights over the blocks containing $n$ as a multiple bounds its full fiber, even if several blocks coincide. The shifted interval lies in $[1,2Y]$ because its right endpoint is at most $3Y/2+\lceil\sqrt Y\rceil+3\log Y/\log 2+1$. On each block, subtract its mean weight from its peak and bound the difference by the internal variation. Summing over disjoint blocks costs $O(1)$ after multiplying the peaks by the block length. The total weighted mass is therefore

$$
\ll |I|\sum_{s,t}\frac{B'}{st}
\ll |I|B^{1/4}\sum_{s\ {\rm squarefull}}s^{-3/4}d(B)
\ll |I|\sqrt B\le |I|B .
$$

Here $s=a^2 b^3$ with $b$ squarefree gives convergence. This constructs exactly the finite cover needed in Lean. Passing from that cover to a bound for every nonnegative function is checked separately.

### How the formal proof implements Sections 3–4

The [formal statement of Lemma 3](DivisorIterations/ShortIntervals.lean) uses weights on all of $\mathbb Z$. It gives a total mass at most $C$, variation at most $C/\sqrt Y$ and a tail at most $Ce^{-Y/1024}$. The bound applies to any finite set of qualifying integers in an interval of length $h\ge X^{1/3}$, with either endpoint allowed. It also covers the small values $u\le X^{1/8}$. When the entire prime product fits the prefix budget, take an empty remainder in band 1.

In the other cases write $L_0=\log X$ and let $q$ be the first prime outside the prefix. Choose $r=\lceil L_0/\log q\rceil$. Then $L_0\le r\log q\le2L_0$. The number $i$ of remaining primes is at most $2r$. If $a$ is the prefix product, the inequality $aq>X^{1/8}$ gives

$
\frac{r\log a}{4L_0}\ge\frac{r}{32}-1 .
$

The admissible primes satisfy $r\log p/(4L_0)\le1/2$. The tilted reciprocal sum is at most $Y+16$. The resulting weights sum $r e^{-r/32}P_{j-i}$ over all integer bands up to $\lfloor2L_0\rfloor+1$ and shifts $0\le i\le2r$, where $P$ has parameter $y=Y+16$. Tilting again by $\pm 1/256$ gives the exponential tails.

For the cover, the proof uses the finite difference of $(j-y)jP_j$. This difference equals $(y-(j-y)^2)P_j$, so the total of $(1+(j-y)^2/y)P_j$ is bounded by 2. That same quantity controls the variation and the cost of replacing each block by its maximum. The cover therefore needs only the second moment, even though the stronger tail estimate has a separate formal proof.

The formal proof writes $v=a^2q$ with $q$ squarefree, takes $N=Ba^2$ and enumerates $t=(q,N)$ over the divisors of $N$. Then $q/t$ is coprime to $Nt$. A bound $d(n)\le C_0 n^{1/16}$ leaves a summable majorant proportional to $a^{-3/2}$ for both the block cost and the error after normalization. [Distribution](DivisorIterations/Distribution.lean) combines these bounds and the large-square exception. This proves the local input for the iteration without any assumptions on $K$.

## 4. Last scale and iteration

For $u=k^2$, put $t=e^{u/6}$ and $H=|I|$. Then $H\ge t^3$. The Lean proof uses a slightly different square-divisor split. For $t^2<a\le H/t$ the count of multiples of $a^2$ sums to at most $2H/t$. For larger $a$ write $v=a^2m$. Then $m\le 2t^2$ and a fixed $m$ gives at most $1+t/m$ choices by spacing. Splitting at $m=t$ gives another $6t^2\le6H/t$. Counting distinct prime divisors in the interval and applying Markov's inequality handles $\omega(v)>e^{2u}$.

On the complement we have $s\le e^u$ and $B\le e^u$. One can avoid a separate estimate for the shift. Indeed $(b+1)d(w)=d(D)\le D\le B^2s$, so

$$
d_2(Bv)\le B^2s(\omega(v)+1)\le e^{6u}.
$$

This controls the positive excess at the terminal scale. The $1/B$ normalization handles arbitrarily large multipliers. The induction incurs an exponential cost in $k$, while each discarded part has exponential decay in $k^2$. The paper's $1/8$ in (19) leaves room because $1/7-1/8>0$. Lean uses a less sharp auxiliary decay rate, sufficient for the stated moments. For real $x$ the rounding error from replacing $x$ by $\lfloor x\rfloor$ in the denominator is $O(k/x)$.

## 5. The maximum

The constructed inverse chain needs only one preimage at each stage. It need not minimize that preimage. The distinct new primes realize the required divisor count even when the old primes repeat. In the upper construction the error $O(\log(2+y_{i-1}))$ becomes $O(i)$ after the preliminary exponential bound. Summability against $\rho^{-i}$ preserves a constant multiple of $\rho^r$.

For the converse, count multiplicities in each column $\alpha_p+1$. Its capacity is at most $8\log_2 m_{i+1}$ once $m_{i+1}\ge e^e$. A column containing a prime at least $U$ has $\alpha_p\ge U/2$, including $U<2$. Columns indexed by $p<M/(4Cz_{i+1})$ contribute at most $M/4$ occurrences. This proves the propagation step with real thresholds and no integer rounding loss.

Maximizing $z_j/\rho^j$ gives **both** the upper estimate for $z_{j+s}$ in terms of $z_j$ and the lower estimate $z_j\ge\rho^{j-i_0}z_{i_0}$. The latter is needed for the final implication. If $j=r$ it already proves the bound. If $r-j=1$ only $a_1$ is used. In longer chains the total loss divided by $F_s$ is $O(1+\log z_j)$ since $\sum_{\ell\ge1}(1+\ell)\rho^{-\ell}$ converges. Fixing $i_0$ sufficiently large makes this loss smaller than $z_j/2$, uniformly in the chain length. Finally, the least possible $\log_2 n$ at height $r$ lies between two positive constant multiples of $\rho^r$. Taking logarithms and rounding down on the construction side changes the maximum by $O(1)$.
