# Math Skeptic audit of coherent starts for Erdős #461

**Target** [Coherent choices of residues](../coherent-starts.md), 204 lines, SHA-256 prefix `fc3811bec0c05657`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 16 groups, all confirmed in the final text.

## Summary

Theorem 1 and Lemma 2 are **PROVEN** by pen and paper. The height-one lower bound is $1/2-o(1)$, including reference forms crossing zero. In the specified averaging model the optimal limiting value is $1-\log2$, attained precisely when $\log\max(Z,BT)/\log T\to2$. The unrestricted lower bound for Problem #461 remains **CONJECTURED**.

## Claim ledger

Line numbers refer to the target. All PROVEN entries are pen-and-paper results.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 5–13 | Uniform linear lower bound for unrestricted starts | CONJECTURED | OK |
| 2 | 13–27 | Weight of the common start and permissible small exceptional primes | PROVEN | OK |
| 3 | 58–68 | Uniform cap bounds for joint valuations | PROVEN | OK |
| 4 | 70–87 | Block truncation, modulus size and discarded terms | PROVEN | OK |
| 5 | 58, 89–93 | Retained terms and total variation | PROVEN | OK |
| 6 | 97–102 | Automatic exceptions, primitive reduction and small-prime cutoff | PROVEN | OK |
| 7 | 104–118 | Zero, large prime factors, upper sieve and exact ratio | PROVEN | OK |
| 8 | 29–34, 120–126 | Symmetric local law, spacing and lower bound | PROVEN | OK |
| 9 | 130–144 | Comparison in probability under adaptive choices | PROVEN | OK |
| 10 | 146–151 | Distinct-label count at the exponent threshold | PROVEN | OK |
| 11 | 35–47, 155–160 | Finite-height smoothing and size of the sampled integer | PROVEN | OK |
| 12 | 162–170 | Large-prime tuples, convolution profile and threshold band | PROVEN | OK |
| 13 | 35–47, 172–174 | Infinite-height profile and threshold band | PROVEN | OK |
| 14 | 47, 178–184 | Uniform height-one lower bound and construction of lifts | PROVEN | OK |
| 15 | 186–188 | Antichain estimate and sharpness | PROVEN | OK |
| 16 | 48–54, 192 | Optimization, unique minimizing height and subsequences | PROVEN | OK |

## Adversarial-negative pass

### Uniform comparison of valuation pairs

At each prime, including those dividing $B$, a primitive form has at most one root modulo each prime power. A prime dividing $B$ gives no roots of the primitive first form. These assertions are uniform in all coefficients and do not require any control on their magnitudes. The two forms may have the same root. Applying a union bound to the cap events costs at most $2\sum_{m\ge2}m^{-h}+2\pi(Y)/M=o(1)$ as $h\to\infty$ and $Y=M^{o(1)}$. An actual zero in the interval is included in these events. A single $p$-adic input for both forms preserves all local dependence.

For each block the exact point mass has norm one. The term for a subset of $r$ primes in the tensor expansion has norm at most $2^r$ and vanishes if any chosen pair is zero. For $N_j>b_j$, the sum of the retained norms is at most $3^{b_j}\binom{N_j}{b_j}$ by counting extensions of each subset. Adding the original norm costs at most the remaining allowance in $4^{b_j}\binom{N_j}{b_j}$. For $N_j\le b_j$ the discarded sum vanishes. Expanding with each truncated factor written as the exact factor plus its error gives the bound $\prod_j(1+U_j)-1$ without any independence between blocks in the interval law.

The modulus for any selected tuple has logarithm at most $O((h^2+1)\log Y)=o(\log M)$, since $\sum_{j\ge0}2^{-j}(1+j)^2<\infty$. Every residue class modulo this modulus has mass $1/D+O(1/M)$, a relative error $O(D/M)$. Each capped configuration is a union of these classes, so the same bound applies even to rare configurations. Impossible configurations have zero mass in both laws.

Expanding products of the binomial bounds requires at most $b_j$ chosen primes per block. In the independent model the probability that every chosen pair is nonzero is bounded by the product of $2/p$. Thus the expected error is bounded by twice the product excess from the factorial tails, which tends to zero since $b_j=h+j$. For retained terms the absolute norm bound supplies another factor two per prime. The sum of errors is at most $M^{-1+o(1)}\prod_{p\le Y}(1+4/p)=o(1)$ by the [prime sums in Lemma 2](../gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap). These estimates prove total variation convergence, including bounded $Y$, with no coefficient-dependent error.

### Height one and the origin

For each prime $p<T$ dividing $B$, the indicator of $p\mid A+Bi$ is constant, whereas $n+i$ takes both zero and nonzero residues modulo $p$. Thus all such primes are in $E$. Reducing the reference form by its common divisor preserves (1) outside $E$ and can only decrease the maximum absolute value.

For the primitive form let $\epsilon_T$ denote the exceptional logarithmic weight. The cutoff in §3 gives
$$
 \sum_{p\in E,\ p>Y}1/p\le\epsilon_T L/\log Y\le\sqrt{\epsilon_T}.
$$
The square events for $Y<p<T$ in either form cost $O(T\sum_{p>Y}p^{-2}+\pi(T))=o(T)$. This counting only uses periodic residue classes. It allows arbitrary higher lifts of $n$ and discards the possible single zero of $t_i$ separately.

If $|t_i|=rp$ with $p\ge T$, then $r\le D$ and $\gcd(r,B)=1$. The slope bound $B(T-1)\le2\max_i|t_i|$ gives $D=T^{o(1)}$. On the class modulo $r$ the quotient with either fixed sign has slope $\pm B$. To apply the [upper sieve in §1 of the large-prime line argument](../large-prime-lines.md#1-an-elementary-upper-sieve), use the whole parameter interval in that class even if the sign condition retains very few terms. Its length $X$ is comparable to $T/r$ and $\log X\sim L$. Each odd prime through $X^{c_0}$ coprime to $B$ forbids one residue since $p\ge T>X^{c_0}$. Allowing all residues at the other primes gives the bound $O(TB/(rL\varphi(B)))$. As $D\ge B$, the reciprocal sum over $r$ omits every prime dividing $B$ in the Euler product through $D$. This cancels the factor $B/\varphi(B)$ and leaves $O(T\log D/L)=o(T)$.

Outside these losses every prime above $Y$ contributing to either side of (3) occurs to the same exponent. For $p\nmid B$ the substitution $z\mapsto-n-A/B-z$ preserves uniform $p$-adic input and exchanges the valuations, since multiplication by a unit leaves them unchanged. The product over these primes has symmetric logarithm. Primes dividing $B$ only increase the ratio. For the score that counts one above one and half at equality, the independent model therefore has mean at least $1/2$. Total variation transfers this bounded score to the interval, and deleting $o(T)$ terms changes its mean by $o(1)$.

For $T>2$ every quotient $(n+i)/y_i$ is odd because the entire power of two belongs to $y_i$. Hence two positions carrying label $y$ differ by a nonzero multiple of $2y$. Their reference values are separated by at least $2By$. The positively scored values all lie in $[-y,y]$, so two are possible only for $B=1$ at the two endpoints. They then receive half each. This proves the uniform score bound on both sides of zero.

### Moving exceptional primes and unrestricted lifts

At fixed $A$, any difference of first-power indicators comes from $E$. For $p\nmid B$, each of the two indicators has mean at most $1/p+1/T$ over $I$. For $p\mid B$, the reference indicator is constant and equals $\mathbf1_{p\mid A}$. Its average over $A$ is at most $1/p+O(1/Z)$ since $B$ is fixed in advance. The primes below $T$ dividing $B$ are in every admissible $E$. Their normalized reciprocal logarithmic weight is therefore $o(1)$ independently of the size of $B$. All rounding errors cost $O((1/T+1/Z)\sum_{p<T}\log p/L)=o(1)$. The exceptional set itself was never assumed independent of the sample.

For higher powers of the reference form condition on $I$ and average over $A$. For the actual labels condition on the choices made from $A$ and average over $I$. In either interval of length $M'\ge T$ the least power of a given prime above $M'$ hits at most once and accounts for every larger power of that prime. The union costs at most $\pi(T)/M'=o(1)$ in probability. Lower powers from exponent two on contribute in normalized expectation at most $2\sum_p\log p/(Lp(p-1))=o(1)$. This proves convergence in probability even when a chosen lift is exceptionally large. No bound on the size of that lift is required.

A label at least $T$ occurs only once, since a repeated label divides a positive distance at most $T-1$. There are at most $T^{1-\theta}$ distinct positive labels below $T^{1-\theta}$. This proves (5), including equality at the upper threshold. For fixed $\theta>0$ the comparison in probability permits widening the band around one by $\theta$, then taking $T\to\infty$ and finally $\theta\downarrow0$.

### Finite averaged heights above one

For finite $u>1$ the averaging hypotheses give $B=o(Z)$. Draw uniform $W$ in $\{1,\ldots,BT\}$ independently of $A$. Then $I=\lceil W/B\rceil$ is uniform. Conditional on $W$ the two translates of $A$ differ by $BI-W\in[0,B-1]$. Their total variation distance is at most $(B-1)/(\lfloor2Z\rfloor-\lfloor Z\rfloor)=o(1)$. This comparison applies to the reference statistic alone, after the change to the actual labels has already been estimated. It does not presume that the choices made from $A$ are preserved under translation.

In $m=A+W$ a summand is uniform on $M+O(1)$ consecutive integers, where $M=\max(Z,BT)$. Conditional on the other summand the proportion of multiples of $d$ is $1/d+O(1/M)$. Positivity gives at most $O(e^{-\sqrt L}+1/M)$ probability below $M e^{-\sqrt L}$, while $T<m\le3M$. Thus $\log m/L\to u$ in probability. For fixed $\theta>0$ the event $|\log m/L-u|>\theta$ must be discarded when using this estimate at the threshold.

Summing the square events for $p\ge T$ through $\sqrt{3M}$ costs $O(1/T+1/\sqrt M)$. Each $m$ has boundedly many such prime factors for finite $u$. With repeats excluded, a subset leaving a cofactor strictly below $T$ must contain every large prime, including $T$ itself if prime. Since $m>T$, the subset must be nonempty. The contribution to any bounded-length tuple count from discarded outcomes is $o(1)$.

For a fixed number of factors, after fixing all but the last with product $D$, the final prime has at most $O(M/(D L))$ choices if $3M/D\ge T$, and none otherwise. Summing over the earlier factors uses bounded reciprocal mass, so the aggregate rounding error is $O_u(1/L)$. As in [Lemma 3 for independent heights](../independent-heights.md#2-the-distribution-from-the-first-start), reciprocal weights converge on rectangles to products of $dv/v$ on $v\ge1$. Repetitions cost $o(1)$ and strips around the two boundary hyperplanes have arbitrarily small limiting mass. This permits the deterministic exponent cutoffs in (2) after discarding the exceptional outcomes for $\log m/L$. Division by $k!$ accounts for each unordered subset once. Near $S=1$, outside the discarded events, $\theta<(u-1)/3$ forces a nonempty tuple with exponent sum within $2\theta$ of $u-1$. The same strip estimate proves the required threshold bound, also when $u-1=1$.

### Infinite height and the sharp endpoint

When $\log Z/L\to\infty$, the length of the interval for $A$ has logarithm asymptotic to $\log Z$. At fixed $I$ apply Lemma 2 to the form with variable $A$, slope one and intercept $BI$. Projecting onto the first component and the primes strictly below $T$ cannot increase total variation. In the independent law each supported $d$ has probability $\prod_{p<T}(1-1/p)/d$. Every positive integer below $T$ is supported. The product times $L$ tends to $c_0$, even if $T$ itself is prime, and the harmonic sum up to $T-1$ is $L+O(1)$. For the threshold strip, summing over all integers in it costs at most $(2\theta L+O(1))$ times the product. These give the limit at infinity and the required vanishing band probability as $\theta\downarrow0$.

At height one the reference values are bounded by $3M=T^{1+o(1)}$. Part 1 applies uniformly by choosing a worst admissible sequence if a positive shortfall persists. For sharpness with $B=1$, $D=\log(3Z/T)+\sqrt L$ tends to infinity with $D=o(L)$ and $\log Y=\sqrt{DL}=o(L)$ dominates $D$. The powers prescribed in the Chinese remainder theorem exceed every positive reference value used in both translates. This fixes valuations exactly. The changed range has normalized weight $o(1)$.

At each changed prime the two roots differ by a unit. For $e^{2D}<p\le Y$ a nonzero difference occurs with probability $2/p$. The sum of these probabilities diverges because $\log Y/(2D)\to\infty$. Independence bounds the variance of the count by its mean. Conditional on the count, the active primes, their absolute changes and the other primes, local symmetry gives independent fair signs. Each magnitude exceeds $2D$, so two nested choices of positive signs cannot both yield a sum in $[-D,D]$. A uniformly ordered chain contains a given subset of size $j$ with probability $1/\binom Jj$. Counting chain intersections bounds the antichain fraction by $2^{-J}\binom J{\lfloor J/2\rfloor}\to0$. Since the count tends to infinity in probability, the unconditional fraction tends to zero as well. Symmetry gives asymptotically half below $-D$. After transfer, these positions use at most $T e^{-\sqrt L}=o(T)$ labels. Counting all remaining positions separately gives the matching upper bound.

### Optimization

For the [kernel in Lemma 4 of independent heights](../independent-heights.md#3-bounds-at-zero-and-one-upper-hit), multiplication by the argument in each convolution gives $v\omega(v)=1+\int_1^{v-1}\omega(t)\,dt$ with empty integrals interpreted as zero. Thus $\omega=1/v$ through two and $(1+\log(v-1))/v$ from two to three. On the latter interval the maximum of $1+\log y-4(1+y)/7$ occurs at $y=7/4$ and is negative. Integrating the recurrence on successive unit intervals then gives the upper bound $4/7$ from $7/4$ onward.

The integral in (2) increases to $\log2$ on $(1,2]$. Its derivative on $(2,11/4)$ is at most $4/7-1/(u-1)<0$. From $11/4$ onward it is at most $4/7<\log2$. The diagonal sequence with $Z=T_j^j$, $B=1$ and $n=A$ satisfies the infinite-height hypotheses, while each fixed-$j$ approximation can be made accurate within $1/j$ by choosing $T_j$ sufficiently large. Hence $c_0\le4/7$. Since the height-one lower bound also exceeds $1-\log2$, every convergent height subsequence has lower limit at least that value, with a strictly larger lower limit away from height two. Compactness of $[1,\infty]$ then gives both implications in part 3.

## Adversarial-positive pass

I checked the same inventory for unused restrictions, sharper conclusions and overlapping project proofs. The original provisional labels understated the evidence. The final version records the following changes.

* **Line 13.** In the [upper construction](../upper-bound.md#combining-the-residues), the common-start cutoff has $\log Y\sim\log T$. Thus the prime logarithm sum gives omitted weight $o(\log T)$. The revised introduction identifies the weighting, which is necessary for this comparison.
* **Lines 29–35 and 97–126.** The repeated-label spacing is $2y$ for $T>2$. This gives the larger lower bound $1/2-o(1)$ even across zero, where the first version gave $3/8-o(1)$. Every prime below $T$ dividing the slope is automatically exceptional. This allows primitive reduction in part 1 and removes the separate polynomial growth cap on the slope in (4).
* **Lines 35–54 and 155–174.** The smoothing argument extends the finite-height range from bounded $BT/Z$ to $B=o(Z)$ with height measured by $M=\max(Z,BT)$. Line 170 now explicitly excludes exceptional values of $\log m/L$ before using the threshold strip. At infinite height the bound $M\le TZ$ eventually in the small-slope case gives $\log Z/L\to\infty$. If that last limit is already assumed the slope may be unrestricted.
* **Lines 178–192.** The shift of the small-prime residues gives sharpness at height one. For the optimum over all heights, setting $B=1$, $Z=T^2$, $n=A$ and $E=\varnothing$ satisfies all assumptions and realizes the limiting average. Neither conclusion requires an independent choice of the exceptional primes.

The primitive hypothesis of Lemma 2 suffices after reduction. For a nonprimitive first form one could also restore the common factor by adding the deterministic vector of its valuations to that component in both laws. The proof makes no pointwise assertion at higher heights for exceptional sampled starts. The five paper obligations in the completion matrix are confirmed, and there is no claim of Lean formalization or computational certification.
