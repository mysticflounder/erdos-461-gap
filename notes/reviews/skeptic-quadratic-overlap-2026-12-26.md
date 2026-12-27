# Math Skeptic audit of quadratic overlap for Erdős #461

**Target** [Overlap of quadratic progressions](../quadratic-overlap.md), 384 lines, SHA-256 prefix `bf7f9b0df1bded22`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 19 groups, all confirmed in the final text.

## Summary

Theorem 1, Lemmas 2–4 and Corollaries 5–6 are **PROVEN** by pen and paper. The union estimate is uniform over subsets of the stated prime range and the prescribed maps. The average estimates concern a sampled low start with fixed maps for the high primes. The unrestricted problem remains **CONJECTURED**.

## Claim ledger

Line numbers refer to the reviewed target. The PROVEN rows concern pen-and-paper results.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| Q1 | 5–13 | Unrestricted problem and scope | CONJECTURED | Confirmed |
| Q2 | 17–32, 52–58 | Canonical representatives and parameter sizes | PROVEN | Confirmed |
| Q3 | 34–50 | Union estimate, extension and examples | PROVEN | Confirmed |
| Q4 | 59–80 | Local counts and normalization | PROVEN | Confirmed |
| Q5 | 82–92 | Exceptional indices in any translate | PROVEN | Confirmed |
| Q6 | 94–104 | Mean bound on $K$ | PROVEN | Confirmed |
| Q7 | 106–136 | Fourth moment and Fourier saving | PROVEN | Confirmed |
| Q8 | 138–149 | Restricted boxes under divisibility | PROVEN | Confirmed |
| Q9 | 151–165 | Double application of sieve weights | PROVEN | Confirmed |
| Q10 | 167–188 | Matching lines and progression reduction | PROVEN | Confirmed |
| Q11 | 189–199 | Middle moduli and forbidden constants | PROVEN | Confirmed |
| Q12 | 200–219 | Sieve factors and coinciding constants | PROVEN | Confirmed |
| Q13 | 221–237 | Hit multiplicity and box geometry | PROVEN | Confirmed |
| Q14 | 239–258 | Uniform sum over the two regimes | PROVEN | Confirmed |
| Q15 | 260–291 | Average model, attainable minimum and high hits | PROVEN | Confirmed |
| Q16 | 292–305 | Smooth probability and small low labels | PROVEN | Confirmed |
| Q17 | 306–319 | Adaptive exceptions, prime powers and exact lifts | PROVEN | Confirmed |
| Q18 | 321–356 | Original modulus and derivative estimate | PROVEN | Confirmed |
| Q19 | 357–371 | Penalty and equality at the reference parameter | PROVEN | Confirmed |

## Adversarial-negative pass

### Parameters and the previous constructions

Since $P\ge m!$, the final half of the factors alone give $\log Q\gg m\log m\gg L$. The opposite bound is part of the hypotheses. Thus $J$, $R$, $2^m$ and every fixed power of $L$ are $Q^{o(1)}$. These comparisons hold even when some primes of $P$ are individually very large. No lower bound comparable to $T$ is needed for $Q$.

I checked the specializations against the given constructions. For the [original primorial](../upper-bound.md#sizes-of-the-parameters), the cutoff prime is asymptotic to $L$ and the number of odd primes is asymptotic to $L/W$. For [prime powers](../prime-powers.md#cost-of-the-coordinates), the second exponent is $\log(4/3)/\log 2<1/2$, since $(4/3)^2<2$. For [typical fibres](../typical-fibres.md#the-finite-distributions-and-the-cutoff), it is $1/2$. Each construction has a bounded number of nested levels and first cutoff asymptotic to $L$. All primes with higher exponent lie below $O(\sqrt L)$, so their total log cost including the first level is $O(\sqrt L)$ by the prime sum. The exact exponent-one coordinates have nonzero quadratic leading coefficient. The rest can be combined into the permitted map modulo $R$. These inputs verify the stated $m$ and $\log R$ for the selected moduli.

### Local collisions

At a fixed pair of units, the local equation determines a unique $k$ modulo $q$ even for composite $R$. This proves the mean-one normalization, with the stipulated convention at $R=1$. For $p\mid P$, multiplication by $4a_p$ yields (2). The two factors of the difference of squares form invertible affine coordinates because $p$ is odd and $a_p$ is a unit. A nonzero product gives $p-1$ choices, and a zero product gives $2p-1$ after accounting for the common point. Setting either input to zero leaves a quadratic in the other, removing at most four points. Subtracting one after normalization gives (3), including small odd primes by increasing the absolute constant. At most two residues of $k$ are matches for each $p$.

For a fixed $j$, two different $k$ in an interval of diameter at most $4J$ can share a pair $(p,k\bmod p)$ only when $p$ divides their nonzero difference. The product of all these common primes is at most $4J$. A positive proportion of $m$ distinct prime factors would have log product $\gg m\log m$ by the factorial bound, whereas $\log(4J)=O(m)$. For the logarithmic weights this last bound is already $o(\log P)$. For either choice of weights, if $n$ sets each have weight at least $\eta F$, the sum of squared multiplicities weighted by the corresponding pair weights is at most $nF+o(F)n^2$. The total available weight is at most $2F$. Cauchy–Schwarz gives $n\le 4/\eta^2$ for all sufficiently large $T$. This holds for any translate of the interval.

The empty term has total mass $R$ over a period and nonnegative values, giving mean $1+O(R/D)$. A nonempty term of size $s$ has zero sum over each full period by factorization, with absolute mass at most $R(B+2)^s$ on a period. For sufficiently small fixed $\varepsilon$, the sum of the binomial bounds through $\varepsilon m$ grows more slowly than $2^m/L^2$. This handles the incomplete periods for $D\ge U/L^2$. The uniform local bound $K_p\le 2p/(p-1)$ gives $K\ll UW$ by the sum of reciprocals up to $L^2$ and the bound $m/L^2$ beyond it. Subtracting the short expansion costs at most $U$ pointwise. This controls all the exceptional indices together by $O(UW/D)$ in the mean. At each remaining index the tail requires $r\asymp m$ nonmatches. The elementary symmetric sum of degree $r$ of their bounds is at most $U_1^r/r!$. Remaining factors cost at most $R2^m e^{U_1}$, and $r\log r$ dominates $O(m)+r\log U_1$ when $U_1=O(\log W)$. This gives (4).

### Many nonmatching primes

The Fourier argument needs cancellation only at primes dividing $N$ where the two frequencies are not both zero. A linear form in the original variables becomes an affine function of $z,w$, with nonzero linear part still nonzero. On $zw=c\ne0$ it gives $\alpha z+\beta/z$ up to a constant phase. The fourth moment over all frequencies counts, with factor $p^2$, the ordered quadruples having equal pair sums and equal reciprocal sums. Nonzero sum determines the product by division by the reciprocal sum, which is also nonzero. The resulting quadratic determines the second ordered pair up to two choices. Zero sum leaves $(p-1)^2$ choices. Thus the moment is at most $3p^4$. Each nonzero frequency, including a point on either axis, belongs to an orbit of $p-1$ distinct frequencies of the same modulus of the sum. This gives $O(p^{3/4})$ before and after exclusion of the zero inputs.

At all remaining odd primes in $P$ the count is at most $2p$. At $R$ it is at most $R^2$. Multiplication of local sums is valid since the frequency twists under the Chinese remainder theorem are by units. The extra factor $R$ and all fixed constants raised to $m$ are absorbed in $Q^{o(1)}$. The saving comes exactly from primes of $N$ outside $\gcd(u,v,N)$, proving (7).

In (8), the rounded constant term has error $O(Q^{o(1)})$ since the side lengths are at most $Q$ and $|\mathcal S|\le Q^{1+o(1)}$. With the restriction $r\mid d$, the normalized geometric sum is bounded by a constant times $(1+|ru|_Q)^{-1}$. Multiplication by $r$ permutes multiples of every $g\mid N$, and the same holds for $s$ in the other variable. Removing the origin leaves two axes of total weight $O(\log Q/g)$ and the product of the two nonzero sums of size $O((\log Q)^2/g^2)$. Multiplying by $g^{1/4}$ and summing over at most $2^m$ divisors loses just $Q^{o(1)}$. The assumption $N\ge Q^{1/3}$ therefore saves $Q^{1/12}$ in the exponent calculation.

I checked the [elementary upper sieve](../large-prime-lines.md#1-an-elementary-upper-sieve) in both forms used in the proof. With local density $g(p)=\nu(p)/p$ and $h(p)=g(p)/(1-g(p))$, the identity for $g([a,b])$ comes from prime-by-prime multiplication. Inverting the triangular identities gives unit first coefficient and $|\lambda_a|\le h(a)/g(a)\le a$. The full product measure on squarefree indices has expected log index at most $2c_0\log X+O(1)$. Thus at least half its weight survives restriction to $X^{1/12}$ for large $X$. The elementary rounding cost $O(X^{1/2})$ is absorbed even with two forbidden classes per odd prime.

For the one-class exclusion at each odd prime outside $Q$, the choice $X=Q^{12/1000}$ bounds each sieve index by $Q^{1/1000}$. The two least common multiples are coprime to $Q$ and at most $Q^{2/1000}$, within (8). Each sifted prime pair has weight one because $T/J=T^{1-o(1)}$. The loss from omitting primes dividing $Q$ is at most $Q/\varphi(Q)$ per sum. These losses cancel the factors from $|\mathcal S|$ in the main term. The sum of absolute coefficients over four indices is $O(Q^{8/1000})$, and $1/12-8/1000>1/20$. This verifies (6) with an error uniform in the box and both maps.

### Many matching primes

The line through either factor in (2) has slope $1$ or $-1$ and a fixed intercept, independent of all other local choices. The larger sign product $V$ is at least $(P/N)^{1/2}$, hence at least $Q^{1/3-o(1)}$. For its sign $\sigma$, the interval for $c=e-\sigma d$ has length at most $A+D\le2A$, and the congruences determine $c$ modulo $V$. There are at most $1+2A/V\le1+2G/|j|$ possibilities.

Fix $c$. The opposite sign determines $2\sigma d$ at each remaining matching prime. At a nonmatch the factor
$$
 (2a_pd+j+b_p)-\sigma(2a_pe+k+b_p)
$$
is constant after substitution. If it is zero there is no solution. Otherwise it determines the other factor uniquely, and that factor has coefficient $4a_p\ne0$ on $d$. Therefore all these conditions together leave at most one class modulo $B_0=G/R$. Omitting the restrictions modulo $R$ increases the count. Since $B_0\le Q^{2/3+o(1)}$, a progression for $d$ has parameter interval length $A/B_0\ge Q^{1/3-o(1)}$. At $c=0$, the positive sign forces equal primes and the negative sign contradicts positivity.

At $G\le H^{1/3}$ and fixed $\sigma$ compare any two choices. The common primes of $V,V'$ specify the same residues of the intercept. Their product is $\gcd(V,V')=Q/[G,G']\ge Q/H^{2/3}>2A$, since $A\le Q/H$. Thus the integer $c$ itself is common to all realizable choices of this sign in a box. The sieve on the full $d$ interval for that one $c$ costs $O(AW/L^2)$, using the single forbidden residue for primes dividing $c$ and two for the others.

If $G\le J^3$, then the product of the opposite-sign primes is at most $\exp(O(m))$. The factorial bound permits only $O(m/\log m)$ such primes. Choosing their subset and either sign costs $\exp(O(m\log\log m/\log m))$. For $H^{1/3}<G\le J^3$ the elementary progression count per choice is
$$
 \ll (1+G/|j|)(1+A/B_0)\ll AR(1/G+1/|j|).
$$
Here $\log H\sim m\log 2$ and $\log R=o(m)$. Hence the sum in this range is exponentially small in $m$ relative to $A$.

For $G>J^3$, the choice of lines gives a further restriction on $c$. At an opposite-sign prime, taking $c$ equal to that line's intercept forces $d=0$ in the residue field, excluded by coprimality. At a nonmatch there is a unique $c$ making the constant factor zero, since its coefficient on $c$ is $-2\sigma a_p$. Thus every $p\mid B_0$ forbids at least one residue of $c$. As $V$ and $B_0$ are coprime, forbidding just one such residue per prime along the progression modulo $V$ gives an upper bound
$$
 \ll (G/|j|)\varphi(B_0)/B_0+2^{\omega(B_0)}.
$$
Indeed each divisor in inclusion-exclusion costs at most one in rounding. The second term is absorbed by the first because $G/|j|>J^2$, $2^{\omega(B_0)}\le2^m$, and $B_0/\varphi(B_0)\ll W$.

The two forms in the parameter of the progression modulo $B_0$ have invertible leading coefficients at odd primes outside $B_0$, with coincident roots precisely at primes dividing $c$. We may ignore all primes of $B_0$. The sieve bound for each $c$ then has base $A/(B_0 L^2)$ and a local penalty. For each odd $p\mid B_0$, multiplying the penalty by the corresponding factor of $\varphi(B_0)/B_0$ gives $(p-1)/(p-2)$. At an odd prime dividing $c$ outside $B_0$ the same ratio already applies. The product of these ratios is $O(W)$ uniformly, since $|cB_0|\le2T^2$, $\log((p-1)/(p-2))=1/p+O(1/p^2)$ and primes exceeding $L^2$ give bounded total. This is a uniform bound for each possible $c$ after factoring out $B_0/\varphi(B_0)$, so using it with the count of admissible $c$ is valid. Each line choice costs $O(ARW/(|j|L^2))$. There are at most $2^m$ choices.

### Global intersections

Each direction contributes $T/d+O(1)$ integer hits. The prime count to $T/M$ bounds the accumulated rounding error by $O(T/(ML))$. Directions dividing $Q$ contribute $O(LJ)$ incidences and the same bound for the sum of $T/d$. Since $0\le x(d),i<T$, the full progression may have negative indices but satisfies $|j|<T/d$ throughout. The omitted indices $|j|<H$ contribute $O(HT/(ML))=O(T/L^2)$. Distinct hits at one position are from distinct directions, so pair counting controls all further losses.

An actual collision implies (5) and the strict inequality $|jd-ke|<Q$ from the canonical representatives. Consecutive blocks of length $Q$ then allow only the same block and its two neighbors. Intersecting the preimages with $d,e\le T/M$ gives the side length caps in §3. Restricting $jd$ to its available range gives
$$
 B_j\ll1+\frac TQ\min(1,|j|/M).
$$
For $|j|\le M$ the first term times $A$ is at most $T/M$, and the other term times $A$ is at most $T/M$ by $A\le Q/|j|$. For larger $|j|$ both terms times $A$ are at most $T/|j|$. These estimates remain valid when $Q=T$ and when $j,k$ have opposite signs. Over all indices and boxes the uniform error in (6) is $O(TJ^2 Q^{-1/20})=o(T/L^2)$.

For either sign of $k$, apply (4) to consecutive dyadic ranges beginning at $|j|$. Even the extended last range has length between $H$ and $4J$. Its weighted contribution at scale $D$ is $O(1+UW/D)$. Summation gives $O(1+\Delta+W+UW/|j|)$. The outer sum of $1/\max(M,|j|)$ is $O(1+\Delta)$. With the additional factor $U/|j|$ the portion through $M$ costs $O(Z(1+\log(M/H)))$, and the tail costs $O(U/M)$. Thus both together cost $O(ZW)$. This proves the main term estimate for (6), using $2W\Delta\le W^2+\Delta^2$.

For $N<Q^{1/3}$ the product of matching primes exceeds $\sqrt P$, since $P>Q^{2/3}$ eventually. The exceptional index bound therefore leaves a bounded number of $k$ per $j$. Formula (9) with the two outer sums gives $O(TW(1+\Delta+ZW)/L^2)$, within (1). These calculations cover $J=M$ as well as $Z=L$ and require no lower bound on $\Delta$. At $Z=1$ the extra range up to $T/2^m$ costs $O(T(1+\log R)/L)$ by prime counting on dyadic intervals. For the three stated examples $m\sim L/W$, so the reciprocal sum in the full range is $((C-1)\log 2+o(1))/W$. All errors in (1) and the endpoint extension are then $o(T/W)$.

### From the union to the average count

The maps are fixed before the draw, hence $S$ is deterministic. In (12), use $Z=1$ in (1) when $J\ge U$. The logarithmic reciprocal sum differs from $(\log J-mh)/L$ by $O(W^{-2}+(\log R)/L)$, and if $J<U$ the positive part divided by $L$ is at most $(\log R)/L$. The intermediate dyadic range costs $O((1+W+\log R)/L)$ after normalization. The remaining indices satisfy $|j|<2^m/L^4$, so completing the square bounds the normalized image count by $O(W/L^4)$. All errors are $o(1/W)$.

Uniformly in $i$, counting the multiples of each prime in the shifted interval introduces $O(1/X)$ per prime. Summing singles gives $\log(\log(3X)/\log Y)+O(1/L)=h+(\log J)/(2L)+O(W^{-2})$. For any distinct pair actually occurring, the product is at most $3X$. Thus the probability of the pair is $O(1/(pq))$ and both primes belong to $[Y,3X/Y]$, an interval of reciprocal mass $O(1/W)$ even when empty. The first two inclusion-exclusion bounds give (13). For (14) the quotient $b/z$ is free of primes below $Y$, and $\log(3X/z)\asymp L$ for $z\le T^{2\eta}$ and $\eta<1/8$. The one-class sieve is admissible since $(3X/z)^{c_0}<Y$. Summation over $z$ costs $O((1+2\eta L)/L)$.

The exceptional set may vary with $A$. At fixed $A$ the excess in averaging its divisibility counts over $i$ is at most $T^{-1}\sum_{p<Y}\log p=O(1)$. For prime powers the expectation at fixed $i$ is bounded by a constant times $\sum_p(\log p)/(p(p-1))$. The order of averaging in the proof handles both errors without an independence assumption on $E$.

After Markov's inequality at the fixed threshold $\eta L$, the discarded fraction is $o(1/W)$. A fully smooth row outside this loss has label at least $XT^{-\eta}>T$. A row of $S$ outside the loss with $z_i>T^{2\eta}$ has label at least $YT^\eta>T$. Distinct rows cannot carry the same such label. Excluding fully smooth rows before counting the second contribution gives $h-O(\eta)+o(1)$ per row of $S$. Since $|S|/T=O(1/W)$, taking the lower limit and then letting $\eta$ decrease proves (11). Under exact valuations the remaining labels have at most $3T/L$ possibilities. Powers exceeding $3X$ prescribe all low valuations by the Chinese remainder theorem. The slopes $-1/2$ and $h-1/2$ give the claimed leading minimum.

### Precision for the original modulus

For the original primorial, the count on the unshifted interval differs from the count after the shift by $O(T)$, negligible after division by $X$. If the real cutoff is prime, the distinction between strict and non-strict costs $O(1/Y+1/X)$. The [smooth count in the original construction](../upper-bound.md#counting-the-fully-smooth-positions) uses only integer counting with bounded endpoint errors, the prime estimates and partial summation. The same bounds hold for real $X$ with rounding errors $O(1/X)$ in the normalization. For $v_J\le2$ distinct primes above $Y$ cannot both occur. Thus the full estimate with $\rho(v_J)$ has error $O(1/L)$ on both sides of two.

The derivative of the integral in $\rho$ has zero moving endpoint term and interior derivative $1/(t(v-t))$, bounded on $1\le t\le v-1$. This gives the continuous derivative at two and the uniform estimate for $v_J=2+O(1/W)$. The derivative in $\log J$ follows by the quotient rule. The floor in $u_0$ changes the argument by $O(H_0/(TL))$. Integration therefore gives the claimed expansion with signed $t=\log(J/J_0)$.

For $Z=L/W^2$ one has $M/J_0=W^2\prod_{p\mid P}(1+1/p)$, between $W^2$ and $O(W^3)$. The shift in the logarithmic endpoint is therefore $O(\log W)$. For $J\ge M$, integrate $1/(L-t)$ from $\log M$ to $\log J$ to obtain the reciprocal main term, at least $\Delta/L$. The error in (1) is $O(1/L+\Delta/(LW))$ after normalization. For smaller $J$, nonnegativity suffices. The strengthened exception hypothesis gives discarded fraction $O((\log W)/L)$ with fixed $\eta$. Since $h>1/2+\kappa$, this $\eta$ can be chosen to leave a strict margin above $1/2+\kappa$ on the extra contribution per hit. This proves (15) for $t\ge0$. For negative $t$, the derivative of the smooth contribution alone suffices. At $J_0$ completing squares gives $|S|=O(T/L)$, so exact low valuations give the matching average with error $O(1/L)$.

## Adversarial-positive pass

I revisited the claims using the neighboring project results and the extreme choices of the parameters.

* **Lines 34–50 and 221–258.** The shorter boxes, the sum on $|k|\ge|j|$ and the exclusion of one residue per prime of $B_0$ permit the error $O(T(ZW^2+\Delta^2)/L^2)$. The older count of full images in [the upper construction](../upper-bound.md#a-common-set-of-positions-for-the-large-primes) gives an upper bound on positions and by itself supplies no lower bound on the union of prime directions.
* **Lines 264–319.** The lower estimate allows arbitrary high lifts and the stated adaptive low exceptions. Under the additional equality of low valuations the upper estimate also holds. The example of a one-class coherent start gives a different law for the residues of the high primes.
* **Lines 323–371.** The comparison with the original construction uses the stronger uniform exception bound. The sign of the correction in (15) is supported on both sides of $J_0$, with the stated additive error. This concerns the average over the low start for fixed high maps.

The unrestricted lower bound remains **CONJECTURED**. The review verifies the paper arguments only.
