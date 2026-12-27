# Math Skeptic audit of divisor counts around the interval length

**Target** [Counting divisors on both sides of the interval length in Erdős Problem #461](../gap-escape-transfer.md), 239 lines, SHA-256 `9e71f6461a53eba9d765f1abfc7d39f835b1382d1995be6cfb0cbbf8df3d7618`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 18 groups, all confirmed in the reviewed version.

## Summary

**PROVEN (pen and paper).** Under $f(n,T)/T\to0$, one restriction on $p$ for each $d$ gives the harmonic comparison in (4), including a positive range of $t_0$ above zero. The theorem supplies a common limiting density on both sides of zero, an upper bound for nonnegative tests of the remaining red primes, and removal of the restrictions on the underfilled side. The estimate for weights varying with $q$ includes an additive error. The unrestricted interval problem remains **CONJECTURED**.

## Claim ledger

Locations refer to the target. P means PROVEN by pen and paper and C means CONJECTURED.

| ID | Location | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | Preamble | Scope of the uniform linear bound | C | C | OK |
| 2 | §1, (1)–(2) | Disjoint ranges, uniqueness with distinguished primes and rounding | P | P | OK |
| 3 | §2, (3)–(4) | Simultaneous restriction and the two weighted comparisons | P | P | OK |
| 4 | §3, (5) | Sizes of the progression and the batch contribution | P | P | OK |
| 5 | §3, (6) | First and second moments with a singleton product | P | P | OK |
| 6 | §3, (7) | Discrepancy over prime moduli | P | P | OK |
| 7 | §3, (8)–(9) | Residue lists and simultaneous choice of tests | P | P | OK |
| 8 | §3 | Application of the inverse sieve, including arbitrary representatives | P | P | OK |
| 9 | §4, (10)–(11) | Uniform comparison above the threshold and bad primes | P | P | OK |
| 10 | §5, (12) | Independent model, total mass and the second consequence | P | P | OK |
| 11 | §5 | Rounding and signed weights | P | P | OK |
| 12 | §5 | Ordered and unordered labels, narrow bins and Poisson comparison | P | P | OK |
| 13 | §6 | Discarded configurations in the product model | P | P | OK |
| 14 | §6 | Restoring all patterns on the underfilled side | P | P | OK |
| 15 | §7, (13)–(14) | Boundary estimates and the continuous kernel | P | P | OK |
| 16 | §7 | Convergence and positivity of the kernel average | P | P | OK |
| 17 | §7 | Squeezing intervals and convergence on compactly supported tests | P | P | OK |
| 18 | Completion matrix and scope | Dependencies and additional restrictions on actual marks | P | P | OK |

## Adversarial pass

**Groups 2–5.** The fixed ranges of $p,q$ are disjoint and lie above the batches since $Ae^{r_2}=o(L)$. For fixed distinguished primes, each factorization of an allowed squarefree $h$ recovers all specified batches by disjointness. The possible block and batch variations multiply $h$ by at most $2^{k+1}$ from the rounded product. There are $O(W^3)$ primes in $z$, and $k\le W$. Hence the logarithms of the lower products are $o(L)$ uniformly. The identity $Nw=e^{-At_0}\prod_jD_jw_j$ gives the lower bound in (5) because $D_jw_j\ge B/2$ and $k\log(B/2)\ge(1000c-o(1))A$. This leaves the required margin after losing $cA$.

The progression contains $R=QN+O(1)$ terms and $Q\ge T^{a_0}$. The first and second moment moduli are coprime to $pd$, with logarithms $o(L)$ even when the two batch choices differ everywhere. Their relative errors are thus $o(\zeta)$ uniformly. In the second moment the common $z$ contributes $1/z$ once. Within one batch a repeated choice contributes $w_j$, and the total for distinct ordered choices is bounded by $w_j^2$. Multiplication is valid since the batches use disjoint primes. The extra factor $\prod(1+w_j)$ tends to one.

**Groups 6–8.** The nonzero frequencies $j/q$ for distinct prime moduli are distinct reduced fractions at separation at least $1/(4Q^2)$ on the circle. The disjoint arc estimate in [Gap scale, §3](../gap-scale.md#3-passing-to-the-residue-selected-by-q) therefore bounds the total squared discrepancy by $O((R+Q^2)Rw/Q)$. The bias from the zeroth coefficient is uniformly $o(\zeta Rw/q)$. Dividing by the squared threshold proves (7). For each nonzero first coordinate the map of the second coordinate in the list definition is a bijection. Substitution then gives
$$
 \theta_C^3\ll L^3/(Nw\zeta^2)
            \le \exp((-880c+o(1))A),
$$
which suffices for (8).

A separate exceptional set for each lower pattern would be insufficient. For fixed $d$ the proof selects one violating test per prime whenever possible. The primes in $z$ and all selected batches, their grouping, and the residues of $n+r_p,pd$ on their union determine $H$ once $R$ is given. The list test also needs $Q$. The logarithm of the encoding cost apart from $Q,R$ is $O((W^3+WB)(Ae^{r_2}+W))=o(L)$ since $\kappa<\tau/4$. Including $Q,R$ still leaves at most $T^{2a}$ groups per dyadic block. The [inverse sieve, Corollary 4](../inverse-sieve.md#4-arbitrary-representatives) permits representatives in $[0,T]$. The chosen ones satisfy $p\mid n+r_p$, the two size parameters sum to $3a<\epsilon_*$, and all tested $p$ are below $\sqrt T$. Thus [the second bound in Theorem 1, (2)](../inverse-sieve.md) applies with the required vanishing hypothesis on $f/T$. Choosing a violating $d$ along a subsequence would contradict the same theorem. This gives the uniformity in (3) without taking a union bound over $d$.

**Group 9.** For retained primes $p$, a selected bad residue has total reciprocal prime mass bounded as in (10), using $\log q\ge a_0L$ and $q>Q$. For fixed $q$ the sum of $1/h$ over batch choices is $w/(pqd)$. Applying $T/h+1$ to each choice separately costs at most a factor $1+\exp(cA+O(W))$. A full block has reciprocal mass comparable to $1/L$ by [the uniform prime estimate](../gap-escape-profile.md#4-arithmetic-transfer). There are only $O_{a_0}(1)$ prime divisors of $d$ in that block. Thus the total bad contribution, on either side, is below $e^{-100cA}$ times the full harmonic mass for large $T$. This yields the multiplicative estimate for template weights. On a bounded family, an additional error bounded by $e^{-80cA}$ times the weight supremum covers tests distinguishing the individual primes $q$.

**Groups 10–12.** Expanding the product in (12) and taking logarithms gives $\mathcal Z\sim U$. The normalized mass $1/(\mathcal ZD')$ is precisely independent inclusion with odds $1/\ell$. At fixed $D',p$, cutting $t$ to a fixed compact interval bounds the reciprocal $q$ sum by $O(1/U)$ even after allowing the full boundary blocks. This cancels the factor $\mathcal Z$ before summing over $p$. Positivity allows dropping all upper restrictions for this estimate, and the weighted version retains the factor $1/p$. Signed tests require absolute values on the error terms. Rounding a compactly supported test is controlled by its oscillation on the stated scale, including the boundary of its support.

Within a free bin the diagonal removed from the ordered square has weight $\sum\ell^{-2}$. For a full bin the continuous intensity is comparable to $e^{-r}2^{-\lceil100r\rceil}$, so the error $O((Ae^r)^{-100})$ is uniformly smaller. Summing over all bins, including the short final ones, converges with total error $O(A^{-100})$ since $1+100\log 2<100$. The discrete independent probability of a squarefree configuration divided by its Poisson probability is the same $1+o(1)$ for every such configuration. This also gives vanishing Poisson mass outside the squarefree configurations. The additional coupling by bin means controls bounded tests. Unbounded weights require the separate discrete comparison.

**Groups 13–14.** Under (12) the union bound for the lower shell caps costs $O(1/W)$. In the reserved range the allowed window for $k$ contains the mean with a margin of order $W$ on each side. The variance bound gives failure probability $O_\tau(1/W)$. An interval split by a shell boundary contributes at most two incomplete batches. The sum of their reciprocal weights tends to zero, as does the sum of squared reciprocal weights of the full dyadic intervals. The count above shell $r_1-1$ has the asserted asymptotic in probability by the same variance estimate. Section 5 bounds the harmonic cost of these events on a compact interval. For the deleted $p$ one must first sum over $q$ to save the factor $1/U$, then apply (3) with $d$ fixed by $D'$. On $h\le T$, each deleted choice has incidence mass at most $2/h$. This last comparison does not extend to arbitrary overshoots.

**Groups 15–17.** The block endpoints affect the expression for $s$ only within distance $O_I(1/U)$ of $a_0$ or $a$. For fixed $D'$ these neighborhoods have reciprocal $p$ mass $O_I(1/U)$. There the upper bound for the $q$ sum still gives a second factor $1/U$. After summation over $D'$ the total boundary error vanishes. A contributing $D'$ can have only a bounded number of prime factors in the distinguished ranges. Their individual reciprocal weights are at most $T^{-a_0}$, small even after multiplication by $\mathcal Z$. On the integration interval in (14) both denominators stay bounded away from zero. This verifies the uniform passage from the $p$ sum to the integral. Continuity of $J$ follows by dominated convergence, since the possible endpoint equalities form a finite set of $u$ for each $v$.

The estimate near $u_\ell=0$ uses [the elementary prime sum](../giant-dichotomy.md#1-divisors-built-from-successive-prime-ranges) with $|e^{-bu}-1|\le bu$. The independent inclusion probabilities differ from the reciprocal primes by a summable error tending to zero on this range of marks. The integer Laplace transforms therefore converge as stated. The function $J(-\log s)$ vanishes near zero, so polynomial approximation applies on the full closed unit interval. The event in the positivity proof has a probability bounded below for a fixed small cutoff $\rho$. The lower primes are independent of that event, so Markov's inequality can be applied conditionally. Finally a fixed enlargement and contraction before sending $T$ to infinity absorbs the rounding error on both the incidence and harmonic sides. Bounded mass on compact intervals then gives the test function conclusion.

## Positive pass and scope

**PROVEN (pen and paper), additional consequence.** The limiting coefficient in assertion 1 can be evaluated explicitly. Let $\gamma$ denote Euler's constant. Then
$$
 C=e^{-\gamma}\lambda^2 .
$$
Indeed, the limits of the integer Laplace transforms in §7 are precisely $F_{1,\infty}(b)$ in [Prime shares, (4)](../prime-shares.md#2-the-distribution-of-the-logarithm). By [Lemma 2 there](../prime-shares.md#3-densities-and-constants), including the case $a=1$ at infinite height, the corresponding density is $e^{-\gamma}A_1(v)$. For $0<v<1$ the defining convolution has only its first term, so $A_1(v)=1$. The polynomial approximation for $J$ in the target therefore gives $C=e^{-\gamma}\int_0^1 J(v)\,dv$. Changing variables $s=1-u-v$ at fixed $u$ covers the full interval $(a_0,a)$, because $1/3+a<1$. Hence
$$
 \int_0^1 J(v)\,dv
  =\int_{\delta_*}^{1/3}\frac{du}{u}
     \int_{a_0}^a\frac{ds}{s}
  =\lambda^2.
$$

**Groups 1, 3 and 18.** The simultaneous choice of $\mathcal P_d^*$ leaves the lower red choices free subject to their stated constraints. Extra labels are permitted with the same multiplicities in the harmonic and incidence sums. For the additive error with individual $q$ weights, all labels of each fixed template and $q$ are summed before taking the supremum. The scope statement correctly limits the comparison to divisor incidences. Conditioning an equality on unselected actual marks would require a further argument.
