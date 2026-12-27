# Math Skeptic audit of sparse exceptional positions for Erdős #461

**Target** [Sparse primes on exceptional positions](../gap-escape-sparse.md), 239 lines, SHA-256 `eafe6452ce306b5a30a1ce522324a2bac283b3aae7eb54a5b41102cfe1f722b3`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 16 groups, all confirmed in the final text.

## Summary

Theorem 1 is **PROVEN** by pen and paper. The two estimates apply on every fixed compact interval of the transfer range. The first controls incidences on exceptional positions with absent or very late onset. The second requires no failed test and handles the other onsets after the first mesh point. The choice of the first point uses the normalized gap hypothesis. The unrestricted lower bound remains **CONJECTURED**.

## Claim ledger

Line numbers refer to the reviewed text. The PROVEN rows use pen-and-paper arguments.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| S1 | 5–13, 239 | Unrestricted problem and scope | CONJECTURED | Confirmed |
| S2 | 17–44 | Incidences, parameters and two exclusions | PROVEN | Confirmed |
| S3 | 46–48 | Prefix comparison and common starting scale | PROVEN | Confirmed |
| S4 | 50–62 | Reciprocal interval sum and divisor bound | PROVEN | Confirmed |
| S5 | 64–80 | Simultaneous typicality and lower recovery | PROVEN | Confirmed |
| S6 | 82–84 | Terminal count and separation of cells | PROVEN | Confirmed |
| S7 | 86–110 | Signed data and underfilled endpoints | PROVEN | Confirmed |
| S8 | 112–127 | Weights and reconstruction on both sides | PROVEN | Confirmed |
| S9 | 128–135 | Harmonic factors and exponent in (8) | PROVEN | Confirmed |
| S10 | 137–145 | Later onset below the final range | PROVEN | Confirmed |
| S11 | 147–161 | Upper mesh, terminal range and slot locations | PROVEN | Confirmed |
| S12 | 163–165 | Transfer across batches and light prime | PROVEN | Confirmed |
| S13 | 167–179 | Common large prefix and compensator intervals | PROVEN | Confirmed |
| S14 | 181–203 | Differences, exchange and recovery | PROVEN | Confirmed |
| S15 | 205–212 | Summable bound on tagged pairs | PROVEN | Confirmed |
| S16 | 214–220 | Small differences and order of limits | PROVEN | Confirmed |

## Adversarial-negative pass

### The first scale

If $X_i>T$, the label occurs only once since any repeated label divides the difference of the two positions. Thus $\Pr(E)=o(1)$. Fix $0<a,b<1$. Every candidate for the prefix count $B_I(a,b)$ is below $T$, so divisibility is the same for $n+I$ and for $X_I$. The two counts in the interval and on a uniform integer in $[1,T]$ have expectations differing by $O(T^{-b})$ by rounding each progression separately.

The [large-prime comparison](../large-parts.md) applies with cutoff $aL$ and gap threshold $\xi L$. Its upper bound in the limit is $O(\xi/a)$ by (1) and the bound on $\Pr(E)$. Letting $\xi$ decrease proves convergence in total variation. The truncated prefix count at $2^{\lceil1/a\rceil}$ is a bounded function of these exact large prime factors. It agrees with the full count on the uniform integer and on rows outside $E$. Its contribution on $E$ is $o(1)$ because of truncation. Comparing the two expectations therefore gives $\mathbb E[\mathbf1_E B_I(a,b)]=o(1)$, even if the untruncated function is unbounded on $E$.

For every fixed integer $k$ one can meet the bounds $e^{-11k}$ for the first $k$ choices $a=b=1/m$ beyond a sufficiently large threshold and require $\sqrt W\ge k$ there. Taking these thresholds strictly increasing and setting $j_0=k$ on successive intervals gives (2). For any fixed positive $a,b$, a single $1/m$ below both parameters dominates its count by monotonicity. The same starting sequence works for all of them.

### Counting tools

The [weighted prime sum](../gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) gives $\sum x(p)/p\le H+O(1/A)$ on any interval of length $H\ge1$. In (3) one may ignore intervals strictly below zero. If the upper endpoint $v$ is positive and $v>2H$, then $2x(d)/v\ge1$ on the interval. For each fixed complementary factor $d/p$ the inner prime sum still has length $H$. The Euler product bound for the complementary factor is $O(1+v/y)$, so for $v\ge y$ the result is $O(H/y)$. The easier Euler product range also covers $d=1$. For (4), the condition $x(e)\le U$ gives $e\le T$ and the estimate follows by rounding a single residue class.

For (5), neither distinguished prime nor any reserved batch reaches below these cutoffs for large $T$. The sum of the lower-tail failure probabilities on the geometric mesh tends to zero. Without an onset, the actual count below $Y$ is less than $(1+\delta)j$, leaving at most $2\delta j$ omissions for recovery of the lower red product. The logarithmic growth rate in the binomial estimate is at most $2\delta\log(e(1+\delta)/(2\delta))<0.001$. The terminal threshold satisfies $D\ge U^{1-4\tau}$ because $j_D$ misses $(1-3\tau)W$ by at most $(\eta/100)W+1$. The expected count above $D-1$ is at most $4\tau W+O(1)$ before adding the distinguished primes. This gives the claimed tail estimate by exponential Markov. The reciprocal mass of primes in a unit interval starting at $k$ is $O(1/k)$. Summing the squared bounds accounts for the exclusion of nearby red pairs after allowing the batch shifts.

### Two signs and two endpoints

Every signed cell starts with one red prime and has at least one other actual prime. Retaining and adding a prime gives two distinct entries. All cells are disjoint, so both endpoint products are squarefree. A pair of primes in one cell changes the size by at most one relative to doubling the original contribution. The total size error is $O((\log Y)^2)$, dominated by the lower product in (5). Orienting the signed discrepancy to be nonnegative ensures underfill on the negative side after the lower product is dropped. On the positive side the lower product suffices for the smaller discrepancy, and removal of $z$ suffices in the other case. The endpoints need no further guard because (4) applies directly.

The two weights multiply to one on the original incidence. They can depend on the row and all original choices, since the signs and auxiliary data are fixed once per incidence before applying Cauchy–Schwarz. At an endpoint mark the cells with pairs and order the two primes in each. The conditional sampling probability times the weight gives $N_C/(\lambda_C(N_C-1))\le2/\lambda_C$. The missing primes in any specified cells contribute at most $\lambda_C$ per cell on summing the $N_C$ possibilities with weight $\lambda_C/N_C$. The bound in (6) controls the lower red product on that row.

The asymmetric deletion is important. On the positive endpoint, the interval constraint restricts the sole remaining unknown $z$ to $O_K(1)$ cells, each with at most $Y^{0.02}$ candidates. On the negative endpoint all unsigned upper factors remain, including $z$ if designated. After fixing the other missing cells and their exact original primes, the size of the last missing prime is in a fixed-length interval. The cells it can occupy are in the interval enlarged by one at either end and lie above $Y$. The reciprocal sum is therefore $O_K(1/Y)$. No additional enumeration of which retained prime was called $z$ is needed. These reconstructions determine the original $h$ and there are boundedly many original designations for that product.

The sum over missing cells costs at most $\exp(\sum_C\lambda_C)\ll V/Y$. After summing endpoint incidences by (4), paired cells have factors at most $(2/\lambda_C)\lambda_C^2$. Summing subsets of pair cells therefore costs $O((V/Y)^2)$. The unsigned factors cost $O((V/Y)(1+\log Y)^2)$ by (3). Combining these costs with (6) and the geometric mean of the two endpoint estimates yields a power of $Y$ bounded by
$$
 0.001+4\cdot0.00001+(0.02-1)/2=-0.48896
$$
before the logarithmic factor, sufficient for (8).

### Two uses of the signed sums

For a later onset at $j_*$ with predecessor $j$, the inequality $(1+3\eta)j_*<(1+4\eta)j$ holds eventually even after taking the ceiling. The upper endpoint $(1+\kappa)j$ lies below $(1-\tau)W$ in this range. The [crowding proposition](../gap-escape-crowding.md) therefore supplies activity in each complete shell used by the late case of [the signed sums theorem](../gap-escape-signs.md#1-ranges-of-marks). Merging the tiny bins into cells keeps at least two actual primes in every signed cell. The exclusions of nearby red pairs and excess counts ensure unique red marks there and the required bound on the number of signs. The discrepancy $Y^{1-\xi}$ is at most half the lower size $Y^{1-\xi/2}$ eventually. The two error series over the increasing mesh tend to zero since both the failure probability and the endpoint estimate are summable there.

In the upper range, suppose no light prime has size at least $\gamma U$. The value of $u$ may depend on the incidence, but the geometric mesh on which the signs theorem is applied is deterministic. The next point $v$ satisfies $u\le v\le1.001u$, giving
$$
 B e^{0.01v}=Ue^{-0.99v}\ge H e^{0.00901u}.
$$
This exceeds the last light size if present. With no light prime, $\log D\le(1-3\tau)W$ and $\log U=W-2\log W$ give $u\ge2\tau W$ eventually, so the lower endpoint exceeds $D$. The upper endpoint lies below $a_0U/3$ for sufficiently large fixed $R$. Thus the two distinguished primes never enter a signed shell. The boundary exclusion is needed only for the other red choices. Within the reserved batches the permitted motions keep the same occupied shells and change a signed sum by $O(1/W)$, absorbed by the slack $B/10$ since $B\ge1$.

The upper-case failure probabilities sum to $O(R^{-a})$ by geometric growth of $v$. On successful incidences every chosen signed mark is above the last light one and has no second red mark in its cell. The discrepancy is at most $B/5\le H/5$. If a last light prime exists, use it as $z$. Otherwise (5) already gives the compensation. All choices are covered by a single application of (8) at $Y=D$, since the data there can be selected per incidence. This proves the reduction to (9), with the stated order of limits.

### Divisors on the same row

For fixed $R$, choose $\beta<\gamma$ sufficiently small and then $\beta'$ even smaller. Markov's inequality for the total size below $\beta U+1$ gives a loss $O(\beta/\gamma)+o(1)$ for the first bound in (10). Missing the interval $[2\beta'U,\beta U/2]$ costs $O(\beta'/\beta)$. The two distinguished primes lie above these ranges. The lower compensator intervals up to $D^{0.8}$ lie below $D$ since $0.8\cdot1.1<1$. Their failure bounds sum from $e^{j_0}$ to $o(1)$ on dyadic scales.

When two divisors have the same prefix, their common divisor contains it, so each difference size is at most $\gamma U/20+O_K(1)$. A factor exclusive to one divisor is blue for the other. If $2s<D$ the next mesh cutoff above $2s$ bounds both difference counts. Otherwise $\log s\ge\log D-\log 2$, so even adding $10\tau W$ red factors per divisor above $D$ leaves fewer than $10^{-3}\log s$ factors in either difference. The same bound for blue marks below $s^{0.8}$ follows by using a mesh point at least that large, including the first one if necessary.

For the smaller $s$, the prime in $[5s,s^{1.1}]$ must be common to both divisors. For the larger $s$, the light prime in (9) is also common since $s\le\gamma U/10$, and $\log U\le 1.3\log s$ follows from $D\ge U^{1-4\tau}$ and $s>D^{0.8}$. The low factors exchanged at the endpoint have total size $O(s^{0.8}\log s)=o(s)$. Thus deletion of the common prime gives both inequalities in (11).

For reversal, all actual marks below $M$ absent from the endpoint are precisely the low common factors. Both difference sets were retained. The factors at or above $M$ other than the two tags recover the remaining common factors except $z$. Hence the required size of $z$ lies in a fixed-length interval. At smaller $s$ the mesh bounds the number of possibilities by $O(\log s)$ and otherwise the light cells bound it by $O_K(D^{0.02})=O_K(s^{0.025})$. Both costs are $O_K(s^{0.03})$. This counts ordered pairs even when many divisors occur at a row.

The reciprocal sum in (12) has logarithmic rate at most $10^{-3}\log(2000e)<0.009$ by the factorial bound. One of the difference products has a prime of size at least $s/\log s$, and after selecting its side and the other factors the constraint on the two sizes restricts that prime to an interval of bounded length. Its reciprocal sum is $O_K((\log s)/s)$. The remaining high factors satisfy (3) with lower cutoff $s^{0.8}$ and interval length $3s^{1.3}$. The combined exponent before the logarithmic factor is $0.03+0.04+0.02+0.5-1=-0.41$. Thus the bound by $O(s^{-0.3})$ suffices. Counting ordered tags at the time of summing the products avoids a separate divisor count.

After removing these pairs, two survivors on a row with the same prefix cannot differ at any mark of size at least $2e^{j_0}$. Such a mark would put the maximum difference size in a dyadic interval beginning at least at $e^{j_0}$. The next mesh point exceeds $j_0+\log 2$ and gives at most $2j_0$ actual marks below that cutoff. The number of possible remaining divisors per prefix is then at most $2^{2j_0}$. The bound in (2) dominates this with room for the constant from designations. The constants $\beta,\beta'$ are fixed first for any fixed $R$ and permitted error in (10). The limiting error can then be sent to zero, followed by $R\to\infty$.

## Adversarial-positive pass

I checked the scope and possible improvements against the local inputs.

* **Lines 35–48.** A single slow sequence suffices for all fixed prefix parameters. The proof establishes the assertion for every mesh start satisfying (2). It does not justify dropping that requirement in favor of an arbitrary $\sqrt W$ start.
* **Lines 86–135.** The weighted counts permit signs selected separately at each incidence. Only the positive endpoint may need the light prime removed. This asymmetric rule keeps a full reciprocal saving at the negative endpoint.
* **Lines 137–220.** In the first part of Theorem 1 no exclusion of the failed tests is needed. Only the second part uses activity from the crowding result. These two parts cover the sparse class required by the main gap argument. Neither part supplies a bound on the unrestricted exceptional incidence count.

All cited local arithmetic and counting inputs now carry paper proofs. The unrestricted linear lower bound remains **CONJECTURED**.
