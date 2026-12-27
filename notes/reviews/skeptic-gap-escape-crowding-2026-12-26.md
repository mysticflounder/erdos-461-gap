# Math Skeptic audit of the crowding argument for Erdős #461

**Target** [From sums over divisors to crowded prime ranges](../gap-escape-crowding.md), 147 lines, SHA-256 `a7ff4b0681324125f6b1a94db192caf3d20efcc834d452f5d55432ee2bd0d318`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 12 groups, all confirmed in the final text.

## Summary

Proposition 1 is **PROVEN** by pen and paper. The largest failing test can be selected without inspecting the red subset below its scale. This permits the cancellation estimate on each arithmetic progression. Outside the failing class, strong onset and typical red counts force the stated range of active marks. The unrestricted lower bound remains **CONJECTURED**.

## Claim ledger

Line numbers refer to the reviewed target. The PROVEN rows use pen-and-paper arguments.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| C1 | 5–13 | Unrestricted problem and scope | CONJECTURED | Confirmed |
| C2 | 17–35 | Transfer family and parameter ranges | PROVEN | Confirmed |
| C3 | 36–47 | Inactive count and shell tests | PROVEN | Confirmed |
| C4 | 49–56 | Two conclusions of Proposition 1 | PROVEN | Confirmed |
| C5 | 58–65 | Simultaneous typical counts | PROVEN | Confirmed |
| C6 | 67–74 | Unique assignment and deficient index | PROVEN | Confirmed |
| C7 | 75–85 | Recursion and replacement products | PROVEN | Confirmed |
| C8 | 87–102 | Free lower subsets and signed integral | PROVEN | Confirmed |
| C9 | 103–116 | Progression size and profile estimate | PROVEN | Confirmed |
| C10 | 118–125 | Reciprocal sums and convergence over scales | PROVEN | Confirmed |
| C11 | 127–133 | Activation at each weakly dense point | PROVEN | Confirmed |
| C12 | 135 | Propagation, rounding and coverage | PROVEN | Confirmed |

## Adversarial-negative pass

### Rows, marks and simultaneous exceptional sets

For fixed $\tau>0$, the upper endpoints of all tested shells are below the reserved range because $(1+2\eta)(1-\tau)<1-\tau/2$. This also puts the tested marks below the distinguished primes for all large $T$. In a shell $r$, the number of bins is at most $1+e^{r+1}2^{\lceil100r\rceil}$. Each inactive bin has fewer than $e^{100r}$ actual marks. The logarithmic rate of their product is at most $101+100\log 2<172$. This proves (1) also when the final bin is shorter.

The [prime sum](../gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) over an entire shell is $1+O((Ae^r)^{-1})$. Possible endpoints cost at most $O(e^{-Ae^r})$. Replacing $1/p$ by $1/(p+1)$ changes the sum by at most the sum of $1/p^2$. In both independent models, the variance of a count is at most its mean. The count below $D$ has mean $j+O(1)$ and the count in the tested shells has mean $O(j)$. This gives the stated bounds in item 1 with failure probability $O_\epsilon(1/j)$. In each shorter interval of item 2, taking every third complete shell gives $\gg_\eta j$ independent occupancies with means bounded away from zero. Chebyshev gives failure probability $O_{\eta,m}(1/j)$. The mesh grows by a factor at least $1+\eta/100$, hence the sum of failure probabilities is $O_{\eta,m,\epsilon}(1/j_0)$. It suffices that $j_0$ tend to infinity at any rate.

The transfer input needed here is the upper bound for nonnegative tests on red choices below the reserved batches. The events above use whole shells of individual primes. They do not require distinguishing primes inside a batch. The compact support in $t(h)$ can be enlarged by a fixed margin inside $(-\infty,c)$ for the rounded coordinate of a template.

### Disjoint assignment and control of the reverse count

The assignment uses the largest failing mesh point of each incidence, without first discarding rows on the basis of smaller-scale red counts. Each incidence has a unique assignment if any test fails. After assignment one imposes item 1 at that point alone. The discarded mass on the support of the test is $o(1)$ by the simultaneous probability estimate, so the signed error is at most this mass times $\|\psi\|_\infty$. Keeping the full simultaneous typicality test inside the sum over completions could impose constraints on the lower subset.

The first failing chain is then determined by the actual row and the red marks above $D$. The bound $u_k\le j^2$ holds in its shells. If none of the earlier indices is deficient, $N_k>D^\alpha$ there and $1+N_k-u_k\ge N_k/2$. Recursion gives
$$
 D^\alpha\prod_{k<l}\big(2^{-2^k}D^{\alpha 2^k}\big)
 = 2^{1-2^l}D^{\alpha 2^l}.
$$
At $l=m$ the same calculation applies to the inactive count if this last test also fails to find a deficiency. Since $\alpha 2^m>400>172(1+2\eta)$, (1) precludes that case. This supplies a unique first deficient index. Taking the smallest admissible prime there leaves no multiplicity from this choice.

With $b$ and $l$ fixed, all earlier red marks of the chain are still in $b$. Thus $B_l$ is fixed even when several primes can play the role of $z$. The final index uses only inactive candidates, the same subset of actual marks used to define its deficiency. For the reverse count one may omit every earlier shell independently or choose one actual mark outside $b$ there. This gives exactly $B_l$ distinct products coprime to $b$, by unique factorization. The empty product handles $l=0$.

### Signed completion and arithmetic progression

For a fixed row, chain, distinguished primes, $b$ and $z$, changing the lower red subset does not affect membership in $E$ or weak density at any point. Each higher test uses red marks above $D$ and its actual counts are row functions. Thus no higher failure can be created or destroyed. Changing a lower test cannot alter the largest failure. At the chosen point the chain, deficiency test and choice of $z$ use only the row and upper red marks. All conditions on $p,d$ and the reserved batches in the [transfer family](../gap-escape-transfer.md#1-the-family-of-divisors) persist. The shell cap $\lceil W^2\rceil$ cannot remove a subset of size at most $2j$.

At fixed cardinality one can therefore sum over the full lower subset family. The function $\psi$ enforces its own support, without any additional truncation in the translate. Its reflection has the same vanishing moments. The [fixed-cardinality clause in Proposition 1](../gap-escape-profile.md) is applicable to each of $O(j)$ allowed sizes before taking the expectation of $P_j(i)$. The center $U-x(bz)$ may vary with all the upper choices. The order in (4) is essential. Take absolute values after summing the lower subsets for each fixed cardinality, bound the number of $z$ by $D^\alpha B_l$, then enlarge the sums of the resulting nonnegative quantities.

Each contributing choice admits a completion with $|t(h)|\le C$. Since the lower product has scaled log at most $2jD$, one gets
$$
 e^{r_l}-C\le U-x(b)\le D^{1+2\eta}+2jD+C.
$$
Spacing by three shells gives $x(a)\le e^{r_l-2}/(1-e^{-3})<e^{r_l}/2$. Thus the logarithm of $T/(ba)$ is at least $A(D^{1+\eta}/2-C)$. Even after rounding the number of rows in the progression its logarithm exceeds $AD^{1+\eta/2}$ eventually. The step $ba$ has no prime factor with $1\le x<D$. The actual lower primes on that progression are precisely those in the arithmetic law of the profile estimate, since $AD=o(L)$.

The Euler product for $a$ has logarithm at most $2\eta j+O(1)$. For $b$, the upper mesh endpoint gives $AD^{1+2\eta}=o(L)$, so even the smallest relevant $b$ exceeds $T^{1/2}$ by a factor tending to infinity. The [uniform sieve in Lemma 2](../gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) on full dyadic intervals costs $O(1/(AD))$ in reciprocal weight per interval. One can sieve just through $\exp(AD/2)$, avoiding any ambiguity at the prime endpoint. The $O(AD^{1+2\eta})$ intervals give the other $O(D^{2\eta})$ factor. The distinguished primes each exceed a fixed positive power of $T$, so their ordered choices among factors of $b\le T$ are bounded. The polynomial factor $j^{m+2}$ from cardinalities and chains is absorbed by the exponential saving $D^{-c_0+\alpha+4\eta}$. The exponent is negative, and summation remains valid when $j_0$ grows arbitrarily slowly.

### Propagation

At a weakly dense point the earlier occupied shells of item 2 end with a margin of at least $\eta j/4$ before the tested interval in §4. For large $j_0$ they supply all $m$ separated predecessors. The second occupied block is contained in the tested interval, so at least one active mark occurs there. By the next point beyond $(1+2\eta)j$ the actual count includes its whole bin, hence at least $e^{100j}$ marks.

The stronger onset threshold bridges the first part of the mesh since $(1+\delta/2)(1+2\eta)<1+\delta$. At a later putative first failure of weak density, the last mesh point at most $j'/(1+2\eta)$ is already weakly dense. It lies within a factor $1+3\eta$ of $j'$ for large $j_0$, so its exponential count contradicts failure. Neighboring active intervals overlap because $(1+3\eta/2)(1+\eta/50)<1+2\eta$, with margin tending to infinity in shell indices. The terminal mesh point reaches at least $(1-\tau)W/(1+\eta/50)$, giving coverage through $(1-\tau)W$ including the rounding in (3).
## Adversarial-positive pass

I revisited the claim ledger against the exact local inputs.

* **Lines 24–55.** Independent inclusion with probability $1/(p+1)$ in [Transfer, Theorem 1](../gap-escape-transfer.md#2-statements) supplies precisely the red count estimates used here. The proof also works for the two other counting models mentioned, but needs only this law. No condition on the distribution of the actual counts is required.
* **Lines 67–125.** The fixed-cardinality statement in [the profile estimate](../gap-escape-profile.md) supports separate suprema at each admissible cardinality. The combinatorial argument still works if many earlier shells contain no available nonred mark, since omitting a shell is allowed. The resulting bound controls the signed integral on $F$ for the indicated test functions. It gives no estimate that the full mass of $F$ vanishes.
* **Lines 127–135.** The two thresholds serve different purposes. The first active shell can occur beyond the immediate successor of onset. The strictly lower testing threshold lets monotonicity supply weak density there. Activation of the following intervals then uses the amplified actual count.

These two conclusions are local to the crowding note. Excluding late or absent onset, transporting the remaining mass, and deducing escape of the gap require separate arguments. The unrestricted linear lower bound remains **CONJECTURED**. The review covers the pen-and-paper proof only.
