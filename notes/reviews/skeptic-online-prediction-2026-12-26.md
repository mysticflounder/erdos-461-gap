# Math Skeptic audit of online prediction for Erdős Problem #461

**Target** [Online prediction of prime residues](../online-prediction.md), 227 lines, SHA-256 prefix `b987a4bf251d7fd1`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 24 groups confirmed, including 23 PROVEN by pen and paper and one CONJECTURED. No outstanding label changes, clarifications or strengthening requests.

## Summary

Theorems 1 and 2, Proposition 3, Lemmas 4 and 5, the interval application and Corollary 6 are **PROVEN** by pen and paper. The predictor works in every order. For the probability estimates the order is fixed and each distribution can depend on the full past. In Corollary 6 the choice of the subset can use the full array. The unrestricted linear lower bound for #461 remains **CONJECTURED**.

## Claim ledger

Line numbers refer to the target. PROVEN denotes pen and paper in both label columns. Rows 1–23 include the corresponding statements repeated in O1–O8 at lines 203–210.

| ID | Lines | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | 15–20, 30 | The fraction of positions with at least $k$ hits is at most $f(n,T)/T$ | PROVEN | PROVEN | OK |
| 2 | 65–69 | Reciprocal mass is at most $1/a$ and small $L$ permits empty lists | PROVEN | PROVEN | OK |
| 3 | 71–76 | Each list uses only the earlier misses and has size at most $L$ | PROVEN | PROVEN | OK |
| 4 | 93–101 | Frequency separation and the normalized bound (7) | PROVEN | PROVEN | OK |
| 5 | 104–108 | Periodic variance and the dual estimate (8) | PROVEN | PROVEN | OK |
| 6 | 110–114 | Interpolated increments and the dyadic grid bound | PROVEN | PROVEN | OK |
| 7 | 82–91, 116 | Monotonicity between grid points and the maximal bound (6) | PROVEN | PROVEN | OK |
| 8 | 131–137 | At a miss there are enough large discrepancies with one sign | PROVEN | PROVEN | OK |
| 9 | 120–129, 138 | The interval of level-$j$ hits yields the error bound (9) | PROVEN | PROVEN | OK |
| 10 | 142–151 | Tail induction and the bound on $e_j$ when $d^2\le\lambda^k$ | PROVEN | PROVEN | OK |
| 11 | 153–158 | Comparison of prefix tails with independent trials | PROVEN | PROVEN | OK |
| 12 | 160–164 | Small missed mass and the lower bound for $k$ successes otherwise | PROVEN | PROVEN | OK |
| 13 | 60–63, 163–165 | Absorption gives Proposition 3 for all list sizes | PROVEN | PROVEN | OK |
| 14 | 169–175 | Combining predictors gives complete rankings and a rank bound | PROVEN | PROVEN | OK |
| 15 | 24–28, 176 | Summation over the list sizes yields (1) | PROVEN | PROVEN | OK |
| 16 | 32, 215 | Small support forces small rank cost and few high ranks in any band | PROVEN | PROVEN | OK |
| 17 | 180–190 | Conditional exponential moments and their product | PROVEN | PROVEN | OK |
| 18 | 34–41, 190–195 | Information tail (2) with a random threshold | PROVEN | PROVEN | OK |
| 19 | 42–46, 195, 215 | Weighted entropy (3) and the small expected support implication | PROVEN | PROVEN | OK |
| 20 | 48–51, 197 | The pathwise spread assumption gives (4) | PROVEN | PROVEN | OK |
| 21 | 52 | Every array has a CRT realization and all its starts obey the transfer | PROVEN | PROVEN | OK |
| 22 | 217 | The array estimates allow any fixed positive integer $k$ | PROVEN | PROVEN | OK |
| 23 | 219–225 | A single subset suffices for simultaneous list prediction | PROVEN | PROVEN | OK |
| 24 | 5–13, 211, 215, 227 | Unrestricted uniform linear lower bound | CONJECTURED | CONJECTURED | OK |

## Findings

### Negative pass

**The maximal estimate, rows 2–7.** Take $x=\sqrt T$. Multiples of each prime contribute at least $x\log p/(2p)$ to the log factorial, so $a(\log T)\lambda(\mathcal P)\le 2\log x$. For $1\le L<4k$ the minimum of $\log^2(2L)/L$ over the integer choices is positive. Otherwise the union has size at most $k\lfloor L/k\rfloor$. The frequencies are distinct reduced fractions, with circular spacing at least $1/T$ even at the upper endpoint for $p$. Summing over disjoint arcs costs $T\|S\|_2^2+2\|S\|_2\|S'\|_2$. Dividing by $T^2$ gives the constant $1+4\pi$ in (7). The zero frequency vanishes over a full period, where the variance is $1/(ps)-1/p^2$. Duality uses (7) on the actual interval, so no divisibility of $T$ by $p$ is needed.

For the interpolant the coefficient squares are bounded by the coefficients. Summing their weighted lengths over an entire grid level costs $b$. The maximum increment on that level thus has norm at most $\sqrt{(1+4\pi)b/s}$. The endpoint $b$ uses the level-zero interval. For neighbors $u\le t\le v$ the bounds $U(u)-(v-u)\le U(t)\le U(v)+(v-u)$ follow from monotonicity of $U(t)+t$. The extra norm is at most $b/(2s)\le\sqrt{b/s}/(2\sqrt a)$. The case $b=0$ is immediate from the empty sum.

**Selection and dependence, rows 8–11.** Fix the array before averaging over $i$. At a miss $p>\lfloor L/k\rfloor$. Splitting the selected residues into two signs leaves at least $\lfloor L/(2k)\rfloor$ with one sign, including ties. For the selected $S_p$, averaging the discrepancies and dividing by $p$ gives exactly $\mathbb E_i w_p(i)\mathbf1_{H_{D_p}=j}$. The set of indices retained at a fixed $i$ is an interval even in a sign subsequence, since the full count cannot decrease. Its sum is bounded by twice the prefix maximum times $\mathbf1_{H_M\ge j}$. This explains the factor $\sqrt{A_j}$ in (9) and permits the sign choices to use the realized array.

The actual tail increments count exactly the positions at level $j$ that are hit next. For $0<\lambda\le1$ and $d^2\le\lambda^k$, their error is bounded inductively by a constant times $\lambda^{(k+j+1)/2}\le\lambda^{j+1}$. For $\lambda\ge1$ the probability bound suffices. With $q=1/p$ and signed tail differences $\Delta_j$, one miss changes $\Delta_{j+1}$ to
$$
(1-q)\Delta_{j+1}+q\Delta_j+q(F_{p,r_p,j}-F_j).
$$
Iteration from zero bounds the maximum over all prefixes by $\lambda V_j+e_j$. The $k$ resulting powers of $\lambda$ range from $k/2$ to $k-1/2$, and $\lambda\le1/a$. The independent trials serve only to compare the two tail recursions.

**Probability estimates, rows 17–21.** Conditional on the past, cancellation of the positive probabilities leaves a sum over distinct inverse squared ranks bounded by $1+\int_1^\infty x^{-2}\,dx=2$. Conditional Jensen applies because $0<T^a/p<1$. The product through the preceding prime is measurable with respect to the past. Its use in iterated expectation gives a bound of one for the full product. Markov applies to the exponential of the difference between information and rank cost. The pathwise deterministic estimate then gives (2) without conditioning on $\beta$. The integral of the excess tail is at most $T^{-a}$, and concavity gives (3).

On every supported history in (4), $I\ge b\log T$ for $b=\eta\alpha a$. With the stated choices of $c$ and $T$, the threshold in (2) including $u=(b/4)\log T$ is at most $(3b/4)\log T$ when $\beta\le c$. This checks the strict event and the common constant $c$ in (4). CRT applies to the distinct primes. Changing any unprescribed residues preserves all the prescribed hits.

### Positive pass

**Independent reconstruction, rows 1, 12–16 and 22.** On a miss $1/p<k/L$. Hence $\lambda<2k^2/L$ gives $\lambda^k\le (2k^2)^k L^{-k}$, covered by the list error. Otherwise each of the first $k$ distinct parameter choices has remaining mass at least $\lambda/2$. Keeping the product of all failure probabilities gives a lower bound $c_0\lambda^k$ for exactly $k$ successes with $c_0=e^{-2/a}/(2^k k!)$. Set $z=\lambda^{k/2}$. The tail comparison gives $c_0z^2\le\beta+Cdz$, hence $z^2\le2\beta/c_0+(Cd/c_0)^2$. This recovers (5) without a separate small-prime error. The cases $\lambda=0$ and $\lambda^k<d^2$ already satisfy (5).

The final dyadic size covers every residue. First inclusion at $2^v$ gives $\log R\le(v+1)\log2$, with $v$ earlier misses even if later lists omit that residue. The error series is bounded by a constant times $\sum_{v\ge0}(v+1)^{2/k}2^{-v/k}$. Only the $\beta^{1/k}$ contribution accumulates over $O_{a,k}(\log T)$ levels. This argument and the information estimates work for fixed $k\ge1$, including $k=1$.

For intervals, $k$ hits give a divisor of the smooth component strictly above $T^{ak}$, so equality $ak=1$ suffices. Repetition would force that component to divide a positive difference at most $T-1$. Dividing (1) by $\log T$ and charging at least $\eta a/p$ for each rank above $\lfloor p^\eta\rfloor$ gives the band conclusion. Taking expectations in the interval bound on $\beta$ gives the hypothesis needed for the entropy implication.

**Subset and scope, rows 23–24.** Each greedy step adds one prime. At termination the scores for the remaining primes depend on the recorded subset through $H_D$, which is independent of its enumeration. Appending any remaining prime leaves this record unchanged. The universal order quantifier in (5) therefore covers the resulting full order. For real list budgets $L\ge1$ one can take $\lfloor L\rfloor\ge L/2$ and absorb a factor of two. The selection of $D$ itself need not be online. For each single order one can always choose the first-ranked residue at every step, giving zero rank cost in that order. A point mass has zero conditional entropy. These observations leave the uniform lower bound open.

## Scope and labels

The [problem statement](https://www.erdosproblems.com/461) supports the attribution in line 56. The [divisor-marginal result](../divisor-marginals.md) studies the entropy of the sampled label. The [residue recovery theorem](../residue-recovery.md) assumes given residues on a prescribed range of smaller primes. Neither supplies a uniform lower bound for arbitrary arrays by the argument here. The final open question asserts no implication. The two passes found no remaining unsupported step, hedge on a proved claim or uncredited stronger conclusion. The audit uses no Lean or computational proof.

## Required before CERTIFIED

None.
