# Math Skeptic audit of the giant-label dichotomy for Erdős #461

**Target** [Large smooth components and their multiplicities](../giant-dichotomy.md), 197 lines, SHA-256 prefix `908f4c2a73df0f6e`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 15 groups, all confirmed in the final text.

## Summary

Theorem 1 and Corollary 2 are **PROVEN** by pen and paper. The estimates are uniform in the starting point. The two alternatives hold as a disjunction for each admissible $B$ with the same absolute constants. The proof of the unconditional bound uses no earlier lower bound on $f$. The unrestricted linear lower bound in Problem #461 remains **CONJECTURED**.

## Claim ledger

Line numbers refer to the target. All PROVEN entries are pen-and-paper results.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 5–13, 193–198 | Uniform linear lower bound | CONJECTURED | OK |
| 2 | 15–19 | Uniqueness above $T$ and $E\le F$ | PROVEN | OK |
| 3 | 45–56 | Prime logarithm estimate and local reciprocal mass | PROVEN | OK |
| 4 | 58–75 | Branching, scale, depth, disjointness and width bounds | PROVEN | OK |
| 5 | 77–89 | Sizes, uniqueness and total weight of products | PROVEN | OK |
| 6 | 93–103 | Suffix gaps and existence of the omission sets | PROVEN | OK |
| 7 | 105–117 | Moment vectors, positivity and weighted identity | PROVEN | OK |
| 8 | 117–135 | Indicator weight and uniform bound on the cost in (14) | PROVEN | OK |
| 9 | 139–154 | Interval counts and full moment expansion | PROVEN | OK |
| 10 | 156–161 | Hölder estimate on the giant positions | PROVEN | OK |
| 11 | 163–169 | Ordinary hits summed over the entire tree | PROVEN | OK |
| 12 | 21–27, 173–177 | Multiplicity of ordinary labels and dichotomy | PROVEN | OK |
| 13 | 29–33, 179 | Unconditional lower bound | PROVEN | OK |
| 14 | 34–39, 179 | Positivity of $E$ and product inequality for large $T$ | PROVEN | OK |
| 15 | 13, 193–198 | Implications conditional on the reported Erdős–Graham estimate | PROVEN | OK |

## Adversarial-negative pass

### Construction and divisor weights

A prime $h<p\le2h$ divides the numerator of the central binomial coefficient and misses the denominator. Dyadic summation gives a linear bound on the sum of prime logarithms. The error from floors in the prime part of $\log(N!)$ is therefore $O(N)$, and the higher powers contribute at most $N\sum_p\log p/(p(p-1))=O(N)$. Dividing by $N$ and replacing $\log N$ by $\log z$ gives (4) with an absolute bounded error. Taking $D$ at least four times an absolute bound for that error ensures that the weighted sum over a logarithmic interval of width $w\ge D$ is at least $w/2$. Division by the upper endpoint $x$ proves (5).

At a branching node $r>2B\ge200D$,
$$
 w(r)/r=D/r+B^2/(100r^2)\le0.005+0.0025<0.01.
$$
The lower endpoints exceed $\log2$, and the retained intervals have total width at least $0.09r$. Each right endpoint is at most $0.45r$, so (5) gives total outgoing weight at least $0.09/0.90=0.1$. The initial residual $L\ge3B$ ensures a nonempty path. Every child residual lies between $0.55r$ and $0.65r$ and the final one exceeds $0.55(2B)>B$. This covers both the equality $B=L/3$ and a stop exactly at $2B$.

The upper shrinkage ratio bounds the depth by $O(1+\log(L/B))$. In reverse order $1/r_j\le0.65^{k+1-j}/R$, so the sum of widths is $O(Dk+B^2/R)=O(k+B)$. Also (5) gives $\mu_j\ge B^2/(90r_j^2)$. The next range ends below the lower endpoint of the current one, since $0.45\cdot0.65<0.35$. Every path yields squarefree products. The sorted prime factors determine the chosen outgoing edge at each successive node. A leaf has no descendants and disjoint half-open intervals prevent a boundary prime from selecting two edges.

The logarithm of each resulting $d$ lies between $L-R-\sum_jw_j$ and $L-R$. This proves (7) uniformly along the paths. By uniqueness the reciprocal mass is exactly the sum of the path weights. At a leaf of depth $j$ the remaining weight is one, at least $c^{h-j}$ even if the leaf occurs early. Multiplying the inductive lower bounds by the outgoing edge weights and summing costs at most one factor $c$ per level. This gives (8).

### Omission sets and moment weights

For a suffix beginning after index $i$, its full sum is $r_i-x_i-R$. Subtracting from $x_i$ gives $R+2x_i-r_i\le R-0.1r_i\le0.9R$. When adjoining $x_i$ the old subset sums and their translate have the same internal gap bound. If their spans overlap, any new gap lies inside at least one of the spans because the endpoints are themselves subset sums. If disjoint, the intervening gap satisfies the preceding inequality. This induction starts with the singleton sum zero. The cutoff $x_j-0.04R$ is positive, so there is always an admissible subset, including the empty suffix for $j=k$. At the full sum (10) gives the upper bound. Otherwise the next gap gives $a_j\le0.04R+0.9R$. Both cases imply (9).

Each $S_i$ contains only later indices. The weight recursion is therefore triangular and positive, and scaling the initial value and all computed weights by their total preserves it. In each coordinate the base contribution $1-\delta$ acquires the extra $\lambda_j$ and loses precisely the earlier weights in the recursion. The result is one. Dotting with $x$ gives
$$
 0.04\frac R{L-R}\le\frac{\delta}{1-\delta}\le0.96\frac R{L-R}.
$$
Since $B<R\le2B$ and $L\ge3B$, this gives $\delta\asymp B/L$ with absolute constants.

The partial recursion identity through $j$ only subtracts omissions with index at most $j$. Each parenthesis is therefore at least $a_i>0$, proving $\lambda_j\le\delta L/x_j\ll B/r_j$. With $t=k+1-j$ we have $B/r_j\le0.65^t$ and $\log(r_j/B)\le\log2+t\log(1/0.55)$. The lower bound on $\mu_j$ gives a total in (14) dominated by an absolute multiple of $\sum_{t\ge1}(1+t)0.65^t$. In particular this cost stays bounded as the maximum depth increases.

### Giants, ordinary labels and the final estimates

For $d\le T$, writing $v=T/d\ge1$ gives $\lfloor v\rfloor\ge v/2$ and $\lceil v\rceil\le2v$. Thus (15) holds even for products close to $T$, independently of $n$. Each expansion term in (16) uses distinct primes. In $Z_j$, (11) bounds the logarithm even of the product with repetitions by $L-0.04R$. Divisibility requires each distinct prime only once. The two ordered choices from set $j$ contribute reciprocal mass at most $\mu_j^2$ off the diagonal and exactly $\mu_j$ on it. All other retained sets are disjoint from that one and each other. Applying (15) once to the resulting product gives (17) with a single factor two.

Since the weighted coordinate sum is one in every coordinate, a zero count makes both sides of the moment identity zero. The factors with exponent zero are omitted. The indicator to any positive power equals itself, so Hölder uses $\delta$ on the indicator and $\lambda_j$ on each $Z_j$. When $E=0$, the left side vanishes directly. For $0<E\le1$, replacing $\delta$ by a lower bound $c_5B/L$ only increases $E^\delta$. The weights on the factors two sum to at most one. Equation (14) bounds the remaining diagonal cost after exponentiation, and each $\mu_i$ occurs with final exponent one. This proves (18) with constants independent of the path.

Below the second threshold, subtracting (18) from (16) leaves at least one quarter of each path's reciprocal mass. Summing over paths gives (19) by uniqueness of products. A position can contribute to many paths, and the sum counts all those divisors. Every prime used is below $T$. For an ordinary label $y$, distinct hit divisors give distinct positive quotients $y/d$ bounded by $y\exp(C_3(B+\log(L/B)))/T$. If this bound is below one there are no hits. Otherwise it bounds the divisor count at every occurrence of the label. Multiplying by at most $2T/y$ occurrences cancels the dependence on $y$. Summing over at most $TF$ labels and dividing by $T$ gives the claimed upper bound.

Combining the ordinary estimates absorbs the constant prefactors into $C$ because $B\ge B_0$ and $\log(L/B)\ge\log3$. Enlarging $C$ weakens both lower bounds, so the two cases give (1) uniformly including equality at the second threshold. For sufficiently large $T$, $B=\sqrt L$ lies in the admissible interval and $\log(L/B)=O(\sqrt L)$. The second alternative also bounds $F$ since $E\le F$. This proves (2).

In (3), $F\ge1/T$ bounds $A$ by $L$. Taking $C\ge1$ and $C_2=4C$ gives $\log L\le B=A/(4C)\le L/4$. For sufficiently large $T$ this forces $B\ge B_0$. The first alternative would give $A\le A/2$ with $A>0$, a contradiction. The second implies $E>0$ before its logarithm is taken, and gives $A\log(1/E)\le4C^2L$.

## Adversarial-positive pass

I checked the same inventory against the other project results and the range of the estimates. The provisional labels understated the available direct proof. The following scope points are reflected in the final text.

* **Lines 34–38 and 179.** The second assertion of the corollary now explicitly requires sufficiently large $T$. At $T=2$ all labels are one, $E=0$ and $\log L<0$, so the numerical hypothesis on $A$ alone would be insufficient.
* **Lines 139–169.** The moment argument needs only the two divisibility bounds in (15) on the relevant products. The proof does not rely on independence among primes in a translated interval. For the ordinary-label estimate the same upper bound applied to $y$ controls all its occurrences.
* **Lines 13 and 193–198.** The [corpus notes](https://www.erdosproblems.com/461#additional-notes) report the Erdős–Graham bound. This is an attribution. Neither theorem takes the reported estimate as an input. Conditional on $F\gg1/L$, one has $A\le\log L+O(1)$, below $4C\log L$ eventually. Also $B+\log(L/B)=\log L+B-\log B\ge\log L$, so enlarging $C$ suffices for the first alternative of (1) alone under that premise.

The [rough-divisor theorem](../rough-divisors.md) controls a different family of divisors, whose progressions are disjoint on ordinary labels. Its reciprocal mass statement alone gives no estimate for the repeated hits on giant positions required here. I found no project proof of the unrestricted linear bound. The reviewed text confirms G1–G7 by pen and paper. It makes no claim of Lean formalization or finite computational certification.
