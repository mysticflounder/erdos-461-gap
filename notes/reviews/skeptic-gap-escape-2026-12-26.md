# Math Skeptic audit of the logarithmic gap on normalized sequences

**Target** [The logarithmic gap on normalized sequences in Erdős Problem #461](../gap-escape.md), 197 lines, SHA-256 `06b1e169f7ca0660152da7db9baf071581964d8b790828ce3e88dca35ebf75eb`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 18 groups, all confirmed in the reviewed version, including the hypotheses passed between the six supporting results.

## Summary

**PROVEN (pen and paper).** On a sequence with $f(n,T)/T\to0$ and $\log X_I/\log T\to1$ in probability, both $g_I/(\log\log T)^2$ and the logarithm of the sampled label's multiplicity divided by $(\log\log T)^2$ tend to $+\infty$ in probability. The positions with $X_i>T$ carry all but $o(1)$ of the specified incidence mass in each fixed interval $[-M,0]$. The uniform linear lower bound remains **CONJECTURED**.

## Claim ledger

Locations refer to the target. P means PROVEN by pen and paper and C means CONJECTURED.

| ID | Location | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | Preamble | Unrestricted problem | C | C | OK |
| 2 | Theorem 1 | Escape of the gap under both hypotheses | P | P | OK |
| 3 | Corollary 2 | Multiplicity at a uniform position | P | P | OK |
| 4 | Preamble | Previous lower scale and selection of normalized sequences | P | P | OK |
| 5 | Preamble | Exceptional positions and support at positive coordinates | P | P | OK |
| 6 | §1, (3) | Incidence family, local limit and removal of restrictions | P | P | OK |
| 7 | §2 | Choice of constants and the initial mesh point | P | P | OK |
| 8 | §2 | Complete disjoint partition of the exceptional incidences | P | P | OK |
| 9 | §2, (4) | Cancellation for failed tests | P | P | OK |
| 10 | §2, (5) | Sparse positions outside the failures | P | P | OK |
| 11 | §2, (6) | Matching definitions and hypotheses for the shifts | P | P | OK |
| 12 | §3 | Common subsequence and polynomial density | P | P | OK |
| 13 | §3 | Pointwise bounds, constancy and convergence on intervals | P | P | OK |
| 14 | Proposition 3 | Exhaustion on negative intervals, including zero | P | P | OK |
| 15 | §4 | Small prime factors and repeated marks | P | P | OK |
| 16 | §4 | Hits in the distinguished ranges | P | P | OK |
| 17 | §4 | From positions to incidences and the order of limits | P | P | OK |
| 18 | Completion matrix | Scope of the six supporting results | P | P | OK |

## Adversarial pass

### Inputs and partition

**Groups 4–6.** The [previous gap estimate](../gap-scale.md) covers thresholds $o(A)$ under the first hypothesis. [Theorem 4 on rough divisors](../rough-divisors.md#7-selection-of-shorter-intervals) provides both hypotheses on a selected sequence if the uniform bound fails. The present deduction takes both as assumptions. A repeated label divides a positive difference less than $T$, so $|E|/T\to0$. This bound on positions gives no bound on the number of incidences on them.

The definitions in §1 agree with [Transfer, Theorem 1](../gap-escape-transfer.md#2-statements), including the counting of distinguished primes, shell caps and dyadic intersections. The restriction on $p$ uses $d$ alone after fixing the sequence and parameters. It is unchanged by altering the lower product. Transfer supplies (3) on the full open interval and permits removal of the three restrictions on compact intervals in $t\le0$. No removal is used for $t>0$.

**Groups 7–10.** The choices $\tau=10^{-6}$ and $\delta=10^{-8}$ give $\kappa=\tau/10$. The selected $\eta$ satisfies both the [crowding conditions](../gap-escape-crowding.md#1-setup-and-statement) and $\eta<10^{-8}\kappa$. The [profile estimate](../gap-escape-profile.md) is used at excess $\delta/2$, the weak density threshold. Its moment order $m_0$ is separate from the chain length parameter $m$. The latter satisfies $(c_0/3)2^m>400$. The mesh and the bins match the crowding tests, including the requirement to test all weakly dense mesh points. Indeed $(1+2\eta)(1-\tau)<1-\tau/2$, so the tests stay below the reserved batches.

The choice in [Sparse, §1](../gap-escape-sparse.md#1-statement-and-choice-of-the-first-scale) is made once. To check it, for fixed $0<a,b<1$ the expected count of the prescribed divisors differs from that for a uniform integer by $O(T^{-b})$ by counting each divisor separately. The [large-prime comparison](../large-parts.md) at cutoff $aL$ and gap threshold $\xi L$ gives total variation tending to zero by (1) and then $\xi\downarrow0$. Truncating the count at $2^{\lceil1/a\rceil}$ changes nothing on ordinary rows or uniform integers, and the truncated contribution of $E$ tends to zero. Subtraction gives the required vanishing untruncated contribution on $E$. Diagonal selection for $a=b=1/m$ allows the additional cap $j_0\le\lfloor\sqrt W\rfloor$ and proves the sparse condition for all fixed $a,b$ by monotonicity. It survives passage to every subsequence.

All failures go into $F$ first. Outside $F$, onset at $j_0$ defines $H$, leaving $S$ disjoint from both. [Crowding, Proposition 1](../gap-escape-crowding.md) gives exactly (4) with no typicality restriction on $F$. Part 1 of the sparse theorem covers absent onset or onset above $(1-2\tau)W$, even without excluding failures. Part 2 covers later onset through that threshold outside $F$. These two cases exhaust $S$, proving (5) on each fixed compact interval.

**Group 11.** The measure in [Shifts, Proposition 1](../gap-escape-shifts.md) uses precisely $H$. Its additional activity conditions are imposed inside that proof with losses controlled by crowding. The needed shells have indices between $0.0001 W$ and $0.02 W$, inside the propagated range since $j_0\le\sqrt W$. The [early sign estimate](../gap-escape-signs.md#1-ranges-of-marks) uses $j=0.02W$, test slots from complete singleton shells in $[Y^{0.005},Y^{0.01})$ and any fixed positive tolerance. These slots number at most $0.005j+1$ and occur below the starting shell for random signs. The remaining slots and pivots are in the stated shift range eventually. In particular the hypothesis of (6) requires convergence only on $(0,c)$.

### From moments to positions

**Groups 12–14.** The quadratic form of the moment matrix is strictly positive for nonzero coefficients. Only finitely many bounded integrals have to converge on the selected subsequence. For each subsequent test the matching moment correction is fixed independently of $T$. Thus (4) gives convergence against every smooth compactly supported test on that same subsequence. Positivity and domination by the full measure give $0\le P\le C$ on every neighborhood by testing with nonnegative bumps. These bounds on the entire half-line force constancy. The local mass bound permits uniform approximation on a slightly larger compact set. The continuous limiting densities assign zero mass to interval endpoints, justifying both indicator approximations.

All positive $t$ contributions lie on $E$ because $h\mid X_i$ and $h>T$. Subtracting the limits of $F$ and $S$ gives the hypothesis of (6) with $\theta=C-\beta\ge0$. On a bounded open interval strictly below zero, the sum of the limiting $F$ mass and the lower limit of the $H$ mass is at least the full limiting mass. The other nonnegative contributions must vanish there. The omitted edge $[-u,0]$ costs at most $Cu$ in the limit, including any mass at zero. Letting $u\downarrow0$ proves (7) along the extracted subsequence. Every initial subsequence admits such a further subsequence, so the limit is zero without a subsequence choice.

**Groups 15–17.** Off $E$ all prime powers in the label are at most $T$. Partial summation of [Profile, (8)](../gap-escape-profile.md#4-arithmetic-transfer) with exponent $2$ gives $\sum_{p<e^A}(\log p)/p=A+O(1)$ since the integrated error is bounded by a multiple of $\int_3^\infty dt/(t\log^2 t)$. Higher powers contribute at most $\sum_p(\log p)/(p(p-1))<\infty$. The interval counting errors cost at most $e^AL/T=o(1)$. A repeated mark on an ordinary row costs at most $\sum_{p\ge e^A}2/p^2=o(1)$ in probability.

The one- and two-prime errors in each distinguished range sum to $O(T^{-1/3})$. The two missing-hit probabilities sum to at most $2/\lambda+o(1)$ by Chebyshev. For each surviving position the squarefree product $h=X_i/s_i$ has at least one designation and lies in $[-K-R,0]$ in the $t$ coordinate. Counting one incidence per position is enough for the upper bound. Enlarging the family costs $o(1)$ there by transfer, and Proposition 3 covers the retained family. All estimates precede the limits in $R$ and $\lambda$. Each may be taken arbitrarily large after the upper limit in $T$, even though the intermediate cutoffs and constants depend on them.

## Positive pass and scope

**Groups 2–3.** Write $m_y=\#\{i:X_i=y\}$. By Theorem 1 at $K+1$, outside probability $o(1)$ the sampled label is below $Te^{-(K+1)A}$. Even if each such label of multiplicity at most $e^{KA}$ occurs that many times, these labels cover at most $Te^{-A}$ positions. This proves Corollary 2.

**PROVEN (pen and paper), additional consequence.** With probability tending to one,
$$
 g_I\ge A,\qquad
 \log m_{X_I}=g_I-\log(1+g_I)+O(\log\log(2+g_I)).
$$
The first assertion follows from (2). For $y\le T$ put $g_y^*=\log(T/y)$. The [per-label sieve estimate](../exact-marginals.md#1-relation-to-actual-intervals) gives $m_y\ll e^{g_y^*}/(1+g_y^*)$. It applies to the interval of quotients by $y$, of length at most $1+T/y$, since $X_i=y$ forces $(n+i)/y$ to avoid all primes below $T$.

For the opposite bound, sum $m_y/T$ over labels violating
$$
 m_y\ge\frac{e^{g_y^*}}{(1+g_y^*)\log^2(2+g_y^*)e^s}.
$$
In each band $r\le g_y^*<r+1$ the sum of $1/y$ is bounded by an absolute constant, so the resulting probability is $O(e^{-s})$ by summability of $1/((1+r)\log^2(2+r))$. This is the [unit-band estimate (8)](../repeat-mixing.md#3-simultaneous-shifts). Take $s=\log\log(2+A)$. The failure probability is $O(1/\log(2+A))$ and on $g_I\ge A$ the logarithmic loss beyond $\log(1+g_I)$ is at most $3\log\log(2+g_I)$.

**Groups 1 and 18.** The [profile](skeptic-gap-escape-profile-2026-12-26.md), [transfer](skeptic-gap-escape-transfer-2026-12-26.md), [crowding](skeptic-gap-escape-crowding-2026-12-26.md), [sign](skeptic-gap-escape-signs-2026-12-26.md), [sparse](skeptic-gap-escape-sparse-2026-12-26.md) and [shift](skeptic-gap-escape-shifts-2026-12-26.md) reviews cover the six inputs. The conclusion allows $g_I/A\to+\infty$ and $g_I/L\to0$ simultaneously. Ruling out this remaining regime would require another argument.
