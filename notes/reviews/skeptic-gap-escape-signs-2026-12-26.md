# Math Skeptic audit of ternary signed sums for Erdős Problem #461

**Target** [Ternary signed sums](../gap-escape-signs.md), 166 lines, SHA-256 prefix `e947553d3032326c`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 17 groups, all confirmed in the final text.

## Summary

Theorem 1 and Lemmas 2 and 3 are **PROVEN** by pen and paper in all three ranges. In the early range the probability estimate is uniform in the prescribed lower tests. Applying it to exceptional positions requires a separate arithmetic comparison. The uniform lower bound for Problem #461 remains **CONJECTURED**.

## Claim ledger

Line numbers refer to the target. All PROVEN entries are pen-and-paper results.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 5–13 | Uniform lower bound for arbitrary starts | CONJECTURED | OK |
| 2 | 24–38, 47 | Trial placement, shell containment and upper support | PROVEN | OK |
| 3 | 40–45, 141–151 | Theorem 1 in all three ranges | PROVEN | OK |
| 4 | 45, 74, 126 | Uniformity for prescribed test data | PROVEN | OK |
| 5 | 49 | Geometric mesh summation | PROVEN | OK |
| 6 | 53–57 | Poisson comparison and sampling with multiplicity | PROVEN | OK |
| 7 | 59–63, 159 | Prime reciprocal sum (2) and shell means | PROVEN | OK |
| 8 | 65–70, 160 | Interval probabilities after rounding | PROVEN | OK |
| 9 | 78–87 | Total size of random slots | PROVEN | OK |
| 10 | 89–97 | Simultaneous count estimates (4) | PROVEN | OK |
| 11 | 99–105 | Collision at highest disagreement | PROVEN | OK |
| 12 | 105–114, 161 | Complete agreement, (5) and Lemma 2 | PROVEN | OK |
| 13 | 118–129 | Interior pivot and acceptance first moment | PROVEN | OK |
| 14 | 130–137, 162 | Second moment, orientations and Lemma 3 | PROVEN | OK |
| 15 | 141–151, 163 | Iteration for dependent trials | PROVEN | OK |
| 16 | 137, 151 | Improved mass and error exponent | PROVEN | OK |
| 17 | 164–166 | Formal proof obligation | CONJECTURED | OK |

## Findings

### Adversarial-negative pass

**Shell laws.** Comparing the probabilities of zero, one and at least two gives total variation error $O(p^{-2})$ at each prime in either model. Summing costs $O(e^{-A})$, even after conditioning on the untouched lower shells. Given a Poisson shell count, the independent sampling indices allow repeated locations. The first-disagreement argument distinguishes indices and therefore covers repetitions.

The first estimate in [Lemma 6.1 on logarithmic atoms](../logarithmic-atom.md#6-from-exponent-lists-to-windows) follows from the central binomial coefficient bound, expansion of the log factorial and the convergent sum over powers at least two. Integrating its bounded remainder against the derivative of $1/\log p$ gives $O(1/(Au))$ over any scaled interval $[u,v)$. On shell $k$ the error is $O(e^{-k}/A)$, negligible compared with $D/e^k$. Rounding each coordinate shifts it by at most $2^{-\lceil100k\rceil}$, which has the same negligible effect on the interval probabilities. In particular $D=B/10\ge1/10$ in the upper case.

**Two sign samples.** At $t=0.005$ the exponential estimate for $B_l$ has coefficient at most $-0.01t+t^2/2<0$ on $l$, so the failure probabilities sum to $O(j^{-0.00015})$. Conditional on the counts, reveal the signs before the locations. The first differing index in the highest differing shell has an independent location after fixing the others. Its coefficient of absolute value one or two makes the permitted interval at most $4D$ long. The upper agreeing shells contribute $3^{-B_l}$ without any extra factor from the number of choices of index. The fixed test signs cancel.

For complete agreement, the respective lower bounds on the linear coefficients of $\beta(r-m)-\log(V/D)$ are
$$
 0.97(0.08)-0.02(1.1),\qquad
 \kappa[0.95(0.08)-0.004(1.1)-0.01],\qquad
 0.86(0.08)-0.01(1.1).
$$
All are positive. In the upper range $\log B$ cancels exactly. Thus the two contributions to the conditional collision probability together cost $O(j^{0.033}D/V)$. Markov gives $O(j^{-0.067})$ for the second readiness failure under (4). Summing the geometric shell sizes gives $O(V)$ for the first expected size, so its failure costs $O(j^{-0.01})$. This verifies Lemma 2.

**Pivots and dependence.** At readiness every signed sum has size $o(P)$, including the contribution of at most $j$ early tests. Given the first pivot in $[1.5P,2P]$, an interval of length $D=o(P)$ centered at the required second pivot lies in its shell. This gives first moment $\gg D/P$. Two accepted samples require a collision within $2D$. For fixed samples and first pivot, the second still costs $O(D/P)$. The second moment is thus $O(j^{0.13}(D/P)^2)$ by readiness and $P/V=O(j^{0.03})$. Counting both orientations allows arbitrary sampling order for the two marks.

Readiness and all preceding successes are measurable before each new pivot shell. The no-success indicator times $\exp(p_0 R_l)$ therefore has nonincreasing expectation at the trial times. Overlap of the lower shells is allowed. There are order $j/\log j$ trials with a fixed parameter-dependent constant. Fewer than half ready costs $O(j^{-0.00015})$. Otherwise the failure bound $\exp(-p_0 n/2)$ beats every fixed inverse power of $j$. Adding the coupling error preserves the exponent.

### Adversarial-positive pass

The half-mean estimate gives a fixed positive multiple of $D/P$, and the count argument preserves exponent $0.00015$. Line 151 states both improvements. The geometric sum at line 49 uses only the common failure exponent and the lower bound on successive ratios.

The earlier [logarithmic atom argument](../logarithmic-atom.md#2-signed-sums-and-their-local-second-moments) concerns conditional moments. Neither it nor the independent-mark estimates here establish the unrestricted question or a formal proof. The project’s dead-end record contains no conflicting entry for this problem.

## Weasel words and scope conflation

No unsupported proof step or conflation of independent and arithmetic measures was found.

## Lean sorry graph

No Lean theorem is cited as evidence for a proved claim. The formal obligation remains open.

## Underclaims, strengthen candidates and label drift

The quantitative improvements from the positive pass appear in the final text. No further label change is warranted. No base revision was supplied for a change audit.

## Required before CERTIFIED

None.
