# Math Skeptic audit of agreement between two intervals in Erdős #461

**Target** [Agreement between two intervals](../two-intervals.md), 288 lines

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 20 groups, all 20 confirmed in the final text. No downgrades, upgrades, restatements or clarifications remain. One optional strengthening is recorded separately.

## Summary

Both assertions of Theorem 1 and rows A–G are **PROVEN (pen and paper)**. The first assertion requires concentration for both starts. The second uses only the two upper-tail bounds together with positive common mass arbitrarily close to zero. The argument rules out a fixed positive reciprocal mass of disagreements in any fixed interior exponent band below one half. It gives no uniform lower bound for the fraction of distinct labels. Row H remains **CONJECTURED**.

The two main risks were loss of probability in the ordered sampling argument and loss of uniformity when the width of the product band tends to zero. The proof bounds the first loss separately and uses a restricted second moment with exponent strictly below one for the second.

## Claim ledger

Line numbers refer to the [target](../two-intervals.md). P denotes PROVEN by pen and paper and C denotes CONJECTURED. Each row includes the intermediate claims in its line range. The labels are those of the final version.

| ID | Lines | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | 5–13, 286 | Uniform linear lower bound for arbitrary starts | C | C | OK |
| 2 | 13, 15–25, 67–71 | Residue lists, disjoint classes and cancellation of common marks | P | P | OK |
| 3 | 27–39 | Prime sums, subsequences, total limiting measure and absence of atoms | P | P | OK |
| 4 | 51–57 | Unique large labels, (2), (3), endpoint and original-sequence example | P | P | OK |
| 5 | 61, 73–88 | Small-prime truncation, exact products and summed sieve errors | P | P | OK |
| 6 | 90–103, 279 | Sieve main term, distinguished prime and uniform conclusion of Lemma 2 | P | P | OK |
| 7 | 107–120 | Ordered tuple weights, positive prescribed mass and bound on undesired draws | P | P | OK |
| 8 | 121, 280 | Control of failures and of the discarded boundary in Lemma 3 | P | P | OK |
| 9 | 41–43, 123–127, 281 | Theorem 1 part 1 and iteration through small support points | P | P | OK |
| 10 | 131–155 | Common product sampling, transfer of exceptional events and (7) | P | P | OK |
| 11 | 157–165 | Band and moment selection, synchronized quotients and removed hits | P | P | OK |
| 12 | 63, 167–173, 282, 288 | Diagonal choice, transformed measures and Proposition 5 | P | P | OK |
| 13 | 175–185, 283 | Scaled boxes, positive limiting mass and a moment above two | P | P | OK |
| 14 | 187–208 | Weighted reciprocal mass of a bin, (8) | P | P | OK |
| 15 | 199–214 | Decomposition by greatest common divisor and uniform bound (9) | P | P | OK |
| 16 | 216–234, 284 | Length truncation, (6), (10) and restricted second moment (11) | P | P | OK |
| 17 | 238–254 | Positive fraction of weighted hits surviving the cutoff, (12) | P | P | OK |
| 18 | 256 | Two deficit bounds and removal of small disagreements | P | P | OK |
| 19 | 258–267 | Exactly one large disagreement on each side and (13) | P | P | OK |
| 20 | 44–49, 63, 269–273, 285 | Two-prime bound, contradiction and Theorem 1 part 2 | P | P | OK |

## Findings from the negative pass

### Prime sums and sampling

**PROVEN (pen and paper), groups 2–9.** [Residue recovery, Theorem 1](../residue-recovery.md) supplies the introductory lists. The proof itself only needs equality or disjointness of the classes for each prime. [Lemma 6.1](../logarithmic-atom.md#6-from-exponent-lists-to-windows) gives (1), including the uniform log-weighted interval error. On compact interior bands the limiting sum of the two positive measures is $dx/x$, which excludes atoms in either. Removing $p=T$ costs at most $1/T$ in reciprocal weight. A repeated smooth component divides the distance between positions, so a component exceeding $T$ occurs only once.

In Lemma 2 the total rounding error is $O_\eta(T^{-3\delta/2}(1+\log T))$. The truncation tail $e^{-10R}$ is smaller than the lower bound $e^{-4R}$ for the product. Omitting primes of $d_1d_2$ costs a factor tending to one at fixed $\eta$. The remaining list sum cancels the sieve product up to $O(\theta^{-2})$. The bound after taking the limit superior is $O_{a,\delta}(\sqrt\eta(1+R^2))$, which vanishes. This uses the fixed margin in row A.

Lemma 3 needs no hypothesis that actual draws exhaust the comparison measure. The desired box is inside $s_k\le1-\xi$ once $\xi<1-hv-b$. Its lower mass bound can use $u^h a C((u,v))^h B((a,b))$ with a fixed reduction to absorb errors. On the concentration event undesired draws in this region have upper limit at most $(1-\xi)^{-k}(1-c)$. The count of factors with $2\xi<x_p<1/4$ has limiting mean $\mu=\log(1/(8\xi))$ and limiting upper variance at most $\mu$. For $\mu>k$ the limiting upper probability of at most $k$ factors is at most $\mu/(\mu-k)^2$. Otherwise every draw succeeds and leaves a factor of weight above $2\xi$. This accounts for all missing mass when $T$ tends to infinity first and then $\xi$ decreases. Taking one small fixed $\xi$ gives a positive lower probability. Nonatomicity allows the first support point to avoid $1/2$. The initial excluded band then supplies arbitrarily small support points for the second application.

### Transfer to shorter intervals

**PROVEN (pen and paper), groups 10–12.** The pair law weights a position by $H/\mathbb EH$ with $\mathbb EH\to m>0$. Since $1/(2+\zeta)+1/2<1$, Hölder removes the exceptional set even with the extra factor $1+Z_j(I,1)$. The same strict inequality permits a power $1+\xi$ of $Z_j$ under the pair law. The restricted average therefore survives deletion of the last incomplete hit and repetitions. The first $M$ hits agree exactly because both starts have the same remainder modulo $d$. The two clipped errors are averaged together before choosing one $d$.

The lower bound on $m$, the moment constants and the minimum exponent can all depend on $\varepsilon$ here. At fixed $\varepsilon$ their costs enter errors tending to zero. Only the coefficient of $\varepsilon$ in the clipped error needs to be absolute. On each fixed compact band of the new variable, the primes dividing the chosen $d$ have reciprocal mass tending to zero since their original exponents stay bounded below there. The moving endpoints converge to continuity points. Doubling the old exponents therefore transports both measures and carries the desired new range back to $(0,1/4)$.

### Product counts and the final comparison

**PROVEN (pen and paper), groups 13–20.** [The geometric theorem](../logarithmic-atom.md#1-the-geometric-statement), including its construction in §§2–5, supplies disjoint boxes and fixed spanning rows on their closures. Halving coordinates preserves the measure. The upper corner satisfies $2\sum x_i+|v\cdot x|<1-w+w/8<1$. Thus the integer moment expansions apply even at that corner. The convex hull contains a neighborhood of $2\mathbf1$, so the exponent gain can be chosen positive at each fixed width.

For (8), distinguishing a prime contributes $O_r(w)$ against the log weight, which cancels the $w$ in $jw$. For (9), squarefreeness gives pairwise coprime factors $s,d/s,e/s$ before dropping restrictions. The sum up to $N/2$ is $O(N^{-2/3}N^{2/3})$ and the other half is $O(N^{-1/3}N^{1/3})$. Neither half incurs a logarithm. The exponent $r\log r-r+1$ for $r=21/20$ is strictly positive. For the retained pairs, $[d,e]\le de<T$ and the cutoff on the number of common primes bounds $\omega([d,e])$. With $r=2/3$ the cost in (11) is $w^{-\alpha}$ with $\alpha=(21/10)\log(3/2)<1$.

Conditioning on $dp$ leaves an error bounded by $O(T^c dp/T)=o(1)$ in the additional count. Markov retains a proportion with lower limit at least $1-40/41$ as $w$ decreases after the window limit. The slack in the cutoff is $(21/10-21/20-41/40)\log(1/w)=\log(1/w)/40$, eventually larger than $1/c$. Line 244 counts distinct common primes, as required. Hölder removes the exceptional weighted hits at each fixed width. The bound $P\le1/a$ then transfers the lower bound from $HP$ to $H$.

The deficit estimate costs $O(m_w/K_1)+o(1)$ for the two sides together. The small disagreement sum vanishes in second moment by first cutting at a fixed positive exponent and then sending that exponent to zero. Its loss against $H$ tends to zero at fixed $w$. The two strict inequalities defining $\lambda$ leave room for all errors of order $w$. The selected primes must be distinct, so the Chinese remainder theorem gives an unconditional pair probability $O(w)$ after summation. Cauchy–Schwarz uses (11) on exactly the retained event. The upper bound $O(w^{(1-\alpha)/2})$ tends to zero while the lower bound stays at least $c_1c_0/4$. No moment above order two needs a uniform constant as $w$ decreases.

## Positive pass and underclaims

The second pass checked the hypotheses against the proof and looked for a stronger result in the project. The [selection result for a single interval](../rough-divisors.md#7-selection-of-shorter-intervals) does not synchronize the two quotients. The [residue lists](../residue-recovery.md) allow several choices. Neither supplies the missing premise in the question on line 288 or a proof of group 1. The endpoint extension and original-sequence application already appear on line 57. No completed result in the target remains labeled as a conjecture.

### Optional strengthening of Lemma 4

- **Pass** Positive.
- **Location** [Target, line 141](../two-intervals.md#3-sampling-common-products).
- **Quote** “Suppose that $x_p\ge c>0$ for every prime in every $d$.”
- **Stated and supported label** PROVEN (pen and paper) with this hypothesis.
- **Verdict** STRENGTHEN CANDIDATE.
- **Evidence and path forward** Line 151 uses the hypothesis to control omitted prime terms. To remove it in Lemma 4 alone, split the omitted sum at $p=L$. Below that cutoff (1) gives $O(\log L/L)$. Above it the sum is at most $\sum_{p\mid d}x_p/L\le1/(2L)$. This change would require a separate check of any use outside Lemma 4. The two applications in the target supply the stated hypothesis.

## Scope, wording and label drift

The proof references following “follows” on lines 88, 115 and 214 each specify the computation. No unsupported hedge remains. The open question on line 288 is separate from both parts of Theorem 1. The paper makes no Lean or finite-computation claim. The proof and matrix labels were checked again after the independent passes, including the fixed margin in row A and the prime restriction on line 244.

## Required before CERTIFIED

Nothing remains.
