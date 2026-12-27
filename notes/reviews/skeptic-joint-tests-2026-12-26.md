# Math Skeptic audit of joint divisor tests for Erdős #461

**Target** — [docs/461/joint-tests.md](../joint-tests.md)

**Date** — 2026-12-26

**Verdict** — CERTIFIED

**Claims audited** — 14 confirmed, zero label changes or required clarifications

## Summary

Theorem 1, Propositions 2 and 3, and Lemmas 4 and 5 are **PROVEN (pen and paper)**. The first construction uses a separate law for each prescribed shift set. Proposition 2 requires agreement at shift zero across laws. Proposition 3 allows arbitrary row distributions and uses a polynomial lower bound on the number of shifts. The uniform linear bound for intervals remains **CONJECTURED**. None of the proofs relies on Lean or a finite computation.

## Claim ledger

Locations are lines in the target. All PROVEN entries have pen-and-paper evidence. The final column applies to both review passes.

| ID | Lines | Claim | Stated label | Supported label | Verdict |
|---|---|---|---|---|---|
| A | 13, 246–250 | Uniform linear lower bound for intervals | CONJECTURED | CONJECTURED | OK |
| B | 48–56 | Interval test error and the two implications between tail and label count | PROVEN | PROVEN | OK |
| C | 58, 87–98, 235–236 | One-row inputs including support reduction in the cited one-row result | PROVEN | PROVEN | OK |
| D | 66–102 | Lemma 4, normalization, comparison, full support and insertion bound | PROVEN | PROVEN | OK |
| E | 106–112 | Diagonal parameter choice and prime partition | PROVEN | PROVEN | OK |
| F | 62, 114–122 | Linear maps preserve each row and all compatible tests on the selected primes | PROVEN | PROVEN | OK |
| G | 126–143 | Nonnegative output measure | PROVEN | PROVEN | OK |
| H | 147–162 | Exact joint probabilities, common realization, equal row laws and finite support | PROVEN | PROVEN | OK |
| I | 172, 215, 221, 241 | Prime sums used in both directions | PROVEN | PROVEN | OK |
| J | 166–183 | Uniform marginal tail | PROVEN | PROVEN | OK |
| K | 21–36 | Theorem 1 with all prescribed shifts and all allowed tuples | PROVEN | PROVEN | OK |
| L | 187–213 | Lemma 5, factorial moments and positive lower bound | PROVEN | PROVEN | OK |
| M | 38, 215 | Proposition 2, common law at shift zero | PROVEN | PROVEN | OK |
| N | 40–44, 217–228 | Proposition 3, all but $O_{\alpha,\delta}(H^\delta)$ rows | PROVEN | PROVEN | OK |

## Findings

### Negative pass

**A–B.** At each prime the maximal exponent determines a residue and compatibility ensures all weaker restrictions hold there. The Chinese remainder theorem gives one class modulo the least common multiple. Counting that class gives the floor or ceiling bound. A large label occurs at most $1+1/\epsilon$ times, and the number of small labels is at most $\epsilon T$. For a lower bound $f(n,T)\ge cT$, taking $\epsilon=c/2$ yields the claimed tail. Conversely a positive tail bounds $f(n,T)/T$ below using the multiplicity bound. In both converses of Section 5 the selected product exceeds $T$, so the permissible interval error $1/T$ exceeds the exact probability being used.

**C–D.** I checked [the one-row proof](../divisor-marginals.md), lines 33–116 and 118–139. The chord bounds give a uniform strict gap on compact intervals, including the special first interval. The derivative and jump estimates give bounded variation there. Partial summation against the Möbius sums, using the prime number theorem and the $1/B$ bound for the discarded range, gives a uniform error tending to zero. Grouping by the product of the two indices gives the asserted inversion and mass identities. The support-reduction argument uses the normalization row to produce perturbations of both signs and a minimizer of the tail with at most $T$ labels.

The new proof uses the law **before** that reduction and retains the prime $T$ in the auxiliary law when needed. The first component contributes $1/d-CT^{-a}d^{-s}$, precisely canceling the second term upon addition of the independent component. On the first range of line 100 the squared factor $(1-\delta_B/2)^2$ bounds the error. The other two ranges cost at most half the main term, leaving an absolute lower constant independent of $K$. Removing $p^j$ injects the projected first-component summands into those with the prime absent. The worst capped geometric ratio costs at most $(1-2^{-1/2})^{-1}<4$. The independent component alone gives full support.

**E–G.** For fixed $K$, $K\log R/\log T\to0$, so increasing integer thresholds can impose all three conditions at once. At one prime the pushforward to any single entry of (5) is the original point mass, including the zero-entry case. Products of these tests are preserved across distinct primes because the maps act on separate coordinates. Independence is used in the initial product of row laws. No independence across the prime factors of a row is assumed.

To check signs, fix all input vectors at occupied primes. There is exactly one contribution with every empty prime initially zero. Any changed empty prime with only one positive input has coefficient zero. For $r\ge2$ the absolute coefficient is $r-1$. Bound (4) applies successively even if the fixed vectors already contain collisions. With $t=2D_0Hp^{-s}$, the series in (6) is bounded by $\sum_{r\ge2}r t^r/r!=t(e^t-1)$. Here $t=o(1)$ uniformly and $2s-1$ stays bounded away from zero. The absolute error divided by the base mass is at most $\exp(O(H^2R^{1-2s}))-1=o(1)$. Each class has positive total and collision targets have zero mass.

**H.** The small-prime law uses independent residues and tests only below the cap. Two different shifts cannot both reach the cap because its prime power exceeds their distance. At most one next digit must be avoided, which is possible also at $p=2$. At an occupied large prime the chosen class fixes the valuation exactly and all other rows differ by units. At an empty large prime $p>H$ leaves at least one class available. Combining the finitely many prescriptions gives a positive representative per sample. Line 162 treats the finite initial range including $T=2$.

**I–K.** In [the prime-sum proof](../gap-dispersion.md), lines 48–62, the central binomial bound controls the prime floor errors, the higher-power contribution is $O(X)$ by a convergent sum, and partial summation gives (4) there. In the target, each nonzero difference costs at most $\log T$ after charging distinct prime divisors. Thus (7) is uniform. Both $ab$ and $\log R/b$ equal $\sqrt{a\log R}$, and $b/\log T=ab/K\to0$. Markov's inequality and projection reduce the tail to the geometric weight and a harmonic sum with normalized summands bounded by $2a/k$. The result is uniform over rows and shift sets. The least common multiple need never be bounded by $T$ in this argument.

**L–N.** The missing terms in the ordered factorial moment expansion are bounded by a union over the repeated pair of positions. The square sum is at most $T^{-1/L}\lambda_T$. The polynomial in line 211 agrees with the indicator up through $L+1$ and is nonpositive thereafter. This proves the positive bound with error independent of the law. In Proposition 2 the two products are coprime and at most $T$ each. The law may change with $b$ because the recovered event depends only on the label at zero, whose distribution is fixed. In Proposition 3 the choice $L>4/(\alpha\delta)$ ensures $H^{\delta/4}>T^{1/L}$. The reciprocal sum tends uniformly to $\log 2$ since $\log H\ge\alpha\log T$. Each residue class contributing exceptions has at most $L+1$ indices. There are at most $H^{\delta/2}$ primes, each at most $H^{\delta/2}$. Outside their exceptional union one can choose up to $L+1$ distinct witnesses greedily. Their coprime tests recover the required factorial moments of the single label exactly. Taking half the positive limit bound in (9) gives a uniform constant once $T$ is large.

### Positive pass

I checked the project overview (the summary of the Erdős #461 notes in the development repository, not included here) and neighboring proof notes for stronger evidence concerning A. The verified interval inequalities leave the positive tail open. The cited support reduction applies to one-row probabilities. It supplies no joint support bound here. The final label for each new result matches its derivation. The following additional consequences do not change those labels.

**PROVEN (pen and paper), narrower family of pairs.** Line 38 of the target assumes “For every sufficiently large $T$, suppose (1) holds for a law of $U$ for each pair of shifts $\{0,h\}$ with $1\le h\le T$.” For fixed $0<\beta\le1$, it suffices to assume the tests and agreement at zero just for $1\le h\le T^\beta$, with a constant depending on $\beta$. Choose a fixed integer $L\ge1+2/\beta$ and primes in $(T^{1/L},T^{1/(L-1)}]$. Their reciprocal sum tends to $\log(L/(L-1))\in(0,1)$. For either $L$ or $L+1$ distinct primes, use $L-1$ of them in $a$ and the remaining one or two in $b$. Then $a\le T$ and $b\le T^{2/(L-1)}\le T^\beta$. The tests at $0,b$ recover (8) as in line 215. Lemma 5 applies.

**PROVEN (pen and paper), total variation on the large primes.** Line 143 concludes “All other targets have mass zero, so $W$ is a probability measure.” In fact $W$ is within $o(1)$ in total variation of $w^{\otimes H}$. Under the product law the probability of a collision is at most $\binom H2\sum_{n>R}n^{-2}=o(1)$. At each remaining target the class with that target as its base contributes at least $(1-o(1))$ times the product mass uniformly, and other classes have nonnegative totals. Summing the pointwise minima proves the claim.

## Scope and certification

No unsupported hedge, change of probability space, or claim of Lean formalization remains. O12 records future work. O13 retains the open interval question. No label changes are required for this version.
