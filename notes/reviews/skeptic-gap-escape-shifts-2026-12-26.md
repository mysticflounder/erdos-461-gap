# Math Skeptic audit of shifts of active prime factors for Erdős Problem #461

**Target** [Shifting active prime factors](../gap-escape-shifts.md), 236 lines, SHA-256 prefix `3828cd417fa9722f`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 20 groups, all confirmed in the final text.

## Summary

Proposition 1 is **PROVEN** by pen and paper under its stated hypotheses. It starts with a constant limiting density for the specified measure on the positive interval and gives a lower bound on each bounded open interval strictly below zero. The density hypothesis remains part of the proposition. The unrestricted question in Problem #461 remains **CONJECTURED**.

## Claim ledger

Line numbers refer to the target. All PROVEN entries are pen-and-paper results.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 5–13, 236 | Uniform lower bound for arbitrary starts | CONJECTURED | OK |
| 2 | 33–39, 234 | Proposition 1 under its density hypothesis | PROVEN | OK |
| 3 | 45–46, 226 | Red event bounds and weighted transfer | PROVEN | OK |
| 4 | 33, 47, 227 | Row tests and the active range after early onset | PROVEN | OK |
| 5 | 51–63, 70, 228 | Early sign vector with all test slots negative | PROVEN | OK |
| 6 | 63–70, 229 | Full and partial bin masses, shifted ratios and prime counts | PROVEN | OK |
| 7 | 53–70, 86 | Singleton supply, shell caps, collision and boundary losses | PROVEN | OK |
| 8 | 72–78, 230 | Invariance of chosen signs and rounded positions | PROVEN | OK |
| 9 | 80–86 | Product description of the activity tests and source mass | PROVEN | OK |
| 10 | 90–108 | Two ordered endpoints and eligibility for transfer | PROVEN | OK |
| 11 | 110–119 | Reciprocal normalization and bounded endpoint mass | PROVEN | OK |
| 12 | 121–132, 231 | First and second moments of the density factor | PROVEN | OK |
| 13 | 150–162 | Pair involution, complete cells and independent orientations | PROVEN | OK |
| 14 | 164–180, 232 | Hellinger estimate and total mass of cells with many bad pairs | PROVEN | OK |
| 15 | 136–148, 182 | Random matching and convergence of the paired ratio | PROVEN | OK |
| 16 | 186–199 | Single-slot reverse counting and integral upper bounds | PROVEN | OK |
| 17 | 201–205 | Individual convergence in measure and in mean | PROVEN | OK |
| 18 | 209–216, 233 | Multiple distinct shifts with bounded total charge | PROVEN | OK |
| 19 | 218 | Interval covering and domination of measures | PROVEN | OK |
| 20 | 235 | Formal proof obligation | CONJECTURED | OK |

## Findings

### Adversarial-negative pass

**Inputs.** [Transfer, Theorem 1](../gap-escape-transfer.md#2-statements) applies to nonnegative weights constant within the distinguished block and reserved batches. The first distinguished prime is restricted using the unchanged upper factor. The transferable lower range contains every shell used for the shifts. [Crowding, §4](../gap-escape-crowding.md#4-propagating-activity) applies to the incidences in $H$ since they have the first mesh point as onset and no failed tests. Its activity interval contains the full range from $0.0001W$ to $0.02W$ eventually, since $j_0\le\lceil\sqrt W\rceil$. The choice of tests depends only on the actual row and which red shells are occupied. [Theorem 1 on signed sums](../gap-escape-signs.md#1-ranges-of-marks) allows the chosen test slots, all negative, and left endpoint rounding with fixed tolerance $s/2$.

The input reviews are [transfer](skeptic-gap-escape-transfer-2026-12-26.md), [crowding](skeptic-gap-escape-crowding-2026-12-26.md), [signs](skeptic-gap-escape-signs-2026-12-26.md) and [profile estimates](skeptic-gap-escape-profile-2026-12-26.md). I checked the hypotheses used by this argument against the corresponding statements.

**Prime bins and guards.** Equation (8) in [the arithmetic profile estimate](../gap-escape-profile.md#4-arithmetic-transfer) gives error $O((Ay)^{-100})$. The full-bin main term has order at least $e^{-71r}$, so the relative error tends uniformly to zero. This also bounds a shortened last bin from above. Summing the collision bound and the mass of the boundary strips over the indicated shells costs $o(1)$. There are $0.0001W+O(1)$ test shells. Their independent singleton indicators have means tending to $1/e$, so the threshold $10^{-5}W$ is strictly below the limiting expected count per $W$. The summed cost of the half-cap restriction is $O(1/W)$. Transfer then gives negligible excluded mass on compact windows.

The dyadic rational $s$ is a common integral multiple of every test-bin width for large $T$. Moving two singleton slots in opposite directions keeps every candidate sign sum and the slot order fixed. Hence the lexicographic selection is invariant. The $O(W^3)$ bin errors sum to $o(1)$, even at doubled multiplicity. Rounding the distinguished block and the batches contributes $O(1/W)$. Convergence to an atomless limit on the source interval absorbs these errors at its endpoints.

**Endpoint costs.** The weights in (6) use original slots as indices. Expanding each falling factorial counts distinct primes in order. The half cap permits every endpoint, and the sign discrepancy keeps it in a compact interval strictly inside the transfer range. The exact distinguished prime and batch representatives occur in the divisibility condition. The added weights after expansion depend only on their common block and batch data. Thus one can add weights over coincident endpoints and apply transfer without conditioning on the row.

A missing bin contributes its specified reciprocal mass. For a doubled bin the ordered-pair reciprocal sum is at most the square of that mass, canceled once by the normalizing weight. The original products have unique bin patterns at fixed distinguished data. This proves (8) with no multiplier for alternative sign vectors. The fixed-$b$ integral for the large prime costs $O(A/L)$ by the weighted prime estimate in [Lemma 2 on gap dispersion](../gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap). The product over remaining primes is $O(L/A)$ by the same estimate. The count of possible distinguished data is bounded on the window. The normalized endpoint mass is therefore bounded. The exact first and second moment factors in (9) differ from one only through products of $1-1/N_j$ or their reciprocals. On $G$ each reciprocal count is at most $e^{-0.01W}$ and at most $O(W^3)$ factors occur.

**Hellinger estimate.** Adding the specified integer step to the first bin index flips its quotient parity, so the pairing is involutive. Interior points always have valid partners. The argument includes all orientations when estimating a cell, even those that leave the interior or lose activity. The rounded source window and the chosen vector are invariant under every toggle. The activity indicator is used inside the density factor. It separates across slots because the shell counts and row are fixed. At the plus endpoint each test slot has disappeared. Only its reciprocal weight remains, so the orientation probabilities factor and lie in $[1/3,2/3]$ eventually.

For a bad pair the two-point variance is at least $\gamma^2\max(A_0,A_1)^2/9$. Taking the square root after the variance identity gives the factor $\exp(-\gamma^2/18)$ per bad pair, including one zero orientation. Cells with zero density cost nothing. Cauchy–Schwarz over disjoint cells uses precisely the two bounded moments in (7) and (9). The number of pairs is bounded below by a positive multiple of $W$, so a positive fraction of bad pairs has vanishing source mass. A uniform matching with fair parity makes each directed pair equally likely in expectation, including the odd-cardinality case. A ratio error greater than $\epsilon$ forces relative disagreement at least $\epsilon/(1+\epsilon)$. This proves (10) without requiring independence of different discrepancies.

**Individual and simultaneous moves.** A move with positive ratio preserves all required tests. For fixed target and moved slot the inverse bin is determined. The aggregate source weight already sums all original prime choices, and the count ratio replaces this by the number of target prime choices. The target still has the same singleton slots, so averaging with weight $1/R$ gives at most one total charge. Both translated intervals stay strictly inside $(0,c)$, allowing the assumed constant density to bound the two integrals.

By restricting to paired ratios close to one, the lower limit for the integral of their square root is the limiting source mass. The upper bounds in (11) then force the difference of the individual square roots to have vanishing squared integral. The sum of these roots converges in measure to two. The bounded negative parts of the individual deviations have vanishing integral, and (11) gives the same for the positive parts.

For a fixed number of distinct slots every marginal is uniform. A union bound proves convergence of the product in measure. Only a lower bound on its integral is needed. The inverse count uses the same falling factorial of $R$ on both sides. Distinct singleton shells prevent collisions. The translated intervals cover the negative half-line with overlapping interiors, so compactness gives a finite subdivision of any closed target interval. Shrinking each piece before taking limits absorbs the rounding errors. Approximation from below by step functions on disjoint open intervals proves the asserted measure domination.

### Adversarial-positive pass

The separate signed-sum theorem supplies more choices than needed for the deterministic selection here. The individual integral bounds and convergence in measure also give convergence in mean, explicitly recorded at line 205. The transport result uses only a lower bound for the product integral. It does not assert equality of the negative and positive limiting densities. The project’s dead-end record contains no competing claim on this argument.

## Weasel words and scope conflation

No unsupported step or change of probability space was found. The full orientation cells are used only for upper estimates, and the interior restriction is used for the transported lower bounds.

## Lean sorry graph

No Lean theorem is cited to justify a PROVEN label. The formal obligation remains open.

## Underclaims, strengthen candidates and label drift

The strengthened integral statement from the positive pass appears in the final revision. No further label change is warranted. No base revision was supplied for a change audit.

## Required before CERTIFIED

None.
