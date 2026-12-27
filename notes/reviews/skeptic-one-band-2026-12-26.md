# Math Skeptic audit of agreement from one band of primes in Erdős #461

**Target** [Agreement from one band of primes](../one-band.md), 241 lines

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 24 groups, all 24 confirmed in the final text. No downgrades, upgrades, restatements, clarifications or strengthening candidates remain.

## Summary

Theorem 1, its application to intervals with vanishing label fractions, the list assertion and rows A–G are **PROVEN (pen and paper)**. The proof takes the interval length to infinity at fixed list cutoff. It then sends the cutoff to zero along a deterministic sequence. The crucial estimates have sufficient slack in both stages. The extension to a band anywhere below one half and the original uniform lower bound remain **CONJECTURED**.

## Claim ledger

Line numbers refer to the [target](../one-band.md). P denotes PROVEN by pen and paper, C denotes CONJECTURED. Each row covers the intermediate deductions in its line range. The labels are those of the final text.

| ID | Lines | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | 5–13, 237 | Uniform linear lower bound for all intervals | C | C | OK |
| 2 | 15–29 | Residue classes, uniqueness of a large label and upper-tail implication | P | P | OK |
| 3 | 31–44, 230 | Subsequence reduction, nonatomic endpoints, gap and full private measure | P | P | OK |
| 4 | 46–62 | Interior choice of exponents, slack in (2) and openness of the moment property | P | P | OK |
| 5 | 64–74, 220–224, 235 | List assertion, mass of boxes and cutoff sequence | P | P | OK |
| 6 | 76–87 | Distinct tuples, reciprocal sums, one-list upper and two-list lower bounds (4) | P | P | OK |
| 7 | 89–94, 232 | Mixed moment interpolation and removal of exceptional positions (5) | P | P | OK |
| 8 | 96–103, 232 | Expected marked sum, small last coordinate and weighted deficit (6) | P | P | OK |
| 9 | 105 | Conditional factorial moments and cutoff for additional hits | P | P | OK |
| 10 | 107 | Opposite-list multiplicity, two deficit losses and small-prime removal | P | P | OK |
| 11 | 109–114 | Coprimality, size, relative width and multiplicity of exact products | P | P | OK |
| 12 | 116–123, 233 | Weighted two-list sieve, prime sum and contradiction | P | P | OK |
| 13 | 125–137, 192, 231 | Poisson law and one-dimensional approximation and rank inputs | P | P | OK |
| 14 | 139–150 | Line populations, strip areas and two shell estimates | P | P | OK |
| 15 | 151–157 | Conditional Fourier decay and square-integrable density | P | P | OK |
| 16 | 133–137, 159–165, 234 | Smoothing, tail summation, deterministic subsequence and (7) | P | P | OK |
| 17 | 167–180 | Projected directions, permitted digits and balanced lifts in the two cases | P | P | OK |
| 18 | 182–188 | Positive masses, full row rank and convex hull around the all-ones vector | P | P | OK |
| 19 | 192–203 | Sufficient prefix, appended targets and the conditional sampling construction | P | P | OK |
| 20 | 205–212 | Positive density for group totals, fixed parameters and conditional density of $Y$ | P | P | OK |
| 21 | 214–222 | Moving target, tail restriction, list length, sorting and bounded multiplicity | P | P | OK |
| 22 | 21–29, 38–44, 123, 224, 236 | Theorem 1 for the original sequence under the two tail assumptions | P | P | OK |
| 23 | 241 | Extension to a common band anywhere below one half | C | C | OK |
| 24 | 241 | Obstruction to the stated moment property for two common marks at least one third | P | P | OK |

## Subsequence reduction

**PROVEN (pen and paper).** A smooth component exceeding the interval length cannot divide a nonzero difference of positions. This gives the two upper-tail hypotheses under the stated label assumptions. In a conflicting subsequence both limiting measures are dominated by $dx/x$ on compact intervals. There is no atom at either band endpoint, including $1/2$. The lower limit on the common band and the positive lower bound on the conflicting subsequence therefore persist after extraction. [Theorem 1, part 2 for two intervals](../two-intervals.md#preamble) rules out a conflict if common mass reaches arbitrarily close to zero. This leaves exactly (1) as the case needing the new argument.

## Findings from the negative pass

### Choice of exponents and moment witnesses

**PROVEN (pen and paper).** In the gap case the private measure on $(0,r)$ is $dx/x$. The common measure has no atoms, so it admits an irrational support point $b$ in the stipulated range. If $b<1/4$, then $hb<1/2+b$ gives $R>1/2-b>b$. If $b>1/4$, then $h=2$ and $R=1-2b>b$. Equality $b=R/2$ would force $(h+2)b=1$. The strict inequalities used for the private assignments therefore persist at a choice of $u$ just below $R/2$. Moving below that value supplies positive slack for the total of two private lists in (2).

The mixed vector $(p,A,A')$ can vary each private coordinate by one unit in either direction. For each common coordinate, a partial sum of private marks crosses $p_i$ with overshoot less than $\theta$. Subtracting the corresponding private unit vectors from the common unit vector gives a signed pair of admissible increments. Together these span. In the construction of (3), the second case instead uses three increments in positive balance. The first two project onto the $(1,q)$ coordinates with determinant one. If their private digits are $(a,b)$, the third has digit $-a-b\ge-1$. Its discrepancy is below $2\varepsilon$, covered by $D=4$. The remaining projected directions and the private spanning set complete the rank. A nonzero supporting functional at zero would vanish on every increment by their positive relation, contrary to that rank.

### Arithmetic weights, exceptional positions and the sieve

**PROVEN (pen and paper).** For each fixed $\varepsilon$ the dimensions are bounded, and the boxes give continuity sets for the limiting product measures. Equal-prime diagonals cost $o(1)$ since the largest reciprocal atom is at most $T^{-\varepsilon}$. The sum of the measures of all decreasing private lists is at most $\theta/\varepsilon$. For the lower bound in (4) integrate the squared private fiber mass against the same common tuple measure on both sides. Cauchy–Schwarz loses only the total mass of this fixed common region. Condition (2) makes the relative Chinese remainder error uniform even for two additional private primes.

The moment argument in [Lemma 6.2](../logarithmic-atom.md#6-from-exponent-lists-to-windows) applies to the mixed counts. Grouping equal slots leaves either a contradiction of residue requirements or a single compatible residue for each distinct prime. For the extra coordinate in $Z_j$, a group using that slot has a factor bounded by $x_q$, and $\sum x_q/q$ stays bounded down to zero. The moment witnesses work at the upper corners of finitely many small boxes by strictness, including a box reaching zero by monotonicity. This gives uniform integrability at fixed $\varepsilon$. On $S_j\le1$, subtracting $Z_j$ from the sum of $k$ over the counted tuples bounds the weighted deficit from above. The unrestricted difference of the expectations is $D\varepsilon\,\mathbb E W_j+o(1)$. Removing the exceptional positions costs $o(1)$ there and for $W$.

Under the normalized tuple measure, the first two factorial moments of the additional private count on either side are $m+o(1)$ and $m^2+o(1)$ at fixed $\varepsilon$. The cutoff leaves at least $0.15L-\log\theta$ above its limiting mean after allowing for designated primes. The discarded relative weight is $O(1/L)$. Counting all sublists on the other side converts (6) into absolute loss of order at most $\varepsilon^{-1/4-2.2\log 2}$, with $1/4+2.2\log 2<2$. The remaining small-prime loss is relative $O(\sqrt\varepsilon)$ by Markov. These estimates leave weight $\gg\varepsilon^{-2}$.

For each exact pair of private products the number of ordered common tuples is bounded at fixed $b$ on $S_1\le1$, and the list choices cost at most $2^{\omega(d_1d_2)}$. The fixed-$\varepsilon$ rounding error in [Lemma 2](../two-intervals.md#1-two-sums-below-one-half) still vanishes after multiplication by $2^{1/\varepsilon}$. After the distinguished prime costs $O_a(\varepsilon^{1/4})$, the two possible sides and the weight two give a local factor $1+4/p$. Splitting it as in the proof cancels the sieve product at cost $O(L^2\varepsilon^{-2})$. The upper bound divided by the lower bound tends to zero because $\varepsilon^{1/4}L^2\to0$.

### The two-dimensional Fourier estimate

**PROVEN (pen and paper).** Translation by $(1,1)$ gives the ten lattice points of the triangle with vertices $(0,0),(3,0),(0,3)$. The zero-difference mass is $1/10$. If all parallel fibers contain at most three digits their squared counts sum to at most 30. Four on one line require horizontal, vertical or slope $-1$ direction, each giving $4^2+3^2+2^2+1^2=30$. Thus the exceptional line, including the zero difference, costs at most $0.3$. Two independent nonzero differences cannot both have projections smaller than $c_0|v|$ for a sufficiently small fixed $c_0$, by the finitely many invertible two-row matrices.

The frequency bin lies in a disk of radius $e^{s+1}$ intersected with finitely many possible strips of width $O(e^r)$. Its area is $O(e^{s+r})$. The independent shell-location factors give the exponents on both $q_1$ and $q_2/q_1$ in the proof. Both numbers are strictly less than $e^{-1}$, so the count error $o(s)$ and the fixed shell offset leave a positive $\delta$. The infinite transform has a summable mean-square majorant after integrating over the bins. For the smoothed finite transform and $s>m$, the summand for $r\le m$ is
$$
 e^{-5(s-m)-\delta m-\delta r}.
$$
Summing $m<r\le s$ first gives $O(e^{-4(s-m)-2\delta m})$. These bounds handle the full complement of the low-frequency region. On that region the summable majorant and pointwise convergence give mean-square convergence. Plancherel and the countable capped-error subsequence then give simultaneous almost-everywhere convergence for every chosen rational box. A positive smoothed density at a target requires an actual digit choice in the prescribed open box.

### Positive measure and moving targets

**PROVEN (pen and paper).** The [finite rank and truncation lemmas](../logarithmic-atom.md#3-sampling-finitely-many-targets) are applied on the same deterministic subsequence. An initial sufficient prefix fixes the proportionality factor. The appended singletons enforce it on all new coordinates. Each new nonconstant signed combination has a conditional density and hence misses the exceptional target set almost surely.

The assignment sets have full affine span, and the desired normalized vector is interior. Independent two-point coordinates supply strictly positive masses. The convolution of two uniform densities on $F$ is continuous, nonnegative and integrates to one. It is positive throughout some open interval. Sums of independent pairs give open intervals of positivity growing linearly in their number. This permits fixed positive radii about the prescribed group masses after scaling. An invertible minor of the map in (8) gives a positive joint density on a neighborhood of $(u,y^*)$. In the subsequent affine change of variables the determinant in absolute value is $\lambda^{h+1}$. Thus $Y$ has a density conditional on $X$, the prefix and $p$, even though $Y$ depends on the shell samples. The use of countably many rational scales and integer group sizes produces one fixed choice with positive probability.

The expected unscaled tail is $t_m$. A single sufficiently large $H$ bounds the probability of a bad tail at each index after restricting the positive event. No eventual almost-sure tail bound is required. A finite cover of the possible normalized shifts by rational boxes of diameter less than one allows approximation of the moving target with error below $t_m$. The two dependent digits are chosen jointly, and all other projected rows admit separate ternary choices. The scaled shell count plus the fixed targets is $m+o(m)$, below the stated length cutoff eventually.

Finally the restricted target density is bounded before discarding auxiliary conditions. Sorting cancels the count factorial in each shell and leaves density $e^{-m}=t_m$ relative to the ordered list measure. The number of placements of the finitely many labeled targets is bounded independently of $m$ by the bound on marks above $a$. The common sampling normalization is fixed. Hence the list measure is at least a constant times $1/t_m=\lambda/\varepsilon$. Openness in each allowed dimension and continuity of finite measures from below allow finite unions of boxes with the stated closure properties.

## Positive pass and underclaims

The positive pass checked the argument against the two preceding notes and the other #461 results in the project. The compactness argument already gives the conclusion for the original sequence under a positive lower limit on one band. Both upper-tail hypotheses enter the weighted deficit comparison. Neither the [earlier agreement theorem](../two-intervals.md) nor the [logarithmic atom theorem](../logarithmic-atom.md) supplies the missing wider-band case.

**PROVEN (pen and paper), group 24.** For two common exponents at least $1/3$, the strict cost bound $m\cdot z<1$ implies $m_1+m_2\le2$ by integrality and nonnegativity. Every convex combination satisfies the same half-space constraint, with equality at the all-ones vector. This proves the scope limitation of this particular moment argument. The wider theorem in group 23 remains **CONJECTURED**.

## Scope, wording and label drift

The earlier sampling and sieve inputs are pen-and-paper results. The [two-intervals audit](skeptic-two-intervals-2026-12-26.md) and [logarithmic-atom audit](skeptic-logarithmic-atom-2026-12-26.md) give additional checks on those inputs. The present review checked their statements and uses, including the separate two-start and weighted-coordinate extensions of the moment argument. No Lean or finite-computation claim is made. No unsupported hedge remains. The completion matrix and theorem labels were checked after the two passes.

## Required before CERTIFIED

Nothing remains.
