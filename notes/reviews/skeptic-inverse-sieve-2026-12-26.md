# Math Skeptic audit of the inverse sieve for Erdős #461

**Target** [An inverse sieve for residue pairs](../inverse-sieve.md), 252 lines, SHA-256 prefix `ae451980aa70f14e`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 17 groups, all confirmed in the final text. No outstanding changes to labels or scope.

## Summary

Theorem 1, Corollary 2, Lemma 3 and Corollary 4 are **PROVEN** by pen and paper. The first theorem uses the rectangular lattice-point bound. Corollary 4 handles every representative in $[0,T]$ with its own parameters, using a higher derivative estimate. Both versions are implications under the stated assumptions on the sequence of intervals. The uniform lower bound for Problem #461 remains **CONJECTURED**.

## Claim ledger

All PROVEN entries below are pen-and-paper results. Line numbers refer to the target.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 5–13, 244, 250 | Uniform lower bound over all starts | CONJECTURED | OK |
| 2 | 20–41 | Admissible constants and representative range | PROVEN | OK |
| 3 | 75–79 | Uniform tests and reciprocal weight bound | PROVEN | OK |
| 4 | 81–83 | Sampling and matched prime weight | PROVEN | OK |
| 5 | 85–93 | Integer interpolation, degree and zero forcing | PROVEN | OK |
| 6 | 97–105 | Factor reduction and determinant bound | PROVEN | OK |
| 7 | 107–117 | Simple branches, curvature and rectangular lattice count | PROVEN | OK |
| 8 | 121–132 | Repeated capture and losses in reciprocal weight | PROVEN | OK |
| 9 | 134–142 | Cover with the prescribed step, height and set count | PROVEN | OK |
| 10 | 43–60, 144 | Bad primes, mean deficit and logarithmic convergence | PROVEN | OK |
| 11 | 47–50, 146–151 | Prime range through the square root | PROVEN | OK |
| 12 | 61, 243 | Selection of a sequence satisfying both limits on failure | PROVEN | OK |
| 13 | 63–69, 153–159 | Weighted conclusion, list sizes and residue conditioning | PROVEN | OK |
| 14 | 163–199 | Arbitrary representatives and derivative estimate | PROVEN | OK |
| 15 | 201–219 | Short interpolation with integral numerator and bounded denominator | PROVEN | OK |
| 16 | 221–231, 237–243 | Second cover, discarded weight and implications | PROVEN | OK |
| 17 | 248 | Example with a partition varying with the modulus | PROVEN | OK |

## Adversarial-negative pass

### Parameters, sampling and polynomial height

The first prime in the block need not equal its left endpoint. The binomial coefficient argument bounds the weighted count of primes in $(Q,2Q]$, since each such prime divides the numerator of $\binom{2Q}{Q}$ and misses the denominator. Every occupied block has $P>T^\delta/2$, so $\log P\gg_\delta L$. The left endpoint of a large dyadic block is composite. Hence the sum of prime reciprocals is $O_\delta(1/L)$ per block and $O_\delta(1)$ overall.

Sampling with replacement covers even groups smaller than the sample. For a fixed tested residue pair of density $u$ among the chosen points, the fraction missed is either $u$ or zero. Its expectation is $u(1-u)^s\le1/(s+1)$. Summing these expectations uses no independence across moduli. At each modulus a given point occupies one pair. Thus a matched weight lower bound counts **distinct** prime divisors of its polynomial value.

The evaluation vectors are integral and nonnegative before the subtraction. With $H=T^{3d}$, each coordinate is at most $NHT^d$. The inequality $N>2s$ gives more coefficient vectors than evaluations as soon as $1+NHT^d<H^2$. This last estimate holds uniformly for positive integers $d$ at large $T$ since $N\le(2d+2)^2\le 16^d$. Subtraction keeps each coefficient bounded in absolute value by $H$. The difference polynomial vanishes on a nonempty sample and has positive degree. Each matched modulus divides its value at the tested point, even if different sample members supply the matches.

The case $M_C=0$ is excluded from the sample and has $W_p=0$. When a sample is required, $M_C/\tau_C\ge1$. Hence $s\le9M_C/\tau_C$ and $d\le 9\sqrt{M_C/\tau_C}$. The factor $1000$ in the height comparison comes from $\tau_C^{3/2}=1000 L\sqrt{M_C}/Q_C$. This gives $6dL<\tau_C Q_C/2$ uniformly, even when the threshold varies with $T$. The integer value must then vanish. The upper bound $\tau_C\le\log4$ whenever a point qualifies yields $d=O(Q_C/L)$.

### Real factors and integer points

A nonlinear irreducible factor depending only on one coordinate has no real roots, as a real root would give a linear factor. For each factor involving both coordinates the determinant argument uses only coprimality in $\mathbb R[x,y]$. Clearing denominators preserves the $y$-degree bound on the second multiplier. Divisibility by $G$ would force that multiplier to vanish. The two polynomial spaces have total dimension $u+v$, including $v=0$. The matrix has order $O(h)$, with entries of $x$-degree $O(h)$. At a common zero the specialized image lies in the proper kernel of evaluation at the common ordinate, even when specialization lowers a degree. Hence the nonzero determinant controls all common abscissas.

Implicit differentiation gives the numerator $K$ shown there. If $G$ divides $K$, even one regular graph interval would give a line factor, since the second derivative would vanish identically. Otherwise $K$ is coprime to $G$. The cuts also remove vertical tangencies, horizontal tangencies and all boundary intersections. On every remaining interval, compactness of $[0,Y]$ and uniqueness of each simple root locally prevent any additional branch from appearing. Ordering the roots then gives at most $h$ graphs, each with nonzero first and second derivatives of constant sign.

Strict monotonicity gives nonzero integer components in both directions of every chord. This matters when the rectangle is thin. Counting vectors in the enclosing box costs at most $4\lfloor Xz\rfloor\lfloor Yz\rfloor$, with no additional term for either axis. Distinct slopes prevent repeats on a single graph, and the total rescaled length is at most two. Taking $z=(XY)^{-1/3}$ gives the claimed bound even if one floor vanishes. There are $O(h^3)$ graphs and the discarded abscissas cost only $O(h^2)$ points by distinctness. Summing over irreducible factors preserves the absolute constant.

### Passage to the progression theorem

Two selected lattice points on a line have different first coordinates. Dividing their difference by the gcd of its coordinates gives a primitive direction $(w,v)$ with $w>0$. Every integer point on the line differs by an integral multiple of this direction by Bézout's identity for the gcd. A line with $w>\sqrt T$ has at most $1+P/\sqrt T$ selected points in the block, and lines with at most one selected point cost at most one point each. Counting incidences overestimates the loss even when lines meet.

The first and last selected points on any retained line need not be consecutive lattice points. Enumerating intermediate points and extending the last piece are allowed because the cover can contain unselected points. The ordinate polynomial has integer coefficients and degree at most one, with $|v|\le T$ and $|y_1-v|\le2T\le T^3$. The denominator is one, and $w\le\sqrt T$ meets the step bound. Uniformly $1+P/\lfloor T^\lambda\rfloor\ll P T^{-\lambda}$ since $\lambda=\delta/8$. Thus even when $a+b=\epsilon$ the line count yields the required number of sets. The constants are exactly those of [selected progressions, Theorem 1](../selected-progressions.md), whose [audit](skeptic-selected-progressions-2026-12-26.md) includes (2a).

After $\lceil3\log_2 L\rceil$ rounds the residual cardinality in each group is at most $L^{-3}$ times the initial cardinality. Passing to reciprocal weight costs at most a factor two within the dyadic block. The factor $\log L$ for repeated interpolation is absorbed by the degree bound's denominator $L$ in the line count. The nonlinear loss has exponent $b+3a-\delta(2-\theta)/3\le -\epsilon$. The bound $P>T^\delta/2$ includes a possibly truncated first block. Discarding sparse lines and those with large step costs $o(1)$ after summing all $O(L)$ blocks.

### Prime ranges and conditioning

A position with $R_i>T$ has a unique smooth label, because the label divides any nonzero difference of positions bearing it. Hence these positions have density at most $f(n,T)/T$. The prime-count second moment on $(T^\delta,\sqrt T]$ has diagonal contribution bounded by $2\sum 1/p$ and off-diagonal contribution bounded by $2(\sum 1/p)^2$. For the latter bound every distinct pair has product at most $T$. Thus Cauchy–Schwarz controls all primes outside $\mathcal B$ in this smaller range. It gives no such estimate for general pairs above $\sqrt T$. The larger range uses the mean deficit from (2a). The deficit is in $[0,1]$, so convergence in probability to zero suffices for convergence in mean.

The integer $m$ encodes at most $m^2$ residue-pair classes. It can share factors with the test moduli. Only $p$ needs inversion, which is valid since $q\le 2T^a<T^\delta<p$ for large $T$. At fixed nonzero first coordinate modulo $q$, a listed value specifies exactly one second coordinate and distinct listed values specify different ones.

The [selection theorem](../rough-divisors.md#7-selection-of-shorter-intervals), in particular its diagonal choice in lines 277–281, supplies both limits on selected quotient intervals. The inference goes from failure of the uniform lower bound to existence of such a sequence. The proof does not infer logarithmic convergence on each original sequence. See also the [selection audit](skeptic-rough-divisors-2026-12-26.md).

### Arbitrary representatives

The change of parameters in Corollary 4 leaves $0<\lambda<\delta/4$ and $D,K$ fixed with respect to $T$. Vertical factors cost at most one selected point per abscissa. A real irreducible factor in $y$ with a selected point gives a constant integer ordinate.

For a factor in both variables, differentiation along a regular branch acts on polynomial numerators by $\mathcal D/G_y$. Applying the quotient rule to $A_j/G_y^{2j-1}$ gives the asserted exponent $2j+1$ and recurrence. Each step adds at most $2h$ to the degree. The determinant argument applies to $G_y$ and to $A_{D+2}$ when coprime to $G$. If $G$ divides the latter numerator, the derivative vanishes on every regular branch. Hence $g^{(D+1)}$ is monotone in either case. The boundary cuts keep each graph in $[0,T]$.

At distance greater than $H$ from the cuts, take the side on which the monotone derivative stays at least as large in absolute value and of constant weak sign. Iterating the fundamental theorem of calculus over $D+1$ copies of $[0,H/(D+1)]$ gives precisely the difference sum in the proof. Its absolute value is at most $2^{D+1}T$. This bounds the derivative without an assumption on the coefficients of the real factor.

All surviving points in a short block for the same factor lie in one interval of regularity, because $R<H$. Every intermediate abscissa retains distance greater than $H$ from its endpoints. This verifies the derivative bound at the point furnished by Rolle's theorem. The Vandermonde determinant is a nonzero integer, and the maximal exponent of $R$ in a cofactor times an ordinate is $D(D+1)/2$. When $m=1$ the denominator is the empty product one. For further points, multiplying the interpolation error by the denominator gives exponent at most $1-2+11/80=-69/80$ in $T$. An integer of this size must vanish for large $T$. The bound $11/80<1/2$ suffices for the denominator with step one, and the fixed factorial in the height estimate fits the exponent three.

The cuts cost $O_D(d^2 H)$ points per sampled polynomial. Their total reciprocal cost tends to zero because $b+2a-\delta/2<0$. Each factor needs at most $h$ progressions on each short block, since the surviving abscissas share one interval. This avoids charging every interval between cuts on every block. The factor $(\log L)/L$ absorbs all fixed constants even at $a+b=\epsilon$.

### Weighted formulation and partitions

Uniform smallness of $L^2 M_C/Q_C^2$ implies $\max_C\tau_C=o(1)$. Splitting according to $\mathcal A$ bounds the weighted sums by the uniform threshold times the total reciprocal sum and $\log4$ times the selected reciprocal sum. Both tend to zero in the respective ranges. In the last example $q\le2Q$ gives
$$
 \frac{L^2}{Q^2}\left\lceil\frac{q^2}{\lfloor T^b\rfloor}\right\rceil
 \le \frac{4L^2}{\lfloor T^b\rfloor}+\frac{L^2}{Q^2}=o(1).
$$
A fresh assignment at every $q$ puts each tested pair in a list containing it. This is outside the fixed grouping hypothesis. The example concerns the tests and makes no claim of a sequence violating the uniform lower bound.

## Adversarial-positive pass

I checked the same inventory for stronger claims, independently of the checks above. The provisional labels in the first draft understated the evidence. The author incorporated the following refinements and promoted the affected results after review.

* **Lines 34–41 and 81–93.** The missed weight is controlled by the weighted average list size. Balancing the interpolation degree against the matched logarithmic weight gives the explicit cube-root threshold in (1), with no initial restriction on $M_C$. The uniform small-list case follows in Corollary 2.
* **Lines 121 and 144.** Repeating capture restores all but negligible reciprocal weight. Thus the coefficient $c\delta$ from the selected progression estimate is retained in (2a).
* **Lines 97–117.** Rescaling each coordinate separately enlarges the permissible ordinate range in Theorem 1. The square case alone would not justify that range.
* **Lines 163–231.** The proof of the second cover controls a higher derivative and interpolates rational polynomials, which supplies Corollary 4. Its smaller exponent allowance is stated separately.
* **Line 219.** The phrase “The surviving selected integer points on each graph” fixes the scope of the cover. Lines 134 and 203 specify full blocks up to the last one, as used in the count.

The [selected progression theorem](../selected-progressions.md) and [rough-divisor selection theorem](../rough-divisors.md#7-selection-of-shorter-intervals) yield the cited conclusions with the hypotheses shown. Neither supplies concentration on small lists for an arbitrary failure sequence. The project proof chain used here is by pen and paper. There is no claim of Lean formalization or finite computational certification.
