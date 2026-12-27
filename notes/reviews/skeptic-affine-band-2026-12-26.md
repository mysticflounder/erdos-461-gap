# Math Skeptic audit of arbitrary assignments to rational lines in Erdős #461

**Target** [Arbitrary assignments to rational lines above the square root](../affine-band.md), 264 lines, SHA-256 prefix `92f08062e964143b`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 18 groups, all confirmed in the final text.

## Summary

Theorems 1 and 2 and Corollary 3 are **PROVEN** by pen and paper for $1/2<\beta<17/33$. The collision estimate requires no condition on the start. The positive lower bound also needs agreement with the start and a positive reciprocal mass of the indicated primes. Corollary 3 assumes a vanishing fraction of labels and allows arbitrary representatives in $[0,T]$. The unrestricted linear lower bound remains **CONJECTURED**.

## Claim ledger

Line numbers refer to the target. All PROVEN entries are pen-and-paper results.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 5–13, 258, 262 | Unrestricted linear lower bound | CONJECTURED | OK |
| 2 | 13, 17–34 | Comparison with the earlier range, reduction of centers and line example | PROVEN | OK |
| 3 | 71–86 | Trilinear bound (4) and coefficient freedom | PROVEN | OK |
| 4 | 90–92 | Reciprocal mass, first moment and common centers | PROVEN | OK |
| 5 | 94–103 | Uniqueness and congruence for distinct centers | PROVEN | OK |
| 6 | 105–115 | Collision majorant and zero frequency | PROVEN | OK |
| 7 | 119–133 | Reciprocity and residue classes | PROVEN | OK |
| 8 | 135–146 | Integral separation for signed and unordered parameters | PROVEN | OK |
| 9 | 148–165 | Application of (4), norms and size losses in (7) | PROVEN | OK |
| 10 | 36–46, 167–173, 262 | Exponent margin, both inequalities in (2) and range | PROVEN | OK |
| 11 | 48–53, 177–193 | Construction of new representatives and polynomial heights | PROVEN | OK |
| 12 | 195–201 | Progression count, large radicals and Theorem 2 for centers | PROVEN | OK |
| 13 | 53, 203–211 | Real lines and quadratic graphs | PROVEN | OK |
| 14 | 215–217 | Repeated capture of primes passing the tests | PROVEN | OK |
| 15 | 221–223 | Algebraic factors, cuts and derivative estimate | PROVEN | OK |
| 16 | 225–231 | Short interpolation and global polynomial graph | PROVEN | OK |
| 17 | 233–241 | Total discarded mass and number of retained graphs | PROVEN | OK |
| 18 | 55–69, 243 | Inverse sum, weighted conclusion and one-coordinate lists | PROVEN | OK |

## Adversarial-negative pass

### Published trilinear estimate

I checked Bettin and Chandee, *Trilinear forms with Kloosterman fractions*, in the [journal article, §1, Theorem 1, (1.2)](https://www.sciencedirect.com/science/article/pii/S0001870815304965) and separately in the [preprint, page 2](https://arxiv.org/pdf/1502.00769#page=2). Both define the trilinear sum with arbitrary coefficients on the indicated dyadic ranges and the condition $(m,n)=1$. The journal theorem specifies a nonzero integer multiplier. The multiplier may share factors with the modulus. Both estimates give the exponents and the square-root factor in (4).

Here the multiplier is the nonzero integer $\Delta=df-eb$ because the two reduced centers are distinct. The integers $de p$ and $q$ are coprime since $q>d,e$ and $p\ne q$. The latter condition is automatic even for two different centers in one block, since the assignments are disjoint. Thus no extra restriction coupling the two coefficient sequences is required. In particular the proof never needs to invert $\Delta$ or $m_p$.

### Collision count and frequency separation

For large $T$ every occupied dyadic block has composite left endpoint $P>\sqrt T/2$. The binomial coefficient estimate gives reciprocal mass $O(1/\log T)$ per block. This bounds the total mass, and hence the first moment including rounding errors. Reducing the centers preserves each congruence since $d<p$. At a fixed $i$ three distinct primes counted by $H_0$ with a common center would have product greater than $T^{3/2}$ dividing the same nonzero integer $di-b$ of magnitude at most $2T^{1+\rho}$. A count of at most two per center bounds its square by twice that count. This also handles a common center used in several blocks. Finitely many small $T$ can be absorbed into the constant.

For different centers, two common hits of $p,q$ would differ by a nonzero multiple of $pq>T$. At the possible hit, multiplying $e i\equiv f\bmod q$ by $d$ gives
$$
 de p j\equiv df-eb-e p m_p\pmod q .
$$
This verifies the sign and inverses in (5). Since both the hit and the representative are in $[0,T]$, $|j|\le T/P$. If $J>1$, each exponent in the majorizing sum has a representative of magnitude at most $JK/q\le1/16$. If $J=1$ the sum has modulus one. The square therefore bounds the collision indicator with the stated prefactor. Its constant coefficient is $4/J$. Since $B>1/4$ and $J\asymp B$, this is $O(T/(pq))$ up to the dyadic endpoint constants. Summing over actual assignments gives $O(T)$ with no multiplicity factor for the centers.

The coefficient at a positive frequency $j<J$ counts $J-j$ pairs of indices. Negative frequencies contribute the complex conjugates. The identity
$$
 \frac{\overline d}{q}+\frac{\overline q}{d}\equiv\frac1{dq}\pmod1
$$
follows by reducing the numerator modulo $d$ and $q$ separately. This gives the positive sign in the character modulo $d$ and the negative sign in the residual continuous phase. For $d=1$ the former factor is one. Splitting by $m_p\bmod d$ and $q\bmod d$ fixes its coefficient of $j$ and costs at most $d^2$ pairs of classes.

The signed indicator integrates from zero to $m_p$ even for negative $m_p$. Both axis values of the phase are one, so the two integrations recover exactly the phase minus one. Its mixed derivative has magnitude at most
$$
 \frac{2\pi}{dQ}+\frac{4\pi^2 XJ}{d^2Q^2}.
$$
The rectangle has area $2XJ$ and $XJ/(dQ)\ll T^\rho$. Taking a supremum over $q$ before integration therefore costs $O(T^{2\rho})$. At fixed integration variables each extra weight belongs to a single coefficient sequence, so the trilinear estimate applies pointwise under the integral.

### Powers and summation

With $M=2deP$ and $N=2Q$ every selected argument is in the required dyadic support. The first sequence has at most $O(P)$ nonzero entries because $p\mapsto de p$ is injective. The second has $O(Q)$ entries and the last has $O(A)$ entries of magnitude at most $1/J$. Also
$$
 \frac{|\Delta|A}{MN}
 \ll \bigl(|b|/d+|f|/e\bigr)J/(PQ)\ll T^\rho,\qquad
 AMN\ll T^{4\beta-1+2\rho}\ll T^2.
$$
Thus the square root and the $\xi=\rho$ factor together cost $O(T^{5\rho/2})$. Replacing $MN,M+N$ by constant multiples of $PQ,P+Q$ costs at most $O(T^{2\rho})$ in either power product. Including classes and integration costs at most $O(T^{(4+5/2+2)\rho})$, inside the allowance $T^{10\rho}$.

The norm factors add $1/2$ to the exponents on $PQ$ and $A$. In the second term the further $1/8$ on $A$ gives $A/J$. In the first, $A^{17/20}/J\ll (PQ/T)^{-3/20}$. The two exponents after substituting the block bounds are $3/20+33\beta/20$ and $15\beta/8$. The first leaves a margin $(33/20)(17/33-\beta)\ge165\rho$, the second a margin greater than $1-15(17/33)/8>13\rho$. The loss of $12\rho$ including both center counts leaves room for all three logarithmic summations. Finally each prime can contribute to $H-H_0$ at only one integer center. Summing this loss and applying Cauchy–Schwarz to $H_0$ proves the second estimate in (2).

### From centers and lines to progressions

The [selected progression theorem](../selected-progressions.md) requires $\lambda<\delta/4$, a step $w$ and an ordinate denominator $b'$ with $b'w^D\le\sqrt T$, and a polynomial numerator of degree at most $D$ and height at most $T^K$. Here $(\delta,\lambda,D,K)=(1/4,1/32,2,3)$ satisfies the parameter requirements, and the entire prime range is in $(T^{1/4},T^{3/4}]$. Its [independent audit](skeptic-selected-progressions-2026-12-26.md) covers the large radical conclusion (2) used here.

Every relevant prime is in a unit class modulo $d$. Thus the same $a$ solves $b+ap\equiv0\bmod d$ throughout that class, including $a=0$ for $d=1$. For $p=u+dk$, the derivatives of $g$ are $b/p^2$ and $-2bd/p^3$. Taylor error on the piece is $O(T^{-1/2+2\sigma}R^2)=o(1)$. Rounding the two coefficients costs at most $(1+|k-1|)/2\le R/2$, so adding $2R$ places $J_1-g$ in $[R,3R]$. The new ordinate is integral by the class condition, agrees with the old one modulo $p$, and is at most $3RT^\beta<T$. Changing the representative preserves both the start condition and the hit count $H$.

In the basis $1,k$ the slope of $J_1$ is $O(1+T^{1+\sigma}/P^2)$ and the constant is $O(T^{1+\sigma}/P+R)$. Multiplying by $d(u+dk)$, then adding $b+a(u+dk)$, gives degree at most two and coefficients bounded by $T^3$ eventually. The step and denominator both equal $d$, giving $d^3\le\sqrt T$. Counting the final partial piece in each class adds at most $d$ to the $O(P/R)$ pieces per center. Since $d\le T^\sigma\ll P/R$ and $\sigma\le\epsilon_0/2$, summing over centers meets the required bound $P T^{-\lambda+\epsilon_0}$.

Failure of a positive uniform constant for fixed $\alpha,\beta$ would give a sequence with $f/T\to0$ and the stipulated mass. Then $E=\{i:R_i>T\}$ has $|E|\le f$ by uniqueness of each label exceeding the window length. The selected progression theorem gives at least $c_0T/p$ hits of the smaller set $\{i:R_i>T^{1+\kappa}\}$ for every prime outside a set of reciprocal mass $o(1)$. The lower bound $c_0(\alpha-o(1))T$ for the incidence sum on $E$ contradicts (2) since $|E|=o(T)$ and $\beta<1$.

For the graph alternative, each sparse graph costs at most $T^{-2\omega}$ in reciprocal mass per block. This includes vertical lines for large $T$. On each dense graph the sum of consecutive two-step spans is at most $2P$, so some triple has span $O(P/m)$. Its nonzero integer Vandermonde determinant gives the common denominator bound $O((P/m)^3)$. Separately, the first, middle and last abscissas have gaps at least $m/3$ for large $m$. Lagrange interpolation at zero then costs $O((P/m)^2)$ times the height bound $T$. These two triples describe the same polynomial of degree at most two. Consequently $d\ll T^{6\omega}$ and $|dG(0)|\ll T^{1+10\omega}$. Both fit (1) since $\sigma=20\omega$. The polynomial $dG(x)-dG(0)$ has integral coefficients and zero constant term, giving the required congruence at every assigned prime. The mass remaining is at least $\alpha/2$ eventually.

### Inverse sieve and rigidity

[Section 1 of the inverse sieve](../inverse-sieve.md#1-sampling-and-interpolation) applies to any nonempty remainder of the qualifying set in a group. It needs the coordinates in $[0,T]$ and the stated threshold and weights. The sampled polynomial has degree $O(Q_C/L)$ because the matched logarithmic weight is at least $\tau_C Q_C/2$ and the logarithmic height bound is at most $(54/1000)\tau_C Q_C$. Each round captures at least half. The fractional count left after the rounds is at most $L^{-3}$, and within each group conversion to reciprocal mass costs at most a factor of two. Empty lists create no qualifying primes.

For a real irreducible factor depending on both variables, $G_y$ is nonzero and has smaller degree. The boundary product is nonzero as a polynomial in $x$ since a horizontal line factor is excluded. The implicit differentiation recurrence in [§4 of the inverse sieve](../inverse-sieve.md#4-arbitrary-representatives) increases numerator degree by at most $2h$ per step. The determinant argument in its Lemma 3 thus gives $O(h^2)$ cuts, skipping the fourth derivative numerator if divisible by $G$. On each remaining interval simple roots continue in order by local uniqueness and compactness of $[0,T]$. Each fourth derivative either vanishes identically or has constant nonzero sign. The third derivative is monotone. On one side of a point farther than $U$ from the cuts it retains sign and magnitude at least its value in absolute terms. The integral formula for the third difference with step $U/3$ then bounds that magnitude by $8T/(U/3)^3$. A zero third derivative at the tested point already meets the bound.

Each short block has length $V<U$, so surviving points cannot straddle a cut. The span of any three interpolation nodes and one other surviving point stays beyond the margin. The denominator is at most $V^3$ and the remainder is bounded by a constant times $(T/U^3)V^3$. The cleared error is an integer of size $O(T^{1+6/100-6/5})=O(T^{-7/50})$. Thus it vanishes eventually. More than $2h$ points on a branch in one block force $G(x,g(x))=0$ identically by degree. The monic linear divisor $y-g(x)$ then accounts for the whole irreducible factor, giving one graph across the dyadic block.

A nongraph factor has at most $2h$ survivors on each of at most $h$ branches per short block. Cut neighborhoods cost $O(h^2 U)$ since the abscissas are distinct integers. Univariate factors either give horizontal lines or cost at most $h$ abscissas. Summing $h^2$ costs at most the square of the polynomial degree. Dividing by $P>\sqrt T/2$ converts the cut loss to $O(T^{-1/10})$ and the short-block loss to $O(T^{-1/100})$ before degree and group factors. The exponent cost $b+2a\le2\omega$ leaves both sums vanishing. Counting graphs by total degree gives $O(T^{a+b}\log L/L)\le T^\omega$ even at equality in $a+b\le\omega$.

A positive surviving mass on a subsequence would now contradict Theorem 2. For the weighted assertion $M_C=0$ forces $W_p=0$, and otherwise the nonqualifying primes have $W_p<\tau_C$. Uniform smallness of $\tau_C$, bounded reciprocal mass and $W_p\le\log4$ yield the claim. Since $q<p$, each scalar list entry gives exactly one ordinate for each of the $q-1$ nonzero first coordinates, with no overlap for distinct entries.

## Adversarial-positive pass

I checked the same inventory against the project proofs for missing hypotheses, stronger consequences and unused restrictions. The final text incorporates the following conclusions.

* **Lines 13 and 36–46.** The [piecewise line theorem](../piecewise-lines.md#1-statement) permits approximate agreement on intervals and handles a different prime range with a fixed separation from the square root. Here exact congruences allow arbitrary assignments, including interleaved subsets. Theorem 1 correctly omits any relation with $n$. A single integer center can attract every assigned prime, which explains the separate loss when returning from $H_0$ to $H$.
* **Lines 34, 53 and 205–211.** The line example now explicitly requires integral $a$. The two interpolation arguments prove the result for real polynomial graphs of degree at most two, including mixtures with vertical lines. The revised statement records that full alternative.
* **Lines 55–69 and 215–243.** Under $f/T\to0$ the [earlier inverse sieve](../inverse-sieve.md) bounds the reciprocal sum of all qualifying primes through $\sqrt T$ in its range. Its conclusion for all qualifying primes in the full range imposes a further logarithmic convergence hypothesis. The graph argument here removes that extra premise in the stated band. The proof gives no lower bound on the weight captured by arbitrary lists.

The margin in (7) comes from a strict inequality in $\beta$. At $\beta=17/33$ the first term already has exponent one before the losses. The audited argument supplies no endpoint assertion. The final changes to the statement, labels and matrix leave the collision and rigidity proofs unchanged. All paper obligations in lines 249–256 are confirmed. The Lean formalization in line 257 and the unrestricted question remain open.
