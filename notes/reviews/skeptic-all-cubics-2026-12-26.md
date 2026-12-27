# Math Skeptic audit of the cubic criterion without field restrictions

**Target** [Removing the field restriction in the cubic criterion for Erdős #461](../all-cubics.md), 275 lines, SHA-256 prefix `cbb9f708d9bb43d2`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 29 groups, all confirmed in the installed version. No outstanding label changes, restatements, clarifications or strengthening candidates.

## Summary

The addendum theorem, selected-interval corollary, lattice consequence and corollary for primes up to √T are **PROVEN** by pen and paper. The unrestricted lower bound remains **CONJECTURED**. The main checks were a uniform lower bound on the reciprocal weight of primes admitting a root, the sum of all exceptional sets over the growing family of cubics, and the interaction of the longer summation interval with periodic differencing.

## Claim ledger

Each row gives the common stated and supported label. Rows 2–29 are written mathematical arguments. A1–A8 in the paper repeat these claims and A5L records possible formalization work.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 5–13, 261, 275 | Uniform linear bound for arbitrary offsets | CONJECTURED | OK |
| 2 | 15–19 | Removal of the fixed-field restriction, including dependence of constants | PROVEN | OK |
| 3 | 23–33 | Quadratic character, sign of Frobenius and one-sided root inequality | PROVEN | OK |
| 4 | 35–48 | Square discriminant, cubic resolvent and its integrality | PROVEN | OK |
| 5 | 50–58 | Eisenstein prime types, Gauss and Jacobi sums | PROVEN | OK |
| 6 | 60–65 | Extraction of Gauss sums and bound for the modulus | PROVEN | OK |
| 7 | 67–73 | Character of exact order three, reduction and root formula (B) | PROVEN | OK |
| 8 | 77–89 | Analytic continuation on the needed disk and zero count | PROVEN | OK |
| 9 | 91–96 | Logarithmic derivative and one-sided estimate | PROVEN | OK |
| 10 | 98–103 | Two-sided estimate in (C) for order three | PROVEN | OK |
| 11 | 23–26, 107–112 | Extraction of the uniform interval in (A) | PROVEN | OK |
| 12 | 118–129 | Uniform prime products, parameter choices and height after the affine change | PROVEN | OK |
| 13 | 131–136 | Growth of the transformed coordinates, norms and independent forms | PROVEN | OK |
| 14 | 140–148 | Single congruence, index and aggregate discrepancy | PROVEN | OK |
| 15 | 150–152 | Paired congruences, exceptional kernel lines and line replacements | PROVEN | OK |
| 16 | 140–156 | Moment estimates (D) and unweighted variance (E) | PROVEN | OK |
| 17 | 160–169 | Small form values, prime divisibility, common divisors and square extraction | PROVEN | OK |
| 18 | 170–181 | Uniform prime-power roots and planar summation in (F) | PROVEN | OK |
| 19 | 183–192 | Union over polynomials, surviving prime mass and exact factors | PROVEN | OK |
| 20 | 196–203 | Tuple properties, numerator, Fourier tail and variation | PROVEN | OK |
| 21 | 205–212 | Period splitting, reciprocal phases and excluded primes | PROVEN | OK |
| 22 | 212–218 | Completion with the enlarged interval | PROVEN | OK |
| 23 | 220–228 | Successive differences, summation over all data and both weighted counts | PROVEN | OK |
| 24 | 232 | Truncation, small smooth parts, singleton radicals and Corollary B | PROVEN | OK |
| 25 | 236–245 | Selection of intervals and low-height irreducible factors | PROVEN | OK |
| 26 | 247 | Quadratic and linear estimates before the final row bound | PROVEN | OK |
| 27 | 249 | The logarithmic contradiction for the remaining degrees | PROVEN | OK |
| 28 | 251–255 | Uniform exponent for short vectors over all such sequences | PROVEN | OK |
| 29 | 257–259 | Distinct large radicals for arbitrary polynomials of degree at most three at primes up to √T | PROVEN | OK |
## Adversarial-negative pass

### Root counts and characters

**3.** For nonsquare discriminant the signed squarefree part $d$ is different from 1. Quadratic reciprocity expresses the symbol at odd primes as a character on units modulo $4|d|$. At an odd prime dividing $d$ one can vary just its Legendre factor while fixing the residue modulo 8 and the other odd components. For $d=-1,2,-2$ the supplementary laws already give nontrivial characters. For $\ell\nmid 2\Delta$ a Vandermonde product $V$ of the roots satisfies $V^2=\Delta$ and $V^\ell/V$ is the sign of the permutation. Hence a value $-1$ forces a transposition, which fixes one root. This branch needs only the lower estimate for the logarithmic derivative.

**4–5.** A nonreal conjugate pair in a separable cubic gives negative discriminant, so the square case has three real roots. Multiplying the three displayed expressions for $3x_j$ gives $U^3+\overline U^3=-27v$. Expansion of $U\overline U$ gives $m=-3u>0$. Then $(U^3-\overline U^3)^2=-27\Delta$, and $\sqrt\Delta$ has the parity of $v$. Thus $U^3$ is an Eisenstein integer of norm $m^3$. The norm on the two basis coefficients is $a^2-ab+b^2$, at most $3/4$ on the rounding square. This gives the Euclidean algorithm. Factoring $X^2+X+1$ over the residue fields gives the asserted inert, split and ramified cases.

For the Gauss sum the ratio calculation yields $(l-1)-\sum_{r\ne0,1}\psi_l(r)=l$. In the square of the Gauss sum, total argument zero contributes $\psi_l(-1)\sum_x\psi_l(x)^2=0$. A nonzero total $y$ contributes $\psi_l(y)^2J_l\zeta_l^y$. Since $\psi_l(-1)=1$, the sum is $J_l\overline{g_l}$. Multiplying by $g_l$ gives $g_l^3=lJ_l$ and $J_l\overline{J_l}=l$. The two conjugate prime factors are distinct because the quadratic splits with distinct roots.

**6–7.** The norm valuations of primes above 3 and inert primes are one and two respectively, both coprime to three. At a split prime the two exponents add to a multiple of three. Residues $(2,1)$ are supplied by $lJ_l$, and conjugating the character supplies $(1,2)$. After removing these factors the residual exponents are multiples of three. The unit contributes a sign and a ninth root of unity after taking a cube root. Every split prime used divides $m$, so $q=9\prod l$ divides $9m$. The sign choice $r=\pm b\equiv1\bmod 3$ is well-defined modulo $q$ and respects multiplication. For $r=1+3c$ the map to $c\bmod3$ is additive on products. If a split factor occurs, vary its component by the Chinese remainder theorem while fixing all others. Otherwise $3\mid j$ would put $U$ in $\mathbb Z[\omega]$ and make $x_0$ rational. In this case $r=4$ tests the nontrivial component modulo 9. These checks give exact order three.

Reduction of $3x_i$ is defined in the cyclotomic ring, and division by 3 is legitimate outside the bad primes. Each expression is invariant under complex conjugation, so replacing $\ell$ by the sign-adjusted $r$ in the substitution on roots of unity gives the same reduced images. The substitution fixes $\omega$ and $C$. Changing the summation variable in $g_l$ gives the multiplier $\psi_l(r)^{-1}$, and the ninth root contributes $\omega^{j(r-1)/3}$. The conjugate term has inverse multiplier. A multiplier $\omega^a$ sends the index $i$ to $i-a$ modulo three. The reduced roots are distinct, so precisely the identity substitution on the three indices contributes three roots in $\mathbb F_\ell$. This proves the sign and normalization of (B).

### Uniform estimates near one

**8–9.** The absolute value of every partial character sum is at most $q$ by periodicity and cancellation over a full period. Partial summation gives a holomorphic function on the right half-plane and a bound $O(q)$ on the disk in the proof. At its center the Euler product gives a lower bound $\prod_l(1+l^{-2})^{-1}>0$. For each zero removed, the multiplier in line 87 has modulus one on the outer circle, no numerator zero there or inside, and absolute value at least $7/6$ at the center. Repeating with multiplicity and applying the maximum modulus principle bounds the zero count. For $h=\log(g/g(0))$, $\operatorname{Re}h\le A$ ensures $|h/(2A-h)|\le1$. Schwarz's lemma on the radius-$3/2$ disk bounds the quotient by $5/6$ for $|z|\le5/4$. Cauchy's estimate on the smaller disk and the bounded numerator derivatives of the multipliers give the stated error. Every zero has real part at most one by the Euler product, giving the sign of each zero term.

**10.** For a character of order three the prime-power coefficients $1+2\operatorname{Re}(\chi(l)^k)$ are 0, 1 or 3. Thus the logarithmic derivative of the product in the proof is nonpositive on the real axis above one. Subtracting $\int_1^\infty x^{-s}\,dx$ term by term from the zeta series gives a holomorphic remainder near one by local uniform convergence. At $t_0=c/\log(2q)$ the zero sum is at most $1/(2t_0)+O(\log(2q))$, hence at most $0.6/t_0$ for small absolute $c$. A zero within $t_0/10$ of one would be included in the disk and contribute at least $t_0/(1.1t_0)^2$, which is too large. For every included zero and $0<t\le t_0$ the distance to $1+t$ is at least $t_0/10$ and the distance to $1+t_0$ is at most eleven times as large. The real numerator does not increase as $t$ decreases. The factor 121 therefore bounds the ratio of the terms and proves (C). No exclusion of a possible near-real zero is needed for the quadratic character.

**11.** At $1+t$ the sum over primes weighted by the character and $\log\ell/\ell^{1+t}$ has real part $-\operatorname{Re}(L'/L)+O(1)$. The quadratic branch thus gives the lower bound $1/(2t)+\operatorname{Re}(L'/L)/2+O(1)$ before the bad-prime loss. The cubic branch gives $1/t-2\operatorname{Re}(L'/L)+O(1)$. In both cases the product of bad primes is at most a fixed power of $2H$, and $q\ll H^3$. Choosing $A_0$ large first bounds the tail by partial summation. Then $\xi$ can shrink to control the lower range. Finally $b_0$ can shrink to ensure both the domain of (C) and the error bound. The three losses of $1/(16t)$ leave at least $5/(16t)$, and $\log\ell\le0.01\log R$ on the retained interval. This is the claimed absolute lower bound.

### Simultaneous lattice selection

**12–13.** I checked the transfers against the [base proof](../cubic-criterion.md) and its [audit](skeptic-cubic-criterion-2026-12-26.md). In (4) each chosen interval has mass bounded below using the absolute partition. The upper bound is three times the prime reciprocal sum. Repeated slots cost $o(1)$ uniformly by the lower prime cutoff and the absolute bound on the number of slots. Since $R\ge T^{d_0/3}$, the exponent of $S$ relative to $R$ is at most $3\tau_0/d_0$. This gives $S\le R^{b_0}$, $S^{1000}<R^\xi$ and $S<R^{10^{-7}}$. The coefficients of the depressed polynomial are $O(T^{3\eta})$ with $3\eta=0.03\tau_0$, so (A) applies.

The coordinate formulas cost $O(RS^2)$ before the slack in $RS^3$. Root size at most $1+S$ bounds the original norm by $O(R^3S^6)$ and the transformed norm by $O(R^3S^{15})$. The binary form costs $O(R^3S^{10})$. The displayed powers absorb all constants because $S$ tends to infinity. Two distinct primes above $U$ cannot divide a nonzero original norm. The only proportionality exceptions from (1) divide $k^3F(-1/k)=-1-uk^2+vk^3$, a nonzero integer smaller in absolute value than any prime used in $D$.

**14–16.** For one congruence the first coefficient $k$ is invertible modulo $D$. A nonzero image under the map to $(s_k,t_k)$ has length at least $D^{1/3}/S$ by divisibility and the coefficient bound. The operator norm costs at most $S^3$ on the orthogonal projection away from the kernel. In (6) the first spacing is at least one and the other two are $\gg D^{1/3}/S^4$. There are $O(R^{1.12})$ choices of modulus and root. Summing the discrepancies therefore costs $O(R^{2.76}S^4)$ using $2+1.12-1.08/3=2.76$.

For two congruences, every shared prime contributes index $\ell^2$. A direct primitive vector for the first kernel is $(1+k^2u,-k,k^2)$. The other map sends it to $(k'-k)(1,-k)$ and its other form value is $(k'-k)^3(1+uk^2-vk^3)$, nonzero and coprime to $E$. A vector on that line must therefore have scalar divisible by $E$, impossible at shortest length $O(R^{2.24/3})$. Exchanging the indices treats the other line. Off the lines the two nonzero form values have boundedly many eligible divisors and roots. The dyadic error sum in the base proof is thus uniform. The line losses are at most $O(R^{2.12}+R^{2.24})$ including the origin. These errors and $R^{2.76}S^4$ fit (D). Centering cancels the off-diagonal main terms and each diagonal costs $O(R^3)$. Division by $M^2\omega_0^2$ gives (E) since $M\asymp S$.

**17–19.** Small $W$ costs $O(R^{3-\epsilon_0/3}S^6)$ by a short interval for $s$ and two free coordinates. For $p\mid W\ne0$, each $s,t$ has boundedly many possible primes and at most three $r$ per prime by monicity and $RS^3=o(U)$. The large-gcd sum costs $O(R^{2-\epsilon_0/12}S^6)$ pairs. For smaller gcd the base proof's $g^4$ bound and $\lfloor a/2\rfloor\ge a/3$ for $a\ge2$ give the stated square divisor. The upper bound for $b_1$ uses $|W|\le R^3S^{11}$. At a bad prime, the derivative bound from the resultant and the difference quotient for roots agreeing modulo $\ell^{a_0+1}$ allow at most $\ell^{2a_0+1}$ classes. Their product over bad primes is at most $|\Delta|^3$, within $S^{15}$. The remaining $3^{\omega(b_1)}$ bound is uniform since $b_1\le R^2$.

Before counting roots, the area, boundary and constant terms in the planar estimate sum respectively to
$$
 O(R^{2-2\epsilon_0/9}S^6),\quad
 O(R^{3/2}S^6\log R),\quad
 O(R^{3/2+\epsilon_0/12}S^6).
$$
Here the boundary sum uses $\sum_{b\le R^{3/2}S^6} b^{-2/3}\ll R^{1/2}S^2$. The root factor and $O(RS^3)$ choices for $r$ fit (F). There are $O(T^{4\eta})$ cubics and at most $S$ injective transforms per cubic. Relative to $U$, the three losses in the union bound are
$$
 S^{-0.96},\qquad S^{0.04}R^{-0.2},\qquad
 S^{51.04}R^{-1/12000+o(1)}.
$$
The last term saves a power because $51.04\cdot10^{-7}<1/12000$. Thus the reciprocal loss on all dyadic blocks tends to zero. Deleting repeated prime factors costs at most $R^{0.001}$ in $D$, giving the displayed bounds for $D_1$ and its quotient.

### Completion of the weighted count

**20–21.** The assigned polynomial may depend on the prime. After fixing it, the slots, $s,t,j$ and the box, the integer $r$ determines $p=N/j$. The chosen representations are still recorded by an indicator. Both $B$ and the admissible auxiliary primes are independent of $r$. The bound $B\le R^3S^{13}$ excludes only boundedly many such primes. Thus the reciprocal weights, Fourier main term and tail use the global counts once. On the enlarged interval the cubic expressions give $|C(r)|\le R^3S^{15}$. The bound $R^{0.001}S^{15}/T=o(1)$ and boundedly many monotonicity intervals give the same variation estimate for the smooth factor.

Both Cauchy–Schwarz and differencing use the length $R_*=RS^3$. This avoids a growing support constant at each shift. The primes of $D_1$ exceed $S^{1000}$, and the other removed prime factors exceed $T^{d_0h_*/3}>S^{20}$. In particular $j$ is coprime to every removed period and $3a$ to $D_1$. The integrality test stays in the complementary modulus even if $j$ and $B'$ share factors. At the retained primes the same reciprocal coefficient, Laurent expansion and linear-twist bound as in [§6 of the base proof](../cubic-criterion.md#a-reciprocal-at-every-retained-prime) apply. The [check of Cochrane–Pinner's Theorem 1.1](skeptic-cubic-criterion-2026-12-26.md#frequencies-and-locations) uses only the fixed bound on the number of differences.

**22–23.** The powers of primes dividing $3a$ cost at most $|3a|^2$ beyond the repeated part of $W$, including possible first powers in $W$. The additional factor from $j$ is at most $S^{20}$, within the stated $S^{25}$ allowance for their product. Completion costs at most a logarithm since $|j|B'yw\ge R^{1.879}>R_*$. In $|j|\sqrt{B'B_2}$ the exponent of $S$ is at most $20+(13+25)/2=39$ and that of $R$ is $0.961$. Even after rounding up to 40 the extra exponent satisfies
$$
 40\tau_0+(J_*+4)\sigma+6\nu<7\nu<0.039d_0/3 .
$$
The primewise constants still give a subpolynomial factor because $J_*$ is absolute for the chosen $\delta,\alpha$ and all moduli are polynomially bounded. The successive square roots therefore retain the base saving $\rho_*$. Summing over $s,t,j$ costs $O(R_*^2 S^{20})$. Together with the remaining length $R_*$ this gives $US^{29}$. Counting cubics and frequencies costs the claimed powers, with
$2\kappa+10h_*+29\tau_0+4\eta<0.132\rho_*$. This leaves room for the dyadic logarithms in both counts.

### Consequences for the rows

**2, 24.** The [row argument in the fixed-field note](../cubic-fields.md#counting-distinct-rows) and its [audit](skeptic-cubic-fields-2026-12-26.md#positions-selected-intervals-and-the-example) use the estimates here through the two counts, tuple sizes, prime lower bound and bounded number of prohibited extra slots. Truncation forces positive total excess of the normalized log radical. Its mean is $1+o(1)$, so there is positive total deficit as well. The repeated powers cost $O(1)$ in mean logarithmic weight after omitting $O(T/\log T)$ exceptional rows. This gives the small smooth parts for the full prime range.

For a common cubic, the size and nonvanishing of $G(-i)$ bound the number of contributing primes per position. For primes up to $\sqrt T$, the extra one per pair in the least-common-multiple count totals at most $T$. In either case the second moment is $O(T)$, giving linearly many rows with radical above $T^{1+\kappa}$. Repetition of either label would force the radical to divide a nonzero difference smaller than $T$. If the second moment is assumed directly, its constant enters the last row bound. Convergence of normalized log smooth part to one in probability precludes a subsequence with positive reciprocal mass at subpower heights by the small-parts conclusion.

**25–27.** [Rough divisors, Theorem 4](../rough-divisors.md#7-selection-of-shorter-intervals) provides both limits on the selected intervals, as checked in the fixed-field audit. For $\delta\ge1$ the range is empty. Otherwise the content of a nonzero polynomial of subpower height is eventually smaller than every prime in the range. Constants make no contribution. A primitive irreducible factor has leading coefficient bounded by $H(T)$ and its roots have modulus at most $1+H(T)$. Expanding the product over its at most three roots gives the stated subpower height. One degree has positive mass on a subsequence. Degree three is already covered.

I checked [Quadratic congruences, §§1–5](../quadratic-criteria.md) and its [audit](skeptic-quadratic-criteria-2026-12-26.md). The initial exponent deletion costs less than the retained mass. The two counts up to truncation use $U\gg T^d$ and the bound $T^{1-d}$ at the upper end. The quadratic calculation fixes each polynomial for a box estimate and sums over the allowed coefficient triples. The cutoff at $\sqrt T$ enters later, in the second moment. For a linear assignment $bn-a$ the fraction is reduced and both coefficients are of subpower size. In (20) the slot primes exceed $T^{dh/3}$ and have a fixed positive reciprocal lower bound. [Lopez, §1, first theorem](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex#L62-L72) applies with $K=2$ and $b\le\sqrt T$, contradicting $f/T\to0$. I checked the manuscript in that range, including the case of few unaligned primes, also discussed in the quadratic audit. This input is confined to (20) in this argument.

Outside (20), restricting the $v$ slots still leaves positive reciprocal mass. The extra slot remains unrestricted by this test and the completion estimate uses $bvw\le T^{\eta+4\nu}$ and $U\gg T^d$. Thus in both degrees the truncated rows retain linearly many incidences with $R_T(n+i)\ge T^{1+\kappa}$. The excess inequality $X_i-1\ge\kappa X_i/(1+\kappa)$ includes equality at $1+\kappa$. The repeated-power estimate then gives a contradiction to the other limit.

**28.** A nonzero vector of maximum norm at most $T^\eta$ is precisely the coefficient vector of an allowed nonzero polynomial vanishing modulo $p$. If no common exponent works at fixed $\alpha,\delta$, the violating sequences for $\eta=1/k$ give one violating interval apiece satisfying both displayed error bounds. The lengths can increase strictly because $f\ge1$. The resulting diagonal sequence satisfies both limits, and $H(T_k)=T_k^{1/k}$ extended by one elsewhere has $\log H(T)/\log T\to0$. The exponent is independent of the sequence, with the starting threshold still allowed to vary.

**29.** Take both input exponents at mass $\alpha/2$. Choosing $\eta<\delta$ excludes the content, and taking it below one fifth of both exponents absorbs the constant in the fourth-power height bound. Cubic factors of mass at least $\alpha/2$ give the singleton conclusion of the addendum. Otherwise degrees one and two jointly meet the mass threshold of [Quadratic congruences, Corollary 2](../quadratic-criteria.md). In either branch a common smaller $c>0$ gives at least $cT$ distinct radicals each at least $cT$. Each radical can be recovered from the smooth part.

## Adversarial-positive pass

I checked the #461 proof records, the quadratic and cubic arguments, and the available Lean sources for a stronger result or an unnecessary restriction. The fixed-field dependence in the two preceding cubic papers is removed here by (A) and the growing number of transformations. The uniform height restriction remains in the comparison of $S$ with $R^\xi$ and in the two sums over polynomials. The small smooth parts require no row moment. The interval selection consequence for arbitrary degrees up to three explicitly retains both limits because the rational branch uses $f/T\to0$. The exponent in the lattice statement is uniform in the sequence.

The cutoff corollary states the common conclusion of its two inputs. For example, $n=0$ and $G_p(X)=X$ satisfy its congruences for every prime in the range, while every radical is at most $T$. Thus the strictly larger threshold from the irreducible cubic theorem cannot be required in this generality. The root estimate (A) alone also holds for reducible monic cubics by their integer root and the prime reciprocal estimate. This elementary observation does not remove the nonvanishing requirements on the norm and binary form in §2.

## Reconciliation

The installed labels match both passes. There is no unsupported hedge, unresolved change in scope, reliance on finite experimentation or Lean dependency. No base commit was supplied for a historical label comparison.
