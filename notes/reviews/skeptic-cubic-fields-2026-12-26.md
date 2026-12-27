# Math Skeptic audit of varying cubic congruences in fixed number fields

**Target** [Varying cubic congruences in fixed number fields for Erdős #461](../cubic-fields.md), 149 lines, SHA-256 prefix `d32e972b8dcff760`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 20 groups, all confirmed in the installed version. No outstanding label changes, restatements, clarifications or strengthening candidates.

## Summary

Theorem A, its scope extensions, Corollary B and the example are **PROVEN** by pen and paper. The uniform bound for arbitrary offsets remains **CONJECTURED**. The proof gives a positive fraction of small smooth parts for prime-dependent cubics across the full prime range under the stated field, height and mass assumptions. For linearly many singleton radicals it also controls how many of the selected primes divide each row.

## Claim ledger

The stated and supported labels agree on each row. Rows 2–20 are pen-and-paper results. The paper repeats these claims in F1–F8. F2L records potential formalization work.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 5–13, 149 | Uniform lower bound for arbitrary intervals | CONJECTURED | OK |
| 2 | 15–24 | Theorem A and its two distinct conclusions on positions | PROVEN | OK |
| 3 | 28–33 | Field selection, fixed generator and choice of parameters | PROVEN | OK |
| 4 | 34–39 | Trace matrix, integer structure and conjugate bounds | PROVEN | OK |
| 5 | 36–39 | Trace coordinates, nonrationality and height bound (16) | PROVEN | OK |
| 6 | 41–45 | Embedding product, discriminant and the selected prime-field root | PROVEN | OK |
| 7 | 49 | Uniform transfer of the sieve and lattice exceptional sets | PROVEN | OK |
| 8 | 51–60 | Eliminating the square of the root, numerator congruence and tuple exclusions | PROVEN | OK |
| 9 | 62 | Separation of assignments, variation and coprimality of the removed periods | PROVEN | OK |
| 10 | 64–72 | Exceptional norm, local factorization and nonzero reciprocal coefficient | PROVEN | OK |
| 11 | 74–79 | Complementary factors and the modulus losses | PROVEN | OK |
| 12 | 79–84 | Completion, frequency and coordinate summation | PROVEN | OK |
| 13 | 88–96 | Large-incidence bound (17), mean log radical and a positive deficit | PROVEN | OK |
| 14 | 98–103 | Repeated prime powers and the conclusion on small smooth parts | PROVEN | OK |
| 15 | 88–90, 105 | Incidence truncation and common polynomial | PROVEN | OK |
| 16 | 105–112 | Second moment, multiplicity, singleton conclusions and extensions | PROVEN | OK |
| 17 | 114–116 | Corollary B, including its application to selected intervals | PROVEN | OK |
| 18 | 120–124 | Translated cubics, field list and reciprocal mass | PROVEN | OK |
| 19 | 126–131 | Uniform estimate for any one bounded-degree polynomial | PROVEN | OK |
| 20 | 133 | Prime-dependent lower-degree exclusions | PROVEN | OK |
## Adversarial-negative pass

### Fixed coordinates and a prime-field root

**3–5.** Assign each prime once. For a list of length $k$ one field receives reciprocal mass at least $\alpha/k$. Taking the smallest admissible height exponent and conclusion constants and the largest starting threshold works over this finite list. A nonrational element generates its cubic field because its degree divides three. The change of variable in §1 of the [fixed-cubic proof](../cubic-criterion.md#1-the-cubic-norm-and-a-linear-congruence) yields an integral generator with monic depressed cubic. All sieve parameters and the number of transformations are fixed before choosing any varying polynomial. In particular the lower bound for the root mass in §3 involves only this fixed form.

The trace matrix factors as a Vandermonde matrix times its transpose and is nonsingular by separability. Writing
$G_p(X)=qX^3+bX^2+cX+d$ gives the monic equation
$X^3+bX^2+qcX+q^2d=0$
for $q\beta$. The nine products of powers of the two integral generators span their ring over the integers. The ring is torsion-free and its rational span is three-dimensional, giving an integral multiplication matrix with the required trace. For any embedding,
$|q\beta|\le |q|+T^\eta\le2T^\eta$.
The traces against the first three powers of the fixed generator are therefore $O_F(T^\eta)$. Solving the trace system by its adjugate gives exactly $D=q\Delta$ and (16), with no extra factor of $q$ in the numerator. A rational $\beta$ would contradict the degree of $G_p$.

**6.** The product over embeddings is $D^3\prod_\sigma(X-\sigma\beta)$, giving $D^3G_p/q$. Symmetry in the roots of $F$ allows reduction modulo $p$ with roots counted with multiplicity. Every term of the cubic discriminant is of degree four in the coefficients. Since $4\eta<\delta$ and $D,q$ are nonzero and smaller than $p$ in absolute value for large $T$, this reduction has degree three and distinct roots. For a given root $n\bmod p$ there is exactly one corresponding $x$. The Frobenius automorphism preserves the defining equations, hence fixes $x$. This produces the required evaluation into the prime field independently for each prime.

### Transfer of the count

**7–8.** I checked §§1–7 of the [fixed-cubic proof](../cubic-criterion.md) and the [independent audit](skeptic-cubic-criterion-2026-12-26.md). The initial triple only needs a root of the fixed $F$ modulo the selected prime. Two distinct primes in one block cannot share a starting triple because the nonzero norm is $O_F(U)$. The variance and square-divisor estimates range over triples and use no assignment of $G_p$. Thus their losses are paid once over all primes in the block. This is needed before retaining the positive reciprocal mass.

With $Y=sx+tx^2=-r$, the square identity gives
$$
 s(r^2+2vst)=s(s^2-ut^2)x^2-(2ust+vt^2)sx
            =W x^2+(2ust+vt^2)r.
$$
Substituting both identities into $W(Dn-A_0-A_1x-A_2x^2)$ gives the claimed congruence with the sign of $DW$. Here $p$ divides neither $D$ nor $W$. The new denominator is $O(T^{1+\eta})$, so it forbids a bounded number of slot primes above $T^{d_0h_*/3}$. The product and reciprocal bounds, Fourier main term and tail in (10)–(12) still hold.

**9.** The four integers in (16) cost $O_F(T^{4\eta})$ choices after the main term has been separated. For fixed choices and fixed $s,t,j$, the denominator and the eligible small primes are independent of $r$. The one assignment per prime remains an indicator, since $N/j$ determines the prime. Every numerator form is $O(R^3)$ on the enlarged interval and $|W|\ge R^{3-\epsilon_0}$. Dividing also by $p(r)Qy\gg T$ leaves a bounded argument before the frequency factor. The rational functions have boundedly many monotonicity intervals, and $8h_*<\sigma$ suffices for the variation bound. Since $\eta<d_0\xi/1000$, each prime of $D_1$ exceeds $|D|$ for large $T$. The tests of integrality modulo $j$ and of invertibility of $p(r)$ retain their periods even when $D$ shares factors with $j$.

### Cancellation and exponents

**10.** The integer $E_0$ is nonzero since $A_1,A_2$ do not both vanish and $\theta$ is irrational. Its three conjugate factors each cost $O_F(T^\eta)$. At a prime retained for cancellation, $\ell\nmid D$ and $\ell\parallel W$, so $t$ is a unit. Put $\gamma=s/t$. The coefficient of $r$ in the proposed product for $A^{(2)}$ is $t^2(\gamma^3-u\gamma)=-t^2(2u\gamma+v)$, and its constant term is $2vs^2t$. Together with the leading coefficient $s$, this verifies the product including the case $s=0$ in the residue field. The constant multiple of $W$ vanishes locally. After cancellation with $N$, a zero numerator coefficient would imply $\ell\mid E_0$ by evaluation at $\gamma$. The reciprocal therefore survives with a nonzero coefficient. The same excluded residues, simple-pole argument and linear-twist estimate as in [§6](../cubic-criterion.md#a-reciprocal-at-every-retained-prime) apply. I checked the [Cochrane–Pinner theorem and its hypotheses](skeptic-cubic-criterion-2026-12-26.md#frequencies-and-locations) in the preceding review.

**11–12.** For the excluded primes dividing $DE_0$, count their full powers in $D$, then their powers of exponent at least two in $W$, then at most one further factor per prime. The additional cost is bounded by $|D|\operatorname{rad}(|DE_0|)\le |D|^2|E_0|\ll_F T^{5\eta}$. The lower bound for $B'$ persists because $|D|\ge1$. The upper bound loses $T^\eta$, so the completed sum with factor $\sqrt{B'B_2}$ loses $T^{3\eta}$. The exponent of $R$ is still $(1.921+0.001)/2=0.961$. Since $h_*<\sigma<\nu$, the sum $(J_*+4)\sigma+6\nu+3\eta$ is below $7\nu<0.039d_0/3$. This leaves the original saving after differencing. The four coordinate choices cost a factor $O_F(T^{4\eta})$ only after this estimate. Finally $2\kappa+10h_*+4\eta<11h_*<\rho_*$ absorbs the remaining logarithms. The tail still uses the original bound on the number of tuples.

### Positions, selected intervals and the example

**13–14.** On the rows with at most $L_0$ small slot primes, $I_i\le P_i L_0^{m_*}$, and every incidence forces $X_i>1+\kappa$. This gives (17) even if almost all the incidences occur on a small set of rows. On those rows,
$$
 (X_i-1)_+\ge\frac{\kappa}{1+\kappa}X_i
 \ge \frac{\kappa\delta}{1+\kappa}P_i
 \qquad (X_i>1+\kappa).
$$
The prime sum and the total $O(T)$ bound for $\sum_{p<T}\log p$ give $\mathbb E X_i=1+O(1/\log T)$ uniformly in $n$. Subtracting the two positive-part expectations forces a fixed lower bound for $\mathbb E(1-X_i)_+$. If that bound is $b>0$, taking $a=b/4$ gives at least $aT$ rows with $X_i\le1-2a$, because the deficit lies in $[0,1]$.

For each $p<T$, the first omitted power exceeds $T$ and removes at most one row. The union costs $O(T/\log T)$. For the remaining powers $p^j\le T$ the interval probability is at most $2/p^j$. The resulting finite mean for the repeated logarithmic weight and Markov's inequality remove another $O_a(T/\log T)$ rows at level $a\log T$. The survivors have $s_T(n+i)\le T^{1-a}$. Taking a common smaller $c_0$ gives the two required inequalities. This part of the argument uses no second-moment hypothesis.

**2, 15–16.** The same extension of an ordinary tuple by one eligible prime still gives a uniform truncation threshold, because the forbidden prime count stays bounded. For a common cubic, $G_p(-i)$ is nonzero by irreducibility and of absolute value at most $4T^{3+\eta}$. Every prime counted at that row divides it and exceeds $T^\delta$. For varying cubics and primes up to $\sqrt T$, diagonal and distinct-prime terms in the reciprocal least-common-multiple sum cost at most a bounded mass and its square. The extra one per ordered pair costs at most $T$. Cauchy–Schwarz on the truncated rows carrying incidences gives the linear count. A radical greater than $T^{1+\kappa}$ cannot divide the difference of two different positions, which gives both singleton conclusions.

**17.** If the reciprocal mass fails to tend to zero, one subsequence admits a fixed positive lower bound. The same fixed height exponent then covers $H(T)=T^{o(1)}$ eventually. The small smooth parts lie a fixed distance below one on the normalized logarithmic scale, contradicting convergence in probability. This uses no convergence rate.

I checked [Rough divisors, Theorem 4 and its selection proof](../rough-divisors.md#7-selection-of-shorter-intervals). For each fixed selection parameter the products of $h$ small primes give a positive limiting reciprocal mass. The moments of orders $2+1/h$ for the multiplicity and two for the normalized small-prime sum control exceptional rows by Hölder's inequality. On the other pairs $d\,s_{M_d}(v)\le s_T(dv)\le T$ and the uniform mean of the normalized small-prime sum on the quotient interval is $1/2+o(1)$. Hence the selected mean deficit and label ratio have sum at most $4\delta+o(1)$ in the notation of that proof. Its diagonal choice sends both to zero with quotient lengths tending to infinity. This supplies exactly the convergence used in Corollary B for the selected intervals.

**18–20.** The four cube choices follow from the cube-class argument in [§8](../cubic-criterion.md#8-scope-and-an-example). Integral translation preserves irreducibility and the field. The height is $O(L^3)$, eventually below any fixed positive power of $T$. The reciprocal mass on $(T^\delta,\sqrt T]$ tends to $\log(1/(2\delta))$, which suffices for the stated strict range of $\alpha$.

For a fixed pair $(D,s)$ the prime-field evaluation at $n-s$ forces divisibility of the norm of $H(\vartheta_D+s)$. A nonzero value is $O_d(T^{3K}L^{3d})$ and therefore has only boundedly many prime divisors above $T^\epsilon$, uniformly in the coefficients. Zero norm means exact divisibility by the translated irreducible cubic over the rationals. Its quadratic coefficient recovers $s$ and its constant coefficient then recovers $D$. The distinct cubics are pairwise coprime, so at most $\lfloor d/3\rfloor$ pairs give zero. For a first integer $p_0>T^\epsilon$ in the corresponding progression, its reciprocal costs at most $T^{-\epsilon}$ and the sum of the later terms costs at most $\log(T/p_0)/L$ by integral comparison. The two contributions give the stated uniform bound, including constant polynomials. For a varying polynomial of degree at most two, a zero norm is impossible. The upper bound $O(T^{3\lambda}L^6)$ is smaller than every prime in the specified range when $3\lambda<\epsilon$.

## Adversarial-positive pass

I looked for stronger statements in the project's #461 papers, proof records and Lean sources. I found no proof of the unrestricted claim. The fixed-cubic theorem deals with a finite family of polynomials. The coordinate argument here permits an increasing number of polynomials defining fields on the fixed list. The constants from the norm-form sieve and the number of shifts still depend on that list.

The large-radical conclusion only needs a uniform second moment for the original prime counts. The scope paragraph states that strengthening. The least-common-multiple bound works with $O(\sqrt T)$ primes of any size in the allowed range. Above $\sqrt T$, a bounded list of common polynomials contributes a bounded count per row by the same nonvanishing argument. Squaring the sum of these counts and the lower-prime count costs at most twice the sum of their squares. The proof of small smooth parts dispenses with these extra conditions, so Corollary B applies to the full prime range. The example treats a single polynomial of arbitrary fixed bounded degree separately from prime-dependent polynomials of degree at most two.

## Reconciliation

Both passes agree with the installed text. The proof makes no claim that the rows with small smooth parts alone yield linearly many labels, nor that the selected intervals exhaust every sequence with a vanishing label ratio. The completion matrix separates the potential Lean work from the pen-and-paper results. There are no unsupported hedges, outstanding scope corrections, finite-computation dependencies or Lean dependencies. No base commit was supplied for a historical label comparison.
