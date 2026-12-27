# Math Skeptic audit of the progression criterion for Erdős Problem #461

**Target** [A progression criterion for Erdős Problem #461](../progression-criterion.md), 26 December 2026, 220 lines. The audited file has SHA-256 prefix `ba89cdbc0483ae8d`.

**Verdict** CERTIFIED. Theorem 1, the lattice-line application, Corollary 2 and Proposition 3 are **PROVEN** by pen and paper. The uniform bound for arbitrary starts is **CONJECTURED**.

**Claims audited** 22 groups, all confirmed. The three open Lean tasks in the completion matrix make no mathematical claim.

## Summary

The proof gives distinct large radicals under the stated covering hypothesis. The main checks concern the exceptional frequencies in (5), cancellation when translated poles coincide, and the conversion from progressions to distinct incidences. The separation family avoids the three hypotheses in the precise ranges of §7.

## Claim ledger

Line numbers refer to the target. The stated and supported labels agree in every row. PROVEN denotes a pen-and-paper proof throughout. The source checks below distinguish the manuscript and published inputs.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 5–13, 211–218 | Uniform bound for arbitrary starts | CONJECTURED | OK |
| 2 | 15–23, 157 | Theorem 1 and passage to the smooth part | PROVEN | OK |
| 3 | 27–29 | Lattice-line covering | PROVEN | OK |
| 4 | 31–33 | Corollary 2 and its two examples | PROVEN | OK |
| 5 | 43, 195 | Rational agreement input | PROVEN | OK |
| 6 | 44, 197 | Reciprocal prime sums | PROVEN | OK |
| 7 | 45, 199 | Complete additive sums for simple poles | PROVEN | OK |
| 8 | 49–59 | Failure sequence, exceptional positions and uniform loss of agreement | PROVEN | OK |
| 9 | 61–71 | Prime ranges, auxiliary products and (3) | PROVEN | OK |
| 10 | 75–84 | Mixed moments and (4) | PROVEN | OK |
| 11 | 88–92 | Admissible pairs retain positive weight | PROVEN | OK |
| 12 | 96–110 | Factorization and Fourier weights | PROVEN | OK |
| 13 | 114–126 | Differencing and residual modulus | PROVEN | OK |
| 14 | 128 | Nonzero reciprocal coefficient and surviving pole | PROVEN | OK |
| 15 | 100–104, 130 | Completion and uniform estimate (5) | PROVEN | OK |
| 16 | 134–143 | Row sizes and comparison model (7) | PROVEN | OK |
| 17 | 145–151 | Transfer and discarded weight | PROVEN | OK |
| 18 | 153–157 | Construction, multiplicity and contradiction | PROVEN | OK |
| 19 | 161–171 | Proposition 3, construction and segment count | PROVEN | OK |
| 20 | 175–179 | Degree-two exclusion and sharp exponent | PROVEN | OK |
| 21 | 183 | Uniform bound for common rational alignment | PROVEN | OK |
| 22 | 187 | Prescribed centers, including arbitrary lifts | PROVEN | OK |

## Adversarial-negative pass

### Inputs and reduction

**Rows 5–7.** The [Lopez manuscript, §1, first theorem](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex#L52-L72) uses the same strict prime cutoff, allows $n=0$, and concludes distinct large radicals. The numerator has a fixed polynomial height bound and the denominator bound includes $\sqrt T$. [Lemma 6.1](../logarithmic-atom.md#6-from-exponent-lists-to-windows) derives the prime estimate by partial summation from the factorial expansion. For [Cochrane–Pinner, Theorem 1.1](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf), a nonempty set of $b_0$ simple poles implies nonconstancy. With $g=1$, $M=0$ and $e_i=D_i=1$, (1.12) holds, (1.7) gives $L=2b_0$, and (1.13) at $n=1$ gives the bound $(2b_0-1)\sqrt\ell$. The audit checks the two external theorem statements and their applications. It does not independently reprove the external theorems.

**Rows 8–9.** Fix $\epsilon$ before taking the failure sequence. The choice $1/j$ eventually works for every fixed positive threshold. A radical larger than $T$ cannot divide a nonzero difference of positions. Failure of uniformity for the rational forms produces a fixed positive reciprocal mass on a subsequence, where the same Lopez constant applies. The finite partition leaves a fixed interval and fixed $h$. Repetitions in the $h$ slots cost $O_h(\sum_{q>T^a}q^{-2})=o(1)$. The exponent of $pe$ is between $1-\gamma-a$ and $1-\gamma+a+\gamma/10$, giving (3).

**Rows 10–11.** For $m_2>0$, line 77 gives at most $1-(5/3-1/5)\gamma+2a+3a'<1$. At $m_2=0$ the endpoint $2x'=1$ still permits the probability estimate $1/d+1/T\le2/d$ at $d=T$. Cauchy–Schwarz gives the extra power of $H_0$ on the tail. In (4) the cutoff stays fixed until after the sequence limit. In line 90 the gcd removed from the coefficients divides $bw^D$, so primes outside $bw$ retain their divisibility test. The reduced numerator has fixed polynomial height even when $n$ is unrestricted. This argument includes a zero constant term. Each $p$ is assigned once, so the uniform loss is multiplied only by a bounded reciprocal sum.

### Distribution estimate

**Rows 12–13.** The exponent of $e$ lies between $0.49$ and $1$. The overshoot in choosing $m$ is at most $a'<\lambda/6$, and $J(\lambda/2-a')>1$. Multiplication by $Q$ permutes nonzero multiples of $d$ modulo $e$ for $d\mid e$. The geometric-series bound on this set sums to $O(\log(2e)/d)$. A union over divisors of $m$ handles a large gcd even when no individual prime is large enough. Normalize by $X=R/Q$ throughout, including short or empty classes. The support after averaging translations has length $O(X)$ since $e_jL\le X$. Cauchy–Schwarz gives a diagonal $O(1/L)$ and each nonzero difference occurs fewer than $L$ times. Removing primes dividing the frequency or a shift index costs at most $T^{\lambda/30}L^J\le T^{2\lambda/30}$.

**Row 14.** At the zero of $u$, the numerator is $A/w^D$, and the slope of $bu$ is $bwQ$. The residue of the simple pole is therefore $-\sigma A/(bw^{D+1}Q)$ before the nonzero local character multiplier. The quotient has degree at most $D-1$. The $J$ differences kill this polynomial. The leading Laurent coefficient of the differenced reciprocal is nonzero since $\ell>J$ and the shifts are units. Even if translated poles coincide, the nonzero function tends to zero at infinity, so at least one simple pole remains. The unit tests omit at most $2^J$ points in addition to the poles.

**Row 15.** The complete mean is $O_{J,h}(T^{-2\lambda/15})$ by the local bounds and the Chinese remainder theorem. The incomplete tail is $O(T^{-\lambda/2+12\gamma})$. Both are $O(T^{-\lambda/8})$. Iterating (6) gives $O(L^{-1/2^J})=O(T^{-\rho})$. After the $k$ classes contribute $QX=R$, the error from the $y$ classes, divided by $R$, is at most a constant times
$$
Q\left(e^{-1}+\log(2e)\left[T^{-\rho}+2^hT^{-\lambda/30}\right]\right).
$$
This is $O(T^{-\rho/2})$ since $Q\le T^{12\rho/1000}$. The $e^{-1}$ term accounts for rounding in the zero coefficient.

### Incidences and geometric applications

**Rows 16–17.** Only boundedly many $z>T^{2\gamma}$ divide $bu\le2T$. The first two row expectations have errors $O(T^{-2\gamma})$, and grouping repeated indices gives bounded fourth moments. A shared prime would require $e(j-j')=0\bmod z$, impossible for distinct rows since $M<z$ and $(e,z)=1$. The covariance is nonpositive for both powers. The transfer uses at most four prime slots, with row weights normalized, and $12\gamma-\rho/2=-488\gamma$. The discarded pair weight is $O(T^{-0.7\gamma}\log T)$ after both signs and all blocks.

**Rows 2 and 18.** The sign choice works even at $r_p=0,T$. The step is positive in absolute value and the displacement is below $T/4$. At assigned points $F(k)=br_p$. Since $b$ is a unit at $e$ and at each counted $z$, the row congruences imply the required divisibilities. The three prime ranges are disjoint. A pair supplies distinct positions and each position counts at most $\binom{H_0}{h}H_{\mathcal B}$ pairs. This gives a positive lower bound for the left side of (4). The squarefree kernel of $s_T$ recovers $R_T$.

**Rows 3–4.** Two different selected abscissae bound both primitive steps. The group count fits the budget since $R\asymp T^\lambda$. On each Taylor interval the tangent error is at most $1/2$, and the rational slope approximation gives drift at most one per piece. There are $O(R^2/R+w)=O(R)$ pieces. The function count and possible intercepts together cost $O(T^{\epsilon/2})$. Replacing singleton lines by constants respects the height bound. For fixed $g_0$ the scaled second derivative is $O_{g_0}(1/P)=o(R^{-4})$.

### Separation

**Rows 19–20.** CRT imposes all the congruences simultaneously. The block parameter satisfies $P^{1/3}/2<L\le P^{1/3}$, so $P/L=O(P T^{-\lambda})$ in selected blocks. The reciprocal sum tends to $\log(1/(2\delta))$, as required for the specified range of $\alpha$. Since $p$ is prime and $L<p$, $(s_p,L)=1$. Multiplication by $L^2$ gives an integer of magnitude at most $3p/4$, hence zero under the divisibility hypothesis. Reducing the root equation for the actual degree forces $L$ to divide the leading coefficient, whose magnitude is strictly smaller. A nonzero constant cannot vanish. Conversely $(\lfloor p^{1/3}\rfloor+1)^3>p$ guarantees a collision of triples, establishing sharpness of the exponent.

**Rows 21–22.** For each nonzero $bs-aL$ the number of distinct prime divisors above $T^{\delta'}$ is bounded by $\log(2T^{K+1})/(\delta'\log T)$. The sole possible zero contributes at most $P/L+1$ candidate integers. Summing $O(P^{-2/3}+P^{-1/3})$ over dyadic blocks gives the claimed uniform rate. The count permits equality at the lower endpoint. Taking $a=-r$, $b=1$ covers any allowed lift, and $0.0001-0.4991/3<0$. These are the band and center count in [Foundation-0, Theorem 3](https://github.com/Foundation-0/math0/blob/4a0c1ec70d673565fa245065851b2f3c6f371dac/studies/erdos-open-progress-2/erdos_461/PROOFS.md#5-theorem-3-many-possible-centres). Its construction uses nine additional primes as recorded at line 39. The present proof uses one, which may vary with the position.

## Adversarial-positive pass

**Row 1.** The [problem record](https://www.erdosproblems.com/461), [quadratic criteria](../quadratic-criteria.md), [logarithmic atom](../logarithmic-atom.md), [divisor marginals](../divisor-marginals.md) and [gap dispersion](../gap-dispersion.md) supply no proof for arbitrary starts. The proof's loss per set in §6 is $O(RT^{-0.8\gamma})$. With one set per prime this factor grows, so the argument does not give the required negligible loss. The conjectural label stands.

**Rows 2–22.** The theorem addresses distinct large radicals and explicitly states the consequence for smooth parts. The denominator bound is used in the agreement input, and the exponent restriction on $\lambda$ also accommodates the scaled curve example. The separation statement includes varying polynomials, common alignments of polynomial height, and arbitrary lifts in the prescribed band. It makes no claim about every other sufficient condition. No unsupported downgrade or unrecorded conclusion requiring a change of label was found.

## Final checks

The paper identifies the external inputs and distinguishes the open formalization tasks from the mathematical claims. No Lean dependency enters the proof. No change to the audited labels is required.
