# Math Skeptic audit of selected progressions for Erdős #461

**Target** [Polynomial progressions on the full prime range](../selected-progressions.md), 141 lines, SHA-256 prefix `c51beb68f175241d`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 14 groups, all confirmed. No outstanding corrections or label changes.

## Summary

Theorem 1 and Corollary 2 are **PROVEN** by pen and paper, including the deficit estimate (2a) and the stated curve version. The uniform lower bound for the original problem is **CONJECTURED**. The key change is to count on one prime progression at a time. This avoids taking a second moment over primes whose product may exceed the interval length. A first moment of the logarithm controls the resulting incidences on the selected intervals.

## Claim ledger

The stated and supported labels agree. The completion matrix repeats the six principal obligations.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 5–13, 141 | Uniform lower bound for all starts | CONJECTURED | OK |
| 2 | 13 | Scope of the progression criterion and selection theorem | PROVEN | OK |
| 3 | 41–68 | Sizing and reciprocal mass of the auxiliary products | PROVEN | OK |
| 4 | 70–74 | Uniform loss from inadmissible products | PROVEN | OK |
| 5 | 76 | Factorization and Fourier errors in the new range | PROVEN | OK |
| 6 | 76 | Differencing, simple poles and completion | PROVEN | OK |
| 7 | 78 | Comparison moments and transfer for both signs | PROVEN | OK |
| 8 | 78 | Distinct positions and the radical threshold | PROVEN | OK |
| 9 | 80 | Discarded pair weight and exceptional primes | PROVEN | OK |
| 10 | 26–30, 82–91 | Fixed-prime moment and the bound (2) | PROVEN | OK |
| 11 | 95–107 | Prime sums and the effect of prime powers | PROVEN | OK |
| 12 | 31–37, 108–118 | Incidence bound (2a) and the selected-interval conclusion | PROVEN | OK |
| 13 | 37, 120 | Transfer to twice differentiable curves | PROVEN | OK |
| 14 | 124–126 | Corollary 2 on $T^\delta<p<T$ | PROVEN | OK |

## Adversarial-negative pass

### Parameters and dependence on the earlier proof

**1–2.** The [progression criterion](../progression-criterion.md) gives many distinct large radicals when its hypotheses hold with fixed positive prime weight up to $\sqrt T$. A smooth label determines the radical, so this excludes such a weight along sequences with $f/T\to0$. The [selection theorem](../rough-divisors.md#7-selection-of-shorter-intervals) supplies the two limits on the quotient intervals, with the length and the cutoff both replaced by the new length. It does not assert that a cover on an original interval survives selection. The current statement tests the cover on the intervals where it is used.

**3.** All constants are fixed before passage to a limit. The upper endpoint $x\le1-\delta$ gives $ha>1-x-\gamma-a\ge\delta-\gamma-a>\delta/2$. The disjoint prime ranges follow from $a'<2\gamma<3\gamma<\delta$. The [prime reciprocal estimate](../logarithmic-atom.md#6-from-exponent-lists-to-windows) and the finite number of slots give the displayed positive limit after removal of repetitions and division by $h!$. The exponent of $pe$ is greater than $1-\gamma-a$ and at most $1-\gamma+\gamma/10+a$. An extra slot costs at most $a'$, leaving $x'+(h+1)a'<1$. These inequalities also hold in a final shortened exponent interval.

**4.** I checked [the earlier admissibility argument](../progression-criterion.md#nondegenerate-pairs) and the [audit of its external inputs](skeptic-progression-criterion-2026-12-26.md#inputs-and-reduction). A set used in a block has $|u_0|\le2P+wR$, with $P\le T$ and $w\le\sqrt T$. Thus the part of $A$ independent of $n$ has a fixed polynomial bound. Dividing the constant term and $bw^D$ by their common gcd preserves divisibility at every $q\nmid bw$, and the reduced denominator is at most $\sqrt T$. Failure of a uniform $o(1)$ bound supplies a subsequence of positive reciprocal mass at those primes. The López theorem with lower exponent $a$ then contradicts $f/T\to0$, including the case of a zero constant term. Only boundedly many $q>T^a$ divide $bw\le\sqrt T$. For the remaining $h-1$ slots the sum of reciprocal products is bounded.

### Distribution and moment estimates

**5.** In [§5 of the earlier proof](../progression-criterion.md#5-distribution-of-a-residue-on-one-progression), the use of $e\ge T^{0.49}$ can be replaced by $e\ge T^{\delta/2}$. In fact $\delta/2>2\lambda$. Fill $m$ up to exponent $\lambda/3$. The overshoot is below $\lambda/6$. Each subsequent nonfinal block has exponent greater than $\lambda/2-a'$, so $J(\lambda/2-a')>1$ and the remaining factors fit because $e<T$. With $Q\le T^{12\gamma}$ the constant Fourier term after summing over the output residues costs $O(RQ/e)=O(RT^{-\rho/2})$. Multiplication by $Q$ permutes the multiples of each divisor of $e$ because $(Q,e)=1$. Summing the geometric-series bounds on those multiples gives $O(\log(2e)/d)$ for a divisor $d$. The nonzero frequencies with $(l,m)>T^{\lambda/30}$ therefore cost $O(2^h T^{-\lambda/30}\log(2e))$ in Fourier weight.

**6.** Write $X=R/Q$ for the length bound after taking one class of $k$ and $L=\lfloor T^{\lambda/(30J)}\rfloor$. Every period $e_j$ removed satisfies $e_jL\le X$, even when a particular support is shorter than $X$. Factors of the residual modulus removed by the frequency and the $J$ shifts have product at most $T^{\lambda/30}L^J$. Thus the useful part $m_*$ has exponent at least $4\lambda/15$. At each useful prime $\ell$, the coefficient of the reciprocal term is $-\sigma A/(bw^{D+1}Q)$ before the nonzero character multiplier. Its numerator is nonzero by admissibility. The polynomial part of degree at most $D-1$ disappears. The Laurent coefficient after differencing contains $J!$ and the product of the shifts, all units since $\ell>T^a>J$ for large $T$. Even if translated poles coincide, a nonzero function tending to zero at infinity must retain a pole. All remaining poles are simple. Thus the same Cochrane–Pinner estimate in [the earlier inputs](../progression-criterion.md#2-proof-strategy-and-inputs) applies with at most $2^J$ translated exclusions.

The normalized error from completion is $O(m_*^{-1/2}+m/X)=O(T^{-\lambda/8})$. The $J$ successive square roots, including the diagonal $O(1/L)$ terms, give $O(T^{-\rho})$. The $k$ classes cost $QX=R$. The extra factor $Q$ for the output classes and the logarithmic Fourier weights fit within the saving $T^{-\rho/2}$. These checks use the external theorem statements as recorded in the earlier audit.

**7.** For the [two comparison moments](../progression-criterion.md#6-additional-primes-on-the-progression), $P\le p<2P$ makes $M$ comparable with $T/(pe)$, with floor loss negligible by (3). In the larger blocks $bu$ may exceed $2T$. The new bound $bu\le2T^{3/2}$ still excludes only $O_\gamma(1)$ primes above $T^{2\gamma}$. The remaining prime indicators have individual means $1/z$ and bounded fourth moments for their sum. A shared prime in distinct rows requires $e(j-j')=0\bmod z$, impossible since $(e,z)=1$ and $0<|j-j'|<M<z$. Thus cross-row covariances of each tested power are nonpositive. Comparison errors are $O(M^{-1}+T^{-2\gamma})$. Expanding the two squared deviations uses at most four prime slots, giving moduli at most $T^{12\gamma}$ coprime to $e$. The row factors are normalized and the transfer costs $O(RT^{12\gamma-\rho/2})=O(RT^{-488\gamma})$. This proves the discarded-parameter bound for both signs.

**8–9.** At an assigned value, $u=p$ is a unit modulo $e$ and $F(k)=br_p$. The two tests force a positive fraction of the $M$ rows to contain an additional prime, by Cauchy–Schwarz. The chosen sign keeps $r_p+\sigma p(v+ej)$ in $[1,T]$ even for $r_p=0,T$, since the displacement lies strictly between zero and $2peM\le T/4$. Distinct rows give distinct positions for this pair. The congruences give divisibility by $p,e,z$ separately. Their ranges are disjoint and $pez>T^{1+\kappa}$. Each assigned prime is charged once. The moments therefore discard total reciprocal weight $O(T^{-0.7\gamma}\log T)\sum_e1/e=o(1)$ over all dyadic blocks in this exponent interval. Together with inadmissible pairs this costs $o(1)$. Since $\sum_e1/e\ge3B_x/4$ eventually, a prime with surviving mass below $B_x/2$ has lost at least $B_x/4$. Its exceptional set has reciprocal sum $o(1)$.

### Counting and the deficit

**10.** For a fixed retained $p$, each different $e$ counted at a position uses a different $h$-subset of the $H_0(i)$ primes there. This yields (4) by summing over the retained products. In the expansion of $H_0^{h+1}$, a tuple with distinct-factor product $d$ has $pd<T$ since $x'+(h+1)a'<1$. It contributes at most $T/(pd)+1\le2T/(pd)$. Grouping by the partition of repeated slots costs a bounded sum since the number of slots is fixed. Hölder bounds (4) above by $O(N_p^{1/(h+1)}(T/p)^{h/(h+1)})$. Raising to the power $h+1$ gives $N_p\gg T/p$. The partition has finitely many pieces with fixed positive constants, so the exceptional sums remain $o(1)$ and their common lower bound uses the minimum constant.

**11–12.** The [elementary prime sums](../gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) give $\mathbb E S\le1+O(1/\log T)$, and $\pi(T)=O(T/\log T)$ by splitting at $\sqrt T$. The first power above $T$ for each prime hits at most once, hence all larger powers together affect a proportion $O(1/\log T)$. The bounded deficit changes by at most one there. The lower powers with exponent at least two have total expected logarithm at most $2\sum_p\log p/[p(p-1)]<\infty$. This proves the error in the deficit comparison without a bound on $n$.

A radical above $T$ cannot divide the nonzero difference of two positions, so $\Pr(S>1)\le f/T=o(1)$. A selected prime at a position accounts for at least $\delta$ of $S$. The normalized incidence count times $\delta$ is thus at most $\mathbb E(S-1)_++o(1)\le\mathbb E(1-S)_++o(1)$. Applying (2), including its exceptional reciprocal sum, gives (2a) with the same $c$. The smooth-label deficit lies in $[0,1]$ and tends to zero in probability under the extra hypothesis, so its expectation tends to zero.

### Curves and the final prime range

**13.** In the [tangent line argument](../progression-criterion.md#1-lines-and-curves) a Taylor interval has length at most $R^2$, giving error at most $1/2$. The slope approximation with denominator $w\le R$ gives drift at most one on each piece of at most $R$ lattice points. There are $O(R)$ pieces per interval and $O(P/R^2)$ intervals. The choices of curves and possible integer intercepts cost $O(T^{\epsilon/2})$ in total. A piece with two selected points bounds its integer slope by $T$ and its intercept by $(R+1)T$. A singleton uses a constant. Thus the height, step and number requirements hold for $D=1$ throughout.

**14.** In Corollary 2 fix $\eta$ and $\lambda'$ before taking $T$ large. The number of pieces per old set is at most $\lceil R/R'\rceil=O(T^{\lambda-\lambda'})$. The binomial formula bounds the coefficients of $F(k+k_0)$ by $O_D(T^K R^D)$, covered by an enlarged fixed integer exponent. Translating the abscissa changes only $u_0$, so the condition on $bw^D$ is preserved. Extending a last short piece leaves the required points covered. The uniform $o(1)$ exponent fits within Theorem 1's fixed positive allowance for these new parameters. The same holds for the curves and their tolerances, since $R^{-4}\le(R')^{-4}$. The reciprocal mass above $T^{1-\eta}$ has limit $-\log(1-\eta)$ with the single possible endpoint immaterial. Taking a limsup first and then letting $\eta$ decrease proves the full-range conclusion.

## Adversarial-positive pass

The revised (2a) quantifies the loss in terms of the bounded logarithmic deficit on every sequence with $f/T\to0$. The full-range corollary uses a uniform subpower loss, which can meet the new exponent allowance after cutting the sets for each fixed $\eta$. A single fixed positive loss need not meet all those allowances. The [large-prime line result](../varying-intercepts.md) controls incidences on arbitrary small sets of positions under more specific assumptions on lines. It does not give this control for all the polynomial covers considered here. I found no general proof in the project that removes the extra assumption on the selected intervals. No stronger label, restatement or scope correction is needed.

## Dependencies and required changes

This review checks the applicability of the previously audited external inputs. It does not independently reprove those external theorems. No Lean or computational assumption enters the proof. No changes are required before certification.
