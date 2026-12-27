# Math Skeptic audit of prime shares for Erdős #461

**Target** [Splitting primes among independent starts](../prime-shares.md), 482 lines, SHA-256 prefix `62b63b33459eeecc`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 21 groups, all confirmed in the final text.

## Summary

Theorem 1 and Lemmas 2–4 are **PROVEN** by pen and paper. The average has lower limit at least $1-h^\alpha c_*^{1-\alpha}$ for limiting maximum share $\alpha$, and at least $1-c_*$ when $\alpha\le1/2$. The extremal average $1-h$ requires a class of asymptotically full weight at limiting height two. All eight bounds in the rational table passed independent checks. The unrestricted lower bound remains **CONJECTURED**.

## Claim ledger

Line numbers refer to the final target. The PROVEN rows concern pen-and-paper results.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| P1 | 5–13, 470–482 | Unrestricted problem and scope | CONJECTURED | Confirmed |
| P2 | 17–34 | Prime weights, sampling and simultaneous congruences | PROVEN | Confirmed |
| P3 | 36–43 | Main average and extremal criterion | PROVEN | Confirmed |
| P4 | 45 | Random assignments | PROVEN | Confirmed |
| P5 | 49–57 | Subsequence selection and radical approximation | PROVEN | Confirmed |
| P6 | 59–67 | Single-class transform | PROVEN | Confirmed |
| P7 | 69–77 | Uniform bound on the discarded classes | PROVEN | Confirmed |
| P8 | 81–111 | Gamma identities and constants | PROVEN | Confirmed |
| P9 | 113–121 | Infinite-height density | PROVEN | Confirmed |
| P10 | 123–135 | Finite-height density and delay identity | PROVEN | Confirmed |
| P11 | 139–172 | Small-share kernel and first maximum | PROVEN | Confirmed |
| P12 | 174–210 | Integral bound for beta law with second parameter one | PROVEN | Confirmed |
| P13 | 212–248 | Excess bounds for intermediate shares | PROVEN | Confirmed |
| P14 | 250–314 | Continuous coverage and exact cell tests | PROVEN | Confirmed |
| P15 | 318–349 | Large-share normalization and first two convolution terms | PROVEN | Confirmed |
| P16 | 351–374 | Endpoint estimates in (12) | PROVEN | Confirmed |
| P17 | 376–407 | Pointwise bounds and suffix averages | PROVEN | Confirmed |
| P18 | 409–426 | Delay propagation above two and all heights in Lemma 4 | PROVEN | Confirmed |
| P19 | 430–441 | Simplex distribution and product inequality | PROVEN | Confirmed |
| P20 | 443–453 | Combining the shares | PROVEN | Confirmed |
| P21 | 455–466 | Weak limit, continuity and distinct counts | PROVEN | Confirmed |

## Adversarial-negative pass

### Sampling and the limiting transform

The [prime logarithm estimate](../gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) gives total normalized weight $1+O(1/L)$, with a negligible correction at the strict cutoff. All congruences for an empty exceptional set are compatible since each prime is assigned just once. For random assignments, the sum over classes of the variances of the weighted interval masses is at most $\sum_{p<T}x_p^2/p^2=O(L^{-2})$ by independence across primes. Applying this to the whole interval gives the required maximum estimate as well. A further subsequence with summable failure probabilities for successive finite collections of rational endpoints gives almost sure convergence of all those errors. Monotonicity and the uniform bound on total mass extend the conclusion to real endpoints. Conditioning on the assignments and heights now permits the deterministic bound, followed by Fatou's inequality for the average. Correcting the congruence choices on a vanishing event costs at most its probability because $0\le f/T\le1$.

If a class has weight tending to one, all the remaining primes can be added to $E$ at total cost $o(1)$. This gives the slope-one model in [Theorem 1 on coherent starts](../coherent-starts.md#1-statement). For an error tending to zero in probability, choose deterministic tolerances decreasing to zero sufficiently slowly and set $n$ equal to that class's start on the failure event. For each fixed value of the start, the possible counts satisfying the new uniform tolerance form a nonempty finite set of integers. Choosing witnesses for the two extreme counts gives deterministic rules to which the coherent-start theorem applies. This justifies the comparison even if the other draws affect the choices.

For the other cases take $I$ independent of all choices. At a fixed prime, changing the congruence affects at most two residue classes in the window. This bounds the conditional mean difference of the normalized radical logarithms by four times the exceptional weight. The weight is bounded by the total mass, so convergence in probability suffices. The first power beyond $T$ of each prime can hit at most once, and all its higher powers are included in that event. The remaining powers of exponent at least two cost at most $2\sum_p\log p/(Lp(p-1))$. This gives the comparison in probability without imposing any height bound on the lifts.

Independent starts give independent factors conditional on $I=i$. The interval for a start has $Z_j+O(1)$ integers, and $B_j+i\le3Z_j$. Thus the probability of divisibility by $m$ vanishes above $3Z_j$ and is at most $5/m$ throughout for large $T$. At fixed degree $k$, the repeated-coordinate mass in the product of the class measures tends to zero since every atom is $O(1/L)$ and total mass is bounded. The test $(e^{-sx}-1)/x$ is continuous at zero after setting its value there to $-s$. Rectangles give convergence by (1). A strip around the finite-height cutoff has arbitrarily small limiting weight, and away from it the relative error vanishes below the cutoff and the actual count vanishes above it. This holds also at height one, since cube faces have zero Lebesgue measure. The exponential majorant on the series is uniform in $i$.

The absolute sum of terms of degree at least two in a single class is $O_s(a_{j,T}^2)$. For the ordered tail the sum of squared weights is at most $a_{J+1,T}\sum_j a_{j,T}=O(1/J)$. The degree-one counting errors total $O_s(\sum_{p<T}x_p/T)=O_s(1/L)$. Telescoping products of numbers in $[0,1]$ costs at most the sum of the individual errors. Subtracting the finitely many leading measures from the full prime measure gives the residual parameter. These bounds establish (5) with no assumption of uniform heights or a bounded number of classes.

### Densities and basic constants

The rescaled beta integral is dominated by $y^z e^{-y/2}$ for real $z>-1$ and $m\ge2$. Its finite product gives (8) by absolute convergence after the linear part is removed. The second derivatives of the subtracted logarithmic factors are bounded locally by a summable multiple of $j^{-2}$. The expansion gives $\Gamma'(1)=-\gamma$. In the integral from $\epsilon$ to infinity the term $e^{-\epsilon}\log\epsilon$ cancels the divergence of $\int_\epsilon^s dt/t$ as $\epsilon\downarrow0$. The remaining terms give the identity for the integral of $(1-e^{-sy})/y$.

Weighting by $e^{-ty}$ gives absolutely integrable convolution series, bounded by the exponential series with all signs positive. The Poisson sums have means $a(1-1/m)\le1$. A subsequential weak limit gives a probability measure with the asserted transform. Multiplication by $e^{-y}$ makes the signed candidate finite. Pushing it forward by $e^{-y}$ determines all its polynomial moments on $[0,1]$, hence the measure. This justifies nonnegativity and normalization, including $a=1$ at infinite height.

For finite height the transform in $u$ gives the factor $e^{-t\sum x_i}/t$ inside (4). Integrating the exponent parameter from $t$ to $t+s$ gives the logarithmic identity and hence the product of transforms. Local continuity at every $u>0$ follows after convolving the two power kernels first. Their weighted convolution is the bounded beta expectation in §3, and the remaining kernels on compact intervals are finite sums of locally bounded functions and point masses at zero. This extends equality to every $u>0$. Setting $s=0$ gives mass one. The formula $-t\widehat h_a'(t)=(1-a+a e^{-t})\widehat h_a(t)$ follows by differentiating the exponential transform. Dividing by $t$ and integrating in the original variable gives the continuous integral identity in §3. Differentiation for $v>1$ verifies (7).

### Maxima for small shares

Integrating the delay equation after multiplication by $v^a$ gives the claimed $I_a$ and $H$. The substitution $w=t/(1+t)$ gives the series for $I_a$. At $x=1$, replacing $t^{-a}$ by $1$ strictly reduces its integral, proving $\phi_a(1)>1$. Both factors of $x\phi_a(x)$ increase. Thus the sign of $H'$ changes exactly once, at $\xi$ where $H(\xi)=k_a\xi^{-a}$. The two power and delay formulas give the common bound $H(\xi)$ on $[\xi,1+\xi]$. On the next interval the derivative of $v^a(h_a(v)-H(\xi))$ is nonpositive, which proves the induction without requiring monotonicity of $h_a$ on the entire half-line.

For $0<x<\xi$, one has $0<r<1-x$. The power kernel at the left endpoint of the moving interval exceeds $H(x)$ exactly for $t<r$. For the beta law with second parameter one, moving $r$ contributes opposite terms of equal size to the two parts of $F'(x)$. Integrating the derivative of $((1-t)/(t+x))^a$ gives
$$
 (1+x)F'(x)=a k_a x^{-a}((1-r)^a-1).
$$
The majorant $H(\xi)+k_a t^{-a}$ is integrable against $a(1-t)^{a-1}dt$ at both ends. For $x\ge\xi$ the full interval lies in the range of the propagated bound, attained at $x=\xi$ by its right endpoint. Hence $F(0)=\Gamma(1+a)$ controls the whole family. For $a\le1/4$, the alternating series bounds $\log\Gamma(1+a)/a$ above by $-0.577+1.645/8=-0.371375$. The decreasing density ratio gives the same conclusion for second parameter $2-a$ by the covariance calculation in §4.

For $1/4\le a\le1/2$, the first numerical check puts $R/c$ strictly below $\xi$, so $H(\xi)<c^a$. At $d=0.15$ the integral bound $2\sqrt d<1$ implies $d\phi_a(d)<1$. Thus the check at $d$ bounds all of $[1,1+d]$. In the two ranges of $u$, the endpoint $u-Y$ on the power branch is at least $Z+b$. The substitution of $r/t$ for $(r+b)/(t+b)$ increases the bound whenever $0<t<r$. For $r=0$ the excess vanishes. Termwise integration after expansion gives
$$
 \frac1a\left(\frac1{k+2-2a}-\frac1{k+2-a}\right)
 =\frac1{(k+2-2a)(k+2-a)}.
$$
The coefficient ratio is at most one, and the two beta lower bounds give the stated minimum for the reciprocal. The log lower bound exceeds $0.225$ at $w=C$ and $0.12$ at $w=c$.

### Independent rational check

I checked the harmonic bounds through $64$, the integral bounds on the zeta tails, and the lower estimate for $\zeta(3)$ using ten terms and $1/(2\cdot11^2)$. For the logarithms I used the odd power series for $2\operatorname{arctanh}$ with a geometric bound on its remainder. The alternating arctangent bounds at $1/2$ and $1/3$ verify both uses of $\pi$. All comparisons here and in the cell calculations used rational arithmetic.

All terms in the series for $\log\Gamma(1-a)/a$ are nonnegative. Keeping the terms through degree eight with the coefficient lower bounds gives $S(A)$. Inverting a truncated exponential then bounds $R$ above by $P(A)$, and $P(1/4)<C$ bounds both arguments of $E_j$ strictly below one. In the series for $I_a$, raising $a$ to $B$ increases each term, and freezing the denominator at index five gives the geometric remainder. Concavity permits using $A$ in the outer power. The exponent $j$ turns $1/A$ into $80$ in both tests.

For the excess, using $B$ in both denominators, $1-A$ for each coefficient beyond the constant term and the index-six denominator for the geometric remainder increases the bound. This verifies that each test covers a closed interval of parameters. I computed the exponential denominator by starting with $q=1$ and replacing $q$ by $1+S(A)q/k$ successively for $k=8,\ldots,1$. For $t^{79-j}=n/b>0$ I certified each candidate $m=10^4D_j(t)$ by
$$
 b(m-1)^{80}<10^{320}n\le b m^{80}.
$$
At zero take $m=0$. I evaluated all twenty rows and compared the rational values before rounding. Each entry below gives the least integer strictly above $10^4$ times the maximum, followed by an index attaining that maximum.

| Cells | $G_j$ | $L_j$ | $E_j(P/C)$ | $E_j(\max(0,P/c-d))$ |
|---|---:|---:|---:|---:|
| $20$–$29$ | 3367 (20) | 4167 (20) | 1819 (29) | 904 (29) |
| $30$–$39$ | 6595 (39) | 5422 (39) | 2216 (39) | 1099 (39) |

The closest comparison in the table is $2215.9948<10^4 E_{39}(P/C)<2215.9949$. The exact upper comparisons suffice for both excess bounds and both checks on the kernel.

### The large share

The hypothesis $u\ge1$ in the final Lemma 4 is needed. For $u\downarrow0$ the first convolution term alone gives $K(u)\to1$, too large for the asserted bound, for instance at $a=1/2$. For the stated range the alternating expansion gives the lower bound (10), since $0.822-1.204/6>0.62$. For $1\le u\le2$ one has $u-Y<2$ almost surely. Hence only the first two convolution terms contribute in (11). In the first term, $Y=wZ$ cancels the power of $w$ for $w\le1$ and the recurrence for the beta function gives $Z\sim\operatorname{Beta}(a,d)$. Concavity gives the tangent bound. At one the ratio of beta integrals gives $C(d)$. Pairing the indices $2j-1,2j$ in the positive part of $(\log C)''$ cancels at least the $j$th negative term. The chord bound uses $2/\pi<0.637$.

For $v\ge1$, the comparison $v-Y\ge v(1-Y)$ and the decreasing density of $Y$ against the increasing function $(v-Y)^{-a}$ give the two separate bounds on $K(v)$. Integration of $(1-adw)/(v-w)$ over $[0,s]$ gives $\log v-ad(v\log v-s)$. The first branch of (12) increases up to $s=1/3$ because $1-h/2-0.637>0$. For the second branch, $v$ times the derivative is concave, positive at $1$ since $d(2-2^d)$ increases up to $1-1/\sqrt2$. The set where the derivative is nonnegative is an interval containing the right endpoint. Thus maxima occur only at the endpoints. At $s=1/3$ the upper bound increases in $d$ faster than $G$, and is strictly below $G$ at $1/2$. At $s=1$ the positive power series after subtracting $1+hd$ gives the coefficient bound $0.271$.

In the series for $dI_a$ the denominators $k+d$ for $k\ge1$ may be replaced by $k$, giving the logarithm in (13). For convexity of $B_d$ the only negative cross term possible is bounded in magnitude by $2(1+x)^d\log(1+x)$, the positive cross term from the first summand. At $x=0$ the value at positive $d$ is just $d$. The derivative sign in $x$ is the sign of the decreasing function displayed after (13). Integer powers certify its two changes of sign in the indicated brackets. Using root intervals of width $10^{-6}$, I obtained respective upper bounds $0.661644$ and $0.721744$ on the peaks at $d=1/4,1/8$. On the last six eighths for $d=1/8$, left endpoints give upper bounds
$$
 0.70811,\quad 0.68041,\quad 0.65040,\quad
 0.62125,\quad 0.59390,\quad 0.56858.
$$
The decreasing step bound in the proof has mean $0.65975$, so all suffix means are below $0.660$. The chord comparisons with the limiting density $1/(1+x)$ at $d=0$ concern integrals, unaffected by the value at zero.

For $2\le v\le3$, the intermediate bound after delay integration equals $M+(1-2^aM)v^{-a}$. Since $M\ge0.73$ and $a\ge1/2$, it increases in $v$. The chord and tangent thus bound the full interval. I checked all six quadratic comparisons in §5 using rational coefficients. Three have positive leading coefficient and negative discriminant. Two decrease to positive endpoint values, and one is concave with positive endpoint values. Induction on unit intervals propagates the bound above two. For $[u-t,u]$ crossing two, only a suffix on $[1,2]$ enters. The level sets of the decreasing beta density then give (9).

### Joint law and the limit

All parameters in (14) are positive after zero weights are discarded. The slack parameter $b$ gives total mass $\Gamma(b)/\Gamma(b+\sum_j b_j)$ before normalization. At $b=1$ this is one. Dividing the remaining coordinates by $1-Y_j$ after conditioning removes the dependence on $Y_j$ in the normalized density. Integrating out a coordinate increases the slack parameter by its weight. In (15) the conditional mean decreases with the removed coordinate, and the covariance argument applies at each iteration to bounded increasing functions. Taking successively larger upper bounds in $\min(M_j,N)$ permits monotone convergence for unbounded factors.

The infinite-height constant satisfies $e^{-\gamma b_j}\le c_*^{b_j}$ even at weight one. If all finite weights are at most $1/2$, multiplication and (15) give $c_*$. For a larger finite weight $a\ge3/4$, the other weights are at most $1/4$ and $2-a-b_j\ge1$ for each of them. Their conditional marginals are dominated by $\operatorname{Beta}(b_j,1)$, including the scaling by $1-y$. Thus (15) gives the required bound uniformly in $y$. For $1/2<a<3/4$ the centered large factor is nonpositive up to $u-y=1$, then increases with $y$. Its mean is nonpositive, so every initial integral is nonpositive, either by the sign on the interval or by removing a nonnegative tail. Integrating over the levels of $R$ is justified by applying Tonelli separately to the uncentered terms. Deletion leaves the remaining marginals unchanged and the product integrable by (15).

Right differentiation at zero in (4) leaves only the degree-one integral of length one, since every height is at least one. Thus each finite product law has mean one. Uniform tightness and uniqueness of the limiting transform give a common limit with $S_T$ on the chosen subsequence. When $a_1>0$, a fixed density survives convolution with an independent tight remainder along all truncations. When $a_1=0$, the full weight is at infinite height and has a density by §3. These arguments exclude an atom at every threshold in the squeeze of §7. Large integer labels cannot repeat, and the number of distinct small ones is bounded by the number of integers up to $T^{1-\epsilon}$. Taking the indicated limits proves (3).

## Adversarial-positive pass

I revisited each claim with the endpoint cases and the available project theorems.

* **Lines 36–45 and 455–466.** The strict gap $c_*<h$ excludes every subsequential maximum below one when the mean tends to $1-h$. When the maximum tends to one the maximizing class is eventually unique. The slope-one conclusion in [Coherent starts](../coherent-starts.md#1-statement) forces its height to tend to two, and that height suffices. In the opposite case $\alpha=0$, (5) reduces to the infinite-height law of weight one.
* **Lines 139–314 and 443–453.** For $\alpha\le1/2$, including equality, the product estimate gives the stronger conclusion $1-c_*$. The argument applies even when the number of nonempty classes diverges. A finite truncation can have a residual weight above $1/2$, but that weight is always at infinite height.
* **Lines 17–34 and 470–482.** The first class in [Independent heights](../independent-heights.md) receives all prime weights up to a power cutoff. At a fixed interior cutoff its share fails (1) above that cutoff. That theorem supplies no additional general conclusion for the present partition. The present paper supplies no bound for the least favorable draws or arbitrary residue systems.

The provisional paper claims are supported with the stated assumption in Lemma 4. The unrestricted lower bound remains **CONJECTURED**, and Lean verification is outstanding.
