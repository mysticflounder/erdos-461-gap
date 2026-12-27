# Math Skeptic Audit of weighted windows and divisor tests

- **Target** [docs/461/weighted-windows.md](../weighted-windows.md)
- **Date** 2026-12-26
- **SHA-256** `d5ca51bc6ac16b9486caed19c50841a3966d9106ab803b21e92186498f5febe8`
- **Verdict** CERTIFIED for the pen-and-paper scope of the target
- **Claims audited** 13 confirmed, 0 downgraded, 0 upgraded, 0 to restate, 0 to clarify, 0 strengthen candidates in the final text

## Summary

Theorem 1 separates two quantifiers. One sequence of finite laws works for every admissible family of monotone error bounds with a fixed prefactor. The smaller score uses a law chosen for a fixed sublinear profile. The integral restriction is a necessary condition on fixed profiles admitted by actual windows along an unbounded sequence. The proof leaves the original interval problem open.

## Claim ledger

Line numbers refer to the target. PROVEN in both columns means pen and paper, including the analytic input in W4. The completion matrix at lines 201–215 repeats these claims and identifies formalization as open.

| ID | Lines | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| W1 | 13, 213, 223 | Uniform linear bound for actual intervals | CONJECTURED | CONJECTURED | OK |
| W2 | 48–56 | Residue test, spacing bound (4), scope and prior construction | PROVEN | PROVEN | OK |
| W3 | 73–88 | Uniform power-sum bounds, finite identities and upper mass bound | PROVEN | PROVEN | OK |
| W4 | 90–94, 227 | Quantitative summatory Möbius bound (7) | PROVEN | PROVEN | OK |
| W5 | 96–102 | Uniform cancellation and positivity at the moving cutoff | PROVEN | PROVEN | OK |
| W6 | 60–71, 104–118 | Finite law, normalization, (5), (8), support reduction | PROVEN | PROVEN | OK |
| W7 | 122–129 | Four explicit tradeoffs | PROVEN | PROVEN | OK |
| W8 | 133–141 | Transform bounds and residue comparison (9) | PROVEN | PROVEN | OK |
| W9 | 143–166 | Circle average and boundary inequality (10) | PROVEN | PROVEN | OK |
| W10 | 168–177 | Lower bound in a band of moduli (11) | PROVEN | PROVEN | OK |
| W11 | 28–39, 181–186, 219–221 | Common law for varying profiles and limits of its scope | PROVEN | PROVEN | OK |
| W12 | 40–43, 188–197 | Necessary integral and exclusion of a fixed exponential rate | PROVEN | PROVEN | OK |
| W13 | 44, 199 | Improved score for each fixed nondecreasing sublinear profile | PROVEN | PROVEN | OK |

## Findings from the negative pass

### W1–W2. What the interval contributes

At line 52, “Indeed all positions with label $l$ lie in one residue class modulo $l$.” The label divides the integer at the position, so successive positions with that label differ by at least $l$. Their contribution to the score is at most $(A/T)(1+T/l)\min(1,l/T)\le 2A/T$. Full exponents of primes below $T$ give the divisibility test even for prime powers. Thus a score lower bound would give a label lower bound in the direction claimed. The comparison order is attributed as reported in the [problem notes](https://www.erdosproblems.com/461#additional-notes). The [earlier theorem](../divisor-marginals.md) and [its audit](skeptic-divisor-marginals-2026-12-26.md) support line 56.

### W3–W5. Uniformity in the growing parameter

At line 88, “We check nonnegativity separately because $a\log M=2K$ now grows with $T$.” Only the uniform estimates and finite identities from [the earlier proof, lines 33–92](../divisor-marginals.md#power-sum-estimates) are used. With $J(y)=y-Cy^s$, expanding $A(k)$ gives $\sum_{m\le M/k}\mu(m)J(M/(km))$. In the sum over multiples of $d$, the coefficient of $J(M/(dr))$ is $\sum_{m\mid r}\mu(m)$. In the second identity the omitted power sum contributes $x^{-a}\sum_{r\le x}r^{-s}\sum_{m\mid r}\mu(m)=x^{-a}$. The derivative and jump bounds give variation at most $2(U-1)+\lfloor U\rfloor-1\le3U$.

I checked [Lee and Leong, arXiv:2208.06141v5, Theorem 1.1 (10)](https://arxiv.org/html/2208.06141v5#S1.E10) against line 94, including the threshold, the factor $\log v$ and the position of $5.56$ inside the square root. Setting $t=\sqrt{\log v}$ reduces the required bounded factor to $t^{28}e^{-t/\sqrt{5.56}}$. This is bounded, and the finite initial range $v\ge2$ below the threshold is harmless. The reference is to the preprint.

At line 100 the lower endpoint in partial summation can use $P(x/U)$ because $P(\lfloor x/U\rfloor)=P(x/U)$. Each partial sum is bounded by $x$ times the displayed supremum, canceling the normalization $1/x$. The long-index part costs $O((\log x)^{-7})$ and the short-index part costs at most $(\log x)^{-6}$. For $x\ge e^{\sqrt\ell}$ the resulting $O(\ell^{-3})$ is smaller than $M^{-a}=\ell^{-2}$. Below this threshold $a\log x\le3K/\sqrt\ell\to0$. The fixed compact gap and the half bound then cover the entire remaining range.

### W6–W7. Probability, support and rates

At line 112, “The case $d=1$ proves normalization.” The nonnegative small masses contribute $1/d-CM^{-a}d^{-s}$ for $d\le M$ and zero above. The capped independent law contributes $CM^{-a}d^{-s}$ throughout. Support points use only allowed primes. For $d>M$, the triangle inequality gives $D_d\le (1-C)+C(e^{a\log(d/M)}-1)$, proving (5). The score of the small part is at most $2aM/T$. The other part has mass at most $\ell^{-2}$. The row $d=1$ ensures a nonzero dependence has both signs. Feasible moves in both directions force zero objective slope at the minimizer, so a move to the boundary proves the support claim.

All four cutoffs eventually lie in $[2,\ell]$. The strict inequality $T/d<R$ follows from $d>\lfloor T/R\rfloor$. For the first three choices the largest error multiplier is respectively at most $K^{2b}$, $\exp(o(K))$ and $e^{K/2}$, each absorbed by $O(K^2 e^{-K})$. The last case gives $(T/d)D_d\le12/100$, sufficient for the absolute probability bound. The four scores result by inserting $a\le3K/\ell$ in (5).

### W8–W10. Boundary zeros and discretization

At line 141 the uniform residue vector has zero first Fourier coefficient for $d\ge2$. The sum of absolute deviations is at most $E_d(w)$. The derivative bound uses $\sum_j w_j j/T\le1$.

At line 166, “Let $\rho\uparrow1$ through radii avoiding zeros.” Such radii exist by isolated zeros and compact exhaustion. The center value is strictly positive. After removing the interior zeros, a zero-free neighborhood of the closed disk exists by compactness. The logarithmic series of each zero factor converges uniformly on the circle because $|b|/\rho<1$. The truncated negative logarithms converge uniformly on each closed subarc away from the pole. Their nonnegativity permits both monotone limits, including at boundary zeros. The change of variables gives $d\theta/(2\pi)=H\,dx/(\pi(H^2+x^2))$.

At line 177, “Take $C_0=2\pi/\eta+1$.” The mass of the band is exactly $\eta$. Rounding changes the frequency by at most $x/(2d)\le x^2/T$. This is $o(H)$, and $H^2\exp(2\pi H/\eta)/T\to0$ under $H=o(\log T)$. The factor $1/2$ is absorbed once $H\ge\log2$.

### W11–W13. Quantifiers and limit order

At line 181 the choice $R=K/(8C_0)$ is independent of $B$, the profiles and the weights. The band begins at $R+1$, giving $h_T(R+1)\le K/4+2C_0+\log B$. Thus all nonexact rows have multiplier at most $e^{K/2}$ eventually. Exact rows contribute zero regardless of the size of their finite multiplier.

At lines 188–197 the argument fixes $Y$ first. Rounding down gives $T/d\ge x$ even at discontinuities of $h$. The error is uniformly absorbed on $[2,Y]$ because $B e^{-h(Y)}>0$. Applying (10) with $H=1$ gives the constant $2\pi^2$ after multiplication by $\pi$. The integrated constant term is bounded as $Y$ grows, including when $\log(2B)<0$. A positive linear profile has divergent integral.

The tail integral on $[x,2x]$ bounds $xh(x)/(1+4x^2)$ from above and tends to zero. For any nondecreasing sublinear profile the integer $\lceil AK\rceil$ qualifies for every fixed $A>0$ eventually. Thus $R/K\to\infty$, which makes both terms of the score bound $o(1/\ell)$. The earlier multiplier estimate still holds since $R\le\ell$.

## Positive pass and scope

The final lines 44 and 199 include the stronger sublinear-profile conclusion identified during review. They do not require (3) for the law construction. The distinction in line 219, “Even an absolute error at most $1/T$ alone does not force exactness when $d$ divides $T$,” has a direct witness. For even $T\ge4$, start with uniform mass on $1,\ldots,T$ and move the mass of $1$ to $2$. Only the tested marginal at $d=2$ changes, by exactly $1/T$. All others retain the floor-count bound, and the support respects both restrictions.

The [project statement](https://www.erdosproblems.com/461) and the related interval reductions do not supply the common translate or integral position counts required to promote W1. No remaining hedge, scope conflict or underclaim was found. The certificate covers the pen-and-paper arguments and makes no formalization claim.
