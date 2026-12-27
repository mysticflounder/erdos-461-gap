# Math Skeptic audit of sums over subsets of prime factors

**Target** [Sums over subsets of prime factors in Erdős Problem #461](../gap-escape-profile.md), 167 lines, SHA-256 `7a50954e86ea28415da3ad6282171a609b13217ba4e217c6feaed0b603234df9`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 17 groups, all confirmed in the reviewed version.

## Summary

**PROVEN (pen and paper).** Proposition 1 gives a power saving for the expected supremum in (2) under both laws. The estimate incorporates the indicator of a large number of points. It permits the center to depend on the full realization. The proof allows arbitrary integer starts of the progression, including a progression containing zero. The general lower bound in the [problem statement](https://www.erdosproblems.com/461) remains **CONJECTURED**.

## Claim ledger

Locations refer to the target. P means PROVEN by pen and paper and C means CONJECTURED.

| ID | Location | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | Preamble | Status of the uniform interval problem | C | C | OK |
| 2 | Proposition 1 | Both laws, arbitrary centers, endpoint conventions and uniform constants | P | P | OK |
| 3 | §1, (3) | Independent replacement on the lower interval and the residual process | P | P | OK |
| 4 | §1 | Conditional densities and derivative bounds | P | P | OK |
| 5 | §2 | Supremum inequality and vanishing moments for the derivative | P | P | OK |
| 6 | §2, (4) | Volume bound by descending selection of independent columns | P | P | OK |
| 7 | §2, (4) | Additional cancellation along a coordinate direction | P | P | OK |
| 8 | §3, (5) | Complement pairing and the weighted column bound | P | P | OK |
| 9 | §3, (6) | Common normal and antichain estimate | P | P | OK |
| 10 | §3, (7) | Chains of subspaces, conditional root and Poisson averaging | P | P | OK |
| 11 | §3 | Strict negative exponent for every span and the choice of parameters | P | P | OK |
| 12 | §4, (8) | Uniform error in the prime reciprocal sum | P | P | OK |
| 13 | §4 | Progression probabilities and the factorial moment cutoff | P | P | OK |
| 14 | §4 | Exact-set probabilities by truncated inclusion-exclusion | P | P | OK |
| 15 | §4 | Transfer to independent Poisson counts and control of coupling failures | P | P | OK |
| 16 | §4 | Matching on small intervals and the error after moving points | P | P | OK |
| 17 | Completion matrix | Scope of the three estimates and the external theorem | P | P | OK |

## Adversarial pass

**Groups 3–5.** On the interval in logarithmic coordinates the full intensity has mass $j-s$. There are $j-s-1$ smooth summands of mass one, so the residual mass is one for large $j$. Adding it independently changes the bound in (3) by at most a constant depending on $B$. Conditional on a count, the points in a smooth summand can be indexed by independent draws from its density. The sum over all subsets is invariant under this indexing. The compact support of $\rho$ stays away from zero, giving the stated derivative bounds after dilation. Integrating the derivative of $|G|^k$ and using Young's inequality proves the supremum bound. Integration by parts gives the first $m$ vanishing moments for $\psi'$ as well. Even $k$ and real test functions allow expansion into signed products before taking absolute values of the integrated terms.

**Groups 6–7.** At the end of processing indices at least $\ell$, exactly $r_\ell$ columns have been selected in addition to the diagonal. Thus a selected column of index $q$ accounts for $q-s$ in $\sum r_\ell$. The number of selected columns is at most $k-1$. With the remaining variables fixed, the parameter set mapping into a fixed support box has bounded diameter independently of the affine shift. This follows by applying a left inverse to differences of two points. Integrating the bounded densities over this set gives the first part of (4).

If a coordinate direction first becomes available at $\ell_0$ in descending order, it can be expressed using the diagonal and the columns selected down to that index. Take the corresponding argument as an affine coordinate, and keep all other arguments constant in that direction. The other parameters can be taken from a basis of the kernel of this argument's linear part. All linear changes come from finitely many matrices for fixed $k$. Extend the densities by zero before integrating over the whole coordinate line. The polynomial in the Taylor expansion then integrates to zero. Each of the $m$ derivatives in the remainder costs a further factor at most $e^{-\ell_0}$ up to a fixed constant, since only points of index at least $\ell_0$ move. This preserves all the factors used in the volume estimate. The projection needed for the integral of the remainder has bounded volume because the other test factors are fixed in that direction. There are at most $\ell_0$ indices with $d_\ell=1$.

**Groups 8–10.** Coordinate projection gives at most $2^{r+1}$ possible columns. Pairing complements halves the count of pairs, whose individual weight is at most $1+e^a$. When no coordinate vector lies in the span, the coordinate hyperplanes cut proper subspaces of the orthogonal complement. A normal avoiding their union turns the columns into an antichain by complementing the negative coordinates. Counting initial segments gives (6), including the factor $e^a$ for the largest weight. Along one chain there are at most $k-1$ strict dimension increases. Their locations and the possible spans give the stated polynomial number of chains.

The conditional $k$th root is taken before averaging over the counts. The two global penalties after the root and the count tilt contribute
$$
 \exp\left(-\frac{a(1-\epsilon)+1+\delta}{k}j\right).
$$
For each interior index the Poisson generating function contributes $\exp(e^{1/k}B(V_\ell)^{1/k}-1)$. There are fewer than $j$ indices, so allocating one unit of the global penalty to each only increases the bound. The remaining factor from $Z$ uses (3) at $B=e^{1/k}(1+z)$. These calculations give (7) with the stated loss $\exp(O_{k,a}(s+1))$.

**Group 11.** With the choices in §3, the coefficient at $u=0$ is at most $-3\delta/4$. At $u=1$ the loss $m$ suffices if $d=1$. For $d=0$ the decrease at $1-H/k$ is $H(2\log 2-1)$ in the coefficient of $1/k$, which exceeds $3(1+a)$ for the specified $H$. Convexity covers the intermediate ranks. For the remaining ranks, multiplying the last bound from (6) by $k$ gives $-\log k+O_{a,H}(1)+O((\log k)^2/k)$, tending to $-\infty$. Thus $k$ can be fixed before $\gamma$ is chosen. A sufficiently small $\gamma$ leaves exponential decay in $j$ even after the polynomial factor for chains. These choices are independent of $\xi$.

**Groups 12–14.** The unconditional estimate [NIST DLMF (27.12.5)](https://dlmf.nist.gov/27.12.E5) gives the prime-counting remainder $O(x\exp(-c_0\sqrt{\log x}))$. Partial summation yields (8) uniformly in the upper endpoint by bounding the error integral out to infinity. Under $p=\exp(Ax)$ the continuous measure becomes $dx/x$. The possible change at an endpoint is at most $O(1/v)$ in the notation of (8).

For any prescribed set of marked primes the coprimality of the progression step gives one class modulo the product of the primes. The probability differs from the reciprocal product by at most $1/N$ even if the progression contains zero. With $M=j^2$, the distinct part of the $M$th power of the reciprocal sum divided by $M!$ is bounded by $(e(j+O(1))/M)^M$. Also $MAD-\log N\le -AD^{1+\xi}/2$ eventually. These bounds justify the factorial moment estimate. The cap of $2j$ on the subset sizes is essential here. On $n\ge M$ each contributing subset is contained in some subset of size $M$, so $2^M\binom nM$ bounds the number of terms even for an exceptional row containing all primes.

For an exact set of size $r<M$ with $n-r$ further marks, the first omitted term in inclusion-exclusion has absolute value $\binom{n-r}{M-r}$. The partial binomial identity bounds the error by that term, including zero error for $n<M$. Summing first over sets of size $M$ costs at most $2^M$ choices for their subsets. The extra factor $2^M$ bounding the test on small configurations preserves the saving $\exp(-M\log j/4)$.

**Groups 15–16.** For the upper primes the summed errors from the first coupling are bounded by the tail of $\sum_{n\ge2}n^{-2}$ beyond $\exp(Ae^s)$. The second coupling costs $O_B(e^{11j-Bs})$, so $B\gamma>42$ suffices. The lower part remains independent and satisfies (3). In each coupled endpoint law the exponential moment $\mathbb E4^n$ is $O(e^{3j})$. Thus a failure probability $O(e^{-30j})$ costs $O_\psi(e^{-27j/2})$ by Cauchy–Schwarz. On success the count event is unchanged and corresponding subsets remain indexed identically. Each argument moves by at most $2j e^{-10j}$. The bound $\mathbb E2^n\ll e^j$ yields the claimed error uniformly over all centers.

## Positive pass and scope

**Groups 1, 2 and 17.** The integrated term estimate, Poisson estimate and progression estimate support the promoted labels. The proof uses the prime number theorem only for the arithmetic comparison. All estimates before that comparison already apply to the independent lower replacement satisfying (3). The order of choosing parameters gives the asserted uniformity for every smaller positive $\epsilon$. Either endpoint convention in (8) and the coprimality of $b$ suffice without any bound on $a$ or $b$ in the progression.

One useful consequence concerns restrictions on subset sizes. Write $G_{X,r}$ for the sum over subsets of exactly $r$ points. The same proof bounds the expectation in (2) with $G_{X,r}$ in place of $G_X$, uniformly for $(1-\epsilon)j\le r\le 2j$. Restricting the moment expansion to this size preserves the lower bound for its column weight, the counting upper bound, the cutoff estimate and the correspondence of index sets in the coupling. Consequently
$$
 \mathbb E\left[\mathbf1_{\{|X|\ge(1+\delta)j\}}
   \sum_{(1-\epsilon)j\le r\le 2j}\sup_t|G_{X,r}(t)|\right]
 \ll_{\delta,\xi,\psi} (2j+1)D^{-c}\ll_{\delta,\xi,\psi}D^{-c/2}.
$$
This allows choosing admissible sizes after observing the points and choosing a different center for each size. A further restriction depending on the identities of the selected points would need its own justification.

This review covers Proposition 1 and its inputs. The application to the normalized logarithmic gap requires separate arguments. No Lean formalization is asserted here.
