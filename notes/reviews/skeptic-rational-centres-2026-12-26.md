# Math Skeptic Audit of rational-centres.md

**Target** [docs/461/rational-centres.md](../rational-centres.md)

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 24 confirmed, 0 downgraded, 0 upgraded, 0 to restate, 0 to clarify, 0 strengthen candidates

**Reviewed version** 335 lines, SHA-256 `4b16baa2d629fb897cd3b081f67399159a55221d16561dea71caf53b547db74d`

## Summary

Theorems 1 and 2 and Corollary 3 are **PROVEN** by pen and paper. The unrestricted lower bound remains **CONJECTURED**.

The main risks in Theorem 2 are a moving prime interval, the variation of the character weight at large height and the extraction of a conclusion for individual primes. Theorem 1 needs a bound on collisions that remains uniform in the common modulus.

## Claim ledger

Line numbers refer to the target. P denotes **PROVEN** by pen and paper and C denotes **CONJECTURED**. Each row includes the intermediate claims in its indicated proof.

| ID | Lines | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | 5–13, 331, 335 | Unrestricted problem | C | C | OK |
| 2 | 19–28, 35–44 | Prime range, denominators, comparison with prior criteria and retained interval | P | P | OK |
| 3 | 62–79 | Reduction to few large radicals and uniform extra-prime mass | P | P | OK |
| 4 | 81–93 | Mass and size of extra products (5), smooth weight | P | P | OK |
| 5 | 107–122 | Character mean square (7), spacing and Fourier estimate | P | P | OK |
| 6 | 124–129 | Incomplete character sums (8) with an extra coprimality condition | P | P | OK |
| 7 | 133–146 | Change of variables, conductor split, principal term | P | P | OK |
| 8 | 148 | Error for small conductors | P | P | OK |
| 9 | 150–161 | Partial summation and the derivative in (10) | P | P | OK |
| 10 | 163–176 | Prefix mean, partition and Cauchy–Schwarz over intervals | P | P | OK |
| 11 | 94–103, 177–183 | Power saving and moment estimate (6) | P | P | OK |
| 12 | 46–55, 187–192 | Theorem 2, high radicals for individual primes outside exceptional reciprocal mass | P | P | OK |
| 13 | 56–58, 194–199 | Logarithmic convergence consequence, including selected intervals | P | P | OK |
| 14 | 203–222 | Diagonal, multiplier scales, zero determinant | P | P | OK |
| 15 | 224–229 | Coprime coefficients of (12), unit restrictions at primes dividing the determinant | P | P | OK |
| 16 | 231–237 | Progression steps for integral positions and prescribed prime classes, parameter length | P | P | OK |
| 17 | 239–250 | Local root counts and two-dimensional sieve bound (13) | P | P | OK |
| 18 | 254–258 | Large common divisors, including the sum over classes | P | P | OK |
| 19 | 260–281 | Compatible classes, two uses of the weighted progression bound | P | P | OK |
| 20 | 282–290 | Local factors, divisor sum, class and block summations proving (11) | P | P | OK |
| 21 | 30–35, 294–301 | Theorem 1 including uniformity in all admissible assignments | P | P | OK |
| 22 | 303–310 | Corollary 3 for lists of classes with varying moduli | P | P | OK |
| 23 | 318–329, 335 | Matrix dependencies, scope of both assignment rules and the use of classes in §5 | P | P | OK |
| 24 | 335 | Extension of Theorem 1 to arbitrary lists of size $T^\sigma$ | C | C | OK |

The open local Lean task at line 330 is bookkeeping. No mathematical assertion depends on a future formalization.

## Findings

### Negative pass

**Auxiliary primes and external input.** At lines 69–79, $z_q$ ranges between $\delta/h$ and $\sigma$. The integer $k$ thus belongs to a fixed finite set. Its product with $z_q$ lies between $1-2\delta$ and $1-2\delta+\sigma$. The lower endpoint is at least both $1/2+\delta$ and $\log b/\log T+\delta$. If the excluded mass failed to vanish, one fixed $k$ and a positive mass threshold would work on a subsequence. I checked [Lopez's Theorem 2 and proof](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex#L83-L93), including the separate small-model case. Its conclusion counts distinct radicals at least a constant times $T$, as required under the weaker assumption of §1. Divisibility of zero includes every prime, so $bn-a=0$ also contradicts that assumption. The [prime reciprocal formula](../gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) holds uniformly at both moving endpoints. The ratio $z_1/z_0$ stays bounded away from one.

**Counting with characters.** In lines 107–148 the moduli $e$ in (7) are coprime to $b$. Multiplication by $b$ permutes the reduced frequencies for each denominator. The Gauss normalization from [the single-centre argument](../large-denominators.md#1-character-estimates) costs $1/e$ after squaring, and orthogonality cancels the character count. Translating the $k$ interval keeps the polynomial degree at most $U/b$. Both residues in (9) are units by reduction and the exclusions in $\mathcal Q$. The support stays strictly inside the chosen interval even for negative $a$. For the principal character the density after inclusion-exclusion is $\varphi(d)/d$, as needed to cancel the normalization. For small nonprincipal conductors there are $T^{o(1)}$ divisor choices, and $P/T\le T^{-\delta}$ absorbs their cost.

**Large conductors.** In lines 150–183 the product character is nonprincipal by the Chinese remainder theorem. The bounds $be\le T^2$ and $l\le D<T$ suffice for (8). Integrating the variation of $mF'(ym)$ gives the derivative bound. For each interval of length at most $P/\Lambda$, integrating (10) leaves a factor bounded by $T^{o(1)}\sqrt{bE}$. Applying (7) at each prefix inside the integral avoids any estimate on a character-dependent maximizing prefix. Cauchy–Schwarz across the intervals costs a factor at most $\sqrt{2\Lambda}$ in the sum of the square roots of their counts. This gives the stated bound with $b\Lambda E+P/E$. After division by $T$ the cost is at most $T^{4\sigma-\delta/6+o(1)}$, which is $O(T^{-3\sigma})$.

**From moments to individual primes.** At lines 187–199 the estimates hold uniformly over all prime subsets. For the subset failing (4), the upper bound for the total count is $c_\delta T W$ while the lower bound is $2c_\delta T W-o(T)$. Thus $W=o(1)$. The primes in $d$ are distinct and smaller than $p$. For the final implication the [deficit argument](../selected-progressions.md#counting-on-one-progression-of-multiples) gives vanishing mean excess of $S$ above one. On $S>1+\sigma$ we have $S\le(1+1/\sigma)(S-1)$, covering even repeated incidences at a single position. Applying this to [selected quotient intervals](../rough-divisors.md#7-selection-of-shorter-intervals) still requires the assignment and height hypotheses.

**Counting pairs.** At lines 218–250, $W=0$ forces identical reduced fractions. Two distinct primes would then have product at least $PQ>2H_1$. Otherwise the coprimality conditions in (12) ensure the solution step is primitive. Integrality of $i$ costs a factor $t$ in the step since $(mv,t)=1$. The resulting step has order $J/J_*$ modulo $J$, with $J_*=(J,b,d)$, including when $J$ shares prime powers with both denominators. The parameter interval can be enlarged to length $X$ with $T^\delta\le X\ll T$. Thus neither counted prime can be a sieving prime. Outside $Jbd$, coincident roots of the two forms require a prime divisor of $Z$. At a prime dividing just one denominator and outside $J$, the other step is a unit. Two lost roots cost at most the square of the single-root loss, so (13) follows from the [upper sieve](../large-prime-lines.md).

**Common factors in (14).** At lines 260–281 the congruence in $r,s$ follows from (12) after division by $g$, with no division modulo $J$. For $\ell^A$ exactly dividing $J$, write $B_1,B_2$ for the exponents in $b,d$. When $B_1\le B_2$ and $B_2>0$, the condition on $gup$ fixes $u$ modulo $\ell^{\min(A,B_1)}$. Then $(b/t)s$ is a unit and fixes $v$ modulo $\ell^A$ given $u$ modulo $\ell^A$. Reversing the roles uses $gvq$ and $(d/t)r$ when $B_2<B_1$. The lift costs $\ell^{B_1+B_2}$. This supplies precisely the divisor $J_*$ in (14). For $\ell\nmid bd$ dividing $Z$, a factor $\ell\mid u$ would force $\ell=q>|u|$, and the same calculation applies to $v$ with $p$. This explains the extra factor $\varphi(F_0)/F_0$, including for $\ell\mid g$. All local counts include the empty products for $J=1$.

**Summation.** In lines 275–290 both steps $Jb,Jd$ divide $B$, and the lengths after division exceed a fixed positive power of $T$. The [weighted progression estimate (2)](../varying-intercepts.md#1-sieve-estimates) supplies two inverse factors of $\omega_B(Z)$. One cancels in (13). The other combines with $\varphi(F_0)/F_0$ to give $O(1/\omega_{bd}(Z))$. For an odd prime outside $bd$ of multiplicity $j$ in $|W|/t$, the local divisor sum is $1-(1-\ell^{-j})/(\ell-1)^2\le1$. At two it is bounded by two. The factors involving $J_*$ cancel, leaving the bound with $\varphi(J)^{-2}$. For $g>T^{\delta/4}$ even the crude bound after summing over classes costs only $O_L(T^{1-\delta/4+2\sigma+o(1)})$ per pair of blocks.

**Uniform conclusions.** At lines 294–310 failure of uniform constants gives examples with both the proposed radical threshold and the proposed fraction of distinct values tending to zero. Monotonicity then gives §1's hypothesis at every positive fixed threshold. A repeated radical divides the difference of two indices. Thus the high radicals are all distinct, and (11) contradicts the positive mass via Cauchy–Schwarz. For two listed moduli, the least common multiple is at most $T^\sigma$. Prime-power reduction of units is surjective, so the two lift counts cancel the numerator $\varphi(J)^2$ against the sieve bound. The large-$g$ exponent above still saves more than $\sigma$, covering $\varphi(M_j)\varphi(M_k)\le T^\sigma$.

### Positive pass

The proof establishes the stronger hypothesis variant of (4) already stated in §1, with $L T^\sigma$ centres as in §4. It also proves (11) without any smallness assumption on $f$. Corollary 3 captures the variation of moduli that the pairwise proof permits. These conclusions survive shared factors between $J$ and the denominators. I found no proof covering arbitrary choices from $T^\sigma$ centres throughout the full range of Theorem 1. The [affine-band theorem](../affine-band.md) concerns a narrower prime range. The [single-centre theorem](../large-denominators.md) needs positive mass at one fraction.

## Weasel words

No unresolved reasoning is hidden by a hedge.

## Scope conflation

Theorem 2 counts incidences on a sequence with few labels. Its reciprocal-mass conclusion also needs the logarithmic convergence hypothesis. Theorem 1 and Corollary 3 obtain the linear lower bound subject to explicit restrictions on the assignments.

## Lean sorry graph

No Lean proof is invoked. The review uses the paper argument of Lopez. The local formalization remains open.

## Underclaims

None outstanding. The weaker hypothesis for (4) is explicit in §1.

## Strengthen candidates

None established beyond the stated scope. Without the class restrictions the pair estimate loses both class savings and does not give (11) for an arbitrary growing list.

## Label drift

The promotion changed the three result labels and the seven pending rows. The proof text retained its mathematical content. The final version clarifies the sieving range and the scope of the local Lean task.

## Required before CERTIFIED

Nothing outstanding. I verified the promoted file hash and rendered the proof to MathML with Pandoc warnings treated as errors.
