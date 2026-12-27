# Math Skeptic Audit · Erdős #461 Jordan sampling

- **Target** [docs/461/jordan-sampling.md](../jordan-sampling.md)
- **Date** 2026-12-26
- **Verdict** CERTIFIED
- **Claims audited** 11 confirmed, no label changes required. All PROVEN entries below are pen-and-paper results.

## Claim ledger

| ID | Target lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| Q | 5–13, 185 | Uniform lower bound in the original question | CONJECTURED | OK |
| P1 | 13, 65, 176 | Earlier comparison and elementary prime estimates | PROVEN | OK |
| J1 | 21–25, 65–95, 177 | Divisor identity, uniform Jordan sums and normalization | PROVEN | OK |
| J2a | 27–32, 95, 178 | Relative exponential tail including the last atom | PROVEN | OK |
| J2b | 32–35, 97, 178 | Coupling and both strict cutoffs | PROVEN | OK |
| J3 | 36–40, 99, 179 | Distinct counts in the two marginals | PROVEN | OK |
| J4a | 42–48, 103–124, 180 | Exact inversion and coefficient bound | PROVEN | OK |
| J4b | 42–54, 126–133, 180 | Cost of reweighting, extending and counting marked positions | PROVEN | OK |
| J5 | 50–55, 135–147, 181 | Tail of the coefficients, (3) and the choice of parameter | PROVEN | OK |
| J6 | 57–61, 151–170, 182 | Converse for the full range of integer moments | PROVEN | OK |
| C | 185 | Fixed-cutoff implication under the small distinct-count assumption | PROVEN | OK |

## Negative pass

- **Q and P1.** The [earlier comparison, Lemma 4](../large-parts.md#1-a-bound-on-visits-to-each-scale) controls every residual interval to additive error $O(1/A)$. In [the gap note, Lemma 2](../gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap), the binomial estimate controls the floor error in the factorial expansion. Partial summation of the bounded error in the first prime sum gives the reciprocal sum used here. Splitting at $\sqrt z$ gives $\pi(z)\ll\sqrt z+z/\log z$. These inputs do not settle Q.
- **J1.** The prime-power telescoping includes $J_s(1)=1$, and switching the divisor and multiple sums gives $Z=\sum_{d\le T}J_s(d)M_d$. The logarithm of the product in line 77 is at most $O(1)+\max(0,\log(s\log x))$ for $x>1$. In the exact prime-power expansion one may drop the coprimality restriction after extracting $1-p^{-s}$. The two ranges of $u=s\log x$ are covered by $\min(1,u)(1+u)\le2u$. The upper-half estimate sums geometrically, with $J_s(2),J_s(3)=O(s)$. The floor error at $d=1$ vanishes and $1\le x/\lfloor x\rfloor<2$, preserving the relative error even near $x=1$.
- **J2a.** For $x=Te^{-u}$ the numerator is $T x^s(1+O(s))+O(s x^{1+s})$. Since $x\le T$, the second error is at most a constant times $s$ times the main term. The normalizer is at least $T^{1+s}/(1+s)$. At $u=\log T$ the probability is exactly $T/Z$.
- **J2b.** At $X_i\le T$ the initial mass is $(X_i/T)^s/T$. Its deficit costs at most $G_A$ after summing those rows. The omitted last multiple and the at most two multiples of $dM_d>T/2$ cost $O(s)$ together by (5) and $1/T\le s$. This includes $M_d=1$. On each retained pair $d\mid X_i$ excludes a prime equal to $T$, and $X_i/d<M_d$ excludes one equal to $M_d$. The two marginal bounds are $1/T$ and $J_s(d)/Z$ since $Z\le T^{1+s}$.
- **J3.** All occurrences of a parent label $x\le T$ can use only divisors of $x$, of total weight $x^s/T^{1+s}\le1/T$. Larger labels retain no mass. For a fixed divisor each retained child label $y$ corresponds to exactly one parent label $dy$. Thus the same weighted count can be compared with both targets. The shortfall at each label is bounded by the unused mass at its chosen representative, and the representatives within either marginal are distinct.
- **J4a.** For positive $x$, first sum over divisors of $x/D_A(x)$. In the remaining sum put $m=dk$. The coefficient of $d^sF_d$ is $\sum_{k\mid D_A(x)/d}\mu(k)$, which vanishes except at $d=D_A(x)$. This keeps repeated prime factors and covers the empty product. The absolute coefficient sum uses squarefree $k$, and $\log((1+y)/(1-y))\le4y$ on $[0,e^{-1}]$.
- **J4b.** Before inversion coefficients are applied the actual measure is positive and dominated by its extension. The original loss is at most $\rho+bG_A$ since $1-e^{-bg/A}\le b\min(1,g/A)$ on the retained rows. Reference reweighting and total mass rounding cost $O(s)$. For each individual term $F_d$ the compatible residue has period $th_d/\gcd(t,h_d)$. Independence of $V$ gives the reference bin weight $L/T$. With $P=HK$, the range $2\le t\le T/P$ costs $O(sP^{-s})$ when nonempty. Each higher dyadic range costs $O(s)$, and at most $O(1+\log P)$ are needed. The $t=1$ term is at most $T^{-1/2}$ for $P\le\sqrt T$, and otherwise $s\log P\ge1/2$.
- **J5.** For $t\le T$ the ratio of the translated count to the reference count is at most two. At $t\mid U$ the coefficient bound is at most $e^{4Y}$ and the weights sum to $(U/T)^s$. The prime tail is bounded by a constant times $e^{-b}/(A(1-e^{-s}))\ll e^{-b}/b$. The exponential expansion has nonnegative coefficients, allowing the reciprocal divisor bound without independence of the hits. At $\lambda=b e^b/2$ the logarithm of the moment bound is $O(e^{b/2}/b)$, absorbed by the negative term $-\lambda$ for large $b$. For bounded $b$ use the moment at $\lambda=4$. The choice in line 55 is admissible since $z\ge1/A$.
- **J6.** The new coupling preserves both marginals. Off the mismatch set and $\{X>T\}$ the reference residual dominates $S+g$, with $\mathbb E Y-\mathbb E S\le O(1)$ by the prime sums and the integrable logarithmic gap of $U$. On $X>T$ the clipped positive gap vanishes. In the moment expansion the product of distinct primes in any term is at most $e^{rA}\le T$, so repeated indices and the endpoint are covered by the same factor of two. At $\lambda=\log(2r)$ the $r$th root of the moment generating function is bounded absolutely. Hölder gives the exponent $1-1/r$, and the resulting bound absorbs the separate mismatch probability.
- **C.** For fixed $A$, each label at least $Te^{-A}$ occurs at most $1+e^A$ times by divisibility as in the [threshold criterion](../logarithmic-atom.md). Thus $1-G_A\le(1+e^A)f(n,T)/T$. This conditional statement does not assert the existence of a sequence with $f(n,T)/T\to0$.

## Positive pass

The residual law states a relative estimate through the atom at $d=1$. The comparison allows both observations to depend on the rough integer, and it retains the free parameter as well as the optimized bound for small $z$. The converse uses all integer moments permitted by the divisibility count. The [selection theorem](../rough-divisors.md#7-selection-of-shorter-intervals) gives control relative to $\log T$ under failure of Q. The conclusion at fixed $A$ uses the small distinct count alone. No Lean result enters these arguments. Line 183 tracks an open formalization.
