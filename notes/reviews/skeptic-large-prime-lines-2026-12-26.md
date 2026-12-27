# Math Skeptic Audit of large-prime-lines.md

**Target** [docs/461/large-prime-lines.md](../large-prime-lines.md)

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 18 confirmed, 0 downgraded, 0 upgraded, 0 to restate, 0 to clarify, 0 strengthen candidates

## Summary

Theorem A, Theorem B and Corollary C are **PROVEN** by pen and paper. The central checks were the length of a determinant line when the minimizing vector is very short, the cost of full periods in the Fourier estimate, and the order of limits in the endpoint extension. The unrestricted assertion remains **CONJECTURED**. The theorems of López and Cochrane–Pinner are cited inputs. I checked their statements and the substitutions used here.

## Claim ledger

Line numbers refer to the target. P denotes **PROVEN** by pen and paper, including published paper inputs. C denotes **CONJECTURED**. Intermediate claims carry the labels of their entries in §9.

| ID | Lines | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | 5–13, 278 | Unrestricted bound | C | C | OK |
| 2 | 15–19, 33–37, 265 | Lifts preserve hits, product threshold, prime estimates | P | P | OK |
| 3 | 41–56, 271 | Upper sieve (1), truncation and remainder | P | P | OK |
| 4 | 58–74, 271 | Coprime weighted sum (2) | P | P | OK |
| 5 | 78–101, 272, 282 | Strip, primitive vector, scales and determinant constraints | P | P | OK |
| 6 | 103–110, 272 | Sieve on one line and summed bound (4) | P | P | OK |
| 7 | 114–130, 273 | Uniform moments (5), multiplicities and residual weights | P | P | OK |
| 8 | 21–24, 132, 273 | Theorem A, second moment away from the intercept | P | P | OK |
| 9 | 25, 134–136, 273 | Theorem A, incidences on small sets and the smooth-part case | P | P | OK |
| 10 | 140–149, 267, 269 | Agreement, complete sums and uniform exclusion | P | P | OK |
| 11 | 151–176, 274 | Product sizes and the mixed expectation (6) | P | P | OK |
| 12 | 180–188, 274, 282 | Cover by segments and admissible reciprocal weight | P | P | OK |
| 13 | 192–209, 275 | Complete periods and interval completion in (8) | P | P | OK |
| 14 | 211–217, 275 | Fourier weights and discrepancy (7) | P | P | OK |
| 15 | 221–235, 276 | Comparison model and variance (9) | P | P | OK |
| 16 | 237–243, 276 | Transfer and cost of failed parameters | P | P | OK |
| 17 | 27, 245–249, 276 | Theorem B, many large radicals and the bound for smooth parts | P | P | OK |
| 18 | 29, 253–257, 277 | Corollary C, both endpoint extensions | P | P | OK |

## Findings

### Negative pass

**Claims 1–2.** Changing an integer lift by a multiple of its prime preserves divisibility. The product threshold in the comparison uses distinct primes. In [Lemma 6.1](../logarithmic-atom.md#6-from-exponent-lists-to-windows) the prime-power tail of the factorial expansion is bounded by a convergent sum times $u$. Partial summation gives the logarithmic prime sums and the fixed-window limit. The latter needs an error tending to zero when subtracting endpoints. The $O(1)$ error for $\sum 1/p$ alone would be insufficient.

**Claims 3–4.** The sieve support is closed under taking divisors. Inversion at $1$ gives $\sum_r\mu(r)^2 h(r)/G=1$. After diagonalization the quadratic form is $\sum_r h(r)/G^2=1/G$. There are at most $R^2$ pairs, with weights at most $R^2$ and counting error at most $R^2$ each. In the full product each prime occurs with probability $\nu(\ell)/\ell$, so Markov bounds the mass above $R$ by $24c_0+o(1)<1/2$. This gives the required lower bound on $G$ and the error $R^6=X^{1/2}$ is absorbed. In (2) the large divisors cost at most $C_1D^{3/4}\sum_t a(t)/\sqrt t$. Below $\sqrt D$ the sieve reaches $D^{c_1}$ for large $D$, and including any $t$ sharing a prime with $N$ only enlarges the upper bound. All products defining $w$ omit $2$.

**Claims 5–6.** The common intercept cancels in the strip, and the distance assumption gives both positive scales after a common choice of sign. Pigeonholing to denominator $\lfloor H\sqrt A\rfloor$ gives both components of the norm $O(A^{-1/2})$. Neither coordinate vanishes for large $T$. For a prime divisor of $u$, reduce $m$ to $-vp$, and for a prime divisor of $v$ reduce it to $uq$. Primitivity and $u<p$, $v<q$ prove coprimality. The key length bound uses $m\ne0$ to force $A\lambda\gg1$ even when $D=1$. The zero determinant contributes at most one pair. Each other determinant gives one progression, with either the abscissa interval or the strip controlling its length. The two roots modulo an odd prime are distinct off $uvm$. At a divisor of $uvm$ one can retain at least one forbidden class. Applying (2) to both signs cancels the small prime factors of $w(uv)$.

**Claims 7–9.** The exponent in (5) satisfies $s/\ell=O(1)$ for $\ell>Z$ and $s\sum_{m>Z,\,m\ge2}m^{-2}=O(1)$. For each fixed vector the norm bound fixes the difference $ju-kv$ because its allowed interval has length below one. Summing the two parts of the multiplicity bound against the moment gives $O(KHD^2+KHD)$, using $w_{>Z}(uv)\le w_{>Z}(u)w_{>Z}(v)$. The exponential tail in $s$ makes the sum over dyadic $D$ finite. Bounded weights are counted once per $(j,k)$, avoiding an extra logarithm. The identity $AKH=T$ pays for the block count. The near-intercept first moment has a constant independent of $\eta$. Taking the limit in $T$ first and then in $\eta$ yields the uniform small-set assertion. Repetition of a smooth part exceeding $T$ would force divisibility of a nonzero difference of absolute value below $T$.

**Claim 10.** I checked [López, Theorem 1](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex) against the agreement corpus (handle `7NN3TR`). Its conclusion concerns distinct radicals at scale $T$. The failure sequence therefore excludes every fixed positive threshold uniformly over the allowed reduced coefficients. I checked [Cochrane and Pinner, Theorem 1.1](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf) in the author manuscript, equations (1.7), (1.12) and (1.13). With nonzero reciprocal and linear coefficients the simple pole gives $L=2$, the polynomial gives $M=1$, and the characteristic divides neither degree nor pole order. There are two terms of modulus at most $\sqrt q$. At zero linear coefficient inversion gives $-1$.

**Claims 11–12.** The fixed exponent interval has positive weight along a subsequence. The choice of $h$ gives $1-x-\gamma-a<ha\le ha'\le1-x-\gamma+a$. Inserting one more small prime still leaves the exponent below one, so the first mixed moment with $h+1$ slots is bounded by the divisor count. Theorem A handles the small-set term before $U$ is sent to infinity. For the lift change the rounding error costs at most $p/2$ and the slope variation at most $T/16$, leaving space for the error $C$. The runs cost $O(P/R+w)$ per line, and $w\le R$ with $R^2\le P$. In reducing the agreement coefficients, the removed gcd divides $w$. Every prime outside $w$ dividing $N$ therefore survives the reduction. The denominator is at most $\sqrt T$ and the numerator has polynomial height independent of $n$. Each $p$ uses one assigned segment, so the uniform loss is multiplied by a bounded reciprocal sum.

**Claims 13–14.** The identity $w(n+F(k))=du(k)+N$ supplies the reciprocal coefficient. Both $wQ$ and $N$ are units modulo $e$. At $q\mid(l,e)$ the full untwisted factor has magnitude $q-1$ and the twisted one costs at most $q$. At the other primes the corresponding bounds are $1$ and $2\sqrt q$. Multiplication over the squarefree modulus gives the two bounds in (8), with full periods charged at most $(R/(Qe))g_l$ up to a fixed factor. Only the residual interval costs the completion logarithm. In the second Fourier expansion, multiples of $d'\mid e$ retain total nonzero weight $O(\log(2e)/d')$. Weighting by $g_l$ costs at most one such logarithm per divisor, and $\sqrt{g_l}\le g_l$. After both class sums and division by $R$, the two powers before logarithms are at most $T^{-\delta+13.1\gamma}$ and $T^{-\delta+23.6\gamma}$. Both allow (7).

**Claims 15–16.** The model shares the residue at a given prime across all rows. Since $M<z$ and $z\nmid e$, that prime cannot hit two distinct rows. Upon expanding powers, disjoint prime sets factor and any overlap between two rows gives zero joint expectation. This proves the covariance sign even for the squares. The fourth moments control the diagonal and the omitted primes affect the means by $O(T^{-2\gamma})$. At most four slots are required in the squared deviation. Collapsing repeated primes makes the modulus squarefree and coprime to $e$. The term count permits the loss $T^{12\gamma}$ because $\delta/3-12\gamma>0.8\gamma$. The unit test in (7) retains every assigned prime. Summing failures over the $O_C(P/R)$ segments, then weighting by $1/(pe)$, costs $O(T^{-0.8\gamma}\log T)=o(1)$.

**Claim 17.** The sign points inward from the chosen lift. The displacement is positive in magnitude and less than $2peM\le T/4$. Each fixed pair gives distinct positions, and $M\gg T/(pe)$. The lower bound for $Z_1$ and upper bound for $Z_2$ give a positive fraction with an extra prime. The prime ranges are disjoint, so $pez$ divides the radical and exceeds $T$. Every pair at a given position is counted by the binomial expression in (6). Its expectation is consequently bounded below by a positive multiple of the surviving reciprocal weight. This contradicts (6). The squarefree kernel map gives the asserted consequence for $f$.

**Claim 18.** For fixed $\delta$ the contribution of both margins to the first moment divided by $T$ is at most $\log(1+2\delta)-\log(1-\delta)+o(1)$. The $+1$ errors cost $\pi(T)/T=o(1)$ by the Chebyshev estimate in Lemma 6.1. For incidences take the upper limit first, then shrink $\delta$. For the radical conclusion fix $\delta$ using $\kappa$ before taking $T$ large. This leaves at least $\kappa/2$ reciprocal weight.

### Positive pass and underclaims

I checked the project’s [progression criterion](../progression-criterion.md), the separate [overlap analysis](../progression-overlap.md), the [prime and moment estimates](../logarithmic-atom.md) and the local proof inventory for a stronger result covering the same assertions. The progression theorem itself assumes $p\le\sqrt T$. Here the new proof supplies the estimate above that threshold. The first-moment endpoint extension is included in Corollary C. Its error estimate gives no corresponding second-moment estimate on the discarded ranges. I found no supported label upgrade or omitted strengthening within the stated scope.

## Scope conflation

At line 282 the roles of the common intercept and the individual segment covers are distinct. If intercepts vary by block the determinant may be close to a shifted center. The inference from $m\ne0$ to $A\lambda\gg1$ then lacks the bound in line 99. This audit covers a common intercept. Theorem B and the corresponding part of Corollary C also require the congruences and the reciprocal mass lower bound.

## Weasel words

No unsupported proof transition or hedge found.

## Lean sorry graph

The target makes no Lean-backed claim. The three open formalization entries are separate from the paper results.

## Label drift and required changes

The final labels at lines 21, 27, 29 and 271–277 match the evidence. No base commit was supplied. No changes are required for certification.
