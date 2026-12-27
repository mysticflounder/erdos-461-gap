# Math Skeptic audit of piecewise affine representatives for Erdős #461

**Target** [Piecewise affine representatives for large primes](../piecewise-lines.md), 278 lines, SHA-256 prefix `f783f3329fb4c101`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 20 groups, all confirmed. No outstanding corrections or label changes.

## Summary

Theorem 1, Lemma 2 and Corollary 3 are **PROVEN** by pen and paper. The uniform lower bound for unrestricted starts remains **CONJECTURED**. The proof gains a factor $N^{-2}$ per pair of pieces. For very short vectors it uses a reciprocal estimate that requires the integer being approximated to be nonzero. For small denominators the two interval lengths control the number of intercepts and the number of admissible prime pairs. Both arguments retain enough saving when summed over the pieces.

## Claim ledger

The stated and supported labels agree. The completion matrix in lines 268–278 repeats the principal claims.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 5–13 | Unrestricted lower bound for Erdős #461 | CONJECTURED | OK |
| 2 | 13, 17–36 | Earlier scope and examples of piecewise lines | PROVEN | OK |
| 3 | 40–56 | Small values of the numerator and choice of derivative order | PROVEN | OK |
| 4 | 58–66 | Differenced derivative and second derivative estimate | PROVEN | OK |
| 5 | 68–72 | Reversal of differences and counting near integers | PROVEN | OK |
| 6 | 76–90 | Refinement, sign split, diagonal and summation required in (5) | PROVEN | OK |
| 7 | 92, 121–125, 207–231 | Sieve, weighted progressions and divisor estimates | PROVEN | OK |
| 8 | 96–113 | Candidate indices, minimizing vector and (7) | PROVEN | OK |
| 9 | 115–129 | Determinant, prime pairs at fixed determinant and (9)–(10) | PROVEN | OK |
| 10 | 133–155 | Large coordinate ranges for $D<D_0$ | PROVEN | OK |
| 11 | 159–171 | Short coordinate ranges and use of Lemma 2 | PROVEN | OK |
| 12 | 175–195 | Small denominators, intercepts and exclusion of $W=0$ | PROVEN | OK |
| 13 | 197–212 | Primitive equation, integer parameter and sieve (13) | PROVEN | OK |
| 14 | 214–218 | Large common divisor estimate after summing intercepts | PROVEN | OK |
| 15 | 220–231 | Two weighted sums and the Euler factors | PROVEN | OK |
| 16 | 27–33, 233–240 | Second moment and small sets of positions | PROVEN | OK |
| 17 | 242–246 | Contradiction sequence and uniform loss of rational agreement | PROVEN | OK |
| 18 | 248–256 | Lifts and polynomial covering | PROVEN | OK |
| 19 | 34, 258–262 | Large distinct radicals and smooth labels | PROVEN | OK |
| 20 | 264–266 | Endpoint ranges in Corollary 3 | PROVEN | OK |

## Adversarial-negative pass

### Scope and reciprocal estimate

**1–2.** The [varying-intercept result](../varying-intercepts.md) allows a fixed number of lines per block. Here the many pieces are intervals, a restriction used in (8), in counting possible $k$ and in estimating the ranges in §5. Constant integer representatives satisfy (1) directly. For the smooth example the tangent error is at most $(N/P)^2(P/N)^2/2=1/2$. The floor costs at most one and the tangent intercept satisfies the stated bound. None of these hypotheses is automatic for arbitrary starting points.

**3.** When $M=|W|/X$ is small, a solution has $|m|\ge1$ and hence $|m|\le 2M/c_1$ eventually. The allowed interval for $t$ has length $O(XT^{-\delta/2}/|m|)$. Summing lengths and one rounding error per integer gives line 49, which is enough since $X\ge T^{\delta/2}$. The case $W=0$ has no solutions. For larger $M$, $X^{k_0-1/2}\ge T^{3-\delta/4}$ dominates $hM\ll T^2$. The derivative has magnitude $k!h|W|/(x+s)^{k+1}$. For $k>2$, minimality gives $hM X^{-k}>X^{-3/2}$, stronger than needed. At $k=2$ the lower bound uses $M>T^{\delta/4}\ge X^{\delta/4}$.

**4.** Each forward difference can be written as an integral of the derivative over the positive step. The translated arguments stay in the original interval. Constant sign prevents cancellation and the product of step lengths is at most $R^{k-2}\le X^{1/8}$. Thus $X^{-2+\delta/4}\le\Theta\le X^{-3/8}$. The range of $G'$ crosses $O(1+X\Theta)$ unit intervals. Within each, the lower derivative bound on $G'$ gives total length $O(\Theta^{-1/2})$ near the endpoints. On the remaining portion the increments $G(t+1)-G(t)$ are monotone averages of $G'$. The cotangent identity bounds the reciprocal denominator and its total variation by $O(\Theta^{-1/2})$. Summation by parts, omitting a boundary integer when necessary, gives the asserted sum bound. The two terms are $O(X^{13/16})$ and $O(X^{1-\delta/8})$.

**5.** After extension by zero the averaged translate sum has support of length $O(X+R)=O(X)$. Expanding the Cauchy–Schwarz bound leaves the diagonal $O(1/R)$ and the largest normalized correlation. Taking at most $k_0-2$ square roots permits the stated $\sigma$. The squared exponential sum detects (3) because all $J$ phases approach one uniformly there. Its diagonal costs $O(JX)$ and its nonzero differences cost $O(J^2 X^{1-\sigma})$. After division by $J^2$, the relative error is $O(T^{-\delta/4}+T^{-\delta\sigma/2})$. This proves Lemma 2 with $\rho=\delta\sigma/4$ uniformly in the shift, including very short final differenced intervals.

### Reduction and sieve inputs

**6.** The common refinement has at most $2N$ pieces per block. The pigeonhole approximation with $\lfloor P/B\rfloor$ and subsequent reduction preserves (4). The two denominator types and two signs suffice since the square of the sum is at most four times the sum of their squares. This avoids requiring a bound on mixed pairs. The diagonal costs $O(T)$ by [the reciprocal prime estimate](../upper-bound.md#sizes-of-the-parameters), also given for fixed exponent ranges in [Lemma 6.1](../logarithmic-atom.md#6-from-exponent-lists-to-windows). Distinct primes give at most one hit in common because their product exceeds $T$. There are $O(N^2\log^2 T)$ ordered pairs of pieces, so (5) suffices. The lower bounds on $H,K,A$ follow from the dyadic endpoints.

**7.** I checked the [upper sieve](../large-prime-lines.md#1-an-elementary-upper-sieve) and [its weighted form](../varying-intercepts.md#1-sieve-estimates). In the upper sieve the quadratic form is $1/G$ by the triangular identities. The counting error is $O((X^{1/12})^6)=O(\sqrt X)$. The logarithmic mean for the unrestricted product is at most $2c_0\log X+O(1)$, so the retained mass up to $X^{1/12}$ exceeds half for large $X$. This gives the claimed sieve for arbitrary interval translates. For two forbidden classes throughout, partial summation of $\sum_{\ell\le x}(\log\ell)/\ell=\log x+O(1)$ gives the required factor $O(1/\log^2 X)$.

In the weighted form, the expansion over squarefree $t$ has $\sum a_t/\sqrt t<\infty$. The terms $t>\sqrt Y$ contribute $O(Y^{3/4}+\log T)$, absorbed by $Y/w_M(N)$ for $Y\ge D_0$. For $t\le\sqrt Y$ the index has length $Y/t\ge\sqrt Y$, so the sieve reaches $Y^{c_0/2}\ge(\log T)^5$. The remaining prime factors of an integer up to $T^{10}$ cost a bounded product. In the same range the Euler product gives $w(m)\ll\log\log T$ and the prime-power estimate in the cited proof gives $T^{o(1)}$ divisors uniformly. The symbol $N$ in the weighted estimate denotes its exclusion parameter.

### Large denominators

**8.** Subtracting the intercept leaves magnitude between $\eta T$ and $(1+C)T$ before the bounded lift error, so $J,L$ are positive at their indicated scales. Fixing $j$, the variation in $(Jp-W)/q$ is $O(H/N)$ using the two piece widths and $|W|\le 2CT$. The rounding error fits because $H\ge T^\delta\gg N$. This leaves $O(KH/N)$ index pairs, independently of the sizes of the slopes. Since $P/N=HA'$ and $Q/N=KA'$, the pigeonhole choice has $M_0\asymp H\sqrt{A'}$ and both terms of the minimum are $O(1/\sqrt{A'})$. A zero coordinate or opposite signs would violate this bound. Dividing a nonprimitive vector by its gcd improves the minimum. For a positive minimizer, $A'\xi\ge1/H$ and (7) follows. In particular $u/P,v/Q\ll D/A\ll1/(N\sqrt{A'})$.

**9.** Expanding $Lm$ gives $(Ju-Lv)p-uW+O(u)$. Replacing $p$ by the left endpoint costs at most $\xi P/N$, giving a range of length $O(D)$ after division by $L$. A prime common to $m,u$ would divide $p$, impossible as $0<u<p$. The argument with $m,v,q$ is identical. If $m=0$ then $p\mid u$ because $p\ne q$. At fixed $m$, the parameter along $(u,v)$ has length $O(1/\xi)$ using the constraint attaining the maximum. Thus $\sqrt{A'}\ll X\ll P/N$, $\log X\asymp\log T$, and the primes being counted exceed the sieve cutoff. The two forbidden classes coincide only at primes dividing the determinant when both steps are units. A prime dividing one step leaves the other step a unit. This gives (9).

For $D\ge D_0$ the exclusion parameter in the weighted sieve is $uv$, with modulus and weight subscript both one. The resulting factor $1/w(uv)$ cancels the first weight in (9). Each index pair has one chosen minimizing vector and one scale, so summing costs $O((KH/N)A'/\log^2 T)$ without an extra logarithm. For $D<D_0$, the coprimality already checked gives $w(uv)w(m)=w(uvm)\ll\log\log T$ since $0<|uvm|\ll T^4$. Counting $O(1+D)$ possible determinants yields (10).

**10.** At $D<D_0$, $2D/A'<1/2$ gives at most one integer $ju-kv$ for a given vector. Along $(v,u)$ there are $O(1+\min(K/v,H/u))$ index pairs. The rational approximation for $\alpha$ counts at most $O((1+dD/A'+UB/P)(1+U/d))$ choices of $u$ for each $v$, since multiplication by $a$ permutes residues modulo $d$. Here $D/A'=NU/P$, $B<d\le P/B$ and $UB/P=BD/A=o(1)$. The product is $O(1+NU/B)$, including its cross term $NU^2/P$. When $U\ge B$ the constant is absorbed. Summing the inverse square roots over the permissible integers gives the bound in lines 144–148. If $V\ge B$ the second slope supplies the estimate with the roles exchanged.

Multiplication by (10) and division by the target in (5) leave at most the factors in lines 151–154. The two exponents of $T$ before logarithms satisfy
$$
 2\lambda-\delta/20\le-3\delta/100,\qquad
 3\lambda/2-\delta/40\le-\delta/100 .
$$
They absorb the dyadic scale count, both powers of $D_0$ and the remaining logarithms.

**11.** When $U,V<B$, using $p<2P$ directly in the determinant identity gives error $O(ND)$, with $ND\le T^{\lambda+\delta/20-\delta}\le T^{-94\delta/100}$. The parameter along $(v,u)$ makes $L/u$ a translate of an integer after reversing orientation if necessary. Its scale $H/u$ is at least a constant times $T^{19\delta/20}$ and at most $T$. The numerator is bounded by $2CT$ and $-m$ is nonzero, so Lemma 2 applies uniformly even if the intercepts coincide. Since $D<1$, only $O(1)$ determinants occur per index pair. The unsieved count is $O(A'/D)=O(A'K/v)$. Multiplying by $(H/u)T^{-\rho}$ and summing over both coordinates and scales gives $O(T^{1-\rho}\log^3 T/N)$. Relative to (5) the error is $O(T^{\lambda-\rho}\log^5 T)=o(1)$.

### Small denominators

**12.** We have $N\le F,G\ll B$. The errors $|d\alpha-a|,|e\beta-a'|$ are negligible compared with $dK,eH$, giving $|m|\asymp dK$, $|l|\asymp eH$. Also $c=dr_p-ap$ is coprime to $d$. Its interval has length $O(d+P|d\alpha-a|/N)=O(dF/N)$, with $F/N\ge1$ to cover the incomplete period. Thus there are $O(\varphi(d)F/N)$ choices. For $F>2N$ the slope bounds the length in $p$ by $2CP/(F-N)$, and otherwise the piece alone suffices. The same reasoning applies to $c',q$. In $l=(emp-W)/(dq)$ the two variations cost $O(eH/F)$ and $O(eH/G)$. Vanishing $W$ would require $p\mid dl$ even though $0<|dl|\ll T^{1/2-\delta+2\delta/20}<p$.

**13.** The coprimalities in (12) give $\gcd(em,dl)=tg$ and a primitive equation. An odd prime outside $de$ dividing both $u$ and $Z$ would have to equal $q$, excluded by $0<|u|\ll B T^{1/2-\delta}<q$. The argument for $v,p$ is the same. In the initial parametrization $mp+c$ advances by $m(d/t)v$, whose gcd with $d$ is $d/t$ since $(mv,t)=1$. This leaves one parameter class modulo $t$ when solutions exist. With steps $dv,eu$ the length bound is a constant times $Ag/(de\max(F,G))$. Its lower bound is $\gg T^{2\delta-3\delta/20}$, its upper bound $O(P)$ follows from $g\le|l|$, and the target primes exceed $X^{c_0}$.

Outside $de$ the determinant of the two affine expressions has absolute value $|tZ|$. Away from $uvZ$ both forbidden classes are distinct. At a prime dividing only $d$ the step $eu$ is a unit, and at a prime dividing only $e$ the step $dv$ is a unit. Losing both classes at a common odd prime costs $\ell/(\ell-2)\le((\ell-1)/(\ell-2))^2$, paid for by the two weights. This gives (13).

**14–15.** For $g>T^{\delta/4}$, counting nonzero multiples costs $O(dK eH/g^2)$. Since $0<|W|\ll deT$, the divisor bound and the five weights cost only $T^{o(1)}$. Summing over $c,c'$ leaves
$$
 \ll T^{1-\delta/4+o(1)}de\min(F,G)/N^2
 \ll T^{1-\delta/10+o(1)}/N^2 .
$$
This fits (5). In the other range, $g$ is a unit modulo $d,e$, giving the stated single classes. The lengths after division by the respective periods are at least constant multiples of $T^{3\delta/4}$ and $T^{7\delta/10}$. These exceed $D_0$ and all weight arguments lie in the required polynomial range. With weight subscript $de$ and exclusion parameter $|Z|$, each application of the weighted estimate saves a factor $w_{de}(Z)$. The dependence of the inner interval on $u$ is harmless since the bound is uniform in its translate.

One factor $w_{de}(Z)$ remains in the denominator after substitution. Primes dividing $de$ contribute one to the resulting divisor sum. At each other odd prime, the local coefficient before $1-\ell^{-j}$ is $\ell(\ell-2)/(\ell-1)^2\le1$, and the prime two contributes at most two. Finally $\varphi(d)w(d)/d$ and $\varphi(e)w(e)/e$ are bounded since the odd local factors are $1+O(1/\ell^2)$. The two counts of intercepts thus leave precisely the $N^{-2}$ in (5).

### Consequences and dependencies

**16.** The piece and block counts now give (2). Cauchy–Schwarz on $E$ contributes $O_{\delta,C,\eta}(\sqrt{T|E|})$. Each omitted residue class contributes at most $2\eta T/p+1$ near its own intercept. Summing and taking $T$ large with $\eta$ fixed leaves relative cost $O_\delta(\eta)$, which then tends to zero.

**17–19.** The diagonal sequence at thresholds $1/j$ has $o(T)$ distinct radicals above every fixed positive multiple of $T$. The [López input in the progression criterion](../progression-criterion.md#2-proof-strategy-and-inputs) gives distinct large radicals with uniform constants for a fixed positive reciprocal mass, numerator exponent and lower prime exponent. Thus any failure of uniform convergence in lines 242–246 contradicts that sequence on a subsequence. I used the statement checked in the [earlier audit](skeptic-progression-criterion-2026-12-26.md#inputs-and-reduction).

The lift adjustment preserves every residue. Its error from $T/2$ is bounded by $|T/2-b||p/p_0-1|+p/2=o(T)$ on a refined piece. Approximating the new slope gives bounded integer intercept variation on each $R$-term segment. The segment count fits because $NR^2\le T^{\lambda+\delta/4}\le P$ for large $T$. Singletons give constant polynomials and two selected points bound the slope by $T$. Thus the denominator is one, the abscissa step is at most $R\le\sqrt T$, and the coefficients are at most $T^2$. The length exponent $\delta/8$ lies strictly between zero and $\delta/4$. The constant factor in the covering count is absorbed by every fixed positive slack.

I checked [the proof of the selected-progressions estimate](../selected-progressions.md#counting-on-one-progression-of-multiples), especially lines 70–91, and its [audit](skeptic-selected-progressions-2026-12-26.md). Through (2) its only use of $f/T\to0$ is the uniform exclusion of rational agreement in line 74. The nonempty covering sets have polynomially bounded parameters, and reducing the coefficients preserves the required divisibility outside the primes of the denominator. The uniform estimate just proved supplies exactly that exclusion. The distribution and moment estimates, exceptional reciprocal weight and fixed-prime Hölder argument require no further smallness of $f$. This provides the stated hits on the original interval. Their radicals exceed $T$ and cannot occur twice since a common radical divides the index difference. Hence these positions are $o(T)$ in number, contradicting part 1 and the positive prime mass. Each smooth label determines its radical, giving the bound for $f$.

**20.** The endpoint prime ranges contribute at most $\log(1+2\delta)-\log(1-\delta)+o(1)$ in reciprocal weight. For a prescribed mass $\kappa$ one fixed $\delta$ leaves at least $\kappa/2$, so a positive power depending only on $\kappa$ suffices. For the small-set conclusion the subpower allowance works for each fixed interior range. The endpoint hits divided by $T$ are bounded by the omitted reciprocal mass plus $\pi(T)/T$, where the latter term tends to zero. Taking the upper limit first and then shrinking $\delta$ proves Corollary 3.

## Adversarial-positive pass

I compared the [common-intercept](../large-prime-lines.md), [varying-intercept](../varying-intercepts.md) and [selected-progression](../selected-progressions.md) proofs. The final text includes the stronger conclusion about distinct large radicals and both endpoint consequences. The many-line assumption uses a partition into intervals. An arbitrary assignment among a growing number of lines would not give the two piece lengths used in (5). The full-range small-set conclusion permits subpower growth, while the positive-power assertion on the full range uses a fixed lower bound on the prime mass. None of the arguments provides such structured representatives for every starting point.

## Scope and required changes

The review checks the new analytic estimates directly and the applications of the previously audited inputs. It does not reprove the external theorems used by those inputs. There is no Lean or computational premise. No unsupported hedge, scope change or label drift remains. No changes are required before certification.
