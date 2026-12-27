# Varying intercepts for large primes in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement and notes](https://www.erdosproblems.com/461)

The unrestricted linear bound is **CONJECTURED**. Let $T\ge2$ and $n\ge0$ be integers. Write $P$ for powers of two and $P(p)$ for the unique $P$ with $P\le p<2P$. Take a subset $\mathcal B$ of the primes in $[\sqrt T,T)$. For each $P$ choose arbitrary real $\alpha_P,b_P$ with $|b_P|\le CT$ for a fixed $C\ge1$. Suppose for each $p\in\mathcal B$ an integer $r_p$ satisfies
$$
 |r_p-\alpha_Pp-b_P|\le C,\qquad P=P(p). \tag{1}
$$

**Theorem 1 (PROVEN, pen and paper).** Let $H(i)=\#\{p\in\mathcal B:p\mid i-r_p\}$ on $1\le i\le T$.

1. For any sequence of sets $E$ of $o(T)$ positions, $\sum_{i\in E}H(i)=o(T)$ uniformly in the choices above.
2. If $\sum_{p\in\mathcal B}1/p\ge\kappa>0$ and $r_p\equiv-n\pmod p$ for all selected primes, then at least $cT$ distinct values of $R_T(n+i)=\prod_{p<T,\ p\mid n+i}p$ are at least $cT$, for some $c=c(C,\kappa)>0$ and all sufficiently large $T$. Hence $f(n,T)\ge cT$.
3. For fixed $0<\delta<1/4$ restrict $\mathcal B$ to $[T^{1/2+\delta},T^{1-\delta}]$. For fixed $0<\eta<1$ put
   $$
   H_*(i)=\#\{p\in\mathcal B:p\mid i-r_p,\ |i-b_{P(p)}|\ge\eta T\}.
   $$
   Then $\sum_{1\le i\le T}H_*(i)^2\ll_{C,\delta,\eta} T$.

The [common-intercept proof](large-prime-lines.md) treats $b_P$ independent of $P$. Its collision argument uses a strip through the origin. With different intercepts the strip translates. It can contain a single line with many prime pairs even when the strip through the origin of the same width would contain none. We separate the slopes according to the size of a rational approximation denominator. For large denominators we count the short integer vectors nearly parallel to the strip. For small denominators we use the arithmetic of the translated line directly.

## 1. Sieve estimates

All logarithms are natural. Implicit constants may depend on $C,\delta,\eta$. Use the elementary prime estimates of [Lemma 6.1 and its proof](logarithmic-atom.md) and the [upper sieve (1)](large-prime-lines.md) with an absolute $0<c_0<1/100$. For an interval of length $X\ge2$, forbidding $\nu(\ell)\le2$ classes at each odd prime $\ell\le X^{c_0}$ leaves at most
$$
 \ll X\prod_{3\le\ell\le X^{c_0}}(1-\nu(\ell)/\ell)
$$
integers. Write $w(N)=\prod_{\ell\mid N}(\ell-1)/(\ell-2)$ for $N\ne0$, over odd primes, and $w_M(N)$ for the same product excluding primes dividing $M$. We have $w(N)\ll\log\log T$ for $1\le|N|\le T^{10}$. In fact primes up to $(\log T)^2$ give this bound by the reciprocal prime sum, and the $O(\log T)$ larger prime factors contribute a bounded product.

Put $D_0=(\log T)^{10/c_0}$. We use a weighted form of the sieve for an interval $I$ of length $X$. Let $M,N\ge1$, $N\le T^{10}$, $s\mid M$ positive, and let $N'$ be the product of primes dividing $N$ but not $M$. If $Y=X/s\ge D_0$, then
$$
 \sum_{\substack{y\in I,\ y\equiv a\bmod s,\ (y,N')=1\\0<|y|\le T^{10}}}w_M(y)
 \ll \frac{Y}{w_M(N)} . \tag{2}
$$
To prove this, expand $w_M(y)=\sum_{t\mid y,(t,M)=1}a_t$, where $a_t=\prod_{\ell\mid t}1/(\ell-2)$ for odd squarefree $t$ and zero otherwise. We have $\sum_t a_t/\sqrt t<\infty$ by its Euler product and $\sum_{t\le T^{10}}a_t\ll\log T$ by the product over primes up to $T^{10}$. Terms with $t>\sqrt Y$ contribute
$$
 \le \sum_{\sqrt Y<t\le T^{10}}a_t(Y/t+1)\ll Y^{3/4}+\log T,
$$
since $(s,t)=1$. Otherwise discard $t$ sharing a prime with $N'$. The remaining $y$ run through one class modulo $st$. Sieve its index avoiding one class for each odd prime dividing $N'$ up to $Y^{c_0/2}$. The interval length is $Y/t\ge\sqrt Y$. Since $Y^{c_0/2}\ge(\log T)^5$, larger prime factors of $N'$ have bounded total weight. Also $(1-1/\ell)(\ell-1)/(\ell-2)=1+O(\ell^{-2})$. Thus the count is $O((Y/t)/w_M(N))$. Summation over $t$ proves (2), including the tail by the bound for $w_M(N)$.

We use also the elementary estimate that an integer $1\le N\le T^{10}$ has $O_\epsilon(T^\epsilon)$ divisors for each fixed $\epsilon>0$. For a prime power $p^j$ we have $j+1\le2^j\le p^{j\epsilon/10}$ for $p\ge2^{10/\epsilon}$. For each of the finitely many smaller primes the ratio $(j+1)p^{-j\epsilon/10}$ is bounded independently of $j$. Multiplication gives the estimate.

## 2. Splitting the blocks

We prove part 3 first, with fixed $\delta,\eta$. For each dyadic block $[P,2P)$ meeting $\mathcal B$, choose coprime integers $a,d$ with
$$
 B=D_0^4(\log T)^{10},\qquad
 1\le d\le P/B,\qquad |d\alpha_P-a|\le2B/P. \tag{3}
$$
Pigeonholing the fractional parts of $j\alpha_P$ for $0\le j\le\lfloor P/B\rfloor$ and reducing the fraction supplies these integers. Split the hits into four parts according as $d>B$ or $d\le B$, and according to the sign $\sigma$ of $i-b_P$. The square of the sum is at most four times the sum of their squares. We can count ordered pairs in the same part throughout. The diagonal costs $\sum_{p\in\mathcal B}(T/p+1)\ll T$.

Consider distinct primes $p\in[P,2P)$ and $q\in[Q,2Q)$, with both blocks meeting the restricted $\mathcal B$. Define
$$
 K=T/P,\qquad H=T/Q,\qquad A=PQ/T.
$$
The number $H$ here is a scale, distinct from the function $H(i)$. We have $K,H\ge T^\delta$, $A\ge T^{2\delta}/4$ and $AKH=T$. As $pq>T$, a pair $p,q$ can hit together at most once. Unless stated otherwise, we prove a bound $O(T/(\log T)^2)$ for each ordered block pair. There are $O((\log T)^2)$ such pairs.

## 3. Both denominators large

Suppose both denominators in (3) exceed $B$. A hit pair gives $i=r_p+jp=r_q+kq$ for integers $j,k$. By (1) and the restriction on distance from the intercepts,
$$
 J=\sigma(j+\alpha_P)\asymp K,\quad L=\sigma(k+\alpha_Q)\asymp H,\quad
 |Jp-Lq-W|\le2C,\qquad W=\sigma(b_Q-b_P). \tag{4}
$$
In particular there are $O(KH)$ candidate pairs $j,k$.

Fix one such pair and choose a nonzero integer vector $(u,v)$ minimizing
$$
 \lambda=\max(|u|/P,|Ju-Lv|).
$$
As in [§2 of the common-intercept proof](large-prime-lines.md), sublevel sets are bounded and $\lambda\ll A^{-1/2}$ by taking $1\le u\le\lfloor P/\sqrt A\rfloor$ with $Ju/L$ within $1/\lfloor P/\sqrt A\rfloor$ of an integer. We may take $u,v$ positive since $J,L$ are both large and positive. They are coprime by minimality. Choose a dyadic number $D$ with $D\le A\lambda<2D$, now allowing $D<1$. Then
$$
 D\ll\sqrt A,\quad u\ll HD,\quad v\ll KD,\qquad
 m=uq-vp,\quad |m+uW/L|\ll D. \tag{5}
$$
Indeed $u\le P\lambda$ and $Lv=Ju+O(\lambda)$. Multiplying the strip condition in (4) by $u$ gives $|Lm+uW|\le p\lambda+2Cu$. The determinant satisfies $|m|\ll T^2$, and $u<p,\ v<q$ because $D/A\ll A^{-1/2}$. Thus $(m,uv)=1$. We may charge at most one pair per $j,k$ for $m=0$, by coprimality of $p,q$.

For fixed $m\ne0$, the integer solutions are $(p_0+ut,q_0+vt)$ with $t$ integral. By the $p$ range or the strip condition, according as $u/P=\lambda$ or $|Ju-Lv|=\lambda$, these $t$ lie in an interval of length $\ll A/D$. Enlarge to length $X=C_1 A/D$ with a fixed $C_1$. Then $X\gg\sqrt A$ and $X\ll P$ since $\lambda\ge1/P$. The target primes exceed $X^{c_0}$. At odd primes $\ell\nmid uvm$ the two linear forms forbid two distinct residue classes, and at every other odd prime at least one class is forbidden since $(u,v)=1$. The sieve in §1 bounds the count by
$$
 \ll\frac{A}{D(\log T)^2}w(uv)w(m), \tag{6}
$$
using $\prod_{3\le\ell\le X^{c_0}}(1-2/\ell)\asymp(\log T)^{-2}$.

If $D\ge D_0$, apply (2) to $m$ with $M=s=1$, $N=uv$ on the interval of (5), enlarged to length $C_2D$ with $C_2\ge1$. This cancels the factor $w(uv)$ in (6), giving $O(A/(\log T)^2)$ for each $j,k$. For all such $j,k$ the contribution is $O(T/(\log T)^2)$.

### The short vectors for smaller $D$

Take $D<D_0$. For each $j,k$ the count from (6) summed over nonzero $m$ is
$$
 \ll\frac{A\log\log T}{(\log T)^2}(1+1/D), \tag{7}
$$
since $w(uv)w(m)=w(uvm)$ and (5) allows $O(1+D)$ determinants. We count how many $j,k$ give this scale.

Put $U=HD,\ V=KD$. There are no such pairs unless $U,V\gg1$. For given $u,v$ the bound $|Ju-Lv|<2D/A<1/2$ determines $ju-kv$ uniquely if a solution exists, so the step $(v,u)$ gives at most
$$
 \ll 1+\min(K/v,H/u)\ll 1+\sqrt{KH/(uv)}
$$
possible $j,k$. Also $\|\alpha_P u-\alpha_Q v\|_{\mathbb R/\mathbb Z}\le 2D/A$. For fixed $v$ there are only $O(1+U/B)$ possible $u$. Indeed (3) gives
$$
 \|a u/d-\alpha_Q v\|_{\mathbb R/\mathbb Z}
 \ll D/A+UB/(dP).
$$
Thus at most $O(1+dD/A+UB/P)$ classes modulo $d$ contribute, each at most $O(1+U/d)$ times. Their product is $O(1+U/B)$ by $B<d\le P/B$, $U=PD/A$ and $DB/A=o(1)$.

If $U\ge B$, summing the bound on $j,k$ over $v\ll V$ and these $O(U/B)$ possible $u$ gives
$$
 \ll UV/B+\sqrt{KH}\sqrt{U/B}\sqrt V
 = KH(D^2/B+D/\sqrt B).
$$
Here the sum of $u^{-1/2}$ on any set of $O(U/B)$ positive integers is $O(\sqrt{U/B})$. If $V\ge B$, the approximation on the $Q$ block gives the same count by interchanging $u,v$. There are $O(\log T)$ values of $D$ since $D>A/(2P)=1/(2H)$. From (7) the combined contribution when $\max(U,V)\ge B$ is at most
$$
 \ll\frac{T}{(\log T)^2}
 (\log T)\log\log T\,(D_0^2/B+D_0/\sqrt B)
 \ll\frac{T}{(\log T)^2}.
$$

If $U,V<B$, use all $u\ll U,v\ll V$ to bound the number of $j,k$ by $O(KH(D^2+D))$. Here $D<1$ since $K,H\ge T^\delta$. This costs $O(T\log\log T/(\log T)^2)$ per scale by (7). Since $1\ll U,V<B$, for each $P$ there are only $O(\log B)$ choices of $Q$ by $P/Q=U/V$, and for each pair only $O(\log B)$ possible $D$. The total over these exceptional scales and block pairs is
$$
 \ll T\frac{(\log B)^2\log\log T}{\log T}=o(T).
$$
The $m=0$ charges cost $O(KH)$ per block pair, absorbed because $A\gg T^{2\delta}$. This completes the large-denominator case.

## 4. Both denominators small

Take the approximants $a/d$ and $a'/e$ from (3) with $d,e\le B$. Use $i=r_p+jp=r_q+kq$ and put
$$
 m=dj+a,\qquad l=ek+a',\qquad c=di-mp,\qquad c'=ei-lq.
$$
Here $m,l$ may be negative. Define
$$
 F=1+P|d\alpha_P-a|/d,\qquad G=1+Q|e\alpha_Q-a'|/e,
$$
so $1\le F,G\le1+2B$. The line hypotheses imply
$$
 |c-d b_P-(d\alpha_P-a)p|\le Cd,\qquad
 |c'-e b_Q-(e\alpha_Q-a')q|\le Ce. \tag{8}
$$
Thus $|c-db_P|\ll dF$ and $|c'-eb_Q|\ll eG$. Also $|m|\asymp dK,\ |l|\asymp eH$ because $|i-b_P|,|i-b_Q|\ge\eta T$ and $B=o(T)$. We have $(m,d)=(l,e)=1$, so $(c,d)=(c',e)=1$ since $p,q>B$ for large $T$. By counting full periods, the number of possibilities for $c$ is $O(F\varphi(d))$ and for $c'$ is $O(G\varphi(e))$, with $\varphi$ Euler's totient.

For fixed $c,c'$, (8) restricts $p,q$ to intervals of lengths $O(P/F),O(Q/G)$. Indeed for $F\ge2$ the slope in (8) gives length at most $2CP/(F-1)$, and for $F<2$ use the full block. The argument for $q$ uses $G$. The two intervals have a second consequence. Eliminate $i$ to obtain
$$
 e m p-d l q=W,\qquad W=d c'-e c. \tag{9}
$$
For fixed $m$, the formula $l=(e m p-W)/(d q)$ places $l$ in an interval of length $O(eH/\min(F,G))$. Varying $p$ at fixed $q$ costs $O(eH/F)$ using $|m|\ll dK$, and varying $q$ at fixed $p$ costs $O(eH/G)$ using $|W|\ll deT$. If $W=0$, (9) forces $p\mid d l q$, impossible for $p\ne q$ as $|l|\ll B T^{1/2-\delta}<p$ and $p>d$. Hence take $W\ne0$.

### Counting along one line of solutions

Put $t=(d,e)$ and $g=(m,l)$, where greatest common divisors are positive. Write $m=gu$, $l=gv$, so $(u,v)=1$ and $(g,de)=1$. Then
$$
 (e m,d l)=tg,\quad tg\mid W,\qquad
 (e/t)u p-(d/t)v q=Z,\quad Z=W/(tg). \tag{10}
$$
The first identity uses $(e/t,d/t)=1$, $(u,d)=(v,e)=1$ and $(u,v)=1$. At primes $\ell\nmid de$ dividing $Z$, neither $u$ nor $v$ can be divisible by $\ell$. For instance $\ell\mid u$ would imply $\ell\mid q$ by (10) and $(u,v)=1$, impossible as $0<|u|\ll B T^{1/2-\delta}<q$. The same argument with $p$ treats $v$.

For fixed $m,l,c,c'$ the solutions of (10) have steps $((d/t)v,(e/t)u)$ in $p,q$. To have an integer $i$ we need $mp+c\equiv0\bmod d$. Its left side advances by $m(d/t)v$ at each step, so the allowed parameters, if any, are one class modulo $t$ since $(mv,t)=1$. Restricting to them gives steps $d v,e u$ in $p,q$. The prime intervals above and the sizes of $|m|,|l|$ restrict the new integer parameter to an interval of length at most
$$
 X=C_3 A g/(de\max(F,G)) \tag{11}
$$
for a fixed sufficiently large $C_3$. We have $X\ge T^\delta$ for large $T$ since $d,e,F,G$ are bounded by fixed powers of $\log T$. Also $g\le |l|\ll eH$ gives $X\ll P$, so $p,q>X^{c_0}$.

Apply the sieve in §1 to these two linear forms. At $\ell\nmid de$ the two forbidden classes are distinct unless $\ell\mid uvZ$, by (10), and at least one class is forbidden since $(u,v)=1$. At $\ell$ dividing exactly one of $d,e$, at least one class is forbidden because $(u,d)=(v,e)=1$. At $\ell$ dividing both we allow all classes. The cost of losing one of the two forbidden classes at an odd prime is $(\ell-1)/(\ell-2)$, and that of losing both is $\ell/(\ell-2)\le((\ell-1)/(\ell-2))^2$. Thus the prime pair count is bounded by
$$
 \ll \frac{A g}{de\max(F,G)(\log T)^2} w(d)w(e)w_{de}(Z)w_{de}(u)w_{de}(v). \tag{12}
$$

### Summing over $g,m,l$

For fixed $c,c'$ the part with $g>T^{\delta/4}$ is negligible. In fact the number of $m,l$ divisible by $g$ is $O((dK/g)(eH/g))$ since both are nonzero. Use (12) with all five weights bounded by $O(\log\log T)$. Summing over divisors $g$ of $|W|/t$ costs
$$
 \ll \frac{T(\log\log T)^5}{(\log T)^2}\,
 T^{-\delta/4}\sum_{g\mid |W|/t}1
 \ll T^{1-\delta/8}
$$
by the divisor bound of §1. The polylogarithmic number of $c,c'$ can be absorbed into this saving.

For $g\le T^{\delta/4}$ satisfying (10), $u$ occupies one class modulo $d$ by $gu\equiv a\bmod d$. For each fixed $u$, $v$ occupies one class modulo $e$ by $gv\equiv a'\bmod e$. The size of $m$ puts $u$ in an interval of length $O(dK/g)$. The interval for $l$ after (9) puts $v$ in an interval of length $O(eH/(g\min(F,G)))$. Enlarge both intervals to these lengths with fixed sufficiently large constants. On dividing the lengths by $d,e$ respectively we get quantities larger than $D_0$ since $K,H\ge T^\delta$ and $F,G\ll B$.

Apply (2) first to $v$ for each $u$ and then to $u$, with $M=de$ and $N=|Z|$. The required coprimalities were verified after (10). All integers used here have absolute value at most $T^{10}$ for large $T$, by the displayed bounds on the variables. We obtain
$$
 \sum_{u,v}w_{de}(u)w_{de}(v)
 \ll\frac{KH}{g^2\min(F,G)w_{de}(Z)^2}.
$$
Substituting in (12) and summing $g$ yields at most
$$
 \ll\frac{T w(d)w(e)}{de FG(\log T)^2}
 \sum_{\substack{g\mid |W|/t\\ (g,de)=1}}\frac{1}{g\,w_{de}(W/(tg))}. \tag{13}
$$
The divisor sum is at most two. Its local factors at primes dividing $de$ are one. At an odd prime $\ell\nmid de$ with $\ell^j$ exactly dividing $|W|/t$ and $j\ge1$, the local factor equals
$$
 \frac{\ell-2}{\ell-1}\sum_{r=0}^{j-1}\ell^{-r}+\ell^{-j}
 \le (1-\ell^{-j})+\ell^{-j}=1.
$$
At two the local factor is at most $\sum_{r\ge0}2^{-r}=2$.

Finally $\varphi(d)w(d)/d\ll1$, by the convergent product of the factors $1+O(\ell^{-2})$ from §1, and the same bound holds for $e$. The counts of $c,c'$ in (8) now give $O(T/(\log T)^2)$ on summing (13). This proves the required bound for every pair of blocks with both denominators small. Together with §3 and the initial splitting it proves part 3.

## 5. Consequences for smooth components

For the fixed exponent range in part 3 the number of hits omitted from $H_*$ is at most $\sum_{p\in\mathcal B}(2\eta T/p+1)\ll\eta T+T^{1-\delta}$ by counting a single residue in each interval about its own intercept. On $E$ the retained hits contribute at most $O_{\delta,C,\eta}(\sqrt{T|E|})$ by part 3 and Cauchy–Schwarz. Divide by $T$, let $T$ tend to infinity and then let $\eta$ decrease to zero. This proves part 1 in that range.

The discarded prime ranges $[\sqrt T,T^{1/2+\delta})$ and $(T^{1-\delta},T)$ contribute at most
$$
 T(\log(1+2\delta)-\log(1-\delta)+o(1))
$$
hits on the whole window by [Lemma 6.1](logarithmic-atom.md) and $\pi(T)=o(T)$, as in [§8 of the common-intercept proof](large-prime-lines.md). Sending $\delta$ to zero proves part 1.

For part 2, choose $\delta$ small enough in terms of $\kappa$ so the remaining reciprocal mass is at least $\kappa/2$ for all sufficiently large $T$. We use the implication established in [§§4–7 of the common-intercept proof](large-prime-lines.md). We specify its hypotheses here because the theorem stated there assumes a common intercept.

* In §4 of that proof the use of Theorem A is precisely that for the retained prime set, $o(T)$ exceptional positions carry $o(T)$ hits. Part 1 gives this for every subset, including the smaller exponent interval selected there. The other estimates in §4 concern prime ranges, congruences and the rational agreement theorem, independently of the intercepts.
* In §5 the argument begins by adjusting lifts on the block $[P,2P)$ using its intercept $b$. Use $b=b_P$ for this block. For a subinterval with left endpoint $p_0$ and length at most $P/(16(C+1))$, changing the slope by the nearest integer to $(T/2-b_P)/p_0-\alpha_P$ and changing each lift by that integer times $p$ puts the representatives in $[0,T]$. The line then takes values between $T/4$ and $3T/4$ since $p/2=o(T)$ and $|T/2-b_P||p/p_0-1|\le T/16$. The lifts differ from it by at most $C$. The remainder of that section needs only $O_C(1)$ such lines per block, each of slope $O_C(T/P+1)$. The assignment to integer segments and the admissibility argument are internal to each block with bounds uniform in the block.
* The distribution estimate in §6 deals with a single segment. The comparison and transfer in §7 use the same segment count $O_C(P/\lfloor\sqrt P\rfloor)$ in each block. Thus the lower bound on the total weight of surviving pairs and the count of positions with an additional prime apply. They contradict (6) of that proof along any sequence on which the radical conclusion fails.

This gives at least $cT$ distinct radical values at least $cT$. The squarefree kernel of $s_T$ is $R_T$, proving part 2.

**Corollary 2 (PROVEN, pen and paper).** Each block may have up to a fixed number $L$ of lines satisfying the same bounds, with each prime assigned to one line. The constants may also depend on $L$. Indeed, index the lines within each block by $1,\ldots,L$. Part 1 follows by summing the $L$ estimates and part 3 by Cauchy–Schwarz over the indices, using the assigned intercept for each prime. For part 2 keep one index with reciprocal mass at least $\kappa/L$ and apply Theorem 1.

## 6. Completion matrix

The argument is by pen and paper. The formalization rows are separate tasks.

| Obligation | Statement | Label | Status | Evidence |
|---|---|---|---|---|
| V1 | Elementary prime sums | PROVEN (paper) | ✅ done | [Lemma 6.1 and its proof](logarithmic-atom.md) |
| V1L | Lean counterpart of the prime estimates | | ⬜ open | {{NEEDS_RESEARCH}} |
| V2 | Upper sieve | PROVEN (paper) | ✅ done | [Common-intercept proof, §1](large-prime-lines.md) |
| V2L | Lean counterpart of the upper sieve | | ⬜ open | {{NEEDS_RESEARCH}} |
| V3 | Weighted progression sieve and divisor bound | PROVEN (paper) | ✅ done | §1 |
| V4 | Split into denominator ranges and two signs | PROVEN (paper) | ✅ done | §2 |
| V5 | Translated strips and determinant estimates | PROVEN (paper) | ✅ done | §3, (4)–(7) |
| V6 | Counting short vectors with large approximation denominators | PROVEN (paper) | ✅ done | §3 |
| V7 | Integer coefficients, solution steps and local sieve factors | PROVEN (paper) | ✅ done | §4, (8)–(12) |
| V8 | Sum over common divisors and translated centers | PROVEN (paper) | ✅ done | §4, (13) |
| V9 | Second moment and small-set estimate | PROVEN (paper) | ✅ done | §§2–5 |
| V10 | Rational agreement input | PROVEN (paper) | ✅ done | [Lopez, Theorem 1](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex) |
| V10L | Lean counterpart of rational agreement | | ⬜ open | {{NEEDS_RESEARCH}} |
| V11 | Complete prime exponential sums | PROVEN (published proof) | ✅ done | [Cochrane–Pinner, Theorem 1.1](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf) |
| V11L | Lean counterpart of the complete sum bound | | ⬜ open | {{NEEDS_RESEARCH}} |
| V12 | Segment distribution and transfer to radical values | PROVEN (paper) | ✅ done | [Common-intercept proof, §§4–7](large-prime-lines.md) |
| V12L | Lean counterpart of the transfer | | ⬜ open | {{NEEDS_RESEARCH}} |
| V13 | Verification of the transfer hypotheses and part 2 | PROVEN (paper) | ✅ done | §5 |
| V14 | Linear bound for arbitrary starts | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |
| V15 | A bounded number of lines per block | PROVEN (paper) | ✅ done | §5, Corollary 2 |

## 7. Remaining question

The estimates use a line approximation with bounded error on each block of the selected primes. The first remaining question is whether a positive reciprocal mass of arbitrary residues admits comparable control of the hits on small sets. A second is how to obtain the additional prime in the last step without long segments of representatives.
