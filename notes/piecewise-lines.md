# Piecewise affine representatives for large primes in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement and notes](https://www.erdosproblems.com/461)

The unrestricted lower bound remains **CONJECTURED**. The [varying-intercept theorem](varying-intercepts.md) permits a fixed number of lines per dyadic block. Here the line can change at a power of $T$ different breakpoints. The [selected-progressions theorem](selected-progressions.md) supplies many hits with large smooth component separately for each prime. We bound the overlaps of these hits on the original interval.

## 1. Statement

Fix $0<\delta<1/4$, $C\ge1$. Put $N=\lfloor T^\lambda\rfloor$, where $\lambda>0$ is specified below. Let $\mathcal B$ be any set of primes in $[T^{1/2+\delta},T^{1-\delta}]$. In each dyadic block $[P,2P)$, partition the block into at most $N$ intervals. On each interval choose real numbers $\alpha,b$ with $|b|\le CT$. For each $p\in\mathcal B$ take an integer $r_p$ with
$$
 |r_p-\alpha p-b|\le C. \tag{1}
$$
Use $b_p$ for the intercept of its interval. For $1\le i\le T$ and $0<\eta<1$ define
$$
 H(i)=\#\{p\in\mathcal B:p\mid i-r_p\},\qquad
 H_*(i)=\#\{p\in\mathcal B:p\mid i-r_p,\ |i-b_p|\ge\eta T\}.
$$

**Theorem 1 (PROVEN, pen and paper).** There is a $\lambda>0$ depending only on $\delta$ for which the following statements hold uniformly in the partitions, lines and primes.

1. For fixed $\eta$,
   $$
   \sum_{i=1}^T H_*(i)^2\ll_{\delta,C,\eta} T. \tag{2}
   $$
   In particular every set $E$ of $o(T)$ positions satisfies $\sum_{i\in E}H(i)=o(T)$.
2. If also $\sum_{p\in\mathcal B}1/p\ge\kappa>0$ and $r_p\equiv-n\pmod p$ for all $p\in\mathcal B$, then at least $cT$ distinct values of $R_i=\prod_{p<T,\,p\mid n+i}p$ are at least $cT$, for some $c>0$ depending only on $\delta,C,\kappa$ and all sufficiently large $T$. In particular $f(n,T)\ge cT$.

The lines can, for instance, have arbitrary integer intercepts in $[-CT,CT]$ and zero slope on successive intervals. Another example is $r_p=\lfloor g(p)\rfloor$ with $g$ twice continuously differentiable on each block, $|g''|\le (N/P)^2$ and $|g(x)-xg'(x)|\le CT$ there. On each of $N$ equal intervals the tangent at the left endpoint satisfies (1) after increasing $C$ by two.

## 2. A reciprocal estimate

**Lemma 2 (PROVEN, pen and paper).** There is $\rho=\rho(\delta)>0$ with the following property. Suppose $T^{\delta/2}\le X\le T$, $|W|\le C_1T$, $s$ is real and $0<c_1<C_1$ are fixed. The number of integers $t$ for which
$$
 c_1 X\le t+s\le C_1 X,\qquad
 \left|\frac{W}{t+s}-m\right|\le T^{-\delta/2}
 \quad\text{for some integer }m\ne0
 \tag{3}
$$
is $O_{\delta,c_1,C_1}(X T^{-\rho})$.

*Proof.* Put $M=|W|/X$. If $M\le T^{\delta/4}$ then $1\le |m|\ll M$ and $|t+s-W/m|\ll XT^{-\delta/2}/|m|$. The count is $O(T^{\delta/4}+XT^{-\delta/2}\log T)$.

Suppose $M>T^{\delta/4}$. We give details of the exponential sum estimate to keep the required power saving explicit. Write $e(y)=\exp(2\pi i y)$. For $1\le h\le T$, put $F(x)=hW/(x+s)$. Let $k\ge2$ be the smallest integer with $hM\le X^{k-1/2}$. For all large $T$ we have $k\le k_0=\lceil 6/\delta\rceil$, since $hM\ll T^2$. On the interval in (3),
$$
 |F^{(k)}(x)|\asymp_{k,c_1,C_1} hM X^{-k},
 \qquad X^{-2+\delta/4}\le hM X^{-k}\le X^{-1/2}.
$$
For $k=2$ use $M>T^{\delta/4}\ge X^{\delta/4}$. For $k>2$ use the minimality of $k$.

Use $k-2$ successive forward differences of integer steps between 1 and $R=\lfloor X^{1/(8k_0)}\rfloor$, at each step restricting the interval to keep both arguments inside the preceding interval. The second derivative of the final phase has constant sign and magnitude comparable to
$\theta=hM X^{-k}$ times the product of the steps, by repeated integration and the constant sign of $F^{(k)}$. Denote this product including $hM X^{-k}$ by $\Theta$. Thus
$X^{-2+\delta/4}\le\Theta\le X^{-3/8}$.

For any phase $G$ on this interval with $|G''|\asymp\Theta$ and $G''$ of constant sign, the sum of $e(G(t))$ has size $O(X\sqrt\Theta+1/\sqrt\Theta)$. Indeed $G'$ meets $O(1+X\Theta)$ unit intervals. On each, the portions within $\sqrt\Theta$ of either integer endpoint have total length $O(1/\sqrt\Theta)$. On the middle portion the sum is $O(1/\sqrt\Theta)$ by telescoping
$$
 e(G(t))=\frac{e(G(t+1))-e(G(t))}{e(G(t+1)-G(t))-1}.
$$
For pairs within that portion the increments are monotone and remain between the same two consecutive integers, at distance at least $\sqrt\Theta$ from both. The reciprocal denominator has supremum and variation $O(1/\sqrt\Theta)$ there, by $1/(e(y)-1)=-1/2-(i/2)\cot(\pi y)$. Endpoint terms cost $O(1)$ per portion. This proves the estimate and gives $O(X^{1-\delta/8})$ for the differenced sum.

For an interval sum $S=\sum_t z_t$ of length $O(X)$ with $|z_t|\le1$, extend by zero. Apply Cauchy–Schwarz to $RS=\sum_t\sum_{r=1}^R z_{t+r}$ and expand the square to obtain
$$
 (|S|/X)^2\ll R^{-1}+\max_{1\le r<R}X^{-1}\left|\sum_t z_{t+r}\overline{z_t}\right|.
$$
Reversing the differences now gives $|\sum_t e(F(t))|\ll X^{1-\sigma}$ for $\sigma=2^{-k_0}\min(\delta/8,1/(8k_0))$. Finally use $J=\lfloor T^{\delta/4}\rfloor$. At any point in (3) the squared modulus of $\sum_{h=1}^J e(hW/(t+s))$ is at least $J^2/4$ for large $T$ since $JT^{-\delta/2}\to0$. Expanding and applying the sum bound gives $O(X/J+X^{1-\sigma})$ points. We can take $\rho=\delta\sigma/4$. $\square$

## 3. Dyadic blocks and intervals

Fix $\lambda=\min(\rho/4,\delta/100)$ and $B=T^{\delta/20}$. Constants below may depend on $\delta,C,\eta$. Refine every partition by $N$ equal intervals. This gives at most $2N$ pieces of length at most $P/N$ per block, each with a line satisfying (1). On every piece choose coprime integers $a,d$ with
$$
 1\le d\le P/B,\qquad |d\alpha-a|\le 2B/P \tag{4}
$$
by pigeonholing fractional parts of multiples of $\alpha$. Split $H_*$ into four counts by $d>B$ or $d\le B$ and the sign $\sigma_0$ of $i-b_p$. The square of the sum is at most four times the sum of the squares. Diagonal terms cost at most $\sum_{p\in\mathcal B}(T/p+1)\ll T$ by the [prime reciprocal estimate](upper-bound.md#sizes-of-the-parameters).

Consider distinct primes $p,q$ in pieces of blocks $[P,2P)$ and $[Q,2Q)$, using lines $\alpha p+b$ and $\beta q+b'$, respectively. Put
$$
 K=T/P,\qquad H=T/Q,\qquad A=PQ/T,\qquad A'=A/N.
$$
Here $H$ without an argument is a scale. We have $K,H\ge T^\delta$, $A\ge T^{2\delta}/4$, $AKH=T$. In each part we will bound the number of hit pairs for the two fixed pieces by
$$
 O\left(\frac{T}{N^2(\log T)^2}\right). \tag{5}
$$
This gives (2) after summing over the $O(N^2)$ pairs of pieces and $O((\log T)^2)$ pairs of blocks. There is at most one shared hit for distinct $p,q$ since $pq>T$.

We use the [sieve estimates in §1 of the varying-intercept proof](varying-intercepts.md#1-sieve-estimates), including its constants $c_0,D_0=(\log T)^{10/c_0}$, its weighted progression bound (2) and its divisor estimate. Write $w(m)=\prod_{\ell\mid m,\ \ell>2}(\ell-1)/(\ell-2)$ for $m\ne0$, with $\ell$ prime, and $w_M(m)$ for the product omitting $\ell\mid M$. In particular $w(m)\ll\log\log T$ when $1\le|m|\le T^{10}$.

## 4. Two large denominators

Suppose both denominators in (4) exceed $B$. A pair satisfies $i=r_p+jp=r_q+kq$ for integers $j,k$. By (1) and $|i-b_p|,|i-b_q|\ge\eta T$ we have
$$
 J=\sigma_0(j+\alpha)\asymp K,\quad
 L=\sigma_0(k+\beta)\asymp H,\quad
 |Jp-Lq-W|\le2C,\qquad W=\sigma_0(b'-b). \tag{6}
$$
For each of the $O(K)$ choices of $j$, the formula $L=(Jp-W+O(1))/q$ places $k$ in an interval of length $O(H/N)$ by the lengths of the two pieces and $|W|\le2CT$. There are $O(KH/N)$ possible pairs.

For each such $j,k$ take a nonzero integer vector $(u,v)$ minimizing
$$
 \xi=\max(N|u|/P,|Ju-Lv|).
$$
Sublevel sets are bounded. With $M_0=\lfloor P/(N\sqrt{A'})\rfloor\asymp H\sqrt{A'}$, pigeonhole to find $1\le u\le M_0$ with $Ju/L$ within $1/M_0$ of an integer. Thus $\xi\ll1/\sqrt{A'}$. A minimizer has coprime coordinates and may be taken positive since $J,L$ are large and positive. Take a dyadic number $D$ with $D\le A'\xi<2D$. Then
$$
 \frac1{2H}<D\ll\sqrt{A'},\qquad
 u\ll HD,\qquad v\ll KD. \tag{7}
$$
Indeed $u\le P\xi/N$ and $v=(Ju+O(\xi))/L$. In particular $u<p,v<q$ for large $T$.

Let $p_0$ be the left endpoint of the piece containing $p$. For the integer $m=uq-vp$,
$$
 \left|Lm-(Ju-Lv)p_0+uW\right|\le \xi P/N+2Cu\ll HD. \tag{8}
$$
Thus $m$ ranges over an interval of length $O(D)$, $|m|\ll T^2$, and $(m,uv)=1$ since $p,q$ are prime, $u<p,v<q$ and $(u,v)=1$. Also $m\ne0$ since $p\ne q$ and $p\nmid u$. At fixed $m$ the integer solutions are $(p_1+ut,q_1+vt)$. Either the piece length for $p$ or the strip in (6) restricts $t$ to an interval of length $O(1/\xi)=O(A'/D)$. Enlarge this interval to length $X=C_2 A'/D$ with $C_2$ fixed and sufficiently large. We have $X\gg\sqrt{A'}$ and $X\ll P/N$, so $\log X\asymp\log T$ and $p,q>X^{c_0}$.

At odd primes $\ell\nmid uvm$ the two expressions for $p,q$ forbid two distinct classes in the sieve. At every other odd prime at least one class is forbidden because $(u,v)=1$. The sieve bounds the count by
$$
 \ll \frac{A'}{D(\log T)^2}w(uv)w(m). \tag{9}
$$
For $D\ge D_0$, the weighted progression estimate applied to $m$ with modulus 1, excluded prime factors those of $uv$, and interval length a sufficiently large constant times $D$, gives $\sum_m w(m)\ll D/w(uv)$. This costs $O(A'/(\log T)^2)$ per pair $j,k$, giving (5). For $D<D_0$, (8), (9) and $(m,uv)=1$ give the bound
$$
 \ll \frac{A'\log\log T}{(\log T)^2}(1+1/D) \tag{10}
$$
for each $j,k$ at this scale.

### When at least one of $HD,KD$ is large

Write $U=HD,V=KD$ and keep $D<D_0$. A given $u,v$ determines $ju-kv$ uniquely since $|Ju-Lv|<2D/A'<1/2$. The step $(v,u)$ gives $O(1+\sqrt{KH/(uv)})$ possible $j,k$ since $\min(K/v,H/u)\le\sqrt{KH/(uv)}$. For each fixed $v$, admissible $u\ll U$ satisfy
$$
 \|au/d-\beta v\|_{\mathbb R/\mathbb Z}\ll D/A'+UB/(dP)
$$
by (4). The number of such $u$ is at most
$$
 O\big((1+dD/A'+UB/P)(1+U/d)\big)
 =O(1+NU/B).
$$
For the last estimate use $B<d\le P/B$, $D/A'=NU/P$ and $UB/P=BD/A=o(1)$.

When $U\ge B$, sum over $v\ll V$ and the $O(NU/B)$ possible $u$ for each $v$. The sum of $u^{-1/2}$ over any $R$ distinct positive integers is at most $2\sqrt R$. Hence the number of $j,k$ is
$$
 \ll NUV/B+\sqrt{KH}\sqrt{NU/B}\sqrt V
 =KH(ND^2/B+\sqrt{N/B}\,D).
$$
If $V\ge B$ we obtain the same bound by interchanging the two pieces, using the approximation for $\beta$ and summing first over $v$. By (10) and the $O(\log T)$ possible $D$, the total in this case is bounded by
$$
 \ll\frac{T}{N^2(\log T)^2}\,
 (\log T)\log\log T
 \left(N^2 D_0^2/B+N^{3/2}D_0/\sqrt B\right).
$$
The final factors are bounded since $\lambda\le\delta/100$, $B=T^{\delta/20}$ and $D_0$ is a fixed power of $\log T$.

### When both $HD,KD$ are small

If $U,V<B$, (6) gives the further estimate
$$
 |m+uW/L|\ll (\xi P+u)/H\ll ND\le N B T^{-\delta}.
$$
In particular the left side is at most $T^{-\delta/2}$ for large $T$. Fix $u,v$. The possible $j,k$ still lie on a single integer progression of step $(v,u)$. On it $L/u=t+s$ for a real $s$ and an integer parameter $t$, reversing the sign of the parameter if necessary. Here $L/u\asymp X=H/u$ and $T^{\delta/2}\le X\le T$ for large $T$, since $u\ll B$. Apply Lemma 2 with the nonzero integer $-m$ to get
$$
 \#\{(j,k)\}\ll (H/u)T^{-\rho}.
$$
In this case $D<1$, so there are $O(1)$ choices for $m$ and the unsieved count of pairs per $j,k$ is $O(A'/D)\ll A'K/v$ by (7). Thus the cost per vector is
$$
 \ll \frac{T^{1-\rho}}{Nuv}.
$$
The sum over $u,v\ll B$ and the possible $D$ costs $O(T^{1-\rho}(\log T)^3/N)$, which satisfies (5) since $\lambda\le\rho/4$. This completes the large-denominator case.

## 5. Two small denominators

Suppose the approximations in (4) are $a/d,a'/e$ with $d,e\le B$. Here we use the argument of [§4 of the varying-intercept proof](varying-intercepts.md#4-both-denominators-small), keeping the dependence on the piece lengths. Put
$$
 F=N+P|d\alpha-a|/d,\qquad G=N+Q|e\beta-a'|/e.
$$
Both lie between $N$ and $N+2B$. For $i=r_p+jp=r_q+kq$ write
$$
 m=dj+a,\quad l=ek+a',\quad c=di-mp,\quad c'=ei-lq.
$$
We have $|m|\asymp dK,|l|\asymp eH$ by (6), which used only (1) and the distances from the intercepts, and by (4). Also $(m,d)=(c,d)=1$ since $(a,d)=1$ and $p>d$, and $(l,e)=(c',e)=1$ by the same calculation with $q$.

The condition
$$
 |c-db-(d\alpha-a)p|\le Cd
$$
places $c$ in an interval of length $O(dF/N)$ by the piece length $P/N$. Thus there are $O(\varphi(d)F/N)$ admissible $c$ by counting full periods. For each such $c$, the range of $p$ has length $O(P/F)$ by intersecting the piece with this condition, using the piece alone if $F\le2N$. The corresponding counts for $c'$ and $q$ are $O(\varphi(e)G/N)$ and length $O(Q/G)$.

Fix $c,c'$. Eliminate $i$ to obtain
$$
 e m p-d l q=W,\qquad W=dc'-ec,\qquad |W|\ll deT. \tag{11}
$$
The size bound follows from (1) and (4). For fixed $m$, solving for $l$ places it in an interval of length $O(eH/\min(F,G))$ by the ranges of $p,q$. The case $W=0$ is impossible since it would imply $p\mid d l q$, whereas $p\ne q$ and $0<|dl|\ll B^2 T^{1/2-\delta}<p$.

Put $t=(d,e)$ and $g=(m,l)$ with positive greatest common divisors. Write $m=gu,l=gv$. We have $(g,de)=1$ and
$$
 tg\mid W,\qquad (e/t)u p-(d/t)v q=Z,\qquad Z=W/(tg). \tag{12}
$$
The two coefficients are coprime by $(u,d)=(v,e)=(u,v)=1$ and $(e/t,d/t)=1$. At any prime $\ell\nmid de$ dividing $Z$, we have $\ell\nmid uv$. Indeed if $\ell\mid u$ then (12) forces $\ell=q$ although $0<|u|\ll B T^{1/2-\delta}<q$. If $\ell\mid v$ it forces $\ell=p$ although $0<|v|<p$.

The solutions in (12) have steps $((d/t)v,(e/t)u)$. The condition $mp+c\equiv0\pmod d$ restricts their integer parameter to one residue modulo $t$ if solutions exist, since $(mv,t)=1$. The resulting steps $dv,eu$ and the prime ranges place the new parameter in an interval which can be enlarged to length
$$
 X=C_3 A g/(de\max(F,G)).
$$
Here $X\ge T^\delta$ for all large $T$ since $A\ge T^{2\delta}/4$ and $de\max(F,G)\ll B^3$. Also $X\ll P$ by $g\le |l|\ll eH$. The sieve calculation in [(12) of the varying-intercept proof](varying-intercepts.md#counting-along-one-line-of-solutions) gives
$$
 \ll\frac{A g}{de\max(F,G)(\log T)^2}
 w(d)w(e)w_{de}(Z)w_{de}(u)w_{de}(v). \tag{13}
$$
Indeed, outside primes dividing $deuvZ$ two classes are forbidden. Outside primes dividing both $d,e$ at least one is forbidden since $(u,v)=1$ and $(u,d)=(v,e)=1$. The two weights $w(d)w(e)$ together pay for losing both restrictions at a common prime.

For $g>T^{\delta/4}$ use the $O(dK eH/g^2)$ pairs of nonzero multiples $m,l$ of $g$ in the indicated ranges. Bound each weight by $O(\log\log T)$ and sum over divisors of $|W|/t$. For fixed $c,c'$ the result is
$$
 \ll T^{1-\delta/4+o(1)}/\max(F,G).
$$
Summing over $c,c'$ costs a factor $O(deFG/N^2)$. Since $de\min(F,G)\ll B^3=T^{3\delta/20}$, this is covered by (5).

For $g\le T^{\delta/4}$, $u$ lies in one class modulo $d$ and $v$ in one class modulo $e$. Their respective intervals have lengths bounded by constant multiples of $dK/g$ and $eH/(g\min(F,G))$, the latter for each $u$. After enlargement to these lengths and division by the moduli both bounds exceed $D_0$ since $K,H\ge T^\delta$ and $F,G\ll B$. Use the weighted progression estimate first on $v$ and then on $u$, excluding from each the prime factors of $Z$ outside $de$ as justified after (12). All arguments of the weights and the moduli are bounded in absolute value by $T^{10}$ by (11), (12) and the bounds on $m,l,d,e$. We obtain
$$
 \sum_{u,v}w_{de}(u)w_{de}(v)
 \ll\frac{KH}{g^2\min(F,G)w_{de}(Z)^2}.
$$
Substitution in (13) gives, for each $c,c'$,
$$
 \ll\frac{T w(d)w(e)}{de FG(\log T)^2}
 \sum_{\substack{g\mid |W|/t\\(g,de)=1}}
 \frac{1}{g\,w_{de}(W/(tg))}.
$$
The divisor sum is at most two by the [Euler product after (13) of the varying-intercept proof](varying-intercepts.md#summing-over-gml). Each odd prime $\ell\nmid de$ with $\ell^j\parallel |W|/t$ contributes $(\ell-2)/(\ell-1)\sum_{r=0}^{j-1}\ell^{-r}+\ell^{-j}\le1$ and the factor at two is at most two. Summing over $c,c'$ and using $\varphi(d)w(d)/d,\varphi(e)w(e)/e\ll1$ gives (5). This completes the proof of (2).

## 6. Consequences for the original interval

For any set $E$ of positions, (2) gives
$$
 \sum_{i\in E}H(i)\ll_{\delta,C,\eta}\sqrt{T|E|}
   +\sum_{p\in\mathcal B}(2\eta T/p+1).
$$
Here the first term accounts for $H_*$ and the second for hits within $\eta T$ of the assigned intercept. The second is $O_\delta(\eta T+T^{1-\delta})$ by the prime reciprocal estimate. If $|E|=o(T)$, first take $T\to\infty$ with $\eta$ fixed after dividing by $T$, then take $\eta\to0$. This proves the last assertion in part 1.

Suppose the radical conclusion in part 2 fails. Taking $c=1/j$ and $T\ge j$ for successive positive integers $j$ gives a sequence on which for every fixed $c>0$ the number of distinct radicals at least $cT$ is $o(T)$. By [López's Theorem 1 as stated in the progression criterion](progression-criterion.md#2-proof-strategy-and-inputs), for every fixed $K_0\ge2$ and $0<\delta_0<1$ we have
$$
 \sum_{\substack{T^{\delta_0}<p<T\\p\mid B_0 n-A_0}}\frac1p=o(1)
$$
uniformly for coprime $A_0,B_0$ with $|A_0|\le T^{K_0}$ and $1\le B_0\le\sqrt T$. Otherwise a subsequence with positive reciprocal mass would give a fixed $c>0$ contradicting the choice of sequence.

We check the covering hypothesis of [Theorem 1 on selected progressions](selected-progressions.md) with exponent parameter $\delta$, progression length $R=\lfloor T^{\delta/8}\rfloor$, degree one and coefficient exponent two.

First put the lifts in $[0,T]$. On each piece with left endpoint $p_0$ add the nearest integer to $(T/2-b)/p_0-\alpha$ to $\alpha$ and add the same integer times $p$ to each $r_p$. This preserves the residues and (1). The adjusted line differs from $T/2$ by at most
$$
 (C+1)T/N+p/2=o(T)
$$
on the selected primes of that piece. Thus the adjusted representatives lie in $[0,T]$ for large $T$.

On each piece choose integers $1\le w\le R$ and $a_0$ with $|w\alpha-a_0|\le1/R$ for the adjusted slope, by the pigeonhole principle. Split the abscissae in each residue class modulo $w$ into consecutive segments of at most $R$ terms. Over a whole block there are $O(P/R+NR)=O(P/R)$ segments because $NR^2\le P$ for large $T$. On a segment $p=u_0+wk$, $1\le k\le R$, the integers $r_p-a_0k$ have bounded range by (1). Use a separate progression for each value, with denominator one. If there is only one selected point on a progression use a constant polynomial. Otherwise $|a_0|\le T$ by subtracting two adjusted ordinates, and the constant coefficient has size at most $(R+1)T\le T^2$. This proves the required covering for every fixed positive slack exponent in that theorem.

We use the [proof of (2) in that theorem](selected-progressions.md#counting-on-one-progression-of-multiples). Up to and including the deduction from its (4), the only use of $f/T\to0$ is to discard the degenerate products $e$ via rational agreement. The uniform estimate above gives exactly that step, since the reduced denominator is at most $bw^D\le\sqrt T$ in its notation and the numerator has polynomial size. The distribution estimate, the count with an additional prime, and Hölder's inequality in that proof therefore give constants $c_1,\gamma>0$ such that, apart from primes of reciprocal sum $o(1)$, each $p\in\mathcal B$ has at least $c_1T/p$ hits with $R_i>T^{1+\gamma}$. These positions form a set $E$ of size $o(T)$ by the choice of sequence, since any repeated radical divides a nonzero difference of indices smaller than $T$. Therefore
$$
 c_1T(\kappa-o(1))\le\sum_{i\in E}H(i)=o(T),
$$
a contradiction. Taking the product of the distinct prime divisors of $s_T(n+i)$ recovers $R_i$, giving the claimed bound on $f$. $\square$

**Corollary 3 (PROVEN, pen and paper).** Allow all primes in $[\sqrt T,T)$. For any fixed $\kappa>0$, part 2 holds for some $\lambda=\lambda(\kappa)>0$ with $c$ depending only on $C,\kappa$. If the number of pieces per block is uniformly $T^{o(1)}$, the conclusion $\sum_{i\in E}H(i)=o(T)$ of part 1 holds throughout this range.

*Proof.* The primes outside $[T^{1/2+\delta},T^{1-\delta}]$ in this range have reciprocal sum at most $\log(1+2\delta)-\log(1-\delta)+o(1)$ by the prime reciprocal estimate. For the first assertion choose $\delta$ so the limiting bound is less than $\kappa/2$ and apply part 2 with the corresponding $\lambda$ and mass $\kappa/2$. For the second assertion, at each fixed $\delta$ the number of pieces is eventually at most $T^{\lambda(\delta)}$. Apply part 1 to the interior range. All hits from the excluded primes are at most $T$ times their reciprocal sum plus $\pi(T)=o(T)$. Taking $\delta\to0$ after $T\to\infty$ proves the claim. $\square$

## 7. Completion matrix

The following claims are **PROVEN by pen and paper**, with a [separate review](reviews/skeptic-piecewise-lines-2026-12-26.md).

| Claim | Argument |
| --- | --- |
| Reciprocal estimate | Lemma 2, repeated differencing and the second derivative bound |
| Pair bound for large denominators | §4, scaled strip and Lemma 2 |
| Pair bound for small denominators | §5, sieve with the two interval lengths |
| Hit estimate and radical lower bound | §6, Cauchy–Schwarz and the proof on selected progressions |
| Full prime range above $\sqrt T$ | Corollary 3, removal of the two endpoint ranges |
