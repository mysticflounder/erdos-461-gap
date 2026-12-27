# Large primes with a common intercept for Erdős #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement and notes](https://www.erdosproblems.com/461)

The unrestricted linear bound is **CONJECTURED**. Here $T\ge2$ and $n\ge0$ are integers. We impose a restriction on the residues of $-n$ at primes greater than $\sqrt T$. In each dyadic block, a line approximates representatives of those residues with bounded error. The lines have one common intercept and may have different slopes.

Fix $0<\delta<1/4$ and $C\ge1$. For each $T$, let $\mathcal B$ be an arbitrary subset of the primes in $[T^{1/2+\delta},T^{1-\delta}]$. Choose one real number $b$, with $|b|\le CT$, and, independently for each power of two $P$, a real number $a_P$. For each $p\in\mathcal B\cap[P,2P)$ choose one integer $r_p$ with
$$
 |r_p-a_Pp-b|\le C.
$$
The actual class is $r_p\bmod p$, so the same results hold if the inequality is imposed only on a lift.

**Theorem A (PROVEN, pen and paper).** Write $H(i)=\#\{p\in\mathcal B:p\mid i-r_p\}$. Uniformly over these choices, for each fixed $0<\eta<1$,
$$
 \limsup_{T\to\infty}\frac1T\sum_{1\le i\le T,\ |i-b|\ge\eta T} H(i)^2\ll_{C,\delta,\eta}1.
$$
Here $\eta$ is fixed in the limit. For any sequence of sets $E\subseteq[1,T]\cap\mathbb Z$ with $|E|=o(T)$, one has $\sum_{i\in E} H(i)=o(T)$ uniformly in the data. In particular this holds for $E=\{i:s_T(n+i)>T\}$ whenever $f(n,T)=o(T)$, with $r_p\equiv-n\pmod p$.

**Theorem B (PROVEN, pen and paper).** If $\sum_{p\in\mathcal B}1/p\ge\kappa>0$ and $r_p\equiv-n\pmod p$, then at least $cT$ distinct values of $R_T(n+i)=\prod_{p<T,\ p\mid n+i}p$ are at least $cT$, for $c>0$ depending only on $\delta,C,\kappa$ and all sufficiently large $T$. Hence $f(n,T)\ge cT$.

**Corollary C (PROVEN, pen and paper).** The $o(T)$ conclusion of Theorem A and the conclusion of Theorem B hold for any subset of the primes in $[\sqrt T,T)$ satisfying the same line hypothesis. For Theorem B retain $\sum_{p\in\mathcal B}1/p\ge\kappa>0$ and $r_p\equiv-n\pmod p$ for every selected prime. Its constant then depends only on $C,\kappa$.

### Method and inputs

The [progression criterion](progression-criterion.md) treats polynomial descriptions of representatives for primes up to $\sqrt T$. In that range two distinct primes have product at most $T$, allowing a second-moment estimate by counting one residue class modulo the product. For the primes here that product exceeds $T$. We count pairs of hits by a sieve in a narrow strip in the plane. A short integer vector along the strip gives a family of parallel lines. Averaging over those lines and then over the possible short vectors controls the extra factors in the sieve.

For Theorem B we use the strategy of §§3–6 of the progression criterion. The longer range of the prime variable permits a direct estimate by completing exponential sums. We give the argument in §§4–7.

All logarithms are natural. Implicit constants may depend on $\delta,C,\eta$. The proof uses the elementary estimates $\sum_{p\le x}(\log p)/p=\log x+O(1)$ and $\sum_{p\le x}1/p=\log\log x+O(1)$, obtained in the proof of [Lemma 6.1 of the atom note](logarithmic-atom.md) by the logarithm of a factorial and partial summation. All other analytic inputs to Theorem A are proved here.

## 1. An elementary upper sieve

For an interval of length $X\ge2$, forbid $\nu(\ell)\le2$ residue classes at each odd prime $\ell$. The number of integers avoiding them at all odd primes up to $X^{c_0}$ is
$$
 \ll X\prod_{3\le\ell\le X^{c_0}}(1-\nu(\ell)/\ell)
 \tag{1}
$$
for an absolute $0<c_0<1/100$. Products and sums indexed by $\ell$ are over odd primes unless specified otherwise.

Here are details. Put $R=X^{1/12}$. Take squarefree $d\le R$ built from primes $\ell\le X^{c_0}$ having $\nu(\ell)>0$, including $1$. Write $g(d)=\prod_{\ell\mid d}\nu(\ell)/\ell$ and $h(d)=\prod_{\ell\mid d}g(\ell)/(1-g(\ell))$, extending these product formulas to least common multiples. Let $G=\sum_{r\le R}h(r)$ over this family. Choose $\lambda_d$ by the triangular identities
$$
 \sum_{d:r\mid d}\lambda_d g(d)=\mu(r)h(r)/G .
$$
Möbius inversion gives $\lambda_1=1$ and $|\lambda_d|\le h(d)/g(d)\le d$, since $\sum_{r:d\mid r}h(r)\le h(d)G$. For an integer $x$ sum $\lambda_d$ over $d$ for which $x$ is in a forbidden class at every prime dividing $d$, then square. Each surviving integer contributes $1$. By the Chinese remainder theorem the total is
$$
 X\sum_{d,e}\lambda_d\lambda_e g([d,e])+O(R^6)=X/G+O(R^6).
$$
Indeed the counting error at each pair is at most $[d,e]\le R^2$ before weighting, and $g([d,e])=g(d)g(e)\sum_{r\mid d,\ r\mid e}1/h(r)$ gives the identity. In the unrestricted product $\prod_{\ell\le X^{c_0}}(1-g(\ell))^{-1}$, normalized weights $h(r)$ have mean $\log r$ at most $2\sum_{\ell\le X^{c_0}}(\log\ell)/\ell\le 2c_0\log X+O(1)$. For sufficiently large $X$ less than half the weight lies above $R$, by Markov, taking $c_0$ small. Finally $\prod(1-\nu(\ell)/\ell)\gg(\log X)^{-2}$ by the prime sums above, absorbing $R^6$. Bounded $X$ costs a constant.

Write
$$
 w(n)=\prod_{\ell\mid n}\frac{\ell-1}{\ell-2},\qquad
 w_{\le Z}(n)=\prod_{\ell\mid n,\ \ell\le Z}\frac{\ell-1}{\ell-2},\quad
 w_{>Z}(n)=w(n)/w_{\le Z}(n)
$$
for $n\ne0$. Put $c_1=c_0/3$. For fixed $C_1\ge1$, $D\ge1$ and $N\ge1$, we will use
$$
 \sum_{1\le m\le C_1D,\ (m,N)=1} w(m)
 \ll_{C_1} D/w_{\le D^{c_1}}(N). \tag{2}
$$
Expand $w(m)=\sum_{t\mid m}a(t)$, with $a(t)=\prod_{\ell\mid t}1/(\ell-2)$ for odd squarefree $t$, zero otherwise. The series $\sum_t a(t)/\sqrt t$ converges by its Euler product. For $t>\sqrt D$ the cost is $O(D^{3/4})$. For $t\le\sqrt D$, (1) on $m/t$ forbidding zero at primes dividing $N$ gives a count
$$
 \ll \frac{D}{t}\prod_{\ell\mid N,\ \ell\le D^{c_1}}(1-1/\ell)
 \ll \frac{D}{t w_{\le D^{c_1}}(N)}.
$$
The last comparison uses $(1-1/\ell)(\ell-1)/(\ell-2)=1+O(\ell^{-2})$. Summing over $t$ gives (2), since $w_{\le D^{c_1}}(N)\ll\log(2D)$ by the same prime sums.

## 2. The collision estimate

Count off-diagonal ordered pairs $p,q$ at a common position $i$ with $|i-b|\ge\eta T$. Fix blocks $[P,2P),[Q,2Q)$ each containing selected primes, and put
$$
 K=T/P,\quad H=T/Q,\quad A=PQ/T.
$$
In this proof $H$ without an argument denotes the scale, distinct from the counting function $H(i)$. We have $K,H\ge T^\delta$ and $A\ge T^{2\delta}/4$. A pair at $i$ gives integers $j,k$ with
$$
 J=\pm(j+a_P)\asymp K,\qquad L=\pm(k+a_Q)\asymp H,\qquad
 |Jp-Lq|\le2C. \tag{3}
$$
Indeed $i=r_p+jp=r_q+kq$, and take both signs equal to that of $i-b$. We bound the count separately for each sign, allow all $j,k$ in these ranges, and keep $p\ne q$. There are $O(KH)$ choices of $j,k$. Given $p,j$ the position $i$ is determined.

For each $j,k$ choose a nonzero integer vector $(u,v)$ minimizing
$$
 \lambda=\max(|u|/P,|Ju-Lv|).
$$
The minimum is attained since sublevel sets are bounded. We have $\lambda\ll A^{-1/2}$ by taking $1\le u\le\lfloor P/\sqrt A\rfloor$ with $\|Ju/L\|_{\mathbb R/\mathbb Z}\le1/\lfloor P/\sqrt A\rfloor$, by pigeonholing. In fact $P/\sqrt A=H\sqrt A$, and $L\asymp H$. Thus $u,v$ have the same nonzero sign for large $T$, and we take both positive. They are coprime by minimality. Let $D$ be the power of two with
$$
 D\le\max(1,A\lambda)<2D.
$$
We have $D\ll\sqrt A$, $u\le2HD$ and $v\ll KD$, the last by $Lv=Ju+O(\lambda)$. Every pair in (3) has integer determinant
$$
 m=uq-vp,\qquad |m|\le (2Cu+p\lambda)/L\ll A\lambda .
$$
There is at most one pair with $m=0$ since $p,q$ are coprime. For $m\ne0$ we have $A\lambda\gg1$, hence $D\asymp A\lambda$. Also $(m,uv)=1$ since $u<P\le p$, $v<Q\le q$ for large $T$.

For each fixed nonzero $m$, all integer solutions have the form $(p_0+ut,q_0+vt)$. The admissible $t$ lie in an interval of length $\ll1/\lambda\ll A/D$, by either the $p$ range if $u/P=\lambda$, or the last inequality of (3) if $|Ju-Lv|=\lambda$. Enlarge the interval to length $X=C_2 A/D$ with a sufficiently large fixed $C_2$. Then $T^{\delta/2}\le X\ll T$ and both $p,q$ exceed $X^{c_0}$. At an odd prime $\ell\nmid uvm$ the two linear forms forbid two distinct classes of $t$. At $\ell\mid uvm$ they forbid at least one as $(u,v)=1$. By (1) the number of prime pairs is at most
$$
 \ll \frac{A}{D(\log T)^2} w(uv)w(m).
$$
Indeed $\prod_{\ell\le X^{c_0}}(1-2/\ell)\asymp(\log X)^{-2}$. Summing over $m$ by (2), the total for this $j,k$ is
$$
 \le 1+O\!\left(\frac{A}{(\log T)^2}w_{>D^{c_1}}(uv)\right). \tag{4}
$$

## 3. Averaging the remaining factors

For $Z\ge1$ and $s=\max(1,\lfloor Z/10\rfloor)$, uniformly in $Y\ge1$,
$$
 \sum_{1\le n\le Y} w_{>Z}(n)^s\ll Y,\qquad
 \sum_{1\le n\le Y} w_{>Z}(n)^s/\sqrt n\ll\sqrt Y. \tag{5}
$$
To see the first bound, expand the nonnegative divisor sum and majorize by
$$
 Y\prod_{\ell>Z}\left(1+\frac{((\ell-1)/(\ell-2))^s-1}{\ell}\right)
 \le Y\exp\left(O\!\left(s\sum_{m>Z,\ m\ge 2}m^{-2}\right)\right)\ll Y,
$$
since $((\ell-1)/(\ell-2))^s-1\ll s/\ell$ for $\ell>Z$. Partial summation gives the second.

For fixed coprime $u,v$ the constraint $|Ju-Lv|\ll A^{-1/2}<1/2$ fixes the integer $ju-kv$ uniquely if a solution exists, as $a_P,a_Q$ are fixed. Hence there are
$$
 O(1+\min(K/v,H/u))\ll 1+\sqrt{KH/(uv)}
$$
choices of $j,k$, using the step $(v,u)$ between solutions. For each fixed $D$ take $Z=D^{c_1}$ and $s$ from (5). As $u\ll HD$, $v\ll KD$, summing (5) in the two variables bounds the sum of $w_{>Z}(uv)^s$ for all choices of $j,k$ in this $D$ by $O(KHD^2)$. When $w_{>Z}(uv)>2$, its first power is at most $2^{1-s}$ times its $s$-th power. These contributions over all $D$ thus total $O(KH)$ by convergence of $\sum_D D^2 2^{1-s}$. All other $j,k$ together cost $O(KH)$ because each choice has just one selected vector and $D$.

Consequently (4) summed over $j,k$ is $O(KH+AKH/(\log T)^2)=O(T/(\log T)^2)$ since $AKH=T$ and $A\gg T^{2\delta}$. Summing over $O((\log T)^2)$ ordered block pairs gives $O(T)$. The diagonal contributes at most $\sum_{p\in\mathcal B}(T/p+1)\ll T$. This proves the second-moment assertion of Theorem A.

For its last conclusion, the first moment on $|i-b|<\eta T$ is at most $\sum_{p\in\mathcal B}(2\eta T/p+1)\ll\eta T+T^{1-\delta}$. Away from this interval Cauchy–Schwarz bounds the contribution on $E$ by $O_{\eta,C,\delta}(\sqrt{T|E|})$. Divide by $T$, let $T$ tend to infinity, then let $\eta$ decrease to zero.

If $s_T(n+i)>T$, it cannot occur at a second position since it would divide a nonzero difference smaller than $T$. Thus the special set $E$ in Theorem A has at most $f(n,T)$ elements. This finishes Theorem A.

## 4. Arithmetic inputs and reduction for Theorem B

Write $\mathrm e_d(y)=\exp(2\pi i y/d)$. In addition to the prime estimates used in §1, we use the following pen-and-paper results.

1. [Javi Lopez, *Distinct smooth components from agreement in any fixed prime exponent range*, Theorem 1](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex). Fix $K_0\ge2$, $0<\delta_0<1$ and $\alpha>0$. Suppose coprime integers $A,B$ satisfy $|A|\le T^{K_0}$, $1\le B\le\sqrt T$ and $\sum_{T^{\delta_0}<p<T,\ p\mid Bn-A}1/p\ge\alpha$. Then there are at least $c_0T$ distinct radical values $R_T(n+i)$ of size at least $c_0T$, where $c_0>0$ depends only on these parameters.
2. [Cochrane and Pinner, *Using Stepanov's method for exponential sums involving rational functions*, Theorem 1.1, (1.7), (1.12) and (1.13)](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf) ([journal article](https://doi.org/10.1016/j.jnt.2005.04.001)). For a prime $q$ and $q\nmid A$, we use
   $$
   \left|\sum_{t\in\mathbb F_q^\times}\mathrm e_q(A/t+Bt)\right|\le 2\sqrt q.
   $$
   For $q\nmid B$ take $g=1$ and $f=A/t+Bt$. The simple pole and the linear polynomial part satisfy (1.12), with $L=2$ and $M=1$. For $q\mid B$ the sum is $-1$ by inversion in the field.

Suppose Theorem B fails. Choosing successively $c=1/j$ and $T\ge j$ gives a sequence with $T\to\infty$ on which for every fixed $c>0$ the number of distinct radical values at least $cT$ is $o(T)$. Thus $E_R=\{1\le i\le T:R_T(n+i)>T\}$ has $o(T)$ elements by the difference argument above. For every fixed $K_0$ and $\delta_0$ the reciprocal sum in input 1 tends to zero uniformly over all its allowed $A,B$. Otherwise a positive lower bound along a subsequence would contradict the choice of sequence.

Take $\gamma=\delta/1000$, $a=\gamma^2$ and $a'=a+a^2$. Partition $[1/2+\delta,1-\delta]$ into finitely many intervals of width at most $\gamma/10$ and pass to a subsequence on which one interval $[x,x']$ carries a positive lower bound on the reciprocal weight of selected primes, using exponents $\log p/\log T$. Replace $\mathcal B$ by those primes. Put
$$
 h=\lfloor(1-x-\gamma)/a\rfloor,\quad
 \mathcal B_0=\{q:T^a<q\le T^{a'}\},\qquad
 \mathcal B_1=\{z:T^{2\gamma}<z\le T^{3\gamma}\}.
$$
Here $h\ge1$. For all $p\in\mathcal B$ and products $e$ of $h$ distinct primes in $\mathcal B_0$, $T^{1-1.1\gamma}\le pe\le T^{1-0.8\gamma}$ since $x'-x\le\gamma/10$ and $ha'\le1-x-\gamma+a$.
In detail, write $\mathcal E$ for these products. The lower bound for $pe$ uses $ha>1-x-\gamma-a$, and $a<\gamma/10$. Expansion of the $h$-th power of the sum of $1/q$ over $\mathcal B_0$ gives
$$
 \sum_{e\in\mathcal E}1/e\longrightarrow (\log(a'/a))^h/h!>0,
$$
since the terms with repeated primes cost $O_h(\sum_{q>T^a}q^{-2})$. This uses the prime sum over fixed exponent intervals in [Lemma 6.1](logarithmic-atom.md). The three prime sets are disjoint.

At a uniform random position let $H_0$ count primes in $\mathcal B_0$ dividing $n+i$, and $H_{\mathcal B}=H(i)$. Since
$$
 (h+1)a'+x'\le 1-\gamma+a+a'+\gamma/10<1,
$$
every product of distinct primes in the expansion of $H_0^{h+1} H_{\mathcal B}$ is less than $T$. A product $d$ has hit probability at most $2/d$. Grouping repeated factors and using the bounded reciprocal sums gives $\mathbb E[H_0^{h+1} H_{\mathcal B}]=O(1)$. Theorem A gives $\mathbb E[\mathbf1_{E_R}H_{\mathcal B}]=o(1)$. On $H_0\le U$ bound $\binom{H_0}{h}$ by $U^h$, and on $H_0>U$ by $H_0^{h+1}/U$. Thus for fixed $U\ge1$
$$
 \mathbb E\left[\mathbf1_{E_R}\binom{H_0}{h}H_{\mathcal B}\right]\le U^h o(1)+O(1/U).
$$
Letting $T$ and then $U$ tend to infinity gives
$$
 \mathbb E\left[\mathbf1_{E_R}\binom{H_0}{h}H_{\mathcal B}\right]=o(1). \tag{6}
$$
We will count pairs $(p,e)\in\mathcal B\times\mathcal E$ hitting $E_R$ to contradict (6).

## 5. Integer lines and admissible pairs

First ensure that the chosen integer lifts lie in $[0,T]$. In each block split $[P,2P)$ into $O_C(1)$ subintervals of length at most $P/(16(C+1))$. For an interval with left endpoint $p_0$, choose an integer $t$ with $|a_P+t-(T/2-b)/p_0|\le1/2$. Then $b+(a_P+t)p$ lies between $T/4$ and $3T/4$ for all selected $p$ in this interval for sufficiently large $T$, since $p/2\le T^{1-\delta}$ and $|T/2-b||p/p_0-1|\le T/16$. Replace $r_p$ by $r_p+tp$. This preserves its class, and gives lifts lying within $C$ of one of $O_C(1)$ lines per block.

Fix a block meeting $\mathcal B$ and set $R=\lfloor\sqrt P\rfloor$. For each of these lines, of slope $\theta$, choose integers $1\le w\le R$ and $d$ with $|w\theta-d|\le1/R$ by pigeonholing fractional parts. Partition the integers of the block by their class modulo $w$ and then into runs of at most $R$ consecutive terms in that class. There are $O(P/R+w)=O(P/R)$ runs. Write each run as $u(k)=u_0+wk$ for $k$ in an integer interval $I$ beginning at one, and of length at most $R$. For selected $p=u(k)$ on the line, the integer $r_p-dk$ lies within $C+1$ of $\theta u_0+b$. Each possible integer value $d_0$ gives a segment
$$
 (u(k),F(k))=(u_0+wk,d_0+dk),\qquad k\in I.
$$
We have $O_C(P/R)$ segments. Assign each selected point to one of its segments and discard empty segments. Here $|u_0|\le2P$, $w\le\sqrt T$ and $d,d_0$ are bounded by a fixed power of $T$, since the slope after changing the lift is $O_C(T/P+1)$ and $0\le r_p\le T$.

For a segment let $N=w(n+d_0)-du_0$. Call $e$ admissible for it when $(e,wN)=1$. The reciprocal sum of inadmissible $e$ is $o(1)$ uniformly in the segment. Indeed $w$ has $O_a(1)$ prime divisors exceeding $T^a$. For primes $q\in\mathcal B_0$ outside these divisors, $q\mid N$ requires $q\mid Bn-A$ after dividing $w$ and $du_0-wd_0$ by their greatest common divisor. The reduced coefficients satisfy $1\le B\le\sqrt T$ and $|A|\le T^{K_0}$ for a fixed $K_0$. The exclusion from §4 with $\delta_0=a$ applies. The other $h-1$ prime factors of $e$ cost a bounded reciprocal sum. Since $\sum_{p\in\mathcal B}1/p=O(1)$, the admissible assigned pairs retain a positive lower bound on $\sum 1/(pe)$.

## 6. Distribution of the residue on a segment

For a segment, an admissible $e$, and a sign $\sigma\in\{1,-1\}$, define $v=v(k)\in[0,e)$ on $(u(k),e)=1$ by
$$
 v\equiv-\sigma(n+F(k))\overline{u(k)}\pmod e ,
$$
where the bar denotes the inverse modulo $e$. For any integer $1\le Q\le T^{12\gamma}$ coprime to $e$ and any function $G$ of two residues modulo $Q$ with $|G|\le1$, we claim
$$
 \sum_{\substack{k\in I\\(u(k),e)=1}}
 \left(G(k,v)-\frac1Q\sum_{y\bmod Q}G(k,y)\right)
 \ll R T^{-\delta/3}. \tag{7}
$$

Fix $k\equiv k_0\bmod Q$ and write $k=k_0+Qt$. There are $O(R/Q)$ consecutive values of $t$ as $R\gg T^{1/4}$ and $Q\le T^{12\gamma}$. For $1\le l<e$ set $g_l=(l,e)$. Along this progression the sum of $\mathrm e_e(lv)$ over the allowed $t$ is
$$
 \ll_h \frac{R}{Qe}g_l+\sqrt{e g_l}\log(2e). \tag{8}
$$
To prove this, extend the summand by zero on nonunits. Its period is $e$, and the variable $u(k)$ runs bijectively through residues modulo $e$ in one period, since $(wQ,e)=1$. On units, $v\equiv-\sigma\overline w(d+N\overline{u(k)})\pmod e$. The complete sum without a twist has magnitude at most $g_l$. Indeed the Chinese remainder theorem factors the sum up to a phase into sums over nonzero residues modulo $q\mid e$ of a character of the inverse. Each is $-1$ for $q\nmid l$, since $(wN,e)=1$, and $q-1$ for $q\mid l$.

For any additional twist $\mathrm e_e(rt)$ the change to $u(k)$ adds a linear term to each local phase. The bound in §4 is $2\sqrt q$ at $q\nmid l$, and we use $q$ at $q\mid l$. Hence the complete twisted sum is at most $2^h\sqrt{e g_l}$. Each full period in (8) uses the untwisted estimate. On the remaining interval of length less than $e$, expand its indicator in additive characters modulo $e$. The normalized coefficients have total absolute weight $O(\log(2e))$ by the geometric sum bound $1/(2|r|_e)$ for $r\ne0\bmod e$, with $|r|_e$ the distance to $e\mathbb Z$, and the coefficient at zero is at most one. This proves (8).

For fixed $y\bmod Q$, expand the indicator $v\equiv y\bmod Q$ on $0\le v<e$ in characters $\mathrm e_e(lv)$, $0\le l<e$. The constant coefficient is $1/Q+O(1/e)$. The others have magnitude at most $1/(2|lQ|_e)$ by summing the geometric progression with step $Q$. For every $d'\mid e$ the sum of these upper bounds over $l\ne0$ divisible by $d'$ is $O(\log(2e)/d')$, since multiplication by $Q$ permutes the multiples of $d'$ modulo $e$. Thus weighting those coefficients by $g_l$ or $\sqrt{g_l}$ costs $O_h(\log(2e))$ in total, by $g_l\le\sum_{d'\mid g_l}d'$ and the $2^h$ divisors of $e$.

Apply (8), use the constant-coefficient error, and sum over $Q$ choices each for $k_0$ and $y$. The left side of (7) is bounded in absolute value by
$$
 \ll_h \frac{QR}{e}\log(2e)+Q^2\sqrt e\log^2(2e).
$$
Here $e\ge T^{\delta-1.1\gamma}$ by the bounds on $pe$ and $p$. For a block meeting $\mathcal B$, taking any selected $p$ in it gives $P>p/2$, so $R/\sqrt e\gg T^{\delta+0.4\gamma}$ by $pe\le T^{1-0.8\gamma}$ and $p\ge T^{1/2+\delta}$. Both terms are $O(RT^{-\delta/3})$, proving (7).

## 7. An extra prime and the contradiction

Fix a block and $e\in\mathcal E$. Put $M=\lfloor T/(16Pe)\rfloor$, so $T^{0.8\gamma}\ll M\ll T^{1.1\gamma}$. On a segment where $e$ is admissible, for each $k\in I$ with $(u(k),e)=1$ and a fixed sign, put
$$
 \begin{aligned}
 H_j&=\#\{z\in\mathcal B_1:z\nmid u(k),\
 z\mid n+F(k)+\sigma u(k)(v+ej)\},\\
 Z_s&=\frac1M\sum_{M\le j<2M}H_j^s\qquad(s=1,2).
 \end{aligned}
$$
Let $\mu=\sum_{z\in\mathcal B_1}1/z\to\log(3/2)$, $\mu_1=\mu$ and $\mu_2=\mu+\mu^2$.

In a comparison model for this $k$, replace $v$ by an independent uniform residue at each $z\in\mathcal B_1$, shared across the $j$ for that prime. Then
$$
 \mathbb E[(Z_s-\mu_s)^2]\ll M^{-1}+T^{-2\gamma}. \tag{9}
$$
Indeed at most $O_\gamma(1)$ primes of $\mathcal B_1$ divide $u(k)\le 2P$, and they have reciprocal sum $O_\gamma(T^{-2\gamma})$. At each $j$ the remaining indicators are independent with means $1/z$. Since $\sum_{z\in\mathcal B_1}1/z^2\ll T^{-2\gamma}$, the first and second moments are $\mu_s+O(T^{-2\gamma})$. The fourth moment is bounded by grouping repeated slots. For distinct $j,j'$ the two events for the same surviving prime exclude one another, since $0<|j-j'|<M<z$ and $z\nmid e$. In $H_j^s H_{j'}^s$ disjoint prime sets give the product of expectations, and shared primes give zero. Thus the covariance is nonpositive. This bounds the variance of $Z_s$ by $O(1/M)$ and proves (9).

Expand $(Z_s-\mu_s)^2$ in the actual model. Each term uses at most four prime slots and, apart from its scalar coefficient, is a bounded function of $k,v$ modulo the squarefree product $Q$ of these distinct primes. This $Q$ is coprime to $e$ and at most $T^{12\gamma}$. The uniform average over the second argument in (7) is exactly the model expectation for the term, by the Chinese remainder theorem. The sum of absolute coefficients is $O(T^{12\gamma})$ since the $j$ sums are normalized and each prime slot has at most $T^{3\gamma}$ choices. Applying (7) to each term and then (9) gives
$$
 \sum_{\substack{k\in I\\(u(k),e)=1}}(Z_s-\mu_s)^2
 \ll R(M^{-1}+T^{-2\gamma}+T^{12\gamma-\delta/3})
 \ll RT^{-0.8\gamma}.
$$
Consequently at most $O(RT^{-0.8\gamma})$ unit parameters fail either $Z_1\ge\mu/2$ or $Z_2\le 2+\mu_2$ for either sign. For a fixed $e$ this loses at most $O(PT^{-0.8\gamma})$ assigned primes in the block among admissible pairs, by §5. Assigned primes are units since $p\notin\mathcal B_0$. Dividing by $P$ and summing over $O(\log T)$ blocks and over $e$ with weights $1/e$ shows that these losses have reciprocal weight $o(1)$. The surviving pairs still have $\sum 1/(pe)$ bounded below by a positive constant.

For each surviving pair take $\sigma=1$ if the chosen lift $r_p\le T/2$ and $-1$ otherwise. The positions
$$
 i_j=r_p+\sigma p(v+ej),\qquad M\le j<2M
$$
are distinct and lie in $[1,T]$, since $0<p(v+ej)<2peM\le T/4$. The assignment $p=u(k)$, $r_p=F(k)$ and the formula for $v$ give $pe\mid n+i_j$. Cauchy–Schwarz shows that at least $MZ_1^2/Z_2\gg M$ positions have $H_j>0$. At such a position a prime $z\in\mathcal B_1$ divides $n+i_j$, so the squarefree product $pez\ge T^{1+0.9\gamma}$ forces $i_j\in E_R$. Thus each surviving pair supplies $\gg T/(pe)$ positions counted by (6). At a position $\binom{H_0}{h}H_{\mathcal B}$ counts all possible pairs present. Summing the contributions contradicts (6), which proves the radical conclusion of Theorem B. Taking the squarefree kernel of $s_T$ recovers $R_T$, giving the stated lower bound for $f$.

## 8. Removing the exponent margins

**Proof of Corollary C.** The two discarded ranges $[\sqrt T,T^{1/2+\delta})$ and $(T^{1-\delta},T)$ together have reciprocal prime sum
$$
 \log(1+2\delta)-\log(1-\delta)+o(1)
$$
for fixed $0<\delta<1/4$ by [Lemma 6.1](logarithmic-atom.md). Also $\pi(T)=o(T)$ by $\sum_{p\le T}\log p=O(T)$ there, separating $p\le\sqrt T$. The hits from these two ranges contribute at most $T$ times the displayed sum plus $\pi(T)$ on the whole window. Applying Theorem A to the remaining primes and then letting $\delta$ decrease to zero proves the first conclusion. For the second, choose $\delta$ so that the two logarithms have difference less than $\kappa/3$. At least $\kappa/2$ of reciprocal weight remains for large $T$, so Theorem B applies with constants depending only on $C,\kappa$. $\square$

## 9. Completion matrix

The argument is by pen and paper. The separate formalization entries record work outside the proof.

| Obligation | Statement | Label | Status | Evidence |
|---|---|---|---|---|
| L1 | Prime sums on fixed exponent intervals and elementary prime estimates | PROVEN (paper) | ✅ done | [Lemma 6.1 and proof](logarithmic-atom.md) |
| L1L | Lean counterpart of the prime estimates | | ⬜ open | `{{NEEDS_RESEARCH}}` |
| L2 | Rational agreement forces many distinct large radicals | PROVEN (paper) | ✅ done | Lopez, Theorem 1, §4 |
| L2L | Lean counterpart of rational agreement | | ⬜ open | `{{NEEDS_RESEARCH}}` |
| L3 | Complete prime exponential sums | PROVEN (published proof) | ✅ done | Cochrane–Pinner, Theorem 1.1, §4 |
| L3L | Lean counterpart of the complete sum bound | | ⬜ open | `{{NEEDS_RESEARCH}}` |
| L4 | Upper sieve and weighted sum over determinants | PROVEN (paper) | ✅ done | §1, (1) and (2) |
| L5 | Reduction to lines and count on each line | PROVEN (paper) | ✅ done | §2, (3) and (4) |
| L6 | Average over short vectors and Theorem A | PROVEN (paper) | ✅ done | §3, (5) |
| L7 | Reduction to (6) and admissible pairs | PROVEN (paper) | ✅ done | §§4–5 using L1, L2, L6 |
| L8 | Distribution of the residue on a segment | PROVEN (paper) | ✅ done | §6, (7) and (8) using L3 |
| L9 | Comparison model, transfer and Theorem B | PROVEN (paper) | ✅ done | §7, (9) using L7 and L8 |
| L10 | Extension to the full range above the square root | PROVEN (paper) | ✅ done | §8, Corollary C |
| L11 | Linear bound for arbitrary starts | CONJECTURED | ⬜ open | `{{NEEDS_PROOF}}` |

## 10. Remaining question

The line hypothesis is used twice. The common intercept makes the strip in (3) pass through the origin. This ensures that a nonzero determinant forces $A\lambda$ bounded below. The individual lines also provide the long arithmetic segments in §5. For unrestricted residues, the first question is whether a set of $o(T)$ positions can absorb a positive proportion of the hits from a fixed range above $\sqrt T$. Even a bound excluding that concentration would leave the problem of forcing extra primes without the segments in §5.
