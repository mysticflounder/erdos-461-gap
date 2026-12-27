# A lower scale for the logarithmic gap in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The uniform lower bound remains **CONJECTURED**. We study a necessary condition for a sequence of intervals to have a vanishing fraction of distinct labels. Write
$$
 L=\log T,\qquad W=\log L,\qquad X_i=s_T(n+i),\qquad g_i=\log(T/X_i)
$$
for integers $T\to\infty$, $n=n(T)\ge0$, $1\le i\le T$. All logarithms are natural. Probabilities and expectations refer to the uniform choice of $i$.

**Theorem 1 (PROVEN, pen and paper).** Suppose $f(n,T)/T\to0$. For every fixed $0<v\le1$ and every sequence $h=h(T)\ge0$,
$$
 \limsup_{T\to\infty}\mathbb P(h\le g_i\le h+v(W^2+h))\le C v \tag{1}
$$
with an absolute constant $C$. In particular
$$
 \lim_{v\downarrow0}\limsup_{T\to\infty}\mathbb P(g_i\le v W^2)=0 . \tag{2}
$$

**Corollary 2 (PROVEN, pen and paper).** On each such sequence, for every nonnegative $b=b(T)=o(W^2)$, a fraction $1-o(1)$ of positions have both
$$
 X_i<T e^{-b},\qquad \#\{1\le j\le T:X_j=X_i\}>e^b . \tag{3}
$$
This includes $b=A\log\log T$ for each fixed $A>0$.

To deduce (2), observe that a label above $T$ occurs only once since it divides every difference between positions carrying that label. The probability of such a label is at most $f(n,T)/T$. Apply (1) with $h=0$. To deduce (3), first discard $g_i\le vW^2$ for a fixed $v>0$. At most $T e^{-vW^2}$ positive integer labels remain possible, so those with at most $e^b$ occurrences cover at most $T e^{b-vW^2}$ positions. Take limits in the order in (2).

### Proof idea

Select two prime divisors $p,q$ in disjoint ranges of fixed powers of $T$. Group the other prime divisors in an intermediate range into short lists, with one prime from each selected list. Write $Z$ for their product and $d$ for the product of all the remaining large factors. On the progression for $p d$, the further condition $q\mid n+i$ can leave very few positions per choice of $Z$.

We count many choices of $Z$ at once. Their combined expected count is large enough to use a mean square estimate over $q$ and the [inverse sieve for residue pairs](inverse-sieve.md). They must account for every prime of the label in the intermediate range. This lets us apply an upper sieve to exclude additional primes, with a saving that offsets the cost of summing over the lists.

### Two ranges of the gap

In §§1–4 we prove
$$
 \limsup_{T\to\infty}\mathbb P(h\le g_i\le h+v W^2)\ll v \tag{1a}
$$
for $0\le h\le W^2$ and $0<v\le2$ under the hypothesis of Theorem 1. Using (1a) with $2v$ proves (1) in this range of $h$. Section 5 gives the bound for $h\ge W^2$ without any hypothesis on $f$.

## 1. Selecting the factors

Fix $\lambda\ge 4$ independently of $T$. Define
$$
 \delta=\tfrac13 e^{-\lambda},\qquad
 \mathcal P=\{p:T^\delta<p\le T^{1/3}\}.
$$
Here and below $p,q,\ell$ denote primes. Use the constant $\epsilon$ from [Corollary 4 of the inverse sieve](inverse-sieve.md#4-arbitrary-representatives) at this $\delta$. Fix $0<a<\min(\delta/3,\epsilon/3)$ and put $a_0=a e^{-\lambda}$. Let $\mathcal Q$ consist of the primes in all blocks $(Q,2Q]$, $Q$ a power of two, fully contained in $(T^{a_0},T^a]$.

Throughout we use the [elementary prime estimates and uniform sieve in Lemma 2 of the gap dispersion note](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap). In particular
$$
 \sum_{p\le x}1/p=\log\log x+c_0+O(1/\log x),\qquad
 \prod_{p\le x}(1-1/p)^{-1}\asymp\log x . \tag{4}
$$
Both $\mathcal P$ and $\mathcal Q$ have reciprocal sum $\lambda+o(1)$. Dropping the two partial blocks costs $O_{a_0}(1/L)$. For each of the two ranges the count of prime divisors of $n+i$ in it has mean $\lambda+o(1)$ and variance at most $\lambda+o(1)$. Indeed, divisibility by an integer $m$ has probability $1/m+O(1/T)$ regardless of $n$. The total error from distinct pairs is $O(T^{2/3}/T)$. By Chebyshev, outside a set of probability $O(1/\lambda)+o(1)$ there are at least $\lambda/2$ choices from each range.

Put
$$
 \eta=10^{-5}v^2,\qquad Y=\exp(\eta W^2),\qquad H=\exp(L^{1/10}),\qquad B=\lfloor L^{4/5}\rfloor .
$$
On $X_i\le T$ write $s$ for its entire part on primes $\ell\le Y$. The expectation of $\log s$, counted as zero off $X_i\le T$, is bounded by
$$
 \sum_{\ell\le Y}\ \sum_{\ell^r\le T,\ r\ge1}(\log\ell)(1/\ell^r+1/T)
 \le\log Y+O(1).
$$
Here the terms from the errors total at most $YL/T$ and the higher powers in the main sum give a bounded contribution. We may discard $\log s>v W^2$ at cost $O(\eta/v)+o(1)=O(v)+o(1)$ by Markov. We may also discard positions with $X_i\le T$ and $\ell^2\mid X_i$ for some $\ell>Y$ at cost at most $\sum_{\ell>Y}2/\ell^2=o(1)$, since only $\ell^2\le T$ need be considered.

Partition the primes $Y<\ell\le H$ by the dyadic intervals $(D,2D]$ containing them, retaining the intersections at the endpoints. Within each interval make disjoint batches of exactly $B$ primes in increasing order and discard the last incomplete batch. The total reciprocal sum of discarded primes is $O(B/Y)=o(1)$. Positions hitting any of them have probability $o(1)$. The count of distinct prime divisors from $(Y,H]$ has mean $(1/10+o(1))W$ and variance $O(W)$ by (4) and the pair count with error $O(H^2/T)$. Also the probability of two distinct prime divisors in the same interval is
$$
 O\left(\sum_{j\ge\lfloor\log_2 Y\rfloor} j^{-2}+H^2/T\right)=o(1)
$$
by (4) on each interval. Consequently, outside a further set of probability $o(1)$, the factors from $(Y,H]$ are $k$ primes in distinct intervals and full batches, with
$$
 W/20\le k\le W/5 .
$$

For the remaining positions in (1a), choose $p,q$ as above. Then
$$
 X_i=p q d Z s,\qquad Z=\ell_1\cdots\ell_k,\qquad \ell_j\in\mathcal C_j , \tag{5}
$$
where $\mathcal C_j$ are full batches in distinct intervals $(D_j,2D_j]$ indexed by increasing $D_j$. All prime factors of the integer $d\ge1$ exceed $H$, and $(d,pq)=1$. Write
$$
 Z_0=\prod_j D_j,\qquad w_j=\sum_{\ell\in\mathcal C_j}1/\ell,\qquad w=\prod_j w_j .
$$
Then $Z_0<Z\le 2^k Z_0$, $\log Z_0=O(W L^{1/10})$, and $Z_0 w\ge(B/2)^k$. For a block $(Q,2Q]$ containing a possible $q$, necessarily
$$
 Z_0 e^h\le N:=\frac{T}{p d Q}\le 2^{k+1} Z_0 e^{h+2vW^2}. \tag{6}
$$
This follows on writing $N=(q/Q) Z s e^{g_i}$. Call such a block feasible. In particular $N=T^{o(1)}$ and
$$
 N w\ge\exp((0.04-o(1))W^2). \tag{7}
$$
All estimates below with $o(1)$ are for fixed $\lambda,v,a$ and the stated sequence $h$. They will be uniform in the summation variables.

## 2. The sieve on a progression

Fix $d$, the tuple of batches, $p\in\mathcal P$ with $p\nmid d$, and a feasible $Q$. Let $r_p$ be the first positive integer for which $pd\mid n+r_p$. Put
$$
 R=\#\{1\le i\le T:p d\mid n+i\},\qquad y(t)=n+r_p+p d t,\qquad 0\le t<R.
$$
Thus $1\le r_p\le p d\le T$, $R=QN+O(1)$ and $R\le Q^2$ for large $T$. Define
$$
 F(t)=\prod_{j=1}^k\sum_{\ell\in\mathcal C_j}\mathbf{1}_{\ell\mid y(t)} .
$$
It counts choices from the batches dividing $y(t)$. Let
$$
 U=\exp(10^{-4}W^2),\qquad D_*=\exp(5\cdot10^{-4}W^2),\qquad
 M=\prod_{\substack{Y<\ell\le U\\\ell\notin\bigcup_j\mathcal C_j}}\ell .
$$
For large $T$, $U<H$. In (5) every prime of $X_i$ between $Y$ and $H$, with the left endpoint excluded, belongs to a chosen batch. Thus a position in (5) necessarily has $(y(t),M)=1$.

Use the Möbius function $\mu$ and Euler's totient $\varphi$. For $m\mid M$, $m\le D_*$ set
$$
 b_m(y)=\frac{\mu(m)}{\varphi(m)}
 \sum_{\substack{1\le j\le m\\(j,m)=1}} e^{2\pi\mathrm i j y/m},
 \qquad G=\sum_{\substack{m\mid M\\m\le D_*}}\frac1{\varphi(m)} .
$$
The $b_m$ are real by conjugation, with $|b_m|\le1$. On $(y,M)=1$ the inner sum equals $\mu(m)$ by inclusion and exclusion. Hence
$$
 \mathbf{1}_{(y,M)=1}\le \frac{1}{G^2}
 \left(\sum_{\substack{m\mid M\\m\le D_*}} b_m(y)\right)^2 . \tag{8}
$$
We have
$$
 G\gg 1/\eta \tag{9}
$$
with an absolute implied constant. In fact $\sum_j w_j\le k B/Y=o(1)$, so the weights $1/\varphi(m)$ over all divisors of $M$ sum to $\prod_{\ell\mid M}(1-1/\ell)^{-1}\asymp\log U/\log Y$ by (4). Normalizing these weights makes each $\ell$ divide $m$ with probability $1/\ell$. The expectation of $\log m$ is at most $\log U+O(1)$, so at least half the weight lies on $m\le D_*$ by Markov.

For $m,m'\mid M$ up to $D_*$ define
$$
 A(t)=F(t)b_m(y(t)) b_{m'}(y(t)),\qquad
 \beta_{m,m'}=\frac{\mathbf{1}_{m=m'}}{\varphi(m)},\qquad
 \zeta=e^{-0.002 W^2} .
$$
For each pair we claim
$$
 \frac1R\sum_{t<R}A(t)=w\beta_{m,m'}+o(\zeta w),\qquad
 \frac1R\sum_{t<R}|A(t)|^2\le 2w . \tag{10}
$$
All sums over $t$ start at zero. To see the first estimate, expand $F$. For one choice of $Z$, the modulus $Z[m,m']$, where brackets denote the least common multiple, is $T^{o(1)}$. All prime factors are coprime to $pd$ and $(Z,mm')=1$. On a full period the mean is $\beta_{m,m'}/Z$ by the Chinese remainder theorem and orthogonality. Indeed the reduced fractions for the two sums can add to an integer only for equal denominators, and then there are $\varphi(m)$ such pairs. The mean absolute value is at most $1/Z$. In a length $R$ interval the error from replacing a full-period mean by the actual mean is at most twice the period divided by $R$ times the full-period mean absolute value. This factor is at most $T^{-a_0+o(1)}=o(\zeta)$. Summing $1/Z$ gives $w$.

For the second estimate it suffices to bound the mean of $F^2$. The period for any two choices of $Z$ is at most $(2^k Z_0)^2=T^{o(1)}$. On each batch the diagonal contributes $w_j$, and the distinct pairs contribute at most $w_j^2$. Different batches use different primes. The same period estimate and $\sum_jw_j=o(1)$ give an upper bound $(1+o(1))\prod_j(w_j+w_j^2)=(1+o(1))w$.

## 3. Passing to the residue selected by $q$

For $q\in(Q,2Q]$ call a residue $z\bmod q$ bad for the given pair if
$$
 \left|\sum_{\substack{t<R\\t\equiv z\bmod q}} A(t)
            -\frac Rq w\beta_{m,m'}\right|>\zeta\,\frac Rq w .
$$
Write $\mathcal B_q$ for these residues. We first show
$$
 \sum_{Q<q\le2Q}|\mathcal B_q|
 \ll \frac{Q(R+Q^2)}{R w\zeta^2}. \tag{11}
$$
Let $S(x)=\sum_{t<R}A(t)e^{2\pi\mathrm i t x}$. Orthogonality gives
$$
 \sum_{Q<q\le2Q}\sum_{z\bmod q}
 \left|\sum_{\substack{t<R\\t\equiv z\bmod q}} A(t)-S(0)/q\right|^2
 =\sum_{Q<q\le2Q}\frac1q\sum_{u=1}^{q-1}|S(u/q)|^2
 \ll \frac{R+Q^2}{Q}\sum_{t<R}|A(t)|^2 .
$$
Indeed, all displayed nonzero fractions are reduced since $q$ is prime. Their separation on the circle is at least $1/(4Q^2)$. Center disjoint arcs of that length at them. The central value of $|S|^2$ on an arc is at most its average there plus $2\int_{\mathrm{arc}}|S S'|$. Sum and use Cauchy–Schwarz and Parseval with $\|S'\|_2\le 2\pi R\|S\|_2$. Each bad residue contributes at least $(\zeta R w/(4Q))^2$ on the left by (10), giving (11).

When $q\nmid d$, the progression for $q$ selects
$$
 z_q=(-n-r_p)(p d)^{-1}\pmod q. \tag{12}
$$
The prime ranges ensure $q\ne p$. The next step controls these specific residues. Fix $d$ and the tuple of batches. For each $p$ with $p\nmid d$ consider all feasible $Q$ and pairs $m,m'$. For each such test use the lists
$$
 \mathcal U_q=\{(x,y)\bmod q:x\ne0,\ (-n-y)(xd)^{-1}\bmod q\in\mathcal B_q\}
$$
when $q\nmid d$ and the empty list otherwise. For each $x\ne0$ the map in $y$ is a bijection, so $|\mathcal U_q|\le q|\mathcal B_q|$. In the notation of [Theorem 1 of the inverse sieve](inverse-sieve.md), the parameters are
$$
 M_C=\frac{1}{Q}\sum_{Q<q\le2Q}(\log q)|\mathcal U_q|,
 \qquad \tau_C=100(L^2 M_C/Q^2)^{1/3}.
$$
By (11), $R\le Q^2$, $R\sim QN$ and (7),
$$
 \tau_C^3\ll \frac{L^3}{\zeta^2 Nw}
 \le \exp((-0.036+o(1))W^2),\qquad
 \tau_C\le e^{-0.011 W^2} \tag{13}
$$
for large $T$, absorbing the absolute constant in the error.

We detail why the lists can be used simultaneously. A test for $p$ is determined, for fixed $d$ and batches, by the following data.

* The block $Q$, the length $R$, and $m,m'$.
* The residues of $n+r_p$ and $pd$ at the primes of the chosen batches and modulo $[m,m']$.

These data determine the entire function $A(t)$ on its interval and hence the lists, with $n,T,d$ fixed. The block has $O(L)$ choices, the length at most $T^{a+o(1)}$ choices by (6), and the pair at most $D_*^2$ choices. The two residue vectors together have at most
$$
 (H^{kB}D_*^2)^2=\exp(O(W L^{9/10}+W^2))=T^{o(1)}
$$
choices. Thus we can select one test per prime and group by these data using at most $T^{2a}$ groups in each dyadic block of $p$ for large $T$, allowing one extra group with empty lists.

For every $p$ select a test satisfying
$$
 \frac1Q\sum_{\substack{Q<q\le2Q\\(p,r_p)\bmod q\in\mathcal U_q}}\log q
 \ \ge\ \tau_C>0 \tag{14}
$$
when any exists. Use the empty group otherwise, also for primes outside $\mathcal P$ in the inverse sieve range, or with $p\mid d$. For the empty group use $Q=2$ and the least nonnegative representative of $-n\bmod p$. The chosen $r_p$ for each nonempty test is admissible by [Corollary 4](inverse-sieve.md#4-arbitrary-representatives), since it belongs to $[0,T]$ and $p\mid n+r_p$. Apply the second conclusion of (2) there with parameters $a$ and $2a$, using $3a\le\epsilon$ and $p\le T^{1/3}$. The primes for which any test satisfies (14) have reciprocal sum $o(1)$. This is uniform over $d$ and the batches, since a failure of uniformity would provide a sequence of choices on a subsequence contradicting that conclusion.

For a nonexceptional $p$, for every feasible $Q$ and every pair, the left side of (14) is at most $e^{-0.011 W^2}$ by (13). This holds also for $\tau_C=0$ since then all lists are empty. By (12), membership in the list for $q\nmid d$ means precisely that $z_q$ is bad. The union over the at most $D_*^2$ pairs now gives
$$
 \sum_{\substack{Q<q\le 2Q,\ q\nmid d\\z_q\ \text{bad for some pair}}}\frac1q
 \le\frac{e^{-0.010 W^2}}{a_0 L}. \tag{15}
$$
Here $q>Q$ and $\log q\ge a_0 L$. We have used the explicit threshold for the union over pairs. The qualitative exceptional estimate on $p$ was used only once.

## 4. Summing the incidences

Count each retained position in (1a) once for each choice of $p,q$ from §1 dividing its label. For fixed $p,q,d$ and batches, restrict throughout to $p\nmid d$, $q\nmid d$ and feasible blocks.

When $p$ is nonexceptional and $z_q$ is good for all pairs, the number of incidences for these data is at most
$$
 \begin{aligned}
 \sum_{\substack{t<R\\t\equiv z_q\bmod q}} F(t)\mathbf{1}_{(y(t),M)=1}
 &\le \frac{R w}{q G^2}
       \left(\sum_{\substack{m,m'\mid M\\m,m'\le D_*}}\beta_{m,m'}
                          +D_*^2\zeta\right)\\
 &\ll \eta\,\frac{T w}{p q d}. \tag{16}
 \end{aligned}
$$
The first bound uses (8) and the defining tolerance on each pair. The diagonal sum is $G$, $D_*^2\zeta=o(1)$ and (9) applies. The implied constant is absolute.

For every $p,q$ we also have the bound
$$
 \sum_{\substack{Z\\p q d Z\le T}}\frac{2T}{p q d Z}
 \le \frac{2T w}{p q d} . \tag{17}
$$
Indeed a position counted must have $p q d Z\le X_i\le T$ and be a multiple of that product after adding $n$. This restriction matters when estimating exceptional cases. We need no bound on the sum of $F$ over positions with unrestricted labels in a bad residue.

For fixed $p,d$ and batches, the number of feasible dyadic blocks is $O(vW^2)$ by (6), since $k=O(W)$ and $v>0$ is fixed. The implied constant is absolute for all sufficiently large $T$ depending on $v$. The reciprocal sum of all $q$ in any one block is $O_{a_0}(1/L)$ by (4). Thus for each fixed $d$ and tuple of batches the sum of $1/(p q)$ over exceptional pairs in feasible blocks is
$$
 o(1)\,\frac{vW^2}{L}. \tag{18}
$$
For exceptional $p$ this uses the uniform $o(1)$ estimate following (14) and the whole block bound. For the other $p$ use (15) and $\sum_{p\in\mathcal P}1/p=\lambda+o(1)$.

We have
$$
 \sum_d\frac1d\ll\frac{L}{\log H},\qquad
 \sum_{\text{tuples of batches}}w\ll\frac{\log H}{\log Y}. \tag{19}
$$
In the first sum restrict to $d\le T$ with all prime factors above $H$ and bound by the Euler product in (4). In the second sum each tuple uses one batch in each of a set of distinct dyadic intervals, ordered by interval. The sum is bounded by the product over intervals of one plus the sum of the reciprocal primes there from $(Y,H]$. This is at most $\prod_{Y<\ell\le H}(1-1/\ell)^{-1}$. In particular there is no permutation factor. By (17)–(19) the exceptional incidences divided by $T$ total at most $o(1)v W^2/\log Y=o(1)$ for fixed $v$.

For (16) sum in a different order. Fix $p,q$ and the tuple of batches. Every actual incidence satisfies
$$
 \frac{T}{2^k p q Z_0 e^{h+2vW^2}}\le d\le \frac{T}{p q Z_0 e^h} . \tag{20}
$$
The lower endpoint is at least $T^{2/3-a-o(1)}$ and $a<1/9$. Cover by $O(vW^2)$ dyadic intervals. Each full dyadic interval in this cover has length at least $T^{1/2}$ for large $T$. By the uniform sieve quoted in §1, the sum of reciprocals of integers with all prime factors above $H$ in each is $O(1/\log H)$ with an absolute implied constant. This uses $\log H=o(L)$. Summing (16) over (20), the batches, and finally $p,q$, and dividing by $T$, therefore bounds this contribution by an absolute constant times
$$
  \eta\frac{v W^2}{\log H}\frac{\log H}{\log Y}(\lambda+o(1))^2
 \ll v\lambda^2 . \tag{21}
$$
The constants here are absolute. Each retained position has at least $\lambda^2/4$ choices of $p,q$. Divide by this lower bound and restore the positions discarded in §1. This yields
$$
 \limsup_{T\to\infty}\mathbb P(h\le g_i\le h+vW^2)\ll v+1/\lambda
$$
with an absolute constant. Taking $\lambda$ arbitrarily large gives (1a).

## 5. Large gaps

Let $x\le T$ be a positive integer, $J=T/x$ and $J\to\infty$. We show uniformly in $n$ that
$$
 \#\{i:X_i=x\}\ll J/\log J . \tag{22}
$$
Indeed the positive integers $(n+i)/x$ for which $x\mid n+i$ form a consecutive interval of length $J+O(1)$. When $X_i=x$ the quotient has no prime factor below $T$. Apply (8) with $M$ the product of all primes up to $D_*=J^{1/8}$. This cutoff is smaller than $T$ for large $J$. Here
$$
 G=\sum_{m\le D_*}\frac{\mu(m)^2}{\varphi(m)}\gg\log J.
$$
To see this, bound $1/\varphi(m)$ below by $1/m$ and sum over squarefree $m$. Their count up to any integer $u$ is at least $u(1-\sum_{k\ge2} k^{-2})$ by the union bound. Partial summation gives the logarithm. As in (10), each product $b_m b_{m'}$ has full-period mean $\beta_{m,m'}$ and absolute value at most one. The error in its interval average is $O(D_*^2/J)$ by periodicity. The sum over pairs gives $G+O(D_*^4/J)$ before division by $G^2$, proving (22).

For $h\ge W^2$ put $b=v(W^2+h)$. A label in (1) then satisfies $T e^{-h-b}\le x\le T e^{-h}$. The sum of reciprocals of the positive integers in this interval is at most $1+b$ by integral comparison, also when the lower endpoint is below one. By (22) the probability in (1) is $O((1+b)/h)=O(v)+o(1)$ with an absolute constant. The estimates in the two ranges apply on any subsequences belonging to them, proving (1) for arbitrary $h\ge0$.

## 6. Completion matrix

[Independent two-pass review](reviews/skeptic-gap-scale-2026-12-26.md)

| Obligation | Argument | Status |
| --- | --- | --- |
| Select disjoint prime ranges while retaining many choices | §1, second moments for divisibility | PROVEN, pen and paper |
| Control missing factors, repetitions and the tiny part | §1, truncation at $T$, (4)–(5) | PROVEN, pen and paper |
| Obtain enough incidences per simultaneous test | (6)–(7) | PROVEN, pen and paper |
| Exclude unlisted factors with a uniform saving | (8)–(10), then (16) | PROVEN, pen and paper |
| Control the actual residues of the window | (11)–(15) and [the inverse sieve, Corollary 4](inverse-sieve.md#4-arbitrary-representatives) | PROVEN, pen and paper |
| Pay the qualitative exceptional estimate once | (14), (17)–(19) | PROVEN, pen and paper |
| Recover the width of the gap interval and remove auxiliary parameters | (20)–(21) | PROVEN, pen and paper |
| Treat gaps at least $W^2$ | (22) and the harmonic sum in §5 | PROVEN, pen and paper |
| Deduce the multiplicity statement | (2)–(3) in the preamble | PROVEN, pen and paper |

The argument bounds the probability of short intervals on the scale $W^2+h$ at gap $h$ under the hypothesis $f(n,T)/T\to0$. It leaves open the possibility that the gaps spread over much larger scales. It gives no uniform positive lower bound on $f(n,T)/T$.
