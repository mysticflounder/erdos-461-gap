# Overlapping progressions in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Problem statement and notes](https://www.erdosproblems.com/461) · [Erdős Problem #461](https://www.erdosproblems.com/461)

The uniform bound remains **CONJECTURED**. This note gives a necessary condition for small $f(n,T)/T$. It concerns complete progressions of positions among the $T$ consecutive integers. At every position of every retained progression, many other retained progressions must supply additional prime factors. Along one fixed progression these sets of additional primes are disjoint. Proposition 6 shows that when the progression parameters are chosen independently of $f$, the same overlaps can coexist with at least $T/10$ distinct labels outside the union.

Let $n\ge0$ and $T\ge2$ be integers. Write $L_i=s_T(n+i)$, $f=f(n,T)$ and
$$
B=\min(T/f,\log T),\qquad H_d=\{1\le i\le T:d\mid n+i\}.
$$
Use natural logarithms and write $\mathcal P(b)$ for the set of prime factors of a positive integer $b$, with $\omega(b)=|\mathcal P(b)|$. An empty product is $1$. Fix $0<\epsilon<1/4$ and set
$$
\begin{aligned}
x&=B^{1-\epsilon}, & z&=B^{1-\epsilon/2}, &
r&=\lceil 8/\epsilon\rceil,\\
A&=B^{2^{-r}}, & y&=z^A, &
K&=\lfloor B^{\epsilon/8}\rfloor,\qquad
m=\left\lfloor\frac{\epsilon\log B}{16\log 20}\right\rfloor .
\end{aligned}
\tag{1}
$$
For squarefree $d$, let $c(d)$ be the product of its prime factors above $y$. For a family $\mathcal D$ and a position $i$ write
$$
\mathcal C_i=\{c(d):d\in\mathcal D,\ i\in H_d\}.
$$

**Theorem 1 (PROVEN, pen and paper).** There are positive constants $b_\epsilon,\delta_\epsilon$ such that whenever $B\ge b_\epsilon$ there is a family $\mathcal D$ of squarefree positive integers with the following properties.

1. Its reciprocal sum is at least $\delta_\epsilon$. Every $d\in\mathcal D$ lies in $[T/z,T/x]$, all its primes exceed $z$, and $d/c(d)\le\sqrt y$. It has a prime factor above $T^{1-\epsilon}$.
2. Fix any $d\in\mathcal D$, any $i\in H_d$ and any set $\mathcal E\subseteq\mathcal C_i$ of at most $K$ elements. Then
   $$
   \left|\bigcup_{c'\in\mathcal C_i\setminus\mathcal E}
          \bigl(\mathcal P(c')\setminus\mathcal P(d)\bigr)\right|\ge m+1.
   \tag{2}
   $$
3. The union of the $H_d$ for $d\in\mathcal D$ has at most $f$ positions. Every position $i$ in that union satisfies
   $$
   |\mathcal C_i|\ge K+2,\qquad L_i\ge (T/z)y^{m+1}.
   \tag{3}
   $$
   For fixed $d$, the sets in (2) with $\mathcal E=\varnothing$ are pairwise disjoint over $i\in H_d$.

**Application (PROVEN, pen and paper).** Each $H_d$ in the theorem contains at least $\lfloor x\rfloor$ positions and at most $\lceil z\rceil$, since its step is $d$ and it contains every position in one residue class. Along any sequence with $f/T\to0$, we have $T\to\infty$ by $f\ge1$, and $B\to\infty$, so Theorem 1 applies eventually.

The [divisor-marginal construction](divisor-marginals.md) concerns real weights without specified positions. Here a single position can force us to discard a whole progression. The argument counts the discarded progressions before estimating the reciprocal weight that remains. The [gap dispersion theorem](gap-dispersion.md) treats the distribution of $\log(T/L_i)$ under divisor counts alone. We use only its elementary prime sums.

## 1. Divisors of comparable size

Throughout the proof $\epsilon$ is fixed, and all estimates are uniform as $B\to\infty$. Since $B\le\log T$, we have $\log y=o(\log T)$ and $y^r<T$ for sufficiently large $B$. We use [Lemma 2 of the gap dispersion note, (3) and (4)](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap),
$$
\sum_{p\le V}\frac{\log p}{p}=\log V+O(1),\qquad
\sum_{p\le V}\frac1p=\log\log V+c_0+O(1/\log V).
\tag{4}
$$
Here and below $p$ denotes a prime. In particular
$\prod_{U<p\le V}(1+1/p)\asymp(\log V)/(\log U)$
for $2\le U\le V$, by taking logarithms and summing the errors $O(p^{-2})$.

For a squarefree integer $b$ put
$$
\Phi(b)=\sum_{\substack{u,v\mid b,\ (u,v)=1\\
                  |\log(u/v)|\le\log y}}10^{-\omega(u)} .
\tag{5}
$$
The sum is over ordered pairs and includes $(1,1)$. For bounded $\Phi(b)$ there are few such pairs with a prescribed upper bound on $\omega(u)$, even if $\omega(v)$ is unrestricted. We will need this asymmetry when deleting progressions.

**Lemma 2 (PROVEN, pen and paper).** Put $V=T^{\epsilon/100}$. There is an absolute constant $C$ such that the squarefree integers $w$ with prime factors in $(y,V]$, $w\le T^{\epsilon/2}$ and $\Phi(w)\le C$ satisfy
$$
\sum_w\frac1w\gg \frac{\log V}{\log y}.
\tag{6}
$$

**Proof.** Include each prime $p\in(y,V]$ independently in a random product $W$ with probability $1/(p+1)$. Then
$$
\mathbb P(W=w)=\frac{1/w}{\prod_{y<p\le V}(1+1/p)}
$$
for every squarefree product of these primes. By (4),
$\mathbb E\log W\le\log V+O(1)$, so the probability of $W>T^{\epsilon/2}$ is at most $1/10$ for large $B$.

For each integer $j\ge0$ with $y^{e^j}\le V$ write
$$
V_j=\min(V,y^{e^{j+1}}),\qquad
N_j=\#\{p\mid W:p\le V_j\}.
$$
Because $e^j\le(\log V_j)/(\log y)\le e^{j+1}$, equation (4) gives $\mathbb E N_j=j+O(1)$. Let $G$ be the event that $N_j\le 1.1j+D$ at every such $j$, with $D$ an absolute constant. To see that we can arrange $\mathbb P(G^c)\le1/10$, use independence to get
$$
\mathbb E e^{tN_j}
\le \exp\bigl((e^t-1)(j+O(1))\bigr).
$$
Choose $t>0$ with $e^t-1<1.1t$. Markov's inequality and summation of a geometric series bound the failure probability by $O_t(e^{-tD})$. Fix a sufficiently large $D$.

We next bound $\mathbb E[\mathbf{1}_G\Phi(W)]$. Assign each pair in (5) except $(1,1)$ to the index $j$ for which the largest prime $p$ of $uv$ satisfies
$$
e^j\le\frac{\log p}{\log y}<e^{j+1}.
$$
Write $F_j(W)$ for the contribution assigned to $j$. On $G$ we have $1\le2^{1.1j+D}2^{-N_j}$. In the probability law obtained by multiplying the original probabilities by $2^{-N_j}$ and dividing by
$$
Z_j=\mathbb E\,2^{-N_j}
=\prod_{y<p\le V_j}\left(1-\frac1{2(p+1)}\right)
\ll e^{-j/2},
$$
the primes up to $V_j$ in the sample remain independent and have inclusion probabilities $1/(2p+1)$. The bound on $Z_j$ uses $\mathbb E N_j=j+O(1)$.

In this new law, fix the two coprime products of the primes of $u,v$ other than the largest prime $p$. For each choice of whether $p$ divides $u$ or $v$, condition (5) restricts $\log p$ to an interval of length $2\log y$ with lower endpoint, after intersection with the range for $j$, at least $e^j\log y$. The reciprocal sum of such primes is $O(e^{-j})$ by (4), since $\log(1+2e^{-j})\le2e^{-j}$ and the endpoint errors are $O(e^{-j}/\log y)$. Including an endpoint prime separately respects this bound. Sum over the remaining prime choices, dropping the ordering restriction after bounding the sum over $p$. Each remaining prime may be unused, in $u$, or in $v$. Independence therefore bounds the expectation of $F_j$ in the new law by
$$
O(e^{-j})\prod_{y<p\le V_j}
  \left(1+\frac{1+1/10}{2p+1}\right)
\ll e^{-j+0.55j}
$$
by (4). Returning to the original law gives
$$
\mathbb E[\mathbf{1}_G F_j(W)]\ll_D
\exp\bigl((1.1\log 2-1/2-1+0.55)j\bigr).
$$
The exponent coefficient is negative. Summing and adding the term $(1,1)$ gives an absolute bound for $\mathbb E[\mathbf{1}_G\Phi(W)]$. Markov's inequality now gives a fixed $C$ with $\mathbb P(G,\Phi(W)>C)\le 1/10$. The event in (6) has probability at least $7/10$. Multiplying by the normalizing product proves (6). $\square$

## 2. The initial family of progressions

**Lemma 3 (PROVEN, pen and paper).** There is a family $\mathcal D_0$ satisfying part 1 of Theorem 1 with a positive lower bound depending only on $\epsilon$. It can be chosen so that
$$
\Phi(c(d))\le C\quad(d\in\mathcal D_0),\qquad
\left|\log\frac{c(d)}{c(d')}\right|\le\log y
\quad(d,d'\in\mathcal D_0)
\tag{7}
$$
with $C$ as in Lemma 2.

**Proof.** Let $\mathcal A$ consist of the squarefree products $a\le\sqrt y$ of primes in $(z,y^{1/16}]$. We have
$$
\sum_{a\in\mathcal A}\frac1a\asymp A.
$$
Indeed, before the size restriction the sum is the product of $1+1/p$ over this prime range and has order $(\log y)/(\log z)$ by (4). Under weights proportional to $1/a$ before restriction the prime indicators are independent with probabilities $1/(p+1)$ as in Lemma 2. Thus the mean of $\log a$ is at most $(\log y)/16+O(1)$ by (4). Markov's inequality leaves a positive fraction of the weight below the size cutoff.

Take every $a\in\mathcal A$ and every $w$ in Lemma 2. Complete $aw$ to $d=awP$ by taking all primes $P$ in
$$
\frac{T}{zaw}<P\le\frac{T}{xaw}.
\tag{8}
$$
Since $za=T^{o(1)}$ uniformly and $w\le T^{\epsilon/2}$, the lower endpoint exceeds $T^{1-\epsilon}$ for large $B$. Hence $P$ is the unique such large prime of $d$, and $a,w,P$ are recovered from $d$ by their disjoint prime ranges. All products are squarefree, $c(d)=wP$ and $d/c(d)=a$.

Set $U=T/(zaw)$. By (4) the reciprocal sum in (8) is
$$
\log\left(1+\frac{\log(z/x)}{\log U}\right)+O(1/\log T)
\gg_\epsilon \frac{\log B}{\log T}.
$$
Here $\log U\asymp\log T$ and $\log(z/x)=(\epsilon/2)\log B\to\infty$, uniformly for all $a,w$. Multiplying the three weight bounds gives
$$
\sum_{d\in\mathcal D_0}\frac1d\gg_\epsilon
A\frac{\log V}{\log y}\frac{\log B}{\log T}
\gg_\epsilon 1 .
$$

If $P$ occurs in one of the coprime divisors of $wP$ in (5), that divisor divided by the other is at least $P/w>T^{1-3\epsilon/2}>y$. Thus $\Phi(wP)=\Phi(w)\le C$. For the second assertion of (7), the ratio of any two values $d/a$ is at most $(z/x)\sqrt y\le y$ for large $B$, since $\log y=A\log z$ and $A\to\infty$. $\square$

## 3. How many progressions can a position remove?

We first give a finite counting argument. For a finite set $\mathcal C$ of squarefree integers satisfying (7), call a member $c$ removable if some $\mathcal E\subseteq\mathcal C$ of size at most $K$ satisfies
$$
\left|\bigcup_{b\in\mathcal C\setminus\mathcal E}
          \bigl(\mathcal P(b)\setminus\mathcal P(c)\bigr)\right|\le m.
\tag{9}
$$

**Lemma 4 (PROVEN, pen and paper).** Start with any such set and delete members until it is empty or the procedure stops. At some deletions charge the member being deleted, provided it is removable in the current collection. Other deletions may be arbitrary and carry no charge. The total number of charges is at most
$$
K+2^m(K+C10^m)\ll B^{3\epsilon/16}.
\tag{10}
$$

**Proof.** List the charged members $c_1,\ldots,c_s$ in their order of deletion. If $s=0$ the bound holds. At the deletion of $c_1$, every later charged member is still present. Except for at most $K$ members in the exceptional set from (9), their prime sets outside $c_1$ are subsets of a single set of size at most $m$. Put $c_1$ itself in the group with empty subset. This partitions all but at most $K$ charges into at most $2^m$ groups.

Within a group let $c_h$ be its first charged member. Except for at most $K$ later members, the members $c_j$ of this group, including $c_h$, have at most $m$ primes outside $c_h$ by (9) at its deletion. Put $g=\gcd(c_j,c_h)$, $u=c_j/g$ and $v=c_h/g$. The factors outside $c_1$ are the same for $c_j$ and $c_h$, so squarefreeness gives $u,v\mid c_1$. The pair is coprime, $\omega(u)\le m$, and $|\log(u/v)|\le\log y$ by (7). The pair determines $c_j=c_h u/v$. Each such pair contributes at least $10^{-m}$ to $\Phi(c_1)$, so there are at most $C10^m$ nonexceptional charges in the group. Summing proves the first bound. The second uses $K\le B^{\epsilon/8}$ and $2^m\le20^m\le B^{\epsilon/16}$. $\square$

## 4. Removing whole progressions

**Proof of Theorem 1.** Define $H=\{1\le i\le T:L_i\ge T\}$. If two distinct positions have the same label, that label divides their nonzero difference of absolute value less than $T$. Thus $|H|\le f\le T/B$.

Starting with $\mathcal D_0$ from Lemma 3, delete all $d$ whose $H_d$ contains a position outside $H$. This costs at most $f$ deletions. In fact $d\mid n+i$ implies $d\mid L_i$ because $d<T$. Two distinct initial $d,d'$ cannot divide a common label below $T$. Neither divides the other, since a nontrivial quotient would be greater than $z$ while their ratio is at most $z/x<z$. A prime of $d'$ outside $d$ then gives $\operatorname{lcm}(d,d')>dz\ge T$. Assigning one label below $T$ to each deleted $d$ therefore assigns distinct labels, even when a label occurs at several positions. Each deletion costs at most $z/T$ in reciprocal sum, so this step costs at most $z/B=B^{-\epsilon/2}$.

For each position $i$ put
$$
M_i=\#\{a\in\mathcal A:a\mid L_i\}.
$$
We claim
$$
\frac1T\sum_{i=1}^T M_i^r\ll_\epsilon B .
\tag{11}
$$
Expand the power as a sum over ordered $r$-tuples in $\mathcal A$. Their least common multiple $\ell$ is at most $y^{r/2}<T$. Its incidence is exactly the condition $\ell\mid n+i$, which holds at most $T/\ell+1\le 2T/\ell$ times. Dropping the size cutoff on the $a$'s after replacing the incidence by its bound gives
$$
\frac1T\sum_{i=1}^T M_i^r
\le 2\prod_{z<p\le y^{1/16}}\left(1+\frac{2^r-1}{p}\right)
\ll_r A^{2^r-1}\le B.
$$
There are $2^r-1$ nonempty choices of tuple slots for each prime in the least common multiple. The product bound uses (4) and the definition of $A$. This proves (11). Hölder's inequality now yields
$$
\sum_{i\in H} M_i
\le |H|^{1-1/r}\left(\sum_i M_i^r\right)^{1/r}
\ll_\epsilon T B^{-1+2/r}.
\tag{12}
$$

Maintain the current collections $\mathcal C_i$ as the family shrinks. Whenever a member $c$ of some $\mathcal C_i$ is removable under (9), delete **all** remaining $d$ with $c(d)=c$ and $i\in H_d$. Charge this operation to the member $c$ at position $i$. The operation deletes at least one integer from a finite family. It costs at most $M_i$ deletions because every such $d$ has the form $ac$ with $a\mid L_i$. The member $c$ disappears from $\mathcal C_i$. At other positions some members may also disappear, without charge there. Lemma 4 applies to each position's shrinking collection, including these uncharged deletions.

All charges occur at positions in $H$. By (10) and (12) the total reciprocal sum lost in this process is
$$
\ll_\epsilon \frac zT B^{3\epsilon/16}\sum_{i\in H}M_i
\ll_\epsilon B^{-\epsilon/2+3\epsilon/16+2/r}
\le B^{-\epsilon/16}
$$
up to a constant depending on $\epsilon$, since $2/r\le\epsilon/4$. Combined with the first deletion step, this is $o(1)$. At termination the surviving family $\mathcal D$ has reciprocal sum bounded below by a positive constant depending only on $\epsilon$.

Every surviving $H_d$ is contained in $H$. Since the primes of $c'\in\mathcal C_i$ exceed $y$, removing $\mathcal P(d)$ from $\mathcal P(c')$ gives the same set as removing $\mathcal P(c(d))$. The absence of removable members therefore gives (2). If $|\mathcal C_i|\le K+1$ at a touched position, discarding every member other than $c(d)$ would give an empty union, contradicting (2). Each prime in (2) divides an integer $d'<T$ through $i$, hence divides $L_i$. These primes exceed $y$ and are outside $d$, so $L_i\ge d y^{m+1}$, proving (3).

Finally, a prime $q$ in the sets for two positions $i,j\in H_d$ divides $i-j$ and is coprime to $d$. It divides $(i-j)/d$, whose absolute value is less than $T/d\le z<y<q$. Hence $i=j$. This proves the disjointness and completes the proof. $\square$

**Corollary 5 (PROVEN, pen and paper).** For every retained $d$ and every $i\in H_d$, the $m+1$ additional primes may be chosen from $m+1$ distinct members of $\mathcal C_i$ other than $c(d)$. In particular, the whole progression $H_d$ requires at least $(m+1)\lfloor x\rfloor$ distinct prime divisors above $y$ outside $d$ among the $L_i$ for $i\in H_d$.

**Proof.** For large $B$ we have $K\ge m$. At each step ignore the previously used members of $\mathcal C_i$. By (2) at least $m+1$ primes are still available, so one can choose a prime outside the at most $m$ already used and a remaining member containing it. Use disjointness across positions for the last assertion. $\square$

## 5. Sparse unions can coexist with a linear number of labels

In this section $b$ is a free parameter. Define
$$
U_b(n,T)=\bigcup_{T/b\le d<T} H_d,\qquad
\Delta=1-\frac{1+\log\log 2}{\log 2},\qquad
F(T)=(\log T)^\Delta(\log\log T)^{3/2-\Delta}.
$$
We restrict $d$ to integers. Here $\Delta$ lies in $(0,1)$, since $\log 2\in(1/e,1)$ and $\log s<s-1$ for $0<s<1$.

**Proposition 6 (PROVEN, pen and paper using Ford’s published estimate).** There is an absolute $\lambda>0$ such that for all sufficiently large $T$, with $b=\lambda F(T)$, some $n\ge0$ satisfies
$$
|U_b(n,T)|\le T/b,\qquad f(n,T)\ge T/10.
\tag{13}
$$
Moreover, for at least $T/10$ positions $i$ **outside** $U_b(n,T)$, the integer $n+i$ has two distinct prime divisors in $(\sqrt T,T)$. For each fixed $\epsilon$ in the range of Theorem 1 and all sufficiently large $T$, such a window admits every conclusion of Theorem 1 and Corollary 5 with $b$ in place of $B$ in the parameters (1). In particular, $b\to\infty$ even though the actual $B=\min(T/f,\log T)$ is at most $10$.

**Proof.** We first compute the mean size of $U_b$. Let $D(X,Y,Z)$ count the positive integers at most $X$ with a divisor in $(Y,Z]$. We use [Kevin Ford, *The distribution of integers with a divisor in a given interval*, Annals of Mathematics 168 (2008), Theorem 1(v), third case, p. 371](https://annals.math.princeton.edu/2008/168-2/p01). For sufficiently large $Y$ with $Y\le\sqrt X$ and $2Y\le Z\le Y^2$, that estimate gives
$$
\frac{D(X,Y,Z)}X\asymp
\frac{u^\Delta}{(\log(2/u))^{3/2}},
\qquad u=\frac{\log(Z/Y)}{\log Y}.
\tag{14}
$$
Ford gives the fixed-ratio divisor estimate in [Corollary 2, p. 372, and the application to the multiplication table problem in Corollary 3, p. 373](https://ford126.web.illinois.edu/wwwpapers/hxyz.pdf). Here we use the interval estimate (14) itself.

Take $M=\operatorname{lcm}(1,\ldots,T)$ and choose $n$ uniformly in $\{0,\ldots,M-1\}$. For a fixed $i$, reduction of $n+i$ to $\{1,\ldots,M\}$ preserves all divisibility tests by $d\le T$ and is uniform there. The two endpoint conventions cost at most $b/T+1/T$ in probability. Thus
$$
\mathbb E\frac{|U_b|}T
=\frac{D(M,T/b,T)}M+O(b/T).
$$
For any fixed $\lambda>0$, $b=\lambda F(T)$ tends to infinity and $b\le\log T$ eventually. Also $M\ge T(T-1)(T-2)/2$ by taking the least common multiple of the last three terms. Hence $Y=T/b$ and $Z=T$ satisfy $2Y\le Z\le Y^2$ and $Z\le\sqrt M$ for large $T$. Here
$$
u\sim \frac{\Delta\log\log T}{\log T},\qquad
\log(2/u)\sim\log\log T .
$$
Equation (14) gives $\mathbb E(|U_b|/T)\asymp 1/F(T)$, with absolute comparison constants for sufficiently large $T$ depending on $\lambda$. In particular the upper comparison constant can be chosen independently of fixed $\lambda$, since both displayed ratios tend to one for every such $\lambda$. Choose $\lambda$ sufficiently small. Markov's inequality gives $\mathbb P(|U_b|>T/b)\le1/80$ for all sufficiently large $T$.

For the same random $n$ and a fixed $i$, the events $p\mid n+i$ for primes $\sqrt T<p<T$ are independent with probabilities $1/p$, by the Chinese remainder theorem. With all primes in this range, the probability of at least two such factors is
$$
1-\prod_p(1-1/p)\left(1+\sum_p\frac1{p-1}\right)
\longrightarrow 1-\frac{1+\log 2}{2}>\frac18 .
$$
Indeed (4) gives $\sum_p1/p\to\log 2$, while $\sum_p1/p^2=o(1)$. Let $R$ be the set of positions with at least two such primes and $E$ the event $|U_b|\le T/b$. Summing over $i$ gives $\mathbb E(|R|/T)>1/8$ for large $T$. Therefore
$
\mathbb E\left[\mathbf{1}_E\frac{|R\setminus U_b|}{T}\right]
\ge \mathbb E\frac{|R|}{T}-\mathbb P(E^c)-\frac1b
> \frac18-\frac1{80}-\frac1b > \frac1{10}
$
for large $T$. Some $n$ has $E$ and $|R\setminus U_b|\ge T/10$. Two such primes force $L_i>T$, so each of these positions contributes a distinct label. This proves (13).

Finally, use $b$ in (1). The construction of $\mathcal D_0$ and the bounds in §§1–3 use only that this parameter tends to infinity and is at most $\log T$. Every initial $d$ satisfies $T/b\le T/z\le d<T$, so all its positions are in $U_b$. Run §4 with $H=U_b$ and omit the initial deletion of progressions. Bound (11) holds unchanged, and (12) uses $|U_b|\le T/b$. The remaining proof of (2), (3), disjointness and Corollary 5 applies directly. The union of the surviving progressions has size at most $T/b\le T/10\le f$ for sufficiently large $T$. $\square$

## 6. Completion matrix

| Obligation | Statement | Label | Status | Evidence |
|---|---|---|---|---|
| A1 | Prime sums (4) | PROVEN (paper) | ✅ done | [Gap dispersion, Lemma 2](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) |
| A2 | Positive reciprocal weight with bounded $\Phi$ | PROVEN (paper) | ✅ done | §1, Lemma 2 |
| A3 | Initial progressions and both estimates in (7) | PROVEN (paper) | ✅ done | §2, Lemma 3 |
| A4 | Number of charged deletions at one position | PROVEN (paper) | ✅ done | §3, Lemma 4 |
| A5 | Cost of deleting progressions meeting a label below $T$ | PROVEN (paper) | ✅ done | §4, first step |
| A6 | Moment estimate and summed deletion cost | PROVEN (paper) | ✅ done | §4, (11)–(12) |
| A7 | Surviving progressions, (2)–(3), disjointness and Theorem 1 | PROVEN (paper) | ✅ done | §4 |
| A8 | Distinct choices of witnesses | PROVEN (paper) | ✅ done | §4, Corollary 5 |
| F1 | Divisor-interval estimate (14) | PROVEN (published proof) | ✅ done | §5, Ford, Theorem 1(v) |
| F2 | Mean union size and a shift with at least $T/10$ high labels outside $U_b$ | PROVEN (paper) | ✅ done | §5 |
| F3 | Transfer of Theorem 1 and Corollary 5 to the external parameter | PROVEN (paper) | ✅ done | §5, Proposition 6 |
| F4 | Lean support for Ford's estimate, outside the paper proof | | ⬜ open | `{{NEEDS_RESEARCH}}` |
| A9 | Unrestricted linear lower bound for $f$ | CONJECTURED | ⬜ open | `{{NEEDS_PROOF}}` |

## 7. Remaining question

Theorem 1 describes the configuration forced when $B$ is large. A bound on $B$ independent of $n$ and $T$ remains to be proved. The extra primes are disjoint along each individual progression. If an additional prime occurs at two positions, the positions are congruent modulo that prime. Counting the witnesses from Corollary 5 separately on each progression does not control this reuse.

Proposition 6 shows why it matters that $B$ in Theorem 1 depends on $f$. Even a sparse union of *all* the progressions with step between $T/b$ and $T$ can coexist with many labels above $T$ outside that union. The order from (14) is for the mean over shifts. No extremal order for the sparsest union is asserted.

1. One direction is to relate the overlap to the other positions in the window. In a counterexample the entire set $H$ of positions with labels at least $T$ would have size at most $f=o(T)$.
2. A narrower question is whether large overlaps together with sparsity of the *entire* set $H$ force linearly many distinct labels below $T$.

[Mathematical audit](reviews/skeptic-progression-overlap-2026-12-26.md)
