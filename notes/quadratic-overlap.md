# Overlap of quadratic progressions for Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The uniform lower bound remains **CONJECTURED**. The [first upper construction](upper-bound.md) places all the progressions of sufficiently large prime difference in a small common set. Its proof counts possible outputs for each progression index separately. Could a smaller common set work well below that cutoff by counting overlaps between indices, or by retaining only prime differences? We answer this for the quadratic representatives used there, including an extra factor that permits the [prime-power](prime-powers.md) and [typical-fibre](typical-fibres.md) variants.

## 1. Statement

Let $T\to\infty$ through integers, $L=\log T$, $W=\log L$. Take
$$
 Q=PR\le T,\qquad (P,R)=1,\qquad
 P\ \text{odd and squarefree},\qquad
 m=\omega(P)\asymp L/W,\qquad \log R=o(m),
$$
where $\omega$ counts distinct prime divisors. For each prime $p\mid P$ choose $a_p,b_p,c_p$ modulo $p$ with $a_p\ne0$. Choose any map $x_R$ on the residues modulo $R$. For each integer $d$ let $x(d)$ be the unique integer in $[0,Q)$ satisfying
$$
 x(d)\equiv a_pd^2+b_pd+c_p\pmod p\quad(p\mid P),\qquad
 x(d)\equiv x_R(d\bmod R)\pmod R.
$$
The choice of representative in $[0,Q)$ matters. Define
$$
 I_d=\{0\le i<T:i\equiv x(d)\pmod d\}
$$
on integer positions. These include hits with negative progression index.

**Theorem 1 (PROVEN, pen and paper).** Fix $C>1$. Write $U=2^mR$. For $1\le Z\le L$ take $M=U/Z$, $M\le J\le 2^{Cm}$ and $\Delta=\log(J/M)$. For any subset $\mathcal D$ of the primes in
$$
 \frac{T}{J}\le d\le\frac{T}{M}
$$
we have, uniformly in the maps and the subset,
$$
 \left|\bigcup_{d\in\mathcal D} I_d\right|
 = T\sum_{d\in\mathcal D}\frac1d+
 O\!\left(\frac{T(ZW^2+\Delta^2)}{L^2}\right). \tag{1}
$$
For $Z=1$ the upper endpoint can be increased to $T/2^m$ at an additional error $O(T(1+\log R)/L)=o(T/W)$.

For the [original representatives](upper-bound.md#a-common-set-of-positions-for-the-large-primes) take $P=Q$, $R=1$ and $x(d)=d^2\bmod Q$. For [the prime-power variant](prime-powers.md) and [the typical-fibre variant](typical-fibres.md#covering-the-actual-positions) take $P$ to be the product of primes of exact exponent one. Their cutoff estimates give $m\sim L/W$ and $\log R=O(\sqrt L)$, so the additional error is $o(T/W^2)$. In all three cases the full prime range from $T/2^{Cm}$ through $T/2^m$ occupies
$$
 ((C-1)\log 2+o(1))\,T/W
$$
positions by the [prime reciprocal estimate](upper-bound.md#sizes-of-the-parameters). Thus extending the logarithmic length of the range by a fixed factor beyond the leading cutoff cannot keep this union of size $o(T/W)$. This conclusion concerns the union itself. It leaves open how many of these positions would already contribute distinct smooth components.

## 2. Averaging the local collisions

We have $\log Q\asymp L$ since $P\ge m!$. Write
$$
 H=M/L.
$$
We use $J=Q^{o(1)}$. For $q=p\mid P$ prime or $q=R$, let $x_q$ be the corresponding local map. Set
$$
 K_q(j,k)=\frac q{\varphi(q)^2}
 \#\{d,e\in(\mathbb Z/q\mathbb Z)^\times:
        x_q(d)+jd=x_q(e)+ke\bmod q\},\qquad
 K(j,k)=K_R(j,k)\prod_{p\mid P}K_p(j,k).
$$
Use $K_1=1$. For fixed $j$, the mean of $K_q$ over $k\bmod q$ is one because $e$ is a unit. Also $0\le K_R\le R$.

Call $p\mid P$ a match for $j,k$ when
$$
 j+b_p=\pm(k+b_p)\pmod p.
$$
Put $V_p=K_p-1$. Completing squares gives
$$
 (2a_pd+j+b_p)^2-(2a_pe+k+b_p)^2
   =(j+b_p)^2-(k+b_p)^2\pmod p. \tag{2}
$$
Before restricting to units, a nonmatch has $p-1$ solutions by factoring the difference of squares. A match has $2p-1$ by taking two lines. Excluding zero arguments removes at most four solutions. Consequently, for an absolute $B$,
$$
 |V_p|\le B/p+\mathbf1_{\{p\ \mathrm{matches}\}},\qquad
 \sum_{k\bmod p}|V_p(j,k)|\le B+2. \tag{3}
$$

**Lemma 2 (PROVEN, pen and paper).** For fixed $j$ and any interval of $D$ consecutive integers $k$ with $H\le D\le 4J$,
$$
 D^{-1}\sum_k K(j,k)\ll 1+UW/D. \tag{4}
$$
For each fixed $\eta>0$, in any interval of diameter at most $4J$ only $O_\eta(1)$ integers $k$ have at least $\eta m$ matches. The same bound holds when the product of the matching primes is at least $P^\eta$.

*Proof.* To prove both counting bounds, associate to $k$ the set of pairs $(p,k\bmod p)$ for its matches. There are at most two possible pairs per prime. Give each pair weight one in the first assertion and $\log p$ in the second. Write $F=m$ or $F=\log P$ respectively. Total available weight is at most $2F$. Two distinct integers $k,k'$ have intersection of weight at most $\omega(|k-k'|)=o(m)$ or $\log(4J)=o(\log P)$ respectively. The first estimate follows from $\omega(n)!\le n$. If $N$ sets have weight at least $\eta F$, Cauchy–Schwarz applied to the number of sets containing each pair gives
$$
 (\eta NF)^2\le 2F(NF+o(F)N^2),
$$
as required.

Expand $K_R\prod_{p\mid P}(1+V_p)$. The empty term contributes $1+O(R/D)$ to the mean. For a nonempty set of $s$ primes the term has zero mean on a period $R\prod p$ by the Chinese remainder theorem. Its absolute sum there is at most $R(B+2)^s$ by (3). Thus the terms of sizes $1\le s\le\varepsilon m$ contribute at most
$$
 \frac RD\sum_{1\le s\le\varepsilon m}\binom ms(B+2)^s=o(1)
$$
in absolute value after averaging, by $\binom ms\le(em/s)^s$ for sufficiently small fixed $\varepsilon>0$.

Split the reciprocal sum at $L^2$ to get $\sum_{p\mid P}1/p\le\log W+O(1)$. For each unit $d$ there are at most two solutions $e$ modulo a prime $p\mid P$, so $K_p\le 2p/(p-1)$. Consequently $K\ll UW$. At any one $k$ the absolute sum of terms with $s\le\varepsilon m$ is at most $R\sum_{s\le\varepsilon m}\binom ms(B+2)^s\le U$. Thus the $O_\varepsilon(1)$ integers with at least $\varepsilon m/2$ matches cost $O(UW/D)$ in the mean of the remaining terms by subtraction. For the other integers every remaining term uses at least $r=\lfloor\varepsilon m/2\rfloor$ nonmatches. With $U_1=B\sum_{p\mid P}1/p=O(\log W)$ the whole tail at each such integer, summed in absolute value, is bounded by
$$
 R\,2^m e^{U_1}\frac{U_1^r}{r!}=o(1)
$$
by expanding first over nonmatches. This proves (4). $\square$

## 3. Counting in boxes when many primes do not match

Let $N$ be the product of the nonmatching primes of $P$ for $j,k$. We count pairs of primes $d,e$ satisfying
$$
 x(d)+jd\equiv x(e)+ke\pmod Q . \tag{5}
$$
Throughout the box counts, the primes $d,e$ are coprime to $Q$, at most $T$ and at least $T/J$. Take $H\le |j|\le |k|\le J$ and set
$$
 A=\min(Q/|j|,T/M),\qquad D=\min(Q/|k|,T/M).
$$
Both lengths are $Q^{1-o(1)}$. The box consists of an interval of length $A$ for $d$ and one of length $D$ for $e$.

**Lemma 3 (PROVEN, pen and paper).** If $N\ge Q^{1/3}$, the number of these pairs in any such box is
$$
 \ll \frac{AD}{Q L^2}K(j,k)+Q^{1-1/20}. \tag{6}
$$

*Proof.* Let $\mathcal S$ be the pairs of units modulo $Q$ satisfying (5). By the Chinese remainder theorem
$$
 |\mathcal S|=\frac{\varphi(Q)^2}{Q}K(j,k).
$$
Write $e_q(t)=\exp(2\pi i t/q)$. We first show
$$
 \left|\sum_{(d,e)\in\mathcal S} e_Q(ud+ve)\right|
 \le Q^{1+o(1)}
       \left(\frac{\gcd(u,v,N)}{N}\right)^{1/4}. \tag{7}
$$
For a nonmatch at $p$, factoring (2) gives invertible affine coordinates $z,w$ with $zw$ a nonzero constant. When $(u,v)$ is nonzero modulo $p$, the complete local sum before excluding zero arguments has absolute value
$$
 \left|\sum_{z\ne0}e_p(\alpha z+\beta/z)\right|,
 \qquad (\alpha,\beta)\ne(0,0).
$$
For completeness its fourth moment summed over $\alpha,\beta$ is at most $3p^4$. By orthogonality it is $p^2$ times the number of two ordered pairs of nonzero elements with the same sum and the same sum of reciprocals. For nonzero sum the product is determined, giving at most two choices for the second pair. Zero sum gives $(p-1)^2$ possibilities in total. Replacing $(\alpha,\beta)$ by $(t\alpha,\beta/t)$ gives $p-1$ distinct frequencies of the same absolute value, so each sum is $O(p^{3/4})$. Removing at most four solutions preserves the bound. At other primes of $P$ use $2p$, and at $R$ use $R^2$. The local frequencies differ from $u,v$ by multiplication by units in the Chinese remainder decomposition. Since $R\,O(1)^m=Q^{o(1)}$, multiplication proves (7).

Take positive integers $r,s$ coprime to $Q$ with $r,s\le Q^{1/100}$. Impose $r\mid d$, $s\mid e$ in the box and count all integer pairs mapping to $\mathcal S$. Their number is
$$
 \frac{|\mathcal S|AD}{Q^2rs}+O(Q^{1-1/12+o(1)}). \tag{8}
$$
Indeed the constant Fourier coefficient gives the main term up to $Q^{o(1)}$ by rounding the lengths and using $|\mathcal S|\le Q^{1+o(1)}$. At frequency $u$ the absolute Fourier coefficient for the first interval with this divisibility restriction, normalized by $Q$, is $O(1/(1+|ru|_Q))$ by the geometric sum, with $|a|_Q$ the least absolute residue. The second interval has the analogous bound with $s,v$. Use
$$
 \gcd(u,v,N)^{1/4}\le\sum_{g\mid N,\ g\mid u,\ g\mid v}g^{1/4}.
$$
For each $g$, the sum of the two coefficient bounds multiplied together over $(u,v)\ne(0,0)$ modulo $Q$ with $g\mid u,v$ is $O((\log Q)^2/g)$. Indeed multiplication by $r,s$ permutes multiples of $g$, and the sum over nonzero multiples in one variable is $O((\log Q)/g)$. As $N$ has at most $2^m$ divisors, (7) gives (8).

To impose primality use the [elementary upper sieve weights](large-prime-lines.md#1-an-elementary-upper-sieve) with its parameter $X=Q^{12/1000}$, forbidding the zero class at odd primes up to $X^{c_0}$ coprime to $Q$. They have
$$
 \lambda_1=1,\qquad |\lambda_a|\le a,\qquad a\le Q^{1/1000},
 \qquad
 \sum_{a,b}\frac{\lambda_a\lambda_b}{[a,b]}
 \ll\prod_{\substack{3\le p\le X^{c_0}\\p\nmid Q}}
       (1-1/p)\ll\frac{Q}{\varphi(Q)L},
$$
where $[a,b]$ denotes the least common multiple. The final estimate uses the prime product bound and $\log Q\asymp L$. Multiply the two nonnegative weights
$(\sum_{a\mid d}\lambda_a)^2$ and $(\sum_{b\mid e}\lambda_b)^2$. Each prime pair under consideration has weight one since its entries exceed the sieve range. Expanding and using (8) with the two least common multiples gives main term at most a constant times
$$
 \frac{|\mathcal S|AD}{Q^2}
 \left(\frac Q{\varphi(Q)L}\right)^2
 =\frac{AD}{QL^2} K(j,k).
$$
The total error is $O(Q^{1-1/12+8/1000+o(1)})$, which proves (6). $\square$

## 4. Counting in boxes when many primes match

**Lemma 4 (PROVEN, pen and paper).** In the same boxes, if $N<Q^{1/3}$ the number of pairs of **distinct** primes satisfying (5) is
$$
 \ll \frac{AW}{L^2}\left(1+\frac{U}{|j|}\right). \tag{9}
$$

*Proof.* At a matching prime the two lines in (2) have equations
$$
 e\equiv \sigma d+c_{p,\sigma}\pmod p,\qquad
 \sigma\in\{1,-1\},
$$
where the constants depend on $j,k$. Select one line per matching prime. This gives at most $2^m$ choices, and counting a point of intersection twice only increases the bound. For a choice let $\sigma$ be the sign whose primes have larger product $V$, breaking ties arbitrarily. Put $G=Q/V$. We have
$$
 V\ge\sqrt{P/N}\ge Q^{1/3-o(1)},\qquad
 G\le Q^{2/3+o(1)}=o(A).
$$
Thus the integer $c=e-\sigma d$ is in one fixed residue class modulo $V$ and in an interval of length at most $2A$, giving $O(1+G/|j|)$ possibilities.

For fixed $c$, each matching prime of the opposite sign fixes $d$ modulo that prime since $2$ is invertible. At each nonmatching prime, substituting $e=\sigma d+c$ into (2) gives a linear equation or a nonzero constant obstruction. Indeed one of the two factors on the left is constant and their product must be nonzero. Thus $d$ is in at most one class modulo $B_0=G/R$ even on ignoring the conditions modulo $R$.

For $H^{1/3}<G\le J^3$, the elementary count from this progression already suffices. There are
$$
 \ll (1+G/|j|)(1+AR/G)\ll AR(1/G+1/|j|)
$$
pairs per choice. At most $O(m/\log m)$ matching primes can be assigned the opposite sign since their product is at most $J^3=\exp(O(m))$ and at least the factorial of their count. Summing the binomial coefficients and allowing both signs gives only $\exp(o(m))$ choices. With $R=\exp(o(m))$ the total is $o(A/L^2)$.

Now suppose $G>J^3$. We bound the number of possible constants $c$ more carefully. For each prime $p\mid B_0$ at least one residue class of $c$ is forbidden. At a match of opposite sign, taking $c=c_{p,-\sigma}$ forces $d=0\bmod p$, which is excluded. At a nonmatch forbid the value making the constant factor of (2) zero. Since $(B_0,V)=1$, inclusion-exclusion in the progression modulo $V$ bounds the number of possible constants by
$$
 \ll (G/|j|)\varphi(B_0)/B_0+2^m
 \ll (G/|j|)\varphi(B_0)/B_0.
$$
Indeed $G/|j|>J^2$, $J\ge 2^m R/L$ and $B_0/\varphi(B_0)\ll W$ by the estimate of §2.

The case $c=0$ gives no distinct positive primes. For $0<|c|\le2T$, write $d=d_0+B_0t$ on the class above and apply the [elementary upper sieve](large-prime-lines.md#1-an-elementary-upper-sieve) to $d,\sigma d+c$ in an interval of length $A/B_0\ge Q^{1/3-o(1)}$. At each odd prime not dividing $B_0$ we forbid two classes unless the prime divides $c$, when they merge. At primes dividing $B_0$ impose no restrictions. The primes being counted exceed the sieve range. Since $\log(A/B_0)\asymp L$, the count for fixed $c$ is
$$
 \ll \frac{A}{B_0L^2}
  \prod_{p\mid B_0}(1-2/p)^{-1}
  \prod_{\substack{p\mid c,\ p\nmid B_0\\p>2}}\frac{p-1}{p-2}
 \ll \frac{AW}{B_0L^2}\frac{B_0}{\varphi(B_0)}. \tag{10}
$$
The last inequality follows by extracting $B_0/\varphi(B_0)$ and bounding $\prod_{p\mid B_0c,\ p>2}(p-1)/(p-2)\ll W$. Indeed $\log((p-1)/(p-2))=1/p+O(1/p^2)$ and $|B_0c|\le2T^2$, so the split at $L^2$ again applies. Multiplying by the bound for the number of constants cancels the totient factor. Summing over at most $2^m$ choices gives $O(AWU/(|j|L^2))$.

Finally consider all choices with $G\le H^{1/3}$ together, fixing only $\sigma$. Any two possible constants $c,c'$ must agree modulo
$$
 \gcd(V,V')=\frac{Q}{[G,G']}\ge Q/H^{2/3}>2A
$$
for large $T$, since the same line is used at every prime common to $V,V'$. They lie in the same interval of length at most $2A$, so there is only one possible integer $c$ per sign. Again $c=0$ gives no distinct positive primes. Otherwise apply the sieve in (10) for that constant with $B_0=1$, ignoring all congruences. This gives
$$
 \ll \frac A{L^2}\prod_{\substack{p\mid c\\p>2}}\frac{p-1}{p-2}
 \ll \frac{AW}{L^2}
$$
by the same split at $L^2$. Together the three ranges prove (9). $\square$

## 5. Summing the actual intersections

*Proof of Theorem 1.* For $d\in\mathcal D$ we have $|I_d|=T/d+O(1)$. The total rounding error is $O(T/(ML))$ by the [prime counting estimate](upper-bound.md#sizes-of-the-parameters). We may omit directions dividing $Q$ at cost $O(LJ)$, since there are $O(L)$ of them. The additional endpoint estimate in the theorem follows separately by prime counting on $O(1+\log R)$ dyadic intervals above $T/U$, each contributing $O(T/L)$.

For the remaining $d$, each hit is $i=x(d)+jd$ with $|j|<T/d\le J$, since both $x(d)$ and $i$ are in $[0,T)$. Omit $|j|<H$ at cost $O(H\pi(T/M))=O(T/L^2)$. To bound the loss in taking a union it suffices to sum pair intersections for distinct primes, since $r-1\le\binom r2$ at a position with $r\ge1$ hits.

Order the two indices so $H\le |j|\le |k|\le J$. A collision
$$
 x(d)+jd=x(e)+ke
$$
implies (5) and $|jd-ke|<Q$. Partition $[-T,T]$ into blocks of length $Q$, extending the last block if needed. For each block of $jd$ there are at most three blocks for $ke$. Since $d,e\le T/M$, restricting each block pair to that range gives a box contained in one of the dimensions in §3. Also $|jd|\le T\min(1,|j|/M)$. Thus the number $B_j$ of box pairs needed satisfies
$$
 B_j\ll 1+(T/Q)\min(1,|j|/M),\qquad
 B_j A\ll T/\max(M,|j|).
$$
The second bound uses $A\le T/M$ for the first term when $|j|\le M$, and $A\le Q/|j|$ otherwise and for the second term.

For $N\ge Q^{1/3}$ the summed error in (6) is $O(TJ^2Q^{-1/20})=o(T/L^2)$. Its main terms total at most a constant times
$$
 \frac{T}{L^2}
 \sum_{H\le |j|\le J}\frac1{\max(M,|j|)}
 \sum_{|j|\le |k|\le J}\frac{K(j,k)}{|k|}.
$$
By (4) on dyadic intervals of $|k|$ beginning at $|j|$, extending the last one to full length, the inner sum is $O(1+\log(J/H)+UW/|j|)$. We have
$$
 \sum_{H\le |j|\le J}\frac1{\max(M,|j|)}\ll 1+\Delta,\qquad
 \sum_{H\le |j|\le J}\frac{U}{|j|\max(M,|j|)}\ll Z(1+\log(M/H))\ll ZW .
$$
Since $\log(J/H)=\Delta+W$, this part is $O(T(ZW^2+\Delta^2)/L^2)$.

For $N<Q^{1/3}$ the product of matching primes is $P/N>P^{1/2}$ for large $T$ since $\log R=o(\log Q)$. Lemma 2 leaves $O(1)$ such $k$ per $j$. Thus (9) costs
$$
 \ll \frac{TW}{L^2}\sum_{H\le |j|\le J}
      \frac{1+U/|j|}{\max(M,|j|)}
 \ll \frac{TW(1+\Delta+ZW)}{L^2}
 \ll \frac{T(ZW^2+\Delta^2)}{L^2}.
$$
Including the omitted hits proves (1). $\square$

## 6. The cost in distinct labels on average

Write $h=\log 2$ and $t_+=\max(t,0)$. The following result uses maps fixed before the start for the small primes is sampled.

**Corollary 5 (PROVEN, pen and paper).** Retain the hypotheses on $P,R,Q$ and the maps. Now allow $1\le J\le 2^{Cm}$. Set
$$
 Y=T/J,\qquad X=TY/L .
$$
Choose an integer $A$ uniformly in $(X,2X]$. For each $A$ choose $n\ge0$ integral. At primes $Y\le p<T$ require $n+1\equiv-x(p)\pmod p$ using the fixed maps. At primes $p<Y$ require
$$
 p\mid A+i\ \Longrightarrow\ p\mid n+1+i\qquad(0\le i<T)
$$
except for primes in a set $E=E(A)$ with $\sum_{p\in E}(\log p)/p=o(L/W)$ uniformly. Then
$$
 \frac{\mathbb E f(n,T)}T
 \ge 1-h-\frac{\log J}{2L}
         +h\frac{(\log J-mh)_+}{L}+o(1/W). \tag{11}
$$
This is an equality up to $o(1/W)$ when all valuations at primes $p<Y$ agree exactly with those of $A+i$. Such choices exist. For each $p<Y$ take a power $p^k>3X$ and impose $n+1\equiv A\bmod p^k$, using the Chinese remainder theorem.

When $m\sim L/W$ the smallest leading correction in this model is $-h/(2W)$, attained with exact valuations and $\log J=mh+o(L/W)$. Indeed the coefficient of $\log J/L$ on the upper side of the breakpoint is $h-1/2>0$, and on the lower side it is $-1/2$.

*Proof.* The set $S=\bigcup_{Y\le p<T} I_p$ is fixed before sampling. First,
$$
 \frac{|S|}T=\frac{(\log J-mh)_+}{L}+o(1/W). \tag{12}
$$
For $J\ge2^m R$ apply (1) up to $T/(2^mR)$ and the [prime reciprocal estimate](upper-bound.md#sizes-of-the-parameters), expanding $\log((L-mh-\log R)/(L-\log J))$ and using $\log R=o(L/W)$. If $J<2^m R$ this range is empty and the normalized positive part in (12) is at most $\log R/L$. Between $T/(2^mR)$ and $TL^4/2^m$, prime counting on dyadic intervals costs $O(T(1+W+\log R)/L)=o(T/W)$. Above $TL^4/2^m$ one has $|j|<2^m/L^4$. At each $j$ completing the square leaves at most $(p+1)/2$ outputs at each $p\mid P$, so at most
$$
 Q\,2^{-m}\prod_{p\mid P}(1+1/p)
$$
residues modulo $Q$, allowing all residues at $R$. Each occurs at most $2T/Q$ times. The product is $O(W)$ as in §2, so these positions also cost $o(T/W)$.

Fix $i$ and put $b=A+i$ and $z_i=s_Y(b)$, using the strict prime cutoff. Uniformly in $i$,
$$
 \Pr(z_i=b)=1-h-\frac{\log J}{2L}+O(W^{-2}). \tag{13}
$$
Indeed $X<b\le3X$, and the sum of the single probabilities for prime factors $\ge Y$ equals
$$
 \sum_{Y\le p\le3X}\frac1p+O(\pi(3X)/X)
 =\log\!\left(\frac{\log(3X)}{\log Y}\right)+O(1/L)
 =h+\frac{\log J}{2L}+O(W^{-2}).
$$
The sum of pair probabilities is $O((\sum_{Y\le p\le 3X/Y}1/p)^2)=O(W^{-2})$ since any pair contributing has product at most $3X$ and probability $O(1/(pq))$ for the two primes $p,q$.

Also for every fixed $0<\eta<1/8$,
$$
 \Pr(z_i\le T^{2\eta})\ll \eta+1/L \tag{14}
$$
with absolute implied constant. Indeed for each possible $z\le T^{2\eta}$ the integer $b/z$ has no prime factor below $Y$. The [elementary upper sieve](large-prime-lines.md#1-an-elementary-upper-sieve) up to $(3X/z)^{c_0}<Y$ bounds the number of such integers up to $3X/z$ by $O(X/(zL))$, giving (14) on summing.

Write $y_i=s_T(n+1+i)$. To handle arbitrary lifts put
$$
 D_i=\sum_{\substack{p<Y,\ p\in E\\p\mid b}}\log p
     +\sum_{\substack{p<Y,\ k\ge2\\p^k\mid b}}\log p .
$$
Then $y_i\ge z_i e^{-D_i}$, with a further factor at least $Y$ for $i\in S$. Averaging the first sum over $i$ at fixed $A$ gives at most $\sum_{p\in E}(\log p)/p+T^{-1}\sum_{p<Y}\log p=o(L/W)$. Averaging the second over $A$ at fixed $i$ gives $O(1)$ since $\Pr(p^k\mid b)\ll p^{-k}$ for powers up to $3X$ and the series $\sum_p\sum_{k\ge2}(\log p)/p^k$ converges. Consequently the expected fraction with $D_i>\eta L$ is $o(1/W)$ for fixed $\eta$.

Except on this discarded set, $y_i\ge T$ whenever $z_i=b$ or when $i\in S$ and $z_i>T^{2\eta}$. Indeed $X T^{-\eta}>T$ and $Y T^\eta>T$ eventually. Such a label is unique since it divides the difference of any two positions carrying it. Thus (13) gives the first three terms of (11), and (13)–(14) give at least $(h-O(\eta)+o(1))|S|/T$ more before the discarded fraction. Apply (12) and let $\eta$ decrease to zero to obtain (11).

With exact low valuations, a position outside $S$ with $z_i\ne b$ has label $z_i\le 3X/Y=3T/L$. There are at most $3T/L$ such distinct labels. Counting separately all positions with $z_i=b$ and the remaining positions in $S$ gives the matching upper bound by (12)–(13). $\square$

## 7. Precision for the original modulus

**Corollary 6 (PROVEN, pen and paper).** In Corollary 5 take $P=Q$ equal to the largest product of consecutive odd primes starting at 3 that does not exceed $T$, with $R=1$. Strengthen the uniform exception condition to $\sum_{p\in E}(\log p)/p=O(\log W)$. Put
$$
 H_0=\prod_{p\mid P}\frac{2p}{p+1},\qquad
 J_0=H_0/L,\qquad
 u_0=\frac{\log(2T\lfloor T/H_0\rfloor)}{\log(T/J_0)}.
$$
Write $\rho(v)=1-\log v$ for $1<v\le2$ and
$$
 \rho(v)=1-\log v+\frac12\int_1^{v-1}\frac{\log(v-t)}t\,dt
 \qquad(2<v<3).
$$
Then with $\kappa=(h-1/2)/2>0$,
$$
 \frac{\mathbb E f(n,T)}T
 \ge \rho(u_0)+\kappa\frac{|\log(J/J_0)|}{L}
             -O\!\left(\frac{\log W}{L}\right). \tag{15}
$$
With $J=J_0$ and exact low valuations the average equals $\rho(u_0)+O(1/L)$. Here $\rho(u_0)$ is the main term in [Theorem 2 of the original upper bound](upper-bound.md#parameters-and-a-more-precise-bound).

*Proof.* Put $v_J=\log(2X)/\log Y$ with $X,Y$ as in Corollary 5. Uniformly in $i$,
$$
 \Pr(z_i=b)=\rho(v_J)+O(1/L).
$$
Indeed shifting $(X,2X]$ by $i$ costs $O(T/X)$ in probability, and the strict cutoff changes the count by at most $O(1/Y+1/X)$ in probability. For $2<v_J<3$ apply the calculation of [Lemma 5 of the original upper bound](upper-bound.md#counting-the-fully-smooth-positions). It uses $2X<Y^3$ and $\log Y\sim L$ to estimate single and pair counts, both valid here. For $v_J\le2$ there are no pairs of distinct primes above $Y$ in the factorization, so only the single counts are needed.

Since $v_J=2+O(1/W)$, differentiation gives
$$
 \rho'(v_J)=-1/2+O(1/W),\qquad
 \frac{d v_J}{d\log J}=\frac{L-W+\log 2}{(L-\log J)^2}
                   =\frac{1+O(1/W)}{L}.
$$
The integral has derivative $O(v-2)$ just above two, so the first estimate also holds at two. The floor in $u_0$ costs $o(1/L)$ relative to $v_{J_0}$. Thus, writing $t=\log(J/J_0)$,
$$
 \rho(v_J)=\rho(u_0)-\left(\frac12+O(1/W)\right)\frac{t}{L}+O(1/L).
$$

Use Theorem 1 with $Z=L/W^2$, giving $M=2^mW^2/L$ and $\log(M/J_0)=O(\log W)$ by the prime product bound of §2. When $J\ge M$, the reciprocal sum on $[T/J,T/M]$ is
$$
 \log\left(\frac{L-\log M}{L-\log J}\right)+O(1/L)
 \ge \frac{\log(J/M)}{L}-O(1/L).
$$
Since $\Delta=O(L/W)$, the error in (1) after division by $T$ is $O(1/L+\Delta/(LW))$. Including the case $J<M$ by nonnegativity gives
$$
 |S|/T\ge (1-O(1/W))\,t_+/L-O((\log W)/L).
$$

In the proof of (11) fix $\eta>0$ sufficiently small. The expected discarded fraction from $D_i>\eta L$ is now $O((\log W)/L)$. By (13)–(14) the additional contribution per position of $S$, before discarding, is at least $h-O(\eta)-O(1/W)$. Choose $\eta$ so that the limit inferior of this bound exceeds $1/2+\kappa$. Together with the formula for $\rho(v_J)$ this proves (15) for $t\ge0$. For $t<0$ the smooth rows alone give (15), since $\kappa<1/2$.

At $J=J_0$, completing squares as in §6 gives at most $Q/H_0$ possible residues modulo $Q$ at each of $O(J_0)$ indices, so $|S|\ll T/L$. With exact low valuations, fully smooth rows give unique labels. The remaining labels number at most $|S|+3T/L$ by §6. This proves the final assertion. $\square$

## 8. Completion matrix

These claims are **PROVEN by pen and paper**, with a [separate review](reviews/skeptic-quadratic-overlap-2026-12-26.md).

| Claim | Argument |
| --- | --- |
| Mean normalized collision count and exceptional indices | Lemma 2, period averages and weighted intersections |
| Boxes with many nonmatches | Lemma 3, fourth moment, Fourier completion and two sieve weights |
| Boxes with many matches | Lemma 4, dominant line, coinciding constants and an upper sieve |
| Actual union for prime differences | Theorem 1, §5, boxes and pair intersections |
| Cost in distinct labels on average | Corollary 5, deterministic union and loss of prime powers |
| Precision for the original modulus | Corollary 6, variable endpoint and comparison of the smooth counts |
