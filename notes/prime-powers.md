# Using prime powers in the upper bound for Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The uniform lower bound remains **CONJECTURED**. We study the minimum $F(T)=\min_{n\ge0}f(n,T)$ for integer $T$ and integer starts $n$. We sharpen the [upper bound, Theorem 2](upper-bound.md#parameters-and-a-more-precise-bound) and analyze how far one way of counting the covered positions can go. The latter analysis gives no lower bound on $F$.

Write $L=\log T$, $W=\log L$, $h=\log 2$ and $a=\log(4/3)/h$, with natural logarithms. Let $Q_0$ be the largest product of consecutive odd primes starting at $3$ that does not exceed $T$, and put
$$
 H_0=\prod_{p\mid Q_0}\frac{2p}{p+1}.
$$
For $H$ in the range used below define
$$
 Y(H)=TL/H,\qquad X(H)=T\lfloor T/H\rfloor,\qquad
 u(H)=\frac{\log(2X(H))}{\log Y(H)},\qquad
 R(w)=1-\log w+\frac12\int_1^{w-1}\frac{\log(w-t)}t\,dt
 \quad(2\le w\le3).
$$
Thus the earlier estimate is $F(T)/T\le R(u(H_0))+O(1/L)$.

**Theorem 1 (PROVEN, pen and paper).** As $T\to\infty$ through integers,
$$
 \frac{F(T)}T\le R(u(H_0))
   -\frac{h}{2a}\frac{L^{a-1}}{W^2}
   +O\!\left(\frac{L^{a-1}}{W^3}\right).
 \tag{1}
$$
The saving exceeds $1/L$ in order of magnitude. It is smaller than $W^{-b}$ for every fixed $b>0$. The earlier expansion in powers of $1/W$ is unchanged.

The source of the saving is already visible modulo $p^2$. Write a difference as $d=c+pb$ modulo $p^2$, with standard digits. Use a representative $x(d)$ congruent to $c^2+pb^2$ modulo $p^2$. For a fixed progression index $j$, the first digit of $x(d)+jd$ has about $p/2$ possible values. Most of those values have two preimages $c$. The two corresponding sets of second digits each cover about half the field. Averaged over $j$, their union covers about three quarters. The resulting fraction $3/8$ gives an extra factor $4/3$ in the reciprocal of the fraction $1/2$ at the first digit.

## A bound for the construction

Let $Q\le T$ be odd. For every exact prime power $p^k\Vert Q$ choose a function $x_p$ modulo $p^k$. For the standard base-$p$ digits $d_i$ of $d$ require
$$
 x_p(d)=\sum_{i=0}^{k-1}p^i A_{d_0,\ldots,d_{i-1}}(d_i)\pmod {p^k}.
 \tag{2}
$$
Each $A$ is an integer polynomial of degree two with leading coefficient prime to $p$. Its coefficients may depend on the displayed earlier digits and on the coordinate $p^k$. Let $x(d)$ be the representative in $[0,Q)$ specified by these coordinates. For integer $j$ set
$$
 D_Q(j)=\frac1Q\#\{x(d)+jd\bmod Q:0\le d<Q\}.
$$
The Chinese remainder theorem gives $D_Q(j)=\prod_{p^k\Vert Q}D_{p^k}(j)$, with the local fractions defined using $x_p$. For a nonempty interval $J$ of consecutive integers write
$$
 B(Q,x,J)=-\log\!\left(\frac1{|J|}\sum_{j\in J}D_Q(j)\right).
$$
This average counts the full images separately for each $j$. Passing to a union or restricting the differences to primes can further reduce the number of positions.

Define
$$
 s_0=1,\qquad s_{r+1}=s_r-s_r^2/2,\qquad
 g_r=\log(s_{r-1}/s_r),\qquad \alpha_r=g_r/h\quad(r\ge1).
 \tag{3}
$$
Here $s_r$ is a real number, separate from the smooth-component function in the question. We have $g_1=h$, $\alpha_2=a$, and the $g_r$ decrease strictly since $g_r=-\log(1-s_{r-1}/2)$. For real $v\ge1$ put
$$
 C(v)=\sum_{r=1}^8\sum_{3\le p\le v^{\alpha_r}}\log p,\qquad
 G(v)=\sum_{r=1}^8\sum_{3\le p\le v^{\alpha_r}} g_r ,
$$
where $p$ always denotes a prime. For large $T$ let $z$ be the largest jump point of $C$ with $C(z)\le L$.

**Theorem 2 (PROVEN, pen and paper).** Uniformly over intervals of integers with $\log |J|\ge hL/(3W)$,
$$
 \max_{Q,x} B(Q,x,J)=G(z)+O(L^{1/8}),
 \tag{4}
$$
where the choices satisfy (2) and $Q$ is odd and at most $T$. For the lower estimate one choice works for all these intervals. Set
$$
 Q_*=\prod_{r=1}^8\ \prod_{3\le p\le z^{\alpha_r}} p,\qquad
 x_p(d)=\sum_{i=0}^{k-1}p^i d_i^2\bmod p^k,\qquad
 H_*=\prod_{p^k\Vert Q_*}\left(\frac1{p^k}\sum_{j=0}^{p^k-1}D_{p^k}(j)\right)^{-1}.
 \tag{5}
$$
Then
$$
 \log H_*=G(z)+O(L^{1/8}),\qquad
 \frac{F(T)}T\le R(u(H_*))+O(1/L).
 \tag{6}
$$
The use of eight levels in $G$ matches the error scale in (4). The maximum permits all positive exponents.

The first-digit construction comes from [Green and Ruzsa, §5](https://doi.org/10.1007/s10998-018-0270-z), [preprint §5](https://arxiv.org/abs/1712.02108). Another construction controlling the images of $tx-g(x)$ over prime powers is [Dhar, Theorem 1.11 and Claim 6.1](https://doi.org/10.19086/aic.2024.2), [preprint v2](https://arxiv.org/abs/2110.14889v2). Its indicated exponents have the form $1+p+\cdots+p^s$. We give the local estimates for (2) below.

## Square patterns and the local mean

**Lemma 3 (PROVEN, pen and paper).** Over $\mathbb F_p$ for odd $p$, let $P$ be a nonconstant polynomial of fixed degree $e$ with distinct roots, all in $\mathbb F_p$. Write $\chi$ for the quadratic character, with $\chi(0)=0$. Then
$$
 \left|\sum_{y\in\mathbb F_p}\chi(P(y))\right|\ll_e\sqrt p .
$$

*Proof.* We include an auxiliary polynomial argument so only the split case is needed. It suffices to treat sufficiently large $p$ in terms of $e$. Put
$$
 m=(p-1)/2,\quad A=\lfloor p/4\rfloor,\quad B=\lfloor\sqrt p\rfloor,\quad
 D=2B-20(e+1).
$$
Choose polynomials $H_0,H_1$ spanned by the $AB$ distinct monomials $y^{a+pb}$ for $0\le a<A$, $0\le b<B$. We seek a polynomial
$$
 U=H_0+P^m H_1
$$
vanishing to order at least $D$ wherever $P(y)$ is a nonzero square in the field.

For $c=0,1$, the $r$th derivative of the term $y^{a+pb}P^{cm}$ multiplied by $P^r$ has the form $y^{pb}P^{cm}V_r$, where
$$
 V_0=y^a,\qquad V_{r+1}=P V_r'+(cm-r)P'V_r.
$$
This uses the zero derivative of $y^{pb}$ in characteristic $p$. Thus $\deg V_r\le A-1+r(e-1)$. At the field points of interest, $y^{pb}=y^b$ and $P^{cm}=1$ by Fermat's theorem. Impose the polynomial identity obtained by replacing those factors by $y^b$ and $1$ in $P^r U^{(r)}$ for $0\le r<D$. These homogeneous linear constraints number at most
$$
 D(A+B)+(e-1)D(D-1)/2<2AB.
$$
Indeed $(2B-D)A=20(e+1)A$ exceeds $2B^2+2(e-1)B^2$ for large $p$. There is a nonzero coefficient vector.

At any root $\beta$ of $P$ the order of each nonzero $H_c$ lies modulo $p$ in $[0,A-1]$. In its expansion in $y-\beta$, the factor $y^{pb}$ uses only powers divisible by $p$. The order of $P^m H_1$ for nonzero $H_1$ therefore lies in $m+[0,A-1]$ modulo $p$, disjoint from the first interval. This proves $U\ne0$. As $0<D<p$, vanishing of the indicated derivatives at a nonzero square value forces multiplicity at least $D$. The number of such points is bounded by
$$
 \deg(U)/D\le (A+pB+em)/D=p/2+O_e(\sqrt p).
$$
Apply the same argument to a nonsquare multiple of $P$ to bound the number of nonsquare values. The two counts add to $p-e$, proving the claim. $\square$

**Lemma 4 (PROVEN, pen and paper).** For fixed $k\ge1$ and any coordinate (2), the mean $m_{p,k}$ of $D_{p^k}(j)$ over $j$ modulo $p^k$ satisfies
$$
 m_{p,k}=s_k+
 \begin{cases}
 O(1/p)& k\le3,\\
 O_k(1/\sqrt p)& k\ge4.
 \end{cases}
 \tag{7}
$$
The constants are uniform over the digit polynomials.

*Proof.* Choose $j,y$ independently uniformly modulo $p^k$. Let $N_r$ count solutions to $x_p(d)+jd=y$ modulo $p^r$, with $N_0=1$. This is well defined on prefixes of $r$ digits by (2). At each step a root has at most two children, so $N_r\le 2^r$. Also $m_{p,k}=\mathbb P(N_k>0)$.

Fix $j$ and the first $r$ digits of $y$. For each root $d$ at this depth, the next output digit as a function of the new input digit $b$ is
$$
 c_d+A_{d_0,\ldots,d_{r-1}}(b)+j b\bmod p
$$
where $c_d$ includes the carry. Completing the square puts this in the form $v_d+u_d(b-w_d)^2$, $u_d\ne0$ in the field. For $r\ge1$, $v_d$ differs from the digit obtained at $b=0$ by a quantity depending only on $d$ and $j\bmod p$.

For two different prefixes $d,d'<p^r$ write $l=v_p(d-d')<r$. The event that both are roots and $v_d=v_{d'}$ requires
$$
 x_p(d)-x_p(d')+j(d-d')+p^r b_{d,d'}(j\bmod p)
       \equiv 0\pmod {p^{r+1}},
$$
where the unused input digits are zero and the correction depends only on the indicated data. Reducing modulo $p^{l+1}$ determines $j\bmod p$ if there is a solution. The correction is then fixed, so there is at most one possible residue of $j$ modulo $p^{r+1-l}$. Matching the first $r$ digits of $y$ costs a further factor $p^{-r}$. There are at most $p^{2r-l}$ ordered pairs for a given $l$. Summing bounds the probability of any coincident centers at this step by $r/p$.

For distinct centers the uniform next digit $t$ equals one of them with probability at most $2^r/p$. Otherwise the number of children at $d$ is two or zero according as $\chi(u_d(t-v_d))$ is $1$ or $-1$. Each prescribed pattern of signs has probability $2^{-N_r}+O_k(p^{-1/2})$, apart from the excluded centers. To see this, expand the product of $(1\pm\chi(u_d(t-v_d)))/2$ for the prescribed signs. The constant term gives the stated main term, and every other term is bounded after averaging by Lemma 3. Removing the excluded points costs $O_k(1/p)$. For one or two centers the error improves to $O(1/p)$. A single linear character sum vanishes. For distinct $v,v'$ the sum of $\chi((t-v)(t-v'))$ is $-1$ because $(t-v)/(t-v')$ runs over the field minus $1$ as $t$ runs over the field minus $v'$.

Thus up to total error $O_k(p^{-1/2})$ the successive counts have the law of a process starting with one particle, each particle independently producing zero or two children with equal probability. More precisely, for each step and any function of the next count bounded by one in absolute value, the difference between its expectation and that obtained by applying the ideal transition to the current count is $O_k(p^{-1/2})$. This includes the exceptional centers by their probability bound. Apply this estimate successively to the ideal probabilities of survival for the number of steps left. The errors add over the fixed $k$ steps. Survival for $r+1$ steps from one particle has probability $(1-(1-s_r)^2)/2=s_{r+1}$ given survival probability $s_r$ for $r$ steps, as in (3).

For $k\le2$ every transition uses at most two centers. For $k=3$ we justify the smaller error at the final step separately. Condition on $j\bmod p^2$ and $y\bmod p^2$. Group the at most four roots modulo $p^2$ by their first digit $d_0$. There are at most two groups with at most two roots in each. The final target digit and the final slope digit are independent uniforms $t,b$ in the field. Each group now uses the target $t-bd_0$, with centers computed at final slope digit zero. Two different groups use independent targets because the corresponding linear forms are independent. Within each group distinct centers give the two-center estimate. Coincident centers within a group are unaffected by $b$, so their total probability is still $O(1/p)$. This supplies the final transition with error $O(1/p)$ and proves (7). $\square$

## Cost of the coordinates

**Lemma 5 (PROVEN, pen and paper).** The above parameters satisfy
$$
 L-C(z)=O(W),\qquad z=L+O(L/W^3),\qquad
 G(z)=\log H_0+\frac h a\frac{L^a}{W^2}
                   +O(L^a/W^3).
 \tag{8}
$$

*Proof.* We use [Lemma 3, (5)–(7) of the upper bound](upper-bound.md#sizes-of-the-parameters), in particular $\vartheta(v)=\sum_{p\le v}\log p=v+O(v/\log^3 v)$ and $\pi(v)=v/\log v+v/\log^2 v+O(v/\log^3 v)$. The next jump point after $z$ is at most $2z$ for large $z$ since $\vartheta(2z)>\vartheta(z)$. At each jump at most eight primes are counted with multiplicity. Hence $0\le L-C(z)\le8\log(2z)$. The first level gives $\vartheta(z)-h$, and the other levels cost $O(z^a)$. This gives the first two assertions.

Write $z_0$ for the largest prime of $Q_0$. As in the earlier lemma, $z_0=L+O(L/W^3)$ and $L-\log Q_0=O(W)$. We have $z_0\ge z$ if $z$ is a prime. For general $z$ we only need that all primes in the first level belong to $Q_0$, which holds by its maximality. The other seven levels cost
$$
 \vartheta(z^a)-h+O(z^{\alpha_3})
      =L^a+O(L^a/W^3).
$$
Subtracting the total costs shows that the deleted first-level primes have log sum $L^a+O(L^a/W^3)$. Each such prime lies in $(z,z_0]$ and has logarithm $W+O(W^{-3})$. Their number is therefore $L^a/W+O(L^a/W^4)$. The second level contributes $ah(\pi(z^a)-1)$ to $G$, which is
$$
 h L^a/W+(h/a)L^a/W^2+O(L^a/W^3).
$$
The higher levels contribute $O(z^{\alpha_3})$. Replacing the sum of $h$ over the primes of $Q_0$ by $\log H_0$ costs at most $\sum_{p\le z_0}1/p=O(W)$. Subtraction gives (8). $\square$

**Lemma 6 (PROVEN, pen and paper).** For the choices in (5),
$$
 \log H_*=G(z)+O(L^{1/8}),\qquad
 \frac1{|J|}\sum_{j\in J}D_{Q_*}(j)=\frac{1+o(1)}{H_*}
 \tag{9}
$$
uniformly in the intervals in Theorem 2.

*Proof.* We record the rational comparisons used for the exponents. From (3),
$$
 \alpha_2<3/5,\qquad
 \alpha_4<6/25,\qquad
 \alpha_8>1/8>\alpha_9 .
$$
These can be checked with integers. Starting at $u_0=v_0=1$, take $u_{i+1}=u_i(2v_i-u_i)$, $v_{i+1}=2v_i^2$, so $s_i=u_i/v_i$. The comparisons respectively reduce to $(4/3)^5<8$, $(256/217)^{25}<64$, and comparing $(2v_i)^8$ with $2(2v_i-u_i)^8$ for $i=7,8$, with signs $>,<$.

The sum of $-\log s_k$ over the exact prime powers in (5) telescopes to $G(z)$. Each local mean is at least $2^{-k}$ since a fibre has at most $2^k$ elements. Thus (7) for $k\le8$ changes the log sum by at most a constant times
$$
 \sum_{p\le z}\frac1p+\sum_{p\le z^{\alpha_4}}\frac1{\sqrt p}
 \ll\log z+z^{\alpha_4/2}=O(L^{1/8}).
$$
For $k=1$ the image fraction is $(p+1)/(2p)$ for every slope. All remaining coordinates together have period dividing $P=\prod_{p^k\Vert Q_*,\,k\ge2}p^k$, with $\log P\le8\vartheta(z^a)=O(L^a)$. Over an entire period the mean of the product is exactly $1/H_*$ by the Chinese remainder theorem. On $J$ each residue modulo $P$ has frequency $(1+O(P/|J|))/P$. The factors are nonnegative and $P/|J|\to0$ uniformly, proving (9). $\square$

## An upper bound on the gain from counting full images

**Lemma 7 (PROVEN, pen and paper).** Let $J$ have length $M$ as in Theorem 2. Fix a selection of whole prime-power coordinates with product $P$ and $\log P=O(L^{3/5})$. Condition the uniform slope in $J$ on any residue modulo $P$. Among the remaining coordinates we have the following bounds.

1. If $p^k\le\sqrt M$, then
$$
 \mathbb E[-\log D_{p^k}(j)]\le\log(k+1)+O(P/\sqrt M).
 \tag{10}
$$
2. The sum of $\mathbb E[-\log D_{p^k}(j)]$ over $p^k>\sqrt M$ is $O(W^2)$.

*Proof.* First consider any map $f$ modulo $q=p^b$ at slopes with probabilities at most $(1+\eta)/q$ for each residue. With $d$ uniform modulo $q$, the mean fibre size of $f(d)+jd$ seen by an input, for fixed $j$, is
$$
 C_j=\frac1q\#\{(u,v)\bmod q:f(u)+ju=f(v)+jv\}.
$$
For each pair at most $\gcd(u-v,q)$ slopes work. For uniform $u,v$, the mean of this gcd is $1+b(1-1/p)$, by writing it as $1+\sum_{r=1}^b(p^r-p^{r-1})\mathbf1_{p^r\mid u-v}$. Thus $\mathbb E_j C_j\le(1+\eta)(b+1)$.

For a discrete random variable $Z$ of probabilities $t_i>0$ on its support, write $\mathcal H(Z)=-\sum_i t_i\log t_i$. Concavity of the logarithm gives $\mathcal H(Z)\le\log|\operatorname{supp}(Z)|$ by averaging $\log(1/t_i)$. For fixed slope the output entropy is $\log q$ minus the mean log fibre size seen by the input. Its deficit from $\log q$ is at most $\log C_j$, again by concavity. The mean deficit is thus at most $\log(b+1)+\log(1+\eta)$.

The conditioned slopes form a progression of step $P$ and length $M/P+O(1)$. For any remaining prime and $q=p^b\le\sqrt M$, $\gcd(P,q)=1$, so we can take $\eta=2P/\sqrt M$ for large $T$. The support bound proves (10).

For $p^k>\sqrt M$ with $p\le\sqrt M$, split the digits from low to high into blocks of length $b=\lfloor\log(\sqrt M)/\log p\rfloor$, shortening the last one if necessary. Condition on the earlier input digits. By (2), a block of $b'$ digits has output of the form $f(d)+jd$ modulo $p^{b'}$ plus a translation depending on $j$ and the fixed earlier input. The block variable $d$ is uniform and $f$ is independent of $j$. A carry changes only the translation. Thus the mean entropy deficit on that block given the earlier input is $O(W)$, since $b'\le k\le L/\log 3$.

For each fixed $j$ the total deficit is at most the sum of the block deficits averaged over earlier inputs. Indeed, factoring the probability of the output string into successive conditional probabilities and taking mean negative logarithms expresses its entropy as a sum of entropies given earlier outputs. The latter entropies can only decrease on conditioning on earlier inputs since these determine the earlier outputs, and the entropy function is concave by concavity of $-t\log t$. Averaging over $j$ preserves the bound. There are $O(L/\log M)=O(W)$ such blocks in total. In fact $b\log p\ge(\log M)/4$, and each of these coordinates needs at least one full block, so the number of blocks in it is at most $2k/b$. For $p>\sqrt M$, the total number of digits is at most $2L/\log M$ and the deterministic deficit in log support is at most $k\log 2$ per coordinate by the bound on fibre size. This proves part 2. $\square$

*Proof of (4).* The explicit choices give the lower estimate by (9). For the reverse direction fix $Q,x$ and let $P$ be the product of its coordinates with $p\le z^{3/5}$ and $k\le64$. Thus $\log P\le64\vartheta(z^{3/5})=O(L^{3/5})$. Conditional on a slope residue modulo $P$, the factors in $P$ are fixed, and the arithmetic mean of the product of the others is at least the exponential of its mean logarithm. Lemma 7 bounds the total error in the logarithm by $O(W^2)$ since there are at most $L/\log3$ coordinates and $LP/\sqrt M=o(1)$. Average now over residues modulo $P$ using their relative frequency error $O(P/M)$ and the Chinese remainder theorem. This gives
$$
 B(Q,x,J)\le\sum_{p^k\Vert Q} w_{p,k}+O(W^2),\qquad
 w_{p,k}=
 \begin{cases}
 -\log m_{p,k}&p^k\mid P,\\
 \log(k+1)&p^k\nmid P.
 \end{cases}
 \tag{11}
$$
For coordinates above $\sqrt M$ outside $P$, their nonnegative terms on the right can be included in addition to the error bound.

Put $\lambda=h/\log z$, and $b_p=\sum_{r=1}^8(g_r-\lambda\log p)_+$ where $x_+=\max(x,0)$. We claim
$$
 \sum_{p^k\Vert Q}(w_{p,k}-k\lambda\log p)
 \le\sum_{p\ge3} b_p+O(L^{1/8}).
 \tag{12}
$$
We check the three ranges.

- If $p>z^{3/5}$, then $\log(k+1)\le h+(k-1)\log(3/2)$. Since $(3/2)^5<2^3$, every increment after the first costs more than $\log(3/2)$. This leaves at most $b_p$.
- If $p\le z^{3/5}$ and $k>64$, positive net weight requires $p<z^{\log(k+1)/(kh)}\le z^{1/10}$. The ratio $\log(t+1)/t$ is decreasing for $t>0$ by differentiation and $66^{10}<2^{65}$. Each weight is $O(W)$, giving $O(z^{1/10}W)$ in total.
- For the coordinates in $P$, (7) replaces $w_{p,k}$ by $\sum_{r\le k}g_r$ with error $O(1/p)$ for $k\le3$ and $O(1/\sqrt p)$ for $4\le k\le64$. The constants can be chosen uniformly over this finite range, using the lower bound $2^{-k}$ for the mean. The first eight net increments contribute at most $b_p$, and any positive net increments past the eighth occur only for $p\le z^{\alpha_9}$, with total $O(z^{\alpha_9})$. For $k\ge4$ and $p>z^{6/25}$ the fourth net increment is at most $-h(6/25-\alpha_4)<0$. This loss absorbs the entire error there for sufficiently large $z$. For the other errors the sum is $O(\log z+z^{3/25})$ by summing the reciprocal and inverse square root bounds over integers.

This proves (12). The sum over primes on its right is $G(z)-\lambda C(z)$ by the definition of the levels. Adding back $\lambda\log Q\le\lambda L$, and using (8) and (11), proves the upper estimate in (4). $\square$

## Applying the construction to the interval

*Proof of (6) and Theorem 1.* Equations (8), (9) and [Lemma 3 of the earlier upper bound](upper-bound.md#sizes-of-the-parameters) give $\log H_*\sim hL/W$. Set $H=H_*$, $Y=Y(H)$ and $X=X(H)$. Then $H/L\to\infty$, $\log Y\sim L$, $\log(2X)=\log Y+L-W+O(1)$ and $u(H)=2+h/W+O(1/W^2)$. In particular $2<u(H)<3$. For each integer $Y<d<T$ choose $r_d=x(d)\bmod d$ from (5). As $Q_*\le T$, every $0\le i<T$ in that residue has $i=x(d)+jd$ for an integer $|j|<T/Y=H/L$. All integers satisfying this last inequality form an interval $J$ with $\log|J|\sim hL/W$. Each image residue modulo $Q_*$ occurs at most $T/Q_*+1$ times. Thus by (9) the total number of positions in the union of all the chosen progressions is at most
$$
 (T/Q_*+1)Q_*\sum_{j\in J}D_{Q_*}(j)\ll T/L .
$$

The proof of [Lemma 5 of the earlier upper bound](upper-bound.md#counting-the-fully-smooth-positions) applies to these $X,Y$. Its size requirements are $\log Y\sim L$ and $2<u(H)<3$. It gives proportion $R(u(H))+O(1/L)$ of integers with all prime factors at most $Y$ in $(X,2X]$. Since $X/T$ is a positive integer, some consecutive block $b,\ldots,b+T-1$ of the partition into length-$T$ blocks has at most that proportion. Impose $n+1\equiv b\bmod p^{e_p}$ for every prime $p\le Y$, with $p^{e_p}>2X$, and $n+1\equiv-r_p\bmod p$ for $Y<p<T$. These congruences have a positive solution for $n+1$ by the Chinese remainder theorem. The primes at most $Y$ have the same exponents at $n+1+i$ as at $b+i$. Outside the chosen progressions and the fully smooth positions, the label is therefore at most $2X/Y\le2T/L$, since $b+i$ has a prime factor above $Y$. A prime equal to $T$ does not enter the label. Charging at most one label per exceptional position and at most $2T/L$ other values gives (6).

Finally, for $H=H_0,H_*$, putting $t=\log H$ gives
$$
 u(H)=1+\frac{L-W+h}{L+W-t}+O(e^{-L/2})
$$
since $t=o(L)$ and the floor changes the logarithm by $O(H/T)$. Combining (8) and (9) and subtracting the fractions gives
$$
 u(H_*)-u(H_0)=\frac{h}{a}\frac{L^{a-1}}{W^2}
                         +O(L^{a-1}/W^3).
$$
Differentiating the defining integral gives $R'(w)=(\log(w-1)-1)/w$ on $(2,3)$, since the endpoint term vanishes and $1/(t(w-t))=(1/t+1/(w-t))/w$. Throughout the intervening range this derivative is $-1/2+O(1/W)$. The mean value theorem now gives (1) from (6), as $1/L=o(L^{a-1}/W^3)$. $\square$

## Completion matrix

| Obligation | Label | Status | Evidence |
|---|---|---|---|
| P1. Split quadratic character estimate | PROVEN (paper) | ✅ done | Lemma 3 |
| P2. Mean image fractions, including three digits | PROVEN (paper) | ✅ done | Lemma 4 |
| P3. Allocation of the prime powers and error terms | PROVEN (paper) | ✅ done | Lemmas 5–6, using [the prime estimates](upper-bound.md#sizes-of-the-parameters) |
| P4. Average of full image sizes over the indicated interval | PROVEN (paper) | ✅ done | Lemma 7 and (11)–(12) |
| P5. Upper estimate for $F$ | PROVEN (paper) | ✅ done | (6) and (1), using [the smooth count](upper-bound.md#counting-the-fully-smooth-positions) |
| L1. Formal proofs of P1–P5 including the cited inputs | CONJECTURED | ⬜ open | No Lean formalization claimed |

**Scope.** The restriction (2) is used for the upper estimate on $B$. The counting rule in (4) loses information about overlap between different indices $j$. Even an exact maximum for this rule would leave the minimum number of labels in a general interval undetermined.
