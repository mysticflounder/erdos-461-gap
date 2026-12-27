# Mean logarithmic fibre size modulo a prime square

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The [typical-fibre construction for Erdős Problem #461](typical-fibres.md)
uses a mean logarithmic fibre size close to $\tfrac32\log 2$ at a prime
square. We study the local maximum of this quantity. This is a question
about a single coordinate with uniform input and slope. The uniform lower
bound in [Erdős Problem #461](https://www.erdosproblems.com/461) remains
**CONJECTURED**.

Let $p$ be an odd prime and $x$ any map from $\mathbb Z/p^2\mathbb Z$ to
itself. For independent uniform residues $d,j$ modulo $p^2$, put
$$
 N=\#\{e:x(e)+je=x(d)+jd\},\qquad
 n=\#\{e:x(e)+je=x(d)+jd,\ e\equiv d\bmod p\}.
$$
Both counts run over residues modulo $p^2$ and the output equalities are
modulo $p^2$. Put $H(x)=\mathbb E\log N$, $h=\log 2$,
$\Delta=\log 3-\tfrac32 h$ and $z_+=\max(z,0)$.

Write $d=a+pb$, $j=t+pu$, with digits in $\{0,\ldots,p-1\}$. A
**triangular** map has the form $x(a+pb)=A(a)+pB_a(b)\bmod p^2$, using
digit maps $A,B_a$. For such a map define
$$
 m=\#\{a'\bmod p:A(a')+ta'=A(a)+ta\bmod p\}.
$$

**Theorem 1 (PROVEN, pen and paper).** Every map satisfies
$$
 H(x)\le \left(\tfrac32-\tfrac1{2p}\right)h+
            \mathbb E(\log(n/2))_+ . \tag{1}
$$
Every triangular map satisfies
$$
 H(x)\le \left(\tfrac32-\tfrac1p\right)h+
    \Delta\,\Pr\big((m,n)\in\{(1,3),(3,1)\}\big). \tag{2}
$$
For every map we also have
$$
 H(x)<\log3-\frac{\log(9/8)}{126}
             -\frac{h+\tfrac13\log(9/8)}p. \tag{3}
$$

**Corollary 2 (PROVEN, pen and paper).** As $p$ tends to infinity through
odd primes, the bound $H(x)\le\tfrac32 h+o(1)$ holds in either of the
following cases.

* The map is arbitrary and $\Pr(n>2)=o(1)$.
* The map is triangular and $\Pr(m\ne2)=o(1)$.

The leading constant is sharp even on the intersection of the two
classes. Whether $H(x)\le\tfrac32 h+o(1)$ holds for **all** triangular
maps, or all maps, remains open.

## Counting collisions

For each input digit $a$ let $w_{a,z}$ be the fraction of $b$ for which
$x(a+pb)\equiv z\bmod p$. Set
$\rho=\mathbb E_a\sum_z w_{a,z}^2\le1$. For two inputs with distinct
low digits there is exactly one slope giving the same output, since
the input difference is invertible. For distinct inputs sharing a low
digit there are $p$ such slopes if their low output digits agree, and
none otherwise. Including the distinguished input once gives
$$
 \mathbb E n=1+\rho-1/p,\qquad
 \mathbb E N=2+\rho-2/p. \tag{4}
$$
For triangular maps $\rho=1$.

## An estimate using the high digit

*Proof of (1).* Write $f(s)=s\log s$ for $s>0$ and $f(0)=0$. We claim
that for any list of nonnegative integers $y_i$ with sum $s$,
$$
 f(s)\le\sum_i y_i\log\max(2,y_i)
              +h\sum_{i<k}y_i y_k. \tag{5}
$$
For $y,z\ge2$, the binary entropy bound gives
$$
 f(y+z)-f(y)-f(z)\le h(y+z)\le h y z .
$$
Indeed the first difference divided by $y+z$ is
$-r\log r-(1-r)\log(1-r)$ for $r=y/(y+z)$, maximized at $1/2$ by
concavity and symmetry. The last inequality follows from
$(y-1)(z-1)\ge1$. Adding the nonzero entries one at a time proves (5)
when each is at least two. Now independently replace each entry equal
to one by zero or two with equal probabilities. The sum has expectation
$s$, each product in the last sum retains its expectation and the
expected first sum is the original first sum. Convexity of $f$ proves
(5) for the original list.

At fixed $j$ and output $v$, take $y_a$ to count the preimages with low
digit $a$. Sum (5) over $v$, divide by $p^2$ and average over $j$. The
left side becomes $H(x)$, since a fibre of size $s$ contributes $s$
copies of $\log s$. The first sum gives $\mathbb E\log\max(2,n)$ and
the second, without $h$, gives $\tfrac12\mathbb E(N-n)$, counting each
pair across distinct low digits once. Substitution of (4) proves (1).
$\square$

## An estimate using the low digit

*Proof of (2).* Fix $t$ and a low output digit $z$, and let $I$ be the
set of $a$ with $A(a)+ta=z\bmod p$. Ignore empty sets $I$. Conditional
on this cell, $a$ is uniform in $I$, $m=|I|$, and $b,u$ are independent
uniform digits, independent of $a$. The high output digit is
$$
 B_a(b)+tb+ua+\left\lfloor\frac{A(a)+ta}{p}\right\rfloor\bmod p .
$$
For fixed $a,b,t$ the $n$ solutions with this low digit are independent
of $u$. For each other $a'\in I$ the relative translation of the two
high output digits has nonzero coefficient $a'-a$ in $u$. Each of the
$p$ choices of $b'$ therefore matches with probability $1/p$. Thus
$$
 \mathbb E_u N=n+m-1. \tag{6}
$$
When $m\ne2$, Jensen's inequality gives
$\mathbb E_u\log N\le\log(n+m-1)$. For positive integers $k$,
$$
 \log k\le \tfrac h2 k+\Delta\mathbf1_{\{k=3\}}.
$$
This follows by checking $1,2,3,4$ and using $1/k<h/2$ for $k\ge4$.
In these cells $n+m-1=3$ requires $(m,n)=(1,3)$ or $(3,1)$.

Now let $I$ have size two. For independent uniform $u$ and high output
digit $v$, let $Y,Z$ count the preimages of $v$ from the two low digits.
The two arguments $v-ua$ for these digits are independent uniform
residues modulo $p$, since the two linear forms are independent.
Consequently $Y,Z$ are independent, each of mean one. Averages over
the cell with **uniform inputs** weight each high output by its
multiplicity. Hence
$$
 \mathbb E[\log N\mid t,z]
   =\tfrac12\mathbb E_{u,v} f(Y+Z).
$$
The binary entropy bound used in (5) gives
$$
 f(Y+Z)\le f(Y)+f(Z)+h(Y+Z)\mathbf1_{\{YZ>0\}}.
$$
By independence and the means, the expectation of
$(Y+Z)\mathbf1_{\{YZ>0\}}$ is $\Pr(Y>0)+\Pr(Z>0)$. Weighting by
multiplicity within each of the two low digits now gives
$$
 \mathbb E[\log N\mid t,z]\le
 \mathbb E[\log n+h/n\mid t,z]\le
 \tfrac h2\mathbb E[n+1\mid t,z].
$$
For the last inequality the function
$h(s+1)/2-\log s-h/s$ vanishes at $1,2$. Its derivative at $2$ is
$3h/4-1/2>0$ since $h=\int_1^2 dx/x>2/3$ by strict convexity.
Its second derivative is $(s-2h)/s^3>0$ on $[2,\infty)$.

In both cases the main term in the bound is $h/2$ times the conditional
mean of $N$ by (6). Averaging and using (4) proves (2). $\square$

## A discrepancy bound over the prime field

**Lemma 3 (PROVEN, pen and paper).** For $p\ge5$, a map
$B:\mathbb F_p\to\mathbb F_p$ and $U\subseteq\mathbb F_p$, put
$n(t,b)=\#\{b':B(b')+tb'=B(b)+tb\}$. With uniform independent $t,b$,
$$
 \alpha=\mathbb E|n(t,b)-1-2\mathbf1_U(t)|>1/42.
$$

*Proof.* We adjust the degree in
[Lemma 3 of the full-image bound](local-images.md#a-graph-over-the-prime-field).
We verify all three uses of that degree. Write $S=\mathbb F_p\setminus U$,
$n=n(t,b)$, $v=\mathbb E[(n-1)\mathbf1_S(t)]$,
$w=\mathbb E[(3-n)_+\mathbf1_U(t)]$ and
$r=\mathbb E[(n-3)_+\mathbf1_U(t)]$. Put $x=v+r$. Counting ordered
pairs of different indices at their unique common slope gives
$\mathbb E n=2-1/p$. Thus
$$
 \alpha=x+w,\qquad 2|U|=p-1+(\alpha-2x)p.
$$
Suppose $\alpha\le1/42$. Choose the degree
$D=\lfloor qp\rfloor$, where $q=1/4+3(2x-\alpha)/4\le15/56$.

1. The vanishing conditions of the cited proof cost at most
   $(3v+r)p^2/2\le 3xp^2/2$. At fixed $\alpha$ the derivative of
   $q^2-3x$ in $x$ is $3q-3<0$, so its minimum is at $x=\alpha$.
   There $(1/4+3\alpha/4)^2-3\alpha$ decreases up to $1/42$ and
   equals $1/3136$ at that endpoint. Hence
   $\binom{D+2}2>q^2p^2/2>3xp^2/2$.
2. The polynomial in (5) of the cited proof has degree at most
   $2D+2|U|-p+1\le |S|-1/2$. Its vanishing on $S$ gives the same
   polynomial identity. The argument at each $t\in U$ with more than
   $D$ triple values therefore still gives $F(t,Y)=0$ identically.
3. Each remaining $t\in U$ contributes at least $p-3D\ge11p/56$
   to $\alpha p^2$, so there are at most $4p/33$ of them. For $p\ge7$,
   $$\frac{|U|-4p/33}{p}\ge \frac{41}{84}-\frac1{14}-\frac4{33}
       >\frac{15}{56}.$$
   For $p=5$ we have $|U|\ge2$, $D\le1$ and fewer than one remaining
   slope. In either case the nonzero polynomial $F$ would vanish
   identically at more than $D$ slopes, a contradiction. $\square$

## A strict bound for arbitrary maps

**Lemma 4 (PROVEN, pen and paper).** For a triangular map and $p\ge5$,
$$
 D=\mathbb E(3-N)_+>\frac1{126}+\frac4{3p}.
$$

*Proof.* Put $P=\mathbb E(N-3)_+$, so $P=D-2/p$ by (4). Use
$D_i,P_i$ for the same expectations with the factor
$\mathbf1_{\{m=i\}}$, and put $q_i=\Pr(m=i)$. Apply Lemma 3 to each
$B_a$ with $U=\{t:m(a,t)=1\}$ and average over $a$. For $m=1$ we have
$N=n$. By (4) we obtain
$$
 1/42 <\mathbb E|n-1-2\mathbf1_{\{m=1\}}|
       =1-1/p-2q_1+2D_1\le q_2-2/p+2D_1.
$$
The last step uses $2-1/p=\mathbb E m\ge3-2q_1-q_2$, where the
equality follows by counting pairs for the graph of $A$.

We show $q_2\le2D_2+P_2$. In each cell of size two use the independent
counts $Y,Z$ in the proof of (2). Put $g(s)=2(3-s)_++(s-3)_+$.
We need $\mathbb E_{u,v}[(Y+Z)g(Y+Z)]/2\ge1$. Each mean-one law on
nonnegative integers is a mixture of laws supported on $\{0,k\}$ with
probability $1/k$ at $k$, for $k\ge1$. Indeed the mixing weight for
$Y$ is $k\Pr(Y=k)$, and these weights sum to one. Mix independently
for $Y,Z$, and fix the two indices $k,\ell$. If $k+\ell\ge6$, use
$g(s)\ge s-3$ and $\mathbb E(Y+Z)^2/2=1+(k+\ell)/2\ge4$.
Otherwise, up to interchanging the indices, the cases
$(1,1),(1,2),(1,3),(1,4),(2,2),(2,3)$ give respectively
$2,1,2,11/4,3/2,3/2$ for
$$
 \frac12\left((1-1/\ell)g(k)+(1-1/k)g(\ell)
       +(1/k+1/\ell)g(k+\ell)\right).
$$
This proves the claim. It follows that
$1/42<2D+P-2/p=3D-4/p$. $\square$

*Proof of (3).* Let $D=\mathbb E(3-N)_+$, $c=\log(4/3)$ and
$e=\log(9/8)$. The successive differences of $\log k$ decrease for
positive integers $k$. The differences from two to three and from three
to four are $c+e$ and $c$, respectively. Thus
$$
 H(x)\le\log3-c(1-\rho+2/p)-eD . \tag{7}
$$
At each $a$ replace every low output digit by a most frequent digit at
$a$, keeping the high output digits. Write $N',D'$ for the resulting
triangular map's quantities. A fraction
$\varepsilon=1-\mathbb E_a\max_z w_{a,z}\le1-\rho$ of inputs changes,
since $\sum_z w_{a,z}^2\le\max_z w_{a,z}$. Every old collision with
equal low input digits survives, since both low output digits were
equal and change by the same amount. Each lost ordered pair across
distinct low digits touches a changed input. For a fixed changed input,
the $p^2-p$ possible partners of different low digit each collided at
just one slope. Counting both orders therefore gives
$$
 D'\le D+\mathbb E(N-N')_+\le D+2\varepsilon .
$$
By Lemma 4, $D'>1/126+4/(3p)$ for $p\ge5$.
Substitute $D+2(1-\rho)\ge D'$ into (7)
and use $c>2e$ and $2c+e=h$ to get (3) for $p\ge5$. When $p=3$,
use $D\ge 3-\mathbb E N\ge2/p$ in (7). This gives
$H(x)\le\log3-h/p-e/p$, which implies (3) since $2/(3p)>1/126$.
$\square$

## Sharpness in the two classes

*Proof of Corollary 2.* Put $r=\Pr(n>2)$. When $r>0$, Jensen's
inequality conditional on $n>2$ and (4) give
$$
 \mathbb E(\log(n/2))_+
 \le r\log\big(\mathbb E n/(2r)\big)\le r\log(1/r).
$$
The left side vanishes for $r=0$. This proves the first bound by (1),
and the second follows from (2).

Take $A(a)=a^2\bmod p$ and $B_a(b)=b^2\bmod p$. For each $a,b$ we
have $m=n=2$ except possibly at $t=-2a,-2b$, and $n\le2$ always.
When $m=n=2$, the other low digit contributes a count $Y$ at a uniform
high target as $u$ varies. Completing the square gives probabilities
$(p-1)/(2p),1/p,(p-1)/(2p)$ at $0,1,2$. Thus
$$
 \mathbb E_u\log N=\mathbb E\log(2+Y)
      =\tfrac32 h+\Delta/p
$$
on these slopes. On all other slopes $\log N\ge0$, giving
$H(x)\ge (1-2/p)\tfrac32 h$. $\square$
