# Recovering residue classes from smaller primes in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Problem statement and additional notes](https://www.erdosproblems.com/461) · [Erdős Problems](https://www.erdosproblems.com/461)

We give a necessary condition on the residues of a putative counterexample. The unrestricted question remains **CONJECTURED**.

For integers $T\ge 2$ and $n\ge 0$ write
$$
R_T(m)=\prod_{\substack{p<T\\p\mid m}}p,\qquad
E(n,T)=\{1\le i\le T:R_T(n+i)>T\}.
$$
The letters $p,b$ denote primes. Fix real numbers
$$
0<\delta<1/2,\qquad 0<a_0<a_1<\delta/2,\qquad \beta>0.
$$
Use the family of moduli
$$
\mathcal D=\{d:1<d\le\sqrt T,\ d\text{ squarefree},\ p\mid d\Rightarrow p>T^\delta\}.
$$
For a set of positive integers its reciprocal mass is the sum of their reciprocals.

**Theorem 1 (PROVEN, pen and paper).** For all sufficiently large $T$ choose any set $\mathcal B$ of primes in $[T^{a_0},T^{a_1}]$ with reciprocal mass at least $\beta$. Given $\mathcal B$ and the residues of $n$ modulo its members, we can construct lists $L_d\subseteq\mathbb Z/d\mathbb Z$, $d\in\mathcal D$, such that
$$
\sum_{d\in\mathcal D}\frac{|L_d|}{d}\le C,\qquad
\sum_{\substack{d\in\mathcal D\\(-n\bmod d)\notin L_d}}\frac1d
    \le C\frac{|E(n,T)|}{T}\le C\frac{f(n,T)}{T}.
\tag{1}
$$
The constants $C$ and the threshold on $T$ depend only on $\delta,a_0,a_1,\beta$. The same lists work for every $n$ realizing the given residues. The construction is deterministic.

Every $i\in E(n,T)$ gives a smooth part occurring once. Indeed, another occurrence would give a nonzero difference of positions divisible by $R_T(n+i)>T$, proving the last inequality of (1). Thus a fixed positive reciprocal mass of missed residues implies a linear lower bound in the problem. In the other direction, on any sequence with $f(n,T)=o(T)$, the reciprocal mass of the missed moduli tends to zero.

### Relation to preceding work

[Pr_Huang's forum post of 19 July 2026](https://www.erdosproblems.com/forum/thread/461#post-7850) studies the entropy of a smooth-part label at a uniform position, using residues at prime powers to describe the interval. Here we fix residues at a set of smaller primes and ask which joint residues at larger primes can occur as the start $n$ varies. We will count these possibilities directly in Corollary 2.

The [progression criterion](progression-criterion.md) starts from a cover of points $(p,r_p)$ by polynomial progressions, with $0\le r_p\le T$ and $p\mid n+r_p$. Our lists need no such hypothesis. Their sizes have a reciprocal-weighted bound, with no control here on the shapes of their graphs. Neither comparison supplies an input to the proof.

### Proof idea

For moduli $d$ of a given size we find a set of positions $F$ of positive density, determined by $\mathcal B$ and its residues. The product of the small primes hitting a position in $F$ is large enough that an additional hit by $d$ puts the position in $E(n,T)$. We list the classes modulo $d$ containing few positions of $F$.

For prime moduli, a large sieve estimate controls the number of such classes. For composite moduli, the Fourier frequencies with reduced denominator smaller than $d$ could be used many times. We arrange that $F$ has nearly constant density on every class modulo every proper divisor of $d$. This leaves a large discrepancy at frequencies of reduced denominator exactly $d$, to which we can apply the same estimate.

## 1. Choice of exponents and primes

All implicit constants may depend on the four fixed parameters. We use $\sum_{T^\delta<p\le\sqrt T}1/p\ll_\delta 1$. For a direct bound, the primes $m<p\le 2m$ divide $\binom{2m}{m}\le 4^m$, so for $m\ge2$ their reciprocal mass is at most $(\log 4)/\log m$. Cover the range by dyadic intervals with $m$ a power of two. There are $O(\log T)$ such intervals and $\log m\gg_\delta\log T$ in each. Put $J=\lceil 1/(2\delta)\rceil$. Each member of $\mathcal D$ has at most $J$ prime factors since each exceeds $T^\delta$. Consequently
$$
1+\sum_{d\in\mathcal D}\frac1d
\le\sum_{j=0}^J\left(\sum_{T^\delta<p\le\sqrt T}\frac1p\right)^j
\ll_\delta 1.
\tag{2}
$$

Set
$$
H_*=\lceil 1/a_0\rceil+1,\qquad
\kappa=(\delta-2a_1)/2,\qquad
\xi=\frac{\kappa}{H_*+2}.
$$
Partition both exponent intervals $[a_0,a_1]$ and $[\delta,1/2]$ into the least possible number of equal subintervals of length at most $\xi$, assigning common endpoints to the interval on their left. Call their numbers $m$ and $m'$ respectively. In the first partition choose the leftmost interval $[a,a']$ for which the primes of $\mathcal B$ with exponent $\log b/\log T$ in that interval have reciprocal mass at least $\beta/m$. Such an interval exists by summation. Set
$$
\eta=\min\{\beta/(2m),2^{-J-8}\}.
$$
Retain primes of $\mathcal B$ in this interval in increasing order, stopping as soon as their reciprocal mass reaches $\eta$. Call the retained set $\mathcal A$ and its mass $\lambda$. For large $T$ we have $\eta\le\lambda\le 2\eta$ since the last prime adds at most $T^{-a_0}$.

Fix an interval $[x,x']$ of the second partition. Write $\mathcal D_x$ for the members of $\mathcal D$ with $\log d/\log T$ in that interval and put
$$
h=\lfloor(1-x)/a\rfloor+1.
$$
Then $1\le h\le H_*$ and
$$
ha>1-x,\qquad
x'-\delta+(h+1)a'\le 1-\delta+2a+(h+2)\xi\le1-\kappa.
\tag{3}
$$
Indeed $(h+1)a\le1-x+2a$, and the two widths are at most $\xi$. Every proper divisor $v$ of $d\in\mathcal D_x$ satisfies $v\le T^{x'-\delta}$, since $d/v$ has a prime factor exceeding $T^\delta$.

## 2. A set with uniform density on the proper divisors

For $1\le i\le T$ put
$$
H(i)=\#\{b\in\mathcal A:b\mid n+i\},\qquad
F=\{1\le i\le T:H(i)\ge h\}.
$$
These depend only on the supplied data and the chosen exponent interval. For $d\in\mathcal D_x$ we have
$$
i\in F,\quad d\mid n+i\quad\Longrightarrow\quad i\in E(n,T).
\tag{4}
$$
Indeed the primes in $\mathcal A$ are coprime to $d$, and $dT^{ha}\ge T^{x+ha}>T$ by (3).

For $j=h,h+1$ let $M_j$ be the sum of $1/q$ over all products $q$ of $j$ distinct members of $\mathcal A$, each product counted once. Write $\mu=M_h$. Then
$$
\mu\gg 1,\qquad (h+1)M_{h+1}\le \lambda\mu .
\tag{5}
$$
For the first estimate, expand $\lambda^h$. The distinct tuples contribute $h!\mu$. If $h\ge2$ the others contribute at most
$\binom h2 \lambda^{h-2}\sum_{b\in\mathcal A} b^{-2}\le\binom h2 \lambda^{h-1}T^{-a_0}$.
For $h=1$ the error is zero. Use $\lambda\ge\eta$ and bounded $h$. For the second estimate, retain only distinct primes in the expansion of $\lambda M_h$.

For any $v\ge1$ define the density relative to $T/v$ by
$$
D_v(r)=\frac vT\#\{i\in F:i\equiv r\bmod v\}.
$$
We claim that for $d\in\mathcal D_x$, all proper divisors $v\mid d$ including $1$, and all $r$, we have
$$
|D_v(r)-\mu|\le 2^{-J-3}\mu.
\tag{6}
$$
Indeed for each product $q$ counted in $M_j$ we have $(q,v)=1$ and $vq\le T^{1-\kappa}$ by (3). The two congruences $i\equiv r\bmod v$, $i\equiv -n\bmod q$ give a single residue modulo $vq$ by the Chinese remainder theorem. Its count differs from $T/(vq)$ by at most one. Summing the resulting bounds gives
$$
(1-T^{-\kappa})M_j
\le \frac vT\sum_{\substack{1\le i\le T\\i\equiv r\bmod v}}\binom{H(i)}j
\le (1+T^{-\kappa})M_j .
$$
For every integer $u\ge0$,
$$
\binom uh-(h+1)\binom u{h+1}
\le \mathbf 1_{\{u\ge h\}}
\le \binom uh .
$$
At $u=h$ both outer terms are one. Below $h$ they vanish, and above $h$ the left side is $(1-u+h)\binom uh\le0$. We obtain
$$
|D_v(r)-\mu|
\le \big(T^{-\kappa}+(1+T^{-\kappa})\lambda\big)\mu.
$$
Since $\lambda\le2^{-J-7}$, this proves (6) for sufficiently large $T$.

## 3. The lists and the large sieve

For each $d\in\mathcal D_x$ take
$$
L_d=\{r\bmod d:D_d(r)<\mu/2\}.
$$
To estimate their total size, put $\mathrm e(t)=\exp(2\pi\mathrm i t)$ with $\mathrm i^2=-1$ and $G(\theta)=\sum_{i\in F}\mathrm e(i\theta)$. For each $v\mid d$ write
$$
P_v(r)=\frac1T\sum_{\substack{0\le j<v\\(j,v)=1}}
G(j/v)\,\mathrm e(-jr/v).
$$
In particular $P_1(r)=|F|/T$. Finite Fourier orthogonality, obtained by summing a geometric progression, gives
$$
D_d(r)=\frac1T\sum_{0\le j<d}G(j/d)\,\mathrm e(-jr/d)
      =\sum_{v\mid d}P_v(r),
$$
where the second equality groups fractions by reduced denominator. For a squarefree integer $u$ set $\nu(u)=(-1)^{\omega(u)}$ with $\omega(u)$ its number of prime factors. Then
$$
P_d(r)=\sum_{v\mid d}\nu(d/v)D_v(r)
      =\sum_{v\mid d}\nu(d/v)(D_v(r)-\mu).
$$
Indeed substituting the preceding identity for $D_v$ leaves coefficient $\sum_{w\mid d/u}\nu(w)$ on $P_u$, equal to one for $u=d$ and zero otherwise by the binomial theorem. The same zero sum for $d>1$ removes the constant $\mu$. For $r\in L_d$ the $v=d$ term has modulus greater than $\mu/2$. The remaining terms cost at most $2^J 2^{-J-3}\mu$ by (6), so $|P_d(r)|\ge\mu/4$. A second use of orthogonality gives
$$
\frac{\mu^2}{16}\frac{|L_d|}{d}
\le\frac1d\sum_{r\bmod d}|P_d(r)|^2
=\frac1{T^2}\sum_{\substack{0\le j<d\\(j,d)=1}}|G(j/d)|^2.
\tag{7}
$$

All fractions on the right for $d\in\mathcal D_x$ are distinct modulo one. Any two have circular distance at least $1/T$ because the product of their denominators is at most $T$. Here is the large sieve bound at this spacing. Put arcs of length $1/T$ around the fractions on $\mathbb R/\mathbb Z$. They have disjoint interiors. On each arc $I$ with midpoint $\theta$, the fundamental theorem of calculus applied to $|G|^2$ and averaging over points of the arc give
$$
|G(\theta)|^2\le T\int_I |G|^2+2\int_I |G G'|.
$$
Over the full circle, orthogonality of the integer exponentials gives
$\int |G|^2=|F|$ and $\int |G'|^2=4\pi^2\sum_{i\in F}i^2\le4\pi^2 T^2 |F|$.
Summing over the arcs and applying Cauchy–Schwarz bounds the sum of $|G(\theta)|^2$ by $(1+4\pi)T|F|$. Now (7), $|F|\le T$ and (5) give
$$
\sum_{d\in\mathcal D_x}\frac{|L_d|}{d}\ll 1.
\tag{8}
$$

## 4. The mass of missed residues

Still working in one interval $[x,x']$, put
$$
\mathcal U=\{d\in\mathcal D_x:(-n\bmod d)\notin L_d\},\qquad
A=\sum_{d\in\mathcal U}\frac1d,\qquad
K(i)=\#\{d\in\mathcal U:d\mid n+i\}.
$$
By definition of $L_d$ each $d\in\mathcal U$ contributes at least $\mu T/(2d)$ positions in $F$. By (4) all these positions belong to $E(n,T)$. Thus
$$
\frac{\mu T}2 A
\le \sum_{i\in F}K(i)
\le \sum_{i\in E(n,T)}K(i)
\le \left(|E(n,T)|\sum_{i=1}^T K(i)^2\right)^{1/2}.
\tag{9}
$$
For $d,d'\in\mathcal U$ we have $\operatorname{lcm}(d,d')\le dd'\le T$. Counting multiples gives
$$
\frac1T\sum_{i=1}^T K(i)^2
\le 2\sum_{d\in\mathcal U}\frac1d
        \sum_{d'\in\mathcal U}\frac{\gcd(d,d')}{d'}.
$$
For fixed $d$, group the inner sum by $v=\gcd(d,d')$. Each summand is $1/(d'/v)$, and $d'/v\in\mathcal D\cup\{1\}$. For each $v$ these quotients are distinct, hence the contribution is bounded by (2). There are at most $2^J$ choices of $v$. This gives $\sum_i K(i)^2\ll TA$. If $A>0$, squaring (9) and dividing by $T^2 A$ gives $A\ll |E(n,T)|/T$ by (5). The bound holds also for $A=0$. Summing this estimate and (8) over the fixed number $m'$ of intervals proves Theorem 1. $\square$

## 5. Joint residues and several sets of small primes

**Corollary 2 (PROVEN, pen and paper).** Fix $\mathcal B$ as in Theorem 1 and a finite family of starts $n_1,\ldots,n_s$ agreeing modulo every $b\in\mathcal B$. Then
$$
\sum_{d\in\mathcal D}\frac1d
 \#\{(-n_j\bmod p)_{p\mid d}:1\le j\le s\}
\le C\left(1+\sum_{j=1}^s\frac{|E(n_j,T)|}{T}\right).
\tag{10}
$$
For one start $n$ and $s\ge1$ choices $\mathcal B_1,\ldots,\mathcal B_s$ each satisfying the hypotheses, form the lists for each choice separately. The sets may be disjoint or overlap. Their intersections $L_d^\cap$ satisfy
$$
\sum_{d\in\mathcal D}\frac{|L_d^\cap|}{d}\le C,\qquad
\sum_{\substack{d\in\mathcal D\\(-n\bmod d)\notin L_d^\cap}}\frac1d
\le Cs\frac{|E(n,T)|}{T}.
\tag{11}
$$
In either case $C$ can be taken as in (1). In (10) it suffices that the starts agree on the subset $\mathcal A$ selected from $\mathcal B$ in §1, since that selection uses no residues and the subsequent construction uses only those on $\mathcal A$.

**Proof.** Since $d$ is squarefree, the Chinese remainder theorem identifies each tuple in (10) with a distinct residue class of $-n_j$ modulo $d$, counting a repeated tuple once. Each distinct residue either belongs to the single common list $L_d$ or is missed at some start. Summing the list sizes once and the missed masses over the starts gives (10). For (11), an intersection is a subset of the first list and a miss in the intersection is a miss in at least one list. Apply (1) to each choice and add. This argument requires no statistical independence. $\square$

For the prime moduli alone, (1) bounds the total reciprocal mass of primes with $|L_p|>M$ by $C/M$ for every $M>0$. Discarding those lists therefore gives a uniform size cutoff at an additional cost of at most $C/M$ in missed mass. The same observation applies to the composite moduli in (1).

## 6. Completion matrix

The [independent audit](reviews/skeptic-residue-recovery-2026-12-26.md) covers the pen-and-paper argument. The earlier forum discussion and the progression criterion are background only.

| Obligation | Statement | Label | Status | Evidence |
|---|---|---|---|---|
| O1 | A row with radical exceeding $T$ gives a unique smooth part | PROVEN (pen and paper) | ✅ done | Preamble |
| O2 | Bounded reciprocal mass of moduli and exponent choices | PROVEN (pen and paper) | ✅ done | §1, (2) and (3) |
| O3 | A hit by the target modulus in $F$ forces a large radical | PROVEN (pen and paper) | ✅ done | §2, (4) |
| O4 | The density of $F$ on all proper divisor classes is close to the same positive number | PROVEN (pen and paper) | ✅ done | §2, (5) and (6) |
| O5 | A listed class forces discrepancy at reduced denominator $d$ | PROVEN (pen and paper) | ✅ done | §3, (7) |
| O6 | The large sieve bounds the total weighted list size | PROVEN (pen and paper) | ✅ done | §3, (8) |
| O7 | The second moment of the missed moduli bounds their reciprocal mass | PROVEN (pen and paper) | ✅ done | §4, (9) and the divisor grouping |
| O8 | Theorem 1 with uniform constants for all starts realizing the given data | PROVEN (pen and paper) | ✅ done | §§1–4, finite summation |
| O9 | Joint support, intersections and size cutoff | PROVEN (pen and paper) | ✅ done | §5 |

## 7. What remains

Theorem 1 restricts the joint residue classes of every sequence violating the proposed lower bound. The first unresolved step in using this restriction is to decide whether the intersections in (11) force any common description of the residue graph on a set of primes of positive reciprocal mass. A second question is whether such a description meets the hypotheses of a sufficient criterion for #461. The argument gives neither unique recovery at individual primes nor a solution of the unrestricted problem.
