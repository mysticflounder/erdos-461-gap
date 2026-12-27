# An upper bound below $(1-\log 2)T$ for Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

For positive integers $T$, put $F(T)=\min_{n\ge 0} f(n,T)$, with $n$ an integer. All logarithms are natural. Write $h=\log 2$, $L=\log T$ and $W=\log L$.

**Theorem 1 (PROVEN, pen and paper).** As $T\to\infty$ through integers,
$$
\frac{F(T)}{T}\le 1-h-\frac{h}{2W}
 -\frac{h/2+h^2/8}{W^2}
 -\frac{h+h^2/4-h^3/24}{W^3}
 +O(W^{-4}).
\tag{1}
$$
In particular, every sufficiently large $T$ admits a window with fewer than $(1-\log 2)T$ distinct labels.

The uniform lower bound in the question remains **CONJECTURED**. [Pr_Huang's upper construction][1] gives $F(T)/T\le 1-\log 2+O(W/L)$ by averaging windows near $T^2/\log T$. The leading constant in (1) is the same. The negative term of order $1/W$ dominates the error in that estimate.

The idea is to choose the primes in two groups. A smaller cutoff $Y<T$ makes fully smooth integers less frequent in the averaging argument. The primes between $Y$ and $T$ could affect many of the remaining labels. We choose their residues so that all their multiples in the window occupy only $O(T/L)$ positions. The construction of those residues adapts the quadratic construction in [Green and Ruzsa, §5][2].

## Parameters and a more precise bound

Let $Q$ be the largest product of consecutive odd primes starting at $3$ that does not exceed $T$. Define
$$
 H=\prod_{\ell\mid Q}\frac{2\ell}{\ell+1},\qquad
 Y=\frac{TL}{H},\qquad X=T\left\lfloor\frac YL\right\rfloor,\qquad
 u=\frac{\log(2X)}{\log Y},
\tag{2}
$$
where $\ell$ ranges over primes. For $2\le w\le3$ put
$$
 R(w)=1-\log w+\frac12\int_1^{w-1}\frac{\log(w-t)}{t}\,dt.
$$

**Theorem 2 (PROVEN, pen and paper).** For sufficiently large $T$ the parameters satisfy $2<u<3$ and
$$
 \frac{F(T)}T\le R(u)+O(1/L).
\tag{3}
$$
We prove this estimate before expanding it to obtain (1).

## Sizes of the parameters

**Lemma 3 (PROVEN, pen and paper).** With the choices in (2),
$$
 \frac{\log H}{L}=\frac{h}{W}+\frac{h}{W^2}+\frac{2h}{W^3}+O(W^{-4}).
\tag{4}
$$
In particular $H/L\to\infty$, $\log Y\sim L$, and $2<u<3$ for all sufficiently large $T$.

*Proof.* Write $\vartheta(x)=\sum_{p\le x}\log p$ and $\pi(x)=\#\{p\le x\}$, always over primes. The only analytic estimate we import is [Axler, Theorem 1][3], which gives
$$
 \vartheta(x)=x+O(x/\log^3 x).
\tag{5}
$$
For a continuously differentiable weight $g$ on $[2,x]$, summing $g(p)=g(x)-\int_p^x g'(t)\,dt$ with weights $\log p$ gives
$$
 \sum_{p\le x}g(p)\log p=\vartheta(x)g(x)-\int_2^x\vartheta(t)g'(t)\,dt.
$$
Using $g(t)=1/\log t$ gives
$$
 \pi(x)=\frac{x}{\log x}+\frac{x}{\log^2 x}
                  +\frac{2x}{\log^3 x}+O(x/\log^4 x).
\tag{6}
$$
Indeed the main integral is $\int_2^x dt/\log^2 t$. Two integrations by parts give its displayed terms with a remainder bounded by a constant times $1+\int_2^x dt/\log^4 t$. The integral of the error from (5) is $O(1+\int_2^x dt/\log^5 t)$. Splitting at $\sqrt x$ gives $\int_2^x dt/\log^k t\ll_k x/\log^k x$ for each fixed $k>0$.

We will also use the consequence
$$
 \sum_{a<p\le b}\frac1p=\log\frac{\log b}{\log a}
                         +O(1/\log a)\qquad (b\ge a\ge 3).
\tag{7}
$$
In fact, summing $1/p=1/b+\int_p^b dt/t^2$ gives the left side as $\pi(b)/b-\pi(a)/a+\int_a^b \pi(t)\,dt/t^2$. Inserting $\pi(t)=t/\log t+O(t/\log^2 t)$ from (6) gives (7) uniformly in $b$.

Let $z$ be the largest prime in $Q$. It tends to infinity with $T$. Equation (5) gives $\vartheta(2z)>\vartheta(z)$ for large $z$, so the next prime is at most $2z$. The maximality of $Q$ gives $0\le L-\log Q\le\log(2z)$. Since $\log Q=\vartheta(z)-h$, (5) gives first $z\sim L$ and then $z=L+O(L/W^3)$. By (6),
$$
 \pi(z)-1=\frac L W+\frac L{W^2}+\frac{2L}{W^3}+O(L/W^4).
$$
Replacing $z$ by $L$ in the three main terms costs $O(L/W^4)$, since their derivatives on $[L/2,2L]$ are $O(1/W)$. Taking logarithms in the product for $H$ subtracts $\sum_{\ell\mid Q}\log(1+1/\ell)$ from $h(\pi(z)-1)$. This sum is $O(\log\log z)$ by (7), which proves (4).

Now $\log H\sim hL/W$, so $H/L\to\infty$ and $\log Y=L-\log H+W\sim L$. In particular $Y/L\to\infty$. The floor in (2) gives $\log(2X)=\log Y+L-W+O(1)$, whence $u=2+h/W+O(W^{-2})$. This places $u$ strictly between $2$ and $3$ for large $T$. $\square$

## A common set of positions for the large primes

**Lemma 4 (PROVEN, pen and paper).** For every integer $d$ with $Y<d<T$ there is a residue $r_d$ modulo $d$ such that
$$
 \left|\bigcup_{Y<d<T}\{0\le i<T:i\equiv r_d\pmod d\}\right|\ll T/L,
\tag{8}
$$
where $i$ ranges over integers.

*Proof.* Take $x_d$ to be the representative of $d^2$ modulo $Q$ in $[0,Q)$, and let $r_d$ be its residue modulo $d$. Every position counted for $d$ has the form
$$
  i=x_d+jd,\qquad j\in\mathbb Z,\qquad |j|<T/Y.
$$
The last inequality holds because both $i$ and $x_d$ lie in $[0,T)$ and $d>Y$. Allowing negative $j$ lets us use $Q$ up to $T$ even when $Q>d$.

Fix $j$. For each odd prime $\ell\mid Q$,
$$
 4i+j^2\equiv (2d+j)^2\pmod\ell.
$$
The nonzero residues pair as $a,-a$ with equal squares, and $4$ is invertible. Thus there are at most $(\ell+1)/2$ possibilities for $i$ modulo $\ell$. A residue modulo $Q$ is determined by its residues modulo these pairwise coprime primes, so there are at most $Q/H$ possibilities modulo $Q$. Each occurs at most $T/Q+1$ times in $[0,T)$. Summing over $j$ bounds the union by
$$
 (2T/Y+1)(T/Q+1)\frac{Q}{H}
 \le \frac{6T^2}{YH}=\frac{6T}{L},
$$
using $Q\le T$ and $Y<T$. This proves (8). $\square$

## Counting the fully smooth positions

**Lemma 5 (PROVEN, pen and paper).** The proportion of integers in $(X,2X]$ whose prime factors are all $\le Y$ is $R(u)+O(1/L)$.

*Proof.* Lemma 3 gives $2X<Y^3$, so an integer in the interval has at most two distinct prime factors above $Y$. Inclusion-exclusion therefore terminates after the pairs. For a prime $p>Y$ the number of multiples in the interval is $X/p+O(1)$. After division by $X$, the sum of the single-prime counts is
$$
 \sum_{Y<p\le2X}\frac1p+O(\pi(2X)/X)=\log u+O(1/L)
$$
by (6) and (7).

For a pair $p<q$ above $Y$ with $pq\le2X$, the count is $X/(pq)+O(1)$. The total normalized error from replacing these counts by reciprocal products is
$$
 \ll\frac1X\sum_{Y<p\le2X/Y}\pi(2X/p)
 \ll\frac1L\sum_{Y<p\le2X/Y}\frac1p
 \ll\frac1L.
$$
Here $\log(2X/p)\ge\log Y\sim L$, and (7) bounds the final sum of reciprocals because $2X/Y<Y^2$. Including the diagonal in the ordered reciprocal sum costs at most $\sum_{n>Y}n^{-2}=O(1/Y)$. By (7), that ordered sum is
$$
 \begin{aligned}
 \sum_{Y<p\le2X/Y}\frac1p\sum_{Y<q\le2X/p}\frac1q
 &=\sum_{Y<p\le2X/Y}\frac{\log(u-\log p/\log Y)}p+O(1/L)\\
 &=\int_1^{u-1}\frac{\log(u-t)}{t}\,dt+O(1/L).
 \end{aligned}
$$
For the last step, the cumulative reciprocal sum up to $Y^t$ starting above $Y$ is $\log t+O(1/L)$ uniformly on $1\le t\le u-1$. Partial summation against the decreasing function $\log(u-t)$ costs $O(1/L)$ because its endpoint values and its total variation are bounded by $\log 2$. Taking half the ordered sum, with the diagonal error accounted for, gives the pair term. Subtracting the single-prime term from $1$ and adding the pair term proves the lemma. $\square$

## Combining the residues

*Proof of Theorem 2.* Partition $(X,2X]$ into $X/T$ successive intervals of length $T$. This is a positive integer by (2) and Lemma 3. Some interval $a,a+1,\ldots,a+T-1$ has at most $T(R(u)+O(1/L))$ fully smooth positions by Lemma 5 and averaging. At every other position, removing all prime factors above $Y$ from $a+i$ leaves an integer at most $2X/Y\le2T/L$.

For each prime $p\le Y$ choose $e_p$ with $p^{e_p}>2X$. Impose
$$
 \begin{aligned}
 n+1&\equiv a\pmod {p^{e_p}} &&(p\le Y),\\
 n+1&\equiv-r_p\pmod p &&(Y<p<T).
 \end{aligned}
$$
The moduli are pairwise coprime. For completeness, if $D$ is their product and $b_m$ the desired residue modulo each modulus $m$, choose $c_m$ with $c_m D/m\equiv1\pmod m$ by Bézout's identity. Then $\sum_m b_m c_m D/m$ has the required residues, and adding a multiple of $D$ gives a positive value of $n+1$.

For $0\le i<T$ and $p\le Y$, the exponent of $p$ in $a+i$ is less than $e_p$, so the first congruence preserves that exponent in $n+1+i$. Every position with a factor $Y<p<T$ in $n+1+i$ belongs to the union in (8). The strict cutoff means a prime equal to $T$ requires no congruence. Outside that union and the original fully smooth positions, the new label is therefore at most $2T/L$. Counting at most one label per exceptional position and at most $2T/L$ other distinct positive integers proves (3). $\square$

## Expanding the estimate

*Proof of Theorem 1.* Set $s=(\log H)/L$ and $v=u-2$. The logarithms of $X$ and $Y$ in Lemma 3 give
$$
 v=\frac{s}{1-s}+O(W/L)
 =\frac hW+\frac{h+h^2}{W^2}
            +\frac{2h+2h^2+h^3}{W^3}+O(W^{-4})
$$
by (4). On putting $t=1+y$ in the integral defining $R$, the integrand becomes
$$
 \frac{\log(1+v-y)}{1+y}
  =(v-y)-\frac{(v-y)^2}{2}-y(v-y)+O(v^3)
 \qquad(0\le y\le v).
$$
The remainder is uniform since both Taylor expansions have bounded third derivatives near zero. Integration with the factor $1/2$ gives $v^2/4-v^3/6+O(v^4)$. Expanding $\log(2+v)$ as well gives
$$
 R(2+v)=1-h-\frac v2+\frac{3v^2}{8}-\frac{5v^3}{24}+O(v^4).
$$
Substitution into (3) yields (1), since $1/L=o(W^{-4})$. $\square$

## Completion matrix

The proof is on paper. The separate Lean obligations record formalization work outside this argument.

| Obligation | Statement | Label | Status | Evidence |
|---|---|---|---|---|
| P1 | Quantitative estimate for $\vartheta$ | PROVEN (paper) | ✅ done | [Axler, Theorem 1][3], equations (1.4) and (1.5) |
| P2 | Prime counts, reciprocal sums and the sizes of $H,Y,u$ | PROVEN (paper) | ✅ done | Lemma 3 |
| P3 | Simultaneous residue construction for all $Y<d<T$ | PROVEN (paper) | ✅ done | Lemma 4, adapting [Green and Ruzsa][2] |
| P4 | Smooth proportion with error $O(1/L)$ | PROVEN (paper) | ✅ done | Lemma 5 |
| P5 | Averaging, simultaneous congruences and label count | PROVEN (paper) | ✅ done | Proof of Theorem 2 |
| P6 | Expansion through $W^{-3}$ | PROVEN (paper) | ✅ done | Proof of Theorem 1 |
| L1 | Formal counterpart of P1 | CONJECTURED | ⬜ open | No formalization claimed here |
| L2 | Formal proof of P2–P6 | CONJECTURED | ⬜ open | No formalization claimed here |

**Conclusion (PROVEN, pen and paper).** The construction gives (3) and hence (1). It does not decide whether $F(T)/T$ has a positive lower bound. A further upper-bound question is whether one can replace the saving $h/(2W)$ by a fixed positive constant for all large $T$.

## References

1. Pr_Huang, [forum post 8948, Erdős Problem #461][1], 10 September 2026. This supplies the averaging idea.
2. Ben Green and Imre Z. Ruzsa, [*On the arithmetic Kakeya conjecture of Katz and Tao*][2], §5, proof of Theorem 1.7. The [preprint](https://arxiv.org/abs/1712.02108) numbers the result Theorem 1.2. The quadratic choice of representatives and the bound on their images modulo each auxiliary prime come from this argument.
3. Christian Axler, [*New estimates for some functions defined over primes*][3], *Integers* **18** (2018), A52, Theorem 1. The [preprint](https://arxiv.org/abs/1703.08032) numbers the result Theorem 1.1.

[1]: https://www.erdosproblems.com/forum/thread/461#post-8948
[2]: https://doi.org/10.1007/s10998-018-0270-z
[3]: https://math.colgate.edu/~integers/s52/s52.pdf
