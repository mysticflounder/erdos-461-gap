# Repeated labels at larger gap scales in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The unrestricted lower bound remains **CONJECTURED**. We extend the
simultaneous shift and distinct-label estimates in
[the repeat-mixing theorem](repeat-mixing.md) to scales below the observed
gap. A second result compares distinct counts on shorter contiguous
intervals with the gap probabilities in the original interval.

Write $T\to\infty$ through integers and let $n=n(T)\ge0$ be integral. For
$1\le i\le T$ let $X_i=s_T(n+i)$ and write
$$
 L=\log T,\qquad W=\log L,\qquad g_i=\log(T/X_i),\qquad
 m_y=\#\{i:X_i=y\}.
$$
Let $I$ be uniform on $\{1,\ldots,T\}$ and put $Y=X_I$. All logarithms are
natural. Write $[v]_T$ for the representative of $v$ in $\{1,\ldots,T\}$
modulo $T$.

**Theorem 1 (PROVEN, pen and paper).** Let $A=A(T)>0$
be a deterministic scale satisfying $W=o(A)$, $A=o(L)$ and
$g_I/A\to+\infty$ in probability. Fix $0<c<1/4$ and put
$K=\lfloor e^{cA}\rfloor$ and $b=\sqrt{AW}$. Use the following sampling rule.

* Let $\mathcal D$ consist of integers $d$ in $(Te^{-A},Te^{-A/2}]$ with all
  prime factors greater than $e^A$. Set $H_d=\{i:d\mid n+i\}$ and draw $d$
  with probability proportional to $|H_d|$, independently of $I$.
* Given $Y$, draw $I_1,\ldots,I_K$ independently and uniformly from the
  rows of label $Y$, independently of $d$.

For every fixed $0<\eta<1/4-c$ and every deterministic nonempty family
$\mathcal F$ of $\exp(o(A))$ functions $F:\{1,\ldots,T\}\to\mathbb C$
bounded in absolute value by one, the samples are distinct with probability
$1-o(1)$ and, simultaneously for all $j\ne k$ and $F\in\mathcal F$,
$$
 \left|\frac1{|H_d|}\sum_{m\in H_d}F([m+I_j-I_k]_T)
       -\frac1T\sum_{i=1}^T F(i)\right|\le e^{-\eta A}. \tag{1}
$$
In particular the fraction of each translated progression on which
$X_i\ge Te^{-A}$ is $o(1)$ with probability $1-o(1)$, uniformly over
the sampled pairs.

Partition $\{1,\ldots,T\}$ into $\lceil A\rceil$ consecutive blocks of sizes
differing by at most one. Let $J$ index the samples in a block with the
largest sample count, breaking ties by the first block. With probability
$1-o(1)$, one can discard a fraction $o(1)$ of entries in
$$
  m+I_j-I_k,\qquad m\in H_d,\quad j,k\in J,\quad j<k, \tag{2}
$$
so that every retained entry lies in $\{1,\ldots,T\}$, the retained labels are
pairwise distinct, and all lie in
$$
 \big[\exp((1+2c)A+b),\ Te^{-A}\big). \tag{3}
$$

If $f(n,T)/T\to0$ and $\log X_I/L\to1$ in probability, Theorem 1
applies for some $A/W^2\to\infty$. Indeed, the
[normalized gap theorem](gap-escape.md) gives $g_I/W^2\to+\infty$
in probability. Choose $h=h(T)\to\infty$ sufficiently slowly that
$\mathbb P(g_I\le h^2W^2)=o(1)$ and $hW^2\le\sqrt L$, and take $A=hW^2$.

## 1. The simultaneous shifts

For every fixed $C>0$, we have $Y<Te^{-(C+1)A}$ outside probability
$o(1)$ by the assumption on $g_I/A$. There are at most $Te^{-(C+1)A}$
possible positive integer labels below that bound. Those that occur at
most $e^{CA}$ times cover at most $Te^{-A}$ rows. Thus
$$
 \mathbb P\big(Y<Te^{-CA},\ m_Y>e^{CA}\big)\longrightarrow1. \tag{4}
$$
By [the unit-band count, (8)](repeat-mixing.md#3-simultaneous-shifts),
taking its $s=W$ and using $0\le g_I\le L$ on $Y\le T$, there is an
absolute $C_0$ such that the event
$$
 Y\le T,\qquad m_Y\ge e^{10A},\qquad
 m_Y\ge (T/Y)e^{-C_0 W} \tag{5}
$$
has probability $1-o(1)$.

On (5) the conditional probability of repeated samples is at most
$\binom K2 e^{-10A}$. For a fixed test let $Z_d(h)$ denote the difference
inside the absolute value in (1) for displacement $h$.
[The Fourier estimate, Lemma 2](repeat-mixing.md#1-the-fourier-estimate)
applies at the present scale $A\to\infty$, $A=o(L)$. It bounds the
mean square of $Z_d$ under the random $d$ and an independent uniform
residue modulo $T$ by $\beta=O(A^2e^{-A/2})$. For each ordered pair of
sample indices, let $\mu(h)$ denote the probability that its two
samples are distinct and have displacement $h\bmod T$.
The [two-occurrence count, (6)](repeat-mixing.md#2-two-occurrences-of-one-label)
gives $T\mu(h)\le \tau(h)+\tau(T-h)$ for $1\le h<T$, where $\tau(v)$
counts the positive divisors of $v$. Also $\mu(0)=0$. Therefore for each
fixed integer $r\ge2$, the $r$th moment of $T\mu(h)$ at a uniform residue
is $L^{O_r(1)}$ by the divisor-moment bound in
[the simultaneous shift proof](repeat-mixing.md#3-simultaneous-shifts).
Hölder and the mean square bound give
$$
 \sum_{h\bmod T}\mu(h)\mathbb P_d\bigl(|Z_d(h)|>e^{-\eta A}\bigr)
 \ll L^{O_r(1)}(\beta e^{2\eta A})^{1-1/r}.
$$
Choose $r$ so that $(1-1/r)(1/2-2\eta)>2c$. The union bound over
$K(K-1)|\mathcal F|$ tests gives $o(1)$ since $W=o(A)$. This proves
(1). Adding the indicator of $X_i\ge Te^{-A}$ to $\mathcal F$ gives the
last assertion about the translates, by (4). Every base row in $H_d$
has $X_i\ge d>Te^{-A}$.

## 2. Counting collisions after shifting

Let $x_0=\exp((1+2c)A+b)$. For each positive integer $x<x_0$, the rows
with label $x$ lie in the progression $x\mid n+i$. Their quotients form
a subset of a consecutive interval of length $U_x=T/x+O(1)$. For a
row of label $x$, the quotient has no prime factor below $T$. Take
$Q=U_x^{1/8}$ in the [mean square upper sieve](rough-divisors.md#an-upper-sieve)
as in [the per-label count](exact-marginals.md#1-relation-to-actual-intervals).
The proof uses only that the sifted primes include those at most $Q$,
and that $Q^4/U_x\ll1$. Since $x_0=T^{o(1)}$, we have $\log U_x\asymp L$,
$Q<T$ and $m_x\ll T/(xL)$. Hence
$$
 \mathbb P(X_I<x_0)\ll\frac{1+\log x_0}{L}=o(1). \tag{6}
$$
Using both indicators of the forbidden ranges in (1) and (4) removes
an $o(1)$ fraction of entries from every column of (2) on the circle.
The absolute shifts in (2) are at most $T/\lceil A\rceil+1$.
Discarding the base rows within this distance of a boundary costs
$O(1/A+1/|H_d|)=o(1)$ in each column. The remaining output rows are
ordinary integer positions and their labels satisfy (3).

By [the coprimality estimate, (10)](repeat-mixing.md#4-distinct-labels-in-the-array),
for each fixed $0<|v|\le T$,
$\mathbb P_d(\gcd(d,v)>1)\ll ALe^{-A}$. Since $d$ is independent of the
samples and $Y$, a union bound and (5) give
$\gcd(d,Y)=\gcd(d,I_j-I_k)=1$ for all $j\ne k$ with probability $1-o(1)$.
Here the samples are distinct, $Y\le T$ and
$(1+K^2)ALe^{-A}=o(1)$. If an output label $x$ occurs twice in one
column, it divides the difference $td$ between the two output positions,
where $0<|t|\le T/d\le e^A$. The label $x$ is coprime to $d$
since $n+m+I_j-I_k\equiv I_j-I_k\pmod d$. Thus $x\le e^A<x_0$,
so no within-column collision survives the cut.

For $\gcd(d,Y)=1$, the average of $\log\gcd(Y,n+m)$ over $m\in H_d$
is $O(W)$ by [the prime-power bound, (11)](repeat-mixing.md#4-distinct-labels-in-the-array).
In its proof the rounding term is at most $L/|H_d|=o(1)$ since
$|H_d|\ge e^{A/2}-1$ and $W=o(A)$. Discard the base rows with
$\log\gcd(Y,n+m)>b/4$. This costs $O(W/b)=o(1)$ and ensures
$\gcd(Y,x)\le e^{b/4}$ at every remaining output, because $Y\mid I_j-I_k$.

To bound the remaining cross-column collisions, condition only on $d,Y$
with (5). Work first with the full array, before block selection or
deletions. For any two different unordered index pairs, some sample
index in the second pair does not belong to the first. Expose all
samples except this one. If the first entry belongs to the window,
its output label $x$ is fixed. For the second entry to share it, the
unexposed sample must lie in a given class modulo $x$. Its support also
lies in one class modulo $Y$. Thus the conditional probability that
the collision occurs with $x\ge x_0$ and $\gcd(Y,x)\le e^{b/4}$ is at
most
$$
 \frac{1+T\gcd(Y,x)/(xY)}{m_Y}
 \le e^{-10A}+\exp\big(-(1+2c)A-3b/4+C_0W\big).
$$
There are at most $(|H_d|K^2)^2$ ordered choices of entries.
Using $|H_d|K^2\ll e^{(1+2c)A}$, the expected number of these
colliding pairs divided by $|H_d|K^2$ is $O(e^{-b/2})$ for large $T$.
By Markov, with probability $1-o(1)$ the ratio is at most $e^{-b/4}$.
Removing both entries of every such pair costs an $o(1)$ fraction in
the selected array. Indeed $|J|\ge K/\lceil A\rceil$ and
$A^2e^{-b/4}=o(1)$ as $\log A\le W=o(b)$.
After this deletion all distinct columns have disjoint retained labels.
This proves Theorem 1.

## 3. Shifts inside the progression of one label

**Corollary 2 (PROVEN, pen and paper).** Under the
hypotheses of Theorem 1, the resampling estimate of
[Proposition 4](repeat-mixing.md#5-resampling-on-the-multiples-of-one-label)
holds for the new scale $A$. More generally, for any fixed
$0\le\theta<1/2$ the right side of its inequality (12) is at most
$$
 \exp\bigl((-1/4+\theta/2+o(1))A\bigr)
$$
uniformly for subsets $B\subseteq B_Y$ with $|B|\ge e^{-\theta A}|B_Y|$,
on an event of probability $1-o(1)$ over $Y$.

The quotient of the original interval by $Y$ has length
$N=T/Y+O(1)$, so by (4), $\log N/A\to+\infty$ in probability. Choose a
deterministic sequence $C_1(T)\to\infty$ slowly enough that
$\log N\ge C_1(T)A$ on an event of probability $1-o(1)$. On this event,
[the Fourier estimate](repeat-mixing.md#1-the-fourier-estimate) applies
uniformly in the quotient interval. Uniformity follows by applying
the estimate to any sequence of violating windows, which would still
satisfy $A=o(\log N)$. On (5), $|B_Y|=m_Y\gg Ne^{-C_0W}$. Insert
$|B|\ge e^{-\theta A}m_Y$ and $\beta=O(A^2e^{-A/2})$ in (12), and use
$W=o(A)$.

## 4. Two ways of shortening the interval

**Proposition 3 (PROVEN, pen and paper).** If $1\le d<T$
divides $n+i$, put $v=(n+i)/d$ and $M=\lfloor T/d\rfloor$. Then
$$
 \log(M/s_M(v))\ge g_i-\log(T/(dM))\ge g_i-1/M .
$$
In a succession of quotient shortenings the same bound applies using
the product of the dividing factors and the final length.

Every prime of $d$ or $s_M(v)$ is below $T$. Since $d s_M(v)$ divides
$n+i$, we have $d s_M(v)\mid X_i$. This gives the first inequality.
From $M\le T/d<M+1$, the rounding term is at most $1/M$. For another
dividing factor $e$, the identity
$\lfloor\lfloor T/d\rfloor/e\rfloor=\lfloor T/(de)\rfloor$ follows by
integer division with remainder. Iterating gives the final claim. If the
final length is at least two, the product $D$ of the dividing factors
satisfies $D\le T/2$. If the final length is one, the rounding bound
still follows from $D\le T<2D$. It also covers $D=T$ for a selection whose
dividing factors have all their primes below $T$, when the rounding loss
is zero. For $T\ge M\ge3$, $\log\log M$ is nonnegative and increasing in
$M$. Thus a row whose quotient gap is at most $K(\log\log M)^2$ already
had original gap at most $K(\log\log T)^2+1/M$.

**Proposition 4 (PROVEN, pen and paper).** Suppose
$f(n,T)/T\to0$. Fix $u=u(T)\to\infty$ with $u=o(L)$. Put
$M=\lfloor Te^{-u}\rfloor$, $u_*=\log(T/M)$ and $B=\lfloor T/M\rfloor$.
Partition the first $BM$ rows into consecutive blocks $J_1,\ldots,J_B$
of size $M$. Write $n_b=n+(b-1)M$ for the start of block $b$. Then
$$
 \frac1B\sum_{b=1}^B
 \left|\frac{f(n_b,M)}{M}-\frac1M\#\{i\in J_b:g_i<u_*\}\right|
 \longrightarrow 0. \tag{7}
$$
In particular the mean normalized distinct count of the blocks equals
$\mathbb P(g_I<u_*)+o(1)$.

At the original cutoff $T$, each label $X_i>M$ appears at most once in
a block by divisibility of its repeated displacements. For every $v>0$
the labels smaller than $M e^{-v}$ account for at most $M e^{-v}$
distinct values in that block. The distinct count at cutoff $T$ is
therefore at least $\#\{i\in J_b:g_i<u_*\}$ and at most this count plus
$$
 M e^{-v}+\#\{i\in J_b:u_*\le g_i\le u_*+v\}.
$$
Replacing a row's label changes its block's distinct count by at most one.
Rows whose labels change on replacing the cutoff $T$ by $M$ are among
those divisible, after adding $n$, by some prime in $[M,T)$.
The fraction of such rows is at most
$$
 \sum_{M\le p<T}\frac1p+\frac{\pi(T)}T
 \ll (u_*+1)/L.
$$
Indeed $\log M=(1-o(1))L$, and partial summation in
[the prime sum estimate](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap)
bounds the reciprocal sum by $\log(L/\log M)+O(1/\log M)$ and gives
$\pi(T)\ll T/L$. Now $BM/T\to1$, so the average error is at most
$$
 e^{-v}+\frac{T}{BM}\left(\mathbb P(u_*\le g_I\le u_*+v)
                  +O((u_*+1)/L)\right).
$$
Take $v=W$. For each fixed $\delta>0$ with $\delta\le1$ the gap band
lies for all large $T$ in the band with the same lower endpoint
and width $\delta(W^2+u_*)$. The
[gap-scale estimate](gap-scale.md) bounds its upper limiting probability
by $O(\delta)$. Let $\delta$ decrease to zero to prove (7). The ignored
final block has fewer than $M=o(T)$ rows, proving the last assertion.

## Completion matrix

[Independent review](reviews/skeptic-larger-gap-repetitions-2026-12-26.md)

| Obligation | Status | Evidence |
|---|---|---|
| Deterministic scale under normalization | PROVEN, pen and paper | [Gap escape](gap-escape.md) and diagonal choice after Theorem 1 |
| Fourier bound and divisor moments | PROVEN, pen and paper | [Repeat mixing, §§1–3](repeat-mixing.md) |
| Simultaneous shifts at the larger scale | PROVEN, pen and paper | §1, using (4)–(5) |
| Upper sieve for labels below the collision threshold | PROVEN, pen and paper | (6), [per-label sieve](exact-marginals.md#1-relation-to-actual-intervals) |
| Removing boundary rows and within-column collisions | PROVEN, pen and paper | §2, [repeat mixing, (10)–(11)](repeat-mixing.md#4-distinct-labels-in-the-array) |
| Expected cross-column collisions and the improved cutoff | PROVEN, pen and paper | §2 |
| Quotient resampling | PROVEN, pen and paper | §3, [repeat mixing, (12)](repeat-mixing.md#5-resampling-on-the-multiples-of-one-label) |
| Gap under successive quotient selections | PROVEN, pen and paper | Proposition 3 |
| Contiguous-window comparison | PROVEN, pen and paper | Proposition 4 and [gap-scale Theorem 1](gap-scale.md) |
| Lean formalization of these consequences | Open | The arithmetic and Fourier estimates used here require formalization |
| Unrestricted linear bound | CONJECTURED | Open |
