# Ternary signed sums for Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The uniform lower bound remains **CONJECTURED**. This note proves a probabilistic input to the analysis of exceptional positions. We need many ternary signed sums in a short interval, with some prescribed negative signs and two large terms of opposite signs. The [logarithmic atom argument](logarithmic-atom.md#2-signed-sums-and-their-local-second-moments) studies local second moments of ternary sums. Here the required estimate comes from comparing two sign samples at their first difference.

## 1. Ranges of marks

Let $T$ tend to infinity through integers. Put $L=\log T$, $W=\log L$, $A=W^2$. A mark has size $x\ge1$. Use either of the following laws, restricted to the shells needed below.

* At $x(p)=(\log p)/A$ include a mark independently at each prime $p$ with probability $1/p$ or $1/(p+1)$.
* Use a Poisson point process of intensity $dx/x$. Thus the counts in disjoint intervals are independent Poisson variables of the corresponding masses, and conditional on the counts the points in each interval are independent samples from its normalized intensity.

Shell $k$ is $[e^k,e^{k+1})$ for an integer $k\ge0$. In a signed sum use either $z(x)=x$ or the left endpoint $z(x)$ of the bin containing $x$, for bins of width $2^{-\lceil100k\rceil}$ from the left of shell $k$, shortening the final bin as necessary. The shell index always refers to $x$.

Let $j\to\infty$, $j\le W$, and set $Y=e^j$. In the upper case take $B\ge1$ with $j=\log((L/A)/B)$. Fix the starting shell $m$, the allowed range of integers $r$ and the tolerance $D$ by one of the following rules.

| Case | $m$ | Range of $r$ | $D$ |
| --- | --- | --- | --- |
| Early, $Y=L^{0.02}$ | $\lceil0.02j\rceil$ | $0.97j\le r\le0.99j$ | Any fixed positive constant |
| Late | $\lceil(1+4\eta)j\rceil$ | $(1+0.95\kappa)j\le r\le(1+0.99\kappa)j$ | $Y^{1-\xi}$ |
| Upper | $\lceil\log B+0.01j\rceil$ | $\log B+0.86j\le r\le\log B+0.88j$ | $B/10$ |

In the late case take fixed $0<\kappa<1$, $0<\eta\le\kappa/1000$ and $0<\xi\le\kappa/100$. In the early case one may prescribe test marks in $[Y^{0.005},Y^{0.01})$, all with sign $-1$. Choose at most $j$ of them, by any fixed rule using only the shells below $m$. In particular one may take all marks in singleton shells contained in this test range. There are no tests in the late or upper cases.

Start at the least allowed integer $r$ and take successive trials spaced by $\lceil\log j\rceil$ within its allowed range. At a trial put
$$
 V=e^r,\qquad b=r+\lfloor0.03\log j\rfloor,\qquad P=e^b.
$$
Use all $n_r$ marks of shells $m,\ldots,r-1$ as random sign slots. Require exactly two marks in shell $b$ and use these as pivots with opposite signs. The pivot shell lies below $Y$ in the early case and below $Y^{1+\kappa}$ in the late case for large $j$. All signs outside the slots, tests and pivots are zero. Both pivot orientations are allowed.

**Theorem 1 (PROVEN, pen and paper).** With failure probability $O(j^{-a})$ for some absolute $a>0$, at least one trial has the required two pivots and satisfies
$$
 3^{-n_r}\sum_v \mathbf 1_{\{|\sum_x v_x z(x)|\le D\}}
 \ \ge\ \frac{D}{P j^2}. \tag{1}
$$
The outer sum ranges over the two pivot orientations and all vectors of signs $-1,0,1$ on the random slots, with the tests fixed. The implied constant may depend on the fixed parameters. The failure estimate is uniform over the prescribed test rules. It also holds conditional on the data below shell $m$.

In the upper case all nonzero signs lie in $[B\exp(0.01j),B\exp(0.9j)]$, since $b+1<\log B+0.9j$ for large $j$. Thus both signs occur and the absolute signed sum can be made at most $B/10$.

On any mesh of $j$ values beginning at $j_{\min}$ and increasing at least by a fixed factor greater than one, the failure probabilities sum to $O(j_{\min}^{-a})$ by a geometric sum. This applies to the late case starting at $\lceil\sqrt W\rceil$ with ratio at least $1+\eta/100$, and to the upper case with $B=(L/A)e^{-j}$ decreasing as $j$ increases. No independence across the mesh is needed.

## 2. Estimates within a shell

For the prime laws, first replace the independent indicators in shells $k\ge m$ by independent Poisson counts of means $1/p$. For one prime the total variation error is $O(p^{-2})$, by the probabilities of zero, one and at least two in the Poisson law. Coupling one coordinate at a time costs at most
$$
 O\left(\sum_{p\ge e^A}p^{-2}\right)=O(e^{-A}).
$$
This error is smaller than every fixed negative power of $j$. The counts in different shells are independent, and the marks conditional on a shell count may be sampled independently with weights proportional to $1/p$ inside the shell. Indeed conditioning independent Poisson variables on their sum gives the multinomial probabilities by cancellation of the exponential factors. Repetitions in this intermediate law are counted with multiplicity.

Let $\mu$ be the resulting intensity, or $dx/x$ in the continuous case. For $1\le u<v$, we have
$$
 \mu([u,v))=\log(v/u)+O(1/(Au)). \tag{2}
$$
For the prime intensity this follows by partial summation of the first bound in [Lemma 6.1 on prime sums](logarithmic-atom.md#6-from-exponent-lists-to-windows) against $1/\log p$ from $e^{Au}$ to $e^{Av}$. The boundary errors and the integral of the bounded remainder against $dt/(t\log^2 t)$ are $O(1/(Au))$. This also covers primes at the endpoints.

Thus shell $k$ has mean $1+O(e^{-k}/A)$. Within it, a single sampled mark satisfies the following bounds, uniformly for $k\ge m$.

1. For any interval of length at most $4D$, the probability that $z(x)$ lies in it is $O(D/e^k)$.
2. For any interval of length $D$ contained in the shell the probability is $\gg D/e^k$.

Indeed (2) bounds the mass of an interval of length $d$ in the shell between $d/e^{k+1}-O(e^{-k}/A)$ and $d/e^k+O(e^{-k}/A)$. Enlarging or shrinking at both ends by at most $2^{-\lceil100k\rceil}$ handles the rounding. These errors are absorbed since $D$ is bounded below by a positive constant. If the interval in the first bound extends outside the shell, intersect with the shell after enlarging it.

## 3. Two independent ternary samples

Throughout §§3–4 work in the Poisson laws of §2 and condition on the data below $m$. Fix one trial. For its random slots take independent uniform signs in $\{-1,0,1\}$, and let $S$ be their signed sum of $z(x)$ minus the sum of the test sizes $z(x)$. Given the marks, write $S'$ for a second independent sign sample with the same fixed tests. Define the conditional probability
$$
 C_r=\Pr_{\mathrm{signs}}(|S-S'|\le2D).
$$
Call a trial ready when the following two bounds hold before its pivot shell is sampled.
$$
 \sum_{m\le k<r}e^{k+1}N_k\le j^{0.01} V,\qquad
 C_r\le j^{0.10} D/V, \tag{3}
$$
where $N_k$ is the number of marks in shell $k$.

**Lemma 2 (PROVEN, pen and paper).** The probability a fixed trial is not ready is $O(j^{-1/10000})$.

*Proof.* The expectation of the first sum in (3) is $O(V)$ by (2), so Markov's inequality gives failure probability $O(j^{-0.01})$ for that bound.

For $0\le l\le r-m$ write $B_l$ for the number of marks in the highest $l$ random shells, from $r-l$ through $r-1$. With probability $1-O(j^{-0.00015})$ we have simultaneously
$$
 B_l\ge 0.99 l-0.03\log j . \tag{4}
$$
Indeed $B_l$ has Poisson mean $l+O(1)$ by (2). Applying Markov's inequality to $\exp(-tB_l)$ at $t=0.005$ bounds the failure probability for a fixed $l$ by
$$
 \ll j^{-0.03t}\exp\big((0.99t-1+e^{-t})l\big).
$$
The coefficient of $l$ is negative by $e^{-t}\le1-t+t^2/2$, so summing the geometric series proves (4).

Condition now on the individual shell counts satisfying (4). Assign arbitrary sampling indices to the marks in each shell before drawing their independent locations. Reveal two sign vectors. The chance that they agree on the top $l$ shells is $3^{-B_l}$. If the highest shell with any difference is $r-l-1$, select the first differing sampling index there. Its choice uses no locations. Conditional on every other location, the event $|S-S'|\le2D$ places the selected $z(x)$ in an interval of length at most $4D$ because its coefficient has absolute value one or two. The first estimate in §2 bounds this probability by $O(D e^{l+1}/V)$. The two vectors may also agree everywhere. Consequently the expectation over locations satisfies
$$
 \mathbb E(C_r\mid (N_k)_{m\le k<r})
 \le 3^{-B_{r-m}}
    +O\left(\frac{D}{V}\sum_{0\le l<r-m} e^{l+1}3^{-B_l}\right).
$$
By (4) the sum is $O(j^{0.03\log 3})$ since $\beta=0.99\log3>1$. For the first term we need
$$
 \beta(r-m)\ge\log(V/D). \tag{5}
$$
In the early case the left side minus the right side is at least
$(0.97(\beta-1)-0.02\beta)j+O(1)$, which tends to infinity. In the late case it is at least
$$
 \big(0.95\kappa(\beta-1)-4\eta\beta-\xi\big)j-O(1),
$$
which tends to infinity by the parameter bounds and $1.08<\beta<1.1$. In the upper case $\log B$ cancels between the sides of (5), leaving a difference of at least $(0.86(\beta-1)-0.01\beta)j-O(1)$. This proves (5) in every case and pays for complete agreement of the two vectors. The conditional expectation is therefore $O(j^{0.033}D/V)$. Another application of Markov's inequality gives failure probability $O(j^{-0.067})$ for the second bound in (3) conditional on (4). Together with the two earlier failure estimates this proves the lemma. $\square$

## 4. Two pivots in a fresh shell

**Lemma 3 (PROVEN, pen and paper).** Conditional on all shells below the pivot shell $b$ of a ready trial, the probability of (1) with exactly two pivots is $\gg j^{-0.13}$.

*Proof.* Shell $b$ has mean $1+o(1)$ and is independent of the earlier data, so there are exactly two pivots with probability bounded below by a positive constant. Conditional on this count take their independently sampled sizes $x_1,x_2$. For one orientation put
$$
 F=\Pr_{\mathrm{signs}}\big(|S+z(x_1)-z(x_2)|\le D\big).
$$
The sum in (1), normalized by $3^{-n_r}$, is at least $F$ regardless of how the pivots are ordered in a list.

For every sign vector, (3) bounds $|S|$ by $j^{0.01}V+jY^{0.01}$ in the early case and by $j^{0.01}V$ in the late and upper cases. This is $o(P)$ since $P/V\asymp j^{0.03}$. We also have $D=o(P)$. Restrict $x_1$ to $[1.5P,2P]$, an event of probability bounded below by (2). Then an interval of length $D$ centered at $z(x_1)+S$ lies within the pivot shell. By §2, the conditional probability for $z(x_2)$ to belong to that interval is $\gg D/P$. Averaging over the signs gives
$$
 \mathbb E_{\mathrm{pivots}}F\gg D/P.
$$
For two independent sign samples with the same pivots, simultaneous acceptance requires $|S-S'|\le2D$. Even in this event, for fixed $x_1,S,S'$ the probability over $x_2$ of acceptance is $O(D/P)$. Hence
$$
 \mathbb E_{\mathrm{pivots}}F^2
 \ll (D/P) C_r
 \le j^{0.10}\frac{D^2}{PV}
 \ll j^{0.13}\left(\frac{D}{P}\right)^2 .
$$
By Cauchy–Schwarz the probability that $F\ge\frac12\mathbb E_{\mathrm{pivots}}F$ is at least $(\mathbb E_{\mathrm{pivots}}F)^2/(4\mathbb E_{\mathrm{pivots}}F^2)$. This is $\gg j^{-0.13}$, and half the mean exceeds $D/(Pj^2)$ for large $j$. Including the probability of exactly two pivots proves the lemma. $\square$

## 5. Repeated trials

*Proof of Theorem 1.* There are $n\asymp j/\log j$ trials, with constants allowed to depend on $\kappa$. Their lower data overlap. We use the order of exposure of the shells to account for this dependence. Each pivot shell ends before the next trial's random slots end, because the separation $\lceil\log j\rceil$ exceeds $\lfloor0.03\log j\rfloor$. Thus all preceding successes and the current readiness are known just before revealing the current pivot shell.

By Lemma 2 and Markov's inequality the probability that fewer than $n/2$ trials are ready is $O(j^{-1/10000})$. Let $p_0=c_1 j^{-0.13}$ be a lower bound from Lemma 3 with $0<c_1<1$. After $l$ trials let $R_l$ be the number of ready trials so far, and let $Z_l$ be the indicator that none of those $l$ trials has succeeded. Conditional on all shells below the next pivot shell, if that trial is ready, its conditional failure probability is at most $1-p_0$. If it is not ready, use the bound one. Thus
$$
 \mathbb E[Z_{l+1} e^{p_0 R_{l+1}}]\le\mathbb E[Z_l e^{p_0 R_l}]
$$
since $(1-p_0)e^{p_0}\le1$. Iterating from $Z_0=1,R_0=0$ gives
$$
 \Pr(Z_n=1,\ R_n\ge n/2)\le e^{-p_0 n/2}.
$$
This is smaller than $j^{-1/10000}$ for large $j$. Adding the readiness error and the coupling error of §2 proves (1) with $a=1/10000$. In fact the same proof gives a lower bound $c_2D/P$ in (1) for a fixed $c_2>0$ by the half-mean estimate in Lemma 3, and failure $O(j^{-0.00015})$ by keeping the exponent in (4) throughout. $\square$

## 6. Completion matrix

The paper results received a [separate review](reviews/skeptic-gap-escape-signs-2026-12-26.md).

| Obligation | Statement | Label | Status | Evidence |
| --- | --- | --- | --- | --- |
| P1 | Prime sum estimate used in (2) | PROVEN (paper) | ✅ done | [Lemma 6.1](logarithmic-atom.md#6-from-exponent-lists-to-windows) |
| P2 | Poisson comparison and bin probabilities | PROVEN (paper) | ✅ done | §2 |
| P3 | Two-sample probability, including complete agreement | PROVEN (paper) | ✅ done | Lemma 2 and (5) |
| P4 | Probability and normalized mass from two pivots | PROVEN (paper) | ✅ done | Lemma 3 |
| P5 | Failure estimate across trials and mesh summability | PROVEN (paper) | ✅ done | Theorem 1 and §5 |
| L1 | Formal proofs of P1–P5 | CONJECTURED | ⬜ open | No Lean formalization claimed |

The result concerns the independent mark laws above. Its use for exceptional positions also requires a separate comparison between these laws and the arithmetic incidence measure.
