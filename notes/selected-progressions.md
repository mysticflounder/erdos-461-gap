# Polynomial progressions on the full prime range in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The uniform lower bound remains **CONJECTURED**. The [progression criterion](progression-criterion.md) rules out certain descriptions of $-n\bmod p$ for primes up to $\sqrt T$ on any sequence with $f(n,T)/T\to0$. Here we count the positions with large labels separately on the multiples of each prime. This extends the obstruction to primes above $\sqrt T$ on the intervals obtained in the [selection theorem](rough-divisors.md#7-selection-of-shorter-intervals).

Let $T\to\infty$ through integers, with integer starts $n\ge0$. Write $X_i=s_T(n+i)$ and $R_i=\prod_{p<T,\,p\mid n+i}p$. Use natural logarithms. Fix $0<\delta<1/2$, $0<\lambda<\delta/4$ and integers $D\ge1$, $K\ge2$. Set $R=\lfloor T^\lambda\rfloor$. We consider sets of primes
$$
 \mathcal P\subset (T^\delta,T^{1-\delta}]
$$
with representatives $0\le r_p\le T$ of $-n\bmod p$. In each dyadic block $[P,2P)$ suppose the points $(p,r_p)$ lie on at most $P T^{-\lambda+\epsilon}$ sets of the form
$$
 \{(u_0+wk,F(k)/b):1\le k\le R,\quad P\le u_0+wk<2P\},
 \tag{1}
$$
where $k$ is integral, $u_0,w,b$ are integers, $b,w\ge1$, $bw^D\le\sqrt T$, and $F$ is an integer polynomial of degree at most $D$ with coefficients of absolute value at most $T^K$. The parameters in (1) can vary from set to set.

**Theorem 1 (PROVEN, pen and paper).** There are positive $\epsilon,\kappa,c$ depending only on these fixed parameters with the following property. If $f(n,T)/T\to0$, then all primes in $\mathcal P$ apart from a subset of reciprocal sum $o(1)$ satisfy
$$
 \#\{1\le i\le T:p\mid n+i,\ R_i>T^{1+\kappa}\}\ \ge\ cT/p .
 \tag{2}
$$
For a uniform position $i$ in $\{1,\ldots,T\}$ the same constants give
$$
 c\delta\sum_{p\in\mathcal P}\frac1p
 \le \mathbb E\left(1-\frac{\log X_i}{\log T}\right)_+ +o(1).
 \tag{2a}
$$
In particular, if also $\log X_i/\log T\to1$ in probability at a uniform position, then $\sum_{p\in\mathcal P}1/p=o(1)$. The conclusions allow the curve hypothesis of [Corollary 2 of the progression criterion](progression-criterion.md#1-lines-and-curves) on this enlarged range, using the constants for $D=1$.

## Counting on one progression of multiples

*Proof.* We give the changes to [§§3–6 of the progression criterion](progression-criterion.md#3-parameters-and-reduction). Take its parameters
$$
 J=\max(D,\lceil4/\lambda\rceil),\quad
 \rho=\frac{\lambda}{30J2^J},\quad
 \gamma=\frac{\rho}{1000},\quad
 a=\gamma^2,\quad a'=a+a^2,\quad
 \epsilon=\gamma/10,\quad\kappa=\gamma/2.
$$
Partition $[\delta,1-\delta]$ into finitely many intervals of length at most $\gamma/10$, assigning each shared endpoint once. Fix one interval $[x,x']$. Use the primes in $\mathcal P$ of exponent $\log p/\log T$ assigned to this interval. For each such prime select one covering set in (1). Put
$$
 h=\lfloor(1-x-\gamma)/a\rfloor,\quad
 \mathcal B_0=\{q:T^a<q\le T^{a'}\},\quad
 \mathcal B_1=\{z:T^{2\gamma}<z\le T^{3\gamma}\},
$$
where $q,z$ are primes.
Let $\mathcal E$ consist of products of $h$ different primes of $\mathcal B_0$. Here $h\ge1$ and the three sets of primes are disjoint. The prime reciprocal sum in [Lemma 6.1 of the logarithmic atom note](logarithmic-atom.md#6-from-exponent-lists-to-windows) gives
$$
 \sum_{e\in\mathcal E}\frac1e\ \longrightarrow\
 B_x=\frac{(\log(a'/a))^h}{h!}>0
$$
by expanding the power and bounding the repeated factors by $O_h(\sum_{q>T^a}q^{-2})$. For these $p,e$ we have
$$
 T^{1-1.1\gamma}\le pe\le T^{1-0.8\gamma},
 \qquad x'+(h+1)a'<1,\qquad
 T^{\delta/2}\le e<T.
 \tag{3}
$$
Indeed $1-x-\gamma-a<ha\le1-x-\gamma$ and $ha^2\le a$. Thus $x'+(h+1)a'\le1-0.9\gamma+a+a'<1$, and $ha>\delta/2$.

Let $c_l$ be the coefficients of $F$ in the assigned set, with zeros used where needed. Use the admissibility condition
$$
 (e,bwA)=1,\qquad A=bw^Dn+\sum_{l=0}^D c_l(-u_0)^l w^{D-l}.
$$
By [§4, Nondegenerate pairs](progression-criterion.md#nondegenerate-pairs), the discarded $e$ have reciprocal sum $o(1)$ uniformly in the assigned set. To recall the justification, the terms apart from $bw^Dn$ are polynomially bounded for a nonempty set. A positive reciprocal mass of primes $q$ dividing $A$ and coprime to $bw$ would contradict $f/T\to0$ by the [agreement theorem of López](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex) after reducing the coefficients. The primes dividing $bw$ cost $o(1)$ and the remaining slots have bounded total weight. This step uses $bw^D\le\sqrt T$, with no size restriction on $p$ beyond (3) and the stated range.

For each admissible $e$ the distribution estimate [(5) of the progression criterion](progression-criterion.md#5-distribution-of-a-residue-on-one-progression) still holds. In that proof $e\ge T^{0.49}$ allows one to fill a factor with size between $T^{\lambda/3}$ and $T^{\lambda/2}$ and to bound the zero-frequency error. Here $e\ge T^{\delta/2}$ suffices for both, since $\delta>4\lambda$ and the prime slots have exponents at most $a'<\lambda/6$. The remaining factors still fit in $J$ blocks of size at most $T^{\lambda/2}$ by $e<T$. The zero-frequency contribution after the $Q\le T^{12\gamma}$ output classes are summed is $O(RQ/e)=O(RT^{-\rho/2})$. The periodic differencing and complete sums there only require these factor bounds, the shifts and the admissibility condition above.

Consequently [the first two moment estimates in §6 of that proof](progression-criterion.md#6-additional-primes-on-the-progression) discard at most $O(RT^{-0.8\gamma})$ parameters $k$ with $(u_0+wk,e)=1$ per set and admissible $e$ in the block, counting failures for either sign. For a surviving assigned pair $(p,e)$ they give $\gg T/(pe)$ different positions $i$ at which $pe\mid n+i$ and some $z\in\mathcal B_1$ divides $n+i$. Indeed the tested length is $M=\lfloor T/(16Pe)\rfloor\asymp T/(pe)$, with $T^{0.8\gamma}\ll M\ll T^{1.1\gamma}$ by (3). For the omitted primes dividing $bu$ in the comparison calculation, the bound $bu\le 2P\sqrt T\le 2T^{3/2}$ still permits only $O_\gamma(1)$ different factors $z>T^{2\gamma}$. The tested indices $M\le j<2M$ therefore have pairwise differences of absolute value below every $z$. The sign is chosen according to $r_p\le T/2$ as there. In particular $R_i\ge pez\ge T^{1+0.9\gamma}$ at the indicated positions.

The reciprocal sum of all discarded pairs is $o(1)$. Indeed the inadmissible pairs cost $o(1)\sum_{p\in\mathcal P}1/p=o(1)$. For each fixed $e$ and block, at most $O(P T^{\epsilon-0.8\gamma})$ assignments are discarded in the moment estimates by the number of sets (1). Multiplying by $1/(Pe)$ and summing over $e$ and $O(\log T)$ blocks gives $o(1)$. Thus apart from primes of reciprocal sum $o(1)$ the surviving $e$ have reciprocal sum at least $B_x/2$ for each assigned $p$.

On the progression $I_p=\{1\le i\le T:p\mid n+i\}$ put $H_0(i)=\#\{q\in\mathcal B_0:q\mid n+i\}$. For each retained $p$ the position count just obtained gives
$$
 \sum_{\substack{i\in I_p\\R_i>T^{1+\kappa}}}\binom{H_0(i)}h\gg T/p .
 \tag{4}
$$
On the other hand
$$
 \sum_{i\in I_p}H_0(i)^{h+1}\ll T/p.
$$
Indeed a tuple of $h+1$ primes in this expansion has product of distinct factors $d$ with $pd<T$ by (3). Its count is at most $2T/(pd)$ and summing $1/d$ costs $O_h(1)$ by grouping the repeated slots and using the bounded reciprocal sum of $\mathcal B_0$. By Hölder's inequality, if the number on the left in (2) is $N_p$, the left side of (4) is $O(N_p^{1/(h+1)}(T/p)^{h/(h+1)})$. This proves (2), taking the minimum of the positive constants over the finitely many exponent intervals.

## Consequence for the selected intervals

At a uniform position let $S=\log R_i/\log T$. Counting prime divisors gives
$$
 \mathbb E S\le\frac1{\log T}\sum_{p<T}(\log p)(1/p+1/T)
 \le1+O(1/\log T).
$$
The [elementary prime sums](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) give this bound. We also need to bound the effect of higher powers on the deficit.
For each $p<T$ the least power $p^j>T$ occurs at most once, so the probability of any such occurrence is $O(1/\log T)$. The remaining powers $p^j\le T$, $j\ge2$ contribute at most $2\sum_{p,j\ge2}(\log p)/p^j=O(1)$ in expectation.

The function $t\mapsto(1-t)_+$ is bounded by one on $[0,\infty)$ and is Lipschitz with constant one. Thus
$$
 \mathbb E(1-S)_+
 \le\mathbb E\left(1-\frac{\log X_i}{\log T}\right)_+ +O(1/\log T).
$$
Each $R_i>T$ divides the difference of any two positions sharing the same label $X_i$, so the proportion of such positions is at most $f(n,T)/T=o(1)$. Therefore
$$
\begin{aligned}
 \frac\delta T\sum_{p\in\mathcal P}
  \#\{i\in I_p:R_i>T^{1+\kappa}\}
 &\le\mathbb E[S\,\mathbf1_{\{S>1+\kappa\}}]\\
 &\le \mathbb E(S-1)_+ +o(1)
 \le \mathbb E(1-S)_+ +o(1).
\end{aligned}
$$
Combining with (2) proves (2a). Under convergence of the normalized logarithms to one in probability, the bounded deficit tends to zero in mean.

The [tangent line argument in Corollary 2](progression-criterion.md#1-lines-and-curves) uses $P>T^\delta/2$, $4\lambda<\delta$, and abscissa steps $w\le R$ with $b=1$. All remain valid. It gives the required cover with $D=1$ and $O(PT^{-\lambda+\epsilon/2})$ sets per block, proving the curve assertion. $\square$

## Coverings extending to the last primes

**Corollary 2 (PROVEN, pen and paper).** Suppose $f(n,T)/T\to0$ and $\log X_i/\log T\to1$ in probability. Allow all primes $T^\delta<p<T$. If the number of sets (1) per block is at most $P T^{-\lambda+o(1)}$ uniformly, the covered primes have reciprocal sum $o(1)$. The same conclusion holds for $T^{o(1)}$ curves per block with vertical errors $T^{o(1)}$ and second derivatives bounded in absolute value by $R^{-4}$.

*Proof.* Fix $0<\eta<\delta$ and choose $0<\lambda'<\min(\lambda,\eta/4)$. Split each set into pieces of length at most $R'=\lfloor T^{\lambda'}\rfloor$, extending the last piece if needed. Reindex each by $k\mapsto k+k_0$, $0\le k_0<R$. The new coefficients have absolute values $O_D(T^K R^D)$ by the binomial formula, within a fixed enlarged height exponent. The condition on $bw^D$ is unchanged. This uses at most $P T^{-\lambda'+o(1)}$ sets per block. For curves the derivative bound remains sufficient since $R'\le R$. Apply Theorem 1 with $\eta,\lambda'$ through $T^{1-\eta}$. The remaining primes cost at most $-\log(1-\eta)+o(1)$ by the prime reciprocal sum, also at the open endpoint $T$ since a single prime there costs $O(1/T)$. Let $\eta$ decrease to zero. $\square$

## Completion matrix

[Independent two-pass review](reviews/skeptic-selected-progressions-2026-12-26.md)

| Obligation | Argument | Status |
| --- | --- | --- |
| Positive weight of auxiliary products | (3) and the prime sums | PROVEN (paper) |
| Distribution on a set of type (1) | Earlier distribution estimate with the revised bound on $e$ | PROVEN (paper) |
| Many positions for individual primes | First two moments, discarded weight and (4) | PROVEN (paper) |
| Deficit bound (2a) and vanishing reciprocal weight | First moment and convergence of the logarithms | PROVEN (paper) |
| Curve version | Tangent line covering | PROVEN (paper) |
| Subpower losses through the last primes | Corollary 2 | PROVEN (paper) |

The unrestricted lower bound remains **CONJECTURED**. The theorem controls the sum over incidences with primes above $\sqrt T$. It leaves open how frequently different primes in that range use the same position on an arbitrary interval.
