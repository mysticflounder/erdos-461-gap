# Products of primes near the interval length in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement and notes](https://www.erdosproblems.com/461) · [Independent review](reviews/skeptic-near-products-2026-12-26.md)

The linear bound remains **CONJECTURED**. We give an elementary lower bound with a power of a logarithm in the denominator. The notes report the stronger Erdős–Graham bound $f(n,T)\gg T/\log T$. We do not use that report as an input.

**Theorem 1 (PROVEN, pen and paper).** For all integers $n\ge 0$ and $T\ge 2$,
$$
 f(n,T)\gg\frac{T}{(\log T)^{12}}
 \tag{1}
$$
with an absolute implied constant.

Let $m$ be uniform on the integers in $[n+1,n+T]$. Write
$$
 L=\log T,\qquad X=s_T(m),\qquad F=f(n,T)/T,\qquad
 G=\{X>T\},\qquad \langle V\rangle=\mathbb E[\mathbf 1_G V].
$$
Thus $\langle V\rangle$ is an unnormalized integral. Call a label $X>T$ a giant. A label divides every difference between its positions, so each giant occurs once and $\mathbb P(G)\le F$.

The [giant dichotomy](giant-dichotomy.md) uses divisor counts within constant factors of $T/d$. We will use the additive error of at most one in these counts. We form products of primes near $T^{1/2}/L$. Multiplying two such products gives a divisor near $T/L^2$, for which the relative counting error is $O(L^{-2})$. If $F$ is small enough, almost all of these hits occur on $G$. We compare the prime counts on $G$ while moving between consecutive prime ranges. The sum of the changes has a bounded second moment because almost all pairs of ranges use disjoint primes.

## 1. Prime ranges and products

It suffices to treat large $T$, since $f(n,T)\ge1$. Assume
$$
 F\le a L^{-12},\qquad 0<a\le1 ,
 \tag{2}
$$
where $a$ is an absolute constant to be chosen small. All implicit constants below are independent of $a$.

Put
$$
 S=\frac{L-2\log L}{6},\qquad N=\lfloor S\rfloor,\qquad
 h=S/N,\qquad x_j=S+jh\quad(0\le j\le N).
$$
For large $T$ we have $1\le h\le 2$ and $N\asymp L$. For a sufficiently large fixed $D$ let
$$
 \mathcal P_j=\{p\text{ prime}:x_j-D<\log p\le x_j\},
 \qquad
 \mu_j=\sum_{p\in\mathcal P_j}\frac1p .
$$
Then $\mu_j\asymp L^{-1}$ uniformly. Indeed [the elementary prime estimate (4)](giant-dichotomy.md#1-divisors-built-from-successive-prime-ranges) gives $\sum_{p\in\mathcal P_j}(\log p)/p=D+O(1)$, and all the logarithms are comparable to $L$. The prime sets may overlap. Each intersects only $O(1)$ others because $h\ge1$ and $D$ is fixed.

Define
$$
 H_j=\sum_{p\in\mathcal P_j}\mathbf 1_{\{p\mid m\}},\qquad
 Y_j=H_j/\mu_j,\qquad Z_*=Y_0^3 .
$$
The other products we compare are
$$
 Z_j=Y_jY_{N-j}\quad (0\le j\le N),\qquad
 Z'_j=Y_{j+1}Y_{N-j}\quad (0\le j<N).
 \tag{3}
$$
The sum of the right endpoints $x_i$ in each of $Z_*, Z_j, Z'_j$, counting factors with multiplicity, is $3S$ or $3S+h$.

## 2. Contributions from distinct primes

For any two products $U,V$ in the preceding list, expand $UV$ into ordered choices of primes. Write $(UV)_{\mathrm{dist}}$ for the terms in which all chosen primes are distinct, retaining the denominators $\mu_i$ in the expansion. We claim uniformly that
$$
 \left\langle (UV)_{\mathrm{dist}}\right\rangle=1+O(L^{-2}).
 \tag{4}
$$
There are $k$ factors $Y_i$ with $4\le k\le6$. For the distinct terms the product $d$ of the chosen primes satisfies
$$
 e^{-6D}\frac{T}{L^2}\le d\le e^4\frac{T}{L^2}
 \tag{5}
$$
since $e^{6S}=T/L^2$. Thus $\mathbb P(d\mid m)=1/d+O(1/T)=(1+O(L^{-2}))/d$. The normalized sum of reciprocal products over all choices, allowing repetition, is one. To bound the fraction lost by requiring distinctness, choose independently from each prime set with probabilities $1/(p\mu_i)$. The largest atom is $O(L e^{-S+D})$, so a union bound over pairs of slots gives a loss $o(L^{-2})$. This proves (4) before restricting the average to $G$.

For the restriction, fix an ordinary label $y\le T$. Every hit $d\mid m$ on $X=y$ has $d\mid y$, since all selected primes are below $T$. By (5) the quotient $y/d$ is an integer at most $e^{6D} L^2 y/T$. Each $d$ gives at most $k!$ ordered choices of its prime factors. The label occurs at most $\lceil T/y\rceil\le 2T/y$ times, so it accounts for $O(L^2)$ ordered hits in total. The normalizing denominators cost $O(L^k)$. Summing over ordinary labels and dividing by $T$ bounds their contribution by $O(FL^8)=O(L^{-4})$. This proves (4). In particular $\langle UV\rangle\ge 1-O(L^{-2})$ by nonnegativity.

## 3. Contributions from repeated primes

Set
$$
 \eta=L^{-2}+a^{1/6}L^{-1}.
$$
For every product $U$ in (3) and for $Z_*$ we will show
$$
 \langle U^2\rangle\le 1+O(\eta).
 \tag{6}
$$
First take $r=3$ with any index $i$, or $r=6$ with $i=0$. In both cases $rx_i\le6S$. The distinct terms in $Y_i^r$ have unrestricted expectation at most $1+O(L^{-2})$ since the product of the primes is at most $T/L^2$. Choosing one equal pair of slots bounds all remaining terms in $H_i^r$ by $\binom r2 H_i^{r-1}$. Write $M=\langle Y_i^r\rangle$. Hölder's inequality on $G$ gives
$$
 M\le 1+O(L^{-2})+\binom r2\mu_i^{-1} M^{1-1/r} F^{1/r}.
 \tag{7}
$$
Here $\mu_i^{-1}F^{1/r}\ll L F^{1/6}\le a^{1/6}/L$. If $M\ge1$, division by $M^{1-1/r}$ gives $M^{1/r}\le 1+O(\eta)$, hence $M\le 1+O(\eta)$. The same upper bound holds when $M<1$. This proves (6) for $Z_*$ and supplies the third moments used next.

For $U=Y_iY_j$ from (3), put $M=\langle U^2\rangle$. The terms with repetitions in $H_i^2 H_j^2$ total at most
$$
 6\big(H_i^2 H_j+ H_i H_j^2\big).
$$
In fact fixing an equal pair within one prime set leaves three choices of slots. For a pair crossing the two sets the common prime has at most $\min(H_i,H_j)$ choices and the other two slots at most $H_iH_j$ choices. These bounds hold even when $i=j$. Hölder's inequality with weights $1/2,1/3,1/6$ yields
$$
 \langle H_i^2 H_j\rangle
 \le \langle H_i^2 H_j^2\rangle^{1/2}
       \langle H_i^3\rangle^{1/3} F^{1/6}
 \ll M^{1/2}\mu_i^2\mu_j F^{1/6}
 \tag{8}
$$
by (7). Interchanging $i,j$ gives the bound $O(M^{1/2}\mu_i\mu_j^2 F^{1/6})$ for $\langle H_i H_j^2\rangle$. Divide by $\mu_i^2\mu_j^2$ and use (4) for the distinct terms to obtain
$$
 M\le 1+O(L^{-2})+O(M^{1/2}L F^{1/6}).
$$
Division by $M^{1/2}$ when $M\ge1$ proves (6) for these products too.

## 4. Summing over the prime ranges

By (4), (6) and Cauchy–Schwarz, all the products satisfy
$$
 \langle UV\rangle=1+O(\eta),\qquad
 \langle(U-Z_*)^2\rangle\ll\eta .
 \tag{9}
$$
For the signed sum we have a stronger estimate than adding the individual norms. Put
$$
 Q=\sum_{j=0}^{N-1}(Z'_j-Z_j).
$$
We claim
$$
 \langle Q^2\rangle\ll1 .
 \tag{10}
$$
In the expansion into pairs of signed summands the constant contributions $1$ in (9) cancel because the signs sum to zero. Only $O(N)$ ordered pairs have any intersection between two of the four prime sets involved. Indeed, an intersection within one product requires $|2j-N|\le D+1$, leaving $O(1)$ choices for that product. For a cross intersection, after fixing the first product, the second has an index within $D$ of one of the two indices of the first. Each index occurs in only $O(1)$ summands in (3). For these $O(N)$ pairs the error in (9) suffices. For all other pairs no prime can repeat, and (4) gives error $O(L^{-2})$. Thus $\langle Q^2\rangle\ll N\eta+N^2L^{-2}\ll1$.

## 5. A contradiction at a single position

Use the probability measure on positions with density $\mathbf 1_G Z_*^2/\langle Z_*^2\rangle$ relative to the original uniform law. The denominator is at least $1-O(L^{-2})$ by (4). On its support $Z_*>0$. For each product in (3) write $u(U)=U/Z_*-1$, and put
$$
 R=\sum_{j=0}^{N} u(Z_j)^2+\sum_{j=0}^{N-1}u(Z'_j)^2 .
$$
Under the new measure the means of $R$ and $(Q/Z_*)^2$ are bounded respectively by
$$
 O(N\eta)=O(L^{-1}+a^{1/6})\quad\text{and}\quad O(1)
$$
by (9) and (10). In cancellation of the weight $Z_*^2$, excluding positions where $Z_*=0$ only decreases the resulting sums of squares. Choose $a>0$ sufficiently small, then $T$ sufficiently large, so that the first mean is less than $1/16$. Markov's inequality gives a position with both $R\le 1/4$ and $|Q/Z_*|\le C$ for an absolute $C$. Indeed the two discarded probabilities are each at most $1/4$ for a large enough $C$.

At this position all the $Y_i$ are positive, since every $Z_j/Z_*$ lies in $[1/2,3/2]$. Using $|\log(1+t)-t|\le 2t^2$ for $|t|\le 1/2$ in (3) gives
$$
 \begin{aligned}
 \log(Y_N/Y_0)
 &=\sum_{j=0}^{N-1}\big(\log(Z'_j/Z_*)-\log(Z_j/Z_*)\big)\\
 &= Q/Z_*+O(R)=O(1).
 \end{aligned}
$$
On the other hand $Z_0/Z_*=Y_N/Y_0^2\ge 1/2$, so $Y_N/Y_0\ge Y_0/2$. The positive integer $H_0$ is at least one, giving $Y_0\ge 1/\mu_0\gg L$. This contradicts the bounded logarithm for large $T$. Thus (2) fails for the chosen $a$ at every sufficiently large $T$, uniformly in $n$. Reducing the constant to cover bounded $T$ gives (1).

## Completion matrix

| Obligation | Label | Status | Evidence |
| --- | --- | --- | --- |
| P1. Prime estimates for fixed logarithmic widths | PROVEN | Done, pen and paper | [G1 in the giant dichotomy](giant-dichotomy.md#completion-matrix) and its [audit](reviews/skeptic-giant-dichotomy-2026-12-26.md) |
| P2. The ranges, normalizations and product sizes | PROVEN | Done, pen and paper | §§1–2, (3) and (5) |
| P3. Distinct-prime terms, including ordinary labels with multiplicities | PROVEN | Done, pen and paper | §2, (4) |
| P4. Repeated-prime terms, including overlapping ranges | PROVEN | Done, pen and paper | §3, (6)–(8) |
| P5. Comparisons and the signed second moment | PROVEN | Done, pen and paper | §4, (9)–(10) |
| P6. Change of measure, existence of a position and conclusion of Theorem 1 | PROVEN | Done, pen and paper | §5 |

## Scope

The estimate in (7) for $r=6$ incurs a factor of order $L F^{1/6}$. The sum over order $L$ prime ranges in §5 costs another factor of $L$. A sharper treatment of repetitions would be needed to reduce this loss in the present argument. The comparison in [All residue classes, Theorem 1](all-residues.md) also limits what can be obtained by applying separate residue count bounds to the score defined there.
