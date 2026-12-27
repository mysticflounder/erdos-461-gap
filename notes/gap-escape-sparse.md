# Sparse primes on exceptional positions in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The unrestricted linear lower bound remains **CONJECTURED**. This note treats the exceptional positions in the [argument for a larger logarithmic gap](gap-escape.md). A single position can contribute many divisors near $T$. We bound their number by counting smaller divisors, for which the interval already gives a uniform upper bound.

## 1. Statement and choice of the first scale

Use the hypotheses and incidence family of [Theorem 1 of the transfer estimate](gap-escape-transfer.md), with fixed parameters. Let $T\to\infty$ through integers, $n=n(T)\ge0$ be integral, and $I$ be uniform on $\{1,\ldots,T\}$. Write
$$
 L=\log T,\quad W=\log L,\quad A=W^2,\quad U=L/A,\quad
 x(d)=\log(d)/A,\quad X_i=s_T(n+i),\quad E=\{i:X_i>T\}.
$$
All logarithms are natural. Assume
$$
 f(n,T)/T\longrightarrow0,\qquad \log X_I/L\longrightarrow1
 \quad\text{in probability}. \tag{1}
$$
A mark is a prime $p<T$ with $x(p)\ge1$. In row $i$ it is actual if $p\mid X_i$. An incidence uses a squarefree $h\mid X_i$ supported on marks, with the distinguished primes and restrictions of the transfer estimate. Its mass is $1/T$. The marks of $h$ are red. Actual marks outside $h$ are blue. Throughout the proof
$$
 t(h)=x(h)-U\in K
$$
for a fixed compact interval $K\subset(-\infty,c)$, where $c$ is supplied by transfer. We count each actual prime once regardless of its exponent in $X_i$. The number of permitted designations of a fixed $h$ is bounded since both distinguished primes exceed $T^{a_0}$ for fixed $a_0>0$.

Take $\tau=10^{-6}$, $\delta=10^{-8}$ and $\kappa=\tau/10$. Use $\eta$ and the other parameters of the [crowding estimate](gap-escape-crowding.md#1-setup-and-statement), taking also $\eta<10^{-8}\kappa$. Start the mesh at an integer $j_0\to\infty$ with $j_0\le\lceil\sqrt W\rceil$, take successive $\lceil(1+\eta/100)j\rceil$ and stop before exceeding $(1-\tau)W$. The onset is the first mesh point $j$ at which at least $(1+\delta)j$ actual marks have $x<e^j$. Use the failed tests $F$ of that estimate.

For fixed $a,b>0$ let $B_i(a,b)$ count squarefree divisors of $X_i$ at most $T^{1-b}$, all of whose prime factors exceed $T^a$. We require
$$
 e^{10j_0}\mathbb E[\mathbf1_{\{I\in E\}}B_I(a,b)]\longrightarrow0
 \quad\text{for every fixed }a,b>0. \tag{2}
$$

**Theorem 1 (PROVEN, pen and paper).** Under (1) we can choose $j_0$ satisfying (2). For any such choice the following incidences on $E$ have mass $o(1)$.

1. There is no onset, or the onset exceeds $(1-2\tau)W$.
2. The onset belongs to $(j_0,(1-2\tau)W]$ and the incidence lies outside $F$.

**Proof of the choice of $j_0$.** A repeated value of $X_i$ divides a nonzero difference of positions, so $\Pr(I\in E)\le f(n,T)/T=o(1)$. It suffices to consider $0<a,b<1$. Each candidate divisor $d$ for $B_I(a,b)$ has hit probability $1/d+O(1/T)$ for $T$ large. The same holds for a uniform integer in $[1,T]$. Thus the two expectations differ by $O(T^{-b})$. By [Theorem 1 on exact large prime factors](large-parts.md), the laws of the products of the prime powers above the prime cutoff $T^a$ in $X_I$ and in a uniform integer have total variation distance $o(1)$. Indeed, take the logarithmic cutoff $aL$ and gap threshold $\xi L$, first letting $T$ grow and then $\xi\downarrow0$, using (1).

On $I\notin E$ and on the uniform integer, the count is bounded by $2^{\lceil1/a\rceil}$. Truncating there gives a bounded function of the large prime factors. Consequently the contribution on $I\notin E$ already matches the uniform integer expectation up to $o(1)$. The contribution on $E$ tends to zero. Apply this to $a=b=1/m$ for integers $m\ge2$. By taking $j_0$ to increase sufficiently slowly the first $j_0$ of these expectations can each be made at most $e^{-11j_0}$. Monotonicity gives (2).

## 2. Counting tools

Use the [elementary prime sums (3) and (4)](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap). For $1\le y\le z$ the reciprocal sum on $y\le x(p)\le z$ is at most $\log(z/y)+O(1/(Ay))$. In particular an interval of bounded length in $x\ge y$ costs $O(1/y)$. Also
$$
 \sum_{x(d)\in J}\frac1d\ll 1+H/y \tag{3}
$$
for squarefree $d$ with all prime factors of size $x(p)\ge y\ge1$ and $J$ any interval of length $H\ge1$. Indeed the Euler product up to size $v$ is $O(1+v/y)$. This proves (3) if the top $v$ of $J$ is at most $2H$ or less than $y$. Otherwise insert $2x(d)/v\ge1$, expand $x(d)$ and fix $d/p$. The inner sum of $x(p)/p$ is $O(H)$ by the weighted prime sum. Apply the Euler product to $d/p$.

For every squarefree endpoint $e$ supported on marks with $x(e)\le U$,
$$
 \frac1T\#\{i:e\mid X_i\}\le 1/e+1/T\le 2/e. \tag{4}
$$
The endpoints need satisfy no selection rule. We can discard all original restrictions in upper bounds after accounting for the bounded number of designations.

### Red patterns

Discarding exceptions of mass $o(1)$ on $K$ will be understood. By [assertion 2 of the transfer theorem and its explanation in §5](gap-escape-transfer.md) the mass of exceptional red patterns is bounded by a constant times their probability for independent inclusions $1/(p+1)$, omitting the distinguished primes. For individual primes in reserved batches allow movement in $x$ by $(\log 2)/A$ and total movement $O(1/W)$. We use the exact lower ranges, allow this movement or explicitly discard marks near boundaries.

Put $\xi=\kappa/1000$. For each mesh point $j\le(1-2\tau)W$ put $Y=e^j$. Simultaneously, outside exceptions,
$$
 \#\{p\mid h:x(p)<Y\}\ge(1-\delta)j,\qquad
 Y^{1-\xi/2}\le x(h_{<Y})\le Y^{1+\xi/2}, \tag{5}
$$
where $h_{<Y}$ denotes the product below $Y$. The mean count is $j+o(1)$. Exponential Markov, using $\mathbb E e^{vN}\le\exp((e^v-1)\mathbb E N)$ for a sum $N$ of independent indicators, bounds the lower tail by $O(e^{-c_\delta j})$. One prime in $[Y^{1-\xi/2},Y)$ gives the lower size bound, with missing probability $O(Y^{-\xi/2})$. The mean size sum is $O(Y)$, so Markov gives the same order for failure of the upper bound. These estimates sum to $o(1)$ along the mesh.

If there is no onset up to $j$, (5) leaves at most $2\delta j$ blue marks below $Y$. The lower red product can be recovered from the row by omitting at most this many actual marks there. Thus there are at most
$$
 \sum_{m\le 2\delta j}\binom{\lfloor(1+\delta)j\rfloor}{m}
 \le Y^{0.001} \tag{6}
$$
possibilities for large $j$, by $\binom Nm\le(eN/m)^m$.

Write $j_D$ for the last mesh point at or before $(1-3\tau)W$ and set $D=e^{j_D}$. Then $D\ge U^{1-4\tau}$ for large $T$. On $D\le x<U$ the red count is at most $10\tau W$ outside mass $o(1)$. The mean for the other primes even starting at $D-1$ is at most $4\tau W+O(1)$ and there are only two distinguished primes. Apply exponential Markov again.

For counting, merge the tiny bins of the crowding estimate within each shell into consecutive intervals of length one from the left, with a possibly shorter final interval. Call these cells. This is possible because the tiny widths divide one. Discard pairs of red marks at distance at most two in $e^{j_0}\le x<a_0 U/2$. The expected number of pairs at distance at most four starting at $e^{j_0}-1$ is $O(\sum_{k\ge e^{j_0}-2}k^{-2})=o(1)$ by the reciprocal estimate. This handles the permitted movements in the batches.

## 3. Two counts with opposite signs

We give one estimate to be used twice. Let $Y$ be a mesh cutoff before any onset as in (5). Use either

* $V=Y^{1+\kappa}$, or
* $Y=D$, $V=U$.

In either case $V\le Y^{1.00001}$ eventually. Suppose each incidence being counted has a choice of signs $\pm1$ on a subset of its red marks with $Y\le x<V$, in cells contained in this range. Each sign occurs, the number of signed marks is at most $(\log Y)^2$, and each signed cell contains only one red mark and at least two actual marks. Denote the reciprocal mass of a cell $C$ by $\lambda_C=\sum_{p\in C}1/p$, summing over marks, and the number of actual marks in it by $N_C$.

Orient the signs so that the signed sum $\Delta$ of the sizes is nonnegative. Either $\Delta\le x(h_{<Y})/2$, or, only for $V=U$, we allow a designated unsigned red mark $z$ at $x(z)\ge Y$ outside the signed cells, satisfying
$$
 \Delta\le x(z)/2,\qquad N_{C(z)}\le Y^{0.02}. \tag{7}
$$
Fix one choice of all the data per incidence. We claim that the total mass for this $Y,V$ is
$$
 \ll Y^{-0.4}. \tag{8}
$$

In both counts delete $h_{<Y}$. In the positive count also delete $z$ when designated. Retain the red prime of each positive cell and add one uniformly chosen different actual prime of that cell. Delete the red prime of each negative cell. In the negative count keep $z$ and reverse the signs in these instructions. Every endpoint $e$ is squarefree and divides $X_i$. Choices of added primes are independent. Its size is
$$
 x(e)=U+t(h)-x(h_{<Y})\ \pm\Delta
 -\mathbf1_{\{\text{positive count with }z\}}x(z)
 +O((\log Y)^2),
$$
with the $z$ term interpreted as zero when absent. Thus $x(e)<U$ by (5) and (7). In either case the unsigned part left after removing all added and retained signed pairs has size in an interval of length $O(V(1+\log Y)^2)$ about $U$. This follows by removing at most $2(\log Y)^2$ marks of sizes at most $V$ and using (5).

Weight the source in the positive count by
$$
 M=\prod_{\text{positive } C}\frac{N_C}{\lambda_C}
   \prod_{\text{negative } C}\frac{\lambda_C}{N_C},
$$
and in the negative count by $M^{-1}$. Cauchy–Schwarz bounds the unweighted mass by the geometric mean of the two weighted masses.

To estimate either mass, fix the row and the endpoint. Specify the cells containing pairs and their ordered primes, original first. Each such cell contributes at most
$$
 \frac{N_C}{\lambda_C(N_C-1)}\le 2/\lambda_C
$$
including the probability of the specified choice. Use (6) for the lower red product. Each missing signed cell contributes at most $\lambda_C$ after summing the factor $\lambda_C/N_C$ over its possible original actual primes. We still have the original constraint $t(h)\in K$.

* For the positive count, once these original primes are fixed, the only possible missing factor is the designated $z$. It must be an actual prime on this row. Its size lies in an interval of length $|K|$ by the constraint. Such an interval above $Y$ meets $O_K(1)$ cells, since a shell has at most one short final cell. Thus the extra cost is $O_K(Y^{0.02})$, also allowing no deletion.
* For the negative count no $z$ must be recovered. All unsigned primes above the cutoff were retained. Set aside one missing signed cell, possible because both signs occur. Sum over the other missing cells and their original primes first. Now $t(h)\in K$ puts the last missing prime in an interval of length $|K|$. The sum of the $\lambda_C$ for cells meeting this interval is $O_K(1/Y)$. This is the only size saving used here.

These choices determine $h$, so its bounded number of designations suffices even when a retained $z$ was used. We can overcount by summing over all subsets of missing cells besides a cell set aside. Their total weight is at most $\prod_C(1+\lambda_C)\ll V/Y$. All bounds remaining on a fixed ordered endpoint are uniform in the row.

Use (4) to sum over ordered endpoints. In each pair cell the harmonic weight for the two distinct primes is at most $\lambda_C^2$, so the cost including all choices of pair cells is at most
$\prod_C(1+2\lambda_C)\ll (V/Y)^2$. The unsigned part has harmonic weight $O((V/Y)(1+\log Y)^2)$ by (3) and the interval just obtained. Hence the common factor in both bounds, including (6), is
$$
 \ll Y^{0.001}(V/Y)^4(1+\log Y)^2 .
$$
The other factors are $O_K(Y^{0.02})$ and $O_K(1/Y)$. Their geometric mean gives (8).

## 4. Onset after the first mesh point

Consider part 2 of Theorem 1. For each possible onset $j_*$ take $j$ its predecessor, $Y=e^j$, $V=Y^{1+\kappa}$. The complete shells in
$$
 [Y^{1+4\eta},Y^{1+\kappa}]
$$
are within the [range (3) of the crowding estimate](gap-escape-crowding.md#1-setup-and-statement) for large $j_0$. Indeed $(1+3\eta)j_*<(1+4\eta)j$ and $(1+\kappa)j\le(1-\tau)W$. Their red marks are therefore active outside exceptions. Each such mark has at least two actual primes in its cell. The number of red marks in the range is at most $j^2$ except on a set of mass $o(1)$ summed over the mesh, by exponential Markov with mean $O(j)$.

Apply [Theorem 1 for signed sums, late case](gap-escape-signs.md#1-ranges-of-marks) with $\xi=\kappa/1000$ and the exact sizes. It gives signs in these shells, both signs present, with absolute discrepancy at most $Y^{1-\xi}$. The failure bound $O(j^{-a})$ for some $a>0$ sums to $o(1)$ since the mesh grows geometrically. These marks are below the reserved range and the distinguished primes, so transfer applies directly. By (5), (8) applies with no $z$. Sum (8) over the mesh to prove part 2.

## 5. The upper range when the onset is absent or very late

Consider part 1 of Theorem 1. There has been no onset through $j_D$. Call a red prime $z$ at $x(z)\ge D$ light if $N_{C(z)}\le D^{0.02}$. We first show that outside a mass with arbitrarily small upper limit we can insist on a light prime with
$$
 x(z)\ge \gamma U,\qquad \gamma=e^{-R}, \tag{9}
$$
by choosing $R$ sufficiently large and fixed.

If (9) fails, choose the largest light prime $z$ above the cutoff if present. Set $H=\max(x(z),D^{1-\xi/2})$, taking $H=D^{1-\xi/2}$ when absent. Write $u=\log(U/H)$. Thus $u\ge R$ for large $T$. Use the least point $v$ of the mesh $R(1.001)^k$, $k=0,1,\ldots$, with $v\ge u$, and put $B=Ue^{-v}$. In particular $B\le H$. We have $v\le1.001u<W$ and $B\ge1$.

Apply the [upper case of the signs theorem](gap-escape-signs.md#1-ranges-of-marks) at the mesh points $v$ in the indicated range. Its slots, including the pivots, lie in complete shells within
$$
 [B e^{0.01v},B e^{0.9v}].
$$
The lower endpoint is at least $H e^{0.009u}$. It exceeds $D$ and any chosen $x(z)$. In the case $H=D^{1-\xi/2}$ this uses $u\ge 2\tau W$ for large $T$ and $0.018\tau>\xi/2$. The upper endpoint is at most $Ue^{-0.1R}<a_0U/3$ for $R$ sufficiently large. We need the theorem only at deterministic mesh points whose displayed interval lies between $D$ and $a_0U/3$.

The total failure mass is $O(R^{-a})+o(1)$ for some $a>0$, uniformly in $R$ in the iterated limit. The signs theorem gives a uniform bound for all sufficiently large $v\le W$. Otherwise an unbounded ratio to $v^{-a}$ would give a sequence $v\to\infty$ contradicting that theorem, since probabilities are bounded for $v$ bounded. Sum the bounds over this geometric mesh. For transfer with the reserved batches, discard incidences with a red mark in $[D-2,a_0U/2]$ within $1$ of a shell boundary. The independent probability is $O(1/D)$ by summing the reciprocals of the boundary sizes. Thus the same slots are available after any permitted perturbation. The total movement $O(1/W)$ on retained patterns allows us to replace the discrepancy $B/10$ by $B/5$.

Every signed cell has at least two actual primes, since every red prime above the last light one is in such a cell. The same holds when there is no light prime. Section 2 bounds the total number of marks involved by $10\tau W$. If $z$ was chosen then $H=x(z)$, so (7) holds. If absent, (5) supplies the required lower red sum. Apply (8) once with $Y=D,V=U$, choosing the signs according to the mesh point prescribed by the row and the incidence. This proves the assertion about (9).

## 6. Divisors with the same large prime factors

Fix $R$ and $\gamma$ from §5. For a given error tolerance, choose constants $0<\beta'<\beta<a_0/4$, first $\beta$ and then $\beta'$ sufficiently small. We can require the product
$$
 b(h)=\prod_{\substack{p\mid h\\x(p)>\beta U}}p
$$
to satisfy
$$
 (1-\gamma/20)U\le x(b(h))\le(1-\beta'/2)U \tag{10}
$$
apart from an upper limiting mass below the tolerance. In the independent model the expected sum below $\beta U+1$ is $O(\beta U+1)$ by the weighted prime sum. Markov and bounded $t(h)$ give the first bound with arbitrarily small loss. The absence of a mark in $[2\beta' U,\beta U/2]$ has probability $O(\beta'/\beta)$ by the reciprocal estimate. Its presence gives the other bound. Neither distinguished prime is needed, and the slack allows the batch perturbations.

Use $\beta<\gamma$. Keep only incidences satisfying (9), (10) and the typicality assertions of §2. Require also for each dyadic $s$ with $e^{j_0}\le s\le D^{0.8}$ a red mark of size in $[5s,s^{1.1}]$. These are lower ranges and the independent failure probabilities $O(s^{-0.1})$ sum to $o(1)$.

Consider two remaining divisors $h,h'$ in the same row with the same $b(h)=b(h')$. Write $h=dP$, $h'=dQ$, where $d=(h,h')$. Suppose that for a dyadic $s\ge e^{j_0}$ we have
$$
 s\le\max(x(P),x(Q))<2s .
$$
By (10), $s\le\gamma U/10$ for large $T$, and $|x(P)-x(Q)|\le |K|$. Both are nonempty for large $j_0$.

Each of $P,Q$ has at most $10^{-3}\log s$ prime factors. Indeed the factors of $P$ are blue for $h'$, and conversely. For $2s<D$, take the first mesh cutoff strictly above $2s$, with logarithm at most $2\log s$. Up to that cutoff there are at most $4\delta\log s$ blue marks by (5). If $2s\ge D$ use (5) at $D$ for smaller marks, and for larger ones use the red tail bound $10\tau W$ separately for $h,h'$. Here $\log s\ge \log D-\log 2$. The same argument bounds the number of blue marks for $h$ below $s^{0.8}$ by $10^{-3}\log s$. This last cutoff is below $D$ since $s\le U$. The total number of actual marks there is $O(\log s)$ by absence of onset up to $j_D$.

### Counting a pair by a smaller divisor

If $s\le D^{0.8}$ choose a red prime $z$ in $[5s,s^{1.1}]$ in the size coordinate. Otherwise choose the light $z$ from (9). In both cases $z\mid d$ since $x(z)\ge5s$. Also $x(z)\le s^{1.3}$, using $D\ge U^{1-4\tau}$ in the second case. Put $M=s^{0.8}$. Form an endpoint $e$ as follows.

* Keep all of $P,Q$.
* Above or at $M$, keep all factors of $d$ except $z$.
* Below $M$, include every actual mark outside $dPQ$, and drop the factors of $d$.

This is a squarefree divisor of $X_i$. Compared with $h$ the extra factors have total size at most $2s+O(M\log s)$ and the deleted ones have size between $5s$ and $s^{1.3}+O(M\log s)$. Consequently
$$
 U-3s^{1.3}\le x(e)\le U. \tag{11}
$$
Given the row, $e$ and the two tagged products $P,Q$, we recover $d/z$ exactly. Above or at $M$ its marks are those of $e$ outside $PQ$. Below $M$ they are all actual marks absent from $e$. Thus $t(h)\in K$ puts $x(z)$ in an interval of length $|K|$. In the first case all possible $z$ are among $O(\log s)$ actual marks, using the next mesh cutoff above $s^{1.1}$, which is below or equal to $D$. In the second case the light condition leaves at most $O_K(D^{0.02})$ actual choices across the cells meeting the interval. Either way the total cost of reversing the deletion is $O(s^{0.03})$. Now both $h,h'$ are determined.

By (4) it remains to sum $1/e$ with the indicated tags. For squarefree products of at most $10^{-3}\log s$ marks of sizes up to $2s$ the reciprocal sum is at most
$$
 \sum_{k\le10^{-3}\log s}\frac{(2\log s)^k}{k!}\le s^{0.02} \tag{12}
$$
for large $s$, using $k!\ge(k/e)^k$ with $e$ here denoting the base of natural logarithms. In one of $P,Q$ a prime has size at least $s/\log s$. Choose the other factors of both products first. Their two sums cost at most $s^{0.04}$ by (12). Then $|x(P)-x(Q)|\le |K|$ restricts that last prime to reciprocal cost $O_K((\log s)/s)$. The low factors of the endpoint outside $PQ$ are blue for $h$, costing at most $s^{0.02}$ by (12). For the remaining factors, all above or at $M$, use (3) on the translate of (11) left by these choices. This costs $O(s^{0.5})$. Including reversal, the total pair mass at this scale is
$$
 \ll s^{0.03+0.04+0.02+0.5}\frac{\log s}{s}
 \ll s^{-0.3}.
$$
This sums to $o(1)$ over the dyadic scales. The product sums count tagged decompositions directly, so no estimate on the number of divisors of an individual $e$ is necessary.

### Small differences

Discard the incidences in any counted pair. For each remaining row and fixed $b(h)$ all remaining divisors agree on marks of size at least $2e^{j_0}$, since a larger difference would fall in a counted dyadic interval. Below this threshold there are at most $2j_0$ actual marks by the next mesh point after $j_0$, for large $j_0$. Thus at most $2^{2j_0}$ divisors remain per row and product $b(h)$. By (10) the total mass on $E$ is at most
$$
 \ll 2^{2j_0}\mathbb E[\mathbf1_{\{I\in E\}}B_I(\beta,\beta'/2)]=o(1)
$$
by (2). For each fixed large $R$ the loss allowed in (10) can be arbitrarily small. Taking $R$ to infinity removes the $O(R^{-a})$ loss of §5. This proves part 1 and completes the proof.

## Completion matrix

[Independent two-pass review](reviews/skeptic-gap-escape-sparse-2026-12-26.md)

| Obligation | Label | Status | Evidence |
|---|---|---|---|
| Exact large prime factors | PROVEN (paper) | ✅ done | [Large parts, Theorem 1](large-parts.md) |
| Prime reciprocal and weighted sums | PROVEN (paper) | ✅ done | [Gap dispersion, Lemma 2](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) |
| Signed sums in both ranges | PROVEN (paper) | ✅ done | [Signs, Theorem 1](gap-escape-signs.md) |
| Transfer estimate | PROVEN (paper) | ✅ done | [Transfer, Theorem 1](gap-escape-transfer.md) |
| Red pattern bounds | PROVEN (paper) | ✅ done | [Transfer, Theorem 1](gap-escape-transfer.md) and §2 |
| Active marks after onset | PROVEN (paper) | ✅ done | [Crowding, Proposition 1](gap-escape-crowding.md) |
| Mesh choice and elementary counts | PROVEN (paper) | ✅ done | §§1–2 |
| Two weighted counts | PROVEN (paper) | ✅ done | §3 |
| Exclusion after a later onset | PROVEN (paper) | ✅ done | §4 |
| Upper range and sparse pairs | PROVEN (paper) | ✅ done | §§5–6 |
| Theorem 1 | PROVEN (paper) | ✅ done | §§1–6 |
| Unrestricted linear bound | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |
