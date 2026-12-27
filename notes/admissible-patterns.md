# Simultaneous patterns of repeated labels in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The uniform lower bound remains **CONJECTURED**. We study which prescribed occurrences of individual labels can coexist in the same interval.

Write $L_i=s_T(n+i)$ for $1\le i\le T$, where $T\ge3$ and $n\ge0$ are integers. For $1\le y<T$ define the offset set
$$
  B_y(n,T)=\{(n+i)/y-\lfloor n/y\rfloor:1\le i\le T,\ L_i=y\}.
$$
A finite set of integers is admissible if it misses at least one residue class modulo every prime. Each $B_y(n,T)$ is admissible. For primes $p<T$, the quotients $(n+i)/y$ avoid zero modulo $p$ when $L_i=y$. For $p\ge T$ use $|B_y|<T$, since two consecutive positions cannot have the same label by parity.

Write $X=\log T$ and $K=\log X$. All logarithms are natural. The estimates below are for $T\to\infty$ with $c$ and $\epsilon$ fixed in their respective statements.

**Theorem 1 (PROVEN, pen and paper).** There is an absolute $c>0$ such that the following holds for sufficiently large $T$. Choose any $k$ distinct primes $T^{3/4}\le y_j<T$ with $1\le k\le T^{1/4}$. For each $j$, choose any admissible
$$
 A_j\subseteq\{1,\ldots,\lfloor T/y_j\rfloor\},
     \qquad |A_j|\le c X/K .
$$
Then infinitely many starts $n$ satisfy $B_{y_j}(n,T)=A_j$ for every $j$ at once. This includes empty sets. There can be one more quotient position after the specified range. The corresponding label is excluded there too.

**Theorem 2 (PROVEN, pen and paper).** Fix $\epsilon>0$, set $k=\lfloor T^{1/4}\rfloor$ and $m=\lceil(3/4+\epsilon)X/K\rceil$. For each sufficiently large $T$ choose any $k$ distinct prime labels $y_j\in[T^{3/4},2T^{3/4}]$. Let $Q$ be the product of all primes at most $m$. Choose independently and uniformly $m$-element subsets $A_j$ of the multiples of $Q$ in $\{1,\ldots,\lfloor T/y_j\rfloor\}$. Each set is admissible, but
$$
 \mathbb P\left(\exists n\ge0,\ A_j\subseteq B_{y_j}(n,T)
                       \text{ for all }j\right)
       \le \exp\big(-(\epsilon+o(1))kX\big).
$$
In particular there are admissible families at this larger scale for which even simultaneous inclusion fails. Prime labels as in Theorem 2 exist by the prime number theorem [1, Section 13.7].

For $k=\lfloor T^{1/4}\rfloor$ and $y_j\in[T^{3/4},2T^{3/4}]$ the two statements determine the order of magnitude of the largest cardinality up to which admissibility always suffices. They give no linear lower bound for the number of distinct labels on the unprescribed positions.

[Joint tests](joint-tests.md) study probability laws on starts and a prescribed collection of shifts. Here one start realizes the full patterns for many labels. The proof must keep the residues consistent across different label progressions. We choose the small prime residues in stages and keep separate counts on progressions that later primes can affect.

## 1. The starts and their residues

**Proof of Theorem 1 (PROVEN, pen and paper).** Let $m=\max(1,\max_j |A_j|)$, put $z=X^{20}$ and $H=\max(\lceil z\rceil,km)$. For large $T$, $H\le T^{0.26}$, so $H<y_j$ for every $j$. We first choose $n$ modulo all primes $p\le H$, writing $n_p$ for these residues. Simultaneously we need many choices $s_j$ of $n$ modulo $y_j$, with $0\le s_j<y_j$, for which
$$
       n_p+q y_j-s_j\not\equiv0\pmod p
               \quad(q\in A_j,\ p\le H). \tag{1}
$$
Here $q y_j-s_j$ is the position to be assigned label $y_j$.

Fix $n_p=0$ for $p\le z$. For $p\le 2m$ fix a single permissible residue of $s_j$ for each $j$. This is possible since $A_j$ is admissible and $p\nmid y_j$. Put $W=\prod_{p\le 2m}p$. For a prime $p\le H$ let $\nu_j(p)$ count the distinct residues of $A_j$ modulo $p$. Since $y_j$ is invertible modulo $p$, this is the number of forbidden classes for $s_j$ at that prime for any $n_p$.

We use the elementary bounds
$$
 \sum_{p\le b}\log p\ll b,\qquad
 \sum_{p\le b}\frac1p=\log\log b+c_0+O(1/\log b)
 \qquad(b\ge 2) \tag{2}
$$
as in [Lemma 2 on gap dispersion](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap). We choose the absolute constant $c$ sufficiently small. All implicit constants in the choice of $c$ are independent of $c$.

## 2. Keeping residue classes available for later primes

Partition the primes $z<p\le H$ in increasing order into consecutive blocks. If the first prime of a new block is $P$, end that block as soon as
$$
              \sum_{p\text{ in block}}\frac{2m}p\ge \frac{\log P}{16},
$$
or when the primes are exhausted. Let $U$ be the last prime of that block. As $2m/z=o(1)$ the sum is at most $(\log P)/8$. Consequently for each $j$ the fraction
$$
     \sigma_j=\prod_{p\text{ in block}}(1-\nu_j(p)/p)\ge P^{-1/8}.  \tag{3}
$$
We used $-\log(1-v)\le 2v$ for $0\le v\le1/2$. Moreover,
$$
 \sum_{\text{blocks}}\log U
 \le 2\log H+\sum_{\text{blocks before the last}}\log P
 \le 2\log H+32m\sum_{p\le H}\frac1p<0.56X \tag{4}
$$
for $c$ small enough, by (2). For the first bound, each $U$ except the last is at most the first prime of the next block. The last $U$ and the first prime of the last block each cost at most $\log H$. These assertions include the empty partition. There are $O(X)$ blocks.

At each stage we keep counts on every progression $s\equiv b\bmod D$, where $D$ is a product choosing at most one prime from each block still to be processed. This includes $D=1$. By (4), $D\le T^{0.56}$. When the primes through $u$ have been processed, put
$$
      W_j(D,u)=\frac{y_j}{WD}\prod_{2m<p\le u}(1-\nu_j(p)/p). \tag{5}
$$
At the end of the initial step $u=z$, the count of permissible $s\in[0,y_j)$ on each of these progressions lies between $1/2$ and $2$ times $W_j(D,z)$. Here a permissible $s$ satisfies the fixed residue conditions for $p\le 2m$ and (1) up to the current cutoff.

To prove this with the dependence on $m$ explicit, put $\lambda=m\sum_{2m<p\le z}1/p$. By (2), for $m\ge\sqrt X$ we have $\lambda\le C m$ for an absolute constant $C$, since $\log z/\log(2m)\le40$. For $m<\sqrt X$ we have $\lambda\ll\sqrt X(1+\log\log z)=o(X/K)$. In both cases $\lambda\le C' c X/K$ for sufficiently large $T$, with an absolute $C'$. Also $\log W=O(m)=o(X)$.

Apply inclusion-exclusion through consecutive odd and even orders within two of $100(1+\lambda)$, using the odd truncation as a lower bound and the even as an upper bound. These inequalities follow by evaluating the alternating binomial sum on a point satisfying a specified number of forbidden conditions. In the corresponding independent density calculation the sum of terms of order $r$ before signs is at most $\lambda^r/r!$, by expansion of the $r$th power of the sum of individual forbidden fractions. Each omitted tail is bounded in absolute value by $\sum_{r\ge 100(1+\lambda)-2}\lambda^r/r! \le e^{-2\lambda}/10$. This follows from $r!\ge(r/e)^r$ and summing the resulting geometric majorant. The product in (5) for $u=z$ is at least $e^{-2\lambda}$.

Each term of the counting calculation specifies residue classes at distinct additional primes, as well as the fixed classes modulo $W$ and $D$. By the Chinese remainder theorem its count differs from $y_j$ divided by the combined modulus by at most one. There are at most $zm$ possible single prime and residue pairs. The total error is therefore at most $(2zm)^{103(1+\lambda)}\le T^{0.1}$ on decreasing $c$, since $\log(2zm)=O(K)$. The quantity $W_j(D,z)$ is at least $T^{0.19-o(1)}$. The two truncations prove the asserted count bounds.

## 3. Choosing one block of residues

Suppose all current counts lie between $1/4$ and $4$ times (5) at the previous cutoff $u$. Choose a residue $n_p$ independently and uniformly for every prime in the next block, whose endpoints are $P,U$. Fix $j$ and a progression $s\equiv b\bmod D$ that we must keep after this block. Its previous count $N$ was among those kept, since $D$ uses no prime of this block. Each of the $N$ remaining choices survives with probability $\sigma_j$ from (3), so the new count $N'$ has expectation $\sigma_j N$.

Changing a single $n_p$ affects at most $2m$ residue classes modulo $p$. Each such class in our progression has at most $4W_j(D,u)/p$ remaining choices before this block. Indeed it is a single class modulo $Dp$ by the Chinese remainder theorem. We kept that class precisely because $D$ used no prime of the block containing $p$, and $W_j(Dp,u)=W_j(D,u)/p$. Thus a change in $n_p$ changes $N'$ by at most
$$
                      c_p=8m W_j(D,u)/p. \tag{6}
$$

For a function of independent finite random choices with coordinate change bounds $c_p$, the probability of a deviation at least $t$ from its mean is at most $2\exp(-2t^2/\sum c_p^2)$ when the denominator is positive. For completeness, reveal the choices successively and take the martingale of conditional expectations. Conditional on the past, each increment has mean zero and range in an interval of length at most $c_p$, by averaging over the remaining choices. For any such increment the second derivative of its log moment generating function is a variance under a reweighting on the same interval, at most $c_p^2/4$ by comparison with the midpoint. Its value and first derivative at zero vanish. Integrating twice gives an upper bound $\lambda^2 c_p^2/8$ for that logarithm at real $\lambda$. Iterating conditional expectations and applying Markov's inequality to the two signs with $|\lambda|=4t/\sum c_p^2$ proves the deviation bound.

Apply this to $N'$ with $t=X^{-3}\sigma_j N$. Since $N\ge W_j(D,u)/4$, (3) and (6) give
$$
 \mathbb P\left(|N'-\sigma_j N|\ge X^{-3}\sigma_j N\right)
       \le 2\exp\left(-c_1 \frac{P^{3/4}}{X^6m^2}\right)
       \le 2e^{-X^2}
$$
for large $T$, using $\sum_{p\ge P}p^{-2}\ll 1/P$, $P>z=X^{20}$ and $m\le X$. There are at most $k\sum_{D\le T^{0.56}}D\ll T^{1.37}$ counts to retain. Hence a choice giving the desired accuracy everywhere exists. Fix such a choice and continue.

At any stage the ratios of the counts to (5) have changed from their initial range $[1/2,2]$ by a product of $O(X)$ factors in $[1-X^{-3},1+X^{-3}]$. All ratios stay in $[1/4,4]$, validating the induction. In particular each $j$ has at least
$$
     \frac{y_j}{4W}
          \exp\left(-2m\sum_{2m<p\le H}1/p\right)
            \ge T^{0.70} \tag{7}
$$
permissible choices of $s_j$ after all blocks, by (2), on taking $c$ sufficiently small. If $H$ is not prime, (5) at the last prime processed has the same factors as at $H$.

## 4. Excluding the unwanted occurrences

Choose $s_j$ successively from the permissible choices. At each step let
$$
  V_j=\{q y_j-s_j:q\in A_j\},\qquad
  J_j=\{1\le i\le T:i\equiv -s_j\bmod y_j\}.
$$
All points of $V_j$ lie in $J_j$ by the restrictions on $q$. For $i<j$ in the order of choosing the labels, require $V_j\cap J_i=V_i\cap J_j=\varnothing$. Each point of $V_i$ rules out one residue of $s_j$ modulo $y_j$. For each $q\in A_j$, each point of $J_i$ rules out at most one integer $s_j$. Since $|J_i|\le1+T^{1/4}$, there are at most $km(2+T^{1/4})<T^{0.70}$ excluded choices in all, so (7) suffices.

Require $n\equiv s_j\bmod y_j$. Choose its lift modulo $y_j^2$ so that $\lfloor n/y_j\rfloor+q$ is not divisible by $y_j$ for all $q\in A_j$. There are at most $m<y_j$ forbidden lifts. Put $V=\bigcup V_j$ and $E=(\bigcup J_j)\setminus V$. For every point $e\in E$ choose a separate prime $p_e\in(T/2,T)$ distinct from the $y_j$ such that $e$ is not congruent to any point of $V$ modulo $p_e$. Each difference between $e$ and a point of $V$ is nonzero of absolute value less than $T$, so it excludes at most one such prime. We need $O(k(1+T^{1/4}))=O(T^{1/2})$ primes, with at most $k+|V|\le k+km$ additional exclusions per choice. The prime number theorem [1, Section 13.7] supplies enough primes. Set $n\equiv-e\bmod p_e$.

For each prime $H<p<T$ still unused, choose a class of $n$ avoiding all the $-v$ with $v\in V$, possible since $|V|\le km\le H$. The Chinese remainder theorem now gives infinitely many $n\ge0$ satisfying all our congruences. At a point $v\in V_j$, $n+v$ has exactly one factor of $y_j$ by the lift. It has no other prime factor less than $T$, by (1), the exclusions involving the other $J_i$, and the assigned classes at all remaining primes. At a point of $J_j\setminus V_j$ we have a factor $p_e$ as well as $y_j$, since that point belongs to $E$. Outside $J_j$ there is no factor $y_j$. This proves Theorem 1. $\square$

## 5. Larger patterns

**Proof of Theorem 2 (PROVEN, pen and paper).** Now use $k,m,Q$ from that theorem. By (2), $\log Q\ll m=o(X)$, and
$$
 N_j=\lfloor T/(Q y_j)\rfloor=T^{1/4+o(1)} .
$$
Thus there are enough multiples of $Q$ to choose the sets $A_j$. At every prime at most $m$ these sets occupy only the zero class. At every larger prime their cardinality is smaller than the number of residues. This proves admissibility.

Fix arbitrary integer representatives $0\le s_j<y_j$ and residues $n_p$ modulo each prime $m<p\le Z=T^{1/8}$. A chosen offset $q=Qv$ in $A_j$ must satisfy
$$
     n_p+Qv y_j-s_j\not\equiv0\bmod p\qquad(m<p\le Z)
     \tag{8}
$$
if it is to occur. There is exactly one excluded residue of $v$ at each such prime. For each $j$ we claim that the fraction of integers $1\le v\le N_j$ obeying all these exclusions is at most $C\log m/X$ for an absolute $C$ and $T$ sufficiently large in terms of $\epsilon$.

Here are details of the upper sieve, following the [mean square argument](rough-divisors.md#an-upper-sieve). Choose an integer $b$ in the excluded classes simultaneously by the Chinese remainder theorem. Write $D=\lfloor N_j^{1/8}\rfloor$ and $\mathcal D$ for all squarefree integers $1\le d\le D$ having all their primes in $(m,Z]$. Use Euler's totient function $\varphi$, the Möbius function $\mu$ and
$$
 G=\sum_{d\in\mathcal D}\frac1{\varphi(d)},\qquad
 W(v)=\sum_{d\in\mathcal D}\frac{\mu(d)}{\varphi(d)}
       \sum_{\substack{1\le a\le d\\(a,d)=1}}\exp(2\pi\mathrm i a(v-b)/d).
$$
For a survivor, $v-b$ is coprime to $d$ for all $d\in\mathcal D$. The inner sum equals $\mu(d)$, by expanding the coprimality indicator as $\sum_{e\mid(a,d)}\mu(e)$ and using geometric sums. Thus $W(v)=G$. The mean of $|W|^2$ is $G+O(D^4/N_j)$ since distinct reduced fractions have circular distance at least $1/D^2$, so the off-diagonal averages are $O(D^2/N_j)$ each, and the sum of absolute coefficients is at most $D$.

For the lower bound on $G$ take $Z_0=D^{1/4}\le Z$ and give the products of subsets of primes $m<p\le Z_0$ weights $1/\varphi(d)$. Their total is $\prod_{m<p\le Z_0}(1-1/p)^{-1}\asymp\log Z_0/\log m$ by (2). After normalization, the probability of including $p$ is $1/p$, so the expected logarithm of a product is at most $\sum_{p\le Z_0}(\log p)/p=\log Z_0+O(1)$ by [Lemma 2 on gap dispersion](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap). Markov's inequality keeps at least half the weight on $d\le D$ for large $T$. Thus $G\gg X/\log m$. Dividing the mean square by $G^2$ proves the claim.

The probability that all $m$ offsets in a given set pass (8) is at most $(C\log m/X)^m$, by sampling without replacement. The choices for the $k$ labels are independent. The number of possible residue collections in (8) is at most
$$
 \left(\prod_j y_j\right)\prod_{m<p\le Z}p
       \le (2 T^{3/4})^k\exp(O(Z))
$$
by (2). A union bound gives an upper bound for the probability in Theorem 2 with logarithm at most
$$
 k\big((3/4)X+\log 2\big)+O(Z)
      +km\big(-K+O(\log K)\big)
       =-(\epsilon+o(1))kX ,
$$
as required. $\square$

## 6. Completion matrix

| Obligation | Label | Status | Evidence |
|---|---|---|---|
| P1. Necessity of admissibility and reduction to (1) | PROVEN (pen and paper) | ✅ done | Preamble and §1 |
| P2. Block lengths and products of the later primes | PROVEN (pen and paper) | ✅ done | §2, (3)–(4) |
| P3. Simultaneous initial counts in all progressions | PROVEN (pen and paper) | ✅ done | §2, inclusion-exclusion |
| P4. Deviation estimate and induction over blocks | PROVEN (pen and paper) | ✅ done | §3 |
| P5. Lifts to prime squares, exclusions and exact realization | PROVEN (pen and paper) | ✅ done | §4 |
| P6. Larger admissible sets and the upper sieve | PROVEN (pen and paper) | ✅ done | §5 |
| P7. Counting the residue choices and probability bound | PROVEN (pen and paper) | ✅ done | §5 |
| E1. Elementary prime sums | PROVEN (pen and paper) | ✅ done | [Lemma 2](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) |
| E2. Prime number theorem | PROVEN (pen and paper) | ✅ done | [1, Section 13.7] |
| L1. Lean formalization of P1–P7 | CONJECTURED | ⬜ open | No formalization claimed |
| L2. Lean inputs for E1 and E2 | CONJECTURED | ⬜ open | Require verified imports or formal proofs |
| Q1. Uniform linear lower bound for #461 | CONJECTURED | ⬜ open | The prescribed sets cover only part of a window |

## 7. Remaining question

The first question for a lower bound on $f$ is whether the actual families of offsets can be shown to violate a necessary condition when the average multiplicity grows. Theorem 1 shows why testing small patterns on these prime labels separately, or even simultaneously up to the stated size, cannot suffice by imposing additional restrictions on those patterns. Theorem 2 gives a counting restriction for larger patterns from a particular family. It does not show that the patterns of a putative counterexample would have to come from that family.

## Reference

[1] Tom M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976, Section 13.7. [Publisher record](https://doi.org/10.1007/978-1-4757-5579-4)
