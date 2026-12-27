# Math Skeptic audit of counts in every residue class

**Target** [Counts in every residue class for Erdős Problem #461](../all-residues.md), 253 lines, SHA-256 `d27c9e22a2accaa10aff09f7786246d174ddae37b9916f3e800b201ef2263f76`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 18 groups, all confirmed in the reviewed text. Two scope clarifications were incorporated during review.

## Summary

**PROVEN (pen and paper).** A single finite law meets the two count bounds at every positive modulus and has the score in (2) at the unshifted integer. The same law yields (13) for the signed tests and label weights specified in (11)–(12). The unrestricted interval lower bound remains **CONJECTURED**.

## Claim ledger

Line numbers refer to the target. P means PROVEN by pen and paper and C means CONJECTURED. No Lean or computational verification is asserted.

| ID | Lines | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | 5–13, 247–253 | Status of the original interval problem | C | C | Confirmed |
| 2 | 15–25, 241 | Comparison of the score with distinct labels | P | P | Confirmed |
| 3 | 27–41 | One law for all moduli and simultaneous tests | P | P | Confirmed |
| 4 | 43–47 | Scope of earlier divisibility and joint tests | P | P | Confirmed |
| 5 | 51–72, 239 | Even parameter and the two uncompressed measures | P | P | Confirmed |
| 6 | 74–84 | Divisor deficits below, at and above the cutoff | P | P | Confirmed |
| 7 | 88–96 | Positive finite support and preserved gcd | P | P | Confirmed |
| 8 | 98–102 | Reduction to a divisor and the long-period case | P | P | Confirmed |
| 9 | 104–116 | Unit orbits, exact gcd and absolute error | P | P | Confirmed |
| 10 | 120–132, 240 | Two uniform product estimates | P | P | Confirmed |
| 11 | 136–151 | Small relative error up to twice the interval length | P | P | Confirmed |
| 12 | 153–160 | Rounding at and near integers | P | P | Confirmed |
| 13 | 162–164 | Both larger ranges of moduli | P | P | Confirmed |
| 14 | 168–173 | Cost of uncapped prime powers | P | P | Confirmed |
| 15 | 175–185 | Concavity and the score rate | P | P | Confirmed |
| 16 | 189–212 | Signed lower bound on interval counts | P | P | Confirmed |
| 17 | 214–225 | Uniform upper bound on feasible label weights | P | P | Confirmed |
| 18 | 227–233 | Uniform obstruction for finite signed tests | P | P | Confirmed |

## Adversarial pass

**PROVEN (pen and paper), groups 2–6.** Multiplying the expectation in [Proposition 2](../exact-marginals.md#1-relation-to-actual-intervals) by $T$ gives line 24. The [starting lemma](../floor-constraints.md#1-a-law-with-one-sided-divisor-errors) allows $A=2$ and the upper endpoint for $\log R$, since $K_N$ eventually exceeds $25W_N^{13}+W_N^{11}$. The increase of at most two when taking the next even $N$ is absorbed by $\delta T/6$. Both measures are used before reducing support. Every integer in the first support divides $D$, and the prime exponents of the independent part are capped at those of $D$.

The endpoint $v=N$ needs separate justification because the lemma's divisor formula stops at $v<N$. Even $N>2$ avoids the prime-endpoint reassignment in [§6 of the construction](../floor-constraints.md#6-the-two-measures-and-their-score). The first mass at $N$ is $(1-C)/N$, and the independent measure gives $C/N$ to multiples of $N$. For $v>N$ dividing $D$, all powers in $v$ are within the caps. Independence gives $CN^{-a}v^{a-1}$ and the first measure contributes zero. These identities verify (4).

**PROVEN (pen and paper), groups 7–9.** The construction gives $1\le U\le DB$. For $q=q_0s$, cancellation of the gcd leaves $s$ and $D/q_0$ coprime even if $q_0$ and $s$ share primes. Given $U_0$, an incompatible class has probability zero. A compatible class has probability exactly $1/s$ when $s\le2T$ and at most $1/s+1/B$ otherwise. The latter bound is strictly below $1/T$ for $s>2T$ since $B\ge2T$. Thus the proof does not need (5) for those periods.

Multiplication by a unit permutes each gcd class modulo $D$. Unit lifting requires avoiding only the primes absent from the smaller modulus. Once $g\mid F$ is imposed, each $p\mid Q$ forbids $gp\mid F$, including when $p\mid g$. Intersections use $gm\mid q_0$, with no coprimality assumption on $g$ and $Q$. The signed error before taking absolute values is
$$
 q\mathbb P(U\equiv r\bmod q)-1
 =-\frac{Q}{\varphi(Q)}
   \sum_{m\mid\operatorname{rad}Q}\frac{\mu(m)\Delta(gm)}{m}
 \qquad(s\le2T).
$$
Nonnegativity of all the deficits gives (6). The single summand for $Q=1$ handles residue zero, including $q_0=1$.

**PROVEN (pen and paper), groups 10–13.** The prime estimates are [(6) and (7) in the upper bound](../upper-bound.md#sizes-of-the-parameters). The logarithm of the product in (7) of the target has main term twice the sum of reciprocal primes, with absolutely summable error. Prime factors above $\max(3,\log(3Q))$ have bounded total logarithmic contribution. For $Q\mid D$ the cutoff $N$ suffices regardless of the size of $D$.

For $q\le2T$ a nonzero summand requires $m>Q/(2X)$. Above $Q=X^4$, pairing divisors bounds the tail by $O(Q^{-1/4}(1+\log\log(3Q))^2)$, uniformly tending to zero. Below that split the bound is $O((1+\log K)^2)=o(K)$. Multiplying by $O(K^2/\ell)$ gives $o(\delta)$. The count error is this relative error times $x=T/q$. For $|x-b|\le\delta x/4$, the positive integer $b$ gives $N/q>1$. Each $v=gm$ divides $q$, so $bq/v$ is integral and within $3\delta T/(4v)\le\delta_N N/v$ of $N/v$. This forces zero error on both sides of each integral boundary. For $2T<q\le T\ell^3$ the relative error $O(K^4/\ell)$ suffices since $x<1/2$. Above $T\ell^3$ the product bound $O(\ell^2)$ gives expected count $o(1)$. Both last estimates are confined to $s\le2T$.

**PROVEN (pen and paper), groups 14–15.** The gcd controls valuations only through their caps. On $p^{e_p}\mid F$, division of $U_0+DJ$ by $p^{e_p}$ leaves a unit coefficient of $J$ modulo $p$. The next power thus costs at most $p^{-e_p}/p$. Splitting the sum at $\sqrt N$ proves (10), without independence between different primes. Off that event $s_T(U)\mid F$ even if $F$ contains primes between $T$ and $N$. The function $b$ of §4 has derivatives $-\log z$ and $-1/z$ on $(0,1]$ and extends continuously at zero. Monotonicity and concavity justify Jensen's inequality and the final logarithmic factor is absorbed in the $o(1)$ exponent.

**PROVEN (pen and paper), groups 16–18.** The signs in $B_T$ select the smaller contribution for each allowed count. For feasible $k$, taking $n=k-1$ gives $w(k)\le1$. For large $m=\lfloor T/k\rfloor$, the primes in $(m/2,m]$ number $\asymp m/\log m$ by the cited prime estimate. The forbidden classes miss zero for $p\le m/2$ and occupy fewer than $p$ classes for $p>m/2$. A single CRT choice of $b$ works even at primes dividing $k$. The positions $kj$ are distinct and at most $T$. This proves (14) with an absolute constant. The same signed comparison against the finite law proves (13) with a bound independent of the coefficient family.

## Positive pass and scope

**PROVEN (pen and paper).** The argument covers every positive modulus at once, including arbitrarily large prime powers. A compatible finite list of shifted divisibility conditions gives exactly one class modulo its least common multiple. The score concerns the unshifted integer. The earlier [joint-test theorem](../joint-tests.md) treats prescribed shifts and smooth divisors in its stated ranges. The comparison at line 47 now records those ranges. Line 220 specifies $n=k-1$ for the occurrence used in (14).

The matrix at lines 235–249 records the verified inputs and both results at this scope. The provisional labels were promoted after the two passes. No discrepancy remains. The law need not have just $T$ support points, and its expected counts need not be integers. The interval lower bound remains **CONJECTURED**.
