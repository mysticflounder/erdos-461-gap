# Math Skeptic audit of repeated labels at larger gap scales

**Target** [Repeated labels at larger gap scales in Erdős Problem #461](../larger-gap-repetitions.md), 287 lines, SHA-256 `68d9ba339c35bf15632798aadc25726dc5fcfc3644d46f9dd1a09f60992f9b3c`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 11 groups, all confirmed in the final text.

## Summary

**PROVEN (pen and paper).** The simultaneous shift and distinct-label conclusions hold at any deterministic scale satisfying $W=o(A)$, $A=o(L)$ and $g_I/A\to+\infty$ in probability. At a normalized sequence with $f/T\to0$, such a scale can satisfy $A/W^2\to\infty$. The results also give the stated uniform quotient resampling estimate, the gap bound under repeated quotient selections and the contiguous-block comparison. The unrestricted linear bound remains **CONJECTURED**.

## Claim ledger

| Group | Claim | Status |
|---|---|---|
| 1 | Deterministic scale selection | PROVEN (pen and paper) |
| 2 | High typical multiplicity | PROVEN (pen and paper) |
| 3 | Simultaneous equidistribution of distinct-pair shifts | PROVEN (pen and paper) |
| 4 | Small-label sieve and boundary deletion | PROVEN (pen and paper) |
| 5 | Coprimality and within-column uniqueness | PROVEN (pen and paper) |
| 6 | Control of the common divisor with the sampled label | PROVEN (pen and paper) |
| 7 | Cross-column collision count and final deletion | PROVEN (pen and paper) |
| 8 | Uniform quotient resampling | PROVEN (pen and paper) |
| 9 | Successive quotient gap inequality | PROVEN (pen and paper) |
| 10 | Contiguous-window normalized distinct count | PROVEN (pen and paper) |
| 11 | Unrestricted linear bound | CONJECTURED |

## Adversarial-negative pass

### Scale and sampling

**Groups 1–2.** For each integer $r$ choose a threshold beyond which $\mathbb P(g_I\le r^2W^2)\le 1/r$ and $rW^2\le\sqrt L$. Choosing these thresholds in increasing order gives a deterministic $h\to\infty$ satisfying both requirements of the proof. With $A=hW^2$, any fixed multiple of $A$ is eventually at most $h^2W^2$. Under the stated scale assumptions $b/A=\sqrt{W/A}\to0$ and $W/b\to0$. The lower tail of multiplicity used in (5) follows by accounting directly for labels below $Te^{-(C+1)A}$ and separately using the unit-band estimate at $s=W$. The latter gives a fixed loss $e^{O(W)}$ since $1+g_I\le 1+L$ on $Y\le T$. [Gap escape](../gap-escape.md) · [Repeat mixing, §3](../repeat-mixing.md#3-simultaneous-shifts)

**Group 3.** The base progression has length $T/d+O(1)\ge e^{A/2}-1$. The cited Fourier estimate applies with $N=T$ under just $A\to\infty$ and $A=o(L)$. The displacement mass excludes coincident samples and is independent of the base divisor draw. Its density relative to a uniform residue is bounded by $\tau(v)+\tau(T-v)$ for $0<v<T$. Hölder with the divisor moment and the mean square estimate gives a failure probability with exponent $-(1-1/r)(1/2-2\eta)A+O_r(W+\log A)$. The specified choice of $r$ beats both the $e^{2cA}$ ordered sample pairs and the $e^{o(A)}$ deterministic tests. The probability of any sampled tie is $O(K^2e^{-10A})$ on (5). Tests for the cutoff events can be added before sampling. [Repeat mixing, §§1–3](../repeat-mixing.md#1-the-fourier-estimate)

### Retaining distinct labels

**Group 4.** For the small-label threshold $x_0$, one has $\log x_0=o(L)$ and $\log(T/x)\asymp L$ uniformly for $x<x_0$. The quotient interval has length $T/x+O(1)$ and consists of consecutive integers. The upper sieve may take $Q=U_x^{1/8}$ since $Q<T$ and $Q^4/U_x\le 1$ for large $T$. Summing $m_x\ll T/(xL)$ gives (6). All exclusions by label size hold on the circle before the choice of $J$. The shifts within $J$ move by at most $T/\lceil A\rceil+1$, so omitting base positions near the interval ends incurs a relative error $O(1/A+1/|H_d|)$ and turns the circle positions into ordinary positions. The endpoints of (3) agree with discarding $X_i<x_0$ and $X_i\ge Te^{-A}$. [Upper sieve](../rough-divisors.md#an-upper-sieve) · [Per-label count](../exact-marginals.md#1-relation-to-actual-intervals)

**Groups 5–6.** The joint coprimality rejection bound is $O((1+K^2)ALe^{-A})=o(1)$ because $2c<1/2$ and $W=o(A)$. If two positions in one column carry a repeated label, the label divides their nonzero difference $td$. It is coprime to $d$ by the shift coprimality condition, so it is at most $|t|\le T/d\le e^A<x_0$. The prime-power sum for the mean of $\log\gcd(Y,n+m)$ may use $L/|H_d|=o(1)$. Its bound $O(W)$ follows from the weighted reciprocal sum up to $L$ and $\log Y\le L$ for the remaining primes. Thus $b/4$ cuts off an $O(W/b)$ fraction of base rows. All column differences are divisible by $Y$, so the gcd bound transfers to their output labels. [Repeat mixing, (10)–(11)](../repeat-mixing.md#4-distinct-labels-in-the-array)

**Group 7.** In distinct unordered pairs of sample indices there is an index belonging to the second pair alone. Conditional on $d,Y$ and the other samples, it is still uniform on the rows of label $Y$. A collision with the first exposed label $x$ restricts it to a progression of spacing $xY/\gcd(x,Y)$ in the original $T$ rows. The expected count divided by $|H_d|K^2$ is consequently at most
$$
 O\left(e^{-(9-2c)A}+e^{-3b/4+C_0 W}\right)=O(e^{-b/2}).
$$
This count is taken before block selection. After Markov, even the largest possible loss from restricting to the selected block is a factor $O(\lceil A\rceil^2)$ in the removed fraction since $|J|\ge K/\lceil A\rceil\to\infty$. It is absorbed by $e^{-b/4}$ because $\log A\le W=o(b)$. Pairs are counted with the gcd and size restrictions needed to include any collision surviving the earlier deletions. The proof makes no conditional uniformity assumption after the selection of $J$.

### The two shorter windows

**Group 8.** The number $N$ of positions in the quotient window is $T/Y+O(1)$ and tends to infinity with $\log N/A\to\infty$ in probability. Uniformity follows by choosing deterministic lower thresholds $\log N/A\ge C_1(T)\to\infty$ and using the Fourier estimate uniformly in the integer start. For $|B|\ge m_Ye^{-\theta A}$ the square root in (12) costs $A\exp((-1/4+\theta/2)A+O(W))$. The exponent is negative for every fixed $\theta<1/2$. The counting input comes from (5) on a single event and bounds all the stated choices of $B$. [Repeat mixing, Proposition 4](../repeat-mixing.md#5-resampling-on-the-multiples-of-one-label)

**Group 9.** The original label contains the full power of every prime below $T$. Hence it contains $d s_M((n+i)/d)$, with multiplicities, since that product divides $n+i$ and its primes are all below $T$. This divisibility gives the direction of the gap bound. Consecutive quotient divisions replace $d$ by the product of the factors and the length by the exact floor using the iterated division identity. Every factor selected at a smaller cutoff still has primes below the original cutoff. The resulting loss is $\log(T/(DM))\le\log(1+1/M)\le1/M$ at the final length $M$, including $M=1$.

**Group 10.** At original cutoff $T$, labels strictly above $M$ occur at most once per block. The labels below $M e^{-v}$ contribute at most $M e^{-v}$ distinct values, and labels at either endpoint of the intermediate band are covered by its closed gap interval. Changing the cutoff changes at most the rows divisible by a prime in $[M,T)$, including the left endpoint because the cutoff is strict. The rounding contributions from the counts of multiples are covered by $\pi(T)/T$. The omitted final segment has fewer than $M$ rows and $M/T\to0$. The bands with width $W$ have vanishing probability since $W/(W^2+u_*)\to0$ and the bound with a fixed relative width applies to the varying left endpoint $u_*$. [Gap scale](../gap-scale.md)

## Adversarial-positive pass

The scale extension in Groups 1–3 uses $g_I/A\to+\infty$ directly. The normalization hypothesis supplies a scale beyond $W^2$ from the earlier gap theorem. The Fourier and divisor-moment arguments allow the full open range $\eta<1/4-c$. The bound on the fraction of deleted entries in Groups 4–7 permits a cutoff near $\exp((1+2c)A)$. The bound in Group 8 applies to every deterministic choice of the quotient test and every subset of the asserted size on the event stated over $Y$.

Group 9 incurs only the final rounding loss under successive divisions. Group 10 takes the mean absolute discrepancy across blocks, so it controls the fraction of blocks on which that discrepancy exceeds any fixed positive threshold. It requires no limit for the individual gap distribution. Group 11 remains open. The label ranges and counts from the arrays are structural consequences in the indicated scale range. The paper makes no Lean verification claim for these arithmetic and Fourier arguments.
