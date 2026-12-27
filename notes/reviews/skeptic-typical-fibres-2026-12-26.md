# Math Skeptic audit of typical fibres for Erdős #461

**Target** [Counting typical fibres in the upper bound](../typical-fibres.md), 221 lines, SHA-256 prefix `128c47869b0dae5b`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 18 groups, all confirmed. No outstanding label changes, clarifications, restatements or strengthening candidates.

## Summary

Theorems 1–2 and Lemmas 3–5 are **PROVEN** by pen and paper. The uniform lower bound is **CONJECTURED**. The covering proof fixes all candidate pairs before the random coefficients are chosen. It uses the size of the fibre seen by an input, which gives the limiting factor √2 at the second digit. The earlier full-image estimate uses a different average. The comparison of successive cutoffs charges all omitted coordinates together, so it does not require a prime estimate in a shrinking interval.

## Claim ledger

The labels shown match the evidence. All proofs are written mathematical arguments. Lines 207–219 repeat the claims at their indicated scopes.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 5–13, 221 | Uniform linear lower bound | CONJECTURED | OK |
| 2 | 27–36 | Theorem 1, comparison with prior constructions and limiting factors | PROVEN | OK |
| 3 | 40–62 | Branching recurrence, weighted rows, bounds in (2) | PROVEN | OK |
| 4 | 64–69 | Cutoffs, nested prime levels and telescoping expression for the gain | PROVEN | OK |
| 5 | 71–83 | Theorem 2 and sizes of the separate improvements | PROVEN | OK |
| 6 | 87–99 | Prime-count inputs, jump slack, cutoff estimates and the first gain | PROVEN | OK |
| 7 | 101–111 | Combined cost of displaced coordinates and gain comparison (5) | PROVEN | OK |
| 8 | 115–137 | Digit carries, prefix counts and the distinguished prefix | PROVEN | OK |
| 9 | 139–141 | Other prefixes, independence and coupling error | PROVEN | OK |
| 10 | 143–148 | Size-weighted law and the mean logarithm (7) | PROVEN | OK |
| 11 | 152–156 | Scale of the auxiliary modulus, H and Y | PROVEN | OK |
| 12 | 158–172 | Number of prime-power terms and the lower-tail probability | PROVEN | OK |
| 13 | 174–178 | Signed indices, expectation over a fixed candidate set and a single realization | PROVEN | OK |
| 14 | 180–186 | Counting the remaining outputs over the full residue space and obtaining (8) | PROVEN | OK |
| 15 | 190–196 | Floor estimate (10) and the range of the smoothness parameter | PROVEN | OK |
| 16 | 198–203 | Smooth proportion, averaging, congruences and label bound | PROVEN | OK |
| 17 | 205 | Parameter shift, derivative and the formula (4) at exact cutoffs | PROVEN | OK |
| 18 | 205 | Passage from the first two gains to the coefficient and remainder in (1) | PROVEN | OK |

## Adversarial-negative pass

### Constants and cutoffs

**2–4.** The [first construction, Theorem 2](../upper-bound.md#parameters-and-a-more-precise-bound) uses the same $H_0,X,Y,R$. In the [prime-power proof, Theorems 1–2](../prime-powers.md) the limiting full-image fractions after one and two digits are $1/2$ and $3/8$ by the survival recursion. Their ratio is $4/3$, with $\log(4/3)/h<1/2$ since $16/9<2$. Here the logarithmic gain from the second digit tends to $h/2$ by (7), giving the factor $\sqrt 2$.

The ordinary branching process has conditional mean $m$ from $m$ particles. For an independent check of the table, start at $m=1$ and use the size-weighted transition to $2i$ with probability $2^{1-m}\binom{m-1}{i-1}$. This gives the first three rows as displayed. For the fourth, the generating polynomial for the numerators, with $x^i$ recording $2i$, is
$$
 320x(1+x)+112x(1+x)^3+12x(1+x)^5+x(1+x)^7 .
$$
Its coefficients sum to 2048 and match all eight entries. The first two expectations are $h$ and $3h/2$. Bounding each logarithm above and below by the stated series and its integrated geometric tail, subtracting opposite endpoints and dividing by the corresponding bounds for $h$, gives
$0.35968046<\alpha_3<0.35968048$ and
$0.28366206<\alpha_4<0.28366209$.
Thus the prime levels are nested and each exact exponent $r$ contributes $\sum_{i\le r}h\alpha_i=b_r$.

**6–7.** I checked [Axler, Theorem 1, (1.4)–(1.5)](https://math.colgate.edu/~integers/s52/s52.pdf) and [preprint Theorem 1.1](https://arxiv.org/abs/1703.08032). Both supply the two-sided $\vartheta$ estimate for sufficiently large arguments. Partial summation with $1/\log x$ gives the displayed prime count as in [Lemma 3 of the first construction](../upper-bound.md#sizes-of-the-parameters). The next first-level prime lies below $2z_k$. Even simultaneous jumps cost at most $4\log(2z_k)$, since each level contributes at most one prime at a given point. The higher levels cost $O(\sqrt{z_k})$, yielding the stated slack and $z_k=L+O(L/W^3)$. The first-level prime count gives $g_k\sim hL/W$. The missing $\log(1+1/p)$ terms for $g_1$ cost $O(W)$.

The new level costs $L^\alpha+O(L^\alpha/W^3)$, eventually exceeding the preceding unused budget. Thus the previous cutoff cannot remain feasible and $z_k<z_{k-1}$. The difference of the two unused budgets is $O(W)$, absorbed in the cost error. Each removed item has $\log p=\alpha_r(W+O(W^{-3}))$, including items at the upper endpoint. The gain per unit cost is therefore $h/W+O(W^{-5})$. The combined loss is $hL^\alpha/W+O(L^\alpha/W^4)$. The new prime count supplies the matching first term and the positive second term $(h/\alpha)L^\alpha/W^2$, proving (5).

### Fibre laws and the covering argument

**8–10.** The previous digits determine the carry at each prefix even for negative $j$. After conditioning on the previously exposed coefficients, the current coefficients are still fresh. In the distinguished prefix at digit $d_i$, subtraction of its target factors the equation as $(t-d_i)(t+d_i+B_w+j)=0$. A coincidence has probability $1/p$. In any other matching prefix the target has already been fixed. For fixed $B_w$ the discriminant is an affine function of $C_w$ with nonzero slope. This gives the three probabilities in line 139, independently across the other prefixes and with no dependence on the distinguished target.

Replacing a singleton by a fair choice of zero or two at ordinary prefixes and always by two at the distinguished prefix gives the size-weighted transition used above. Up to the first mismatch there are at most $1+2+\cdots+2^{r-1}=2^r-1$ trials. The probability bound therefore requires no independence between stages. The algebraic identity in lines 143–148 transports the weight $m$ to the weight $2i$ in the original law. Since both coupled logarithms lie in $[0,4h]$, the error in the expectation is $O(1/p)$ uniformly over $d,j$.

**11–13.** The choice of $D$ is fixed before the maps are sampled, so $H,Y$ and the range of candidate differences are deterministic. Exactly the primes up to $\sqrt{z_4}$ other than 2 occur in $Q_2$, giving $N\asymp\sqrt L/W$. Independence holds over these primes for each fixed pair. The error in the mean is $O(\sum_{p\mid Q_2}1/p)=O(W)$, absorbed by $(D/6)L^{1/4}$. For a centered variable of absolute value at most $4h$, the exponential series gives the claimed bound with $K=(4h)^2e^{4h}/2$. With $s=(D/3)L^{1/4}$, the parameter $s/(2KN)$ tends to zero. The exponent $-s^2/(4KN)$ is at most $-4W$ for a sufficiently large fixed $D$. This proves the probability estimate including the dependence of the chosen threshold on $D$.

Both $i$ and $x(d)$ lie in $[0,T)$, so every actual pair belongs to the fixed set given by $Y<d<T$ and $|j|<T/d$. Its cardinality is at most $T+2T\sum_{1\le d<T}1/d=O(TL)$. The expected total of the exceptional indicators on this entire set is $O(T/L^3)$ by linearity. No conditioning on which pairs actually land in the window has occurred. One choice of all maps achieves the bound simultaneously. Each exceptional pair produces at most one position.

**14.** For fixed $j$, the map to the output modulo $Q_2$ factors through its input residue there. The Chinese remainder theorem gives product fibre size even if $d$ or $j$ shares factors with $Q_2$. Distinct outputs have disjoint fibres among the full $Q_2$ inputs. The lower bound on the size of each qualifying fibre thus gives the number of outputs without requiring that its other inputs lie in the difference range. The exact first-power coordinates cost the factor $(p+1)/(2p)$ for every $j$ by completing the square. Their logarithmic correction is $O(W)$, below $(D/2)L^{1/4}$. The bound $Q/H$ per index, at most $2T/Q$ positions per residue and $O(H/L)$ signed indices give (8) after adding the exceptional pairs.

### The interval and the two error scales

**15–16.** The logarithm of $X$ incurs error $O(H/T)=O(e^{-L/2})$ from the floor. Since $\log H\sim hL/W$, the parameters satisfy $\log Y\sim L$ and $2<u<3$. In the [smooth count of the first construction](../upper-bound.md#counting-the-fully-smooth-positions), $2X<Y^3$ permits inclusion-exclusion through pairs. The normalized rounding error for pairs is bounded by $O(1/L)$ times the reciprocal sum up to $2X/Y<Y^2$ starting above $Y$. For the integral the weight $\log(u-t)$ is monotone with total variation at most $\log 2$. Hence that estimate applies uniformly to the new parameters.

The partition has an integral number of blocks because $T\mid X$. For $p\le Y$ the prescribed modulus exceeds $2X$, preserving the exact valuation at each original position. Every occurrence of $Y<p<T$ in the translated block lies in the charged union in (8). A prime equal to $T$ makes no contribution. Outside that union and the original smooth positions the remaining label is at most $2X/Y\le2T/L$. All prescribed congruences can be realized simultaneously and admit infinitely many positive solutions.

**5, 17–18.** For the smooth fraction in (10), the derivative in $t=\log H$ is $(L-W+h)/(L+W-t)^2=(1+O(1/W))/L$. The exponentially small floor errors can be bounded separately at the endpoints. Differentiating the integral for $R$ gives zero endpoint term and
$R'(u)=(\log(u-1)-1)/u=-1/2+O(1/W)$.
Shifting $t$ by $DL^{1/4}$ costs $O(L^{-3/4})$. Multiplying the positive difference in (5) by the absolute derivative gives the sign and coefficient $h/(2\alpha_k)$ in (4). Since $\alpha_4>1/4$, its saving dominates the error in (3). For $k=2$ the coefficient is $h$. The smaller gains, the $O(W/L)$ first-level correction and the error in (3) are all $o(L^{-1/2}/W^3)$, giving (1).

## Adversarial-positive pass

I compared the project proofs and their [first](skeptic-upper-bound-2026-12-26.md) and [prime-power](skeptic-prime-powers-2026-12-26.md) audits. The earlier maximum concerns the average over full images. The new proof permits an exceptional set of actual pairs, so that maximum imposes no bound on this gain. Lemma 5 already covers every integer difference in its indicated range and one joint realization of the maps. Line 200 already records the infinitely many choices of starting position. Theorem 2 retains the higher-level effects that are below the precision of Theorem 1. No argument here establishes optimality of the cutoff or a lower bound on the minimum.

## Reconciliation

The installed version states the two geometric factors as limits. The completion matrix distinguishes the four-level calculations, fixed-pair probability estimates and simultaneous existence assertion. Both passes agree on the labels. There are no unsupported hedges, Lean dependencies or claims resting on finite sampling. No base commit was supplied for a historical label comparison.
