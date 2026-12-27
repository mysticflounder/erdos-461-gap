# Math Skeptic audit of mean logarithmic fibre size for Erdős #461

**Target** [Mean logarithmic fibre size modulo a prime square](../fibre-entropy.md), 290 lines, SHA-256 prefix `8c49e64ed8060580`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 12 groups, all confirmed. No outstanding label changes, restatements or clarifications. One separate strengthening candidate.

## Summary

Theorem 1, Corollary 2 and Lemmas 3–4 are **PROVEN** by pen and paper. The uniform lower bound in Erdős #461 remains **CONJECTURED**. The proof distinguishes uniform outputs from the outputs seen by uniform inputs. That distinction matters both for the entropy estimates and for the strengthened obstruction at two low digits. The quadratic example establishes sharpness in the two classes of the corollary. The unrestricted sharp constant remains open in this work.

## Claim ledger

The stated labels and the labels supported by the proof agree throughout.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 13–15 | Mean at the second digit in the preceding construction | PROVEN | OK |
| 2 | 5–11, 16–18 | Uniform lower bound for the original problem | CONJECTURED | OK |
| 3 | 64–77 | Mean collision counts (4) | PROVEN | OK |
| 4 | 81–99 | Deterministic entropy inequality (5) | PROVEN | OK |
| 5 | 37–41, 101–107 | Bound (1) for arbitrary maps | PROVEN | OK |
| 6 | 111–131 | Conditional mean (6) and cells with $m\ne2$ | PROVEN | OK |
| 7 | 42–46, 133–162 | Two-digit cell estimate and bound (2) | PROVEN | OK |
| 8 | 242–261 | Integer log bound (7) and reduction to a triangular map | PROVEN | OK |
| 9 | 164–203 | One-digit obstruction with error $1/42$ | PROVEN | OK |
| 10 | 47–51, 207–240, 262–267 | Deficit estimate in the two-digit cells and bound (3) | PROVEN | OK |
| 11 | 53–58, 271–278 | Corollary 2 in both classes | PROVEN | OK |
| 12 | 60–62, 280–290 | Sharpness on their intersection | PROVEN | OK |

## Adversarial-negative pass

### Collision counts and the first estimate

**1–3.** For a fixed input with digits $a,b$ and low output $z$, there are $p w_{a,z}-1$ other inputs in its low class with the same low output. Each collides for $p$ of the $p^2$ slopes. The $p^2-p$ inputs outside the class each collide for one slope. Averaging over $b$ weights $z$ by $w_{a,z}$, which proves (4) including the distinguished input. The earlier [typical-fibre construction](../typical-fibres.md) averages a logarithm over the random digit maps with input and slope fixed. Its limiting value at the second digit agrees with the example in Corollary 2. Neither that construction nor these local estimates provide a uniform lower bound for the original problem.

**4–5.** For two entries at least two, dividing the increase in $s\log s$ by the sum gives a binary entropy at most $h$. Their product dominates their sum. Adding entries inductively charges each unordered pair once. Replacing each singleton independently by zero or two preserves the expected pair products and the contribution $h$ in the first sum. The left side after averaging is at least the original one by convexity, including the case of a zero total. For each slope, summing over outputs weights a fibre of size $s$ by $s/p^2$. A pair of distinct low classes contributes twice to the input sum of $N-n$. Thus (5) gives $H\le h+\mathbb E(\log(n/2))_++h(1-1/p)/2$, as claimed.

### The triangular estimate

**6.** The event specifying $t,z$ fixes only $t$ and the membership $a\in I$. The carry depends on $a,t$. Varying $u$ cancels from all comparisons within $a$ and has nonzero coefficient in every comparison with a different $a'\in I$. The expected contribution from each other low digit is exactly one. For $m\ne2$, the integer $k=n+m-1$ gives $\log k\le hk/2$ outside $k=3$, by direct evaluation through four and the derivative bound thereafter. At $k=3$ the excess is $\Delta$, with exactly the two pairs recorded in (2).

**7.** For the two low digits $a,a'$ the forms $v-ua,v-ua'$ have nonzero determinant. The constants from the carries preserve independent uniform arguments. Each count then has mean one. There are $2p$ inputs in this cell per $u$ and $p$ possible high outputs, giving the factor $1/2$ on $\mathbb E f(Y+Z)$. The expected contribution from the two separate $f$ terms with this factor is the conditional mean of $\log n$. The cross term is bounded by $h(\Pr(Y>0)+\Pr(Z>0))/2$, exactly the conditional mean of $h/n$ because each nonempty high fibre contributes one after summing $1/n$ over its inputs. The scalar difference $h(s+1)/2-\log s-h/s$ vanishes at one and two. Its derivative at two is positive since strict convexity of $1/x$ gives $h>2/3$. Its second derivative is positive from two onward. This proves the required bound on the integers and gives (2) by (4) and (6).

### Uniform strict bound

**8.** The decreasing forward differences of $\log k$ give a piecewise linear upper bound on positive integers, with slopes $c+e$ through two and three, and $c$ through three and four. Its expectation gives (7). A most frequent digit has mass at least the sum of squared masses. Replacing the low output by it adds the same integer to both outputs in any previously colliding pair of equal low input digit. For other lost pairs the number of ordered incidences over all slopes is at most $2\varepsilon p^2(p^2-p)$. Dividing by $p^4$ gives $2\varepsilon(1-1/p)$. The function $(3-s)_+$ is decreasing and 1-Lipschitz, so this also bounds $D'-D$. New collisions can only reduce that difference.

**9.** I checked the underlying [one-digit interpolation argument](../local-images.md#a-graph-over-the-prime-field) with the modified degree and error budget. In the notation of Lemma 3 write $x_0=v+r$ and $\alpha=x_0+w$. Then $2|U|-(p-1)=(\alpha-2x_0)p$ by counting ordered pairs. The interpolation conditions on the two sets cost at most $(3v+r)p^2/2$. Write $q=1/4+3(2x_0-\alpha)/4$ and $d_0=\lfloor qp\rfloor$. For fixed $\alpha\le1/42$, the derivative of $q^2-3x_0$ in $x_0$ is $3q-3<0$. The minimum at $x_0=\alpha$ decreases up to $\alpha=1/42$, where it equals $(15/56)^2-1/14=1/3136$. Thus $\binom{d_0+2}{2}>(qp)^2/2>(3v+r)p^2/2$.

The zero orders cover every repeated root in the denominator of each auxiliary polynomial. Monic division preserves the degree bound and specializes correctly. The cross product has degree at most $2d_0+(\alpha-2x_0)p\le|S|-1/2$ and vanishes on $S$. Consider a slope in $U$ with more than $d_0$ triples. If the quotient vanishes identically there, the division identity forces the interpolation polynomial to vanish there too. Otherwise one of the triple values gives a nonzero quotient, so the polynomial identity forces the auxiliary values to agree within each triple. At any triple where the interpolating polynomial does not vanish, comparing the three products of index differences would then force $3(b_2-b_3)=0$, impossible for $p\ge5$. Every slope in $U$ with more than $d_0$ triples therefore forces a zero specialization. Other slopes in $U$ cost at least $p-3d_0\ge11p/56$ each. For $p\ge7$ this leaves more than $d_0$ zero specializations since $41/84-4/33-1/14>15/56$. For $p=5$, $d_0\le1$, $|U|\ge2$ and the bound $4p/33<1$ excludes even one bad slope. This proves the contradiction in both ranges.

**10.** For the new triangular map, write $q_i=\Pr(m=i)$, $D_i=\mathbb E[(3-N')_+\mathbf1_{\{m=i\}}]$ and $P_i=\mathbb E[(N'-3)_+\mathbf1_{\{m=i\}}]$ using its digit counts. For $m=2$, use the independent unit-mean counts $Y,Z$ from (2). A count $Y$ is a mixture of laws on $\{0,k\}$ with weights $k\Pr(Y=k)$ and success probabilities $1/k$. The weights add to one and give the correct probability for each positive value, hence also at zero. Independence permits mixing the two laws separately. The input bias $(Y+Z)/2$ has mean one within each component, so it preserves the mixture weights.

Put $g(s)=2(3-s)_++(s-3)_+$. For the component indexed by $k,\ell$ the mean of $N'$ under this bias is $\mathbb E(Y+Z)^2/2=1+(k+\ell)/2$. If $k+\ell\ge6$, then $g(s)\ge s-3$ gives a mean at least one. Otherwise the weighted mean of $g$ is
$$
 \frac{k(\ell-1)g(k)+\ell(k-1)g(\ell)+(k+\ell)g(k+\ell)}{2k\ell}.
$$
For $(k,\ell)=(1,1),(1,2),(1,3),(1,4),(2,2),(2,3)$ this gives respectively $2,1,2,11/4,3/2,3/2$. Thus $q_2\le2D_2+P_2$.

Applying the one-digit obstruction to each high digit map with $U=\{t:m=1\}$ gives
$$
 \frac1{42}
 <1-\frac1p-2q_1+2D_1
 \le q_2-\frac2p+2D_1
 \le 3D'-\frac4p .
$$
Indeed $\mathbb E m=2-1/p\ge3-2q_1-q_2$ gives the middle inequality. For the last one $\sum_i P_i=D'-2/p$ follows from $\mathbb E N'=3-2/p$. Hence $D'>1/126+4/(3p)$. Substitution in (7) incurs at most $2e(1-\rho)$, covered by $c(1-\rho)$ because $4/3>(9/8)^2$. The resulting $1/p$ coefficient is $2c+4e/3=h+e/3$. At $p=3$, the bound $D\ge3-\mathbb EN\ge2/p$ gives the extra saving $e/p$ over $h/p$ directly, with no triple-point argument.

### Limits and sharpness

**11–12.** Conditional Jensen for $r=\Pr(n>2)>0$ bounds the positive term in (1) by $r\log(\mathbb E n/(2r))\le r\log(1/r)$. It vanishes for $r=0$. The correction in (2) is at most $\Delta\Pr(m\ne2)$. In the quadratic example $n\le2$ and $m=1$ for exactly one low slope given $a$. Except on at most two of the $p$ low slopes for each $a,b$, both counts are two. The other low digit then sees a uniform high target. Its quadratic has zero, one or two roots with probabilities $(p-1)/(2p),1/p,(p-1)/(2p)$. This gives $(1-1/p)(\log2+\log4)/2+(\log3)/p$ as the conditional mean of $\log N$. The nonnegativity of $\log N$ elsewhere proves the matching leading term.

## Adversarial-positive pass

The [earlier audit](skeptic-local-images-2026-12-26.md#positive-pass) established the one-digit obstruction with constant $1/54$ by changing the polynomial degree. Retaining the signed discrepancy of the two slope counts allows the constant $1/42$ verified above. The revised bound also covers $p=3$ directly. The restriction to odd primes fits the sharpness construction by completing the square. I found no project proof of the unrestricted asymptotic bound in lines 61–62. Applying Jensen to the collision means gives $H\le\log(3-2/p)$. The correction terms in (1) and (2) require control of their stated events to give the corollary. None of the estimates converts the local entropy calculation into a universal lower bound for the interval problem.

## Strengthen candidate

**A further loss above four (CONJECTURED).** This is a separate direction beyond the stated bounds. In (7), let $\lambda=(c-2e)/3$, $b=e/3+2\lambda/9$ and $r=e-2b$. The candidate bound for $p>84$ is
$$
 H(x)<\log3-b/42-(h+r)/p .
$$
To test it, charge an additional $\lambda J$ in (7), where $J=\mathbb E(N-4)_+$. Check the log envelope starting at five and the transfer $J'\le J+3(1-\rho)$ from the change of the mean and the lost pairs. In Lemma 4 replace $g(s)$ by $2b(3-s)_++r(s-3)_++\lambda(s-4)_+$. The needed input mean is at least $b$. Check the pairs through $k+\ell=6$ and the linear bound $(3r+\lambda)/2$ thereafter. The proposed intermediate estimate is $eD'+\lambda J'>b/42+2(b+r)/p$. This requires a separate proof and review and plays no role in the certified results.

## Scope and dependencies

The proof treats uniform independent inputs and slopes at one prime square. It uses ordinary mathematical arguments, with no Lean or computational premise. The open cases are stated separately from the proved bounds. No unsupported hedge, scope change or label drift was found.

## Required before certification

None.
