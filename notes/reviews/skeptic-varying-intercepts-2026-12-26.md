# Math Skeptic Audit of varying-intercepts.md

**Target** [docs/461/varying-intercepts.md](../varying-intercepts.md)

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 18 confirmed, 0 downgraded, 0 upgraded, 0 to restate, 0 to clarify, 0 strengthen candidates

## Summary

The three parts of Theorem 1 and Corollary 2 are **PROVEN** by pen and paper. The main risks were a very short vector in a translated strip, the step size after imposing integrality of the common position, and uniformity in the prime divisors of the translated determinant. I checked the cited inputs from the [common-intercept proof](../large-prime-lines.md) and [Lemma 6.1](../logarithmic-atom.md#6-from-exponent-lists-to-windows). The unrestricted bound remains **CONJECTURED**.

## Claim ledger

Line numbers refer to the target. P denotes **PROVEN** by pen and paper. C denotes **CONJECTURED**. Intermediate steps carry the labels of the assertions they prove.

| ID | Lines | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | 5–13, 249, 254 | Unrestricted linear bound | C | C | OK |
| 2 | 28 | Different behavior of translated and centered strips | P | P | OK |
| 3 | 32–49, 231–235 | Prime estimates, sieve, weighted progression sum (2), divisor bound | P | P | OK |
| 4 | 53–64, 236 | Block split, sign split, diagonal and pair scales | P | P | OK |
| 5 | 68–84, 237 | Strip (4), primitive vector, translated determinant (5) | P | P | OK |
| 6 | 86–100, 237 | Sieve on each line, cancellation for large $D$, bound (7) | P | P | OK |
| 7 | 102–123, 238 | Multiplicity and counting with a large denominator | P | P | OK |
| 8 | 125–129, 238 | Exceptional small scales and zero determinant | P | P | OK |
| 9 | 133–152, 239 | Rational approximants, offsets, interval lengths and $W\ne0$ | P | P | OK |
| 10 | 156–167, 239 | Coprimality and step for integral positions | P | P | OK |
| 11 | 169–172, 239 | Local factors and bound (12) | P | P | OK |
| 12 | 176–182, 240 | Large common divisors | P | P | OK |
| 13 | 184–203, 240 | Double averaging, Euler factors and sum over offsets | P | P | OK |
| 14 | 22–26, 64, 125–129, 203, 241 | Theorem 1 part 3, second moment for far hits | P | P | OK |
| 15 | 20, 207–213, 241 | Theorem 1 part 1, incidence on small sets | P | P | OK |
| 16 | 215–219, 242–246 | Agreement, exponential sums and segment transfer | P | P | OK |
| 17 | 21, 215–221, 248 | Theorem 1 part 2, large radicals and smooth parts | P | P | OK |
| 18 | 223, 250 | Corollary 2, boundedly many lines per block | P | P | OK |

## Findings

### Negative pass

**Analytic inputs.** The upper sieve allows a translated interval and arbitrary sets of at most two forbidden residues at the sieving primes. In (2), $s\mid M$ ensures $(s,t)=1$ for every divisor in the expansion. The bound for the large-divisor tail uses both $Y/t$ and the endpoint error $1$ per divisor. The latter costs $O(\log T)$ by the finite size cutoff on $y$. Below $\sqrt Y$ the sieve reaches $Y^{c_0/2}\ge(\log T)^5$, so the prime factors of $N'$ above this cutoff contribute a bounded product. The two errors are absorbed by $Y/w_M(N)$, using $w_M(N)\ll\log\log T$ and $Y\ge D_0$. The bound for the finitely many small prime powers in the divisor estimate depends only on $\epsilon$.

**Translated strips and the split.** The four classes in line 58 include both signs and both denominator ranges. The pointwise Cauchy–Schwarz inequality pays for every omitted cross term. Pigeonholing to $\lfloor P/B\rfloor$ and reducing the fraction preserves (3). In each retained class the two signed slope parameters are positive with the required scales. The sign restriction is relevant for positions between different intercepts.

The following example verifies line 28. Put $Y=T^{3/4}$. Choose a fixed large $F$ so that the estimate $\sum_{p\le x}(\log p)/p=\log x+O(1)$ gives a positive lower bound for that weighted sum on both $[Y,FY]$ and $[4FY,4F^2Y]$. Each interval contains a subset in one dyadic block of cardinality $\gg_F Y/\log Y$. Some difference $q-p=h$ occurs $\gg_F Y/(\log Y)^2$ times by counting the possible differences. Take $J=L=\lfloor T/(10F^2Y)\rfloor$, both slopes zero, $b_P=Jh$, $b_Q=0$ and the lifts equal to their intercepts. These pairs meet at $i=Jq$ in the window and at distance at least a fixed positive multiple of $T$ from either intercept. For large $T$ the width $2C$ permits only this one difference on the translated strip. At the origin the only possible difference is zero and the blocks are disjoint.

**Determinants.** The center of the interval in (5) can be far from zero, so $m\ne0$ gives no lower bound on $A\lambda$. Keeping the actual dyadic scale $D$ below one gives the valid progression length $O(A/D)$. From $1\le u\ll HD$ and $1\le v\ll KD$ we get $D\gg\max(1/H,1/K)$, so even the longest progression here has length $O(T)$. A zero determinant would force $p\mid u$ by $p\ne q$, contradicting $u<p$. The charge in line 129 is safe. For nonzero $m$, reduction at the divisors of $u$ and $v$ gives $(m,uv)=1$. Thus (7) needs only one $\log\log T$ factor. For $D\ge D_0$, (2) cancels $w(uv)$ and each pair $(j,k)$ is assigned just once.

**Small scales.** In the class-count product at line 111 the cross term $(U/d)(dD/A)$ is $UD/A=o(U/B)$, while $UB/P=DB/A=o(1)$. This proves the claimed $O(1+U/B)$ bound even for $d<U$. If $U\ge B$, ordering the distinct positive $u$ shows that the sum of their inverse square roots is $O(\sqrt{U/B})$. After summing over $v$ and using the multiplicity from $ju-kv$, multiplication by $1+1/D$ in (7) costs at most a constant times $KH(D_0^2/B+D_0/\sqrt B)$. The definition of $B$ absorbs the scale count and the remaining logarithm. The other denominator gives the same saving for $V\ge B$. If both are smaller, the unrestricted vector count cancels $1/D$ and the ratio $U/V=P/Q$ bounds the gap in block indices. The combined cost over $O(\log T(\log B)^2)$ exceptional choices is $o(T)$.

**Rational slopes and divisibility.** The integers $c,c'$ are units modulo $d,e$ because $m,l$ are units there and the selected primes exceed both denominators. The cost of the $c$ range is $O(F\varphi(d))$ by covering with complete periods. For $F$ bounded the block length suffices to bound the $p$ range. Otherwise the slope error is nonzero and the inequality defining $c$ gives length $O(P/F)$. The same facts hold on the other block. A zero $W$ would give $p\mid dlq$ with $p\ne q$ and $p>|dl|$, impossible for large $T$.

**The step between solutions.** Write $m=gu$, $l=gv$. Then $(g,de)=1$ and $(eu,dv)=t$ because $(u,d)=(v,e)=(u,v)=1$. The primitive homogeneous step before checking the position is $(dv/t,eu/t)$. Its increment in $i$ is $guv/t$. Since $t$ is coprime to $guv$, integral positions require multiples of $t$ steps. The resulting step $(dv,eu)$ gives length $O(Ag/(de\max(F,G)))$ in the progression parameter. This factor of $t$ matters when the two denominators coincide.

**Local sieve factors.** At a prime dividing just one denominator, at least one form has a nonzero leading coefficient. At a prime dividing both, both forbidden classes may be lost. The product $w(d)w(e)$ covers the entire loss because $((\ell-1)/(\ell-2))^2\ge\ell/(\ell-2)$ for odd $\ell$. Outside $de$, a prime dividing $u$ or $v$ cannot divide $Z$. For instance, reduction of $eup-dvq=tZ$ at a prime of $u$ would otherwise force that prime to be $q$, which exceeds $|u|$. The two roots coincide outside $deuv$ exactly at the primes dividing $Z$. Thus only the part of $w(Z)$ away from $de$ is needed.

**Averaging.** For each fixed $m,c,c'$ the equation gives $l=(emp-W)/(dq)$. Varying $p$ and $q$ over their allowed intervals changes this by $O(eH(1/F+1/G))$. For small $g$ both parameter intervals for $u,v$ have lengths bounded below by a positive power of $T$ after enlarging to these upper bounds. Integer progressions in reduced residue classes modulo $d,e$ admit the same divisor expansion as the determinant intervals. Only divisors coprime to the step contribute, and primes of $Z$ outside $de$ forbid one class each. The two savings leave one inverse factor of the weight on $Z$ outside $de$. The products $\max(F,G)\min(F,G)=FG$ and $\varphi(d)w(d)\ll d$ cancel the ranges and the two denominator losses. The local sum at an odd prime of exponent $a$ outside $de$ is
$$
 \frac{1-\ell^{-a}}{(1-1/\ell)w(\ell)}+\ell^{-a}
 \le1
$$
since $(1-1/\ell)^{-1}/w(\ell)=1-(\ell-1)^{-2}$. The factor at two is at most two. This bound is uniform in the nonzero value of $W$.

**Large divisors.** In any nonempty range $g\ll\min(dK,eH)$, so the upper bounds $O(dK/g)$ and $O(eH/g)$ absorb possible endpoint errors. Their product times $O(Ag/(de))$ is $O(T/g)$. For each $c,c'$ the allowed $g$ divide a fixed nonzero integer of polynomial size. The divisor bound with sufficiently small fixed exponent absorbs the polylogarithmic number of offsets and block pairs.

**Second moment and small sets.** The diagonal costs $O(T)$ by the fixed-window prime sums. There are $O((\log T)^2)$ block pairs for the ordinary estimates. The exceptional scales were summed over their smaller set of block pairs in §3. The common divisor tail has a power saving after summing over offsets, hence also after counting blocks. These bounds prove part 3. The omitted near hits cost at most $2\eta T/p+1$ per prime, independent of the other intercepts. Take $T$ to infinity with $\eta,\delta$ fixed, then $\eta$ to zero. The endpoint ranges in the full interval have total incidence at most $T$ times their reciprocal sum plus $\pi(T)=o(T)$. Sending $\delta$ to zero proves part 1.

**Transfer to radicals.** The [audit of the common-intercept proof](skeptic-large-prime-lines-2026-12-26.md) checks the precise rational agreement and complete-sum inputs used in §§4–7 there. I checked the transfer against that proof. First choose $\delta$ in terms of $\kappa$ to retain half the reciprocal mass. The smaller fixed exponent interval in its §4 inherits part 1 by restriction, giving the required vanishing of the mixed expectation. Each changed lift in §5 uses only its own block's intercept. Its rounding error is at most $p/2=o(T)$ and the variation term at most $T/16$. Each block therefore still has $O_C(P/\lfloor\sqrt P\rfloor)$ segments with step at most $\sqrt T$ and polynomial coefficient height. Admissibility is uniform in those coefficients. The completion estimate in §6 and fourth moments in §7 use one segment at a time, followed by the same sum over assigned primes and blocks. The positive lower bound for the weighted count on the exceptional set contradicts the vanishing mixed expectation. The squarefree kernel of a smooth part recovers its radical.

### Positive pass and underclaims

The [progression criterion](../progression-criterion.md) handles a different prime range. The common-intercept theorem has an extra restriction which Theorem 1 removes. I checked the project proof inventory for a result dispensing with the line condition altogether and found no support for upgrading V14. The extension to a fixed number $L$ of lines is now included in Corollary 2. Each index across all blocks defines one subfamily to which Theorem 1 applies, allowing empty blocks. Summing the $L$ small-set estimates proves part 1, and the pointwise square of the sum is at most $L$ times the sum of squares for part 3. A subfamily of mass at least $\kappa/L$ supplies part 2. No label upgrade remains.

## Scope conflation

The second moment is for hits far from each assigned intercept and within a fixed interior exponent range. The endpoint argument uses first moments and extends parts 1 and 2. The proof depends on a fixed error bound and a fixed bound on the number of lines.

## Weasel words

No unsupported transition or hedge found.

## Lean sorry graph

The target makes no Lean-backed claim. The formalization entries are separate from the paper inputs.

## Label drift and required changes

The final labels at lines 18, 223 and 231–250 match the evidence. No base commit was supplied. No changes are required for certification.
