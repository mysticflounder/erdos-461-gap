# Math Skeptic Audit · Erdős #461 local images

- **Target** [docs/461/local-images.md](../local-images.md)
- **Date** 2026-12-26
- **Verdict** CERTIFIED
- **Claims audited** 10 confirmed in the final text. All PROVEN entries are pen-and-paper results.

## Summary

The two passes support promotion of the five obligations in the draft. The revised definitions take $T$ sufficiently large and $Q$ positive. The main checks were the polynomial identity at repeated roots, the cost of changing the low digit and the conditioning on slope residues. The two further estimates below use the same local argument. The original uniform lower bound remains CONJECTURED.

## Claim ledger

| ID | Target lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| Q | 5–11, 21, 272 | Uniform lower bound in the question | CONJECTURED | OK |
| L1a | 44–70, 266 | Ordered pair count and existence of the auxiliary polynomial | PROVEN | OK |
| L1b | 72–95, 266 | Divisibility, specialized quotient and identity (5) | PROVEN | OK |
| L1c | 44–52, 97–112, 266 | Triple slopes force vanishing and give (3) | PROVEN | OK |
| L2a | 116–149, 267 | Conditional mean and cost of two matching low digits | PROVEN | OK |
| L2b | 126–130, 151–160, 267 | Triangular map inequality (6) | PROVEN | OK |
| L3a | 40, 164–178, 268 | Mean size, stability identity (7) and primes 2 and 3 | PROVEN | OK |
| L3b | 13–19, 180–191, 268 | Perturbation and full-period bound (1) for arbitrary maps | PROVEN | OK |
| L4 | 28–34, 195–223, 269 | Product formula and uniform conditional averaging in (8) | PROVEN | OK |
| L5 | 23–38, 227–260, 270, 272 | Prime estimates, cost comparison and Corollary 2 | PROVEN | OK |

## Negative pass

- **Q.** A full image can shrink when the differences are restricted. Counting images separately can also overcount their union. The bound on $B$ alone gives no lower bound on the number of distinct smooth components.
- **L1a.** The diagonal contributes $1$ to the mean and the $p(p-1)$ off-diagonal pairs contribute $(p-1)/p$. For $m\ge2$, $m(m+1)/2\le3m(m-1)/2$. For $m\ge4$, $(m-3)(m-2)/2\le m(m-3)/2$. The dimension exceeds $2p^2/81>3p^2/128$ even after the floor. The conditions use coefficients of translates, so the multiplicity count works in positive characteristic.
- **L1b.** All roots of $P_b$ lie in the base field and the order at each is $m-1$. On $S$ the imposed order at repeated points exceeds this by one. On $U$ the order from $H^2$ and $F$ is at least $2+(m-3)_+\ge m-1$. Monic division preserves the total degree bound on $G$ and specializes at every $t$. On $S$, the extra simple zero of $Y^p-Y$ leaves a zero of the quotient at repeated points. At simple points its derivative gives the sign $-1$. This proves (5) on $S$ without dividing by $G$. The degree is at most $(4/9+1/64)p<63p/128$.
- **L1c.** If $G(t,Y)$ vanishes identically, a nonzero $F(t,Y)$ would make the dividend too large in degree for the remainder. Otherwise more than $D$ triple values give an index where $G$ is nonzero. Using that same index in (5) forces equal values of $V_b$ within each triple. Cancelling the two factors of $X-t$ leaves the three products of index differences in line 103. Equality of those products gives $3(b_2-b_3)=0$, excluded for $p\ge5$. Each slope with at most $D$ triples costs at least $p/3$. The surviving slope count exceeds $D$ since $63/128-3/64-2/9>1/10$ and $p\ge5$.
- **L2a.** The carry is fixed given $a,t$. Each of the $p$ inputs at another matching digit hits the required value for one $u$. When $m=2$, Jensen gives a cost of at least $|n-2|$. For $n=2$, the only zero-cost case needs a singleton at the partner digit. A uniform target hits a singleton with probability equal to the fraction of singleton inputs there. Interchanging partners at fixed $t$ preserves the measure and bounds the exception by $\Pr(m=2,n=1)\le Z_2$. Thus $q_2\le2Z_2$.
- **L2b.** The lower bound $3-2q_1-q_2$ on $\mathbb E m$ gives $1+1/p-2q_1\le q_2$. On $m=1$ the absolute value expands as $n-3+2(3-N)_+$. Elsewhere it is $n-1$. The error terms $2Z_1$ and $2Z_2$ have disjoint supports. Applying (3) for each fixed $a$ gives (6).
- **L3a.** Same-low-digit partners have mean count $p\rho-1$ before imposing the slope condition, which costs a factor $1/p$. All different-low-digit pairs have invertible differences. Expanding $(N-3)^2/N=N-6+9/N$ now gives (7). In particular the fraction of inputs and slopes with $N\ne3$ is at most $36\eta$ because the square term there is at least $1/4$. The term $2/p$ gives $\eta\ge2/(9p)>1/6912$ for $p=2,3$.
- **L3b.** The sum of squares of a probability vector is at most its largest entry. For a changed input there are no lost collisions with unchanged inputs of the same low digit. The other lost pairs contribute at most $\varepsilon p^2(p^2-p)/p^4$ after averaging. The changed inputs themselves cost at most $2\varepsilon$. The integer inequality in line 186 only needs checking at $N=1,2$. This gives $18\eta+\varepsilon\le27\eta$ for the mean positive deficit of $N'$. The absolute deviation is twice this deficit minus $2/p$. Hence (6) gives $108\eta>1/64$, with $108\cdot64=6912$.
- **L4.** The proof rederives the small-coordinate argument in [Lemma 7 and (11)](../prime-powers.md#an-upper-bound-on-the-gain-from-counting-full-images). It uses no restriction on the digit maps. Here $\log P=O(L^{3/5}W)=o(L/W)$, so a conditioned progression has length $R\ge M/(2P)$. Each residue of a remaining coordinate occurs with probability at most $1/q+1/R\le(1+2P/\sqrt M)/q$. The mean gcd includes the diagonal. Jensen first bounds the negative log image fraction by $\log C_q$, then bounds its conditional mean. The error is $O(LP/\sqrt M)=o(1)$. No independence of the remaining factors is needed. On the selected factors the relative error $P/M$ preserves the lower bound even for a small product, and the Chinese remainder theorem gives the exact product of uniform means. Empty products cover $P=1$ and $Q=1$.
- **L5.** The higher prime powers in the central binomial coefficient cost $O(\sqrt n\log n)$ by the dyadic upper bound. The resulting two-sided estimates for $\vartheta$ bound the next prime by a constant times $z$. Thus $\lambda(L-\log Q_0)=O(1)$ and replacing $h(\pi(z)-1)$ by $\log H_0$ costs $O(W)$. Above $L^{3/5}$ the second log cost eventually exceeds $\log(3/2)$ since $\log z=W+O(1)$. The remaining square excess is at most $(\beta h-\lambda\log p)_+$ per prime. Integrating the prime count costs $O(z^{\beta/2}/W+z^\beta/W^2)$. For $k\ge3$ the bound on $\log((k+1)/2)$ leaves only $p\le\sqrt z$. Their $O(\sqrt L)$ total is absorbed since $\beta>1/2$.

## Positive pass

The full period in (1) and the interval in (2) have different hypotheses. The proof of (8) uses the coordinate bound even though the [earlier construction](../prime-powers.md#a-bound-for-the-construction) permits larger coordinates with restricted digit maps. The final labels match the supporting proofs. No Lean result or finite computation enters the argument.

**A larger constant (PROVEN, pen and paper).** In [Lemma 3, lines 44–112](../local-images.md#a-graph-over-the-prime-field), the conclusion also holds with $1/54$ in place of $1/64$. Assume $\alpha\le1/54$ and take $D=\lfloor17p/72\rfloor$. The dimension test still holds since $(17/72)^2-3/54=1/5184$. The degree in (5) is at most $(2\cdot17/72+1/54)p=53p/108$, while (4) gives $|S|\ge53p/108+1/2$. Each exceptional slope in $U$ costs at least $7p/24$. The number of remaining slopes exceeds $D$ since
$$
 \frac{53}{108}-\frac4{63}-\frac{17}{72}=\frac{289}{1512}>\frac1{10}.
$$
Lines 151–160 and 191 therefore give $\eta>1/(54\cdot108)=1/5832$. The check in line 178 also gives this for $p=2,3$. Thus (1) holds strictly with $c'=1/3+1/5832$. In (2) one may take $\beta'=\log(1/(2c'))/h$ since $2c'<1/\sqrt2$.

**Geometric mean (PROVEN, pen and paper).** For uniform slopes modulo $p^2$ one also has $\exp(\mathbb E_j\log D_{p^2}(j))>e^{1/9216}/3$. Indeed, $v-1-\log v\ge(v-1)^2/(4v)$ for $v\ge1/3$ since the difference vanishes at $1$ and has derivative $(v-1)(3v-1)/(4v^2)$. Substituting $v=N/3$ gives
$$
 \mathbb E\log N
 \le\log3-\frac{3-\mathbb E N}{3}
       -\frac1{12}\mathbb E\frac{(N-3)^2}{N}
 \le\log3-\frac34\eta .
$$
The last step uses [(7), lines 169–176](../local-images.md#arbitrary-maps-modulo-a-prime-square) and $\mathbb E N\le3$. At each slope $\log D_{p^2}(j)\ge-\mathbb E_d\log N$ by concavity. Now use $\eta>1/6912$ from the target. With the larger constant above, the same argument gives $e^{1/7776}/3$ as a strict lower bound.
