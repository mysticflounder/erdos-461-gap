# Math Skeptic Audit · Erdős #461 upper bound

- **Target** [docs/461/upper-bound.md](../upper-bound.md)
- **Date** 2026-12-26
- **Verdict** CERTIFIED
- **Claims audited** 8 confirmed, no label changes required. All PROVEN entries below are pen-and-paper results.

## Claim ledger

| ID | Target lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| Q | 5–11, 25, 194 | Uniform linear lower bound | CONJECTURED | OK |
| A | 23–27, 198 | Averaging bound and comparison of errors | PROVEN | OK |
| P1 | 59–63, 185, 200 | Quantitative estimate for $\vartheta$ | PROVEN | OK |
| P2 | 52–90, 186 | Prime sums, $\log H$ and $2<u<3$ | PROVEN | OK |
| P3 | 94–116, 187, 199 | Residues for all integer differences in range | PROVEN | OK |
| P4 | 120–142, 188 | Fully smooth proportion | PROVEN | OK |
| P5 | 43–48, 146–157, 189 | Theorem 2 including the strict cutoff | PROVEN | OK |
| P6 | 15–23, 161–177, 190, 194 | Theorem 1 through the cubic term | PROVEN | OK |

## Negative pass

- **Q and A.** [Pr_Huang, post 8948](https://www.erdosproblems.com/forum/thread/461#post-8948) uses a window average with error $O(W/L)=o(1/W)$. The saving in (1) tends to zero and eventually dominates both that error and the remainder of (1). Neither upper estimate settles the lower bound.
- **P1 and P2.** [Axler, Theorem 1, (1.4)–(1.5)](https://math.colgate.edu/~integers/s52/s52.pdf) and [preprint Theorem 1.1](https://arxiv.org/abs/1703.08032) give both inequalities for sufficiently large arguments. Dividing the endpoint error by $\log x$ gains the fourth power in (6). The derivative bound in line 88 gives the same precision when replacing $z$ by $L$. The revised line 64 assumes continuous differentiability, sufficient for the integral identity. The floor in $X$ contributes $O(1)$ to its logarithm.
- **P3.** Both [Green–Ruzsa, §5, Theorem 1.7](https://doi.org/10.1007/s10998-018-0270-z) and [preprint §5, Theorem 1.2](https://arxiv.org/abs/1712.02108) contain the quadratic construction. The present proof covers $Q>d$ by bounding $|i-x_d|<T$ before counting signed indices. It never divides by $d$ modulo an auxiliary prime. Since $Q$ is squarefree and odd, the product count is $Q/H$ even when $d$ shares factors with $Q$. The bound in line 114 uses $T/Y>1$ and $T/Q\ge1$.
- **P4.** The events are indexed by distinct primes, so squares need no extra event. The diagonal is inserted only in the reciprocal sum. Throughout the outer sum $2X/p\ge Y$, giving uniform control of floor discrepancies and prime reciprocals. The weight in line 142 decreases to zero with variation $\log(u-1)\le\log 2$.
- **P5.** The averaging interval consists of whole windows. For $p\le Y$ the original valuation lies strictly below the imposed exponent. For $Y<p<T$ divisibility forces $i\equiv r_p\bmod p$. A prime equal to $T$ is excluded. Charging the union and the original smooth positions separately remains valid even when they intersect.
- **P6.** Independently differentiating the integral gives $R'(w)=(\log(w-1)-1)/w$ on $(2,3)$. At $w=2+v$ this is $-1/2+3v/4-5v^2/8+O(v^3)$. Integration and substitution of lines 163–165 give the cubic coefficient $-h-h^2/4+h^3/24$, as stated.

## Positive pass

Theorem 2 retains the sharper $O(1/L)$ estimate with exact parameters. Lemma 4 already covers composite differences. Lines 191–192 track outstanding formalizations separately and supply no premise for the paper proof.

**Optional corollary (PROVEN, pen and paper).** Line 23 states “In particular, every sufficiently large $T$ admits a window with fewer than $(1-\log 2)T$ distinct labels.” Lines 155–157 give infinitely many such windows for each sufficiently large $T$. Adding any nonnegative multiple of $D$ to one positive solution for $n+1$ preserves every congruence and the same label bound. This can be stated alongside the minimum bound without changing it.
