# How slowly can the multiplier grow?

**Prose argument, unchecked.** No Lean verification or independent review of this extension. Symbols follow the [fixed-cutoff theorem](README.md). The [finite probes](../gate0/cutoffs/verify.py) test individual steps only.

Let $g:\mathbb N\to[1,\infty)$ and
$$
 U_g(n)=\sum_{1\le d<n,\ d<g(d)P^-(n-d)}1/d .
$$
I obtain $\sup_n(M(n)-U_g(n))=\infty$ if $g(d)=o(\log\log d)$, without monotonicity. For comparison, a nondecreasing $g$ with $\sum_p1/(pg(p))<\infty$ gives $M(n)\le U_g(n)+O_g(1)$. Indeed each omitted distance has its own least prime $p$ and $d\ge pg(d)\ge pg(p)$. This sufficient condition holds for $g(d)=(\log\log d)^{1+\epsilon}$ at large $d$ by Mertens' estimate for prime reciprocals and partial summation. The two arguments leave the scale $g(d)\asymp\log\log d$ open.

## A prefix with many exceptional primes

Let $K\to\infty$, $Y=\log\log K$ and
$$
 B=\left\lceil\max\left(\sqrt Y,\max_{1\le d\le K}g(d)\right)\right\rceil.
$$
Then $B\to\infty$ and $B=o(Y)$, by splitting off any fixed initial segment. Let $E$ consist of all primes $B<s\le B^2$. Choose a prime $B<r\le2B$ by Bertrand's postulate. For each $s\in E$ take the residue of $n$ to be an independent uniform nonzero $t_s\bmod s$. Set the residue to zero at all other primes up to $K$. We will realize the pattern at $n>K$.

For every prime $B^6<p\le K/r$, call $p$ good when $p$ hits at least one of the classes $t_s$ and $rp$ hits none. At $r$ the latter distance is zero modulo $r$. At every other $s\in E$, the two residues are nonzero and distinct since no such prime divides $r-1$. Indeed $r-1<2B$ is even and $s>B>2$. Thus the probability of being good is
$$
 \prod_{s\in E\setminus\{r\}}\left(1-\frac1{s-1}\right)
 -
 \left(1-\frac1{r-1}\right)
 \prod_{s\in E\setminus\{r\}}\left(1-\frac2{s-1}\right)
 =\tfrac14+o(1).
$$
Here $\sum_{s\in E}1/s=\log2+o(1)$ by Mertens, and the sum of squares is $o(1)$. Since $\sum_{B^6<p\le K/r}1/p=Y-o(Y)$, some assignment gives
$$
 \sum_{p\ \mathrm{good}}\frac1{rp}\gg Y/B\ \longrightarrow\ \infty.
$$
The expectation needs no independence between distinct $p$.

Use three disjoint groups of distances through $K$.

* Take every prime distance at most $B$. For each $s\in E$, at most one such distance hits $t_s$. At any other prime through $K$ a hit requires divisibility of the distance.
* Retain every distance $B^4<d\le K$ counted by $U_g$. Its least prime exceeds $B^3$, so no exceptional prime hits it. A hit by a regular prime $q\le K$ implies $d=kq$ with $k<B$. Any prime divisor of $k>1$ would also divide $n-d$ and would be below $B$, impossible. Thus $d=q$ in case of a hit.
* Add $rp$ for good $p$. Its only hit through $K$ is at $p$. In particular $rp$ is excluded from $U_g$ because $g(rp)\le B<r$. The distance $p$ is excluded too, because of an exceptional hit and $p>B^6$.

A repeated prime between two distinct reflected values would divide their distance difference, hence be at most $K$. This proves compatibility. Among distances $d\le B$, all sufficiently large composites have a prime divisor at most $\sqrt d$ dividing $n-d$, so are excluded from $U_g$ since $g(d)\le\sqrt d$ eventually. The omitted sum here is $O_g(1)$, including the possible distance 1. In $B<d\le B^4$, every eligible $d$ avoids all primes at most $\sqrt B$ by the same cutoff. Multiplication by $m\le\sqrt B$ is injective on the set of pairs $(d,m)$, as every eligible $d$ is coprime to every such $m$. Their harmonic mass in $d$ is at most $H_{\lfloor B^{9/2}\rfloor}/H_{\lfloor\sqrt B\rfloor}=O(1)$. This completes the prefix estimate.

## Controlling the rest without a loss depending on B

Add every $d>K$ of $L$, which is compatible by the difference argument. Use $P=K\prod_{q\le K,\ q\ {\rm prime}}q$ and the uniform progression $n=a+(j+1)P,\ 0\le j<P$, where $0\le a<P$ represents the chosen pattern. In particular $n\le2P^2$.

Call $d>K$ eligible if it avoids all prime factors at most $\sqrt K$ outside $E$. This is necessary for $U_g$ since $g(d)\le d^{1/4}$ for large $K$. The multipliers $1\le m\le\sqrt K$ avoiding $E$ have total harmonic mass at least
$$
 \left(1-\sum_{s\in E}1/s\right)H_{\lfloor\sqrt K\rfloor}\gg\log K.
$$
Indeed the mass lost to the multiples of each $s$ is at most $H_{\lfloor\sqrt K\rfloor}/s$. The same injective product argument shows that eligible distances up to $Z\ge K$ have harmonic mass $O(\log(ZK)/\log K)$. The range $K<d\le K^4$ thus costs $O(1)$, and $d\ge n/2$ costs at most 2.

For $d>K^4,\ 2d<n$, a term of $U_g\setminus L$ requires a least prime divisor $q$ of $n-d$ with
$$
 d/g(d)<q\le d,\qquad K<d^{3/4}<q\le2P .
$$
The upper bound follows from compositeness. Since $q\nmid P$, divisibility has probability at most $3/q$. For $K^{2^i}<d\le K^{2^{i+1}}$, $i\ge2,\ d\le2P^2$, Chebyshev's bound on each dyadic interval of primes gives
$$
 \sum_{d/g(d)<q\le d}\frac1q
 \ll\frac{1+\log g(d)}{\log d}
 \ll\frac{1+\log\log K}{2^i\log K}.
$$
The sum here is over primes. We used $P\le K4^K$ and $g(d)\le\log\log d$ eventually. Each block has eligible harmonic mass $O(2^i)$. Only $O(1)$ blocks meet $P^{1/4}<d\le2P^2$, so the crude divisibility probability suffices there.

For $d\le P^{1/4}$, use the stronger upper bound $O(1/(q(1+i)))$ on the probability that $q$ is *least*. To see this, put
$$
 S=\sum_{K<s\le d^{1/4},\ s\ {\rm prime}}{\bf1}_{s\mid n-d},
 \qquad
 \mu=\sum_{K<s\le d^{1/4},\ s\ {\rm prime}}1/s .
$$
For $i$ above an absolute constant, $\mu\gg1+i$ by Mertens. For $q$ and up to two distinct auxiliary primes $s$, simultaneous divisibility holds with probability the reciprocal of their product plus $O(1/P)$, by CRT on the $P$ consecutive indices. Expanding the centered square now yields
$$
 \mathbb E[{\bf1}_{q\mid n-d}(S-\mu)^2]\le
 \frac{\mu}{q}+O(d^{1/2}/P).
$$
In the main term the cross terms cancel and each diagonal contributes at most $1/(qs)$. The total error uses at most $d^{1/4}$ auxiliary primes and $\mu\le d^{1/4}$. It is $O(1/q)$ because $q\le d\le P^{1/4}$. A least prime $q$ forces $S=0$. Dividing by $\mu^2$ proves the stronger bound, using $3/q$ for the finitely many smaller indices.

All relevant $i$ are $O(\log K)$ since $d\le 2P^2$. The expected loss on $d>K^4,\ 2d<n$ is therefore
$$
 \ll \frac{1+\log\log K}{\log K}
 \left(1+\sum_{2\le i\ll\log K}\frac1{1+i}\right)=o(1).
$$
Hence some endpoint has bounded total tail loss. Together with the unbounded prefix gain this gives the claimed obstruction. As in the fixed case, there is no comparison here between $U_g$ and the full prime benchmark.
