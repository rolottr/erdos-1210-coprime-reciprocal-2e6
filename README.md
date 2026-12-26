# Erdős Problem #1210: Dual-Verified Certification of $D(n) < 1$ for All $7 \le n \le 2{,}000{,}000$

**Status of Erdős Problem #1210:** Open (`erdosproblems.com/1210`). This repository establishes a **partial (finite-range) dual-verified computational result** certifying $D(n) < 1$ for every $7 \le n \le 2{,}000{,}000$ using 100% outward-rounded fixed-point integer Lagrangian dual certificates. Because **`backlands420`** had already reached **$n \le 300{,}000$** a few hours earlier (building on `backlands420`'s earlier $n \le 100{,}000$ submission `72xnjh`), the range $[7, 300{,}000]$ is an independent confirmation and **$(300{,}000, 2{,}000{,}000]$** is the newly certified range (extending past $300{,}000$ by $6.67\times$, and past the Erdős Problem a Day working report at $n \le 1{,}000$ by $2{,}000\times$).

## Problem Statement

For $n \ge 2$, let $M(n)$ denote the maximum of $\sum_{a \in A} \frac{1}{n - a}$ over all pairwise coprime sets $A \subseteq [1, n)$, and define

$$D(n) := M(n) - \sum_{p < n} \frac{1}{p}.$$

Erdős Problem #1210 asks whether $D(n) \le O(1)$ uniformly for all $n$.

## Main Result

Using two independent outward-rounded integer fixed-point Lagrangian dual engines (`SCALE = 2^{60}` and `SCALE = 2^{56}`), we certify unconditionally:

- $D(n) = 1$ at $n \in \{2, 3, 4, 6\}$, and **$D(n) < 1$ for every integer $7 \le n \le 2{,}000{,}000$** (`0` alerts across all $1{,}999{,}994$ integers in both engines), independently confirming `backlands420` through $300{,}000$ and newly certifying the range **$(300{,}000, 2{,}000{,}000]$**.
- **Certified upper bounds (not exact $D(n)$ maximization across all $n$):** Engine A's largest **certified upper bound** on $[7, 2{,}000{,}000]$ is **$D(204) \le 0.969539$** at $n = 204$ (note that `0.969539` is presented here strictly as Engine A's certified dual upper bound, matching the exact value reported by `backlands420` in `erdosproblemaday.com/submission/72xnjh`; **Engine B's largest certified upper bound sits at a different integer, $D(294) \le 0.978538$ at $n = 294$**).
- Above $10^5$, Engine A's largest certified upper bound is $D(n) \le 0.884269$ at $n = 102{,}264$ (Engine B: $0.915240$ at $n = 102{,}264$); above $10^6$, Engine A's largest certified upper bound is $D(n) \le 0.843062$ at $n = 1{,}108{,}854$ (Engine B: $0.877536$ at $n = 1{,}108{,}854$).

## Exact Mathematical Reduction ($\sqrt{n}$ Composite Cutoff + Dyadic Prime Tail)

For any non-negative dual weights $z_p \ge 0$ on primes $p < n$, pairwise coprimality of $A \subseteq [1, n)$ implies every prime $p$ divides at most one $a \in A$, hence

$$D(n) \;\le\; \frac{1}{n - 1} + \sum_{p < n} \left(z_p - \frac{1}{p}\right) + \sum_{S} \max\!\left(0,\; \frac{1}{n - a^*(S)} - \sum_{p \in S} z_p\right),$$

where $S$ ranges over non-empty prime supports below $n$ and $a^*(S) = \max\{a < n : \operatorname{rad}(a) = \prod_{p \in S} p\}$.

Fixing a rational floor $c = \text{num}_c / \text{den}_c \in (0, 1]$ and setting $z_p = \frac{1}{n - p}$ for $\sqrt{n} < p < n$ and $z_p \ge \max\!\left(\frac{1}{n - m_p},\; \frac{c}{p}\right)$ for $p \le \sqrt{n}$ (where $m_p$ is the largest prime power $p^e < n$):
1. **Zero singleton excess:** every prime-power support $S = \{p\}$ has $\frac{1}{n - a^*(S)} - z_p \le 0$.
2. **Exact $\sqrt{n}/c$ composite cutoff:** every composite $a = n - k$ with $k \ge \lfloor \sqrt{n}/c \rfloor + 1$ has smallest prime factor $p_{\min}(a) \le \sqrt{a} < \sqrt{n}$, so $\sum_{p \mid a} z_p > z_{p_{\min}} \ge c/\sqrt{n} \ge 1/k$, contributing **provably zero** excess.
3. **Active-item pruning:** because coordinate ascent only increases $z_p$, any composite with initial slack $\le 0$ stays $\le 0$ permanently and is discarded immediately.
4. **Outward-rounded dyadic prime tail:** $\sum_{\sqrt{n} < p < n} \frac{1}{n-p}$ is summed directly for $n - p \le W_0$ and bounded rigorously above on $(\sqrt{n}, n - W_0)$ via exact prime counts $\pi[R] - \pi[L-1]$ times $\lceil \text{SCALE} / (n - R) \rceil$ on dyadic blocks. All positive terms round up (`ceil`) and subtracted $1/p$ terms round down (`floor`).

## Dual Independent Implementations

| Metric | Engine A (`src/engine_a.cpp`) | Engine B (`src/engine_b.cpp`) |
|---|---|---|
| Integer fixed-point scale | $2^{60}$ | $2^{56}$ |
| Factorization sieve | SPF sieve | LPF sieve |
| Initial floor $c$ | $1/5 = 0.20$ | $1/4 = 0.25$ |
| Dyadic tail resolution | exact $\le 4096$, width $\le \text{dist}/256$ | exact $\le 8192$, width $\le \text{dist}/512$ |
| Coordinate ascent order | Ascending primes | Descending primes |
| Alerts in $[7, 2\times 10^6]$ | **0** | **0** |
| Max UB on $[7, 2\times 10^6]$ | $0.969539$ ($n = 204$) | $0.978538$ ($n = 294$) |
| Max UB on $(10^5, 2\times 10^6]$ | $0.884269$ ($n = 102{,}264$) | $0.915240$ ($n = 102{,}264$) |
| Max UB on $(10^6, 2\times 10^6]$ | $0.843062$ ($n = 1{,}108{,}854$) | $0.877536$ ($n = 1{,}108{,}854$) |
| Runtime (2 CPU cores) | $149.314\text{ s}$ | $109.923\text{ s}$ |

## Reproduction

```bash
# Fast stdlib-only deterministic verifier (< 3 seconds)
python3 verify.py
python3 verify.py --self-test

# Build and run both independent C++20 engines (N = 2,000,000)
g++ -O3 -march=native -pthread -std=c++20 src/engine_a.cpp -o engine_a
g++ -O3 -march=native -pthread -std=c++20 src/engine_b.cpp -o engine_b
./engine_a 2000000
./engine_b 2000000
```
