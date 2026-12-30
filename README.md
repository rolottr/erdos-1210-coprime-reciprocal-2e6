# Erdős #1210 · Coprime sets and shifted reciprocal sums

**v0.2.0 · Nicolas Fernando Martini** (<nmartini.dev@gmail.com>)

**Both [upstream questions](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1210.lean) remain open** as of 30 December 2026. This release adds a Lean proof that every fixed roughness cutoff misses arbitrarily much of the optimum. The existing two-engine certification of $D(n)<1$ for $7\le n\le 2{,}000{,}000$ is unchanged.

## The two questions

Write $P(n)=\sum_{p<n}1/p$ over primes. For a finite pairwise coprime set $A$ of positive integers below $n$, put

$$M(n)=\max_A \sum_{a\in A}\frac{1}{n-a},\qquad D(n)=M(n)-P(n).$$

1. **Leftward, 1980.** Does a single real constant $C$ satisfy $M(n)\le P(n)+C$ for every natural $n$?
2. **Rightward, 1977.** Does a single real constant $C$ satisfy $\sum_{n<q\le m,\ q\text{ prime}}1/(q-n)<P(m-n)+C$ for every pair of naturals $n<m$?

See the [problem page](https://www.erdosproblems.com/1210) and the [formal statements](https://github.com/google-deepmind/formal-conjectures/blob/4679f3b8fc7b14b9fd3bc0a775e8847774225aca/FormalConjectures/ErdosProblems/1210.lean). Neither implication between the questions is assumed.

## What the Lean proofs establish

For $a>1$ let $P^-(a)$ be its least prime factor and put $P^-(1)=\infty$. For an integer $b\ge1$ set

$$U_b(n)=\sum_{\substack{1\le d<n\\d<bP^-(n-d)}}\frac1d.$$

**Full-interval loss.** For every fixed $b\ge1$, real $C$ and natural $N$, there is an $n>N$ with

$$M(n)>U_b(n)+C.$$

The sum includes every qualifying distance through $n-1$, even when the reflected values are incompatible. The proof constructs a gain on a prefix by prescribing residues and bounds the average loss on the remaining distances. See `Shifted.fixed_cutoff_gap` and `Shifted.no_fixed_cutoff` in [Tail.lean](lean/Tail.lean) and the [proof guide](lean/README.md). The difference $P(n)-U_b(n)$ could absorb that gain, so the construction gives no unbounded positive excess over $P(n)$.

Two further results in [Obstruction.lean](lean/Obstruction.lean) clarify the role of primes.

- `Shifted.prime_specialization` takes all primes below $n$ as $A$. The leftward conjecture would give $f(n)=\sum_{p<n}1/(n-p)\le P(n)+C$. [Erdős #950](https://www.erdosproblems.com/950) asks, among other things, for the stronger estimate $f(n)=o(\log\log n)$.
- `Shifted.common_endpoint` uses $n=(K+1)!-1$ for every $K\ge4$. For **all** $X\le K$ at that same endpoint, the weights $1-\lambda(d+1)$ satisfy an exact divisor-sum identity for every $1\le q\le X$. On the distances counted by $U_1$ through $X$, the weighted harmonic sum is at least $2\sum_{p\le X+1}1/p$. Here $\lambda$ is the Liouville function. These weights take values zero and two, so this model does not settle the unweighted question.

For $b=1$, the prefix calculation and monotonicity in [Koch, §§1 and 5, before (23)](https://zenodo.org/records/25666844) already imply unbounded loss. See also [Li, (1.5)–(1.7)](https://arxiv.org/abs/2606.17955v2) on the self-rough sum and a growing multiplier. The [variable-cutoff note](lean/VariableCutoff.md) is an unchecked extension outside the formal results.

## Finite certification

The [Erdős Problem a Day report](https://erdosproblemaday.com/report/1210) keeps the largest representative of each prime support, derives an exact positive-gain packing formula and computes the optimum through $1{,}000$. Subsequent finite work includes [David Balsa through 10,000](https://erdosproblemaday.com/submission/ou0tw4) and backlands420 through [100,000](https://erdosproblemaday.com/submission/72xnjh) and [300,000](https://erdosproblemaday.com/submission/q65xuz). The [two-million certification](https://erdosproblemaday.com/submission/x65jbv) independently confirms the overlapping range and extends the bound through $2{,}000{,}000$.

Both engines certify $D(n)<1$ throughout $7\le n\le2{,}000{,}000$. Exact small cases give equality at $n=2,3,4,6$ and strict inequality at $n=5$. The table below reports dual upper bounds **rounded to six decimal places for display**. The strict comparison uses the full fixed-point integers. The maxima of those bounds need not occur at the maximizer of $D(n)$.

## Exact Mathematical Reduction ($\sqrt{n}$ Composite Cutoff + Dyadic Prime Tail)

For any non-negative dual weights $z_p \ge 0$ on primes $p < n$, pairwise coprimality of $A \subseteq [1, n)$ implies every prime $p$ divides at most one $a \in A$, hence

$$D(n) \;\le\; \frac{1}{n - 1} + \sum_{p < n} \left(z_p - \frac{1}{p}\right) + \sum_{S} \max\!\left(0,\; \frac{1}{n - a^*(S)} - \sum_{p \in S} z_p\right),$$

where $S$ ranges over non-empty prime supports below $n$ and $a^*(S) = \max\{a < n : \operatorname{rad}(a) = \prod_{p \in S} p\}$.

For a rational $0<c\le1$, use $z_p=1/(n-p)$ for $\sqrt n<p<n$. For $p\le\sqrt n$ take $z_p\ge\max(1/(n-m_p),c/p)$, where $m_p$ is the largest power of $p$ below $n$.

1. Every prime-power support has zero excess by the choice of $z_p$.
2. If $a=n-k$ is composite, its smallest prime factor $s$ satisfies $s\le\sqrt a<\sqrt n$. For $k>\sqrt n/c$ we have $\sum_{p\mid a}z_p\ge z_s\ge c/s>1/k$. In the code, $s\le\lfloor\sqrt n\rfloor$ also justifies using the integer square root to form the cutoff.
3. The updates only increase $z_p$. Once a support has nonpositive excess, it can be discarded.
4. For primes above $\sqrt n$, the engines sum the closest terms individually. Each remaining block $[L,R]$ contributes at most $(\pi(R)-\pi(L-1))\lceil\mathrm{SCALE}/(n-R)\rceil$ in scaled units. The positive reciprocal terms round up and the subtracted prime reciprocals round down.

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

## Verification

Run the following from the repository root with Bash, Python 3.10+ and [Elan](https://github.com/leanprover/elan). The Python checks require only the standard library.

```bash
sha256sum -c SHA256SUMS
python3 verify.py
python3 verify.py --self-test
./verify_gate0.sh
(cd lean && lake exe cache get)
./verify_lean.sh
```

- The original Python verifier checks exact optima through 45, dual bounds through 500 and seven larger or boundary cases. To reproduce the **entire** range run both C++20 engines below. Check for `alerts=0 fallbacks=0` in each summary.
- [Gate 0](gate0/README.md) runs two independent sets of finite checks, compares the results with their manifests and confirms that planted errors are rejected. The self-tests deliberately print `VIOLATION` before the positive controls pass.
- The [Lean project](lean/) pins Lean 4.34.1 and Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The script builds both modules, replays their declarations with `leanchecker` and checks the [28 named results](lean/Audit.lean) for exactly `propext`, `Classical.choice` and `Quot.sound`. The Lean proof is independent of the finite computations.

```bash
g++ -O3 -march=native -pthread -std=c++20 src/engine_a.cpp -o engine_a
g++ -O3 -march=native -pthread -std=c++20 src/engine_b.cpp -o engine_b
./engine_a 2000000
./engine_b 2000000
```

The [Apache 2.0 license](LICENSE) covers the v0.2.0 additions.
