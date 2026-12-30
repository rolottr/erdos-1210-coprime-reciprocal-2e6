# Fixed roughness cutoffs for Erdős 1210

**Kernel-checked partial result.** For a positive integer $a$, write $P^-(a)$ for its least prime factor, taking $P^-(1)=\infty$. Define
$$
 U_b(n)=\sum_{\substack{1\le d<n\\d<bP^-(n-d)}}\frac1d,\qquad
 L(n)=U_1(n),\qquad
 M(n)=\max_{A}\sum_{a\in A}\frac1{n-a},
$$
where $A\subseteq[1,n)$ is pairwise coprime. For $b>1$ the terms of $U_b$ need not be mutually compatible. Even allowing *all* these terms misses arbitrarily much of $M$.

> For every integer $b\ge1$, every real $C$ and every natural $N$, some $n>N$ satisfies $M(n)>U_b(n)+C$.

See `Shifted.fixed_cutoff_gap` and `Shifted.no_fixed_cutoff` in [Tail.lean](Tail.lean). The definition `cut` uses a universal quantifier over prime divisors, so the unit is included. This also obstructs any fixed positive real multiplier by rounding it up. The [pinned question](../README.md#the-two-questions) compares $M(n)$ with $\sum_{p<n}1/p$. The theorem above does not decide it.

## Proof

1. **Residues.** A family of distances $d=n-a$ is admissible exactly when, for each prime $q$, at most one $d$ is congruent to $n\bmod q$. Any common prime divisor of two distinct reflected values divides the difference of the distances. In particular a distance counted by $L$ may always be added after any smaller compatible distances. See `dual_iff`, `shifted_eq` and `extension` in [Obstruction.lean](Obstruction.lean).

2. **Choose a prime and a residue.** Fix a prime $r>b$. Divergence of prime reciprocals and the finite partition by nonzero residues modulo $r$ give a finite set $T$ of primes in one class $t\ne0\bmod r$ with arbitrarily large reciprocal sum. Take $K\ge\max(r,N)$ covering every $rp$ with $p\in T$. Prescribe $n\equiv t\bmod r$ and $n\equiv0\bmod q$ for every other prime $q\le K$. We will take $n>K$.

3. **Keep the middle of the prefix.** Retain all distances of $U_b$ in $[br,K]$. None hits $r$. If a prime $q\le K$ divides $n-d$ for such a distance, then $q\mid d$ and $d=kq$ with $k<b$. If $k>1$, a prime divisor of $k$ is below $b$, divides both $n$ and $d$, and violates $d\ge br$ and the cutoff. Thus $d=q$. Add every distance $rp$ for $p\in T$. Its only prime hit through $K$ is $p$. The competing distance $p$ would hit $r$, so cannot be retained. By the difference argument, these distances are compatible. We charge the possible loss over the entire range $d<br$, including $d=1$ when $t=1$. Adjoin every distance $d>K$ of $L$. The prefix gain over $U_b$ is at least
   $$
     \frac1r\sum_{p\in T}\frac1p-H_{br-1}.
   $$
   See `combined_compatible`, `one_exception_gain`, `heavy_class` and `prefix_gap`.

4. **Choose an endpoint with small tail loss.** Put $P=K\prod_{q\le K,\ q\ {\rm prime}}q$. Choose $0\le a<P$ meeting the prescribed congruences by CRT. Average over $n=a+(j+1)P$, $0\le j<P$, so $K<n\le2P^2$. The whole range $K<d\le bK$ costs at most $b$, and $d\ge n/2$ costs at most 2. A remaining distance in $U_b\setminus L$ has a least prime $q\mid n-d$ with $d/b<q\le d$. Since $n-d>d$, it is composite and $K<q\le2P$. The fraction of endpoints satisfying $n\equiv d\bmod q$ is at most $1/q+1/P\le3/q$. For $d>bK\ge b^2$, Chebyshev's bound on the sum of prime logarithms gives
   $$
     \sum_{d/b<q\le d,\ q\ {\rm prime}}\frac1q
       \le\frac{2b\log4}{\log d}.
   $$

5. **Sum the probabilities.** Every remaining distance must be coprime to every $m\le K$ with $r\nmid m$. This necessary condition is independent of $j$. On the product of these distances and multipliers, $(d,m)\mapsto dm$ is injective by coprimality across the two sets. The multipliers carry at least $H_K/2$ harmonic mass. Since $m\le d$, we have $\log(dm)\le2\log d$, whence
   $$
      \sum_{d\ {\rm eligible}}\frac{1}{d\log d}
        \le \frac4{H_K}\sum_{u=3}^{2P^2K}\frac1{u\log u}
        \le 4(1+\log12+|\log\log2|).
   $$
   The last bound uses telescoping log differences and $P\le K4^K$. Thus some endpoint loses at most $b+2+24b\log4(1+\log12+|\log\log2|)$ in the tail. This bound is independent of $T$ and $K$, so the arbitrary gain in step 3 proves the theorem. See `eligible_cost`, `medium_bound`, `hits_card`, `sum_penalty`, `one_endpoint` and `tail_decomposition`.

For $b=1$, [Koch, §§1, 5 before (23)](https://zenodo.org/records/25666844) already gives the saturated prefix and monotone gain that imply unbounded loss. See also [Li, (1.5)–(1.7)](https://arxiv.org/abs/2606.17955v2) on $L$ and a growing multiplier. The [variable-cutoff argument](VariableCutoff.md) is a separate, unreviewed extension.

## Verification

Run [the verification script](../verify_lean.sh) from the repository root after installing the [pinned dependencies](../README.md#verification). The kernel replay covers both local modules. [Audit.lean](Audit.lean) lists the 28 declarations checked separately for axiom dependencies. These proofs establish partial results only. The [finite checks](../gate0/README.md) run independently.
