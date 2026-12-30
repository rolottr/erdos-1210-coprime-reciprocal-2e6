# Gate 0 · Finite checks

Run `./verify_gate0.sh` from the repository root. Both scripts use Python's standard library. The wrapper compares each result and its script hash with the corresponding `constants.json`. It expects exit 10 and a violation message for each negative test, then checks the positive controls.

## [Cutoff tests](cutoffs/verify.py)

The script enumerates subsets of positive distances below $n$ for $1\le n\le14$. The 1,403 admissible cases test the equivalence of pairwise coprimality and residue uniqueness, least-factor charging, extension by later self-rough distances and the saturated prefix bound.

It also tests 88 two-exception and 108 one-exception residue patterns, 586 medium-prime counts and 36 progression endpoints. The weighted parity checks use all divisors $1\le q\le X\le96$ at a single endpoint. Additional finite probes cover 24 residue profiles for the [unchecked variable-cutoff argument](../lean/VariableCutoff.md).

## [Rational witnesses](witnesses/verify.py)

- Matching primal and dual values certify the exact optimum at $n=6,30,54,60,120,204,210,294$. At $2310$ and $30030$ the script uses uncompressed dual bounds. Floating-point logarithms select candidate weights. The validity checks use exact rational arithmetic.
- At $n=1328$ a feasible half-integral vector beats a particular feasible integer vector, which beats the greedy set. These comparisons alone do not prove an integrality gap or optimality of either vector.
- At $n=30030$, both scripts check that adding the prime distances through 13 gains $40361/30030$ over $U_1(n)$. This gain is measured against the self-rough sum. It gives no lower bound of that size on $D(n)$.
- The script checks two residue constructions through $K=100000$, concrete coprimality at $32032,40040,50050$ and the weighted parity identities for prime divisors at $X=100,1000$.
- For the rightward question the difference at $(n,m)=(1,3)$ is $3/2$. This single example forces $C>3/2$. A separate 27-element subset of $[1,100]$ has a residue class with at most one hit for each prime up to 100. Its harmonic sum exceeds $P(100)+1$. This sieve example does not certify a counterexample to either question.

The decimals in the witness manifest are rounded for display. The proof of the fixed-cutoff theorem does not depend on these tests.
