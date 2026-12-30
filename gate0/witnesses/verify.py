#!/usr/bin/env python3
"""Deterministic pure-Python exact rational verifier for Erdős #1210.

Verifies six exact mathematical claims using integer/Fraction comparisons. Floating point selects
trial dual weights and formats the displayed values. The inequalities use rational arithmetic.
  1. Exact primal == dual certification of M(n) and D(n) = M(n) - P(n) for
     n in {6, 30, 54, 60, 120, 204, 210, 294} (exact D(6) = 1, D(n) < 1 at the listed n >= 7),
     plus closed-form rational Lagrangian dual certification D(2310) < 1 and D(30030) < 1.
  2. Compare feasible fractional, integer and greedy witnesses at n = 1328.
     No claim of optimality is made for these three values.
  3. Exact verification of Obstruction 1 (M(n) - L(n) >= sum_{p <= K} 1/p)
     on primorials P_2..P_6 in {6, 30, 210, 2310, 30030}.
  4. Exact verification of Obstruction 2 (no unexpected non-{3,5}-smooth omissions from U_B
     on (Bq, K] and explicit positive crossing at B=2, r=3, q=5, K=100000, plus
     concrete pairwise-coprime full-range witness at n = 32032).
  5. Exact integer verification of Liouville parity identity for
     w(d) = 1 - lambda(d + 1) at X in {100, 1000}.
  6. Exact rational verification of er80_correction example at (n, m) = (1, 3) (3/2) and
     1-almost-admissible sieve witness F(100) - P(100) > 1 (|S| = 27 > pi(100) = 25).

Usage:
  python3 verify.py [--write-constants constants.json]
  python3 verify.py --self-test
"""
import argparse
import hashlib
import json
import math
import os
import sys
from fractions import Fraction

VIOLATION_EXIT_CODE = 10


class VerificationViolation(Exception):
    def __init__(self, label, detail):
        super().__init__(f"{label}: {detail}")
        self.label = label
        self.detail = detail


def require(cond, label, detail):
    if not cond:
        raise VerificationViolation(label, detail)


def sum_fracs(terms):
    """Exact binary-tree summation of Fractions (avoids O(N^2) denominator growth)."""
    cur = list(terms)
    if not cur:
        return Fraction(0)
    while len(cur) > 1:
        nxt = []
        n_cur = len(cur)
        for i in range(0, n_cur - 1, 2):
            nxt.append(cur[i] + cur[i + 1])
        if n_cur % 2 == 1:
            nxt.append(cur[-1])
        cur = nxt
    return cur[0]


def sieve_spf(limit):
    spf = list(range(limit + 1))
    r = math.isqrt(limit)
    for i in range(2, r + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    return spf, primes


def prime_factors(x, spf):
    res = []
    while x > 1:
        p = spf[x]
        res.append(p)
        while x % p == 0:
            x //= p
    return res


def greedy_coprime_set(n, spf):
    used = set()
    chosen = [1]
    for d in range(1, n - 1):
        a = n - d
        pfs = prime_factors(a, spf)
        conflict = False
        for p in pfs:
            if p in used:
                conflict = True
                break
        if not conflict:
            chosen.append(a)
            for p in pfs:
                used.add(p)
    return chosen


def verify_pairwise_coprime(a_set, n, spf, label):
    seen_primes = set()
    seen_a = set()
    for a in a_set:
        require(1 <= a < n, label, f"element a={a} out of [1, {n})")
        require(a not in seen_a, label, f"duplicate element a={a}")
        seen_a.add(a)
        for p in prime_factors(a, spf):
            require(p not in seen_primes, label, f"shared prime factor p={p} at a={a}")
            seen_primes.add(p)


def lagrangian_dual_ub_exact(n, z_map, spf, primes, compress_radicals=True):
    """Exact rational Lagrangian dual upper bound on M(n) for nonnegative z_map."""
    for p, zv in z_map.items():
        require(zv >= 0, "dual_nonneg", f"negative dual weight z_{p}={zv} at n={n}")
    total_terms = [Fraction(1, n - 1)]
    for p in primes:
        if p >= n:
            break
        zv = z_map.get(p, Fraction(0))
        if zv:
            total_terms.append(zv)

    if compress_radicals:
        best_a = {}
        for a in range(2, n):
            rad = 1
            x = a
            while x > 1:
                p = spf[x]
                rad *= p
                while x % p == 0:
                    x //= p
            best_a[rad] = a
        candidates = best_a.values()
    else:
        candidates = range(2, n)

    for a in candidates:
        z_sum = Fraction(0)
        for p in prime_factors(a, spf):
            z_sum += z_map.get(p, Fraction(0))
        excess = Fraction(1, n - a) - z_sum
        if excess > 0:
            total_terms.append(excess)
    return sum_fracs(total_terms)


# Compact exact rational dual overrides (default is 1/(n-p) for 2*p < n, else 0).
EXACT_DUAL_OVERRIDES = {
    6: {2: (0, 1)},
    30: {2: (13, 68), 3: (1, 3), 5: (1, 5)},
    54: {2: (25, 116), 3: (20, 261), 5: (1, 29), 7: (1, 5)},
    60: {2: (7, 44), 3: (34, 387), 5: (1, 35), 7: (1, 11)},
    120: {2: (87, 364), 3: (74, 747), 5: (76, 2525), 7: (78, 3103)},
    204: {
        2: (7981, 33908),
        3: (25906, 381465),
        5: (124, 8477),
        7: (4881, 245833),
        11: (1, 83),
        13: (1, 35),
    },
    210: {
        2: (103, 428),
        3: (134, 1287),
        5: (148, 4325),
        7: (138, 9163),
        11: (170, 4439),
        13: (1, 41),
    },
    294: {
        2: (179987, 833686),
        3: (6062, 78583),
        5: (212, 6989),
        7: (222, 8995),
        11: (230, 11111),
        13: (1, 125),
        17: (1, 5),
    },
}


def check_exact_primal_dual(spf, primes, ub_cap=Fraction(1, 1)):
    """Check 1: Exact primal == dual certification for key milestones + closed-form dual on P_5, P_6."""
    results = {}
    for n, overrides in EXACT_DUAL_OVERRIDES.items():
        ps = [p for p in primes if p < n]
        p_sum = sum_fracs(Fraction(1, p) for p in ps)
        primal_set = greedy_coprime_set(n, spf)
        verify_pairwise_coprime(primal_set, n, spf, f"primal_coprime_{n}")
        primal_val = sum_fracs(Fraction(1, n - a) for a in primal_set)

        z_map = {}
        for p in ps:
            if p in overrides:
                num, den = overrides[p]
                z_map[p] = Fraction(num, den)
            elif 2 * p < n:
                z_map[p] = Fraction(1, n - p)
            else:
                z_map[p] = Fraction(0)

        dual_val = lagrangian_dual_ub_exact(n, z_map, spf, primes, compress_radicals=True)
        require(
            primal_val == dual_val,
            f"primal_dual_eq_{n}",
            f"primal={float(primal_val):.10f} != dual={float(dual_val):.10f}",
        )
        d_val = primal_val - p_sum
        if n == 6:
            require(d_val == 1, "exact_D6", f"D(6)={d_val} != 1")
        else:
            require(d_val < ub_cap, f"bound_D_{n}", f"D({n})={float(d_val):.8f} not < {float(ub_cap):.8f}")
        results[n] = d_val

    # Closed-form rational dual certification on primorials n = 2310 and n = 30030:
    # z_p = 1 / floor(p * log(p)) for 3 <= p <= sqrt(n), z_2 = 1/4, z_p = 1/(n-p) for sqrt(n) < p < n/2.
    cf_results = {}
    for n in (2310, 30030):
        sq = math.isqrt(n)
        ps = [p for p in primes if p < n]
        p_sum = sum_fracs(Fraction(1, p) for p in ps)
        z_map = {}
        for p in ps:
            if p == 2:
                z_map[p] = Fraction(1, 4)
            elif p <= sq:
                denom = max(1, int(p * math.log(p)))
                z_map[p] = Fraction(1, denom)
            elif 2 * p < n:
                z_map[p] = Fraction(1, n - p)
            else:
                z_map[p] = Fraction(0)
        # Uncompressed dual is strictly valid and fast without radical dictionary overhead
        ub_val = lagrangian_dual_ub_exact(n, z_map, spf, primes, compress_radicals=False)
        d_ub = ub_val - p_sum
        require(d_ub < ub_cap, f"cf_dual_bound_{n}", f"UB_cf({n})-P={float(d_ub):.8f} not < {float(ub_cap):.8f}")
        cf_results[n] = d_ub

    return results, cf_results


def check_fractional_lp_1328(spf, primes, min_lp_ip_gap=Fraction(1, 1000)):
    """Check 2: Exact rational fractional LP witness at n = 1328 beating the given integer and greedy witnesses."""
    n = 1328
    ga = set(greedy_coprime_set(n, spf))
    verify_pairwise_coprime(ga, n, spf, "greedy_1328")
    g_val = sum(Fraction(1, n - a) for a in ga)

    ip_set = (ga - {73, 101, 331, 1267, 1326}) | {181, 1241, 1313, 1323, 1324}
    verify_pairwise_coprime(ip_set, n, spf, "ip_1328")
    ip_val = sum(Fraction(1, n - a) for a in ip_set)

    lp_one = (ga - {101, 331, 1243, 1267, 1326}) | {181}
    lp_half = {101, 113, 331, 1243, 1309, 1313, 1323, 1324, 1326}
    require(lp_one.isdisjoint(lp_half), "lp_1328_disjoint", "lp_one and lp_half overlap")

    # Verify exact LP feasibility: for EVERY prime p < 1328, sum_{a : p | a} x_a <= 1
    prime_load = {}
    for a in lp_one:
        require(1 <= a < n, "lp_1328_range", f"a={a} out of range")
        for p in prime_factors(a, spf):
            prime_load[p] = prime_load.get(p, Fraction(0)) + Fraction(1, 1)
    for a in lp_half:
        require(1 <= a < n, "lp_1328_range", f"a={a} out of range")
        for p in prime_factors(a, spf):
            prime_load[p] = prime_load.get(p, Fraction(0)) + Fraction(1, 2)
    for p, load in prime_load.items():
        require(load <= 1, "lp_1328_feasible", f"prime p={p} load={load} > 1")

    lp_val = sum(Fraction(1, n - a) for a in lp_one) + sum(Fraction(1, 2 * (n - a)) for a in lp_half)
    ip_minus_g = ip_val - g_val
    lp_minus_ip = lp_val - ip_val
    require(ip_minus_g > 0, "ip_gt_greedy_1328", f"IP witness minus greedy = {float(ip_minus_g):.8f} <= 0")
    require(
        lp_minus_ip >= min_lp_ip_gap,
        "lp_gt_ip_1328",
        f"LP witness minus IP witness = {float(lp_minus_ip):.8f} < {float(min_lp_ip_gap):.8f}",
    )
    return lp_val, ip_val, g_val


def check_obstruction_1(spf, primes):
    """Check 3: Exact verification of Obstruction 1 on primorials P_2..P_6."""
    primorials = [(3, 6), (5, 30), (7, 210), (11, 2310), (13, 30030)]
    gaps = {}
    for K, n in primorials:
        ps_K = [p for p in primes if p <= K]
        # Full self-rough family L(n): {d in [1, n-2] : lpf(n-d) > d} U {n-1}
        L_d = [d for d in range(1, n - 1) if spf[n - d] > d] + [n - 1]
        # Verify L(n) cap [1, K] == {1}
        L_pref = [d for d in L_d if d <= K]
        require(L_pref == [1], f"obs1_L_prefix_{n}", f"expected [1], got {L_pref}")

        # Adjoin every prime p <= K
        D_union = sorted(set(L_d) | set(ps_K))
        require(len(D_union) == len(L_d) + len(ps_K), f"obs1_disjoint_{n}", "overlap between L and primes <= K")
        A_union = [n - d for d in D_union]
        verify_pairwise_coprime(A_union, n, spf, f"obs1_coprime_{n}")

        L_sum = sum_fracs(Fraction(1, d) for d in L_d)
        U_sum = sum_fracs(Fraction(1, d) for d in D_union)
        P_K = sum_fracs(Fraction(1, p) for p in ps_K)
        require(U_sum - L_sum == P_K, f"obs1_gap_exact_{n}", f"gap={U_sum - L_sum} != P(K)={P_K}")
        gaps[n] = P_K
    return gaps


def check_obstruction_2(spf, primes, K_max=100000, require_positive_crossing=True):
    """Check 4: Exact verification of Obstruction 2 (B=2, r=3, q=5)."""
    B, r, q, best_t = 2, 3, 5, 2
    lo = B * q + 1  # 11
    a_terms = []
    ub_terms = []
    unexpected_count = 0

    for d in range(lo, K_max + 1):
        min_p = K_max + 1
        if d % r == 1 and r < min_p:
            min_p = r
        if d % q == best_t and q < min_p:
            min_p = q
        x = d
        while x > 1:
            p = spf[x]
            if p != r and p != q and p < min_p:
                min_p = p
            while x % p == 0:
                x //= p

        in_ub = (d < B * min_p)
        in_a = False
        if spf[d] == d and d != q and d != r and d % q != best_t and d % r != 1:
            in_a = True
        elif d % r == 0:
            p = d // r
            if p >= 2 and spf[p] == p and p != q and p != r and p % q == best_t:
                in_a = True

        if in_ub:
            ub_terms.append(Fraction(1, d))
            if not in_a:
                y = d
                while y % r == 0:
                    y //= r
                while y % q == 0:
                    y //= q
                if y != 1:
                    unexpected_count += 1
        if in_a:
            a_terms.append(Fraction(1, d))

    require(unexpected_count == 0, "obs2_zero_leakage", f"unexpected non-{{3,5}}-smooth in U_2: {unexpected_count}")
    diff = sum_fracs(a_terms) - sum_fracs(ub_terms)
    if require_positive_crossing:
        require(diff > 0, "obs2_positive_crossing", f"A - U_2 on (10, {K_max}] = {float(diff):.8f} <= 0")

    # Concrete full-range pairwise-coprime verification at K=13, P=30030, n=32032
    n_conc = 32032
    K_conc = 13
    require(n_conc % r == 1 and n_conc % q == best_t, "obs2_conc_mod", "n=32032 congruence failed")
    for p in (2, 7, 11, 13):
        require(n_conc % p == 0, "obs2_conc_div", f"n=32032 not div by {p}")
    d_unblocked = [p for p in primes if p <= K_conc and p not in (q, r) and p % q != best_t and p % r != 1]
    d_rp = [r * p for p in primes if p <= K_conc // r and p not in (q, r) and p % q == best_t]
    d_tail = [d for d in range(K_conc + 1, n_conc - 1) if spf[n_conc - d] > d]
    a_conc = [n_conc - d for d in sorted(set([1] + d_unblocked + d_rp + d_tail))] + [1]
    verify_pairwise_coprime(a_conc, n_conc, spf, "obs2_conc_coprime_32032")

    # Also verify 1-prime simplification (B=2, r=3, t=2, K=100000): U_2 cap [Br, K] subset A!
    r1, t1 = 3, 2
    leaks_1p = 0
    a1_extra = []
    for d in range(B * r1, K_max + 1):
        min_p = K_max + 1
        if d % r1 == t1:
            min_p = r1
        x = d
        while x > 1:
            p = spf[x]
            if p != r1 and p < min_p:
                min_p = p
            while x % p == 0:
                x //= p
        in_ub1 = (d < B * min_p)
        # Check r1-power
        y = d
        while y % r1 == 0:
            y //= r1
        in_a1 = (
            (y == 1)
            or (spf[d] == d and d != r1 and d % r1 != t1)
            or (d % r1 == 0 and d // r1 >= 2 and spf[d // r1] == d // r1 and d // r1 != r1 and (d // r1) % r1 == t1)
        )
        if in_ub1 and not in_a1:
            leaks_1p += 1
        if in_a1 and not in_ub1:
            a1_extra.append(Fraction(1, d))
    require(leaks_1p == 0, "obs2_1prime_zero_leak", f"1-prime leaks={leaks_1p}")
    surplus_1p = sum_fracs(a1_extra)
    require(surplus_1p > 0, "obs2_1prime_surplus", f"1-prime surplus={float(surplus_1p):.8f} <= 0")
    # Concrete pairwise coprimality at n=40040 (t=2) and n=50050 (t=1, unique r-hit at d=1)
    for t_c, n_c in ((2, 40040), (1, 50050)):
        require(n_c % r1 == t_c, "obs2_1p_mod", f"n={n_c} mod 3 != {t_c}")
        d_p1 = []
        for d in range(1, 14):
            y = d
            while y % r1 == 0:
                y //= r1
            if (
                y == 1
                or (spf[d] == d and d != r1 and d % r1 != t_c)
                or (d % r1 == 0 and d // r1 >= 2 and spf[d // r1] == d // r1 and d // r1 != r1 and (d // r1) % r1 == t_c)
            ):
                d_p1.append(d)
        d_t1 = [d for d in range(14, n_c - 1) if spf[n_c - d] > d]
        a_c1 = [n_c - d for d in sorted(set(d_p1 + d_t1))] + [1]
        verify_pairwise_coprime(a_c1, n_c, spf, f"obs2_1p_coprime_{n_c}")

    return diff, len(a_conc), surplus_1p


def check_liouville_parity(spf, primes, X_list=(100, 1000)):
    """Check 5: Exact integer check of Liouville parity identity."""
    max_X = max(X_list)
    lam = [0] * (max_X + 2)
    lam[1] = 1
    for m in range(2, max_X + 2):
        lam[m] = -lam[m // spf[m]]

    out = {}
    for X in X_list:
        for q in primes:
            if q > X:
                break
            lhs = sum(1 - lam[d + 1] for d in range(1, X + 1) if (d + 1) % q == 0)
            M = (X + 1) // q
            rhs = M - lam[q] * sum(lam[m] for m in range(1, M + 1))
            require(lhs == rhs, f"liouville_id_{X}_{q}", f"lhs={lhs} != rhs={rhs}")

        s_model = sum_fracs(Fraction(1 - lam[d + 1], d) for d in range(1, X + 1) if spf[d + 1] == d + 1)
        s_2p = sum_fracs(Fraction(2, p - 1) for p in primes if p <= X + 1)
        p_sum = sum_fracs(Fraction(1, p) for p in primes if p <= X)
        require(s_model == s_2p, f"liouville_sum_{X}", f"s_model != 2*sum 1/(p-1)")
        require(s_model > 2 * p_sum, f"liouville_gt_2P_{X}", f"s_model <= 2*P({X})")
        out[X] = (s_model, p_sum)
    return out


def check_er80_and_f100(spf, primes, f100_target=Fraction(1, 1)):
    """Check 6: Exact rational check of er80_correction example (3/2) and F(100) - P(100) > 1."""
    # er80_correction at n=1, m=3 (W = m - n = 2): primes in (1, 3] are {2, 3}, P(2) = 0 -> 1/1 + 1/2 = 3/2
    primes_1_3 = [q for q in range(2, 4) if spf[q] == q]
    er80_val = sum(Fraction(1, q - 1) for q in primes_1_3) - sum(Fraction(1, p) for p in primes if p < 2)
    require(er80_val == Fraction(3, 2), "er80_example_1_3", f"expected 3/2, got {er80_val}")

    # 1-almost-admissible witness S subset [1, 100] with |S| = 27 > pi(100) = 25
    S_100 = [1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 25, 31, 35, 37, 41, 47, 53, 55, 61, 65, 67, 73, 77, 83, 91, 95, 97]
    r_small = {2: 0, 3: 0, 5: 4, 7: 1, 11: 4, 13: 7, 17: 0, 19: 5, 23: 0}
    ps_100 = [p for p in primes if p <= 100]
    require(len(S_100) > len(ps_100), "f100_card", f"|S|={len(S_100)} not > pi(100)={len(ps_100)}")

    # Verify for EVERY prime p <= 100 there exists r_p mod p with at most 1 element of S_100 in r_p mod p
    for p in ps_100:
        if p in r_small:
            rp = r_small[p]
            hits = [d for d in S_100 if d % p == rp]
            require(len(hits) <= 1, f"f100_admissible_{p}", f"p={p}, r={rp} has {len(hits)} hits: {hits}")
        else:
            # Verify there exists a residue mod p with <= 1 hit
            counts = {}
            for d in S_100:
                counts[d % p] = counts.get(d % p, 0) + 1
            min_hits = 0 if len(counts) < p else min(counts.values())
            require(min_hits <= 1, f"f100_admissible_{p}", f"p={p} has min_hits={min_hits} > 1")

    f100_diff = sum(Fraction(1, d) for d in S_100) - sum(Fraction(1, p) for p in ps_100)
    require(
        f100_diff > f100_target,
        "f100_exceeds_target",
        f"F(100)-P(100)={float(f100_diff):.8f} not > {float(f100_target):.8f}",
    )
    return er80_val, len(S_100), len(ps_100), f100_diff


def run_all_checks(spf, primes):
    d_exact, d_cf = check_exact_primal_dual(spf, primes)
    lp_1328, ip_1328, g_1328 = check_fractional_lp_1328(spf, primes)
    obs1_gaps = check_obstruction_1(spf, primes)
    obs2_diff, obs2_conc_size, obs2_1p_surplus = check_obstruction_2(spf, primes, K_max=100000)
    liouv = check_liouville_parity(spf, primes, X_list=(100, 1000))
    er80_example, f100_card, pi_100, f100_diff = check_er80_and_f100(spf, primes)

    return {
        "d_exact": d_exact,
        "d_cf": d_cf,
        "lp_1328": lp_1328,
        "ip_1328": ip_1328,
        "g_1328": g_1328,
        "obs1_gaps": obs1_gaps,
        "obs2_diff": obs2_diff,
        "obs2_conc_size": obs2_conc_size,
        "obs2_1p_surplus": obs2_1p_surplus,
        "liouv": liouv,
        "er80_example": er80_example,
        "f100_card": f100_card,
        "pi_100": pi_100,
        "f100_diff": f100_diff,
    }


def run_self_test(spf, primes):
    """Direction-aware planted violation tests on REAL verifier functions + restored control."""
    # Planted failure 1 (cap below D(30), which rounds to 0.956522)
    caught_1 = False
    try:
        check_exact_primal_dual(spf, primes, ub_cap=Fraction(95, 100))
    except VerificationViolation as exc:
        print(f"VIOLATION: planted_tight_ub_cap -> {exc}")
        caught_1 = True

    # Planted failure 2 (witness margin raised above the observed difference)
    caught_2 = False
    try:
        check_fractional_lp_1328(spf, primes, min_lp_ip_gap=Fraction(1, 100))
    except VerificationViolation as exc:
        print(f"VIOLATION: planted_tight_lp_gap -> {exc}")
        caught_2 = True

    # Planted failure 3 (Obstruction 2 evaluated at K=1000 where surplus is still negative -0.03469)
    caught_3 = False
    try:
        check_obstruction_2(spf, primes, K_max=1000, require_positive_crossing=True)
    except VerificationViolation as exc:
        print(f"VIOLATION: planted_premature_obs2_K1000 -> {exc}")
        caught_3 = True

    # Planted failure 4 (F(100) threshold tightened above true value 1.023974)
    caught_4 = False
    try:
        check_er80_and_f100(spf, primes, f100_target=Fraction(105, 100))
    except VerificationViolation as exc:
        print(f"VIOLATION: planted_tight_f100_target -> {exc}")
        caught_4 = True

    if not (caught_1 and caught_2 and caught_3 and caught_4):
        print("SELF_TEST_ERROR: planted violation failed to trigger", file=sys.stderr)
        return 1

    # Positive control: restore valid parameters on the exact same functions
    run_all_checks(spf, primes)
    print("CONTROL_OK: all 4 planted violations detected and restored positive control passed")
    return VIOLATION_EXIT_CODE


def self_sha256():
    h = hashlib.sha256()
    with open(os.path.abspath(__file__), "rb") as fh:
        h.update(fh.read())
    return h.hexdigest()


def build_constants(res):
    return {
        "script_sha256": self_sha256(),
        "d_6_exact": f"{float(res['d_exact'][6]):.6f}",
        "d_30_exact": f"{float(res['d_exact'][30]):.6f}",
        "d_204_exact": f"{float(res['d_exact'][204]):.6f}",
        "d_210_exact": f"{float(res['d_exact'][210]):.6f}",
        "d_294_exact": f"{float(res['d_exact'][294]):.6f}",
        "cf_dual_2310": f"{float(res['d_cf'][2310]):.6f}",
        "cf_dual_30030": f"{float(res['d_cf'][30030]):.6f}",
        "lp_minus_ip_1328": f"{float(res['lp_1328'] - res['ip_1328']):.6f}",
        "ip_minus_greedy_1328": f"{float(res['ip_1328'] - res['g_1328']):.6f}",
        "obs1_gap_30030": f"{float(res['obs1_gaps'][30030]):.6f}",
        "obs2_surplus_k100k": f"{float(res['obs2_diff']):.6f}",
        "obs2_1p_surplus_k100k": f"{float(res['obs2_1p_surplus']):.6f}",
        "obs2_conc_size_32032": str(res["obs2_conc_size"]),
        "liouville_sum_1000": f"{float(res['liouv'][1000][0]):.6f}",
        "liouville_2P_1000": f"{float(2 * res['liouv'][1000][1]):.6f}",
        "er80_example_1_3": f"{float(res['er80_example']):.6f}",
        "f100_card": str(res["f100_card"]),
        "pi_100": str(res["pi_100"]),
        "f100_minus_P100": f"{float(res['f100_diff']):.6f}",
    }


def main():
    parser = argparse.ArgumentParser(description="Erdős #1210 deterministic verifier")
    parser.add_argument("--self-test", action="store_true", help="Run planted violation + control self-test")
    parser.add_argument("--control-only", action="store_true", help="Run positive control only (exit 0 + CONTROL_OK)")
    parser.add_argument("--write-constants", metavar="PATH", help="Write constants.json to PATH")
    args = parser.parse_args()

    spf, primes = sieve_spf(100010)

    if args.self_test:
        # Run planted violations (exits 10 on verified planted violation) with a final positive control
        code = run_self_test(spf, primes)
        sys.exit(code)

    if args.control_only:
        run_all_checks(spf, primes)
        print("CONTROL_OK")
        sys.exit(0)

    try:
        res = run_all_checks(spf, primes)
    except VerificationViolation as exc:
        print(f"VIOLATION: {exc}")
        sys.exit(VIOLATION_EXIT_CODE)

    consts = build_constants(res)
    if args.write_constants:
        with open(args.write_constants, "w", encoding="utf-8") as fh:
            json.dump(consts, fh, indent=2, sort_keys=True)
            fh.write("\n")

    print("=== Erdős #1210 Deterministic Pure-Python Rational Verifier ===")
    print(f"Check 1 (Primal = dual, rounded for display): D(6)={consts['d_6_exact']}, D(30)={consts['d_30_exact']}, "
          f"D(204)={consts['d_204_exact']}, D(210)={consts['d_210_exact']}, D(294)={consts['d_294_exact']}")
    print(f"Check 1b (Trial dual weights): UB(2310)-P={consts['cf_dual_2310']} < 1, "
          f"UB(30030)-P={consts['cf_dual_30030']} < 1")
    print(f"Check 2 (Feasible witnesses at n=1328): LP witness minus IP witness = {consts['lp_minus_ip_1328']} > 0, "
          f"IP witness minus greedy = {consts['ip_minus_greedy_1328']} > 0")
    print(f"Check 3 (Obstruction 1): M(30030)-L(30030) >= 40361/30030, about {consts['obs1_gap_30030']}")
    print(f"Check 4 (Obstruction 2): 2-prime K=100000 unexpected leakage=0, A-U_2=+{consts['obs2_surplus_k100k']}; "
          f"1-prime (B=2,r=3,t=2) leakage=0, surplus=+{consts['obs2_1p_surplus_k100k']}; n=32032/40040/50050 coprime")
    print(f"Check 5 (Liouville Parity): X=1000 exact identity 0 err, "
          f"sum_w={consts['liouville_sum_1000']} > 2*P(1000)={consts['liouville_2P_1000']}")
    print(f"Check 6 (er80_correction & F(100)): er80(1,3)={consts['er80_example_1_3']}; "
          f"|S|={consts['f100_card']} > pi(100)={consts['pi_100']}, F(100)-P(100)=+{consts['f100_minus_P100']} > 1")
    print("RESULT: PASS (6/6 exact rational checks verified)")


if __name__ == "__main__":
    main()
