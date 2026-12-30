"""Exact finite tests for the prefix, the self-rough gap and the CRT cutoff obstruction."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import argparse
import json

LIMIT = 14
RESONANCES = (6, 12, 30, 60, 210, 2310, 30030)


def require(ok, label):
    if not ok:
        print("VIOLATION:", label)
        raise SystemExit(10)


def primes(k):
    return [p for p in range(2, k + 1) if all(p % j for j in range(2, isqrt(p) + 1))]


def harmonic(ds):
    return sum((F(1, d) for d in ds), F(0))


def feasible(n, ds):
    return (len(set(ds)) == len(ds) and all(0 < d < n for d in ds)
            and all(gcd(n - d, n - e) == 1 for d, e in combinations(ds, 2)))


def rough(n, b=1):
    least = [0] * n
    for p in primes(n - 1):
        for a in range(p, n, p):
            if not least[a]:
                least[a] = p
    return {d for d in range(1, n) if n - d == 1 or d < b * least[n - d]}


def check_gap(n, k, extra=F(0)):
    ps = primes(k)
    require(k < n and all(n % p == 0 for p in ps), "gap hypotheses")
    auto = rough(n)
    ds = auto | set(ps)
    require(feasible(n, ds), "augmented family")
    require(auto.isdisjoint(ps), "prime additions disjoint")
    # Cancel the common summands before division at large n.
    gain = harmonic(ds - auto)
    if n <= 210:
        require(harmonic(ds) - harmonic(auto) == gain, "direct gain")
    require(gain >= harmonic(ps) + extra, f"prime gain n={n}, k={k}, extra={extra}")
    return [n, k, str(gain), len(auto)]


def check_subsets():
    count = 0
    for n in range(1, LIMIT + 1):
        ps = primes(n - 1)
        auto = rough(n)
        best = F(0)
        for mask in range(1 << (n - 1)):
            ds = [d for d in range(1, n) if mask & (1 << (d - 1))]
            ok = feasible(n, ds)
            require(ok == all(sum((n - d) % p == 0 for d in ds) <= 1 for p in ps),
                    f"residue criterion n={n}, mask={mask}")
            if ok:
                count += 1
                best = max(best, harmonic(ds))
                least = {d: next(p for p in ps if (n - d) % p == 0)
                         for d in ds if n - d > 1}
                require(len(set(least.values())) == len(least), "least factor injection")
                require(harmonic([d for d, p in least.items() if p <= d]) <=
                        harmonic([p for d, p in least.items() if p <= d]), "paid distances")
                require(feasible(n, set(ds) | {d for d in auto if d > max(ds, default=0)}),
                        "self-rough extension")
                for k in range(max(ds, default=0), n):
                    if all(n % p == 0 for p in primes(k)):
                        require(harmonic(ds) <= 1 + harmonic(primes(k)), "prefix upper bound")
        if n == 6:
            require(best == F(61, 30) and best - harmonic(ps) == 1, "n=6 reference")
    return count


def check_crt(b, r, q, k, t):
    ps = primes(k)
    require(q in ps and r in ps and q > r > b >= 1 and 0 < t < q, "CRT parameters")
    modulus = prod(ps)
    step = modulus // (q * r)
    n = modulus + step * next(i for i in range(q * r)
                              if step * i % r == 1 and step * i % q == t)
    regular = set(ps) - {q, r}
    base = {p for p in regular if (n - p) % q and (n - p) % r}
    extra = {r * p for p in regular if p % q == t and r * p <= k}
    require(feasible(n, base | extra), "CRT prefix compatible")
    cutoff = {d for d in range(1, k + 1)
              if all((n - d) % p for p in ps if b * p <= d)}
    smooth = {d for d in range(1, k + 1) if all(d % p for p in regular)}
    require(cutoff <= base | smooth | set(range(1, b * max(q, r) + 1)), "CRT cutoff cover")
    require(harmonic(base | extra) - harmonic(cutoff) >=
            harmonic(extra) - harmonic(range(1, b * q + 1)) - F(q * r, (q-1)*(r-1)),
            "CRT mass inequality")
    return [k, b, q, r, t, str(harmonic(extra))]


def check_one_exception(b, r, k, t):
    ps = primes(k)
    require(r in ps and r > b >= 1 and 0 < t < r, "single-prime hypotheses")
    period = prod(ps)
    stride = period // r
    n = period + stride * (t * pow(stride, -1, r) % r)
    cutoff = {d for d in range(1, k + 1)
              if all((n - d) % p for p in ps if b * p <= d)}
    core = {d for d in cutoff if b*r <= d}
    bonus = {r*p for p in ps if p % r == t and r*p <= k}
    require(feasible(n, core | bonus) and bonus.isdisjoint(cutoff),
            "one exceptional prime extension")
    require(harmonic(core | bonus) + harmonic(range(1, b*r)) >=
            harmonic(cutoff) + harmonic(bonus), "prefix gain")
    return [k, b, r, t, str(harmonic(bonus))]


def check_tail(b, q, r, k):
    ps = primes(k)
    modulus = prod(ps)
    small = modulus // (q * r)
    origin = modulus**2 + small * pow(small, -1, q * r)
    good = [d for d in range(b * k + 1, isqrt(modulus) + 1) if gcd(d, small) == 1]
    factors = [m for m in range(1, k + 1) if gcd(m, q * r) == 1]
    require(len({m*d for m in factors for d in good}) == len(factors)*len(good),
            "harmonic product injection")
    pairs = 0
    for d in good:
        for p in primes(d):
            if b*p <= d:
                continue
            j = (d - origin) * pow(modulus, -1, p) % p
            hits = len(range(j, modulus, p))
            require(p * hits <= 2 * modulus and (origin + j*modulus - d) % p == 0,
                    "mean medium-prime bound")
            pairs += 1
    require(pairs > 0, "tail probe nonempty")
    return pairs


def full_tail_test(k, b, r, t):
    ps = primes(k)
    period = k * prod(ps)
    stride = prod(ps) // r
    a = stride * (t * pow(stride, -1, r) % r)
    small = [m for m in range(1, k+1) if m % r]
    require(2*harmonic(small) >= harmonic(range(1, k+1)), "multiplier mass")
    hits = {}
    seen = set()
    for j in range(period):
        n = a + (j+1)*period
        require(n % r == t and all(n % p == 0 for p in ps if p != r), "CRT progression")
        require(n <= 2*period**2, "endpoint bound")
        leftover = {d for d in rough(n,b) - rough(n) if d > k}
        near = {d for d in leftover if d <= b*k}
        far = {d for d in leftover if 2*d >= n}
        require(harmonic(near) <= b and len(far)*2 <= 2*n, "end ranges")
        for d in leftover - near - far:
            p = next(p for p in primes(isqrt(n-d)) if (n-d) % p == 0)
            require(k < p <= min(d, 2*period) and d < b*p, "medium prime")
            require(all(gcd(m,d)==1 for m in small), "rough products")
            hits[d,p] = hits.get((d,p), 0) + 1
            seen.add(d)
    require(len({m*d for d in seen for m in small}) == len(seen)*len(small), "tail injection")
    require(all(p*v <= 3*period for (d,p),v in hits.items()), "hit multiplicity")
    return [k, b, r, t, period, len(hits), sum(hits.values())]


def band_check():
    b, r, k = 3, 5, 4096
    ps = primes(k)
    exc = [p for p in ps if b < p <= b*b]
    candidates = [p for p in ps if b**6 < p and r*p <= k]
    counts = dict.fromkeys(candidates, 0)
    profiles = 0
    for ts in product(*(range(1, s) for s in exc)):
        profiles += 1
        residues = dict(zip(exc, ts))
        allowed = bytearray([1]) * (k+1)
        for q in ps:
            start = b*q + residues.get(q, 0)
            for d in range(start, k+1, q):
                allowed[d] = 0
        high = {d for d in range(b**4+1, k+1) if allowed[d]}
        added = set()
        for p in candidates:
            if (any(p % s == residues[s] for s in exc) and
                    all((r*p) % s != residues[s] for s in exc)):
                counts[p] += 1
                added.add(r*p)
        prefix = high | added | set(primes(b))
        require(high.isdisjoint(added), "extra mass distinct from high cutoff")
        for q in ps:
            require(sum(d in prefix for d in range(residues.get(q, 0), k+1, q)) <= 1,
                    "band prefix compatibility")
    prob = prod(1-F(1, s-1) for s in exc if s != r) - (
        1-F(1,r-1))*prod(1-F(2, s-1) for s in exc if s != r)
    require(bool(counts) and prob > 0 and all(F(c,profiles) == prob for c in counts.values()),
            "exceptional residue probability")
    return profiles, str(prob)


def second_moment_probe():
    k = 7
    period = k*prod(primes(k))
    p = 29
    qs = [11,13,17,19,23]
    mu = harmonic(qs)
    for a in range(1, 21):
        ds = [a + period*(j+1) for j in range(period) if (a+period*(j+1)) % p == 0]
        scores = [sum(x % q == 0 for q in qs) for x in ds]
        var = sum((s-mu)**2 for s in scores)
        require(mu**2*scores.count(0) <= var <= period*mu/p + 4*len(qs)**2,
                "progression second moment")


def check_parity(k):
    n = factorial(k) - 1
    ps = primes(k + 1)
    lam = [0, 1]
    for m in range(2, k + 2):
        lam.append(-lam[m // next(p for p in ps if m % p == 0)])
    for x in range(1, k + 1):
        for q in range(1, x + 1):
            hits = sum(1 - lam[d + 1] for d in range(1, x+1) if (n - d) % q == 0)
            count = (x + 1) // q
            require(hits == count - lam[q] * sum(lam[1:count+1]), "divisor model")
        rough_ds = [d for d in range(1, x+1) if all((n-d) % p for p in ps if p <= d)]
        require(rough_ds == [p-1 for p in ps if p <= x+1], "parity support")
        weighted = sum(F(1-lam[d+1], d) for d in rough_ds)
        require(weighted >= 2*harmonic(primes(x+1)), "parity harmonic lower bound")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", choices=("fault", "control"), nargs="?", const="fault")
    args = parser.parse_args()
    if args.self_test:
        check_gap(6, 3, F(1, 100) if args.self_test == "fault" else F(0))
        print("CONTROL_OK")
        return
    tails = [full_tail_test(3, 2, 3, t) for t in (1, 2)]
    profiles, prob = band_check()
    second_moment_probe()
    check_parity(96)
    count = check_subsets()
    checks = [check_gap(n, max(k for k in range(1, min(n, 30))
                               if all(n % p == 0 for p in primes(k)))) for n in RESONANCES]
    crt = [check_crt(b, r, q, k, t) for b, r, q in [(1, 2, 3), (2, 3, 5), (3, 5, 7), (6, 7, 11)]
           for k in [13, 31, 127, 503] for t in range(1, q)]
    single = [check_one_exception(b, r, k, t)
              for b, r in [(1, 2), (2, 3), (3, 5), (4, 5), (6, 7), (10, 11)]
              for k in [13, 31, 127, 503] for t in range(1, r)]
    pairs = check_tail(2, 5, 3, 13)
    digest = sha256(json.dumps([checks, crt, single, tails], separators=(",", ":")).encode()).hexdigest()
    constants = {"profiles": profiles, "prob": prob,
                 "tail_endpoints": sum(a[4] for a in tails), "single": len(single), "parity": 96, "limit": LIMIT, "resonance": max(RESONANCES), "crt": len(crt),
                 "pairs": pairs, "admissible": count, "gap": checks[-1][2]}
    print(json.dumps(constants, sort_keys=True))
    print("gain", checks[-1][2], f"= {float(F(checks[-1][2])):.9f}", "sha256", digest)
    path = Path(__file__)
    manifest = {"script": path.name, "script_sha256": sha256(path.read_bytes()).hexdigest(),
                "constants": constants}
    out = path.with_name("constants.json")
    if out.exists():
        require(json.loads(out.read_text()) == manifest, "manifest drift")
    else:
        out.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
