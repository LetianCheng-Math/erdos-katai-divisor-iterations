"""Exact finite checks for the identities in the paper. Run with Python 3.10+."""

from fractions import Fraction
from math import gcd, lcm, prod


def require(condition, details):
    if not condition:
        raise AssertionError(details)


def factors(n):
    """Trial division, independent of the table of divisor counts."""
    p = 2
    while p * p <= n:
        if n % p == 0:
            a = 0
            while n % p == 0:
                n //= p
                a += 1
            yield p, a
        p += 1
    if n > 1:
        yield n, 1


def divisor_table(limit):
    d = [0] * (limit + 1)
    for a in range(1, limit + 1):
        for n in range(a, limit + 1, a):
            d[n] += 1
    return d


def check_orbits(d):
    height = [0] * len(d)
    records = [2]
    for n in range(3, len(d)):
        require(2 <= d[n] < n, n)
        height[n] = 1 + height[d[n]]
        if height[n] > height[records[-1]]:
            records.append(n)
        if d[n] != 2:
            require(height[n] == 2 + height[d[d[n]]], (n, d[n]))
    require(records[:7] == [2, 3, 4, 6, 12, 60, 5040], records)
    print(f"Orbit recurrence through {len(d)-1:,}. First record holders {records}")
    return height


def check_multipliers(d, height):
    checked = 0
    for v in range(1, 4097):
        s = prod(q**a for q, a in factors(v) if a >= 2)
        for B in range(1, 33):
            t = gcd(v // s, B)
            u = v // (s * t)
            core = B * s * t
            fac = list(factors(u))
            require(gcd(core, u) == 1 and all(a == 1 for _, a in fac), (B, v))
            b, w = 0, d[core]
            while w % 2 == 0:
                b += 1
                w //= 2
            D = d[w] * (len(fac) + b + 1)
            n = B * v
            require(d[n] == (1 << (len(fac) + b)) * w, (B, v))
            require(d[d[n]] == D, (B, v))
            if d[n] > 2:
                require(height[n] == 2 + height[D], (B, v))
            checked += 1
    print(f"Two-step identity for {checked:,} pairs (B, v)")


def check_sieve():
    for z in range(1, 41):
        ran = range(1, z + 1)
        fs = {r: list(factors(r)) for r in ran}
        mu = {r: prod(-1 if a == 1 else 0 for _, a in fs[r]) for r in ran}
        phi = {r: prod(p**(a - 1) * (p - 1) for p, a in fs[r]) for r in ran}
        G = sum(Fraction(mu[r]**2, phi[r]) for r in ran)
        weights = {d: d / G * sum(Fraction(mu[r // d] * mu[r], phi[r])
                                 for r in range(d, z + 1, d)) for d in ran}
        require(weights[1] == 1 and all(abs(weights[d]) <= d for d in ran), z)
        for r in ran:
            total = sum(weights[d] / d for d in range(r, z + 1, r))
            require(total * G * phi[r] == mu[r], (z, r))
        main = sum(weights[d] * weights[e] / lcm(d, e) for d in ran for e in ran)
        require(main * G == 1, z)
    print("Exact rational sieve identities for each integer cutoff from 1 to 40")


def check_reverse_steps(d):
    # The exponents of the next integer are the prime factors of m minus one.
    primes = [p for p in range(2, 100) if d[p] == 2]
    for m in range(3, 4097):
        qs = [p for p, a in factors(m) for _ in range(a)]
        entries = [(primes[i], q - 1) for i, q in enumerate(qs)]
        require(prod(a + 1 for _, a in entries) == m, m)
        lift = prod(p**a for p, a in entries)
        require(lift > m, m)
        if lift < len(d):
            require(d[lift] == m, (m, lift))
    # For actual inverse steps, count prime factors above every relevant threshold.
    for n in range(3, 50001):
        columns = list(factors(n))
        each = [(p, a, list(factors(a + 1))) for p, a in columns]
        capacity = max(sum(e for _, e in f) for _, _, f in each)
        for U, _ in factors(d[n]):
            count = sum(e for _, _, f in each for q, e in f if q >= U)
            hit = [(p, a) for p, a, f in each if any(q >= U for q, _ in f)]
            require(count <= capacity * len(hit), (n, U))
            require(all(a >= U - 1 for p, a in hit), (n, U))
            require(2 * sum(2 * p >= len(hit) for p, _ in hit) >= len(hit), (n, U))
    print("Split preimages through 4,096 and inverse-step counts through 50,000")


if __name__ == "__main__":
    table = divisor_table(1_000_000)
    K = check_orbits(table)
    check_multipliers(table, K)
    check_sieve()
    check_reverse_steps(table)
