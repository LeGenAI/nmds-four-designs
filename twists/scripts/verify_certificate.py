"""Independent check of the witness certificate produced by witness.py.

For every h in the certificate range and every 2 <= j <= h-2 such that {0,1,j} is not an
arithmetic progression modulo h, the certificate must contain either
  * a "lemma" entry, valid when gcd(j, h) >= 3 or gcd(j-1, h) >= 3, or
  * a "witness" entry: an irreducible polynomial p of degree h, an element c of
    GF(2)[x]/(p), and three or more F_2-independent elements w with
        w^(2^j) + c w^2 + (c + 1) w = 0.
Only this file is used for the check (no code shared with witness.py).

Usage: python3 -I verify_certificate.py CERT.json HMIN HMAX
"""
import json
import sys
from math import gcd


def mulmod(a, b, p, h):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if (a >> h) & 1:
            a ^= p
    return r


def polygcd(a, b):
    while b:
        while a and a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a


def primes_dividing(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def x_pow_2k(k, p, h):
    x = 2
    for _ in range(k):
        x = mulmod(x, x, p, h)
    return x


def irreducible(p, h):
    if p.bit_length() != h + 1:
        return False
    if x_pow_2k(h, p, h) != 2:
        return False
    return all(polygcd(x_pow_2k(h // r, p, h) ^ 2, p) == 1 for r in primes_dividing(h))


def f2_rank(vectors):
    rows, r = list(vectors), 0
    for bit in range(max((v.bit_length() for v in rows), default=0)):
        piv = next((k for k in range(r, len(rows)) if (rows[k] >> bit) & 1), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for k in range(len(rows)):
            if k != r and (rows[k] >> bit) & 1:
                rows[k] ^= rows[r]
        r += 1
    return r


def is_ap(h, j):
    s = {0, 1, j % h}
    if len(s) < 3:
        return False
    return any({a % h, (a + d) % h, (a + 2 * d) % h} == s for d in range(1, h) for a in range(h))


def main(path, h0, h1):
    cert = json.load(open(path))
    entries = {(e["h"], e["j"]): e for e in cert}
    problems, n_wit, n_lem = [], 0, 0
    for h in range(h0, h1 + 1):
        for j in range(2, h - 1):
            if is_ap(h, j):
                continue
            e = entries.get((h, j))
            if e is None:
                problems.append((h, j, "missing"))
                continue
            if e["type"] == "lemma":
                if not (gcd(j, h) >= 3 or gcd(j - 1, h) >= 3):
                    problems.append((h, j, "lemma not applicable"))
                n_lem += 1
                continue
            p = int(e["poly"], 16)
            if not irreducible(p, h):
                problems.append((h, j, "modulus not irreducible"))
                continue
            c = int(e["c"], 16)
            ws = [int(w, 16) for w in e["kernel"]]
            if f2_rank(ws) < 3 or f2_rank(ws) != len(ws):
                problems.append((h, j, "kernel vectors dependent or fewer than 3"))
                continue
            for w in ws:
                wt = w
                for _ in range(j):
                    wt = mulmod(wt, wt, p, h)
                val = wt ^ mulmod(c, mulmod(w, w, p, h), p, h) ^ mulmod(c ^ 1, w, p, h)
                if val:
                    problems.append((h, j, "trinomial does not vanish"))
                    break
            n_wit += 1
    print(f"checked h={h0}..{h1}: {n_wit} witnesses, {n_lem} lemma cases, problems={problems[:10]}"
          f"{' (and more)' if len(problems) > 10 else ''}")
    return not problems


if __name__ == "__main__":
    ok = main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
    sys.exit(0 if ok else 1)
