"""Randomised witness search: for each 2 <= j <= h-2 with {0,1,j} not an arithmetic
progression mod h, find u in GF(2^h) such that the F_2-linear map
    v -> (u^2+u)(v^(2^j)+v) + (u^(2^j)+u)(v^2+v)
has kernel of dimension >= 3.  Its kernel then contains span(1,u,v) and is the kernel of
x^(2^j) + c x^2 + (c+1) x with c = (u^(2^j)+u)/(u^2+u).  A witness is re-checked
independently by evaluating that trinomial on the whole kernel basis.

Field elements are Python ints in a polynomial basis modulo an irreducible polynomial;
linear maps are lists of column bitmasks.  Usage: python3 witness.py HMIN HMAX [tries]
"""
import random
import sys
import time


def pmulmod(a, b, p, h):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if (a >> h) & 1:
            a ^= p
    return r


def pgcd(a, b):
    while b:
        while a and a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a


def prime_divisors(n):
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


def irreducible(h):
    """Smallest-weight irreducible polynomial of degree h (Rabin's test)."""
    def frob_power(k, p):          # x^(2^k) mod p
        x = 2
        for _ in range(k):
            x = pmulmod(x, x, p, h)
        return x
    cands = []
    for a in range(1, h):
        cands.append((1 << h) | (1 << a) | 1)
    for a in range(1, h):
        for b in range(1, a):
            for c in range(1, b):
                cands.append((1 << h) | (1 << a) | (1 << b) | (1 << c) | 1)
    for p in cands:
        if frob_power(h, p) != 2:
            continue
        if all(pgcd(frob_power(h // r, p) ^ 2, p) == 1 for r in prime_divisors(h)):
            return p
    raise ValueError(h)


def apply(cols, v):
    r, i = 0, 0
    while v:
        if v & 1:
            r ^= cols[i]
        v >>= 1
        i += 1
    return r


def rank(cols, h):
    rows = list(cols)
    r = 0
    for bit in range(h):
        piv = next((k for k in range(r, len(rows)) if (rows[k] >> bit) & 1), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for k in range(len(rows)):
            if k != r and (rows[k] >> bit) & 1:
                rows[k] ^= rows[r]
        r += 1
    return r


def kernel(cols, h):
    """Basis of the kernel of the F_2-linear map with the given columns."""
    aug = [(cols[i], 1 << i) for i in range(h)]
    basis, used = [], []
    r = 0
    for bit in range(h):
        piv = next((k for k in range(r, h) if (aug[k][0] >> bit) & 1), None)
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        for k in range(h):
            if k != r and (aug[k][0] >> bit) & 1:
                aug[k] = (aug[k][0] ^ aug[r][0], aug[k][1] ^ aug[r][1])
        r += 1
    return [aug[k][1] for k in range(h) if aug[k][0] == 0]


def is_ap(h, j):
    s = {0, 1, j % h}
    if len(s) < 3:
        return False
    return any({a % h, (a + d) % h, (a + 2 * d) % h} == s for d in range(1, h) for a in range(h))


def run(h, tries):
    p = irreducible(h)
    basis = [1 << i for i in range(h)]
    S = [pmulmod(b, b, p, h) for b in basis]              # squaring
    powers = [basis[:]]                                    # powers[k] = columns of x -> x^(2^k)
    for _ in range(h - 1):
        powers.append([apply(S, c) for c in powers[-1]])
    rng = random.Random(h)
    out = []
    from math import gcd
    for j in range(2, h - 1):
        ap = is_ap(h, j)
        if not ap and (gcd(j, h) >= 3 or gcd(j - 1, h) >= 3):
            out.append((j, "lemma"))      # x^(2^j)+x or x^(2^j)+x^2 has kernel F_(2^d), d >= 3
            continue
        Pj = powers[j]
        found = None
        for t in range(tries if not ap else 40):
            u = rng.getrandbits(h)
            if u in (0, 1):
                continue
            A = pmulmod(u, u, p, h) ^ u
            B = apply(Pj, u) ^ u
            cols = []
            for b in basis:
                vj = apply(Pj, b) ^ b
                v2 = S[basis.index(b)] ^ b
                cols.append(pmulmod(A, vj, p, h) ^ pmulmod(B, v2, p, h))
            if h - rank(cols, h) >= 3:
                ker = kernel(cols, h)
                # independent re-check: c = B / A, trinomial x^(2^j) + c x^2 + (c+1) x
                Ainv = pow_inv(A, p, h)
                c = pmulmod(B, Ainv, p, h)
                ok = all(apply(Pj, w) ^ pmulmod(c, pmulmod(w, w, p, h), p, h) ^ pmulmod(c ^ 1, w, p, h) == 0
                         for w in ker)
                found = (t + 1, len(ker), ok, u, c, ker)
                break
        out.append((j, ("AP", found) if ap else found))
    return p, out


def pow_inv(a, p, h):
    e = (1 << h) - 2
    r = 1
    while e:
        if e & 1:
            r = pmulmod(r, a, p, h)
        a = pmulmod(a, a, p, h)
        e >>= 1
    return r


if __name__ == "__main__":
    import json
    h0, h1 = int(sys.argv[1]), int(sys.argv[2])
    tries = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    dump = sys.argv[4] if len(sys.argv) > 4 else None
    cert = []
    for h in range(h0, h1 + 1):
        t0 = time.time()
        p, out = run(h, tries)
        nonap = [(j, f) for j, f in out if not (isinstance(f, tuple) and f and f[0] == "AP")]
        apf = [(j, f[1]) for j, f in out if isinstance(f, tuple) and f and f[0] == "AP"]
        bad = [j for j, f in nonap if f is None or (f != "lemma" and not f[2])]
        lem = [j for j, f in nonap if f == "lemma"]
        ap_hits = [j for j, f in apf if f is not None]
        maxt = max((f[0] for _, f in nonap if isinstance(f, tuple)), default=0)
        print(f"h={h} poly={p:#x} nonAP={len(nonap)} witnessed={not bad} bad={bad} lemma={lem} "
              f"AP_checked={[j for j, _ in apf]} AP_hits={ap_hits} max_tries={maxt} ({time.time() - t0:.1f}s)", flush=True)
        for j, f in nonap:
            if f == "lemma":
                cert.append({"h": h, "j": j, "poly": hex(p), "type": "lemma"})
            elif f is not None:
                cert.append({"h": h, "j": j, "poly": hex(p), "type": "witness", "u": hex(f[3]),
                             "c": hex(f[4]), "kernel": [hex(w) for w in f[5]], "checked": f[2]})
    if dump:
        json.dump(cert, open(dump, "w"), indent=0)
