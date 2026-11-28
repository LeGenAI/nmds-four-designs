"""Collision test for g_j(x) = (x^(2^j) + x) / (x^2 + x) on GF(2^h) minus GF(2).

g_j(x) = g_j(x + 1), so g_j is at least 2-to-1.  A further collision g_j(u) = g_j(v),
v not in {u, u + 1}, is the same as a 3-dimensional F_2-kernel {span(1, u, v)} of
x^(2^j) + c x^2 + (c + 1) x with c = g_j(u); equivalently the F_{2^h}-span of
x, x^2, x^(2^j) is not an MRD code.  Representatives: even x (constant bit 0), x >= 2.

Usage: python3 collide.py HMIN HMAX
Prints, for every 2 <= j <= h - 2: whether {0,1,j} is an arithmetic progression mod h,
and whether a collision exists (with one witness pair).
"""
import sys
import time

import numpy as np
from numba import njit


def prime_factors(n):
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


def polymulmod(a, b, p, h):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> h & 1:
            a ^= p
    return r


def polypow(a, e, p, h):
    r = 1
    while e:
        if e & 1:
            r = polymulmod(r, a, p, h)
        a = polymulmod(a, a, p, h)
        e >>= 1
    return r


def primitive_poly(h):
    n = (1 << h) - 1
    fs = prime_factors(n)
    for low in range(1, 1 << h, 2):
        p = (1 << h) | low
        if polypow(2, n, p, h) != 1:
            continue
        if all(polypow(2, n // r, p, h) != 1 for r in fs):
            return p
    raise ValueError


@njit(cache=True)
def tables(h, p):
    q = 1 << h
    n = q - 1
    exp = np.empty(n, dtype=np.int32)
    log = np.full(q, -1, dtype=np.int32)
    x = 1
    for i in range(n):
        exp[i] = x
        log[x] = i
        x <<= 1
        if x & q:
            x ^= p
    return exp, log


@njit(cache=True)
def collide(h, j, exp, log, seen):
    q = 1 << h
    n = q - 1
    tj = (1 << j) % n
    seen[:] = 0
    for x in range(2, q, 2):
        lx = np.int64(log[x])
        xt = exp[(lx * tj) % n]
        x2 = exp[(2 * lx) % n]
        num = xt ^ x
        den = x2 ^ x
        if num == 0:
            g = 0
        else:
            g = exp[(np.int64(log[num]) - np.int64(log[den])) % n]
        if seen[g] != 0:
            return x, np.int64(seen[g])
        seen[g] = x
    return -1, -1


def is_ap(h, j):
    s = {0, 1, j % h}
    if len(s) < 3:
        return False
    return any({a % h, (a + d) % h, (a + 2 * d) % h} == s for d in range(1, h) for a in range(h))


if __name__ == "__main__":
    h0, h1 = int(sys.argv[1]), int(sys.argv[2])
    for h in range(h0, h1 + 1):
        t0 = time.time()
        p = primitive_poly(h)
        exp, log = tables(h, p)
        seen = np.zeros(1 << h, dtype=np.int32)
        res = []
        for j in range(2, h - 1):
            u, v = collide(h, j, exp, log, seen)
            ap = is_ap(h, j)
            res.append((j, ap, u >= 0))
            flag = "OK" if (ap != (u >= 0)) else "MISMATCH"
            print(f"h={h} j={j:2d} AP={ap!s:5} collision={u >= 0!s:5} witness=({u},{v}) {flag}", flush=True)
        bad = [r for r in res if r[1] == r[2]]
        print(f"## h={h} poly={p:#x} non-AP all collide, AP none: {not bad}  ({time.time() - t0:.1f}s)", flush=True)
        del exp, log, seen
