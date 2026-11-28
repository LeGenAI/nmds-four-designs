"""Closed form of the generator polynomials.

Let beta in GF(q^2) have order q+1 and gamma = beta + 1/beta (in GF(q)).  For a power s of 2 the cyclic code of
length q+1 over GF(q) with zeros beta^j, j in +-{s-1, s, s+1}, should have generator polynomial
    G_s(x) = (x^2 + gamma^s x + 1) (x^4 + gamma^(s+1) x^3 + (gamma^(2s) + gamma^2) x^2 + gamma^(s+1) x + 1).
s = 2 gives Tang and Ding's BCH code, s = sigma/2 the dual of C_sigma (Theorem 1.1(3), before u -> u^sigma).

Checks, for q = 2^h, h in argv:
  1. G_s equals prod_j (x - beta^j) over the six zeros, has coefficients in GF(q) and divides x^(q+1) - 1;
  2. (q <= 128) the weight-6 design of <G_s> has the invariants n_k of D_4 (s = 2) and D_sigma (s = sigma/2).
"""
import sys

import numpy as np

from gf import rref
from compare import derived_blocks, transversals


def primitive_poly(m):
    """Smallest primitive polynomial of degree m over GF(2), as an int."""
    N = (1 << m) - 1
    fac, n, p = [], N, 2
    while p * p <= n:
        if n % p == 0:
            fac.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        fac.append(n)

    def mulmod(a, b, f):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a >> m & 1:
                a ^= f
        return r

    def powmod(a, e, f):
        r = 1
        while e:
            if e & 1:
                r = mulmod(r, a, f)
            a = mulmod(a, a, f)
            e >>= 1
        return r

    for f in range((1 << m) | 1, 1 << (m + 1), 2):
        if powmod(2, N, f) == 1 and all(powmod(2, N // p, f) != 1 for p in fac):
            return f
    raise ValueError


class Big:
    """GF(2^m) by log tables (m = 2h)."""

    def __init__(self, m):
        self.m, self.q = m, 1 << m
        self.N = self.q - 1
        f = primitive_poly(m)
        self.exp = np.zeros(2 * self.N, dtype=np.int64)
        self.log = np.full(self.q, -1, dtype=np.int64)
        x = 1
        for i in range(self.N):
            self.exp[i] = x
            self.log[x] = i
            x <<= 1
            if x >> m & 1:
                x ^= f
        self.exp[self.N:] = self.exp[:self.N]

    def mul(self, a, b):
        return 0 if a == 0 or b == 0 else int(self.exp[(self.log[a] + self.log[b]) % self.N])

    def inv(self, a):
        return int(self.exp[(-self.log[a]) % self.N])

    def pow(self, a, e):
        return (0 if e else 1) if a == 0 else int(self.exp[(self.log[a] * e) % self.N])

    def vmul(self, a, b):
        a = np.asarray(a, dtype=np.int64)
        b = np.asarray(b, dtype=np.int64)
        la = self.log[np.where(a != 0, a, 1)]
        lb = self.log[np.where(b != 0, b, 1)]
        return np.where((a != 0) & (b != 0), self.exp[(la + lb) % self.N], 0)


def pmul(K, a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] ^= K.mul(x, y)
    return out


def closed_form(K, gamma, s):
    p = K.pow
    q1 = [1, p(gamma, s), 1]
    q2 = [1, p(gamma, s + 1), p(gamma, 2 * s) ^ p(gamma, 2), p(gamma, s + 1), 1]
    return pmul(K, q1, q2)          # coefficients x^0 .. x^6


def cyclic_lines(K, beta, n, zeros):
    exps = sorted({z % n for z in zeros})
    H = np.array([[K.pow(beta, (i * j) % n) for j in range(n)] for i in exps], dtype=np.int64)
    lines = set()
    for c in range(3, n):
        A = H[:, [0, 1, 2, c]].T
        R, piv = rref(K, A)
        free = [i for i in range(6) if i not in piv]
        mem = []
        for f in free:
            v = np.zeros(6, dtype=np.int64)
            v[f] = 1
            for r, pc in enumerate(piv):
                v[pc] = R[r, f]
            mem.append(np.bitwise_xor.reduce(K.vmul(v[:, None], H), axis=0))
        M0, M1 = mem
        seen = set()
        for u in range(3, n):
            if u == c or u in seen:
                continue
            m = K.vmul(int(M1[u]), M0) ^ K.vmul(int(M0[u]), M1)
            zs = [int(z) for z in np.nonzero(m == 0)[0]]
            if len(zs) == 6:
                lines.add(frozenset(zs) - {0, 1, 2})
                seen.update(zs)
    return list(lines)


def main():
    from gf import Field
    for h in map(int, sys.argv[1:]):
        q, n = 1 << h, (1 << h) + 1
        K = Big(2 * h)
        beta = int(K.exp[(q - 1) % K.N])          # order q+1
        gamma = beta ^ K.inv(beta)
        assert K.pow(gamma, q) == gamma
        sigma = 1 << ((h + 1) // 2)
        for name, s in (("Tang-Ding s=2", 2), (f"C_sigma^perp s={sigma // 2}", sigma // 2)):
            G = closed_form(K, gamma, s)
            P = [1]
            for j in (s - 1, s, s + 1):
                for e in (j, -j):
                    P = pmul(K, P, [K.pow(beta, e % n), 1])     # (x + beta^e)
            in_Fq = all(K.pow(c, q) == c for c in G)
            # x^(q+1) - 1 = 0 at every root, and the six roots are distinct
            roots = {K.pow(beta, e % n) for j in (s - 1, s, s + 1) for e in (j, -j)}
            line = (f"q={q} {name}: closed form = product of (x - beta^j): {G == P}; coefficients in GF(q): {in_Fq}; "
                    f"six distinct (q+1)-th roots of unity: {len(roots) == 6 and all(K.pow(r, n) == 1 for r in roots)}")
            if q <= 128:
                lc = cyclic_lines(K, beta, n, [e for j in (s - 1, s, s + 1) for e in (j, -j)])
                dc, _ = transversals(K, lc)
                F = Field(h)
                tau = 4 if s == 2 else sigma
                de, _ = transversals(F, [frozenset(B - {0, 1, F.INF}) for B in derived_blocks(F, tau)])
                line += f"; n_k of <G_s> equal to those of D_{tau}: {dc == de}"
            print(line, flush=True)


if __name__ == "__main__":
    main()
