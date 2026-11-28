"""The two codes for q = 32 written out, in both models.

* Evaluation model: C_4 and C_8 (sigma = 8) on PG(1, 32), columns ordered 0, 1, alpha, ..., alpha^30, inf, with
  alpha a root of x^5 + x^2 + 1.  Prints systematic generator matrices [I_6 | P] (entries as exponents of alpha,
  '-' for 0).
* Cyclic model: length 33, beta in GF(1024) of order 33.  Tang and Ding's code has zeros beta^(+-1, +-2, +-3); the
  dual of C_sigma is (Theorem 1.1(3)) the cyclic code with zeros beta^(+-1, +-7, +-9).  Prints both generator
  polynomials over GF(32) and checks, through the transversal distribution of the derived packing at three
  coordinates, that their weight-6 designs match D_4 and D_8.
* Weight distributions of C_tau and C_tau^perp from Corollary 3.8.
"""
import sys
from fractions import Fraction
from itertools import combinations
from math import comb

import numpy as np

from gf import Field, generator_matrix, rref
from compare import derived_blocks, transversals

F = Field(5)
q, INF = F.q, F.INF
ORDER = [0] + [int(F.exp[i]) for i in range(31)] + [INF]


def lg(x):
    return "-" if x == 0 else str(int(F.log[x]))


def systematic(tau):
    G = generator_matrix(F, tau, ORDER)
    R, piv = rref(F, G)
    return R, piv


print("== evaluation model, columns 0, 1, a, ..., a^30, inf")
for tau in (4, 8):
    R, piv = systematic(tau)
    print(f"C_{tau}: pivots {piv}")
    for row in R:
        print("  " + " ".join(f"{lg(int(x)):>2}" for x in row[6:]))

# ---- cyclic model in GF(1024)
K = Field(10)
Q = K.q
gK = 2  # primitive element of GF(1024) for PRIM[10]
# alpha in GF(1024): element of order 31 with alpha^5 + alpha^2 + 1 = 0
alphaK = None
for k in range(1, 31):
    a = K.pow(gK, 33 * k)
    if K.pow(a, 5) ^ K.pow(a, 2) ^ 1 == 0:
        alphaK = a
        break
assert alphaK is not None
to_alpha = {0: 0}
for i in range(31):
    to_alpha[K.pow(alphaK, i)] = int(F.exp[i])     # GF(1024) element -> GF(32) element


def as32(x):
    return to_alpha[x]


def gamma(beta, i):
    return K.pow(beta, i) ^ K.pow(beta, (33 - i) % 33)


best = None
for m in range(1, 33):
    if m % 3 == 0 or m % 11 == 0:
        continue
    beta = K.pow(gK, 31 * m)
    g1 = as32(gamma(beta, 1))
    key = int(F.log[g1])
    if best is None or key < best[0]:
        best = (key, beta)
beta = best[1]


def polymul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] ^= F.mul(x, y)
    return out


def genpoly(D):
    g = [1]
    for i in D:
        g = polymul(g, [1, as32(gamma(beta, i)), 1])       # x^2 + gamma_i x + 1, low degree first
    return g


print(f"== cyclic model: beta of order 33 with beta + 1/beta = a^{best[0]}")
for name, D in (("Tang-Ding, zeros beta^(+-1,+-2,+-3)", (1, 2, 3)), ("C_8^perp, zeros beta^(+-1,+-7,+-9)", (1, 7, 9))):
    g = genpoly(D)
    print(f"{name}: g(x) coefficients (x^0..x^6) as powers of a: {[lg(c) for c in g]}")
    print(f"   gamma_i = beta^i + beta^-i: {[(i, lg(as32(gamma(beta, i)))) for i in D]}")

# derived packing of the cyclic designs at coordinates {0, 1, 2}: dependent 6-sets of the check matrix
# H = (beta^(i j))_(i in +-D, j < 33) over GF(1024)


def cyclic_design_lines(D):
    exps = sorted({i % 33 for i in D} | {(-i) % 33 for i in D})
    H = np.array([[K.pow(beta, (i * j) % 33) for j in range(33)] for i in exps], dtype=np.int64)

    def kernel_combos(cols):
        A = H[:, cols].T
        R, piv = rref(K, A)
        free = [i for i in range(6) if i not in piv]
        basis = []
        for f in free:
            v = np.zeros(6, dtype=np.int64)
            v[f] = 1
            for r, pc in enumerate(piv):
                v[pc] = R[r, f]
            basis.append(np.bitwise_xor.reduce(K.vmul(v[:, None], H), axis=0))
        return basis

    lines = set()
    for c in range(3, 33):
        M0, M1 = kernel_combos([0, 1, 2, c])
        seen = set()
        for u in range(3, 33):
            if u == c or u in seen:
                continue
            a, b = int(M0[u]), int(M1[u])
            mem = K.vmul(b, M0) ^ K.vmul(a, M1)
            zs = [int(z) for z in np.nonzero(mem == 0)[0]]
            if len(zs) == 6:
                lines.add(frozenset(zs) - {0, 1, 2})
                seen.update(zs)
    return lines


for (name, D), tau in zip((("Tang-Ding", (1, 2, 3)), ("C_8^perp", (1, 7, 9))), (4, 8)):
    lc = list(cyclic_design_lines(D))
    le = [frozenset(B - {0, 1, INF}) for B in derived_blocks(F, tau)]
    dc, _ = transversals(K, lc)
    de, _ = transversals(F, le)
    print(f"{name} cyclic: {len(lc)} triples, transversals {dc}; D_{tau}: {de}; equal: {dc == de}")

# ---- weight distributions (Corollary 3.8 and the expansions after it), q = 32
qq = Fraction(q)
A = {
    q - 5: qq * (qq - 8) * (qq - 2) * (qq - 1) ** 2 * (qq + 1) / 720,
    q - 4: qq * (qq - 2) * (qq - 1) ** 2 * (qq + 1) / 24,
    q - 3: qq ** 2 * (qq - 2) * (qq - 1) ** 2 * (qq + 1) / 48,
    q - 2: qq * (qq - 1) ** 2 * (qq + 1) * (2 * qq ** 2 + 7 * qq + 20) / 36,
    q - 1: qq * (qq - 1) * (qq + 1) * (9 * qq ** 3 + 13 * qq ** 2 - 6 * qq + 80) / 48,
    q: (qq - 1) * (qq + 1) * (44 * qq ** 4 + 21 * qq ** 3 + 49 * qq ** 2 - 114 * qq + 120) / 120,
    q + 1: qq * (qq - 1) ** 2 * (qq + 1) * (53 * qq ** 2 - 26 * qq + 32) / 144,
}
assert all(v.denominator == 1 for v in A.values())
assert 1 + sum(A.values()) == q ** 6
print("weights of C_tau (q = 32):", {w: int(v) for w, v in A.items()})
# dual by MacWilliams
n = q + 1
Bd = {}
for j in range(n + 1):
    s = Fraction(0)
    full = {0: 1, **{w: int(v) for w, v in A.items()}}
    for w, aw in full.items():
        # Krawtchouk K_j(w) for q-ary
        s += aw * sum((-1) ** i * (q - 1) ** (j - i) * comb(w, i) * comb(n - w, j - i) for i in range(j + 1))
    Bd[j] = s / q ** 6
assert all(v.denominator == 1 and v >= 0 for v in Bd.values())
print("weights of C_tau^perp (q = 32):", {j: int(v) for j, v in Bd.items() if v})
