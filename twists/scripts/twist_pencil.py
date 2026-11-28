"""Pencil statistics for W_tau = Sym^2 V (x) V^(tau), tau = 2^j, over GF(2^h).

Through T = {0, inf, 1, c} the forms are beta + alpha t + delta t^(tau-1) + gamma t^tau
(after dividing by t).  For each c we split the points t not in T by the pencil member
vanishing there and record m_r = number of extra zeros of member r.
lambda(c) = sum C(m_r, 2); a1(c) = #{r : m_r = 1}; base = #points where the whole
pencil vanishes (dependent 5-sets).
"""
import sys
from collections import Counter

import numpy as np

PRIM = {12: 0b1000001010011, 13: 0b10000000011011, 5: 0b100101, 6: 0b1000011, 7: 0b10000011, 8: 0b100011101,
        9: 0b1000010001, 10: 0b10000001001, 11: 0b100000000101}


def field(h):
    q = 1 << h
    exp = np.zeros(2 * q, dtype=np.int64)
    log = np.full(q, -1, dtype=np.int64)
    x = 1
    for i in range(q - 1):
        exp[i] = x
        log[x] = i
        x <<= 1
        if x & q:
            x ^= PRIM[h]
    exp[q - 1:2 * (q - 1)] = exp[:q - 1]
    return q, exp, log


def run(h, j, want_detail=False):
    q, exp, log = field(h)
    n1 = q - 1
    tau = 1 << j
    ts = np.arange(1, q, dtype=np.int64)          # nonzero elements
    lt = log[ts]

    def mul(a, b):
        out = np.zeros(np.broadcast(a, b).shape, dtype=np.int64)
        nz = (a != 0) & (b != 0)
        la = log[np.where(a != 0, a, 1)]
        lb = log[np.where(b != 0, b, 1)]
        out = np.where(nz, exp[(la + lb) % n1], 0)
        return out

    def powv(e):
        return exp[(lt * e) % n1]

    t1 = ts
    tm = powv(tau - 1)
    tt = powv(tau)
    stats = {}
    for c in range(2, q):
        lc = log[c]
        c1 = exp[(lc * (tau - 1)) % n1]
        ct = exp[(lc * tau) % n1]
        inv1c = exp[(-log[1 ^ c]) % n1]
        # basis 1: delta=1,gamma=0 ; basis 2: delta=0,gamma=1
        a1 = int(mul(np.int64(1 ^ c1), np.int64(inv1c)))
        b1 = a1 ^ 1
        a2 = int(mul(np.int64(1 ^ ct), np.int64(inv1c)))
        b2 = a2 ^ 1
        F1 = b1 ^ mul(np.int64(a1), t1) ^ tm
        F2 = b2 ^ mul(np.int64(a2), t1) ^ tt
        mask = (ts != 1) & (ts != c)
        F1 = F1[mask]
        F2 = F2[mask]
        base = int(np.sum((F1 == 0) & (F2 == 0)))
        ok = ~((F1 == 0) & (F2 == 0))
        F1 = F1[ok]
        F2 = F2[ok]
        # ratio r = F1/F2 as a code: q for infinity
        r = np.where(F2 == 0, q, 0)
        nz = F2 != 0
        r = np.where(nz & (F1 != 0), exp[(log[np.where(F1 != 0, F1, 1)] - log[np.where(F2 != 0, F2, 1)]) % n1], r)
        cnt = Counter(Counter(r.tolist()).values())
        lam = sum(m * (m - 1) // 2 * k for m, k in cnt.items())
        stats[c] = (lam, cnt.get(1, 0), base, max(cnt) if cnt else 0)
    return q, stats


if __name__ == "__main__":
    for h in map(int, sys.argv[1:]):
        for j in range(1, h):
            q, st = run(h, j)
            lam = Counter(v[0] for v in st.values())
            a1 = Counter(v[1] for v in st.values())
            base = Counter(v[2] for v in st.values())
            mx = max(v[3] for v in st.values())
            tag = "DESIGN" if len(lam) == 1 and set(base) == {0} else ""
            print(f"h={h} j={j:2d} lam={dict(sorted(lam.items()))} a1={dict(sorted(a1.items()))} "
                  f"base={dict(sorted(base.items()))} maxm={mx} {tag}", flush=True)
