"""Compare the designs D_4 (Tang-Ding) and D_sigma for q = 2^h, h odd.

The derived packing of a design D at {0, 1, inf} consists of the triples {x, y, z} with {0, 1, inf, x, y, z} a
block.  Since PGL(2, q) is 3-transitive and preserves D, the derived packings at all 3-sets are isomorphic, so the
isomorphism invariants of this packing are invariants of D.  We print
  * the number of triples, and the number of pairs {x, y} in no triple (Theorem 4.5: the same pairs for both
    designs, x ~ y iff y is one of 1+x, x/(1+x), 1/x, x^2, sqrt x);
  * the transversal distribution: for every two disjoint triples l, m, the number of triples meeting both; this
    equals 9 minus the number of uncovered pairs between l and m;
  * for q <= 128, the PGammaL(2, q)-orbits on blocks (orbit length, stabiliser order, number of triples);
  * whether the blocks through {0, 1, inf, alpha} are the orbits of an element of PGammaL(2, q).

Usage: python3 compare.py h [h ...]
"""
import sys
from collections import Counter
from itertools import permutations, product

import numpy as np

from gf import Field, blocks_through


def derived_blocks(F, tau):
    blocks = set()
    for c in range(2, F.q):
        bl, _ = blocks_through(F, tau, (0, 1, F.INF, c))
        blocks |= bl
    return blocks


def image(F, M, B):
    return frozenset(F.apply(M, P) for P in B)


def stab_and_canon(F, B):
    Bl = sorted(B)
    best, stab = None, 0
    trip_images = [image(F, F.to_01inf(*y), B) for y in permutations(Bl, 3)]
    for k in range(F.h):
        Bk = [F.frob(P, k) for P in Bl]
        S0 = image(F, F.to_01inf(Bk[0], Bk[1], Bk[2]), Bk)
        stab += sum(1 for S in trip_images if S == S0)
        for y in permutations(Bk, 3):
            key = tuple(sorted(image(F, F.to_01inf(*y), Bk)))
            if best is None or key < best:
                best = key
    return stab, best


def transversals(F, lines):
    """Distribution of the number of triples meeting both of two disjoint triples."""
    L = len(lines)
    pts = sorted(set().union(*lines))
    through = {x: [] for x in pts}
    for i, l in enumerate(lines):
        for x in l:
            through[x].append(i)
    through = {x: np.array(v) for x, v in through.items()}
    third = {}
    for l in lines:
        a, b, c = sorted(l)
        third[frozenset((a, b))] = third[frozenset((a, c))] = third[frozenset((b, c))] = 1
    uncovered = {x: [y for y in pts if y != x and frozenset((x, y)) not in third] for x in pts}
    dist = Counter()
    for i, l in enumerate(lines):
        meet = np.zeros(L, dtype=bool)
        for x in l:
            meet[through[x]] = True
        cnt = np.zeros(L, dtype=np.int64)
        for x in l:
            for y in uncovered[x]:
                np.add.at(cnt, through[y], 1)
        disjoint = ~meet
        e = cnt[disjoint]
        dist.update(Counter((9 - e).tolist()))
    return {k: v // 2 for k, v in sorted(dist.items())}, {x: sorted(u) for x, u in uncovered.items()}


def pairing_is_semilinear(F, pairs):
    (u1, v1), (u2, v2), (u3, v3) = pairs[:3]
    for k in range(F.h):
        for (a1, b1), (a2, b2), (a3, b3) in product(((u1, v1), (v1, u1)), ((u2, v2), (v2, u2)),
                                                     ((u3, v3), (v3, u3))):
            A = F.to_01inf(F.frob(a1, k), F.frob(a2, k), F.frob(a3, k))
            B = F.to_01inf(b1, b2, b3)
            if all({F.apply(A, F.frob(x, k)), F.apply(A, F.frob(y, k))} == {F.apply(B, x), F.apply(B, y)}
                   for x, y in pairs):
                return True
    return False


def main():
    for h in map(int, sys.argv[1:]):
        F = Field(h)
        q, INF = F.q, F.INF
        sigma = 1 << ((h + 1) // 2)
        order = q * (q * q - 1) * h
        gammas = {}
        for name, tau in (("D_4", 4), ("D_sigma", sigma)):
            blocks = derived_blocks(F, tau)
            lines = [frozenset(B - {0, 1, INF}) for B in blocks]
            dist, unc = transversals(F, lines)
            gammas[name] = unc
            line = f"q={q} {name} (tau={tau}): {len(lines)} triples; transversal distribution {dist}"
            if q <= 128:
                orbits = {}
                for B in blocks:
                    st, canon = stab_and_canon(F, B)
                    orbits.setdefault(canon, []).append(st)
                lens = sorted((order // v[0], v[0], len(v)) for v in orbits.values())
                line += f"; PGammaL-orbits on blocks (length, stabiliser, triples): {lens}"
            bl, _ = blocks_through(F, tau, (0, 1, INF, 2))
            pairs = [tuple(sorted(B - {0, 1, INF, 2})) for B in bl]
            line += f"; pairing through {{0,1,inf,alpha}} induced by PGammaL: {pairing_is_semilinear(F, pairs)}"
            print(line, flush=True)
        print(f"q={q} uncovered pairs identical for both designs: {gammas['D_4'] == gammas['D_sigma']}", flush=True)


if __name__ == "__main__":
    main()
