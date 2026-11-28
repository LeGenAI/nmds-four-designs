"""Uncovered 5-sets of D_4 / D_sigma: through T={0,1,inf,c} the uncovered points are
U(c) = {1+c, c/(1+c), 1/c, c^2, sqrt c}  (Theorem 4.5 of the manuscript).
For an uncovered 5-set S = T u {x}, count y with every 5-subset of S u {y} uncovered."""
import sys
from collections import Counter
from itertools import combinations
PRIM = {5: 0b100101, 7: 0b10000011, 9: 0b1000010001, 11: 0b100000000101}
h = int(sys.argv[1]); q = 1 << h; INF = q
exp = [0] * (2 * q); log = [0] * q; x = 1
for i in range(q - 1):
    exp[i] = x; log[x] = i; x <<= 1
    if x & q: x ^= PRIM[h]
for i in range(q - 1, 2 * q): exp[i] = exp[i - (q - 1)]
def mul(a, b): return 0 if a == 0 or b == 0 else exp[log[a] + log[b]]
def inv(a): return exp[(q - 1 - log[a]) % (q - 1)]
def div(a, b): return mul(a, inv(b))
def sq(a): return mul(a, a)
def sqrt(a): return 0 if a == 0 else exp[(log[a] * (q // 2)) % (q - 1)]
# Mobius maps as 2x2 matrices acting on points (INF = q)
def apply(m, p):
    a, b, c, d = m
    if p == INF:
        return INF if c == 0 else div(a, c)
    num = mul(a, p) ^ b; den = mul(c, p) ^ d
    return INF if den == 0 else div(num, den)
def to_std(p1, p2, p3):
    """Mobius map g with g(p1)=0, g(p2)=1, g(p3)=inf (char 2: minus = plus)."""
    # g(z) = (z - p1)(p2 - p3) / ((z - p3)(p2 - p1))
    def g(z):
        if INF in (p1, p2, p3):
            # handle by composing with a translation-free formula
            pass
        return None
    # use matrices: M1 sends p1->0, p3->inf: z -> (z-p1)/(z-p3)
    if p3 == INF:
        M1 = (1, p1, 0, 1)
    elif p1 == INF:
        M1 = (0, 1, 1, p3)
    else:
        M1 = (1, p1, 1, p3)
    s = apply(M1, p2)                      # then scale so p2 -> 1
    return (div(M1[0], s), div(M1[1], s), M1[2], M1[3])
def inverse(m):
    a, b, c, d = m
    return (d, b, c, a)                    # adjugate (char 2), projectively the inverse
def Uset(T):
    """Uncovered points through the 4-set T (as a set), via normalisation to {0,1,inf,c}."""
    p1, p2, p3, p4 = T
    g = to_std(p1, p2, p3); c = apply(g, p4)
    c1 = 1 ^ c
    loc = {c1, div(c, c1), inv(c), sq(c), sqrt(c)}
    gi = inverse(g)
    return {apply(gi, u) for u in loc}
# sanity: U(T) does not depend on the ordering of T
import random
random.seed(1)
for _ in range(200):
    T = random.sample(range(q + 1), 4)
    base = Uset(T)
    for perm in [(1, 0, 2, 3), (2, 3, 0, 1), (3, 1, 2, 0), (0, 2, 1, 3)]:
        assert Uset([T[i] for i in perm]) == base, (T, perm)
print(f"q={q}: U(T) is ordering-independent on 200 random 4-sets")
def all_uncovered(Y):
    for T in combinations(Y, 4):
        rest = set(Y) - set(T)
        if not rest <= Uset(list(T)):
            return False
    return True
counts = Counter()
for c in range(2, q):
    U = sorted(Uset([0, 1, INF, c]))
    for xx in U:
        S = [0, 1, INF, c, xx]
        k = sum(1 for y in U if y != xx and all_uncovered(S + [y]))
        counts[k] += 1
print(f"q={q}: number of all-uncovered 6-sets through an uncovered 5-set -> distribution {dict(counts)}")
