"""Small GF(2^h) toolkit for the examples: log tables, projective line PG(1,q), Mobius maps and the
evaluation codes C_tau of the forms A + t^tau B (deg A, deg B <= 2).

Points of PG(1,q) are the integers 0..q-1 (field elements in the polynomial basis) and q (infinity).
"""
import numpy as np

PRIM = {5: 0b100101, 6: 0b1000011, 7: 0b10000011, 8: 0b100011101, 9: 0b1000010001, 10: 0b10000001001,
        11: 0b100000000101, 12: 0b1000001010011, 13: 0b10000000011011}


class Field:
    def __init__(self, h):
        self.h, self.q, self.N = h, 1 << h, (1 << h) - 1
        q, N = self.q, self.N
        self.exp = np.zeros(2 * N, dtype=np.int64)
        self.log = np.full(q, -1, dtype=np.int64)
        x = 1
        for i in range(N):
            self.exp[i] = x
            self.log[x] = i
            x <<= 1
            if x & q:
                x ^= PRIM[h]
        self.exp[N:] = self.exp[:N]
        self.INF = q

    # scalar arithmetic
    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        return int(self.exp[(self.log[a] + self.log[b]) % self.N])

    def inv(self, a):
        return int(self.exp[(-self.log[a]) % self.N])

    def div(self, a, b):
        return self.mul(a, self.inv(b))

    def pow(self, a, e):
        if a == 0:
            return 0 if e else 1
        return int(self.exp[(self.log[a] * e) % self.N])

    # vector arithmetic
    def vmul(self, a, b):
        a = np.asarray(a, dtype=np.int64)
        b = np.asarray(b, dtype=np.int64)
        la = self.log[np.where(a != 0, a, 1)]
        lb = self.log[np.where(b != 0, b, 1)]
        return np.where((a != 0) & (b != 0), self.exp[(la + lb) % self.N], 0)

    def vpow(self, a, e):
        a = np.asarray(a, dtype=np.int64)
        la = self.log[np.where(a != 0, a, 1)]
        return np.where(a != 0, self.exp[(la * e) % self.N], 0 if e else 1)

    def frob(self, P, k=1):
        """t -> t^(2^k) on a point of PG(1,q)."""
        return P if P == self.INF else self.pow(P, 1 << k)

    # Mobius maps as 2x2 matrices acting on (x : y), with t = (t : 1) and infinity = (1 : 0)
    def hom(self, P):
        return (1, 0) if P == self.INF else (P, 1)

    def apply(self, M, P):
        (a, b), (c, d) = M
        x, y = self.hom(P)
        X = self.mul(a, x) ^ self.mul(b, y)
        Y = self.mul(c, x) ^ self.mul(d, y)
        return self.INF if Y == 0 else self.div(X, Y)

    def to_01inf(self, P1, P2, P3):
        """The Mobius map sending P1, P2, P3 to 0, 1, infinity."""
        (p1, r1), (p2, r2), (p3, r3) = self.hom(P1), self.hom(P2), self.hom(P3)
        # linear forms vanishing at P1 and P3: l(x, y) = r x + p y (characteristic 2)
        l1 = (r1, p1)
        l3 = (r3, p3)
        v1 = self.mul(l1[0], p2) ^ self.mul(l1[1], r2)
        v3 = self.mul(l3[0], p2) ^ self.mul(l3[1], r2)
        lam = self.div(v1, v3)
        return (l1, (self.mul(lam, l3[0]), self.mul(lam, l3[1])))

    def points(self):
        return list(range(self.q)) + [self.INF]


def exponents(tau):
    return [0, 1, 2, tau, tau + 1, tau + 2]


def generator_matrix(F, tau, order=None):
    """6 x (q+1) matrix of the evaluation code C_tau; column at t is (t^e)_e, at infinity e_(tau+2)."""
    E = exponents(tau)
    order = order if order is not None else F.points()
    G = np.zeros((6, len(order)), dtype=np.int64)
    for j, P in enumerate(order):
        for i, e in enumerate(E):
            if P == F.INF:
                G[i, j] = 1 if e == tau + 2 else 0
            else:
                G[i, j] = F.pow(P, e) if (P or e) else 1
    return G


def rref(F, M):
    M = np.array(M, dtype=np.int64)
    r, piv = 0, []
    for c in range(M.shape[1]):
        nz = [i for i in range(r, M.shape[0]) if M[i, c]]
        if not nz:
            continue
        M[[r, nz[0]]] = M[[nz[0], r]]
        M[r] = F.vmul(F.inv(int(M[r, c])), M[r])
        for i in range(M.shape[0]):
            if i != r and M[i, c]:
                M[i] ^= F.vmul(int(M[i, c]), M[r])
        piv.append(c)
        r += 1
        if r == M.shape[0]:
            break
    return M, piv


def blocks_through(F, tau, T):
    """Blocks (dependent 6-sets of C_tau, i.e. zero sets of members of W_tau with six zeros) containing the
    4-set T, together with the unpaired points of T.  Works through the 2-dim pencil of members vanishing on T."""
    pts = F.points()
    G = generator_matrix(F, tau, pts)
    idx = {P: k for k, P in enumerate(pts)}
    # members = coefficient vectors c with c . G[:, P] = 0 for P in T; kernel of the 4 x 6 system
    A = G[:, [idx[P] for P in T]].T
    R, piv = rref(F, A)
    free = [i for i in range(6) if i not in piv]
    basis = []
    for f in free:
        v = np.zeros(6, dtype=np.int64)
        v[f] = 1
        for row, pc in enumerate(piv):
            v[pc] = R[row, f]
        basis.append(v)
    assert len(basis) == 2, "five points of T dependent"
    vals = [np.bitwise_xor.reduce(F.vmul(b[:, None], G), axis=0) for b in basis]   # values of the two members
    blocks, unpaired, seen = set(), [], set()
    for P in pts:
        if P in T or P in seen:
            continue
        a, b = int(vals[0][idx[P]]), int(vals[1][idx[P]])
        assert (a, b) != (0, 0), "dependent 5-set"
        # member vanishing at P: b*M0 + a*M1
        member = F.vmul(b, vals[0]) ^ F.vmul(a, vals[1])
        zeros = [pts[k] for k in np.nonzero(member == 0)[0]]
        assert len(zeros) in (5, 6), zeros
        if len(zeros) == 6:
            blocks.add(frozenset(zeros))
            seen.update(zeros)
        else:
            unpaired.append(P)
    return blocks, unpaired
