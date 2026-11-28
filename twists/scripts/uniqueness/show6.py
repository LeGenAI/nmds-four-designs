import sys
import numpy as np
h = int(sys.argv[1]); ds = [int(x) for x in sys.argv[2:]]
sys.argv = ['classify6.py', str(h)]
import classify6 as C
q, N, INF = C.q, C.N, C.INF
for d in ds:
    G = C.gens(d)
    cyc = {}
    for wt, basis in C.weight_vectors(d).items():
        for v in C.lines(basis):
            R = C.closure(v[None, :], G)
            if R.shape[0] <= 6:
                cyc.setdefault(C.key(R), R)
    allsub = dict(cyc); frontier = dict(cyc)
    while frontier:
        nxt = {}
        for R in frontier.values():
            for Cc in cyc.values():
                S, _ = C.rref(np.vstack([R, Cc]))
                if R.shape[0] < S.shape[0] <= 6:
                    nxt.setdefault(C.key(S), S)
        frontier = {k: v for k, v in nxt.items() if k not in allsub}; allsub.update(frontier)
    for R in allsub.values():
        if R.shape[0] != 6:
            continue
        # torus weights present: exponent a of t^a component; detect by projecting onto F_a
        exps = []
        for a in range(N):
            Fa = np.array([0] + [C.pw(t, a) for t in range(1, q)] + [0])
            # check whether some vector of R restricted to F_q^* is a multiple of t^a
            sub = R[:, 1:q]
            M, _ = C.rref(np.vstack([sub, Fa[1:q][None, :]]))
            if M.shape[0] == C.rref(sub)[0].shape[0]:
                exps.append(a)
        print(f"h={h} d={d}: six-dim submodule with exponents (mod {N}) {exps}; values at 0/inf used: "
              f"{bool(R[:, 0].any())}/{bool(R[:, INF].any())}; NMDS-test {C.nmds_and_design(R)[:2]}")
