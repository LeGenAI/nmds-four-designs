"""Is M(E) = #{3-dim U containing 1 inside a kernel of x^(2^b) + c x^(2^a) + (c+1) x}
invariant under E -> s E (s a unit mod h)?  E = {0, a, b}; all translates/scalings
are reduced to the form {0, a, b} by choosing 0 as one element."""
import sys, math, itertools, random
import numpy as np
from numba import njit
from collide import primitive_poly, tables

@njit(cache=True)
def gab(h, a, b, exp, log):
    q = 1 << h; n = q - 1; ta = (1 << a) % n; tb = (1 << b) % n
    out = np.empty(q // 2 - 1, dtype=np.int32); k = 0
    for x in range(2, q, 2):
        lx = np.int64(log[x])
        num = exp[(lx * tb) % n] ^ x
        den = exp[(lx * ta) % n] ^ x
        if den == 0:
            out[k] = -1          # x in F_{2^gcd(a,h)}: c undefined (all of that subfield is killed)
        elif num == 0:
            out[k] = 0
        else:
            out[k] = exp[(np.int64(log[num]) - np.int64(log[den])) % n]
        k += 1
    return out

def M(h, a, b, exp, log):
    g = gab(h, a, b, exp, log)
    g = g[g >= 0]
    _, cnt = np.unique(g, return_counts=True)
    # number of 3-dim subspaces of K (dim d) containing 1 = gauss binomial [d-1 choose 2]_2
    def gb(n, k):
        num = den = 1
        for i in range(k):
            num *= (2 ** (n - i) - 1); den *= (2 ** (i + 1) - 1)
        return num // den
    return sum(gb(int(round(math.log2(2 * f + 2))) - 1, 2) for f in cnt.tolist() if 2 * f + 2 >= 8)

def canon(h, E):
    return sorted(E)

def _main():
  h = int(sys.argv[1]); trials = int(sys.argv[2])
  p = primitive_poly(h); exp, log = tables(h, p)
  random.seed(1)
  units = [s for s in range(1, h) if math.gcd(s, h) == 1]
  for _ in range(trials):
      while True:
          a, b = sorted(random.sample(range(1, h), 2))
          if math.gcd(a, h) == 1 and math.gcd(b, h) == 1 and math.gcd(b - a, h) == 1:
              break
      vals = []
      for s in units[:6]:
          E = sorted({0, (s * a) % h, (s * b) % h})
          vals.append((s, E, M(h, E[1], E[2], exp, log)))
      print(f"h={h} E={{0,{a},{b}}}: " + "  ".join(f"s={s}->{E}:{m}" for s, E, m in vals), flush=True)

if __name__ == "__main__":
    _main()
