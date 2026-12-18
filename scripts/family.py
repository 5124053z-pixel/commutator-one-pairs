# Conjecture: L = X^{d+1} beta_d(th), beta_d = prod_{j=0}^{d-1} (th - (d-1)/2 + j); P = L^2 + X (c - th);
# Q = (P^{(2d-1)/2})_+ ; then [P,Q] is a nonzero constant (for c = d/2?).
import sys
from fractions import Fraction as F
import psdo
def beta(d):
    p = {0: F(1)}
    for j in range(d):
        r = F(d-1, 2) - j      # root
        q = {}
        for e, c in p.items():
            q[e+1] = q.get(e+1, 0) + c; q[e] = q.get(e, 0) - r*c
        p = {e: c for e, c in q.items() if c}
    return p
def run(d, c):
    w, u = d+1, 2*d+1
    b = beta(d)
    L = {w: b}
    P = psdo.add(psdo.mul(L, L), {1: {0: F(c), 1: F(-1)}})
    S = psdo.sqrt(P, w, u, b, 2*d+2)
    pw = {0: {0: F(1)}}
    for _ in range(2*d-1): pw = psdo.mul(pw, S)
    Q = psdo.plus(pw)
    C = psdo.plus(psdo.add(psdo.mul(P, Q), psdo.mul(Q, P), -1))
    return Q, C
if __name__ == "__main__":
  d = int(sys.argv[1]); psdo.T = int(sys.argv[2])
  for c in [F(d, 2)] + [F(x, 2) for x in range(-2, 2*d+3) if F(x, 2) != F(d, 2)]:
      Q, C = run(d, c)
      nz = {k: v for k, v in C.items() if v}
      print('d=%d c=%s  [P,Q] =' % (d, c), nz if len(str(nz)) < 200 else str(sorted(nz))[:200], flush=True)
      if list(nz) == [0] and list(nz[0]) == [0]: break
