# For g = s^d: compare the closed-formula Q (with [P,Q] = 1) with (P^{(2d-1)/2})_+.
# Expected: (P^{(2d-1)/2})_+ = c_d * Q with c_d = binom(2d,d)/4^d  (square root normalized so that P^{1/2} = W + ...).
import sys
from fractions import Fraction as F
from math import comb
import psdo, gtest, closed
def Qclosed(g):
    d = len(g)-1
    W = gtest.Wop(g)
    P = psdo.add(psdo.mul(W, W), {1: {0: F(1, 2), 1: F(-1)}})
    Q = {-1: {0: F(1)}}; WPj = W; h = closed.hcoef(g)
    for j in range(d):
        hj = closed.polyop([h.get(j, {}).get(a, 0) for a in range(d)])
        if hj: Q = psdo.add(Q, psdo.mul(hj, WPj))
        WPj = psdo.mul(WPj, P)
    return Q
if __name__ == '__main__':
    ok = True
    for d in [int(x) for x in sys.argv[1:]] or [1, 2, 3, 4]:
        g = [F(0)]*d + [F(1)]
        P, out = gtest.run(g)
        Qf = out[2*d-1][0]                     # (S^{2d-1})_+ with S = (-1)^d (W + ...) (monic top)
        c = F(comb(2*d, d), 4**d) * (-1)**d    # sign from the normalization of S
        diff = psdo.add(Qf, {k: {e: c*v for e, v in f.items()} for k, f in Qclosed(g).items()}, -1)
        good = not diff; ok &= good
        print('d=%d  (P^{(2d-1)/2})_+ = binom(2d,d)/4^d * Q : %s' % (d, 'OK' if good else 'FAIL %s' % str(diff)[:200]))
    print('ALL OK' if ok else 'SOME FAILED')
