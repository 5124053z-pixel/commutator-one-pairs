# Test: does general g quantize?  Guess: W = z^{-1/2} g(d_z) z^{-1/2}, P = W^2 + d_z  (gauge: W = X g(-X th), xi = X(1/2 - th))
# Q = combination of (P^{k/2})_+, k odd <= 2d-1.  Print C_k = [P,(P^{k/2})_+].
import sys
from fractions import Fraction as F
import psdo
def rising(k):
    p = {0: F(1)}
    for j in range(k):
        q = {}
        for e, c in p.items():
            q[e+1] = q.get(e+1, 0) + c; q[e] = q.get(e, 0) + j*c
        p = {e: c for e, c in q.items() if c}
    return p
def Wop(g):  # g = list of coeffs g_0..g_d
    W = {}
    for k, gk in enumerate(g):
        if gk: W[k+1] = {e: F(gk)*(-1)**k*c for e, c in rising(k).items()}
    return W
def run(g, xi=None, T=30):
    psdo.T = T
    d = len(g)-1
    W = Wop(g)
    if xi is None: xi = {1: {0: F(1, 2), 1: F(-1)}}
    P = psdo.add(psdo.mul(W, W), xi)
    if d % 2: W = {k: {e: -c for e, c in v.items()} for k, v in W.items()}   # sqrt needs a monic top; W^2 unchanged
    S = psdo.sqrt(P, d+1, 1, W[d+1], 2*d*(2*d+1)+6)
    SS = psdo.add(psdo.mul(S, S), P, -1)
    assert all(e < -T//2 or k < 2*(d+1) - (2*d*(2*d+1)+6) for k, v in SS.items() for e in v), 'sqrt check failed'
    # check S*S = P on kept part
    pw = dict(S); out = {}
    for k in range(1, 2*d, 2):
        Q = psdo.plus(pw)
        C = psdo.plus(psdo.add(psdo.mul(P, Q), psdo.mul(Q, P), -1))
        out[k] = (Q, C)
        pw = psdo.mul(psdo.mul(pw, S), S)
    return P, out
if __name__ == '__main__':
    g = [F(x) for x in sys.argv[1].split(',')]
    P, out = run(g)
    for k, (Q, C) in out.items():
        print('k=%d  [P,(P^{k/2})_+] =' % k, {a: {e: str(c) for e, c in v.items()} for a, v in sorted(C.items())})
