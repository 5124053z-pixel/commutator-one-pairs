"""Hand-derived claim: with xi = D ([D,z] = hb), y = z, a = 2 hb, H = 2 xi + 1, m = 1/z,
Kiselev's  Z = m (H^2 - 1), K0 = H + a m / 2, A = Z^2 + 24 K0, B = Z A + 12 H Z + 216 y  satisfy
   A = 48 P_g + 24,   B = 216 Q_g + (polynomial in P_g),   g = c * s (s + 1),  c^2 = 1/3,
where (P_g, Q_g) is the Airy pair of the family.  Checked with fh.py (symbolic g = a2 s^2 + a1 s + a0)."""
import sys; import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'spectral'))
import sympy as sp, flint, fh
from fh import mul, add, clean, ONE, hb, w, z
a0, a1, a2 = sp.symbols('a0 a1 a2')
P, Q = fh.pair([a0, a1, a2])
sc = lambda A, c: clean({k: v*c for k, v in A.items()})
fn = lambda e: clean({0: e})
D = {1: ONE}
H = add(sc(D, 2), fn(ONE))
Zk = mul(fn(w), add(mul(H, H), fn(ONE), -1))
K0 = add(H, fn(hb*w))
A = add(mul(Zk, Zk), sc(K0, 24))
B = add(add(mul(Zk, A), sc(mul(H, Zk), 12)), fn(216*z))
# specialise g = a2 (s^2 + s): a0 = 0, a1 = a2, and reduce modulo 3 a2^2 - 1
gens = fh.ctx.gens(); names = [str(g) for g in gens]
ia0, ia1, ia2 = names.index('a0'), names.index('a1'), names.index('a2')
def spec(Op):
    out = {}
    for k, v in Op.items():
        d = {}
        for e, c in v.to_dict().items():
            if e[ia0] != 0: continue
            n = e[ia1] + e[ia2]                      # a1 -> a2
            e2 = list(e); e2[ia0] = 0; e2[ia1] = 0; e2[ia2] = n % 2
            c2 = c*flint.fmpq(1, 3**(n//2))          # a2^2 -> 1/3
            d[tuple(e2)] = d.get(tuple(e2), 0) + c2
        p = fh.ctx.from_dict({e: c for e, c in d.items() if c != 0})
        if p != 0: out[k] = p
    return out
Ps, Qs = spec(P), spec(Q)
dA = add(add(A, sc(Ps, 48), -1), fn(24*ONE), -1)
print('A - 48 P_g - 24 =', dA if dA else 0)
A2 = fh.a2
for s in (216, 72):
    dB = add(B, sc(Qs, s*A2), -1)
    print('B - %d*a2*Q_g : orders %s' % (s, sorted(dB)))
    dB2 = add(B, sc(Qs, s), -1)
    print('B - %d*Q_g    : orders %s' % (s, sorted(dB2)))
# find B = alpha*a2*Q_g + beta + gamma*P_g (alpha, beta, gamma rational)
import itertools
for alpha in (648, 216, 72, 1944):
    R = add(B, sc(Qs, alpha*A2), -1)
    print('alpha =', alpha, ' remainder orders', sorted(R), ' top:', {k: str(R[k])[:70] for k in sorted(R)[-1:]})
