"""Checks for the evenness of chi in hbar (paper, Proposition on evenness).

alpha : automorphism d -> d - hb/(2z)   (conjugation by z^(1/2))
tau   : anti-automorphism z -> z, d -> d, hb -> -hb
adj   : formal adjoint, anti-automorphism z -> z, d -> -d (hb fixed)

(1) tau(alpha(P)) = alpha(P) and tau(alpha(Q)) = alpha(Q)
(2) chi[P^t, Q^t] = chi[P, Q]      (duality by the bilinear concomitant)
(3) chi is even in hb
"""
import sys
import sympy as sp
import flint
import fh
from fh import mul, add, clean, nz, ONE, ZERO, hb, w, ctx

HB = fh.NAMES.index('hb')


def flip(p):
    return ctx.from_dict({e: (-c if e[HB] % 2 else c) for e, c in p.to_dict().items()})


def alpha(A):
    base = {1: ONE, 0: -hb * w * flint.fmpq(1, 2)}
    out, pw = {}, {0: ONE}
    for i in range(max(A) + 1):
        if i in A:
            out = add(out, mul({0: A[i]}, pw))
        pw = mul(pw, base)
    return out


def tau(A):
    out = {}
    for i, c in A.items():
        out = add(out, mul({i: ONE}, {0: flip(c)}))
    return out


def adj(A):
    out = {}
    for i, c in A.items():
        out = add(out, mul({i: ONE * (-1) ** i}, {0: c}))
    return out


a0, a1, a2 = sp.symbols('a0 a1 a2')
CASES = {'s^2': [0, 0, 1], 'a2 s^2+a1 s+a0': [a0, a1, a2], 's^3': [0, 0, 0, 1],
         's^3+a1 s+a0': [a0, a1, 0, 1]}
ok = True
for name, gc in CASES.items():
    P, Q = fh.pair(gc)
    assert fh.comm_is_one(P, Q)
    Pt, Qt = alpha(P), alpha(Q)
    r1 = (tau(Pt) == Pt, tau(Qt) == Qt)
    chi = fh.charpoly(fh.bmatrix(P, Q))
    chit = fh.charpoly(fh.bmatrix(adj(P), adj(Q)))
    r2 = chi == chit
    r3 = chi == flip(chi)
    print(name, 'tau-symmetric (P,Q):', r1, ' chi adjoint = chi:', r2, ' chi even:', r3, flush=True)
    ok = ok and all(r1) and r2 and r3
print('RESULT:', 'PASS' if ok else 'FAIL')
