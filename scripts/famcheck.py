import sys
from fractions import Fraction as F
from math import comb
import psdo
from family import run
d = int(sys.argv[1]); psdo.T = int(sys.argv[2])
Q, C = run(d, F(d, 2))
ordQ = max(max(e for e, c in v.items() if c) for v in Q.values())
kappa = C.get(0, {}).get(0)
pred = F((-1)**d * comb(2*d, d), 4**d)
print('d=%d ord P=%d ord Q=%d  [P,Q]=%s  nonconst=%s  pred C(-1/2,d)=%s' % (d, 2*d, ordQ, kappa, {k: v for k, v in C.items() if k != 0 or set(v) != {0}}, pred))
