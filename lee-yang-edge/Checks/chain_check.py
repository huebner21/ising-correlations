"""Independent checks for the chain in the Lee-Yang paper. Standard library only."""
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")
getcontext().prec = 70
# Compare the threshold polynomial with the analytic spectrum and the saddle.
checks = 0
for n in range(1, 25):
    c = [F(comb(n, j-n)*2**(2*n-j), comb(2*n, j)) if j >= n else F(0)
         for j in range(2*n+1)]
    assert c == sorted(c) and c[-1] == 1
    for a in range(1, 11):
        p = F(a, 11)
        terms = [v*comb(2*n,j)*p**j*(1-p)**(2*n-j) for j,v in enumerate(c)]
        assert sum(terms) == (p*(2-p))**n
        # The tilted mean rank is the derivative in log odds.
        q = sum(j*t for j,t in enumerate(terms))/(2*n*sum(terms))
        assert q == 1/(2-p) and q-p == (1-q)**2/q
        checks += 1
print("Exact chain checks",checks)
for j in [1,2,4,8,12]:
    t = D(10)**(-j)
    q = 1-t
    p = 2-1/q
    def cost(y):
        return -(y*(2-y)).ln()
    rate = (2*q-1)*(2*q-1).ln()-2*q*q.ln()
    kl = q*(q/p).ln()+(1-q)*((1-q)/(1-p)).ln()
    assert abs(rate-cost(p)+2*kl) < D('1e-63')
    assert rate > cost(q)
    print("1-q", t, "gain / (1-q)^3", (rate-cost(q))/t**3)
