"""Rational enclosures of the tetrahedron and square. Python 3, no dependencies."""
from fractions import Fraction as F
from math import comb

def harmonic(n):
    return sum((F(1,j) for j in range(1,n+1)), F(0))

def tetrahedron(n):
    s = F(2,9)*sum((harmonic(2*k+1)-harmonic(k))/((2*k+1)*comb(2*k,k))
                   for k in range(n))
    # Integrate the same finite polynomial by expanding (1-t)^k.
    alt = F(2,9)*sum(F((-1)**j*comb(k,j),(k+j+1)**2)
                      for k in range(n) for j in range(k+1))
    assert s == alt
    return s,s+F(8,27*4**n)

def square(n):
    # log 2 = 2 atanh(1/3).
    s = F(16,27)*sum(F(1,(2*k+1)*3**(2*k+1)) for k in range(n))
    return s,s+F(16,27)*F(9,8)*F(1,(2*n+1)*3**(2*n+1))

def digits(bounds,places=56):
    a,b = (int(s*10**places) for s in bounds)
    assert a == b and a < 10**places
    return '0.'+str(a).zfill(places)

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    t = tetrahedron(100)
    s = square(100)
    # Opposite products 1,1,2. Check both stability bounds on this example.
    V,S = 2*F(3,4)**2, F(9,4)
    assert V/(18*S) < t[0]-s[1] < t[1]-s[0] < V/(18*S*F(1,4))
    print('Tetrahedron',digits(t))
    print('Square     ',digits(s))
    print('The two rational calculations agree. Square stability checked.')
