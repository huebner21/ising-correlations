"""Run with python-flint 0.9.0. Two computations of the maximum of the 4D shape."""
from flint import acb, arb, ctx

ctx.prec = 180
z = acb(arb(1)/2, arb(3).sqrt()/2)
value = 4*z.polylog(2).imag/(9*arb(3).sqrt())
# Period-6 separation of the absolutely convergent sine series.
second = sum(c * (acb(k)/6).polygamma(1).real for k,c in [(1,1),(2,1),(4,-1),(5,-1)])/162
assert value.overlaps(second)
assert value.rad() < arb('1e-40') and second.rad() < arb('1e-40')
print(value,second,sep='\n')
