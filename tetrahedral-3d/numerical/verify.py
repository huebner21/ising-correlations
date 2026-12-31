"""Estimate the regular tetrahedron Q using a partial 3D Ising bootstrap spectrum.

Run python verify.py, with python-flint 0.9.0. All spectral intervals are scenarios,
not rigorous outer bounds on the physical lattice spectrum.
"""

from functools import cache
import json
from flint import fmpq as Q, fmpq_poly as Polynomial, arb as Ball, ctx

ctx.prec = 160
# spin, dimension (last-digit uncertainty), |lambda_{sigma,sigma,O}| (ditto).
# arXiv:2612.29505 Table 12. Scalar OPE in the unit-normalized spin basis.
DATA = """0 1.412625255(40) 1.051853740(14)
0 3.82961043(47) 0.053030954(16)
0 6.88502(10) 0.000742647(30)
0 7.2310833(50) 0.000143650(29)
0 8.3718005(47) 0.0000588051(69)
2 3 0.5325805681(50)
2 5.50934274(48) 0.017271591(24)
2 7.0753275(75) 0.000778749(33)
2 8.6012(32) 0.0002970(12)
4 5.0226219175(37) 0.1322183079(13)
4 6.41783757(38) 0.0037350991(29)
4 7.3829819(11) 0.0045480985(23)
4 8.1692547(38) 0.000236769(12)
6 7.028459958(22) 0.0331583503(66)
6 8.475220(15) 0.000973810(55)
6 8.796420(27) 0.000263006(42)
8 9.0310145(14) 0.00831816(46)"""
DS = "0.5181488023(33)"  # Table 1


def num(x, n):
    if "(" not in x:
        return Ball(x)
    s, rad = x[:-1].split("(")
    return Ball(s, Q(int(rad) * n, 10 ** len(s.split(".")[1])))


@cache
def leg(k):
    if k == 0:
        return Polynomial([1])
    if k == 1:
        return Polynomial([0, 1])
    return ((2 * k - 1) * leg(1) * leg(k - 1) - (k - 1) * leg(k - 2)) / k


@cache
def cos(k):
    if k < 2:
        return leg(k)
    return 2 * leg(1) * cos(k - 1) - cos(k - 2)


@cache
def kernel(j, m):
    """Expand the Casimir transport of P_j through 2m levels in Legendre polynomials."""
    x = leg(1)
    f = (1 + 2 * cos(2 * m)) * leg(j)
    g = (x * x - 1) * cos(2 * m).derivative() * leg(j).derivative() / m
    out = []
    for k in range(j + 2 * m, max(0, j - 2 * m) - 1, -2):
        a, b = f[k] / leg(k)[k], g[k] / leg(k)[k]
        f -= leg(k) * a
        g -= leg(k) * b
        out.append((k, a, b))
    assert not f and not g
    return out


def radial(spin, d, depth):
    """Generate descendant coefficients, leading spin term normalized to 1."""
    levels = [{spin: Ball(1)}]
    for i in range(1, depth + 1):
        next_level = {}
        for j, shell in enumerate(levels):
            for ell, w in shell.items():
                for h, a, b in kernel(ell, i - j):
                    next_level[h] = next_level.get(h, 0) + w * ((d + 2 * j) * a + b)
        for h in next_level:
            gap = i * (2 * d + 2 * i - 3) + (h * (h + 1) - spin * (spin + 1)) // 2
            assert gap > 0
            next_level[h] /= gap
        levels.append(next_level)
    return levels


def weights(n, depth):
    yield Ball(0), Ball(1), [{0: Ball(1)}]
    for line in DATA.splitlines():
        spin, x, y = line.split()
        d, w = num(x, n), num(y, n) ** 2
        yield d, w, radial(int(spin), d, depth)


def value(ws, r, t):
    result = Ball(0)
    for d, w, L in ws:
        a = Ball(0)
        for shell in reversed(L):
            a = a * r * r + sum(
                y * leg(k)[0] if t == 0 else y for k, y in shell.items()
            )
        result += w * (r * 4) ** d * a
    return result


r = 2 - Ball(3).sqrt()
z = 4 * r / (1 + r) ** 2
s = (1 - z.sqrt()) / (1 + z.sqrt())


def chart(R, t):
    b = (2 * R * (1 + t)).sqrt()
    s = (1 + R - b) / (1 + R + b)
    y = (1 - R) ** 2
    v = 2 * R * (1 - t)
    c = (y - v) / (y + v)
    k = 4 * R / (1 - 2 * R * t + R * R)
    return s, c, k


def poly(k, t):
    y = Ball(0)
    for j in range(k, -1, -2):
        y = y * t * t + leg(k)[j]
    return y


def value2(ws, r, t):
    result = Ball(0)
    A = {}
    for d, w, L in ws:
        a = Ball(0)
        for shell in reversed(L):
            a = a * r * r
            for k, y in shell.items():
                if k not in A:
                    A[k] = poly(k, t)
                a += y * A[k]
        result += w * (r * 4) ** d * a
    return result


def dual(n, sign, rows):
    W = list(weights(n, 12))
    p = 2 * num(DS, n)
    out = sign * value(W, r, 0)
    funcs = []
    cost = Ball(1)
    assert rows[-1][:2] == [150, 40] and rows[-1][-1] > 0
    for rr, aa, gg in rows:
        assert rr <= 100 or [rr, aa, gg] == rows[-1]
        a = Ball(rr) / 100
        t = Ball(aa) / 40
        g = Ball(gg) / 10**12
        R = r * a
        s, c, h = chart(R, t)
        k = h**p
        b = s / r
        assert t > 0 and t <= 1 and b > 0 and b < 1
        assert abs(c) < 1 or aa == 40
        out += g * (k * value2(W, s, c) - value2(W, R, t))
        funcs.append((a, t, b, c, g, k))
        cost += abs(g) * (1 + k)
    # Large q. The last row has P_l(1)=1 and a=3/2. All other bases are <= 1.
    end = 36
    assert funcs[-1][4] * Q(3, 2) ** end > cost
    count = 0
    for ell in range(0, end, 2):
        # f = A + B*(3/2)^q + sum C_i b_i^q
        A = -sign * leg(ell)[0]
        B = funcs[-1][4]
        C = []
        for a, t, b, c, g, k in funcs:
            if a == 1:
                A += g * poly(ell, t)
            elif a < 1:
                C.append((g * poly(ell, t), a.log()))
            C.append((-g * k * poly(ell, c), b.log()))
        C.append((B, Ball("1.5").log()))

        def evaluate(q):
            return A + sum(u * (x * q).exp() for u, x in C)

        # Interpolation using the bound on the second derivative on each cell.
        def cover(lo, hi, fl, fr):
            nonlocal count
            q = Ball((lo + hi) / 2, (hi - lo) / 2)
            dd = sum(abs(u) * x * x * (x * q).exp() for u, x in C)
            err = dd * (hi - lo) ** 2 / 8
            if fl > err and fr > err:
                count += 1
                return
            assert fl > 0 and fr > 0, (ell, lo, hi, fl, fr)
            assert hi - lo > Q(1, 10**8)
            mid = (lo + hi) / 2
            fm = evaluate(mid)
            cover(lo, mid, fl, fm)
            cover(mid, hi, fm, fr)

        lo = Q(ell + 1)
        hi = Q(end)
        cover(lo, hi, evaluate(lo), evaluate(hi))
    print(
        "sign",
        sign,
        "q cells",
        count,
        "signed bound divided by sign",
        float((sign * out / 3).mid()),
        "+/-",
        float((sign * out / 3).rad()),
    )
    return out / 3


def tight(n, sign, rows):
    W = list(weights(n, 12))
    p = 2 * num(DS, n)
    pr = p.rad()
    p0 = p.mid()
    out, dp = Ball(0), Ball(0)
    funcs = []
    for rr, aa, gg in rows:
        a = Ball(rr) / 100
        t = Ball(aa) / 40
        g = Ball(gg) / 10**12
        R = r * a
        s, c, h = chart(R, t)
        k = h**p0
        b = s / r
        funcs.append((a.log(), t, b.log(), c, g, k, h))
    for d, w, L in W:
        for i, shell in enumerate(L):
            q = d + 2 * i
            q0 = q.mid()
            a0 = (4 * r) ** d * r ** (2 * i)
            z = {ell: sign * leg(ell)[0] for ell in shell}
            d1 = {ell: Ball(0) for ell in shell}
            for A, t, B, c, g, k, h in funcs:
                eqb, eqa = (q0 * B).exp(), (q0 * A).exp()
                epb, epa = (q * B).exp(), (q * A).exp()
                for ell, y in shell.items():
                    F, G = poly(ell, t), poly(ell, c)
                    z[ell] += g * (k * G * eqb - F * eqa)
                    d1[ell] += g * (k * G * B * epb - F * A * epa)
                    dp += a0 * w * g * h**p * h.log() * G * epb * y
            out += (
                w
                * a0
                * sum(
                    y * (z[ell] + d1[ell] * Ball(0, q.rad()))
                    for ell, y in shell.items()
                )
            )
    return (out + dp * Ball(0, pr)) / 3


ROWS = json.loads(
    '{"1": [[90, 26, 249086570217], [90, 38, 106651131016], [90, 40, 91729640461], [100, 3, 397176486387], [100, 11, -868894868614], [100, 12, -128253901798], [100, 23, 729288862073], [100, 31, 974863200917], [100, 32, 1105388810451], [100, 37, 1190648981055], [100, 38, 801504454881], [100, 40, 318796823967], [150, 40, 121807163]], "-1": [[90, 14, 211072931033], [90, 40, 145133229409], [100, 3, -199149686239], [100, 4, -374385847962], [100, 13, 1398036255274], [100, 23, 656024650074], [100, 29, 783715024459], [100, 30, 8155220955], [100, 36, 442808471137], [100, 37, 196035566118], [100, 40, 54674633849], [150, 40, 100305804]]}'
)


def scenario(n, left, right):
    for sign in [1, -1]:
        raw = dual(n, sign, ROWS[str(sign)])
        val = tight(n, sign, ROWS[str(sign)])
        print("Endpoint used, sign", sign, "signed bound converted to Q", sign * val.upper())
        assert raw.overlaps(val)
        assert val.upper() < Ball(right if sign == 1 else left) * sign
    print(
        f"For {len(DATA.splitlines())} families, halfwidth multiplier {n}, {left} < Q < {right}\n"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    print("Partial central sum at level 24", value(list(weights(0, 12)), r, 0) / 3)
    scenario(1, "0.68267837", "0.68267857")
    scenario(10, "0.6826778", "0.6826794")
    DATA = "\n".join(
        sorted(DATA.splitlines(), key=lambda x: float(x.split()[1].split("(")[0]))[:5]
    )
    scenario(10, "0.6826738", "0.6826842")
