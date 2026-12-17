"""Reproduce the exact half-line and radial sign tests of Section 5.

Polynomial lists start with the constant coefficient. The small polynomials
use Fractions. In the expensive exponential calculation a list of integers
and a single positive denominator represent a rational polynomial.
"""

from bisect import bisect_right
from fractions import Fraction as R
from itertools import accumulate, combinations_with_replacement, pairwise
from math import comb, factorial, floor, lcm

from data import (
    A, B, T, h, S, kappa, t, rho, alpha, nu, profiles, m, b, C,
    P, knots, pi_lo, pi_hi,
)

M = 10**36
BANDS = (h/2, R("0.57735")*h, R("0.61237")*h, R("0.70710")*h, A)
DISTANCES = [row[0] for row in knots]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def volume_bounds():
    """Machin's formula with even and odd partial sums for arctan(1/q)."""
    def atan(q, n):
        return sum(R((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(n))

    lo = 16*atan(5, 32) - 4*atan(239, 33)
    hi = 16*atan(5, 33) - 4*atan(239, 32)
    require(0 < pi_lo <= lo < hi <= pi_hi, "Machin bounds outside the supplied interval")
    return 4*lo/3, 4*hi/3


def add(*polys):
    out = [0] * max(map(len, polys))
    for p in polys:
        for i, c in enumerate(p):
            out[i] += c
    return out


def scale(p, s):
    return [s*c for c in p]


def product(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b0 in enumerate(q):
            out[i+j] += a*b0
    return out


def compose(p, q):
    """Horner evaluation of p(q(u))."""
    out = [p[-1]]
    for c in reversed(p[:-1]):
        out = product(out, q)
        out[0] += c
    return out


def clear(p):
    """Return n,d with p=n/d and d a positive integer."""
    d = lcm(*(c.denominator for c in p))
    return [c.numerator * (d // c.denominator) for c in p], d


def compose_ratio(p, q, d):
    """Compute p(q(u)/d) with integer Horner steps."""
    out, den = [p[-1]], 1
    for c in reversed(p[:-1]):
        den *= d
        out = product(out, q)
        out[0] += c*den
    return out, den


def fourier(p):
    """Build Q from the recurrence of Section 4.2."""
    basis, out = [1], [0]
    for k, c in enumerate(p):
        out = add(out, scale(basis, c))
        # [(k + 3/2 - s) + s d/ds] applied to the current basis polynomial.
        basis = add([(k + R(3, 2) + i)*v for i, v in enumerate(basis)],
                    [0] + scale(basis, -1))
    return out


def shift_one(p):
    """Coefficients of p(1+w)."""
    return [sum(comb(i, j)*p[i] for i in range(j, len(p))) for j in range(len(p))]


def interval_bound(p, depth=0):
    """Bound an integer polynomial below on [0,1].

    Return a rational bound, number of terminal intervals and maximum depth.
    """
    require(p[0] > 0 and sum(p) > 0, "nonpositive endpoint")
    bound = min(accumulate(p))
    if bound > 0:
        return R(bound), 1, depth
    require(depth < 100, "inconclusive after 100 subdivisions")
    n = len(p) - 1
    left = [a << (n-i) for i, a in enumerate(p)]
    lo, nl, dl = interval_bound(left, depth+1)
    hi, nr, dr = interval_bound(shift_one(left), depth+1)
    return min(lo, hi)/(1 << n), nl+nr, max(dl, dr)


def half_line(poly, start, length):
    """Check up to start+length by bisection and then by coefficient signs."""
    require(length > 0, "invalid initial interval")
    p, den = clear(compose(poly, [start, length]))
    tail = shift_one(p)
    require(min(tail) > 0, "nonpositive tail coefficient")
    lower, count, depth = interval_bound(p)
    return min(lower, tail[0])/den, count, depth


def band_weight(k, z):
    if k == 2:
        return [R(1)]
    return [2*(1-kappa)/k + kappa*(1-R(2*(k-1), k)),
            0, kappa*(k-1)/(2*k*z*z)]


def primitive(r):
    """J_d(r) for a fixed band endpoint r, as a polynomial in d."""
    return [r**5/5, -3*r**4/16, 0, r*r/32]


def reward_primitive(r):
    return -(C+b)/r + m*r*r/2 - 3*r**4/20


def radial_piece(mid):
    """Build G_r = (W_s - H)/v in powers of d, selecting by midpoint."""
    ws = [R(0)]
    if mid < 2*A:
        lens = [A**3, -3*A*A/4, 0, R(1, 16)]
        ws = scale(product(band_weight(6, A), lens), (m-A*A)/2)
    for k, (l, z) in zip((2, 3, 4, 6), pairwise(BANDS), strict=True):
        if mid >= 2*z:
            continue
        lower = primitive(l) if mid < 2*l else [0]*5 + [R(3, 1280)]
        ws = add(ws, product(band_weight(k, z), add(primitive(z), scale(lower, -1))))
    if mid < 2*A:
        reward = [C/2, -C/(4*A) + (reward_primitive(T)-reward_primitive(A))/4]
    else:
        # d R*(d/2) = -2(C+b) + m d^3/8 - 3 d^5/320.
        reward = [(C+b)/2, reward_primitive(T)/4, 0, -m/32, 0, R(3, 1280)]
    return add(ws, scale(reward, -1))


def charges(x, y):
    """Both adjusted charges as polynomials in u with d=x+(y-x)u."""
    if x >= S:
        return [[0], [0]]
    j = bisect_right(DISTANCES, (x+y)/2) - 1
    r, s = knots[j], knots[j+1]
    require(r[0] <= x < y <= s[0], "grid interval straddles a knot")
    out = []
    for i, change in enumerate((alpha, -nu)):
        slope = (s[i+1]-r[i+1])/(s[0]-r[0])
        base = r[i+1] + slope*(x-r[0])
        out.append([base/2 - 6*profiles[i]["fee"] + change, slope*(y-x)/2])
    return out


def taylor_coeffs(n):
    """Numerators for E_n with common denominator n!."""
    return [(-1)**j * (factorial(n)//factorial(j)) for j in range(n+1)]


def gaussian(x, y, p_int, p_den):
    """Enclose M f(x+(y-x)u) by the integer polynomial F0 with error E."""
    z, d = clear(scale(product([x, y-x], [x, y-x]), t))
    require(min(z) > 0 and sum(z) <= 12*d, "invalid Taylor range")
    delta = [0, z[1], z[2]]
    # Evaluate E96(z0), then floor M times the result.
    e, d0 = compose_ratio(taylor_coeffs(96), [z[0]], d)
    me0 = M*e[0] // (d0*factorial(96))
    require(0 <= me0 <= M, "exponential approximation at left endpoint")
    # E22(delta) and P(z) are polynomials in u of degrees 44 and 42.
    en, ed = compose_ratio(taylor_coeffs(22), delta, d)
    pn, pd = compose_ratio(p_int, z, d)
    ed *= factorial(22)
    pd *= p_den
    den = ed*pd
    f0 = [me0*c // den for c in product(en, pn)]
    require(len(f0) == 87, "unexpected degree in exponential product")
    eps_scaled = 2 + M * R(sum(delta), d)**23/factorial(23)
    error = eps_scaled * R(sum(map(abs, pn)), pd) + len(f0)
    return f0, error


def lower_poly(base, charge, weight, f0, error):
    """Floor the three terms separately, with the error in degree zero."""
    require(weight > 0, "nonpositive kernel multiplier")
    bound = [floor(M*c) for c in add(base, charge)]
    approx = [(-weight.numerator*c)//weight.denominator for c in f0]
    return add(bound, approx, [floor(-weight*error)])


def run():
    require(len(P) == 22 and P[-1] < 0, "kernel degree or leading sign")
    require(len(knots) == 408 and DISTANCES[0] == h and DISTANCES[-1] == S,
            "knot count or support")
    require(all(x < y for x, y in pairwise(DISTANCES)), "unordered knots")
    require(all(x < y for x, y in pairwise((*BANDS, B, T))), "unordered band endpoints")
    require(S < 2*T and min(h, t, rho) > 0, "invalid distance range or kernel weight")
    require(12**97 * M < factorial(97), "Taylor remainder at the left endpoint")
    vlo, vhi = volume_bounds()

    half_lines = {}
    for name, p, x0, length, expected in (
        ("Q", fourier(P), 0, 64, (129, 17)),
        ("-P", scale(P, -1), t*(2*T)**2, 32, (43, 15)),
    ):
        bound, leaves, depth = half_line(p, x0, length)
        require((leaves, depth) == expected, f"unexpected {name} subdivision counts")
        half_lines[name] = dict(terminal_intervals=leaves, maximum_depth=depth,
                                lower_in_1e_18=floor(bound * 10**18))

    # Include both endpoints of each polynomial extension. At S the left
    # interval includes the actual fee and the interval to its right uses zero.
    grid = sorted(set(DISTANCES) | {2*r for r in (*BANDS, B, T)})
    require(len(grid) == 414 and grid[0] == h and grid[-1] == 2*T, "grid coverage")
    pairs = list(combinations_with_replacement(range(2), 2))
    weights = (R(1), rho)
    bounds = {pair: [] for pair in pairs}
    p_int, p_den = clear(P)
    example = None
    for x, y in pairwise(grid):
        gr = radial_piece((x+y)/2)
        require(len(gr) <= 8, "degree of the short-range polynomial")
        coeffs = compose(gr, [x, y-x])
        base = [min(vlo*c, vhi*c) for c in coeffs]
        fees = charges(x, y)
        f0, error = gaussian(x, y, p_int, p_den)
        for i, j in pairs:
            fee = scale(add(fees[i], fees[j]), R(1, 2))
            poly = lower_poly(base, fee, weights[i]*weights[j], f0, error)
            lower = min(accumulate(poly))
            require(lower > 0, f"radial comparison {i+1}{j+1} failed on [{x}, {y}]")
            bounds[i, j].append(lower)
            if (i, j) == (0, 1) and x == R("1.04969412"):
                require(y == R("1.05091765") and gr[7] == -kappa/(1024*A*A),
                        "worked example interval or highest coefficient")
                require(scale(fee, 10**20) == [88999231574723593, 103611825000000],
                        "worked example charge")
                example = lower * 10**18 // M
    require(example == 51520359325283, "worked example lower bound")
    results = {f"{i+1}{j+1}": min(bounds[i, j]) * 10**18 // M for i, j in pairs}
    require(results == {"11": 3406270504, "12": 3453649255, "22": 13896751044},
            "lower bounds differ from the Section 5 table")
    return dict(half_lines=half_lines, intervals=len(grid)-1,
                polynomials=sum(map(len, bounds.values())), bisections=0,
                lower_in_1e_18=results, example_in_1e_18=example)


if __name__ == "__main__":
    print(run())
