"""Reproduce the finite angular comparisons in Paper 28.5, Section 3.

Every geometric test uses fractions. Square roots and arctangents are
enclosed using directed integer rounding. The bisection output is checked
again at both endpoints. The analytical reduction to these tests is in
Sections 3.1–3.4 of the paper.
"""

from fractions import Fraction as Q
from math import lcm
from data import A, B, C, S, T, U, V, b, h, knots, m, profiles, root_bounds, vlo


GRID = 10**36
CLAIMED_MARGIN = Q("2.2e-11")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def atan_interval(a, b):
    """Enclose atan([a,b]) by half angles and alternating series.

    The half-angle map is increasing for nonnegative inputs. After two
    reductions the integer pair (p,q) bounds each odd power times GRID.
    """
    require(0 <= a <= b, "arctangent argument")
    for _ in range(2):
        a = a / (1 + root_bounds(1 + a*a)[1])
        b = b / (1 + root_bounds(1 + b*b)[0])
    p, q = (a * GRID) // 1, -((-b * GRID) // 1)
    require(0 <= p <= q and 2*q <= GRID, "arctangent series range")
    p2, q2 = p*p // GRID, -(-q*q // GRID)
    low = high = 0
    for i in range(50):
        den = 2*i + 1
        left, right = p // den, -(-q // den)
        if i % 2:
            low -= right
            high -= left
        else:
            low += left
            high += right
        p, q = p*p2 // GRID, -(-q*q2 // GRID)
    # After an even number of terms the remainder lies in [0,t^101/101].
    high += -(-q // 101)
    return Q(4*low, GRID), Q(4*high, GRID)


def machin_pi():
    a, b = atan_interval(Q(1, 5), Q(1, 5))
    c, d = atan_interval(Q(1, 239), Q(1, 239))
    return 16*a - 4*d, 16*b - 4*c


PI_LO, PI_HI = machin_pi()
VM = vlo


def clear_denominators(*args):
    """Scale by a common positive integer. No rounding occurs."""
    scale = lcm(*(x.denominator for x in args))
    return (scale, *(x.numerator * (scale // x.denominator) for x in args))


def bisect(lo, hi, den, steps, move_left):
    """Bisection on an exact integer grid, followed by direct endpoint tests."""
    lo, hi = lo * den, hi * den
    require(lo.denominator == hi.denominator == 1, "bisection grid")
    lo, hi = lo.numerator, hi.numerator
    for _ in range(steps):
        require((hi + lo) % 2 == 0, 'inexact midpoint')
        mid = (lo + hi) // 2
        if move_left(mid):
            lo = mid
        else:
            hi = mid
    return Q(lo, den), Q(hi, den)


K0 = b + C
ROOT_LO, ROOT_HI = root_bounds(m)


def reward(r):
    """Scaled reward on the varying branch A <= r <= T."""
    return VM * (K0 + m*r**3 - 3*r**5/5)


class Distance:
    """Primitives and branch cuts shared by the tests at one distance."""

    def __init__(self, d):
        self.d = d
        self.x = d / (2*T)
        self.top = d / (2*A)
        self.md = m*d**3 / 16
        self.fd = 3*d**5 / 640
        self.bx = self.primitive(self.x)
        self.full = self.D(Q(1))

    def primitive(self, c):
        return K0*c - self.md/c**2 + self.fd/c**4

    def D(self, c):
        if c <= self.x:
            return Q(0)
        y = min(c, self.top)
        return VM * (self.primitive(y) - self.bx + C*(c - y))

    def left_root(self, w, gamma, cross):
        """Locate the left root on the varying branch in 52 bisections."""
        n = lcm(self.x.denominator, cross.denominator) * 2**52
        # For c = t/n, multiply g1(c) by n^5 c^4, then clear denominators.
        _, a5, a4, a2, a0 = clear_denominators(
            gamma - VM*K0, (w - gamma + VM*self.bx)*n,
            VM*self.md*n**3, -VM*self.fd*n**5)

        def move_left(t):
            return (a5*t + a4)*t**4 + a2*t**2 + a0 <= 0

        return bisect(self.x, cross, n, 52, move_left)

    def derivative_root(self, e, z, gamma, c_low):
        """Locate the derivative sign change in 50 exact bisections."""
        n = lcm(e.denominator, z.denominator, c_low.denominator) * 2**50
        e2, z2 = (e*n)**2, (z*n)**2
        require(e2.denominator == z2.denominator == 1, "derivative grid")
        e2, z2 = e2.numerator, z2.numerator
        # Put t = (ns)^2. Then VM*W/(gamma*z) = (a*t^2 + b*t + c)/(scale*t^2).
        factor = VM / (gamma*z)
        scale, a, b1, c = clear_denominators(
            factor*K0*z, factor*(2*self.md - 4*self.fd/(3*z*z))*n**2,
            -factor*(8*self.fd/3)*n**4)

        def move_left(tick):
            t = tick*tick
            num = (a*t + b1)*t + c
            require(num > 0 and t > z2, "derivative bisection sign")
            return (t - e2)*(scale*t*t)**2 > (t - z2)*num**2

        return bisect(z, c_low, n, 50, move_left)

    def bracket(self, w, gamma, cross):
        """For a nonzero deficit find [l,r] and bound sup G/(2 pi)."""
        x = self.x
        c_low = self.d / (2*ROOT_HI)
        c_high = self.d / (2*ROOT_LO)
        require(x < cross < c_low <= c_high < min(1, self.top), "branch cuts")

        def deficit(c):
            return w - gamma + gamma*c - self.D(c)

        e = 1 - w/gamma
        if e > x:
            require(deficit(x) < 0 < deficit(cross), "left crossing")
            e, upper = self.left_root(w, gamma, cross)
            require(deficit(e) <= 0 < deficit(upper), "left root signs")
        # Enlarge only below c1. The endpoint at one was tested before this.
        increase = -deficit(e)
        require(increase >= 0, "negative adjustment")
        w += increase
        z = max(e, x)
        require(0 < w < gamma and 0 < e <= z < cross, "adjusted target")
        require(deficit(e) == 0 <= deficit(z), "left endpoint values")
        require(w - gamma + gamma*c_high - self.D(c_low) < 0, "peak cutoff")

        def derivative(s):
            # W is positive on the tested points, so squaring keeps the sign.
            p2 = (s*s - z*z) / (z*z)
            W = K0*z + 2*self.md/s**2 - 4*self.fd/s**4 * (1 + p2/3)
            require(p2 >= 0 and W > 0, "derivative square")
            return gamma**2 * (s*s - e*e) - VM**2 * p2 * W**2

        left, right = self.derivative_root(e, z, gamma, c_low)
        require(z < left < right < c_low, "derivative bracket location")
        require(min(deficit(left), deficit(right)) > 0, "derivative bracket values")
        require(derivative(left) > 0 >= derivative(right), "derivative bracket signs")
        value = self.bound_at_left(left, e, z, w, gamma)
        allowance = (right - left) * gamma * PI_HI / (2*left*(1 - right**2))
        require(value >= 0 and allowance >= 0, "upper bound signs")
        return (value + allowance) / (2*PI_LO)

    def bound_at_left(self, s, e, z, w, gamma):
        """Directed upper bound for the enlarged G at s = left."""
        L = (1 - s*s) / (s*s)

        def integrals(y):
            lo, hi = root_bounds((s*s - y*y) / (y*y * (1 - s*s)))
            theta_lo, theta_hi = atan_interval(lo, hi)
            i1_hi = atan_interval(y*lo, y*hi)[1]
            return lo, hi, theta_lo, theta_hi, i1_hi

        at_e = integrals(e)
        _, _, te_lo, _, i1e_hi = at_e
        lo, hi, tz_lo, tz_hi, i1z_hi = at_e if e == z else integrals(z)
        i2_hi = tz_hi + L*hi
        i4_lo = tz_lo + 2*L*lo + L**2 * (lo + lo**3/3)
        # w - gamma and K0 are negative. B_d(x) can have either sign.
        debit = (K0*i1z_hi - self.md*i2_hi + self.fd*i4_lo
                 - max(self.bx*tz_lo, self.bx*tz_hi))
        return (w - gamma)*te_lo + gamma*i1e_hi - VM*debit


def global_checks():
    require(0 < VM < 4*PI_LO/3 <= 4*PI_HI/3, "pi comparison")
    require(0 < A < V/2 < ROOT_LO <= ROOT_HI < B < T, "reward geometry")
    require(0 < h < U < V < S and U**2 < 2*h**2, "short-axis comparison")
    require(0 < C and K0 < 0 and reward(A) == reward(B) == VM*C, "reward endpoints")
    require(reward(T) == 0, "cutoff reward")
    require(3*VM*T**2 * max(T**2 - m, m - A**2) / (2*h) < Q(3, 5),
            "interpolation curvature")
    require(len(profiles) == 2 and len(knots) == 408, "table size")
    ds = [row[0] for row in knots]
    require(ds[0] == h and ds[-1] == S and U in ds and V in ds, "required knots")
    require(all(x < y for x, y in zip(ds, ds[1:])), "knot order")
    dmax = VM * (K0 + 2*m**2 * ROOT_HI / 5)
    for p in profiles:
        gamma, eta, r0, r1 = (p[key] for key in ("gamma", "beta", "r0", "r1"))
        require(0 < p["fee_minus"] < p["fee"] < p["fee_plus"], "fee order")
        require(ROOT_HI < r0 < r1 < T and S < 2*r0, "radial cutoffs")
        require(min(reward(V/2), reward(r0)) >= gamma >= reward(r1), "reward bracket")
        require(0 < gamma < dmax and 0 < eta <= (1 + gamma/dmax)/2 < 1,
                "missing-axis factor")


def rounded_down(x, digits=18):
    """Fixed point lower endpoint for a nonnegative rational."""
    require(x >= 0, "negative margin")
    a, b = divmod((x * 10**digits) // 1, 10**digits)
    return f"{a}.{b:0{digits}d}"


def run():
    global_checks()
    counts = dict(long=0, missing_axis=0, sides=0, zero_deficit=0, brackets=0)
    minima = {}

    def record(name, margin, location):
        require(margin >= 0, f"{name} failed at {location}")
        if name not in minima or margin < minima[name][0]:
            minima[name] = margin, location

    for i, row in enumerate(knots):
        d = row[0]
        dist = Distance(d)
        delta = max(d - knots[max(0, i-1)][0], knots[min(len(knots)-1, i+1)][0] - d)
        allowance = 3*delta**2/40
        for a, prof in enumerate(profiles, 1):
            where = f"profile {a}, knot {i + 1}"
            q, gamma, j = row[a], prof["gamma"], prof["fee"]
            require(12*j < q < gamma, f"ordinate at {where}")
            cross = d / (2*prof["r1"])
            R = dist.D(cross) + gamma*(1 - d/(2*prof["r0"]))
            if d >= V:
                counts["long"] += 1
                record("long", R - q, where)
            if U <= d <= V:
                counts["missing_axis"] += 1
                record("missing_axis", prof["beta"] * dist.full - q - allowance, where)
            if d > V:
                continue
            for key, multiplier in (("fee_plus", 10), ("fee_minus", 12)):
                counts["sides"] += 1
                label = f"{where}, {key}"
                fee = prof[key]
                w = q + multiplier*(fee - j) + allowance
                require(0 < w < gamma, f"target at {label}")
                record("full", dist.full - w, label)
                if w <= R:
                    counts["zero_deficit"] += 1
                    continue
                try:
                    bound = dist.bracket(w, gamma, cross)
                except ValueError as exc:
                    raise ValueError(f"{label}: {exc}") from exc
                counts["brackets"] += 1
                margin = fee - bound
                record("bracket", margin, label)
                require(margin > CLAIMED_MARGIN, f"bracket slack at {label}")

    require(counts == dict(long=32, missing_axis=652, sides=1572,
                           zero_deficit=433, brackets=1139), "unexpected test counts")
    return {**counts, "minimum_slacks": {
        key: {"lower": rounded_down(x), "at": where} for key, (x, where) in minima.items()
    }}


if __name__ == "__main__":
    print(run())
