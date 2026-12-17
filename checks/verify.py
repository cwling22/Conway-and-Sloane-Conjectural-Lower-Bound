"""Run the supplementary checks for Paper 28.5 with Python 3.10 or later.

This program reads the static coefficients in P285Data.lean as text.
Lean does not invoke Python, or depend on these reports.
"""

from fractions import Fraction as R
from pathlib import Path
import json
import re

import angles
import data as d
import radial


def require(test, name):
    if not test:
        raise ValueError(f"failed comparison: {name}")


def crosscheck():
    src = (Path(__file__).resolve().parents[1] / "P285Data.lean").read_text(encoding="utf-8")
    fields = dict(re.findall(r"^def (\w+) : [ℝℤ] := ([0-9.]+)$", src, re.M))
    for name in "A B T h kappa alpha nu rho t U V S".split():
        require(R(fields[name]) == getattr(d, name), name)
    for i, profile in enumerate(d.profiles, start=1):
        for key in ("gamma", "fee"):
            name = f"{key}{i}"
            require(R(fields[name]) == profile[key], name)
    require(int(fields["denom"]) == d.DP > 0, "denominator")
    coeffs = src.split("def nums : List ℤ := [")[1].split("]")[0]
    require(tuple(map(int, coeffs.split(","))) == d.nums, "numerators")
    knots_src = Path(__file__).resolve().parents[1].joinpath("P285Knots.lean").read_text(
        encoding="utf-8")
    triples = re.findall(r"\((\d+), (\d+), (\d+)\)", knots_src)
    require(tuple(tuple(map(int, row)) for row in triples) == d.raw, "408 knot rows")
    require(d.pi_lo < angles.PI_LO < angles.PI_HI < d.pi_hi, "pi bounds")


def scalar():
    m, h, b, C = d.m, d.h, d.b, d.C
    r = h / 2
    primitive = m*r**3 - 3*r**5/5 - 3*h*m*r**2/4 + 3*h*r**4/8
    sqrt_upper = d.root_bounds(m)[1]
    g_factor = -2*m**2*sqrt_upper/5 - 3*h*m**2/8 - primitive - 2*b - C
    vl, vh = radial.volume_bounds()

    def v_lower(u):
        return min(vl*u, vh*u)

    p, q = d.profiles
    M1 = p["gamma"] - 12*p["fee"] + 13*d.alpha
    M2 = q["gamma"] - 12*q["fee"] - 14*d.nu
    bounds = [m + v_lower(b + g_factor),
              m + v_lower(b + C) - M1 - d.P[0],
              m + v_lower(b + C) - M2 - d.rho**2*d.P[0]]
    zero = radial.fourier(d.P)[0]
    require(zero == R(4442935341961710017057808727363,
                      109951162777600000000000000000000000), "Q(0)")
    H = R("0.0000163248074")
    require(zero > 0 and H**2 < (3*vl/(4*d.t))**3 * zero**2, "zero frequency")
    require(d.rho >= 1, "tangent direction")
    tangent = [bounds[0]-H, bounds[1]+H, bounds[2]+H]
    lower = R("0.233641430047290206")
    require(min(tangent) >= lower > R("0.23364143"), "uniform margin")
    return {"B_lower_in_1e_18": [x*10**18 // 1 for x in bounds],
            "tangent_lower_in_1e_18": [x*10**18 // 1 for x in tangent],
            "certified_scalar_lower_in_1e_18": lower*10**18 // 1}


def run():
    crosscheck()
    return {"angular": angles.run(), "radial": radial.run(), "scalar": scalar()}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
