"""Small author regressions for the R2 edits. No numerical PDE solver.

The endpoint truth table evaluates the hypotheses of R1 Theorem 1.2.
The other controls concern identities, examples and the diagram only.
"""
from fractions import Fraction as Q
from math import comb, factorial, cos, sin, radians
from pathlib import Path
import re

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]


def require(condition, case):
    if not condition:
        raise ValueError(case)


def endpoint_cases():
    # Normalize R=b=1. The ball has antipodal contacts. Each pair of
    # equilateral contact vectors has dot product -1/2 and length one.
    for shape, dot, expected in (("ball", -1, (False, False, False)),
                                 ("equilateral", Q(-1, 2), (True, True, False))):
        L2, T2, four_R2 = 2-2*dot, 4, 4
        answer = (T2 > L2, T2 > L2 and T2 >= four_R2, T2 > four_R2)
        require(answer == expected, "strict free inequality and the two endpoints")
        require((T2 >= four_R2) != answer[1] if shape == "ball" else answer[1],
                "detect omission of the strict free-time hypothesis")
        print(f"R01 {shape}, R=1, L^2={L2}, T=2. Free/full, all balls/full, all balls/margin: {answer}")
    # Substitution into P=Delta-d_tt for a(x-te) exp(i n(e.x-t)).
    # Coefficients of n^2 and 2in in the transport equation.
    e = (Q(3, 5), Q(4, 5))
    require(sum(c*c for c in e) == 1, "e unit")
    t, x, y, n = sp.symbols("t x y n", real=True)
    a = sp.Function("a")(x-e[0]*t, y-e[1]*t)
    carrier = sp.exp(sp.I*n*(e[0]*x+e[1]*y-t))

    def P(w):
        return sp.diff(w, x, 2)+sp.diff(w, y, 2)-sp.diff(w, t, 2)

    require(sp.expand(P(a*carrier)/carrier-P(a)) == 0, "translated packet")
    print("R01 P(a*carrier)/carrier=P(a) for a general amplitude translated along this unit line.")
    # Tangent vector to the graph at an interior time, and the time-face tests.
    k = (1, *e)
    for sign in (1, -1):
        df = (sign, 0, 0)
        require(sum(i*j for i, j in zip(df, k)) == sign, "time derivative")
    # S=3x+4y-5t-(t-t0)^2 restricted to the graph x=3t/5,y=4t/5.
    dS = (-5, 3, 4)
    require(sum(i*j for i, j in zip(dS, k)) == 0 and -2*k[0]**2 < 0,
            "interior test on a hidden line")
    print("R02 line e=(3/5,4/5). Interior contact derivatives 0,-2. Top t and bottom -t give +1,-1.")


def shifted_phase():
    t, b, lam, x, s = sp.symbols("t b lambda x s", real=True)
    chi = sp.Function("chi")(x)
    g = sp.Function("g")(s*x)
    for sign, function in ((1, sp.cos), (-1, sp.cosh)):
        phase = function(lam*(t+b))
        mode = function.__name__
        require(phase.subs(t, -b) == 1 and sp.diff(phase, t).subs(t, -b) == 0, "phase")
        curvature = sp.simplify(sp.diff(phase, t, 2)/(lam**2*phase))
        require(curvature == -sign, "temporal sign")
        # One spatial direction of the cutoff product. Subtract the uncut
        # Laplacian term, which sums to s^2 U(sx) g(sx) in d dimensions.
        w = phase*chi*g
        residual = (sp.diff(w, x, 2)-sp.diff(w, t, 2)-sign*lam**2*w
                    -phase*chi*sp.diff(g, x, 2))
        commutator = phase*(g*sp.diff(chi, x, 2)+2*sp.diff(chi, x)*sp.diff(g, x))
        require(sp.expand(residual - commutator) == 0, "cutoff on one coordinate")
        for theta in (Q(1, 11), Q(1, 2), Q(99, 100)):
            center = (1+theta)/2
            radius = (1-theta)/2
            for edge in (-1, 1):
                signed = sign*(edge*radius + sign*center)
                require(signed in (theta, 1), "range of signed potential divided by M")
        print(f"R04 {mode}, sigma={sign}. Initial factor/first derivative 1,0. "
              f"Normalized curvature={curvature}. Cutoff identity and range endpoints verified.")
    # This exact example exhibits the phase defect in the unshifted choice.
    # b=1, theta=1/2. M/pi^2=4/3*(j+1/2)^2 -> lambda/pi=j+1/2.
    for j in (0, 1, 7, 10000):
        half = j+Q(1, 2)
        M_over_pi2 = Q(4, 3)*half**2
        require(Q(3, 4)*M_over_pi2 == half**2 and (2*half) % 2 == 1,
                "unshifted counterexample")
    print("R04 unshifted half-odd-integer phase at -1 checked in units of pi.")


def weights_and_cover():
    # A near-extremal mesh size in units of zeta*h^2 (Sec. 5).
    require(Q(1, 2) + 1 - 2*Q(1, 10) > 0, "endpoint gap")
    print("R03 endpoint gain minus the limiting mesh loss = 13/10 in units of zeta*h^2.")
    # Include samples where only one of the four generators is nonzero.
    for G in ((1, 0, 0, 0), (0, 0, 0, 4), (2, 3, -5, 7)):
        for h in (Q(1, 7), Q(2), Q(13, 5)):
            B = sum((x/h**i)**2 for i, x in enumerate(G, 1))
            gamma = [x/h**(2*i)/B for i, x in enumerate(G, 1)]
            require(sum(c*x for c, x in zip(gamma, G)) == 1, "Gamma.G")
            rem = 1-gamma[2]*G[2]-gamma[3]*G[3]
            require(rem == gamma[0]*G[0]+gamma[1]*G[1], "generator split")
    print("R07 nine rational normalizations and generator splits, including G4 alone, match.")


def normal_jets():
    # U^(n+2) = sum_i binom(n,i) L_i U^(n-i). Words record left
    # multiplication by the tangential operators without commuting them.
    D = [{}, {(): 1}]
    for n in range(4):
        rhs = {}
        for i in range(n+1):
            for word, value in D[n-i].items():
                rhs[i, *word] = comb(n, i)*value
        D.append(rhs)
    require(D[2:] == [{}, {(0,): 1}, {(1,): 2}, {(0, 0): 1, (2,): 3}],
            "normal derivatives at the wall")
    for n in range(6):
        # U-R U_R+(R^2/3)L0 U+(R^3/4)L1 U
        num = {w:Q((1-n)*v, factorial(n)) for w, v in D[n].items()}
        for k, q in ((2, 3), (3, 4)):
            if k <= n:
                for w, v in D[n-k].items():
                    key = (k-2, *w)
                    num[key] = num.get(key, 0)+Q(v, q*factorial(n-k))
        nonzero = {w:v for w, v in num.items() if v}
        require(nonzero == ({} if n < 5 else {(0, 0):Q(1, 45), (2,):Q(-1, 10)}),
                f"order {n} of divided numerator")
    print("R20 Taylor jets: D4=2 L1 g1, D5=(L0^2+3 L2)g1.")
    print("R20 numerator orders 0..4 vanish, order 5 is (L0^2/45-L2/10)g1.")


def resonance():
    # Complex exponential coefficients with normalized torus measure.
    # Mode v_j=cos(2 alpha); no truncation is used in this finite product.
    v = {(2, 0): Q(1, 2), (-2, 0): Q(1, 2)}
    for A in (Q(1, 4), Q(1, 2), Q(1)):
        h0 = {(1, 0): A/2, (-1, 0): A/2, (0, 1): (1-A)/2, (0, -1): (1-A)/2}
        product = {}
        for (p, q), a in v.items():
            for (i, j), b in h0.items():
                key = (p+i, q+j)
                product[key] = product.get(key, 0)+a*b
        for case in (1, 2):
            def project(f):
                return {(p, q):c for (p, q), c in f.items() if c and p*q == 0
                        and (p+q) % 2 and (case == 2 or abs(p+q) == 1)}
            wanted = {(k, 0): A/4 for k in ((-1, 1) if case == 1 else (-3, -1, 1, 3))}
            require(project(v) == {} and project(product) == wanted, "product projection")
    print("R17 cos(2 alpha) alone has zero wave projection. Its product gives A/2 times")
    print("    cos(alpha) in case 1 and cos(alpha)+cos(3 alpha) in case 2, at three amplitudes.")


def drawing():
    # Coordinates of the schematic in the TeX drawing, not a witness.
    data = (ROOT/"sections/disk.tex").read_text()
    def extract(pattern):
        match = re.search(pattern, data)
        require(match is not None, "figure input")
        return float(match[1])
    shift = extract(r"\(Q\) at \(0,-([\d.]+)\)")
    radius = extract(r"\(P\) at \(0,-([\d.]+)\)")
    ray = extract(r"\(X\) at \(\[shift=\{\(-35:([\d.]+)\)")
    require("circle (2.40)" in data and radius == 2.40, "cut endpoint")
    theta = radians(125)
    y, z = ray*sin(theta), ray*cos(theta)-shift
    require(0 < shift < radius and y > 0 and z < -shift and y*y+z*z < radius**2,
            "representative point and orientation")
    require("start angle=90,end angle=-35" in data and
            "start angle=-35,end angle=-90" in data, "arcs")
    print("R22 diagram angles 125 + 55 degrees, y>0, z<-D0, x inside circle, P0 at cut endpoint.")
    print("    D0 is exaggerated. The schematic does not supply data for the estimates.")


if __name__ == "__main__":
    endpoint_cases()
    shifted_phase()
    weights_and_cover()
    normal_jets()
    resonance()
    drawing()
    print("R2 affected controls complete. No inference of a uniform analytic estimate from samples.")
