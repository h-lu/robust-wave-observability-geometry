"""Comparison functions and envelopes, with two finite numerical diagnostics.

The near-time test varies the two positive gap inputs independently. It
checks the pointwise inequality, not a profile at a common epsilon or
uniform choices of parameters. The unequal-axis test uses the unperturbed
positive-time axis and stays off the exact endpoints. Neither sample set
establishes the universal estimates.
"""
from itertools import product
from mpmath import mp
import sympy as s
from sympy import symbols, sqrt, diff


def zero(expression):
    value = s.factor(s.together(expression))
    assert value == 0, value


def close_times():
    a, h, r, k, L, w, x, y = s.symbols("a H r K L w x y", real=True)
    u2 = 1-a**2
    F = s.sqrt(u2*w**2 + a**2*h**2)
    R = w**2/F
    den = R*h**2/F**2
    # Take total time derivatives using w' = Lw, L' = K^2-L^2.
    def time(q):
        return q.diff(w)*L*w+q.diff(L)*(k**2-L**2)


    zero(F-a*F.diff(a)-R)
    zero(F.diff(a, 2)-w**2*(h**2-w**2)/F**3)
    zero(R+u2*F.diff(a, 2)-den)
    zero(time(F)-u2*L*R)
    zero(time(F).diff(a)+a*L*R*(1+h**2/F**2))
    zero(time(time(F))-u2*R*(k**2+a**2*L**2*h**2/F**2))
    mismatch = -a*L*R-time(F).diff(a)
    zero(time(time(F))-u2*mismatch**2/den-u2*R*k**2)
    print("Exact dual derivatives and exact leading curvature cancellation OK")

    # Simultaneous parameter-speed optimization and endpoint signs.
    Z, U, G, fac, tau, rho = s.symbols("z u phi_aa b tau rho")
    cost = (tau-fac)**2/G+(Z-U*tau)**2/rho
    opt = (rho*fac+G*Z*U)/(rho+G*U**2)
    zero(cost.diff(tau).subs(tau, opt))
    zero(cost.subs(tau, opt)-(Z-U*fac)**2/(rho+G*U**2))
    d, j = s.symbols("d j")
    beta = a+u2*L*R+j-a*d
    for sign in (-1, 1):
        zero(1-sign*beta-(1-sign*a)*(1-d-sign*(1+sign*a)*L*R)
             -d+sign*j)
    zero((d-a*j)**2-(j-a*d)**2-u2*(d*d-j*j))
    print("Exact speed choice, longitudinal perturbation signs OK")

    # Check anisotropic passage from the joint Hessian to a tube envelope.
    # A stationary maximum contributes -f_ts^2/f_tt to second derivative.
    fss, ftt, fts = s.symbols("f_ss f_tt f_ts")
    zero(fss-fts**2/ftt-(fss+2*tau*fts+tau**2*ftt)+ftt*(tau+fts/ftt)**2)
    print("Exact envelope Hessian against arbitrary trial parameter speed OK")

    # The two-jet mechanism at a wall with arbitrary normal first derivative.
    c = s.Function("c")(x)
    b = s.Function("b")(x)
    z = s.Function("z")(x)
    # U=e^(B/2) z, B'=c.
    U0 = s.exp(b/2)*z
    normalized = s.exp(-b/2)*U0.diff(x, 2)
    normalized = normalized.subs({b.diff(x, 2): c.diff(x), b.diff(x): c})
    zero(normalized-z.diff(x, 2)-c*z.diff(x)
         -(c.diff(x)/2+c**2/4)*z)
    print("Exact normal first-derivative conjugation OK")

    # Near-tip tests: use positive gap d+-j directly to avoid cancellation.
    # Canonical small constants for the finite samples, not proof thresholds.
    mp.dps = 100
    n = 0
    minimum = mp.inf
    for hscale in ["0.003", "0.00001"]:
        r0 = mp.mpf(hscale)
        H = r0*(1+mp.mpf("1.e-35"))
        K = mp.mpf(16)
        # R_0 >= r_0/(2 cosh(K b)^2), H^2/F^2 <= 4 cosh(K b)^2.
        ch2 = mp.cosh(K*mp.mpf("0.4"))**2
        xi_inv = 1 + 4*K*K*ch2
        A = 64*(1+xi_inv)*ch2/r0
        # A fixed multiple 8000/r_0 would already be too small at s=0,
        # a=1 as the positive gap tends to 0. Keep this negative control.
        assert 8000 < 2*ch2
        Cg = mp.mpf(1)
        # Specify the local two hyperbolic gaps; d=(d+j+d-j)/2.
        for t, a0, gap_plus, gap_minus in product(
            ["0", "0.15", "-0.4", "0.4"],
            ["-1", "-0.99999999999999999999", "-0.63", "0",
             "0.1", "0.63", "0.99999999999999999999", "1"],
            ["1.e-12", "1.e-50"], ["1.e-12", "1.e-50"]):
            t, a0, gp, gm = map(mp.mpf, [t, a0, gap_plus, gap_minus])
            d0, j0 = (gp+gm)/2, (gp-gm)/2
            ell = (d0-mp.sqrt(gp*gm))/A
            a2 = a0**2
            U2 = 1-a2
            wt = r0*mp.cosh(K*t)/mp.cosh(K*mp.mpf("0.4"))
            slope = K*mp.tanh(K*t)
            f0 = mp.sqrt(U2*wt**2+a2*H**2)
            RR = wt**2/f0
            C0 = H**2/f0**2
            rs = RR+ell
            aa = wt**2*(H**2-wt**2)/f0**3
            sa = -a0*slope*RR*(1+C0)-d0
            D0 = ((1-a0)*gp+(1+a0)*gm)/2
            ss = U2*RR*(K**2+a2*slope**2*C0)+A*D0
            # Evaluate 1-beta and 1+beta as positive sums.
            one_minus = (1-a0)*(1-d0-(1+a0)*slope*RR)+gm
            one_plus = (1+a0)*(1-d0+(1-a0)*slope*RR)+gp
            assert one_plus > 0 and one_minus > 0 and aa > 0
            z0 = mp.sqrt(one_minus*one_plus)
            u0 = mp.sqrt(U2)
            speed = (rs*(1+sa)+aa*u0*z0)/(rs+U2*aa)
            assert mp.mpf("0.5") < speed < 2
            # Independently compute the strict Hessian gap, before minimization.
            val = (ss - (speed-1-sa)**2/aa - (z0-u0*speed)**2/rs
                   - Cg*rs*(U2*speed**2+z0**2))
            norm = U2*RR*K**2+A*D0
            assert val > 0
            minimum = min(minimum, val/norm)
            n += 1
    print("Near-time local sample diagnostics, including both tips:",
          n, "min normalized gap", mp.nstr(minimum, 12))


def increasing():
    a, w, H, K = symbols("a w H K", positive=True)
    U = 1-a*a
    F = sqrt(U*w*w+a*a*H*H)
    q, e, v, B = a*H/F, w/H, w/F, K*H-1
    rho = w*w/F


    def ds(expr):
        return K*w*diff(expr,w)+diff(expr,H)


    zero(F-a*F.diff(a)-rho)
    zero(F.diff(a,2)-w*w*(H*H-w*w)/F**3)
    zero(rho*(rho+U*F.diff(a,2))-v**4*H*H)
    zero(ds(F)-F/H*(1+U*v*v*B))
    zero(ds(F).diff(a)-q*(1-e*e-(2*e*e+(1-e*e)*U*v*v)*B))
    zero(ds(ds(F))-U*rho*(K*K+q*q*B*B/H**2))
    zero(1-ds(F)**2-U*(1-e*e*(1+2*B+U*v*v*B*B)))
    A0 = F**2/H**2
    zero(q*(2*A0+(1-e*e)*U)-A0-q-(q-1)*A0)
    zero((1-q)*(1+q)-U*v*v)
    print("Exact unequal-axis derivatives, angular loss and cancellation identities OK")

    mp.dps = 180
    ratios = []
    lam_max = 0
    scaled = []
    for H in [mp.mpf(x) for x in (1, 2, 10, 73)]:
        K = mp.mpf(120)
        for p in range(5, 58, 4):
            w = mp.mpf(10)**(-p)
            for a in [mp.mpf(x) for x in
                      ("0","1e-61","1e-35",".01",".4",".999999999")]+[w/H,100*w/H]:
                u = mp.sqrt(1-a*a)
                f = mp.sqrt(u*u*w*w+a*a*H*H)
                rho = w*w/f
                faa = w*w*(H*H-w*w)/f**3
                fs = (u*u*K*w*w+a*a*H)/f
                fas = a*(2*H-2*K*w*w)/f-a*(H*H-w*w)*fs/f**2
                fss = u*u*K*K*w*w/f+u*u*a*a*(K*w*H-w)**2/f**3
                zz = mp.sqrt(1-fs*fs)
                D = rho+u*u*faa
                lam = (rho*fas+faa*u*zz)/D
                score = fss-(zz-u*fas)**2/D
                ratio = score/(u*u*rho)
                assert ratio >= K*K-6*K/H-9/H**2 and abs(lam) <= mp.mpf("1.5")
                ratios.append(ratio/(K*K))
                lam_max = max(lam_max, abs(lam))
                loss = (zz/u-fas)/(w/f)**2 - a*H/f*(K*H-1)
                assert abs(loss) < 3
                scaled.append(abs(loss))
    print("Increasing comparison base samples, min normalized gap, max |speed|, max cancellation remainder",
          len(ratios), *(mp.nstr(x, 14) for x in [min(ratios),lam_max,max(scaled)]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    close_times()
    increasing()
