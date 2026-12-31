"""Exact, local R1 calculations. No wave simulation or global validity claim."""
import sympy as sp


def zero(*expressions):
    for expression in expressions:
        remainder = sp.simplify(expression)
        if remainder != 0:
            raise ValueError(f"nonzero difference {remainder}")


def inner_boundary():
    # 1 <= |x| <= 3. Take t=tan(alpha/2), x=Pi(p), p=x+h*nu.
    t, h = sp.symbols("t h", positive=True)
    x = sp.Matrix([1, 0])
    normal = -x
    y = sp.Matrix([1 - t**2, 2*t]) / (1 + t**2)
    p = x + h*normal
    before = (p-y).dot(p-y)
    after = (x-y).dot(x-y)
    excess = after-before
    zero(y.dot(y)-1, excess-h*(2*(1-y[0])-h),
         before.diff(h).subs(h, 0)+4*t**2/(1+t**2))
    # Rationalization gives the positive first-order coefficient in distance.
    slope = sp.simplify(sp.limit(excess/(h*(sp.sqrt(after)+sp.sqrt(before))), h, 0, dir="+"))
    zero(slope-t/sp.sqrt(1+t**2))
    if not slope.is_positive:
        raise ValueError("first-order distance sign")
    # Inner-circle arc with angle equal to arclength.
    a = sp.Symbol("a", real=True)
    arc = sp.Matrix([sp.cos(a), sp.sin(a)])
    tangent, nu = arc.diff(a), -arc
    zero(tangent.dot(tangent)-1, nu.diff(a).dot(tangent)+1,
         arc.diff(a, 2).dot(nu)-1)
    print("Annulus: squared excess h*(4*t^2/(1+t^2)-h), t=tan(alpha/2)")
    print("Distance slope at 0+ =", slope, "> 0. II(tangent,tangent)=-1.")
    for t0 in (sp.Rational(1, 10), sp.Rational(1, 50)):
        step = t0**3
        loss = excess.subs({t:t0, h:step})
        if not (0 < step < 1 and loss > 0):
            raise ValueError("expected reversal")
        print("t =", t0, "h =", step, "squared excess =", loss)


def wall_coordinates():
    # Normal part after multiplying the field by exp(primitive/2).
    r = sp.Symbol("r", real=True)
    f, primitive = (sp.Function(k)(r) for k in ("f", "primitive"))
    factor = sp.exp(primitive/2)
    c = primitive.diff(r)
    trial = f/factor
    transformed = factor*(trial.diff(r, 2)+c*trial.diff(r))
    zero(transformed-f.diff(r, 2)+(c.diff(r)/2+c**2/4)*f)
    # Basis with last spatial direction inward. Reverse the reflected velocity.
    time, v, w, ds, dy, dr = sp.symbols("epsilon v w D_t D_y D_r", real=True)
    direct = sp.Matrix([time, v, w])
    reflected = -sp.Matrix([time, v, -w])
    covector = sp.Matrix([ds, dy, dr])
    zero(reflected.dot(covector)+direct.dot(covector)-2*w*dr)
    print("Normal conjugation and reversed reflected transport derivative OK")


def final_annulus():
    # Differentiate the full field in physical variables, including angular and time terms.
    r, k = sp.symbols("r k", positive=True)
    phi, time, tau, m, V = sp.symbols("phi t tau m V", real=True)
    chi = sp.Function("chi")(r)
    a = sp.exp(-k*r)
    wave = a * sp.cos(m*phi+tau*time)
    w = chi*wave
    residual = (w.diff(r, 2)+w.diff(r)/r+w.diff(phi, 2)/r**2-w.diff(time, 2)-V*w)
    gap = k**2-k/r-m**2/r**2+tau**2-V
    derivative_part = chi.diff(r, 2)+(1/r-2*k)*chi.diff(r)
    zero(residual-wave*(derivative_part+chi*gap),
         gap.diff(r)-k/r**2-2*m**2/r**3)
    if gap.diff(r).is_positive is not True:
        raise ValueError("gap derivative sign")
    # A negative control where the derivative-only residual erroneously vanishes.
    unit = {r:1, k:3, m:2, tau:1, V:2, phi:0, time:0}
    plateau = residual.subs(chi, sp.Integer(1)).doit().subs(unit)
    zero(plateau-sp.exp(-3), derivative_part.subs(chi, sp.Integer(1)).doit())
    print("Annulus: full polar product rule OK. Coefficient slope =", gap.diff(r), "> 0.")
    print("Plateau control at r=1, k=3, m=2, tau=1, V=2, phase=0:", plateau)
    print("Derivative-only expression at that point: 0")


if __name__ == "__main__":
    print("SymPy", sp.__version__)
    inner_boundary()
    wall_coordinates()
    final_annulus()
    print("Local identities and sign controls only. See the manuscript for the estimates.")
