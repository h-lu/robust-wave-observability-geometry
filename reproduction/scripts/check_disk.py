"""Symbolic checks for the local disk tests. No path search or PDE solver.

Use a frame aligned with the test at the contact time. Differentiate the
actual trigonometric functions along a line before inserting the contact and
unit-speed conditions. The comparison and global topological arguments are
in the manuscript.
"""
import sympy as sp


def zero(expr):
    value = sp.simplify(sp.expand(expr))
    assert value == 0, value


t, y, z, u, v = sp.symbols("t y z u v", real=True)


def frame(angle):
    # m = (cos,-sin), n = (sin,cos) in the orthonormal starting frame.
    x1, x2 = y+t*u, z+t*v
    return (x1*sp.cos(angle)-x2*sp.sin(angle),
            x1*sp.sin(angle)+x2*sp.cos(angle))


def at_zero(f, order=0):
    return f.diff(t, order).subs(t, 0)


def cap():
    l, q, A = sp.symbols("lambda q A")
    Y, Z = frame(l*t)
    test = Z-A-q*Y**2
    zero(at_zero(test, 1)-l*y*(1+2*q*z)-v+2*q*y*u)
    second = -l*l*z+2*l*u-2*q*((u-l*z)**2+y*(-l*l*y-2*l*v))
    zero(at_zero(test, 2)-second)
    base = at_zero(test)
    inward = -base.diff(y)*y-base.diff(z)*z
    zero(inward.subs(z, A+q*y*y)-q*y*y+A)
    a, U, V = sp.symbols("a U V")
    params = {l: a+5*a*a, q: a+3*a*a, A: a+a*a}
    expanded = second.subs({z: A+q*y*y, u: 1+a*a*U, v: a*V}).subs(params)
    zero(sp.series(expanded, a, 0, 3).removeO()-4*a*a)
    wall = q*(1-a*a*U**2)-A
    zero(sp.series(wall.subs(params), a, 0, 3).removeO()-2*a*a)
    print("Rotating cap tangency, inward derivative, light Hessian and leading signs OK")


def chord_and_angles():
    r, p = sp.symbols("r p", positive=True)
    phi = sp.exp(r)*(1-r)
    radial = phi.diff(r, 2)*p*p+phi.diff(r)/r*(1-p*p)
    zero(radial-2*p*phi.diff(r)+phi+r*sp.exp(r)*(1-p)**2)
    H, T = sp.symbols("H T")
    barrier = -4*H*(1-(y+t*u)**2-(z+t*v)**2)-2*H*(T+t)**2
    zero(at_zero(barrier, 2).subs(u**2, 1-v**2)-4*H)
    h = sp.Symbol("h")
    # The short-time transverse test near the bottom of the circle.
    transverse = -(y+t*u)+h/256*(1+(1+z+t*v)+(1+z+t*v)**2-(t+T)**2/4)
    zero(at_zero(transverse, 2)-h/256*(2*v*v-sp.Rational(1, 2)))
    print("Radial chord comparison, initial barrier and transverse test Hessians OK")


def rotating_contact():
    c, w, j = sp.symbols("chi speed acceleration")
    angle = w*t+j*t**2/2
    Y, _ = frame(angle)
    A, q, D = [sp.Function(name)(t) for name in ("A", "q", "D")]
    E = -D*sp.sin(c+angle)
    zero(at_zero(E, 2) - ((w*w*at_zero(D)-at_zero(D, 2))*sp.sin(c)
                           -(j*at_zero(D)+2*w*at_zero(D, 1))*sp.cos(c)))
    # Form the polynomial |x+t xi|^2 before passing to contact.
    G = Y+E+A+q*((y+t*u)**2+(z+t*v)**2)
    g = at_zero(G)
    e = at_zero(E)
    p = at_zero(A)+at_zero(q)*(y*y+z*z)
    second = (-j*z-2*w*v+w*w*(p+e)+at_zero(E, 2)+at_zero(A, 2)
              +at_zero(q, 2)*(y*y+z*z)+4*at_zero(q, 1)*(y*u+z*v)+2*at_zero(q))
    zero(at_zero(G, 2)-second+w*w*g-2*at_zero(q)*(u*u+v*v-1))
    normal = y*g.diff(y)+z*g.diff(z)
    zero(normal-g-(-at_zero(A)+at_zero(q)-e)-at_zero(q)*(y*y+z*z-1))

    a, H, mu = sp.symbols("a H mu")
    triples = [(8, mu), (10, 3*mu/4), (12, mu/2)]
    factors = [a*(1-n*a*a)*(1-(1-f)*H) for n, f in triples]
    for i in range(2):
        n, f = triples[i]
        zero(factors[i]-factors[i+1]
             -2*a**3*(1-(1-f)*H)-a*(1-(n+2)*a*a)*mu*H/4)
    mu = sp.Rational(1, 2**18)
    kappa, delta = mu/1000, mu*mu/1000
    assert 2*kappa*kappa+5*kappa+200*delta < mu/4
    print("Contact Hessian with moving origin, wall sign formula and gap arithmetic OK")


def half_disk():
    alpha, k, x = sp.symbols("alpha k x", positive=True)
    g = sp.cos(k*t)**2
    zero(g.diff(t, 2)-2*k*k*(1-2*g))
    lower = 2*alpha*x*x-8*alpha*k*x+2*k*k*(1-2*x*x)-2*alpha*k*k
    goal = (alpha-4*k*k)*x*x+(2-18*alpha)*k*k
    zero(lower-goal-alpha*(x-4*k)**2)
    assert sp.Rational(1, 40)-4*sp.Rational(1, 20)**2 > 0
    assert 2-18*sp.Rational(1, 40) > 0
    print("Half-disk exclusion, completed square and positive coefficients OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    cap()
    chord_and_angles()
    rotating_contact()
    half_disk()
