"""Exact local identities and finite consistency tests for the wave proof.

This script uses formal symbols, elementary integration of polynomials and
rational matrices. It does not solve a PDE or certify an asymptotic estimate.
"""
from itertools import product
from math import comb, factorial

import sympy as sp


def zero(expression):
    if isinstance(expression, sp.MatrixBase):
        for entry in expression:
            zero(entry)
        return
    value = sp.expand(expression)
    assert value == 0, value


def moments():
    """Evaluate both halves of the tent weight on a fixed polynomial basis."""
    t = sp.Symbol("t", real=True)
    b = sp.Symbol("b", positive=True)
    for degree in range(11):
        h = t**degree
        second = sp.diff(h, t, 2)
        weighted = (sp.integrate((b+t)*second, (t, -b, 0))
                    + sp.integrate((b-t)*second, (t, 0, b)))
        zero(weighted - (h.subs(t, b)+h.subs(t, -b)-2*h.subs(t, 0)))
    zero(sp.integrate(b-t, (t, 0, b))-b**2/2)
    # Three unit directions sum to zero and the pairwise distance is sqrt(3).
    directions = (sp.Matrix([0, 1]),
                  sp.Matrix([-sp.sqrt(3)/2, -sp.Rational(1, 2)]),
                  sp.Matrix([sp.sqrt(3)/2, -sp.Rational(1, 2)]))
    zero(sum(directions, sp.zeros(2, 1)))
    for i, v in enumerate(directions):
        zero(v.dot(v)-1)
        w = v-directions[(i+1) % 3]
        zero(w.dot(w)-3)
    print("Tent moments, degrees 0 through 10, and balanced triangle geometry OK")


def conjugation():
    """An integrated sign test with two nonzero spatial boundary terms.

    Time derivatives vanish on both time faces. The signs of the normal
    derivatives are opposite on the two spatial faces. This checks a fixed
    polynomial in flat coordinates, not the manifold integration by parts.
    """
    t, x = sp.symbols("t x")
    v = (1-t*t)**2*x*(1-x)*(1+x+t*x)
    phi = x + t*x**2 + x**4 + 2*t**2 + t**3*x
    variables = (t, x)
    lorentz = sp.diag(-1, 1)

    def P(f):
        return f.diff(x, 2)-f.diff(t, 2)

    def raised(f):
        return lorentz*sp.Matrix([f.diff(z) for z in variables])

    def G(f, g):
        return raised(f).dot(sp.Matrix([g.diff(z) for z in variables]))

    def integral(f):
        # On [-1,1] x [0,1].
        return sum(c*sp.Rational(2, (i+1)*(j+1))
                   for (i, j), c in sp.Poly(f, t, x).terms() if i % 2 == 0)

    symmetric = P(v) + G(phi, phi)*v
    skew = -2*G(phi, v)-P(phi)*v
    H = sp.hessian(phi, variables)
    bulk = (4*raised(v).dot(H*raised(v))
            + 4*raised(phi).dot(H*raised(phi))*v**2 - P(P(phi))*v**2)
    boundary = phi.diff(x)*v.diff(x)**2
    flux = integral(boundary.subs(x, 1)-boundary.subs(x, 0))
    assert flux != 0
    zero(integral(2*symmetric*skew) - integral(bulk) + 2*flux)
    p = 3 + t + x*x
    zero(integral(p*G(v, v) + P(v)*p*v - P(p)*v**2/2))
    print("Integrated Carleman identity and auxiliary multiplier on a flat polynomial test OK")


def real_correction():
    """Check the full product rules and gauge, with arbitrary scalar products."""
    g, Q, A, B, F, V0, PQ, PA, PB, S, Z = sp.symbols(
        'g Q A B F V0 PQ PA PB S Z')
    objects = [g, Q, A, B]
    metric = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f"m{min(i,j)}{max(i,j)}"))
    metric[0, 0] = Q
    metric[1, 0] = metric[0, 1] = S
    metric[1, 1] = Z
    # Basis entries stand for dg,dQ,dA,dB.
    dg, dQ, dA, dB = (sp.eye(4)[:, i] for i in range(4))

    def G(a, b):
        return a.dot(metric*b)

    w = g+A*g*Q+B*Q**2
    dw = sp.Matrix([w.diff(arg) for arg in objects])
    pw = dw.dot(sp.Matrix([F+V0*g, PQ, PA, PB]))
    H = sp.hessian(w, objects)
    pw += sum(H[i, j]*metric[i, j] for i, j in product(range(4), repeat=2))
    C1rest = A*PQ+Q*PA+2*G(dA, dQ)
    C2rest = A*F+2*G(dA, dg)+2*B*PQ+Q*(PB-V0*B)+4*G(dB, dQ)
    zero(pw-V0*w-(F+2*A*S+2*B*Z)-g*C1rest-Q*C2rest)

    h1, h2, h3, h4 = sp.symbols("h1 h2 h3 h4")
    remainder = (F+2*A*S+2*B*Z).subs({A: -F*h3/2, B: -F*h4/2})
    zero(remainder-F*(g*h1+Q*h2)-F*(1-h1*g-h2*Q-h3*S-h4*Z))
    U1 = A*dQ+Q*dA
    U2 = A*dg+2*B*dQ+Q*dB
    change = g*U1+Q*U2
    transform = sp.Matrix([[1+A*Q, B*Q],
                           [G(2*dg+change, U1), 1+G(2*dg+change, U2)]])
    zero(dw-dg-change)
    zero(transform*sp.Matrix([g, Q])-sp.Matrix([w, G(dw, dw)]))

    # P(e^(beta w) w)/exp(beta w) after imposing the transformed relation.
    alpha, beta, q_w, r, ph, h = sp.symbols("alpha beta q_w r ph h")
    field = sp.Symbol("w")
    lhs = (V0-alpha)*field-2*beta*q_w+2*(beta*q_w+field*r)+(ph+h)*field
    zero(lhs-field*(V0-alpha+2*r+ph+h))
    print("Full four-generator product rule, two-row transformation and exponential gauge OK")


def boundary_rows():
    """Use noncommuting operators, then test the spatial row recovery."""
    r = sp.Symbol("r")
    operators = sp.symbols("L0:6", commutative=False)
    g = sp.Symbol("g", commutative=False)
    deriv = [sp.S.Zero, g]
    # U'' = L U to Taylor order. Each L_j multiplies on the left.
    for j in range(5):
        deriv.append(sum(comb(j, i)*operators[i]*deriv[j-i] for i in range(j+1)))
    U = sum(u*r**i/factorial(i) for i, u in enumerate(deriv))
    L0, L1, L2 = operators[:3]
    zero(deriv[2])
    zero(deriv[3]-L0*g)
    zero(deriv[4]-2*L1*g)
    zero(deriv[5]-L0*L0*g-3*L2*g)
    canceller = sp.expand(U - r*U.diff(r) + (r*r*L0/3 + r**3*L1/4)*U)
    for degree in range(5):
        zero(canceller.coeff(r, degree))
    zero(canceller.coeff(r, 5)-L0*L0*g/45+L2*g/10)
    # U_a - R U_Ra, with a tangential derivative acting on the whole product.
    da = sp.Symbol("da", commutative=False)
    mixed = sp.expand(da*(U-r*U.diff(r)))
    for degree in range(3):
        zero(mixed.coeff(r, degree))
    zero(mixed.coeff(r, 3)+da*L0*g/3)
    # Recover the three odd spatial coefficients after the known fourth row.
    r = sp.Symbol("r", positive=True)
    c1, c3, c4, c5, c6 = sp.symbols("c1 c3 c4 c5 c6")
    f = c1*r+c3*r**3+c4*r**4+c5*r**5+c6*r**6

    def column(j):
        return sp.Matrix([1, j, j*(j-1)])

    matrix = sp.Matrix.hstack(*(column(j) for j in (1, 3, 5)))
    assert matrix.det() == 16
    measured = sp.Matrix([f/r, f.diff(r), r*f.diff(r, 2)])
    errors = matrix.inv()*(measured - column(4)*c4*r**3)
    errors -= sp.Matrix([c1, c3*r**2, c5*r**4])
    zero(errors-matrix.inv()*column(6)*c6*r**5)
    zero((matrix.inv()*column(4))[0]-sp.Rational(-1, 8))
    # Linear independence of the five groups in the frozen model, two tangential variables.
    a, b = sp.symbols("a b")
    p = a*a-b*b
    polynomials = [1, a, b, a*a, a*b, b*b, a*p, b*p, p*p]
    monomials = [a**i*b**j for i in range(5) for j in range(5-i)]
    rows = sp.Matrix([[sp.Poly(f, a, b).coeff_monomial(m)
                       for m in monomials] for f in polynomials])
    assert rows.rank() == 9
    print("Noncommuting normal Taylor rows through order five and odd-data matrices OK")
    print("Frozen trace rows at two tangential variables have exact rank 9 OK")


def profile_kernels():
    """Four Picard terms for noncommuting 2 by 2 time profiles on the triangle."""
    r, q, a, b, t = sp.symbols("r q a b t")

    def C(x):
        return sp.Matrix([[x, 1], [2*x*x, -x]])

    def integrate(matrix, variables):
        return matrix.applyfunc(lambda entry: sp.integrate(entry, *variables))

    assert C(1)*C(2) != C(2)*C(1)
    for forward in (True, False):
        sign = 1 if forward else -1
        initial = sign*integrate(C(a), [(a, 0, r)])/2
        K = term = initial
        for _ in range(3):
            shifted = term.subs({r: a, q: b})
            integrand = shifted*C(a-b) if forward else -C(a+b)*shifted
            term = integrate(integrand.applyfunc(sp.expand), [(b, 0, q), (a, 0, r)])
            K = K + term
        zero(K.subs(q, 0) - initial)
        zero(K.subs(r, 0))
        zero(2*K.subs({r: t, q: 0}).diff(t)-sign*C(t))
        # Subtract the last input term because the series stops after order four.
        prev = K-term
        target = prev*C(r-q) if forward else -C(r+q)*prev
        zero(K.diff(r, q)-target)
        wrong_order = C(r-q)*prev if forward else -prev*C(r+q)
        assert (target-wrong_order).subs({r: 1, q: 2}) != sp.zeros(2)
        # Check k_tt - k_ss equals K_rq and no factor two is lost.
        s = sp.Symbol("s")
        args = {r: (t+s)/2, q: (t-s)/2}
        k = K.subs(args)
        zero(k.diff(t, 2)-k.diff(s, 2)-target.subs(args))
    print("Forward and reverse matrix kernels through Picard order four with order controls OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    moments()
    conjugation()
    real_correction()
    boundary_rows()
    profile_kernels()

