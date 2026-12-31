"""Finite symbolic checks for the proof of the cost lower bound.

Chebyshev tests exercise finite lists only. All-frequency solvability,
uniform estimates and existence are treated in the text.
"""
if not __debug__:
    raise RuntimeError("Run without -O to enable checks")

from math import comb
import sympy as sy


def zero(x):
    x = sy.factor(x)
    assert x == 0, x


# Derive the scaled polar operator by the chain rule. Test an arbitrary mode.
r, s, ep, K = sy.symbols("r s ep K", positive=True)
m, n, h, j, u, v = sy.symbols("m n h j u v")
A = sy.Function("A")(r)
F = sy.Function("F")(s)
b = sy.Function("b")(s)
rad = A*F


def radial(g):
    return sy.diff(g, r)+ep*K*sy.diff(g, s)


lap = (radial(radial(rad))+radial(rad)/r
       - ((m*u+n*v)**2/r**2 - (h*u+j*v)**2)*rad)
lap = lap.subs({A.diff(r, 2): K*K*(b*b-ep*b.diff(s))*A,
                A.diff(r): -K*b*A})
freq = (u*u*(m*m/r**2-h*h) + 2*u*v*(m*n/r**2-h*j)
        + v*v*(n*n/r**2-j*j))
rhs = (ep**2*F.diff(s, 2)+ep*(-2*b+1/(K*r))*F.diff(s)
       +(b*b-ep*b.diff(s)-b/(K*r))*F - freq*F/K**2)
zero(lap/(A*K**2)-rhs)
print("Exact normalized polar operator OK")


# Use exact averages of cos^m sin^0 in each angle.
X, Y, a, d = sy.symbols("X Y a d")
trial = a*X+d*Y


def average(p, x):
    return sy.expand(sum(c*sy.Rational(comb(k, k//2), 2**k)
                         for (k,), c in sy.Poly(p, x).terms() if k % 2 == 0))


def gram(x, y):
    return 2*average(average(x*y*trial**2, X), Y)


gram_matrix = sy.Matrix([[gram(x, y) for x in [X, Y]] for y in [X, Y]])
zero(gram_matrix[0, 0]-3*a**2/4-d**2/2)
zero(gram_matrix[0, 1]-a*d)
zero(gram_matrix.det() - sy.Rational(3, 8)*(a*a-d*d)**2
     - sy.Rational(9, 16)*a*a*d*d)
print("ordinary projection, determinant sum of squares OK")


def cosine(x, k):
    return sy.chebyshevt(k, x).expand()


def verify(multiplier, target_x, target_y):
    prod = sy.expand(trial*multiplier)
    zero(average(prod, Y)-target_x)
    zero(average(prod, X)-target_y)


# Crossing case. Verify a basis of the right inverse in the balanced regime.
for x, y, amp, other in [(X, Y, a, d), (Y, X, d, a)]:
    for k in range(1, 22, 2):
        target = cosine(x, k)
        multiplier = 2*target*y/other if k > 1 else (
            2*cosine(x, 2)/amp-2*cosine(x, 3)*y/other)
        verify(multiplier, target if x == X else 0, target if x == Y else 0)
print("balanced crossing inverse, all 22 pure odd cosines up to order 21 OK")

# Verify the one-sided formula independently, including a zero inactive mode.
for left, right in [(1, 0), (sy.Rational(2, 3), sy.Rational(1, 3))]:
    for k in range(1, 20, 2):
        for cx, cy in [(1, 0), (0, 1)]:
            f1, f2 = cx*cosine(X, k), cy*cosine(Y, k)
            p = sy.cancel(f1/X)
            ubar = (left*average(p, X) - 2*right*average(Y*f2, Y))/(left**2-right**2)
            Z = 2*(f2-right*ubar*Y)/left
            U = (p-right*average(Y*Z, Y))/left
            prod = (left*X+right*Y)*(U+X*Z)
            zero(average(prod, Y)-f1)
            zero(average(prod, X)-f2)
print("one-sided crossing inverse, 40 exact basis tests OK")

# First three derivatives along a gradient vector field with frozen indefinite
# metric. Use an arbitrary Taylor polynomial, no trigonometric simplification.
t = sy.symbols('t')
q, v1, v2, h1, h2, f1, f2, g1, g2, g3 = sy.symbols(
    'q v1 v2 h1 h2 f1 f2 g1 g2 g3')
G = sy.Matrix([[g1, g3], [g3, g2]])
grad = sy.Matrix([q*v1+h1*X+f1*X**2/2, q*v2+h2*Y+f2*Y**2/2])
vel = G*grad
v0 = vel.subs({X: 0, Y: 0})
H = sy.diag(h1, h2)
first = grad.dot(vel)


def flow(z):
    return z.diff(X)*vel[0]+z.diff(Y)*vel[1]


second = flow(first)
third = flow(second)
zero(second.subs({X: 0, Y: 0})-2*v0.dot(H*v0))
zero(third.subs({X: 0, Y: 0})-4*(H*v0).dot(G*H*v0)
     -2*(f1*v0[0]**3+f2*v0[1]**3))
print("tangential X^2, X^3 at ordinary or crossing critical point OK")

# Verify the two boosts and crossing pairs exactly, before rounding.
delta = sy.symbols("delta", positive=True)
root = sy.sqrt(1 + delta)
metric = sy.diag(1, -1)
vm = sy.Matrix([1, root])
vp = sy.Matrix([root, -1])
zero(vm.dot(metric*vm) + delta)
zero(vp.dot(metric*vp) - delta)
zero(vm.dot(metric*vp) - 2*root)
zeta = sy.symbols("zeta", positive=True)
ch = (zeta + 1/zeta)/2
sh = (zeta - 1/zeta)/2
for sign in [1, -1]:
    p = sy.Matrix([ch, sh])
    q = sy.Matrix([ch, -sh])
    if sign == -1:
        p = sy.Matrix([sh, ch])
        q = sy.Matrix([-sh, ch])
    zero(p.dot(metric*p) - sign)
    zero(p.dot(metric*q) - sign*(zeta**2 + zeta**(-2))/2)
print("Exact timelike, spacelike and crossing pairings OK")

# Exact scaling of the whole stack and the axisymmetric lift.
d, k, j, n0, L = sy.symbols('d k j n0 L', positive=True)
wave = sy.Function('w')(r)
z = (d-2)/2
R = r**(-z)*wave
zero((R.diff(r, 2)+(d-2)*R.diff(r)/r)*r**z
     -wave.diff(r, 2)-z*(1-z)*wave/r**2)
length = sy.symbols('length', integer=True, positive=True)
zero(sy.summation(j, (j, n0, n0+length-1))
     -(2*n0+length-1)*length/2)
zero((k*j)**2/j-k*k*j)
print("n^2 attenuation, n^3 potential scale and axisymmetric lift OK")
