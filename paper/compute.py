"""Gains of a union in the games of the paper: exact rational values,
except for the exponent 3/2, where rational bounds are proved.

The function q depends only on the number j of other players and is given
as the list of its values. All comparisons use rational arithmetic.
"""
from fractions import Fraction as Q
from math import comb, isqrt

from ouropen_emit import Emitter

SCALE = 10**15


def moment(q, l, k):
    """C(l,k) times the integral of p_q(t) t^k (1-t)^(l-k)."""
    size = len(q) - 1
    total = sum(Q(q[j]) * Q(comb(size, j) * comb(l, k), comb(size + l, j + k))
                for j in range(size + 1) if q[j])
    return total / (size + l + 1)


def value_parts(q, n, s, m):
    """Union value and s times the worker value for f(k) = min(k, m)."""
    r = n - s
    union = sum((min(j + s, m) - min(j, m)) * moment(q, r, j)
                for j in range(min(r + 1, m)))
    worker = sum(moment(q, n - 1, k) for k in range(m))
    return union, s * worker


def gain(q, n, s, m):
    union, workers = value_parts(q, n, s, m)
    return union - workers


def bound_constant(q):
    """Least kappa in the marginal-sum bound for q(B) = q[|B|]."""
    assert all(q[j] > 0 or q[j] == q[j - 1] for j in range(1, len(q)))
    return max(Q(j * (q[j] - q[j - 1])) / q[j]
               for j in range(1, len(q)) if q[j])


def squares(size=235, cap=20):
    return [min(j, cap)**2 for j in range(size + 1)]


def power_bounds(size=400, cap=30):
    """Rational numbers below and above min(j, cap)^(3/2)."""
    low = [Q(isqrt(min(j, cap)**3 * SCALE**2), SCALE)
           for j in range(size + 1)]
    return low, [x + Q(1, SCALE) if x else x for x in low]


def firms_gain(c, n, r):
    """Gain for min(k, 1) with c firms, one of which is enough."""
    return Q(c, (r + 1) * (r + c + 1)) - Q((n - r) * c, n * (n + c))


def limits(a, y):
    """The limits beta_0 and beta_1 in the proof of sharpness."""
    return (y * (1 + a*y) / (1 + y)**2,
            y * (2 + 3*a*y + a*y*y) / (1 + y)**3)


if __name__ == '__main__':
    out = Emitter()
    q = squares()
    one, two = gain(q, 30, 27, 1), gain(q, 30, 27, 2)
    tiny = Q(1, 10**6)
    out.check('squares, one worker', abs(one - Q('0.153216')) < tiny)
    out.check('squares, two workers', abs(two + Q('2.441295')) < tiny)
    out.check('squares, constant', bound_constant(q) <= 2)

    low, high = power_bounds()
    parts = [(value_parts(low, 60, 55, m), value_parts(high, 60, 55, m))
             for m in (1, 2)]
    out.check('power 3/2, one worker',
              parts[0][0][0] - parts[0][1][1] >= Q('0.349402'))
    out.check('power 3/2, two workers',
              parts[1][1][0] - parts[1][0][1] <= Q('-0.205594'))

    out.check('formula for competing firms', all(
        firms_gain(c, n, r) == gain([0] + [1] * c, n, n - r, 1)
        for c in range(1, 5) for n in range(2, 12) for r in range(n - 1)))
    out.check('safe unions with competing firms', all(
        (min(gain([0] + [1] * c, n, n - r, m) for m in range(1, n + 1)) >= 0)
        == (n >= r * (r + c + 1))
        for c in (1, 2, 10) for n in range(2, 14) for r in range(n - 1)))
    out.check('outsiders among 100 workers', all(
        r * (r + c + 1) <= 100 < (r + 1) * (r + c + 2)
        for c, r in ((1, 9), (10, 5))))
    out.check('identity for the limits', all(
        limits(a, y)[1] - 2*limits(a, y)[0]
        == y*y * (a - 2 - a*y) / (1 + y)**3
        for a in (Q(5, 2), Q(3), Q(8)) for y in (Q(1, 7), Q(1, 2), Q(3))))
    out.save()
