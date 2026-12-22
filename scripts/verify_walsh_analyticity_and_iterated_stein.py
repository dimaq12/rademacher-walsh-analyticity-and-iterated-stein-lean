"""Checks of the explicit identities and inequalities used in the paper.

The identities on finite cubes are checked in exact rational arithmetic. Every check is accompanied by a
control, a slightly altered statement that must fail; a check whose control does not fail counts as failed.
The proofs do not depend on this script.
"""
import itertools
import json
import random
from fractions import Fraction as Q
from pathlib import Path

import mpmath as mp

random.seed(20261222)
mp.mp.dps = 30
OUT = Path(__file__).with_name("walsh_analyticity_and_iterated_stein_verification.json")


def cube(n):
    return list(itertools.product((1, -1), repeat=n))


def avg(v):
    v = list(v)
    return sum(v) / Q(len(v))


def cond(f, S, n, x):
    """Average over the coordinates outside S, at the point x."""
    return avg(f(tuple(x[i] if i in S else y[i] for i in range(n))) for y in cube(n))


def rnd():
    return Q(random.randint(-9, 9), random.randint(1, 5))


def iterated(strict):
    """Truncation i_1, i_2 <= j is the conditional average over the signs with index <= j (k = 2, n = 3)."""
    n, ok = 3, True
    for j in range(n):
        x = {i: rnd() for i in itertools.product(range(n), repeat=2)}
        f = lambda r: sum(c * r[i[0]] * r[n + i[1]] for i, c in x.items())
        S = {a for a in range(2 * n) if a % n <= j}
        for r in cube(2 * n):
            t = sum(c * r[i[0]] * r[n + i[1]] for i, c in x.items()
                    if (max(i) < j if strict else max(i) <= j))
            ok &= cond(f, S, 2 * n, r) == t
    return ok


def products_of_signs(d=2):
    """r_{l,0} r_{l,l+1} are independent uniform signs; the control uses r_{0,0} r_{1,1} twice."""
    good, bad = {}, {}
    for r in cube(d * (d + 1)):
        g = tuple(r[l * (d + 1)] * r[l * (d + 1) + l + 1] for l in range(d))
        b = (g[0], g[0] * r[0] * r[0])
        good[g] = good.get(g, 0) + 1
        bad[b] = bad.get(b, 0) + 1
    unif = lambda c: len(c) == 2 ** d and len(set(c.values())) == 1
    return unif(good), unif(bad)


def masks(shift):
    """rho_j^|A| is the probability that |A| independent thresholds lie below rho_j."""
    rho = [Q(1, 5), Q(1, 2), Q(1, 2), Q(6, 7)]
    levels = sorted(set(rho))
    w = [levels[0]] + [b - a for a, b in zip(levels, levels[1:])] + [1 - levels[-1]]
    ok = sum(w) == 1 and min(w) >= 0
    for A in range(4):
        for r in rho:
            total = Q(0)
            for v in itertools.product(range(len(w)), repeat=3):
                p = w[v[0]] * w[v[1]] * w[v[2]]
                if all(v[i] < len(levels) and levels[v[i]] <= r for i in range(A)):
                    total += p
            ok &= total == r ** (A + shift)
    return ok


def random_products(sign):
    """E prod_{i in t} q_{a_i} (1 - q_{a_j}) = S^|t| (1 - S) for j outside t and 0 for j in t."""
    w = [Q(1, 6), Q(1, 3), Q(1, 2)]
    ok = True
    for q in itertools.product((0, 1), repeat=3):
        S = sum(a * b for a, b in zip(w, q))
        n = 3
        for t in itertools.chain.from_iterable(itertools.combinations(range(n), k) for k in range(n + 1)):
            for j in range(n):
                e = Q(0)
                for a in itertools.product(range(3), repeat=n):
                    m = Q(1)
                    for i in range(n):
                        m *= w[a[i]]
                    for i in t:
                        m *= q[a[i]]
                    e += m * (1 + sign * q[a[j]])
                ok &= e == (0 if j in t else S ** len(t) * (1 + sign * S))
    return ok


def l1_growth():
    """For the unit vectors of l^1(2^d) the random sum of the conditional averages is at least d/2 in the mean."""
    res = []
    for d in range(1, 9):
        # by symmetry the point omega = (1,...,1) suffices; levels k = 0..d-1
        pts = cube(d)
        total = 0
        for s in cube(d):
            for w in pts:
                c = [2 ** k if all(x == 1 for x in w[:k]) else 0 for k in range(d)]
                total += abs(sum(a * b for a, b in zip(s, c)))
        res.append(total / 4 ** d)
    return res


def cubic_kernel(power):
    """int e^{i t}/(1+a+i t)^3 dt = pi e^{-1} e^{-a}."""
    err = mp.mpf(0)
    for a in (0, 0.5, 2, 7):
        f = lambda t: mp.re(mp.expj(t) / (1 + a + 1j * t) ** power)
        v = 2 * mp.quadosc(f, [0, mp.inf], omega=1)
        err = max(err, abs(v - mp.pi * mp.exp(-1 - a)))
    return err


def half_period(c):
    """int_0^{c pi/|xi|} e^{-(l+a)s} ds (l+a) = 1 + r e^{-a s0}, l = eta + i xi, r = e^{-eta s0}."""
    err = mp.mpf(0)
    for eta, xi, a in ((0.1, 2, 3), (0.5, -1.5, 0), (0.01, 7, 11)):
        l = mp.mpc(eta, xi)
        s0 = c * mp.pi / abs(xi)
        v = mp.quad(lambda s: mp.exp(-(l + a) * s), [0, s0]) * (l + a)
        err = max(err, abs(v - 1 - mp.exp(-(eta + a) * s0)))
    return err


def first_chaos(m_extra):
    """The average of e^{z_l} e^{-z_l k} over z_l = t + 2 pi i l/M is 1 for k = 1 and 0 otherwise."""
    err, n, t = mp.mpf(0), 6, mp.mpf("1.3")
    M = n + m_extra
    for k in range(n + 1):
        v = sum(mp.exp((t + 2j * mp.pi * l / M) * (1 - k)) for l in range(M)) / M
        err = max(err, abs(v - (1 if k == 1 else 0)))
    return err


def interlacing(before):
    """The difference of sum_j r_j f_j(x) at the coordinate r_j is r_j E(f_j | first tau_j coordinates)."""
    d, tau, ok = 3, [0, 2, 2], True
    fs = [{x: rnd() for x in cube(d)} for _ in tau]
    key = [2 * i + 1 for i in range(d)] + [2 * t if before else 2 * t + 2 for t in tau]
    order = sorted(range(d + len(tau)), key=lambda c: key[c])
    n = d + len(tau)
    F = lambda z: sum(z[d + j] * fs[j][z[:d]] for j in range(len(tau)))
    for z in random.sample(cube(n), 12):
        for j in range(len(tau)):
            pos = order.index(d + j)
            diff = cond(F, set(order[:pos + 1]), n, z) - cond(F, set(order[:pos]), n, z)
            g = cond(lambda x: fs[j][x], set(range(tau[j])), d, z[:d])
            ok &= diff == z[d + j] * g
    return ok


def scalar_iterated_ratio():
    """p = 4, scalar functions, k = 1, 2: the ratio of the moments in random trials (a lower bound for K)."""
    best = {}
    for k in (1, 2):
        b = 0.0
        for _ in range(60):
            n = 3
            idx = list(itertools.product(range(n), repeat=k))
            x = {(i, j): random.gauss(0, 1) for i in idx for j in range(n)}
            num = den = 0.0
            for r in cube(k * n):
                full = [0.0] * n
                cut = [0.0] * n
                for (i, j), c in x.items():
                    v = c
                    for l in range(k):
                        v *= r[l * n + i[l]]
                    full[j] += v
                    if max(i) <= j:
                        cut[j] += v
                for s in cube(n):
                    den += sum(a * b_ for a, b_ in zip(s, full)) ** 4
                    num += sum(a * b_ for a, b_ in zip(s, cut)) ** 4
            b = max(b, (num / den) ** 0.25)
        best[k] = b
    return best


def main():
    checks = {}

    def add(name, value, control):
        checks[name] = {"holds": bool(value), "control_fails": not control}

    add("iterated truncation is a conditional average", iterated(False), iterated(True))
    add("products of signs are independent", *products_of_signs())
    add("mixture of masks", masks(0), masks(1))
    add("random products of projections", random_products(-1), random_products(1))
    growth = l1_growth()
    add("growth d/2 in l1", all(v >= d / 2 for d, v in enumerate(growth, 1)),
        all(v >= d for d, v in enumerate(growth, 1)))
    e1, e2 = cubic_kernel(3), cubic_kernel(4)
    add("inverse Laplace integral", e1 < mp.mpf(10) ** -12, e2 < mp.mpf(10) ** -3)
    e3, e4 = half_period(1), half_period(0.5)
    add("half period of the resolvent integral", e3 < mp.mpf(10) ** -15, e4 < mp.mpf(10) ** -3)
    e5, e6 = first_chaos(1), first_chaos(-1)
    add("first chaos from roots of unity", e5 < mp.mpf(10) ** -20, e6 < mp.mpf(10) ** -3)
    add("interlaced signs", interlacing(True), interlacing(False))

    data = {
        "checks": checks,
        "observations": {
            "l1 random sums, d = 1..8": growth,
            "largest observed ratio of fourth moments, k = 1, 2": scalar_iterated_ratio(),
        },
        "passed": sum(c["holds"] and c["control_fails"] for c in checks.values()),
        "total": len(checks),
    }
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps(data, indent=2))
    raise SystemExit(0 if data["passed"] == data["total"] else 1)


if __name__ == "__main__":
    main()
