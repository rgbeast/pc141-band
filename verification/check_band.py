"""Independent finite-spectrum checks. Only the standard library is used."""

from fractions import Fraction as Q
from math import ceil, comb, exp, isclose, log
from random import Random


def add(p, q):
    r = p.copy()
    for ab, w in q.items():
        r[ab] = r.get(ab, 0) + w
    return r


def prod(p, q):
    r = {}
    for (a, b), w in p.items():
        for (c, d), v in q.items():
            idx = (a + c, b + d)
            r[idx] = r.get(idx, 0) + w*v
    return {j: w for j, w in r.items() if w}


def scale(p, w):
    return {j: v*w for j, v in p.items()}


def power(p, n):
    r = {(0, 0): Q(1)}
    for _ in range(n):
        r = prod(r, p)
    return r


def win(p, n):
    r = {}
    q = add({(0, 0): Q(1)}, scale(p, -1))
    for k in range(n, 2*n + 1):
        r = add(r, scale(prod(power(p, k), power(q, 2*n-k)), comb(2*n, k)))
    return r


def step(z, n):
    return sum(comb(2*n, k) * (1+z)**k * (1-z)**(2*n-k)
               for k in range(n, 2*n+1)) / (4**n)


def exact():
    # Rational test coordinates and rational polynomial coefficients.
    # This tests two ways of evaluating the same expression, including signed shifts.
    states = [(Q(3,4), 11, 0), (Q(3,4), 8, 0), (Q(1,2), 7, 0), (Q(1,2), 1, 1),
              (Q(1,4), 5, 1), (Q(3,4), 9, 2)]
    left, right, delta, size = Q(7,8), Q(1,4), Q(1,28), Q(1,8)

    def moment(g, a):
        return sum(w*x**a for x, w, h in states if h == g)

    def table(a, b):
        return sum(moment(g, a)*moment(g, b) for g in range(4))

    def read(p):
        return sum(w*table(*ab) for ab, w in p.items())

    def direct(n, correction):
        total = Q(0)
        for x, w, g in states:
            for y, v, h in states:
                if g != h:
                    continue
                a, b = step((left*x-y)/2-delta, n), step((y-right*x)/2-delta, n)
                assert 0 <= a <= 1 and 0 <= b <= 1
                total += w*v*a*b*(((x-y)/size)**2 if correction else 1)
        return total

    p = {(0,0): (1-delta)/2, (1,0): left/4, (0,1): Q(-1,4)}
    q = {(0,0): (1-delta)/2, (1,0): -right/4, (0,1): Q(1,4)}
    mask = power({(1,0): 1/size, (0,1): -1/size}, 2)
    assert read(mask) == (table(2,0)-2*table(1,1)+table(0,2))/size**2
    assert 0 < read(mask) < table(0,0)/size**2
    for n in range(5):
        gate = prod(win(p,n), win(q,n))
        corrected = prod(mask, gate)
        assert max(a+b for a,b in gate) <= 4*n
        assert max(a+b for a,b in corrected) <= 4*n+2
        assert read(gate) == direct(n, False)
        assert read(corrected) == direct(n, True)
    for j in range(-20, 21):
        z = Q(j,20)
        for n in range(21):
            v = step(z, n)
            assert 0 <= v <= 1
            assert (v if z <= 0 else 1-v) <= (1-z*z)**n
    print("Exact two-variable expansion, sector masks and 861 rational tail checks passed")


def physical():
    rng = Random(141)
    active = 0
    for _ in range(100):
        p, t = 20., 2.
        lo, a, b, hi = .1, .25, .85, 1.1
        e = [0., 0., .5, .5, hi, lo] + [rng.random()*3 for _ in range(12)]
        g = [0, 0, 0, 1, 0, 0] + [rng.randrange(3) for _ in range(12)]
        ref = rng.uniform(-1., 1.)
        e = [v + ref for v in e]
        z = lambda s: sum(exp(-s*v) for v in e)
        shift = log(z(p)/z(p/2))/(p/2)
        f = [v+shift for v in e]
        R = lambda s: sum(exp(-s*v) for v in f)
        assert isclose(R(p), R(p/2), rel_tol=1e-12)
        eta = rng.choice([1., .25, .05, .005])
        beta = eta*log(R(p))/p
        assert beta <= 1
        x = [exp(-eta*v-beta) for v in f]
        w = [exp(-t*v) for v in f]
        q = lambda v: exp(-eta*v)
        delta = exp(-2)*min(q(lo)-q(a), q(b)-q(hi))/4
        s = eta*exp(-2-hi)*a
        out = sum(exp(-p*v) for v in f if (t+1)*v > 1)/R(p)
        assert out <= exp(-p/(2*(t+1)))+1e-14
        spread = 0.
        for i, v in enumerate(e):
            assert 0 < x[i] <= 1+1e-14
            assert isclose(x[i], exp(-eta*v)/z(p)**(eta/p), rel_tol=1e-12)
            for j, u in enumerate(e):
                if g[i] != g[j]:
                    continue
                ratio = ((x[i]-x[j])/s)**2
                spread += w[i]*w[j]*ratio
                l = (q(lo)*x[i]-x[j])/2 - delta
                h = (x[j]-q(hi)*x[i])/2 - delta
                assert -1 <= min(l,h) <= max(l,h) <= 1
                if v == u:
                    assert ratio == 0
                if a < u-v < b and (t+1)*f[i] <= 1:
                    assert min(l,h) >= delta and ratio >= 1
                    assert w[i]*w[j] >= exp(-2-t*b)
                    active += 1
                if lo < u-v < hi:
                    assert ratio <= (hi*eta/s)**2
                else:
                    assert min(l,h) <= -delta + 1e-13
        n = ceil(log(4*max(1,spread))/delta**2)
        assert exp(-n*delta**2)*max(1,spread) <= .25+1e-13
    assert active >= 200
    print("100 unshifted spectra passed, inner pairs checked", active)


if __name__ == "__main__":
    exact()
    physical()
