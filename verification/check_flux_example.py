#!/usr/bin/env python3
"""Test all four choices of time in the free comparison, with a split Gaussian sum."""
from functools import lru_cache
from itertools import product
from math import ceil, erfc, exp, fsum, log, log1p, pi, prod, sqrt

def check(x, y, label):
    if x > y + 3e-10 * (1 + abs(x) + abs(y)):
        raise ArithmeticError((label, x, y))


def close(x, y, label):
    check(abs(x - y), 0., label)




def theta(a):
    if a < 1:
        return theta(1/a)/sqrt(a)
    return 1 + 2*sum(exp(-pi*a*k*k) for k in range(1, 7))


@lru_cache(maxsize=None)
def norms(x, n):
    entries = [[(i*p)**2 for i in range(n+1)] for p in x]
    return [(entries[0][i]+entries[1][j]+entries[2][k], 1 << ((i > 0)+(j > 0)+(k > 0)))
            for i, j, k in product(range(n+1), repeat=3) if i+j+k]


def g(x, b):
    """Split the spatial image integral at b. Poisson sum only its upper part."""
    v = prod(x)
    first = fsum(w*exp(-q/(4*b))*(1+q/(4*b))/q**2 for q, w in norms(x, 12))

    def tail(q):
        a = 4*pi*pi*q
        return 2*(exp(-a*b)/sqrt(b)-sqrt(pi*a)*erfc(sqrt(a*b)))

    second = 2/sqrt(b)+fsum(w*tail(q) for q, w in norms(tuple(1/p for p in x), 12))
    return v/pi**2 * first + second/(2*sqrt(pi)) - v/(32*pi**2*b*b)


def X(t, x, n):
    v = prod(x)
    a = 2*fsum(log(theta(t*p*p/v)) for p in x)
    return a - 2*fsum(w*log1p(-exp(-2*pi*t*sqrt(q)))
                      for q, w in norms(tuple(1/p for p in x), n))


def symmetric(y):
    values = []
    for i in range(4):
        t, x = y[i], y[:i]+y[i+1:]
        close(g(x, .06), g(x, .102), 'two integration splits')
        values.append(t*g(x, .08)+X(t, x, 22))
    close(max(values), min(values), 'time permutation')


def counts(length):
    # The whole subset is the maximum energy among all binary occupations.
    P, a, b, eps = 1024*length**4, .5, 1.5, .125
    shell = list(product(range(length,2*length), repeat=3))
    costs = [4*pi*sqrt(sum(u*u for u in k))/P for k in shell]
    check(max(costs), 8*pi*sqrt(3)*length/P, 'one neutral pair')
    check(fsum(costs),eps,'all neutral pairs')
    if len(set(shell)) != length**3 or any(tuple(-i for i in k) in shell for k in shell):
        raise ArithmeticError('oscillator list')
    for q in [(0,0,0),(P//9,0,0),(3,P//16,-P//14)]:
        energy = 2*pi*sqrt(sum(u*u for u in q))/P
        n = max(0,ceil((a+eps-energy)*P/(4*pi)))
        cost = energy+4*pi*n/P
        check(a+eps, cost, 'base energy')
        check(cost+fsum(costs),b-eps,'full subset')
        if length <= 2:
            found = set()
            for mask in product((0,1), repeat=len(shell)):
                pairs = [v for k,r in zip(shell,mask) if r for v in (k,tuple(-u for u in k))]
                p = tuple(q[j]+sum(v[j] for v in pairs) for j in range(3))
                if p != q:
                    raise ArithmeticError('net momentum')
                found.add(tuple(sorted(pairs)))
            if len(found) != 2**(length**3):
                raise ArithmeticError('multiplicity')


if __name__ == '__main__':
    for y in [(1., 1., 1., 1.), (1.7, .95, .72, 1.23), (.9, 1.2, .91, .96),
              (.8, .8, 1.1, 1.5)]:
        symmetric(y)
    unit = (1.,)*3
    x = lambda u: X(u, unit, 23)
    purity = lambda u: exp(x(2*u)-2*x(u))
    close(purity(.5), .00351937346012539, 'half size purity')
    check(purity(.5), purity(1), 'nontrivial cooling')
    check(purity(1), purity(2), 'nontrivial cooling')
    errors = [abs(u**3*X(u, unit, 50)-pi*pi/45) for u in [.4, .2, .1]]
    for e, f in zip(errors, errors[1:]):
        check(f, e/2, 'approach to pressure coefficient')
    for length in (1, 2, 3, 6, 11):
        counts(length)
    print('Exact total momentum and oscillator windows passed on five shell sizes')
    print('Flux comparison passed on 16 axis choices, two integral splits and three ratios')
