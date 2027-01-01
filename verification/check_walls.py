"""Rational tests of the parity comparison and boundary variance identity."""

from fractions import Fraction as Q
from itertools import product
from math import comb


def b(n, j, p):
    return comb(2*n, j)*p**j*(1-p)**(2*n-j)


def parity():
    for n in range(0, 11, 2):
        for i in range(41):
            p = Q(i,40)
            even = sum(b(n,j,p) for j in range(n,2*n+1,2))
            full = sum(b(n,j,p) for j in range(n,2*n+1))
            assert even <= full <= 3*even
    print("246 exact parity comparisons passed")


# Each slice is C3 x C2 with counting measure. The label is the
# character of C3. K is a tensor product of two stochastic matrices.
# The nonconstant eigenvalues of the factors are 1/2 and 1/3.
# S = K and X = K/2 use convenient test scales.
def kernel(t, r, u):
    a = (1 + (2 if r % 3 == 0 else -1)*Q(1,2)**t)/3
    c = (1 + (-1)**u * Q(1,3)**t)/2
    return a*c


def slab(w, r, s):
    j, u, v = w
    return Q(1, 3*2**(r+s))*sum(kernel(1+r, j-g, u)*kernel(1+s, g, v) for g in range(3))


# The projected kernel depends only on the sum of the two C3
# differences and the two individual C2 differences.
walls = list(product(range(3),range(2),range(2)))
mult = 6**4 // len(walls)
states = [(g, (Q(1) if g == 0 else Q(1,2))*Q(1,3)**u)
          for g in range(3) for u in range(2)]
pairs = [(a/2,c/2,(a*c)**2) for g,a in states for h,c in states if h == g]


def moment(r,s):
    return sum(w*x**r*y**s for x,y,w in pairs)


def mul(p,q):
    d = {}
    for (a,b), v in p.items():
        for (c,e), w in q.items():
            key = (a+c,b+e)
            d[key] = d.get(key,0) + v*w
    return {a: v for a,v in d.items() if v}


def complement(p):
    d = {a: -v for a,v in p.items()}
    d[0,0] += 1
    return d


def val(p,x,y):
    return sum(c*x**r*y**s for (r,s),c in p.items())


def signed_root(n,j,k,p,q,sigma):
    f = {(0,0): Q(1)}
    for a,m in ((p,j//2),(complement(p),n-j//2),(q,k//2),(complement(q),n-k//2)):
        for _ in range(m):
            f = mul(f,a)
    sym = f.copy()
    for (r,s),c in f.items():
        sym[s,r] = sym.get((s,r),0) + c
    return mul(sym,{(1,0): 1/(2*sigma), (0,1): -1/(2*sigma)})


def test(n):
    # Rational score coefficients, chosen to check identities on [0,1].
    d, sigma = Q(1,64), Q(1,16)
    p = {(0,0): (1-d)/2,(1,0): Q(1,4),(0,1): Q(-1,4)}
    q = {(0,0): (1-d)/2,(1,0): Q(-1,16),(0,1): Q(1,4)}
    D = 2*n+1
    idx = [(a,b) for a in range(D+1) for b in range(D+1-a)]
    F = {w:slab(w,0,0) for w in walls}
    assert all(t > 0 for t in F.values())
    H = moment(0,0)
    law = {w:mult*F[w]**2/H for w in walls}
    assert sum(law.values()) == 1
    ratios = {(w,i):slab(w,*i)/F[w] for w in walls for i in idx}

    def expect(f):
        return sum(law[w]*f(w) for w in walls)

    for i,j in product(idx,repeat=2):
        assert H*expect(lambda w: ratios[w,i]*ratios[w,j]) == moment(i[0]+j[0],i[1]+j[1])
    assert H*expect(lambda w: (ratios[w,(1,0)] - ratios[w,(0,1)])**2) == (
        moment(2,0) - 2*moment(1,1) + moment(0,2))

    total = Q(0)
    even = range(n,2*n+1,2)
    for j,k in product(even,repeat=2):
        root = signed_root(n,j,k,p,q,sigma)
        assert all(a+b <= D and root.get((b,a),0) == -v for (a,b),v in root.items())
        obs = {w:sum(c*ratios[w,i] for i,c in root.items()) for w in walls}
        assert expect(lambda w:obs[w]) == 0
        variance = expect(lambda w:obs[w]**2)
        assert H*variance == sum(weight*val(root,x,y)**2 for x,y,weight in pairs)
        total += H*variance*comb(2*n,j)*comb(2*n,k)

    def tail(z):
        return sum(b(n,j,z) for j in range(n,2*n+1))
    Y = sum(w*((x-y)/sigma)**2*tail(val(p,x,y))*tail(val(q,x,y)) for x,y,w in pairs)
    assert 0 < Y/18 <= total <= Y
    if n == 2:
        # One antisymmetric polynomial with the full binomial gates.
        root = {}
        for j,k in product(range(n,2*n+1),repeat=2):
            a = signed_root(2*n,2*j,2*k,p,q,sigma)
            for i,c in a.items():
                root[i] = root.get(i,0) + c*comb(2*n,j)*comb(2*n,k)
        assert all(r+s <= 4*n+1 and root.get((s,r),0) == -v
                   for (r,s),v in root.items())
        def directed(x,y):
            return tail(val(p,x,y))*tail(val(q,x,y))
        def one(x,y):
            return (x-y)*(directed(x,y)+directed(y,x))/(2*sigma)
        obs = {w:sum(c*slab(w,*i)/F[w] for i,c in root.items()) for w in walls}
        assert expect(lambda w: obs[w]) == 0
        assert all(val(root,x,y) == one(x,y) for x,y,_ in pairs)
        assert H*expect(lambda w: obs[w]**2) == sum(
            weight*one(x,y)**2 for x,y,weight in pairs)
        print("Single-square identity passed in exact arithmetic")
    print("n =",n,"moments",len(idx)**2,"squares",len(even)**2,
          "variance sum / signal",round(float(total/Y),6))


if __name__ == "__main__":
    parity()
    test(2)
    test(4)
