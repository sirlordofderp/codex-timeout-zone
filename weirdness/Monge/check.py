"""Exact finite Monge experiments. Run python check.py (3.10+, no packages)."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
import json

if not __debug__:
    raise RuntimeError("Assertions required")

def minus(a,b):
    return (a[0]-b[0],a[1]-b[1])
def cross(a,b):
    return a[0]*b[1]-a[1]*b[0]
def sq(a):
    return a[0]**2+a[1]**2

def circle(center,r):
    points=set()
    for x in range(-r,r+1):
        y=isqrt(r*r-x*x)
        if x*x+y*y==r*r:
            for j in (y,-y):
                points.add((center[0]+x,center[1]+j))
    return sorted(points)

def tangents(A,B):
    # Distinct pairs of contacts. Every other sample must be strictly on one side.
    lines=[]
    for a,b in product(A,B):
        v=minus(b,a)
        sides=[cross(v,minus(p,a)) for p in A+B if p!=a and p!=b]
        if min(sides)>0 or max(sides)<0:
            lines.append((a,b))
    return lines

def intersect(lines):
    (a,b),(c,d)=lines
    v,w=minus(b,a),minus(d,c)
    k=F(cross(minus(c,a),w),cross(v,w))
    return tuple(a[i]+k*v[i] for i in (0,1))

def det(P):
    x,y,z=P
    return cross(minus(y,x),minus(z,x))

def smooth(centers,radii):
    return [tuple(F(radii[j]*centers[i][k]-radii[i]*centers[j][k],
                    radii[j]-radii[i]) for k in (0,1))
            for i,j in combinations(range(3),2)]

def experiment(n):
    R=n*n
    L=(79*R-75)//25
    H=F(L,n-1)
    centers=[(0,0),(R-n,0),(0,-L)]
    radii=[1,n,R]
    sets=[circle(p,r) for p,r in zip(centers,radii)]
    assert list(map(len,sets))==[4,12,20]
    assert 3*n < H < F(21*n,5)
    assert all(abs(x)+r<=R and y-r>=-L-R and y+r<=int(H)-1
               for (x,y),r in zip(centers,radii))
    hits=[]
    proof=[]
    for i,j in combinations(range(3),2):
        assert sq(minus(centers[i],centers[j]))>(radii[i]+radii[j])**2
        lines=tangents(sets[i],sets[j])
        assert len(lines)==2 and len(set(sum(lines,())))==4
        h=intersect(lines)
        assert abs(h[0])<=R and h[0].denominator==1
        assert h[1]==H or (h[1].denominator==1 and -L-R<=h[1]<int(H))
        for k in (i,j):
            assert sq(minus(centers[k],h))>radii[k]**2
        hits.append(h)
        proof.append({'pair':'ABC'[i]+'ABC'[j],'contacts':lines,'intersection':list(map(str,h))})
        if n==5:
            # Stronger check on every point of the two filled lattice disks.
            for a,b in lines:
                sides=set()
                for k in (i,j):
                    x,y=centers[k]
                    r=radii[k]
                    for u,v in product(range(-r,r+1),repeat=2):
                        if u*u+v*v<=r*r and (u+x,v+y) not in (a,b):
                            f=cross(minus(b,a),minus((x+u,y+v),a))
                            assert f
                            sides.add(f>0)
                assert len(sides)==1
    assert hits==[(-n,0),(0,3),(R,H)]
    value=det(hits)
    assert value==F(4*n**3,25*(n-1)) and value>0
    exact=smooth(centers,radii)
    assert det(exact)==0
    # Replacing the lattice circles by scaled copies of one diamond restores incidence.
    diamonds=[[(x+r,y),(x-r,y),(x,y+r),(x,y-r)] for (x,y),r in zip(centers,radii)]
    assert [intersect(tangents(diamonds[i],diamonds[j]))
            for i,j in combinations(range(3),2)]==exact
    return dict(n=n,grid_determinant=str(value),scaled_determinant=str(value/R),
                smooth_determinant='0',diamond_determinant='0',pairs=proof)

def run():
    records=[experiment(5*2**k) for k in range(7)]
    # Long-range algebra only. These cases skip enumerating the circles.
    for k in range(7,107):
        n=5*2**k
        R=n*n
        H=F(79*R-75,25*(n-1))
        assert det([(-n,0),(0,3),(R,H)])/R==F(4*n,25*(n-1))
    return records

if __name__=='__main__':
    print(json.dumps(run(),indent=2))

