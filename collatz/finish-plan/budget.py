"""Independent small checks of the fixed-budget count. Standard library only."""
from itertools import combinations
from math import comb
from fractions import Fraction

def check(ok):
    if not ok:
        raise ArithmeticError('budget count mismatch')

def undo(z, K, cuts):
    y = z
    prev = 0
    for cut in cuts:
        y, rem = divmod((y << (cut-prev))-1, 3)
        if rem or y%3 == 0:
            return None
        prev = cut
    return y << (K-prev)

def replay(x, K):
    m = 0
    for _ in range(K):
        m += x%2
        x = (3*x+1)//2 if x%2 else x//2
    return x,m

def union(points, width):
    a = sorted(points)
    return width + sum(min(width,y-x) for x,y in zip(a,a[1:])) if a else 0

def test():
    words = hits = 0
    for K in range(1,11):
        for m in range(K+1):
            mod = 3**(m+1)
            groups = {}
            count = 0
            for cuts in combinations(range(1,K+1),m):
                words += 1
                legal = 0
                for z in range(1,mod):
                    if z%3 == 0:
                        continue
                    x = undo(z,K,cuts)
                    if x is None:
                        continue
                    check(replay(x,K)==(z,m))
                    check(undo(z+mod,K,cuts)==x+3*2**K)
                    groups.setdefault(z,[]).append(x)
                    legal += 1
                check(legal==2)
                count += legal
            check(count==2*comb(K,m))
            hits += count
            for width in (1,4,17):
                actual = Fraction(sum(union(g,width) for g in groups.values()),2*3**m)*Fraction(3**m,2**K)
                check(actual<=Fraction(width*comb(K,m),2**K))
    print(words,'words and',hits,'legal representative paths passed')
    for K in (16,64,256,1024,4096):
        print('K',K,'central mean length cap per unit width, rounded up to millionths',
              (10**6*comb(K,K//2)+(1<<K)-1)//(1<<K))

if __name__=='__main__':
    test()
