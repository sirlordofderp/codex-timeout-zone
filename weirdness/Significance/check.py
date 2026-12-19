"""Trevor Ponto's Won model. Independent finite controls by Codex. Python 3."""
from itertools import product
from operator import add, mul
from fractions import Fraction as F

def op(f,p,q):
    a,b=p
    c,d=q
    return f(a,c), (b or d) if f==add else ((a>0 and d) or (c>0 and b) or (b and d))

def evaluate(e,inputs,pairs):
    if isinstance(e,str): return inputs[e]
    if isinstance(e,int): return (e,False) if pairs else e
    f,l,r=e
    a,b=[evaluate(t,inputs,pairs) for t in (l,r)]
    return op(f,a,b) if pairs else f(a,b)

def check():
    grid=list(product(range(3),repeat=2))
    leaves=['x','y',0,1,2]
    def extend(ts):
        return leaves+list(product((add,mul),ts,ts))
    expr=extend(extend(leaves))
    values=[[evaluate(e,dict(x=x,y=y),False) for x,y in grid] for e in expr]
    passed=0
    misses=0
    for mask in range(1,1<<len(grid)):
        ids=[i for i in range(len(grid)) if mask>>i&1]
        points=[grid[i] for i in ids]
        a,b=map(min,zip(*points))
        env=dict(x=(a,False),y=(b,False))
        wrong=0
        for e,v in zip(expr,values):
            actual=min(v[i] for i in ids),False
            wrong+=evaluate(e,env,True)!=actual
        assert (wrong==0)==((a,b) in points)
        passed+=wrong==0
        misses+=wrong
    print(len(expr),'expressions x 511 sets =',511*len(expr),'evaluations')
    print(passed,'sets exact throughout,',511-passed,'fail as predicted,',misses,'individual mismatches')
    # Independent finite supports for a limiting model. Mark an open
    # endpoint by omitting its exact value, keeping arbitrarily close samples.
    states=list(product([F(0),F(1,7),F(1),F(5,2)],[False,True]))
    for k in (1,10,100):
        for p,q,f in product(states,states,(add,mul)):
            r,b=op(f,p,q)
            samples=[[v+F(i,10**k) for i in range(int(flag),4)] for v,flag in (p,q)]
            vals=[f(x,y) for x,y in product(*samples)]
            assert min(vals)>=r and (r not in vals)==b
    print('384 endpoint sample checks passed. Finite samples do not prove convergence.')
if __name__=='__main__':
    check()
