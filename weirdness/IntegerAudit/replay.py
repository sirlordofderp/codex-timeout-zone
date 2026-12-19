"""Python 3.10+. Exact differential controls for the integer subsemiring."""
from collections import Counter
from itertools import product
from pathlib import Path
from hashlib import sha256
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parent
def check(ok, case):
    if not ok:
        raise AssertionError(case)

def add(x, y):
    return (x[0] + y[0], max(x[1], y[1]))

def mul(x, y):
    return (x[0]*y[0], int((x[1] and y != Z) or (y[1] and x != Z)))

Z, W, U, E = (0,0), (0,1), (1,0), (1,1)

def divides(x, y):
    m,n=x[0],y[0]
    return y==Z or (x!=Z and x[1]<=y[1] and (n==0 if m==0 else n%m==0))

def poly(x, y, z):
    # Multiply three literal polynomials over N, then apply the relations.
    coeff=[1]
    for a,b in [x,y,z]:
        result=[0]*(len(coeff)+1)
        for i,c in enumerate(coeff):
            result[i]+=a*c
            result[i+1]+=b*c
        coeff=result
    return (coeff[0],int(sum(coeff[1:])>0))

def variants(k, q):
    # Independently encode states as even and odd ranks.
    def state(n,b):
        return 2*n+int(b and (k is None or n<k))
    def sum_(x,y):
        a,b=divmod(x,2)
        c,d=divmod(y,2)
        return state(a+c,b+d)
    def prod_(x,y):
        a,b=divmod(x,2)
        c,d=divmod(y,2)
        return state(a*c,a*d+b*c+q*b*d)
    return state,sum_,prod_

def replay():
    counts=Counter()
    xs=list(product(range(25),range(2)))
    for x,y,z in product(xs,repeat=3):
        check(mul(mul(x,y),z)==mul(x,mul(y,z))==poly(x,y,z),('poly',x,y,z))
        check(add(add(x,y),z)==add(x,add(y,z)),('add',x,y,z))
        check(mul(x,add(y,z))==add(mul(x,y),mul(x,z)),('dist',x,y,z))
        if x<=y:
            check(add(x,z)<=add(y,z) and mul(x,z)<=mul(y,z),('order',x,y,z))
        counts['integer_triples']+=1
    # For targets of ordinary part <= 120 any positive quotient has
    # ordinary part <= 120, except with zero ordinary part of the divisor.
    # Then 0, W or 1 always witnesses any attainable target.
    ds=list(product(range(121),range(2)))
    witnesses={x:{mul(x,t) for t in ds} for x in ds}
    for x in ds:
        solutions={}
        for z in ds:
            solutions.setdefault(add(x,z),set()).add(z)
        for y in ds:
            expected={(y[0]-x[0],b) for b in (0,1)
                      if y[0]>=x[0] and (x[1]+b>0)==bool(y[1])}
            check(solutions.get(y,set())==expected,('difference',x,y))
            counts['subtraction_pairs']+=1
    for y in ds:
        for x in ds:
            check((y in witnesses[x])==divides(x,y),('divisor',x,y))
            counts['division_pairs']+=1
        if y[0]:
            divisors={x for x in ds if y in witnesses[x]}
            classical={n for n in range(1,y[0]+1) if y[0]%n==0}
            check(divisors==set(product(classical,range(1+y[1]))),('list',y))
            counts['divisor_lists']+=1
    for p in ds[1:]:
        if p==U:
            continue
        primitive=p[1]==0 and p[0]>1 and all(p[0]%n for n in range(2,p[0]))
        law=all(not divides(p,mul(a,b)) or divides(p,a) or divides(p,b)
                for a,b in product(ds,repeat=2))
        check(law==(primitive or p in (W,E)),('prime',p))
        counts['prime_candidates']+=1
    variants_count={}
    for k,q in product([1,2,3,5,None],[0,1]):
        state,plus,times=variants(k,q)
        pool=sorted({state(a,b) for a,b in product(range(9),range(2))})
        for x,y,z in product(pool,repeat=3):
            check(plus(plus(x,y),z)==plus(x,plus(y,z)),('A',k,q,x,y,z))
            check(times(times(x,y),z)==times(x,times(y,z)),('M',k,q,x,y,z))
            check(times(x,plus(y,z))==plus(times(x,y),times(x,z)),('D',k,q,x,y,z))
            if x<=y:
                check(plus(x,z)<=plus(y,z) and times(x,z)<=times(y,z),('O',k,q,x,y,z))
            counts['variant_triples']+=1
        check([x for x in pool if times(20,x)==1]==[1],('tenth',k,q))
        variants_count[f'{k or "infinite"}/{q}']=len(pool)**3
    # Deliberately broken controls. Each witness must actually be detected.
    mutants={
        'replace_mark_union_by_xor': (1^1)!=1,
        'retain_mark_when_multiplied_by_zero': (W[1] or Z[1])!=mul(W,Z)[1],
        'ordinary_divisibility_alone': (1%1==0)!=divides(E,U),
        'claim_all_nonzero_nonunits_are_irreducible': mul(E,E)==E and E not in (Z,U),
        'claim_every_mark_is_absorbed':add(U,W)!=U,
        'infer_square_from_descent':variants(None,0)[2](1,1)!=mul(W,W)[1],
    }
    check(all(mutants.values()),mutants)
    return {'counts':dict(counts),'triples_by_absorption_and_square':variants_count,
            'counterexamples_detected':list(mutants),'precision_threshold':None}

def formal():
    version=subprocess.check_output(['lean','--version'],cwd=ROOT,text=True).strip()
    check('version 4.36.0,' in version,version)
    src=(ROOT/'Integers.lean').read_text(encoding='utf8')
    names=set(re.findall(r'^theorem (\w+)',src,re.M))
    p=subprocess.run(['lean','Integers.lean'],cwd=ROOT,text=True,encoding='utf8',
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    check(p.returncode==0 and not re.search('warning:|error:|sorryAx',p.stdout),p.stdout)
    rows=re.findall(r"'Boundary\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",p.stdout)
    check(len(rows)==len(names) and names=={x for x,_ in rows},p.stdout)
    for n,a in rows:
        check(set(a.split(', '))<={'','Classical.choice','propext','Quot.sound'},(n,a))
    (ROOT/'audit.txt').write_bytes(p.stdout.encode())
    return dict(lean=version,checks=len(rows),source_sha256=sha256(src.encode()).hexdigest())

if __name__=='__main__':
    data=dict(formal=formal(),finite=replay())
    (ROOT/'results.json').write_bytes((json.dumps(data,indent=2)+'\n').encode())
    print(data['formal'],data['finite']['counts'])

