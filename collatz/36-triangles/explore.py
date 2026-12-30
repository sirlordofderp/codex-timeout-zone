"""Optional floating point weight search. Only verify.py certifies the result."""
from fractions import Fraction as F
def lp(n,bs):
    cols=[(b,j) for b in bs for j in range(n)]
    def intervals(b,j):
        yield F(j,n),F(j+1,n),1
        yield F(j+n,n*b),F(j+n+1,n*b),b
        yield F(j,n*(b+1)),F(j+1,n*(b+1)),b+1
    spans=[list(intervals(*c)) for c in cols]
    pts=sorted({x for spans0 in spans for x,y,v in spans0})
    R=[[(float(sum(v for x,y,v in s if x<=p<y))) for s in spans]+[1.] for p in pts]
    z=[-1.]*len(cols)+[0.]
    ids=list(range(len(cols)))
    basis=list(range(len(cols),len(cols)+len(R)))
    for it in range(10000):
        j=min(range(len(cols)),key=lambda j:z[j])
        if z[j]>-1e-8:break
        i=min((i for i,r in enumerate(R) if r[j]>1e-9),key=lambda i:R[i][-1]/R[i][j])
        ids[j],basis[i]=basis[i],ids[j]
        r=R[i]
        a=r[j];r[j]=1.
        R[i]=piv=[x/a for x in r]
        for u in R+[z]:
            if u is piv or abs(u[j])<1e-12:continue
            a=u[j];u[j]=0.
            u[:]=[x-a*y for x,y in zip(u,piv)]
    return z[-1]/n,sorted((cols[i],str(F(r[-1]).limit_denominator(100000))) for i,r in zip(basis,R) if i<len(cols) and r[-1]>1e-7)

if __name__ == "__main__":
    value, solution = lp(48, [2,3,8])
    print("Candidate mass", value)
    for (b, j), weight in solution:
        print(b, j, weight)
