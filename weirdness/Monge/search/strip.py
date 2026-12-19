from math import isqrt,atan2
from functools import lru_cache
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def det(a,b):return a[0]*b[1]-a[1]*b[0]
@lru_cache(None)
def disk(r):
 p=set()
 for x in range(-r,r+1):
  y=isqrt(r*r-x*x)
  if y*y+x*x==r*r:
   p.update(((x,y),(x,-y)))
 p=sorted(p,key=lambda t:atan2(*t))
 return [(a,sub(p[i-1],a),sub(p[(i+1)%len(p)],a)) for i,a in enumerate(p)]
def hit(r,s,t):
 lines=[]
 for a,b,c in disk(r):
  for x,y,z in disk(s):
   v=sub(add(t,x),a)
   k=det(v,b)
   if k*det(v,c)>0 and k*det(v,y)>0 and k*det(v,z)>0:
    lines.append((a,v))
 if len(lines)!=2:return
 (a,v),(b,w)=lines
 den=det(v,w)
 if not den:return
 n=det(sub(b,a),w)
 if n*v[0]%den or n*v[1]%den:return
 if not n or n==den or b==a or add(a,v)==add(b,w):return
 return add(a,(n*v[0]//den,n*v[1]//den))
def seek(a,b,c,L):
 def table(i,j):
  return {(x,y):h for x in range(-L,L+1) for y in range(-L,L+1) if x*x+y*y>(i+j)**2 and (h:=hit(i,j,(x,y)))}
 ab=table(a,b);ac=table(a,c);bc=table(b,c)
 print(a,b,c,len(ab),len(ac),len(bc),flush=True)
 def answers():
  for B,p in ab.items():
   if not B[0]>=B[1]>=0:continue
   for C,q in ac.items():
    D=sub(C,B)
    if D not in bc or not det(B,C):continue
    s=add(B,bc[D])
    area=abs(det(sub(p,s),sub(q,s)))
    if not area:continue
    if not any(all(abs(sub(pt,C)[j])<=c-r for pt,r in [((0,0),a),(B,b),(p,0),(q,0),(s,0)]) for j in [0,1]):continue
    if len({(0,0),B,C,p,q,s})!=6:continue
    yield (max(abs(x) for t in (B,C,D,p,q,s) for x in t),-area,B,C,p,q,s)
 print(min(answers(),default=None),flush=True)
seek(1,5,25,125)
seek(1,10,100,205)
