"""Independent checks on long initial climbs, early crossings and one complete turn."""
import json


def require(ok):
    if not ok:
        raise ValueError("control failed")


def step(x):
    return x//2 if x%2==0 else (3*x+1)//2


def long_run(K):
    # Include every n divisible by 3^K with 2^K dividing n+1.
    require(K%2==1 and K>=5)
    q = 3**K
    M = 6**K
    n = q*(-pow(q,-1,2**K)%2**K)
    require(n>=q and n%9==0 and n%16==15 and (n+1)%2**K==0)
    x,u = n,M
    visited = ties = 0
    for i in range(K+1):
        require(x>=n and u>=M and x+1==3**i*((n+1)>>i))
        layer = [(x,u)]
        for j in range(1,K+1):
            nxt = []
            for z,v in layer:
                require(v%3==0)
                nxt.append((2*z,2*v))
                if z%3==2:
                    nxt.append(((2*z-1)//3,2*v//3))
            for y,w in nxt:
                # Every k >= 0. A smaller constant or slope fails the test.
                require(y>=n and w>=M)
                if y==n:
                    require(w==M and i==j)
                    ties += 1
            visited += len(nxt)
            layer = nxt
        if i<K:
            require(x%2==1 and u%2==0)
            x,u = step(x),3*u//2
    require(ties==K)
    return dict(depth=K,base=n,stride=M,inverse_nodes=visited,self_ties=ties)


def unsafe():
    n,y = 2068507,1452777
    word = "OEOOOOEOE"
    x,A = y,1
    for t,b in enumerate(word,1):
        require((b=="O")==(x%2==1))
        if x%2:
            A *= 3
        x = step(x)
        if t==2:
            require(A<2**t)
            z = x
    require(x==n and A>=2**len(word) and z<n)
    x,A = z,1
    for t in range(1,8):
        if x%2:
            A *= 3
        require(A>=2**t)
        x = step(x)
    require(x==n)
    return dict(target=n,original=y,restart=z,original_steps=9,new_steps=7)


def turns():
    # Exercise the transient and both cycle positions using real trajectories.
    counts = [0,0,0]
    for n in range(2,257):
        index = {}
        x = n
        while x not in index:
            require(len(index)<2000)
            index[x] = len(index)
            x = step(x)
        t,p = index[x],len(index)-index[x]
        require(p==2)
        for y in range(1,n):
            z = y
            for j in range(2000):
                if z in index:
                    i = index[z]
                    counts[0 if i<t else 1+i-t] += 1
                    break
                z = step(z)
            else:
                raise ValueError("no meeting")
    require(all(counts) and sum(counts)==256*255//2)
    return dict(transient=counts[0],first_cycle=counts[1],second_cycle=counts[2])


if __name__=="__main__":
    print(json.dumps(dict(climb=long_run(27),restart=unsafe(),turns=turns()),indent=2))
