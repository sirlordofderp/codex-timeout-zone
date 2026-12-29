"""Exact controls for the initial-climb extension. No search over starting numbers."""
from fractions import Fraction as F


def require(ok, info):
    if not ok:
        raise ValueError(info)


def path(b, suffix):
    word = "O"*b+suffix
    E = suffix.count("E")
    require(b>=20*(E+1),word)
    # Impose the parity word by 2-adic lifting and 3^27 | n independently.
    A,C,res = 1,0,0
    for j,letter in enumerate(word):
        if ((A*res+C)>>j)%2 != int(letter=="O"):
            res += 2**j
        if letter=="O":
            A,C = 3*A,3*C+2**j
        if j+1>=b:
            require(abs(F(C,A)-1)<=2**E*F(2,3)**b,(word,j))
    modulus = 1<<len(word)
    n = 3**27*((res*pow(3**27,-1,modulus))%modulus)
    states = [n]
    for i,letter in enumerate(word):
        x = states[-1]
        require(x%2==int(letter=="O"),(word,i))
        states.append((3*x+1)//2 if x%2 else x//2)
    require(states[-1]*modulus==A*n+C,"affine mismatch")
    return states


def inverse_check(states,depth):
    # Exact unpruned union of all integer parents at each depth.
    layer = set(states)
    n = states[0]
    require(min(layer)==n,"forward drop")
    for j in range(1,depth+1):
        layer = {2*x for x in layer}|{(2*x-1)//3 for x in layer if x%3==2}
        if min(layer)<n:
            return j
    return None


def main():
    for suffix in ("EOEOEO","EOOOOEOOOOOOOEO","EO"*4):
        b = 20*(suffix.count("E")+1)
        states = path(b,suffix)
        require(inverse_check(states,12) is None, suffix)
        print(b,suffix,"resists depth 12",states[0])
    # The neighboring-start obstruction. One fewer step on a smaller start.
    for b in (60,81,120):
        states = path(b,"EE")
        n = states[0]
        y = (n-1)//2
        require(0<y<n and 2*y-n==-1,"offset")
        for letter in "O"*(b-1)+"EO":
            require(y%2==int(letter=="O"),"alternate parity")
            y = (3*y+1)//2 if y%2 else y//2
        require(y==states[-1],"missed meeting")
    print("Three adjacent-halving controls meet via (n-1)/2")
    # The alternate with two fewer initial odd steps has the same final
    # state, although the original takes exactly one halving after its climb.
    for b in (140,141,144,160):
        states = path(b,"EOEEEEEO")
        n = states[0]
        q = (n+1)>>b
        k,t = divmod(3**(b-2)*q,256)
        require(t==147 and states[-1]==81*k+47,"forward endpoint")
        y = (n-3)//4
        require(0<y<n and 4*y+3==n,"shorter alternative")
        for letter in "O"*(b-2)+"EOEOOOEE":
            require(y%2==int(letter=="O"),"alternate parity")
            y = (3*y+1)//2 if y%2 else y//2
        require(y==states[-1],"missed single-halving meeting")
    print("Four single-halving controls meet via (n-3)/4")


if __name__=="__main__":
    main()
