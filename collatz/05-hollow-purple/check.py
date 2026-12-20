"""Recheck integer identities, first deadlines and finite pulse bounds. Python 3."""
import json
import sys
from pathlib import Path


def require(ok, *data):
    if not ok:
        raise AssertionError(data)


def run(n):
    # At time t, u=2^t and d=3^a.  past=b/d, including index zero.
    x, u, d, b, a, t, raw = n, 1, 1, 0, 0, 0, n
    D = N = 1
    drop = cross = gate = hit = None
    early = 0
    fifth = None
    pre_drop = 0
    last_large = None
    # For t >= 1 the past is at least 1.  A pulse multiplies it by > 6/5.
    k = 0
    left, right = 8, 5*(4*n+1)
    while left < right:
        left *= 6
        right *= 5
        k += 1
    count = 0
    done = None
    while t <= 10000:
        require(x == raw and (4*x+1)*u == (4*n+1)*d + b, n,t)
        if hit is None and x == 1:
            hit = (t,t+a)
        if drop is None and x < n:
            drop = t
        if cross is None and d < u:
            cross = t
        if n > 1 and gate is None and D > N:
            gate = t
            require(D == u*(2*n+1)**(t-a) and N == d*(2*n+2)**(t-a), n,t)
            require(drop is not None and cross <= drop <= gate, n,t)
        if t and b < 5*u:
            count += 1
            if n > 1 and drop is None:
                pre_drop += 1
                require(pre_drop <= 4, n,t)
            if count == 5:
                fifth = t
                if n > 1:
                    require(drop is not None and drop <= t, n,drop,t)
            require(6**(count-1)*d <= b*5**(count-1), n,t)
            if x >= 3:
                early += 1
                last_large = [t,x]
                require(8*b < 5*(4*n+1)*d and count < k+1, n,t)
            if done is None and count == k+1:
                done = t
                require(x <= 2, n,t)
        if hit is not None and done is not None and (gate is not None or n == 1):
            return dict(n=n,first_cross=cross,fifth=fifth,pre_drop=pre_drop,first_drop=drop,first_gate=gate,
                        first_one=hit[0],ordinary_steps=hit[1],early_large=early,
                        last_large_pulse=last_large,required=k+1,certificate=done)
        odd = x % 2
        b = (b+u)*(3 if odd else 1)
        u *= 2
        if odd:
            d *= 3
            a += 1
            N *= 3
            D *= 2
        else:
            N *= 2*n+2
            D *= 2*(2*n+1)
        x = (3*x+1)//2 if odd else x//2
        for _ in range(1+odd):
            raw = raw//2 if raw%2 == 0 else 3*raw+1
        t += 1
    raise AssertionError(("search ceiling reached", n))


def opening_check():
    from fractions import Fraction as Q
    from itertools import product
    classes = {}
    for word in product([0,1], repeat=8):
        u, s, c = Q(1), Q(0), 0
        for bit in word:
            s += u
            u *= Q(2,3) if bit else 2
            if s < 5*u:
                if u > Q(101,100):
                    break
                c += 1
                require(c <= 4,word)
        else:
            require(s+u >= Q(57,20) and (s+u)*Q(4,3)**(4-c) >= Q(101,20), word)
            classes[str(c)] = classes.get(str(c),0)+1
    x = 135
    u, s = Q(1), Q(0)
    path, signals = [x], []
    for i in range(1,8):
        s += u
        u *= Q(2,3) if x % 2 else 2
        x = (3*x+1)//2 if x % 2 else x//2
        path.append(x)
        if s < 5*u:
            signals.append(i)
    require(signals[:4] == [1,2,4,6] and min(path[:7])==135 and path[7]<135)
    return dict(capped_full_words=classes, seed_135=path, signals=signals)


def validate():
    best = {}
    delayed = []
    later = earlier = different = 0
    cases = []
    for n in range(1,65537):
        r = run(n)
        if n in [1,2,3,7,27,31,135,703,6171,65535,65536]:
            cases.append(r)
        if n > 1:
            later += r['first_gate'] > r['first_drop']
            if r['first_gate'] > r['first_drop']:
                delayed.append(n)
            earlier += r['first_gate'] < r['first_one']
            different += r['first_cross'] != r['first_drop']
        for key in ('early_large','first_gate','first_one','ordinary_steps','certificate'):
            if r[key] is not None and (key not in best or r[key]>best[key][key]):
                best[key] = r
    return dict(openings=opening_check(),delayed=delayed,starts=65536,gate_later_than_drop=later,gate_before_one=earlier,
                crossing_and_drop_differ=different,records=best,examples=cases)


if __name__ == "__main__":
    file = Path(__file__).with_name("checks.json")
    result = validate()
    if sys.argv[1:] == ["--write"]:
        file.write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    require(json.loads(file.read_text(encoding="utf8")) == result, "saved data differ")
    print({k:v for k,v in result.items() if isinstance(v,int)})
    print(result['records']['early_large'])
    print(result['examples'][4])

