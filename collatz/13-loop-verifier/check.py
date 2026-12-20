"""Independent integer check of the ratio bound given a completed range."""
from pathlib import Path
from fractions import Fraction
import json
import sys


def check(row):
    n = row["through"]
    if not (3 < n < 2**64 and n+1 == row["completed_blocks"]*2**28):
        raise ValueError("range")
    l,r = (Fraction(row[k]) for k in ("lower_ratio","upper_ratio"))
    a,b = l.numerator,l.denominator
    c,d = r.numerator,r.denominator
    if not (1<l<r<2 and b*c-a*d==1 and b+d==row["minimum_odd_inputs"]):
        raise ValueError("neighbor identity")
    if 2**a >= 3**b:
        raise ValueError("lower endpoint")
    # log(t) >= 1-1/t at t=2**c/3**d.
    if 3*(n-2)*(2**c-3**d) <= d*2**c:
        raise ValueError("upper endpoint needs a tighter test")
    print("Given descent through",n,"a primitive nontrivial cycle needs at least",b+d,"odd inputs.")


if __name__=="__main__":
    file = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("checkpoint.json")
    check(json.loads(file.read_text(encoding="utf8")))
