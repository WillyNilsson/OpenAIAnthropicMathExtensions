"""Small direct test of the sensor witness. No optimization or libraries needed."""
from collections import Counter

witness = [0,1,2,3,12,13,14,15,32,47,48,50,52,54,56,70,71,74,75,78,79]

def verify(s):
    if len(s)!=21 or sorted(set(s))!=s or s[0]!=0 or s[-1]!=79:
        raise ValueError("invalid positions")
    for failed in [None]+s[1:-1]:
        t=[x for x in s if x!=failed]
        pairs=Counter(y-x for y in t for x in t if y>x)
        if set(pairs)!=set(range(1,80)):
            raise ValueError(("missing lag after failure",failed))
        if failed is None and (pairs[79]!=1 or min(pairs[d] for d in range(1,79))<2):
            raise ValueError("healthy redundancy condition failed")
    print("PASS. Healthy multiplicities and 19 x 79 post-failure checks.")

if __name__=="__main__":
    verify(witness)
