"""Finite integer checks of sign.md. No variable-length proof is verified."""
import json

def check(ok):
    if not ok:
        raise ArithmeticError("failed finite identity")

def verify():
    events = pairs = divs = products = 0
    for B in range(2, 10):
        C = B**(2*B)
        for d in range(1,10):
            D = 2*B*d
            Q = B**D
            t = next(i for i in range(1, D) if B**i>D+1)
            def H(e):
                m,rem=divmod((B**e-D-1)*Q, Q-1)
                check(rem>0)
                # Compare R at m and its reverse at m+1, dividing each
                # homogeneous expression by B**(w+1) before evaluation.
                for w,sgn in [(m,1),(m+1,-1)]:
                    x,y,z = w+D+e+1,w+D+e,w+D+1
                    check(sgn*(x*B**(x-w-1) - y*B**(y-w) - z*B**(z-w-1)+w)>0)
                return m+D+1
            check(H(D)==C**d)
            for e in range(D,3*D):
                h=H(e)
                check(h==sum(B**u for u in range(e,-1,-D))-(e%D<t))
                check(H(e+1)-B*h==(B if e%D==t-1 else B-1 if e%D<t-1 else 0))
                pairs+=2
                events+=1
            for n in range(50):
                e=2*B*(n+d)+t-1
                check((H(e+1)-B*H(e)==B)==(n%d==0))
                divs+=1
        for x in range(25):
            for y in range(25):
                a=x+y+1
                M=C**a
                T=x*M
                z=x*y
                check(M>x+1 and M>z+y)
                check(T<M*M-M and T%M==0 and (T-x)%(M-1)==0)
                check(z<M-y and (T-z)%(M-y)==0)
                for k in [x-1,x+1,M-1,M-1+x]:
                    U=k*M
                    check(not (0<=U<M*M-M and U>=x and (U-x)%(M-1)==0))
                for v in [z-1,z+1,z+M-y]:
                    check(not (0<=v<M-y and T>=v and (T-v)%(M-y)==0))
                products+=1
    return dict(boundary_pairs=pairs,event_tests=events,divisibility_tests=divs,product_tests=products)

if __name__=="__main__":
    print(json.dumps(verify(),sort_keys=True))
