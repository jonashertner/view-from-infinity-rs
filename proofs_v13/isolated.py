"""Differential cuts for an isolated list in a proper jet section."""
from fractions import Fraction as F
from math import factorial
from flags import P, K, A, N, SCORES, LIMIT
from families import proper

def transversal(b,k,a,d):
    n=b-1
    u=1+2*n*k
    return F(b*d*(d+n)*N*u,a)

def stable(b,k,d):
    n=b-1
    u=1+2*n*k
    return b*d*u*(u+n)

def both(b,k,a,d,stable_degree):
    assert 0<=stable_degree<=b*d
    n=b-1
    u=1+2*n*k
    return int(F((b*d-stable_degree)*(d+n)*N*u,a)+stable_degree*u*(u+n))

def maximum(b,k,a,mode):
    budget=LIMIT-proper(b,k,a)
    lo,hi=0,1<<24
    def test(d):
        return int(max(transversal(b,k,a,d),stable(b,k,d) if mode else 0))<=budget and b*d<P
    assert test(lo) and not test(hi)
    while hi-lo>1:
        m=(hi+lo)//2
        if test(m):
            lo=m
        else:
            hi=m
    return lo

def isolate(b,k,a,d,allow_stable):
    return proper(b,k,a)+int(max(transversal(b,k,a,d),stable(b,k,d) if allow_stable else 0))

def checks():
    # Leibniz control for powers in a differential local ring.
    for m in range(1,61):
        A0=[0]*m+[1,7,22]
        pw=[0]*m+[2,14,44]
        for j in range(m):
            assert not A0[0] and not pw[0]
            A0=[(i+1)*v%P for i,v in enumerate(A0[1:])]
            pw=[(i+1)*v%P for i,v in enumerate(pw[1:])]
        assert A0[0]==factorial(m)%P
        assert pw[0]==2*A0[0]%P
    # R=W-Z^2, Q=E^m, delta E=3 Z^2. At the m-th step only
    # differentiating every E factor once survives modulo E.
    for m in (1,2,3,6,10):
        row={(0,m):1}
        for j in range(m):
            assert min(e for z,e in row if row[z,e])==m-j
            nxt={}
            for (z,e),v in row.items():
                for q,c in (((z-1,e+1),2*z),((z+2,e-1),3*e)):
                    if c:nxt[q]=(nxt.get(q,0)+v*c)%P
            row=nxt
        assert {(z,v)for (z,e),v in row.items()if not e and v}=={(2*m,pow(3,m,P)*factorial(m)%P)}
    for b in range(5,31):
        n=b-1
        u=1+2*n*K
        assert b*K<P and N*u<A*P and b*u<P
        for m in (1,2,19,P-1):
            assert u+m*n<=m*(u+n)
        for d in (1,200,1500,30000):
            assert b*d<P
            assert both(b,K,A,d,0)==int(transversal(b,K,A,d))
            assert both(b,K,A,d,b*d)==stable(b,K,d)
            for e in (1,b*d//2,b*d-1):
                assert both(b,K,A,d,e)<=max(int(transversal(b,K,A,d)),stable(b,K,d))
    print('Local length, Leibniz and two surface charges OK')
    for a in SCORES:
        print('A b, unrestricted and transverse degree limits, prices and next failures')
        for b in range(5,31):
            vals=[]
            for mode in (True,False):
                d=maximum(b,K,a,mode)
                val=isolate(b,K,a,d,mode)
                nxt=isolate(b,K,a,d+1,mode)
                assert b*(d+1)<P and val<=LIMIT<nxt
                vals.extend((d,val,nxt))
            print(a,b,*vals)
    print('ISOLATED_SECTION_OK')
if __name__=='__main__':checks()
