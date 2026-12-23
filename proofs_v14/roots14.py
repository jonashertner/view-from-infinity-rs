"""Simultaneous valuations of the two sides of a common factor."""
from functools import cache
from math import gcd
from itertools import product
from flags import P,K,A,N,SCORES
from lin13 import F,G,B,C,D,residual
from nonic import pivots,clean_eq
from gcd13 import polar
from nine import reduce_row
from quadratic import deriv
from pair14 import cutoff

M=840
# denominator, site, Res(J,G), Res(H,H'), Res(J,J'), Res(H,J), align H, align J
DUAL=(
(55,219,5,0,1,0,0,0),
(235,933,25,0,2,19,0,0),
(18,67,1,7,2,0,0,0),
(20,85,2,3,1,0,1,0),
(4,16,0,1,1,0,0,0),
(6,27,0,1,1,0,0,3))

def local(remove=False):
    S=residual(2)
    for h in (B,C,D):
        S.pop(h)
    if remove:S.pop(G)
    pv=pivots(S,8,[])
    ex=clean_eq(S,[])
    def row(q):
        return polar(S,pv,ex,((q,0,1),))[2]
    if remove:return row(F)
    out=[]
    for s in range(9):
        def value(i,a):
            v={(a,i,*F):1}
            if 0<=i-1<=S[G]:v[(a,i-1,*G)]=1
            return reduce_row(v,pv[s])
        out.append(tuple(next(a for a in range(s+1) if a==s or value(i,a)) for i in range(9)))
    return row(F),row(G),out

@cache
def profiles(n,h=M):
    if n==0:return ((),)
    out=[]
    for d in range(1,n+1):
        assert M%d==0
        for i in range(d+1):
            if gcd(i,d)!=1 or i*M>d*h:continue
            a=M*i//d
            for rest in profiles(n-d,a):out.append((a,)*d+rest)
    return tuple(out)

def divceil(t):return (t+M-1)//M

def disc(u):
    return divceil(sum(2*i*z for i,z in enumerate(u)))

@cache
def weight(v,t):
    return min(a*M+i*t for i,a in enumerate(v))

def prove(a,rows):
    f,g,t=rows
    m=8-a
    den,*d=DUAL[a]
    assert den>0 and min(d)>=0
    weights={M*j//i for i in range(1,9) for j in range(i+1)}
    count=0
    for u,v in product(profiles(a),profiles(m)):
        limits={h:sum(min(h,x) for x in u+v) for h in weights}
        w=divceil(sum(min(i,j)for i in u for j in v))
        for s in range(9):
            if any(z<weight(f[s],h) for h,z in limits.items()):continue
            def value(x):
                q=weight(g[s],x)
                return q if x==M else max(q,weight(t[s],x)-x)
            r=divceil(sum(value(x)for x in v))
            col=1,r,disc(u),disc(v),w,int(bool(u) and all(u)),int(all(v))
            assert den*s<=sum(b*c for b,c in zip(d,col)),(a,s,u,v,col)
            count+=1
    return count

def bound(a,k,agreement):
    m=8-a
    den,*d=DUAL[a]
    def D(j):return j*(j-1)*k+5*max(2*j-1,0)
    alignment=k+5+N-agreement
    budgets=N,7*m*k+5*(m+5),D(a),D(m),a*m*k+40,alignment,alignment
    return 40+sum(u*v for u,v in zip(d,budgets))//den

def main():
    assert P>8 and all(10*k+10<P for k in (131272,K))
    rows=local()
    for v in rows:print(' '.join(''.join(map(str,w)) for w in v))
    for a in range(6):
        n=prove(a,rows)
        print('gcd degree states worst upper',a,n,bound(a,K,A))
    # G identically zero
    ds=[deriv(v) for v in local(True)]
    print('G zero derivative orders',ds)
    from gcd13 import cap
    v=cap(56*K+75,ds)
    print('G zero upper',v)
    for agreement in SCORES:
        upper=max([v]+[bound(a,K,agreement)for a in range(6)])
        print(agreement,upper,cutoff(K,agreement)-upper)
        assert upper<=cutoff(K,agreement)
    print('ROOTS14_EXACT_OK')

if __name__=='__main__':main()
