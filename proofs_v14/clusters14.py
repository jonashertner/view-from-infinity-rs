"""Simultaneous alignments of primitive factors in the linear decic case."""
from itertools import product
from flags import N,K,A,P,SCORES
from align13 import data,vals
from quadratic import deriv
from functools import cache

C32=((3,1),(2,2))
Q4=((2,2),(1,4))
Q3=((2,2),(1,3))
SQUARE=((4,2),)

def choices(n):
    return [(a,b) for b in range(n+1) for a in range(int(b>0),b+1)]

def disc(q,n):
    return deriv(tuple(max(q[0]-j,int(j<q[1])) for j in range(n+1)))

def states(pat):
    d=sum(n*r for n,r in pat)
    for s,v in enumerate(vals(d)):
        for e in range(min(v),s+1):
            for ab in product(*(choices(n) for n,r in pat)):
                if all(e*t+sum(min(a*t,b*z)*r for (a,b),(n,r) in zip(ab,pat))
                       >=min(t*w+i*z for i,w in enumerate(v))
                       for t in range(1,9) for z in range(t+1)):
                    yield s,e,ab

def profile(s):
    v=vals(8)[s]
    return tuple(max((min(t*h+z*(i-2*j) for i,h in enumerate(v))+2*t-1)//(2*t)
                     for t in range(1,9) for z in range(t+1)) for j in range(5))

def square_bound(k,a):
    # At most five omitted sites, including content and any lost top coefficient.
    r=12*k+14
    p=4*k+10
    return 40+max((36*N+3*r+5*p)//9,4*N+2*(3*k+8))

def bound(pat,k,a):
    if pat==C32:
        return (11*N+6*(k+5)+6*k+6*k+(k+N-a))//3
    if pat==Q4:
        return 2*N+2*5+6*(k+N-a)
    assert pat==SQUARE
    return square_bound(k,a)

@cache
def adaptive(k,a):
    n,d,fee,_=data(2050)
    q,B,x=617851978384,83436443437,13728206280
    assert 2*B>=90*n+3*x and 3*B>=180*n
    fee=max(data(2050-90*i)[2] for i in range(4))
    return n*(2050*a-270*k)-d*k-fee-N*q-B*(k+5)-x*2*k

def controls():
    from math import comb
    for n in range(1,5):
        for w in (0,1,37,P-1):
            poly=[comb(n,i)*pow(-w,n-i,P)%P for i in range(n+1)]
            assert (-poly[-2]*pow(n,-1,P))%P==w
            assert sum(z*pow(w,i,P) for i,z in enumerate(poly))%P==0
    # Valuations of two bivariate products, including a cancelled middle term.
    def mul(x,y):
        out={}
        for (i,j),a in x.items():
            for (r,l),b in y.items():
                p=i+r,j+l
                out[p]=(out.get(p,0)+a*b)%P
        return {p:z for p,z in out.items() if z}
    J={(3,0):7,(2,1):9,(1,2):1,(1,3):2,(0,4):1}
    H={(1,0):1,(0,1):1}
    for x,y in ((J,J),(H,{(1,0):1,(0,1):P-1})):
        product=mul(x,y)
        for t in range(1,9):
            for z in range(t+1):
                def wt(U):return min(t*i+z*j for i,j in U)
                assert wt(product)==wt(x)+wt(y)
    assert (1,1) not in product

def check():
    controls()
    for pat in (C32,Q4,Q3):
        count=0
        for s,e,(x,y) in states(pat):
            count+=1
            l=int(x[1]==pat[0][0])
            j=int(y[1]==pat[1][0])
            if pat==C32:
                assert 3*s<=11+6*e+3*disc(y,2)+disc(x,3)+l
            elif pat==Q4:
                assert s<=2+2*e+4*j+2*l
            else:
                assert data(2050-90*l-180*j)[3][s]<=617851978384+83436443437*e+13728206280*disc(x,2)
        print('Simultaneous factor test',pat,count)
    assert P>8
    for a in SCORES:
        print('Agreement, two order bounds, adaptive rank gap',a,bound(C32,K,a),bound(Q4,K,a),adaptive(K,a))
        assert max(bound(C32,K,a),bound(Q4,K,a))<=1869000
        assert adaptive(K,a)>0
    for s in range(9):
        v=profile(s)
        assert v[-1]==0 and all(0<=x-y<=1 for x,y in zip(v,v[1:]))
        assert 9*s<=36+3*deriv(v)+15*int(s>=7)
        if s>=7:assert v[3]>=1 and min(i+q for i,q in enumerate(v))>=3
        if s>=5:
            assert min(v[:3])>=1
            assert s<=4+2*min(i-1+v[i] for i in range(1,5))
        print('Quartic row',s,v,deriv(v))
    print('Quartic maximum',square_bound(K,A))
    print('CLUSTER14_OK')
if __name__=='__main__':check()
