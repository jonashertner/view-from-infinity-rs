"""Degree tests on individual curves and coupled cuts."""
from math import factorial
from flags import N,K,P,LIMIT,SCORES
from families import proper
import flow,cone13
from prices import zero

def general(b,k,a,linear=False):
    n=b-1
    D=1+n*((k-2) if linear else (2*k-5))
    H=b*D*(D+n)
    base=zero(b,k,a)+b*D*(12*D+3*n)
    assert base<=proper(b,k,a)
    d=(LIMIT-base)//H-n
    price=base+H*(d+n)
    assert 0<d<P and price<=LIMIT<price+H
    return d,H,price

def narrow(b,k,a,r):
    H=cone13.mass(b,r)*(k+1)*(k+2)
    base=zero(b,k,a)+flow.smaller(b,k)
    d=(LIMIT-base)//H-1
    price=base+int(H*(d+1))
    assert 0<d<P and price<=LIMIT<base+int(H*(d+2))
    assert zero(b,k,a)+flow.family(b,k)<LIMIT
    return d,H,price

def coupled(b,k,a,unstable):
    n=b-1
    D=1+2*n*k
    base=proper(b,k,a)
    def cost(d):
        u=d+2*n
        if not unstable:u=max(u,D)
        return base+b*d*(d+n)*u
    l,h=0,1<<24
    while h-l>1:
        j=(l+h)//2
        if cost(j)<=LIMIT:l=j
        else:h=j
    assert cost(l)<=LIMIT<cost(l+1)
    assert N*D<a*P
    return l,cost(l)

def controls():
    for q in (2,3,7,102,4535):
        for t in (0,1,2,7,13,P-5):
            z=pow(t,q,P)
            assert (-q*pow(t,q-1,P)*z)%P==(-q*pow(t,2*q-1,P))%P
    for q in (2,3,8):
        for t in (1,17,P-1):
            x=pow(t,q,P)
            for i in (1,2):
                y=pow(t,q+i,P)
                assert pow(y,q,P)==pow(x,q+i,P)
                assert q*pow(y,q-1,P)%P
    for u in range(1,10):
        for v in range(1,10):
            j=u*v
            assert j<P and factorial(j)%P
            assert all(i>=u or j-i>=v for i in range(j+1))
    print('Curve projection, power and length controls OK')
    for n in range(9,30):
        for y in (0,1,2,P-5):
            for z in (0,1,4,23):
                for e,w,u in ((1,1,0),(7,19,37),(3,0,5)):
                    c=1+z**3
                    r=y**n*w-z*z*c
                    s=n*y**(n-1)*z*w-(4+10*z**3)*z*e+4*y**n*u
                    h=n*y**(n-1)*w*w-(4+10*z**3)*e*w+4*z*c*u
                    assert (y**n*h-z*c*s-(n*y**(n-1)*w-(4+10*z**3)*e)*r)%P==0
                    if y==z==0:
                        assert r==s==0 and h==-4*e*w
        for j in range(13):
            for i in range(j+1):
                assert j-i+i*(n+1)+(j-i)*n==j+j*n
    print('Saturation and denominator degrees OK')

def check():
    controls()
    for a in SCORES:
        print('Agreement and component criteria at maximum height',a)
        for b in range(10,31):
            d,H,price=general(b,K,a)
            n=b-1
            assert b*K<P and b*(1+2*n*K)<P
            print('b local_degree total_curve_degree price slack, two proper cuts without and with nonstability',b,d,H,price,LIMIT-price,*coupled(b,K,a,False),*coupled(b,K,a,True))
            print('linear W degree H price',*general(b,K,a,True))
            for r in (4,5):
                q,h,m=narrow(b,K,a,r)
                assert 2<=r-2<=n
                print('b r cone_cutoff cone_mass price slack',b,r,q,h,m,LIMIT-m)
    print('CURVE13_OK')

if __name__=='__main__':check()
