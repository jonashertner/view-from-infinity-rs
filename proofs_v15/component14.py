"""Four-slot filtered components and low degree equations on a curve."""
from fractions import Fraction as F
from math import comb
from flags import K,A,P,N,SCORES,LIMIT
from prices import zero
from curve13 import general,narrow

def negative_integral(values):
    x,y,z=sorted(values)
    if x>=0:
        return F(0)
    if z<=0:
        return F(x+y+z,6)
    if y>=0:
        return F(x**3,6*(y-x)*(z-x))
    return F(x+y+z,6)-F(z**3,6*(z-x)*(z-y))

def mass(b,u=0,lam=0):
    n=b-1
    assert 0<=u<=b-2 and 0<=lam<=b-3
    def heights(z,e,w):
        y=n-z-e-w
        return y-lam*(z+w),y-F(u,4)*(2+e+2*w)
    def integrate(vertices):
        first=[]
        diff=[]
        for point in vertices:
            y,t=heights(*point)
            assert y>=0 and t>=0
            first.append(y)
            diff.append(t-y)
        return F(sum(first),6)+negative_integral(diff)
    j=integrate([(0,F(3,2),0),(1,1,0),(0,0,1)])
    z=integrate([(1,0,0),(1,1,0),(0,0,1)])
    return F(5*b,2)+15*j+6*z

def price(b,k,a,u=0,lam=0):
    n=b-1
    D=1+n*(k-2)
    proper=b*D*(12*D+3*n)+int(mass(b,u,lam)*(k+1)*(k+2)*(k+3))
    return zero(b,k,a)+max(27*b*D*D,proper)

def profile(b):
    best=b
    out=[]
    for u in range(b-1):
        for lam in range(min(b-2,best)):
            if price(b,K,A,u,lam)<=LIMIT:
                best=lam
                out.append((u,lam))
                break
    return out

def allowed(b,u,lam,shear,term):
    y,z,e,w=term
    B=sum(term)
    h=z+w
    c=e+2*w
    extra=int(shear and h>0)
    lift=max(u*int(z+e+w>0),4*extra)
    return (z+2*e+3*w<=5 and h<=1 and
            B+lam*h+extra<=b and 4*B+u*c+lift<=4*b)

def support(b,u,lam,shear):
    n=b-1
    def fits(y,z,e,w):
        t=y+z+e+w
        assert z+w<=1 and z+2*e+3*w<=3
        assert t+lam*(z+w)<=n
        assert 4*t+u*(e+2*w)<=4*n-2*u
    for i in range(4):
        fits(*(int(i==j) for j in range(4)))
    # Signed moves for T_L and multiplication by the linear separant.
    shifts=[(0,0,0,0),(-1,1,0,0),(0,-1,1,0),(0,0,-1,1)]
    shifts.extend((a,j-1,0,0) for a in range(shear+2)
                  for j in range(shear+2-a))
    for w in range(2):
        for z in range(2-w):
            for e in range((5-3*w-z)//2+1):
                # All transition upper bounds are monotone in y.
                y=next((i for i in range(b,-1,-1)
                        if allowed(b,u,lam,shear,(i,z,e,w))),None)
                if y is None:
                    continue
                if w:
                    fits(y,z,e,w-1)
                for idx,(a,j,h,g) in enumerate(shifts):
                    if idx>=4 and not (z or w):
                        continue
                    if w or min(y+a,z+j,e+h,w+g)>=0:
                        fits(y+a,z+j,e+h,w+g-1)

def lattice(b,t,u,lam):
    # The filtered dimension upper test with both cofactor shifts.
    ans=0
    for w in range(t+1):
        for z in range(t+1-w):
            for e in range((3*t-3*w-z)//2+1):
                y=min((b-1)*t-lam*(z+w),((4*b-4-2*u)*t-u*(e+2*w))//4)-z-e-w
                assert y>=0
                ans+=y+1
                if z+w<t and z+2*e+3*w<=3*t-5:
                    ans-=max(0,y+1-b)
    return ans

def controls():
    # In the raw case two-fold dilation gives a polynomial eventually.
    for b in (10,15,30):
        vals=[lattice(b,2*t,0,0) for t in range(5,11)]
        for i in range(3):
            vals=[x-y for y,x in zip(vals,vals[1:])]
        assert all(v==8*mass(b) for v in vals)
        assert mass(b)==F(52*b-103,4)
    # L=Z^2, R transformed to Y^b+EW+Z.
    for b in range(10,31):
        assert all(allowed(b,b-2,b-3,1,T) for T in
                   [(b,0,0,0),(0,0,1,1),(0,1,0,0)])
        for y,z,e,w in [(1,2,3,4),(7,19,23,13),(P-11,1,0,17),(2,P-5,55,61)]:
            v=e+z*z
            h=(w+4*e*z*pow(3,-1,P))%P
            assert (3*h-3*w-4*e*z)%P==0
            assert (2*(v-z*z)-2*e)%P==0
            assert (3*(pow(y,b,P)+v*h+z)-3*pow(y,b,P)-3*z
                    -3*e*w-3*z*z*w-4*e*e*z-4*e*z**3)%P==0
    # Projected monomial curve (t,t^m,0), G=Y^m-Z.
    for m in (2,53,311,4096):
        for t in (0,1,17,P-11):
            z=pow(t,m,P)
            assert (m*pow(t,m-1,P)*z-m*pow(t,2*m-1,P))%P==0
    print('Four-slot lattice, sheared decic through degree thirty and monomial projections OK')

def degree_test(b,d,linear):
    # h<=d is immediate by the projection lemma of v13.
    M=1 if linear else b
    start=d+1
    for m in range(1,d+2):
        lo=max(d+1,((m+1)*(m+2)+5)//6)
        hi=((m+2)*(m+3)-1)//6
        if hi<lo:
            continue
        assert lo==start
        assert comb(m+3,3)>hi*(m+1)
        assert comb(m+2,3)<=lo*m
        j=M*m*(m+b-1)//lo
        assert j<=6*M*(b-1) and j+1<P and m*m<P*lo
        # If the m bin does not fit throughout, retain previous bins.
        if m+(b-1)*j>d:
            return start-1
        start=hi+1
    raise AssertionError('no endpoint')

def main():
    controls()
    for k in range(131272,K+1):
        assert k+1<A and N*(k+1)<2*A*(k+3) and 3*A>N+2*k
        assert 30*(1+29*(k-2))<P and 30*k<P
    for b in range(10,31):
        L=profile(b)
        assert L and price(b,K,A,b-2,b-3)<=LIMIT
        for u,l in set(L+[(0,0),(b-2,b-3)]):
            for s in (0,1):
                support(b,u,l,s)
        print('b, sufficient minimal (u,lambda) and endpoint price',b,L,
              price(b,K,A,b-2,b-3))
        d=general(b,K,A,False)[0]
        c=general(b,K,A,True)[0]
        print('Curve b general cutoff h projected cutoff h',b,d,
              degree_test(b,d,False),c,degree_test(b,c,True))
    for a in SCORES:
        for b,u,l in ((10,0,0),(21,0,18),(27,25,0),(30,27,27),(30,28,25),(30,28,27)):
            V=price(b,K,a,u,l)
            assert V<=LIMIT
            print('A b u lambda M price slack',a,b,u,l,mass(b,u,l),V,LIMIT-V)
    for r in (4,5):
        d=narrow(30,K,A,r)[0]
        print('b30 no EW r projected cutoff h',r,d,degree_test(30,d,True))
    print('COMPONENT14_EXACT_OK')

if __name__=='__main__':
    main()
