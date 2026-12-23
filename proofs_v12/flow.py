"""Moving evaluations, variations and three polynomial cuts."""
from fractions import Fraction as F
from math import comb
from flags import P, N, A, K, LIMIT, SCORES
from prices import zero


def mass(b,r):
    m=r-2
    return F(6*m*m*(b-1)-3*m**3,4)


def family(b,k):
    return 27*((b-1)*(k+1))**2


def smaller(b,k):
    a=(b-1)*(k+1)
    return 9*a*a+3*a*(a+b-1)


def cuts(b,k,r):
    return int(mass(b,r)*(k+1)*(k+2)*(k+3))


def total(b,k,agreement,r):
    assert 2 <= r-2 <= b-1
    return zero(b,k,agreement)+max(family(b,k),smaller(b,k)+cuts(b,k,r))


def jetfamily(b,k,agreement):
    return zero(b,k,agreement)+27*b*(1+2*(b-1)*k)**2


def check_base():
    assert P==2130706433 and K*30<P
    for k in range(131272,K+1):
        assert 3*A>N+2*k and k+1<A
        assert N*(k+1)<2*A*(k+3)
        assert N*A-(N-A)*(k+1)-A*k>=0
    for b in range(5,31):
        n=b-1
        assert 2*n*K+1<P and 3*K+1<P
        for r in range(4,min(12,b+1)+1):
            m=r-2
            assert m<=n
            def count(t):
                return sum(n*t-z-e+1 for e in range(m*t//2+1)
                           for z in range(m*t-2*e+1))
            seq=[count(2*i) for i in range(7)]
            for j in range(3):
                seq=[v-u for u,v in zip(seq,seq[1:])]
            assert all(v==8*mass(b,r) for v in seq)
            for y in range(b+1):
                for z in range(r+1):
                    if y+z<=n and z<=r-3:
                        assert y+z<=n and z+1<=m
                    for e in range((r-z)//2+1):
                        if y+z+e<=b:
                            assert y+z+e-1<=n and z+2*e-2<=m
            assert smaller(b,K)+cuts(b,K,r)>=family(b,K)
    print('Chart increments, cone masses, incidence and length-two inequalities OK')


def check_variation():
    def det(m):
        (a,b,c),(d,e,f),(g,h,i)=m
        return (a*e*i+b*f*g+c*d*h-a*f*h-b*d*i-c*e*g)%P
    for t in range(1,160):
        mat=[[pow(t+i+9*j,1+i+j,P) for j in range(3)] for i in range(3)]
        ax,bx,cx=t+3,7*t,t*t
        den=(t*t+3)%P
        rhs=(t**3+2)%P
        vel=(11*t+5)%P
        alpha=3*(ax*den-rhs*vel)
        beta=3*(bx*den-rhs*t)
        gamma=3*cx*den
        d=[[(den*den)*v%P for v in mat[1]],
           [2*(den*den)*v%P for v in mat[2]],
           [(alpha*a+beta*b+gamma*c)%P for a,b,c in zip(*mat)]]
        assert sum(det(mat[:j]+[d[j]]+mat[j+1:]) for j in range(3))%P==gamma*det(mat)%P
    for j in range(1,K-1):
        assert 0<2*j<P and 0<3*(j+1)<P
        for i in (2,3,j+2,K):
            assert ((i-2)*(j+1)-j*(i-1))%P==(i-j-2)%P
    for d in (3,4,17,131272,K):
        for u in (1,2,19,101):
            z=d*pow(u,d-1,P)%P
            e=comb(d,2)*pow(u,d-2,P)%P
            w=comb(d,3)*pow(u,d-3,P)%P
            assert (3*(d-1)*z*w-2*(d-2)*e*e)%P==0
            M=[[1,pow(u,d,P),z],[0,z,2*e],[0,e,3*w]]
            assert det(M)==(-d*comb(d,2)*pow(u,2*d-4,P))%P
            assert (3*4*(d-2)*e*u - (2*d-4)*3*(d-1)*z)%P==0
    print('Weight four determinant, resonant critical orders and polynomial family OK')


def controls():
    # F=y*z, G=z^2+2*y*e. At (y,z) and e a unit this has length three.
    from collections import Counter
    mono=Counter()
    for factor,terms in [((0,1,0),[(1,(0,2,0)),(2,(1,0,1))]),
                         ((0,0,1),[(-2,(1,1,0))])]:
        for coeff,exp in terms:
            mono[tuple(i+j for i,j in zip(factor,exp))]+=coeff
    assert {q:v for q,v in mono.items() if v}=={(0,3,0):1}
    # The curve of coefficient vectors (u,u^d) in slots 1 and 2.
    for d in (2,3,13,30):
        for x in (1,7,15):
            vals=[0,x]+[0]*(d-2)+[x*x]
            assert max(i for i,y in enumerate(vals) if y%P)==d
    print('Thick curve and moving value controls OK')


def main():
    check_base()
    check_variation()
    controls()
    for r in (4,5):
        bs=[b for b in range(5,31) if total(b,K,A,r)<=LIMIT]
        assert bs==list(range(5,21 if r==4 else 11))
        print('Weight, largest degree, first failing estimate',r,max(bs),total(max(bs)+1,K,A,r))
    for a in SCORES:
        vals=[total(b,K,a,r) for b,r in ((9,4),(9,5),(10,5),(20,4),(30,4))]
        assert all(v<=LIMIT for v in vals[:-1])
        assert max(jetfamily(b,K,a) for b in range(5,31))<LIMIT
        print('Flow A, b9 r4, b9 r5, b10 r5, b20 r4, b30 r4',a,*vals)
        print('Whole jet family b30 price and slack',jetfamily(30,K,a),LIMIT-jetfamily(30,K,a))
    print('FLOW_EXACT_OK')


if __name__=='__main__':
    main()
