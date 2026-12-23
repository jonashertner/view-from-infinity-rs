"""Autonomous variation and repeated roots in the weight-three chart."""
from fractions import Fraction as F
from flags import P,N,A,K,LIMIT,SCORES
from chart import chart
from prices import zero

def mass(b,t,s):
    return F(3*(t+s)+6+2*(b-1-t)-3,4)

def guard(b,k,a):
    h=mass(b,b-1,3)
    paid=zero(b,k,a)+int(h*F(N*(k+1),a)**3)
    return min(chart(b,k,a,3),max(paid,chart(b,k,a,3,cut=True)))

def check():
    assert max(30*K,3*K+1)<P
    for n in range(2,K+1):
        assert 4*n-(n-1)>3*n-3
        j=(n-2)*pow(n,-1,P)%P
        assert j*n%P==n-2
        if n==2:assert not j
    for h in range(2,30):
        for l in range(h+1):
            if 2*l>h:assert l>1 and h<2*l
            else:assert max(2,h,2*l,2*h-h)<=h
    for n in (2,3,17,131272,K):
        for m in range(-30,31):
            assert (n*m+n-1<=-1)==(m<=-1)
            assert (n*m+3*(n-1)<=n-3)==(m<=-2)
    for b in range(5,31):
        for t in range(b):
            L=b-1-t
            for s in range(min(3,t)+1):
                t0=F(t+s,2)
                d=t0+L+1
                assert mass(b,t,s)==F(3,2)*d-F(3,4)-L<=mass(b,b-1,3)
                for i in (0,1,2,3,K-1,K):
                    assert s*i+(t-s)*((i+1)//2)<=t0*(i+1)
                    assert t0*(i+1)+1+L*i<=d*(i+1)
                for y in range(b+1):
                    for z in range(4):
                        for e in (0,1):
                            r=z+2*e
                            if r>3 or y+z+e>b:continue
                            if r==3 and y>t-z:continue
                            assert y+z+e-t-1+(r-2)*L<=L
    def det(rows):
        (u,v,w),(a,b,c),(d,e,f)=rows
        return (u*(b*f-c*e)+v*(c*d-a*f)+w*(a*e-b*d))%P
    for t in range(1,101):
        M=[[pow(t+7*i+3*j,i+j+1,P) for j in range(3)] for i in range(3)]
        alpha,beta,gamma=t*t,2*t+5,17*t+3
        dM=[M[1],[2*x%P for x in M[2]],
            [(alpha*x+beta*y+gamma*z)%P for x,y,z in zip(*M)]]
        assert sum(det(M[:j]+[dM[j]]+M[j+1:]) for j in range(3))%P==gamma*det(M)%P
    print('Variation and weighted chart checks, mass ceiling',mass(30,29,3))
    for a in SCORES:
        v=max((guard(b,K,a),b) for b in range(5,31))
        assert v[0]<LIMIT
        print('Weight three A worst and degree slack',a,*v,LIMIT-v[0])
    print('WRONSKIAN_EXACT_OK')

if __name__=='__main__':check()
