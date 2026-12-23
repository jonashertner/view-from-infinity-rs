"""All positive dimensional coefficient families and the isolated remainder."""
from flags import A,N,K,P,SCORES,LIMIT
from prices import zero
from flow import jetfamily
from math import factorial

def proper(b,k,a):
    n=b-1
    d=1+2*n*k
    return zero(b,k,a)+b*d*(12*d+3*n)

def check():
    for b in range(5,31):
        n=b-1
        d=1+2*n*K
        assert b*d<P and b*K<P
        assert b*d*(12*d+3*n)<27*b*d*d
        for i in range(4,K+2):
            power=2*(i-3)-1
            assert 1+n*power<=d
            assert i==4 or power==2*((i-1)-3)-1+2
        for i in (1,2,3,4,12,19,b,b*d):
            assert i%P
        for a in SCORES:
            assert proper(b,K,a)<=proper(30,K,a)<LIMIT
            assert jetfamily(b,K,a)<=jetfamily(30,K,a)<LIMIT
            assert 3*a>N+2*K
    # At a uniformizer t, differentiation of a term c*t^m with
    # delta t a unit has prescribed coefficient modulo the next order.
    for m in range(1,65):
        y=[0]*m+[2,7,4]
        for j in range(m):
            assert y[m-j]%P and all(c==0 for c in y[:m-j])
            z=[0]*len(y)
            for i in range(1,len(y)):
                z[i-1]=(z[i-1]+3*i*y[i])%P
                z[i]=(z[i]+i*y[i])%P
            y=z
        assert y[0]==(2*pow(3,m,P)*factorial(m))%P
    # Hasse jets of a quadratic, W=0, with separant one.
    # Re-expansion at independent X preserves the polynomial.
    for x in (1,7,23):
        for a,b,c in [(2,7,11),(1,0,0),(0,1,3)]:
            f=(a+b*x+c*x*x)%P
            z=(b+2*c*x)%P
            assert ((f-x*z+x*x*c)%P,(z-2*x*c)%P,c)==(a,b,c)
    print('Full jet induction, multiplicity cost and characteristic bounds OK')
    for a in SCORES:
        v=proper(30,K,a)
        print('A, proper positive and singular, isolated allowance, full chart',a,v,LIMIT-v,jetfamily(30,K,a))
    assert proper(30,K,A)==27734262550923386
    print('FAMILIES_OK')

if __name__=='__main__':
    check()
