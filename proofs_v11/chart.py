"""Ordinary indeterminate chart, support functions and first unused coefficient."""
from fractions import Fraction as F
from math import comb
from flags import N,K,A,LIMIT,SCORES,P,cost
from prices import zero

def mass(b,r,narrow=False):
    m=r-2
    v=F(6*m*m*(b-1)-3*m**3,4)
    if narrow:
        assert m==2
        v-=F(5,2)
    return v

def chart(b,k,a,r=4,narrow=False,cut=False):
    v=mass(b,r,narrow)
    v*=F(N*(k+1),a)**2*((k+1) if cut else F(N*(k+1),a))
    return zero(b,k,a)+int(v)

def inequalities():
    for b in range(5,31):
        for r,narrow in [(3,False),(4,False),(4,True)]:
            rows=[(1,0,b-1),(0,1,r-2)]
            if narrow:
                rows.append((1,1,b))
            for q,j,cap in rows:
                def wt(y,z,e):
                    return (y+z+e)*q+(z+2*e)*j
                assert max(wt(1,0,0),wt(0,1,0))<=cap
                assert wt(0,0,1)<=2*cap
                for w in (0,1):
                    for e in range(3):
                        for z in range(5):
                            if z+2*e+3*w>r:continue
                            for y in range(b-z-e-w+1):
                                if narrow and y+z+e+w==b and z+2*e+3*w==4:continue
                                if w:
                                    assert e==0
                                    assert wt(y,z,e)+j<=cap
                                else:
                                    assert wt(y,z,e-1)<=cap
            assert b-1>=r-2 and (not narrow or b>=4)
    for r in (3,4):
        m=r-2
        # Direct integration of 3 u (b-1-3u/4) over 0..m
        for b in (5,8,9,10,30):
            assert mass(b,r)==F(3*m*m*(b-1),2)-F(3*m**3,4)
    assert F(2**3-1)-F(3*(2**2-1),2)==F(5,2)
    print('Support inequalities checked for all b, including exponent changes')

def controls():
    # Coefficients of the largest E powers in the cleared numerators.
    # Factorials removed by using ordinary derivatives, before normalization.
    def sub(u,v):
        return (u-v)%P
    assert 3*K+5<P
    for j in (1,4,101,K-2):
        a=17
        c=2*j*a*pow(3*(j+1),-1,P)%P
        top=3*c%P
        for h in range(1,j+1):
            old=top
            top=old*sub(3*c*(h+1),2*a*h)%P
            assert bool(top)==(h<j)
    # Independently expand the mod P (denominator) recurrence on E
    for a,c,lin,con,shift in ((7,0,0,19,3),(7,0,23,1,21),
                              (0,2,5,7,3),(11,5,2,3,4)):
        v=[con,lin,c]
        g=[3*i%P for i in v]
        for h in range(1,40):
            out=[0]*(len(g)+1)
            for i,x in enumerate(g):
                if i:
                    for u,t in enumerate(v):
                        out[i+u-1]+=3*t*i*x
                out[i]-=h*shift*x
                out[i+1]-=2*a*h*x
            out=[i%P for i in out]
            assert out[-1]==g[-1]*(3*(h+1)*c-2*a*h)%P
            if c==0:
                assert max(i for i,x in enumerate(out) if x)==h+int(bool(lin))
            g=out
    # Highest weighted field with quartic forcing, set q/B=5*d^2/3
    d=7
    ratio=5*d*d*pow(3,-1,P)%P
    assert (3*ratio-5*d*d)%P==0
    field={(0,1):1}
    def restrict(g):
        h={}
        for (z,e),x in g.items():
            j=2*z+5*e
            h[j]=(h.get(j,0)+x*pow(d,e,P))%P
        return h
    v=d
    for h in range(80):
        assert restrict(field)=={5+3*h:v}
        out={}
        for (z,e),x in field.items():
            if z:out[z-1,e+1]=(out.get((z-1,e+1),0)+2*z*x)%P
            if e:out[z+4,e-1]=(out.get((z+4,e-1),0)+3*ratio*e*x)%P
        field=out
        v=v*d*(5+3*h)%P
    for h in range(K):
        assert 0<5+3*h<P and 0<2*(h+1)<P
    print('Leading E, reduction modulo the pivot and quartic field controls OK')

def main():
    inequalities()
    controls()
    for r,narrow,cut in [(3,False,False),(3,False,True),(4,False,True),(4,True,False)]:
        bs=[b for b in range(5,31) if chart(b,K,A,r,narrow,cut)<=LIMIT]
        print('r narrow cut, degrees fitting the allowance',r,narrow,cut,bs)
    for a in SCORES:
        print('A, ordinary r3 b8, r4 b8 narrow, r4 omitted b8 b9 b10',
              a,chart(8,K,a,3),chart(8,K,a,4,True),*(chart(b,K,a,cut=True) for b in (8,9,10)))
    print('CHART_EXACT_OK')

if __name__=='__main__':
    main()
