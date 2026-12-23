"""Septic terminal pivot, cleared denominators and reduced proper equation price."""
from collections import defaultdict
from itertools import product
from math import comb
from fractions import Fraction as F
from flags import K,A,N,P,LIMIT,SCORES,cost
from upper import reduce_row, expansion
from mixed import data
PARAM={4:(1,3,5,5,2,4),5:(4,19,34,34,12,27),
       6:(3,19,35,35,12,28),7:(3,19,35,35,15,31)}
PRICE={3:0,4:427,5:763,6:1101,7:1494}
BOX={1:(800,250,129,651,29),2:(800,230,146,654,28),3:(3600,1029,748,2973,121)}

def site(s):
    x,y,z,B,d,L=PARAM[s]
    assert max(x,y,z)<=B<=2*L and 0<d<L
    assert 100*L**3<=PRICE[s]*x*y*z
    support={(0,0,0):7,(0,0,1):6,(0,1,0):6,(1,0,0):6,
             (1,1,0):4,(2,0,0):4,(3,0,0):2}
    rows=defaultdict(dict)
    for (i,j,r),u in support.items():
        for n in range(min(u,7-i-j-r-int(i+j+r>min(1,7-s)))+1):
            for t,q,c in expansion(i,j,r,n):
                for a in range(s+1):
                    rows[a+t,*q][a,n,i,j,r]=c
    piv={}
    for (a,*q),v in rows.items():
        if a>=s:continue
        rem=reduce_row(v,piv)
        if rem:
            top=max(rem)
            piv[top]={i:c*pow(rem[top],-1,P)%P for i,c in rem.items()}
    earliest={}
    for (a,*q),v in rows.items():
        if a>=s and reduce_row(v,piv):
            earliest[tuple(q)]=min(earliest.get(tuple(q),a),a)
    D=[]
    total=0
    for (i,j,r,m),a in earliest.items():
        if a==s and m:
            assert m==1 and j==r==0 and i*x<=d
            D.append(i)
        slots=(1,)*i+(2,)*j+(3,)*r+(4,)*m
        for inds in product(*(range(u,5) for u in slots)):
            h=inds.count(4)
            gap=a+sum(inds)-h-s+1-sum(slots)
            if gap<=0:
                assert h==1 and gap==0 and a==s and m==1
                continue
            low=sum((0,x,y,z,0)[i] for i in inds)
            assert low+(h-1)*B<=d+(L-d)*gap,(s,a,slots,inds)
            total+=1
    print('Capped order pivot powers, checks, price',s,sorted(D),total,F(L**3,x*y*z))

def positive(k,a):
    return sum(m*(((N-1)*12*(k-5+m))**2*6**(3-m)//(a-1)**2)
               for m in (1,2,3))

def rank(h):
    D,H,C,l,delta=BOX[h]
    a,z,j=data(D,H,C,l)
    sub=D-7,H-h,C-2
    b,y,r=data(*sub,l)
    n=a-b
    d=z-y-7*b
    step=r-data(*sub,l-1)[2]
    assert min(n,d,step)>0
    base=A*l-delta*(6*K+3-3*A+450)
    assert base-delta*N>7*K
    margins=[]
    for s in range(3,8):
        length=l-delta*(s-3)
        J=data(D,H,C,length)[2]-data(*sub,length-s)[2]
        margin=3435*(n*base-K*d-N*J-336*step)-N*n*delta*PRICE[s]
        margins.append(margin)
    print('H box, rank parameters, scaled margins',h,BOX[h],n,d,step,margins,flush=True)
    assert min(margins)>0

def small(k,a,H,C,D):
    t=16
    w=1+3*t
    c=12+t
    return (7+3*t)*(D+t*(H+C))*(N*(w+c*k))**2//(a*a*(1+t)*(1+2*t)*w)

def bound(k,a):
    cut=max(small(k,a,H,C,D) for D,H,C,l,delta in BOX.values())
    return cost(7,0,k,a)+cut+3435*(N*(k+1))**3//(100*a**3)

def check():
    for i in range(4,K+1):
        assert sum((-1)**j*comb(i,j) for j in range(4))==-comb(i-1,3)
        assert comb(i-1,3)%P!=0
    for s in PARAM:site(s)
    for k in range(131272,K+1):
        assert (k-1)*(N-1)*A<=(k+1)*N*(A-1)
        assert 2*178808<=(k+1)*(A-k)
        assert 100*N*positive(k,A)*178808**3<=450*3435*(N*(k+1))**3
        assert bound(k,A)<LIMIT
    for a in SCORES:print('Terminal price and slack',a,bound(K,a),LIMIT-bound(K,a))
    for h in BOX:rank(h)
    print('PIVOT_EXACT_OK')

if __name__=='__main__':check()
