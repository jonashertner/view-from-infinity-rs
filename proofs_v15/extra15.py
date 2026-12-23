"""Adaptive site lengths combined with divided-polynomial profiles."""
from gcd13 import A,B,C,D,F,G,K,N,P,Q3,P8,CHAINS,polar,residual,shifted,clean_eq,pivots,comb,reduce_row
from align13 import data,WIDEPRICE
from groups15 import dot
from polar14 import norm
from quadratic import deriv
from tune14 import cutoff, PRICE
from itertools import product,combinations
from roots14 import M,profiles,divceil,weight,disc
from functools import cache

PAT={4:((4,1),(1,2))}
@cache
def cols(i,j):
    pat=PAT[i];d=sum(n*r for n,r in pat)
    assert i==4 and d==6
    ss=residual(1)
    ss[F]=d
    ss[G]=5
    eq=[P8]
    chain=CHAINS[d]
    eq.extend(chain[:j])
    pp=chain[j]
    pv=pivots(ss,10,eq);ex=clean_eq(ss,eq)
    l,g,w=polar(ss,pv,ex,pp)
    f=polar(ss,pv,ex,((F,0,1),))[2]
    return d,l,g,tuple(f),tuple(w)
ws=tuple(sorted({M*j//i for i in range(1,9)for j in range(i+1)}))
@cache
def low(W):return tuple(weight(W,t)for t in ws)
@cache
def ht(u):return tuple(sum(min(q,t) for q in u)for t in ws)
def split(n,r):
 for a in range(r+1):
    for l in range(1,n+1):
        if l==n:yield ((l,r,a),)
        else:
            for tr in split(n-l,r):
                if tr[0][2]>a:yield ((l,r,a),)+tr
def cases(i,j):
 d,l,g,f,w=cols(i,j)
 for row in product(*(split(n,r)for n,r in PAT[i])):
    p=sum(row,())
    q=sum(n*z for n,r,z in p)
    for e in range(q,g+1):yield e,p
def budget_data(i,j,e,p,K,A):
 d,l,g,f,w=cols(i,j)
 r=sum(n*z for n,h,z in p);m=d-r
 t=e-r
 dims=[n for n,h,z in p]
 idx=list(combinations(range(len(p)),2))
 G=(10-l-e)*K+5
 budgets=[N,(8-d)*K+5,G,m*(10-l-r)*K+5*m]+[n*(n-1)*K for n in dims]+[dims[a]*dims[b]*K for a,b in idx]+[K+N-A]*len(p)
 slope=[]
 for a,(n,h,z)in enumerate(p):
    slope.append([0,-h,-z,t*(h-z)-m*z]+[(2*n-1)*int(a==b) for b in range(len(p))]+[dims[x+y-a]if a in (x,y) else 0 for x,y in idx]+[int(a==b)for b in range(len(p))])
 return budgets,slope
def local(i,j,e,p):
 d,l,g,f,w=cols(i,j)
 dims=[n for n,h,z in p]
 idx=list(combinations(range(len(p)),2))
 t=e-sum(n*z for n,h,z in p)
 states=set()
 for vals in product(*(profiles(n)for n in dims)):
    fu=tuple(sum(h*x for x,(n,h,z)in zip(col,p)) for col in zip(*map(ht,vals)))
    qu=tuple(sum(z*x for x,(n,h,z)in zip(col,p)) for col in zip(*map(ht,vals)))
    aux=[disc(u)for u in vals]+[divceil(sum(min(x,y)for x in vals[a]for y in vals[b]))for a,b in idx]+[int(all(u))for u in vals]
    rem=[x for u,(n,h,z)in zip(vals,p)for x in u for _ in range(h-z)]
    for s,(fr,qr)in enumerate(zip(f,w)):
        if j==5 and e==5 and s==8 and any(z and M//2 in u for u,(_,_,z) in zip(vals,p)):
            fr=(6,5,4,3,3,2,2)
            qr=(5,4,3,3,2,2)
        b=divceil(max(x-y for x,y in zip(low(fr),fu)))
        limits=tuple(x-y for x,y in zip(low(qr[:e+1]),qu))
        pol=coeffs(limits,t)
        if j==5 and e==d-1:
            if all(rem): b=max(b,pol[-1])
            pol=(*pol[:-1],max(pol[-1],b))
        res=divceil(sum(weight(pol,h)for h in rem))
        states.add((s,(1,b,min(pol),res,*aux)))
 return states
@cache
def coeffs(limits,t):
 return tuple(divceil(max(a-i*x for a,x in zip(limits,ws))) for i in range(t+1))
CERT={
 (4, 0, 3, ((1, 1, 0), (3, 1, 1), (1, 2, 0))): (25, 84, 30, 10, 0, 0, 5, 0, 2, 11, 13, 0, 0, 0),
 (4, 0, 4, ((1, 1, 0), (3, 1, 1), (1, 2, 0))): (25, 88, 25, 0, 5, 0, 5, 0, 4, 2, 11, 0, 0, 0),
 (4, 0, 4, ((1, 1, 0), (3, 1, 1), (1, 2, 1))): (5, 18, 6, 2, 0, 0, 1, 0, 0, 3, 3, 0, 0, 0),
 (4, 0, 2, ((2, 1, 0), (2, 1, 1), (1, 2, 0))): (5, 18, 5, 3, 0, 1, 1, 0, 0, 0, 3, 0, 0, 0),
 (4, 0, 3, ((2, 1, 0), (2, 1, 1), (1, 2, 0))): (32, 120, 32, 0, 5, 3, 8, 0, 0, 1, 16, 0, 0, 0),
 (4, 0, 4, ((2, 1, 0), (2, 1, 1), (1, 2, 0))): (29, 110, 28, 0, 5, 4, 9, 0, 0, 0, 11, 0, 0, 0),
 (4, 0, 3, ((2, 1, 0), (2, 1, 1), (1, 2, 1))): (7, 27, 8, 3, 0, 1, 1, 0, 0, 2, 5, 0, 0, 0),
 (4, 0, 4, ((2, 1, 0), (2, 1, 1), (1, 2, 1))): (25, 101, 24, 0, 5, 3, 3, 0, 0, 3, 19, 0, 0, 0),
 (4, 0, 4, ((2, 1, 0), (2, 1, 1), (1, 2, 2))): (3, 9, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5),
 (4, 0, 1, ((3, 1, 0), (1, 1, 1), (1, 2, 0))): (10, 33, 6, 9, 0, 0, 0, 0, 1, 0, 7, 0, 0, 0),
 (4, 0, 2, ((3, 1, 0), (1, 1, 1), (1, 2, 0))): (30, 99, 20, 0, 5, 0, 0, 0, 7, 3, 16, 0, 0, 0),
 (4, 0, 3, ((3, 1, 0), (1, 1, 1), (1, 2, 0))): (117, 436, 119, 0, 13, 4, 0, 0, 10, 10, 97, 0, 0, 0),
 (4, 0, 4, ((3, 1, 0), (1, 1, 1), (1, 2, 0))): (61, 221, 58, 0, 8, 4, 0, 0, 5, 0, 51, 0, 0, 0),
 (4, 0, 2, ((3, 1, 0), (1, 1, 1), (1, 2, 1))): (33, 120, 34, 16, 0, 1, 0, 0, 2, 13, 29, 0, 0, 0),
 (4, 0, 3, ((3, 1, 0), (1, 1, 1), (1, 2, 1))): (43, 166, 44, 0, 6, 1, 0, 0, 0, 11, 43, 0, 0, 0),
 (4, 0, 4, ((3, 1, 0), (1, 1, 1), (1, 2, 1))): (5, 19, 4, 0, 1, 0, 0, 0, 0, 1, 5, 0, 0, 0),
 (4, 0, 3, ((3, 1, 0), (1, 1, 1), (1, 2, 2))): (1, 3, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1),
 (4, 0, 4, ((3, 1, 0), (1, 1, 1), (1, 2, 2))): (3, 10, 2, 0, 1, 0, 0, 0, 0, 1, 3, 0, 0, 2),
 (4, 0, 0, ((4, 1, 0), (1, 2, 0))): (3, 7, 0, 4, 0, 0, 0, 0, 0, 0),
 (4, 0, 1, ((4, 1, 0), (1, 2, 0))): (14, 43, 9, 0, 2, 0, 0, 0, 0, 7),
 (4, 0, 2, ((4, 1, 0), (1, 2, 0))): (65, 216, 50, 0, 8, 1, 0, 13, 0, 0),
 (4, 0, 3, ((4, 1, 0), (1, 2, 0))): (7, 24, 5, 0, 1, 0, 0, 0, 0, 2),
 (4, 0, 4, ((4, 1, 0), (1, 2, 0))): (7, 25, 5, 0, 1, 0, 0, 0, 0, 1),
 (4, 0, 1, ((4, 1, 0), (1, 2, 1))): (2, 5, 1, 2, 0, 0, 0, 0, 0, 3),
 (4, 0, 2, ((4, 1, 0), (1, 2, 1))): (6, 18, 4, 0, 1, 0, 0, 2, 0, 3),
 (4, 0, 3, ((4, 1, 0), (1, 2, 1))): (9, 32, 9, 0, 1, 0, 0, 2, 0, 7),
 (4, 0, 4, ((4, 1, 0), (1, 2, 1))): (7, 23, 6, 0, 1, 0, 0, 1, 0, 7),
 (4, 0, 2, ((4, 1, 0), (1, 2, 2))): (2, 5, 1, 2, 0, 0, 0, 1, 0, 2),
 (4, 0, 3, ((4, 1, 0), (1, 2, 2))): (7, 23, 7, 0, 1, 0, 0, 2, 0, 9),
 (4, 0, 4, ((4, 1, 0), (1, 2, 2))): (5, 14, 4, 0, 1, 0, 0, 1, 0, 9),
 (4, 0, 4, ((4, 1, 1), (1, 2, 0))): (37, 136, 42, 16, 0, 5, 0, 17, 0, 0),
 (4, 1, 0, ((4, 1, 0), (1, 2, 0))): (1, 4, 1, 1, 0, 0, 0, 0, 0, 1),
 (4, 2, 0, ((4, 1, 0), (1, 2, 0))): (1, 4, 0, 2, 0, 0, 0, 0, 0, 0),
 (4, 3, 0, ((4, 1, 0), (1, 2, 0))): (9, 22, 12, 8, 0, 1, 0, 5, 0, 0),
 (4, 4, 0, ((4, 1, 0), (1, 2, 0))): (1, 3, 1, 1, 0, 0, 0, 0, 0, 1),
 (4, 5, 5, ((1, 1, 0), (3, 1, 1), (1, 2, 0))): (94, 231, 93, 0, 28, 0, 31, 0, 0, 3, 22, 0, 0, 5),
 (4, 5, 5, ((1, 1, 0), (3, 1, 1), (1, 2, 1))): (3, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3),
 (4, 5, 5, ((1, 1, 0), (3, 1, 1), (1, 2, 2))): (4, 10, 8, 0, 0, 0, 1, 0, 0, 3, 3, 0, 0, 1),
 (4, 5, 5, ((2, 1, 0), (2, 1, 1), (1, 2, 0))): (49, 125, 67, 0, 8, 0, 18, 0, 0, 0, 29, 18, 0, 0),
 (4, 5, 5, ((2, 1, 0), (2, 1, 1), (1, 2, 1))): (11, 26, 11, 0, 4, 0, 3, 0, 0, 0, 9, 3, 0, 0),
 (4, 5, 5, ((2, 1, 0), (2, 1, 1), (1, 2, 2))): (2, 6, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1),
 (4, 5, 5, ((3, 1, 0), (1, 1, 1), (1, 2, 0))): (27, 70, 42, 0, 3, 0, 0, 0, 1, 0, 34, 14, 0, 0),
 (4, 5, 5, ((3, 1, 0), (1, 1, 1), (1, 2, 1))): (9, 24, 8, 1, 2, 0, 0, 0, 0, 0, 13, 2, 0, 2),
 (4, 5, 5, ((3, 1, 0), (1, 1, 1), (1, 2, 2))): (4, 10, 5, 0, 1, 0, 0, 0, 0, 2, 5, 0, 0, 2),
 (4, 5, 5, ((4, 1, 0), (1, 2, 0))): (55, 128, 60, 0, 8, 0, 0, 4, 0, 24),
 (4, 5, 5, ((4, 1, 0), (1, 2, 1))): (39, 82, 38, 0, 7, 0, 0, 10, 0, 36),
 (4, 5, 5, ((4, 1, 0), (1, 2, 2))): (7, 16, 10, 0, 1, 0, 0, 4, 0, 7),
 (4, 5, 5, ((4, 1, 1), (1, 2, 0))): (14, 23, 15, 0, 7, 3, 0, 1, 7, 12),
 (4, 5, 5, ((4, 1, 1), (1, 2, 1))): (18, 44, 23, 9, 0, 3, 0, 11, 0, 11),
}
AD={
 (4,0,4,((4,1,0),(1,2,2))):(1980,90,607323343586,33954639508,1,8508863108,1,1,8454746969,1,3926350936),
 (4,5,5,((4,1,0),(1,2,1))):(1920,90,514656942901,45405804249,1,7423236570,1327967128,1,1,5829958581,1),
 (4,5,5,((4,1,0),(1,2,2))):(1980,120,550710501262,41540178384,1,10183188434,1,1,8391518045,2599092992,1),
}

def support():
    for h in (1,2):
        ss=residual(h)
        ss[F]=6
        ss[G]=5
        eq=[P8]
        for j,pp in enumerate(CHAINS[6]):
            _,l,g,f,w=cols(4,j)
            pv=pivots(ss,8,eq)
            ex=clean_eq(ss,eq)
            l2,g2,w2=polar(ss,pv,ex,pp)
            _,degree,f2=polar(ss,pv,ex,((F,0,1),))
            assert degree<=6 and l==l2 and g2<=g
            for small,big in ((f2,f),(w2,w)):
                assert all(x>=y for a,b in zip(small,big) for x,y in zip(a,b))
            if j==5:
                assert pp==Q3
                assert f[8]==(6,5,4,3,2,2,1) and w[8]==(5,4,3,2,2,1)
                for a,z,u,v in ((2,4,1,1),(1,6,5,2)):
                    rel={(a,z,*F):u}
                    for q,m,c in Q3:
                        if z-1+m<=ss[q]:
                            key=(a,z-1+m,*q)
                            rel[key]=(rel.get(key,0)-v*c*comb(z-1+m,m))%P
                    assert not norm(rel,pv[8])
                assert g==5
                assert not reduce_row({(F,6):5-12,(B,5):-2,(G,5):-2},ex)
            eq.append(pp)
        assert shifted(ss,eq).get(F,-1)<6

def schedule(a):
    assert A<=a<=N
    return {PAT[4]:3849}

def check():
    support()
    keys={(4,j,e,p) for j in range(len(CHAINS[6])) for e,p in cases(4,j) if j!=5 or e==5}
    assert keys==set(CERT) and set(AD)<keys
    count=0
    bound=0
    for key in sorted(keys):
        base,slope=budget_data(*key,K,A)
        states=local(*key)
        count+=len(states)
        if key not in AD:
            den,*y=CERT[key]
            assert den>0 and min(y)>=0
            assert all(dot(z,y)<=0 for z in slope)
            assert all(dot(r,y)>=den*s for s,r in states)
            bound=max(bound,dot(base,y)//den)
            continue
        start,delta,*y=AD[key]
        n,d,fee,_=data(start)
        fee=max(fee,data(start-delta)[2])
        assert min(y)>=0 and key[-1][-1][0]==1
        assert all(dot(z,y)<=0 for z in slope[:-1])
        assert dot(slope[-1],y)+n*delta<=0
        assert all(dot(r,y)>=data(start-delta*r[-1])[3][s] for s,r in states)
        gap=n*(start*A-delta*K)-d*K-fee-dot(base,y)
        print('adaptive stage, line multiplicity in gcd, worst signed rank gap',key[1],key[-1][-1][-1],gap)
        assert gap>0
    assert bound<=cutoff(K,A)
    print('static order bound, cutoff, keys, rows, whole-list rank price',bound,cutoff(K,A),len(keys),count,WIDEPRICE)
    print('EXTRA15_EXACT_OK')

if __name__=='__main__': check()
