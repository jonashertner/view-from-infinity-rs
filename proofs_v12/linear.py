"""Linear W nonics. Raw polar descent and a repeated factor test on a corrected sextic."""
from functools import cache
from itertools import product
from math import comb
from flags import K,N,A,P,cost,LIMIT
from upper import matrix_orders,reduce_row
from nonic import BOX,tier,pivots,table,clean_eq
from nine import assign,shifted
from polar import dual

F=(0,1,1)
B=(1,2,0)
G=(2,0,1)
C=(3,1,0)
D=(5,0,0)
T=1658001
fee=432
def row(orders,q,d,i):
    z,e,w=q
    height=(9-z-e-w-i)*K+z+2*e+3*w
    mat=list(zip(*(orders[j,*q] for j in range(i,d+1))))
    vals=tuple(min(v+j*(1-m) for j,v in enumerate(V)) for m in (0,1) for V in mat)
    return height,vals

@cache
def limit(H,c):
    return min(tier(9,h,j,BOX)[0] for h in range(2,H+1) for j in range(2,min(c,h+1)+1))

def raw(h0):
    if h0>=4:
        assert limit(9,6)>=5*N
        return {}
    S={(z,e,w):9-z-e-w-int(z+e+w>h0)
       for z,e,w in product(range(9),range(7),range(2))
       if z+e+w<=8 and z+2*e+3*w<=12 and e+2*w<=6}
    for it in range(100):
        H=max(map(sum,S))
        c=max(e+2*w for z,e,w in S)
        if H<2 or c<2:return {}
        bound=limit(H,c)
        if bound>=(9-h0)*N:return {}
        O=matrix_orders(S,9-h0)
        cuts={q for q,d in S.items() if dual(tuple(row(O,q,d,i) for i in range(d+1)))<=bound}
        if not cuts:
            print('Linear raw H0 rounds limit and ceilings',h0,it,bound,sorted(S.items()))
            return S
        S={q:d-int(q in cuts) for q,d in S.items() if d or q not in cuts}
    assert False

def trace(S):
    assert S[F]==7 and S[B]<=4 and S[G]<=4
    pv=pivots(S,7,[])
    pol=((F,1,1),(B,0,1),(G,0,1))
    orders=[]
    for s,p in enumerate(pv):
        def visible(a,j):
            vec={(a,j+i,*q):v*comb(j+i,i)%P for q,i,v in pol if j+i<=S[q]}
            return bool(reduce_row(vec,p))
        orders.append([next((a for a in range(s) if visible(a,i)),s) for i in range(7)])
    det=[assign(6,vec)for vec in orders]
    print('Corrected sextic orders and Sylvester valuations',orders,det)
    assert all(y>=8*s-35 for s,y in enumerate(det))
    assert 8*T-35*N>30*K+55
    for s,vec in enumerate(orders):
        if s>=3:assert min(vec[:s-1])>=1
        if s>=6:assert min(v+i for i,v in enumerate(vec))>=s-2
    u67=T-5*N
    u7=T-6*N
    for j in [2,3]:
        d=j*(j-1)
        assert assign(j,[1]*j+[0])>=j-1
        assert (j-1)*u67+(d-2*(j-1))*u7-5*d>d*K+5*(2*j-1)
    bound=K+5+N-A+5
    # First force cubic multiplicity, splitting on trace alignment.
    assert 2*u67-(K+10)>4*K+25+5*3
    assert 3*(T-4*N-bound)>2*(4*K+25+5*3)
    assert T-4*N-2*bound>K+10
    assert T-3*N-2*bound>3*K+20+5*2
    assert T>2*N+5*bound
    print('Corrected sextic repeated affine factor excluded',T,bound,2*N+5*bound)

def post(roots):
    from rank12 import CUTOFF, STRONG,H5
    assert CUTOFF[3]>=T-1 and STRONG>=1664240 and H5>=1668513
    polars=[((B,4,1),(C,3,2)),((F,5,1),(G,4,1),(C,3,-1)),((F,1,1),(B,0,1),(G,0,1))]
    for h0,S in enumerate(roots[:3]):
        S=S.copy()
        S[F]=6
        assert all(z+2*e+3*w<=5 for z,e,w in S)
        assert [S[q] for q in (F,B,G,C,D)]==([6,4,4,3,0] if h0==2 else [6,4,5,3,1])
        for i,p in enumerate(polars):
            if h0<2 and i>0:break
            pv=pivots(S,9-h0,polars[:i])
            ht,ords=table(S,pv,9,p)
            v=dual(((ht,tuple(q[j]for j in (1,0) for q in ords)),))
            assert v<=[T-1,STRONG,H5][i]
            if i==1:assert F not in shifted(S,polars[:2]) or shifted(S,polars[:2])[F]<=5
            print('Linear H0, polar, cost',h0,i,v)

from rank12 import BOX12,correction,rank
P7=((B,4,1),(C,3,2))
P7F=((F,5,1),(G,4,1),(C,3,-1))
T3=((F,1,1),(B,0,1),(G,0,1))
T4=((F,2,1),(C,0,-1))
def adapt(H,rec,L,a):
    ht,vec=rec
    total,h,c,r,_=BOX12
    cof=(total-9,h-H,c-3,r-5)
    n,d,_,_=rank(BOX12)
    m,e,_,sl=rank(cof+(L,))
    n-=m
    d-=e+9*m
    gap=n*(A*L-a*ht)-K*d-432*sl
    assert min(gap,n,d,sl)>0
    excess=0
    debit=[]
    for s,(i,j) in enumerate(vec):
        ell=L-a*(j-i)
        assert 679<=ell<=L
        box=BOX12[:4]+(ell,)
        extra,full=correction(9,5,3,5,box)
        excess=max(excess,full-extra)
        debit.append(rank(box)[2]-rank(cof+(ell-s,))[2]+extra-n*a*i)
    return gap-12*excess-N*max(debit)
def top_two(S):
    S=S.copy()
    S[F]=5
    prev=[P7,P7F]
    for p,L,a in [(T3,751,18),(T4,742,21)]:
        rec=table(S,pivots(S,7,prev),9,p)
        margins=[adapt(H,rec,L,a) for H in range(3,6)]
        print('Linear H0=2 adaptive',p,L,a,margins)
        assert min(margins)>0
        prev.append(p)
    assert shifted(S,prev).get(F,-1)<=4
def early(S,h):
    prev=[P7] if h==0 else [P7,P7F,T3,T4]
    S=S.copy()
    S[F]=3 if h==0 else 4
    rec=table(S,pivots(S,9-h,prev),9,((F,0,1),))
    margins=[adapt(H,rec,742,21) for H in range(3,6)]
    print('Linear small degree adaptive',h,margins)
    assert min(margins)>0

from itertools import combinations
from quadratic import patterns,deriv,cross
from lowtop import rows
TARGET=T
CERT={
 ((1,1),(1,3)):(1,1,2,0,2,1),
 ((2,1),(1,2)):(2,5,3,0,1,2),
 ((4,1),):(13,31,21,3),
 ((2,2),):(7,16,12,8)
}
ORDERS=tuple(tuple(map(int,v)) for v in
   '00000 10000 21000 21100 32110 43211 54321 54322 65432 76543'.split())
ORD5=tuple(tuple(map(int,v)) for v in
   '000000 100000 210000 211000 321100 432110 543211 543221 654322 765433'.split())

def check_pattern(pat):
    d = sum(n*r for n,r in pat)
    l,alpha,beta,*costs = CERT[pat]
    assert l > 0 and min(CERT[pat]) >= 0
    pairs = list(combinations(range(len(pat)),2))
    assert len(costs) == len(pat)+len(pairs)
    ans = alpha*N+beta*((7-d)*K+5)
    inc = []
    for i,(n,r) in enumerate(pat):
        ans += costs[i]*(K+N-A if n==1 else n*(n-1)*K)
        inc.append(costs[i]*(2*n-1))
    for (i,j),cost in zip(pairs,costs[len(pat):]):
        n,m = pat[i][0],pat[j][0]
        ans += cost*n*m*K
        inc[i] += cost*m
        inc[j] += cost*n
    assert all(v<=beta*r for v,(n,r) in zip(inc,pat))
    choices = [[(a,b) for b in range(n+1) for a in range(int(b>0),b+1)]
               for n,r in pat]
    checked = 0
    for s,vec in enumerate(ORDERS[:8 if d==7 else 10]):
        v = (vec+(0,))[:d+1]
        assert all(x>=y for x,y in zip(v,v[1:]))
        mult = min(j+x for j,x in enumerate(v))
        for c in range(min(v),s+1):
            for ab in product(*choices):
                if c+sum(a*r for (a,b),(n,r) in zip(ab,pat)) < mult:
                    continue
                if sum(b*r for (a,b),(n,r) in zip(ab,pat)) < sum(x>c for x in v):
                    continue
                rows_i = [tuple(max(a-j,int(j<b)) for j in range(n+1))
                          for (a,b),(n,r) in zip(ab,pat)]
                if pat == ((d,1),):
                    rows_i = [tuple(max(x-c,0) for x in v)]
                orders = [a if n==1 else deriv(row)
                          for (a,b),(n,r),row in zip(ab,pat,rows_i)]
                orders.extend(cross(rows_i[i],rows_i[j]) for i,j in pairs)
                assert l*s <= alpha+beta*c+sum(x*y for x,y in zip(orders,costs)), (pat,s,c,ab)
                checked += 1
    assert checked and ans//l < TARGET
    print('Degree pattern profiles cap', d, pat, checked, ans//l)
    return ans//l

def joint_cap(rec,den,weights):
    debit=sum(a*h for (h,v),a in zip(rec,weights))
    values=[den*s-sum(v[s+j]*a for (_,v),a in zip(rec,weights)) for j in (0,10) for s in range(10)]
    assert len(weights)==len(rec)
    return (debit+A*max(values[:10])+(N-A)*max(values[10:]))//den

def small(roots):
    for h0 in [0,2]:
        for d in range(6):
            S={q:t for q,t in roots[h0 or 1].items() if sum(q)<=2}
            S[F]=d
            vals=rows(S,pivots(S,9-h0,[]),F)
            q=joint_cap(vals,2,(0,0,0,1,1,1)) if d==5 and not h0 else dual(vals)
            print('H=2 small degree',h0,d,q)
            assert q<T

def cut(S,d):
    S=S.copy()
    S[F]=d
    pv=pivots(S,9,[P7])
    q=dual(rows(S,pv,F)+rows(S,pv,G))
    print('F degree and G5 cap',d,q)
    assert q<=1666000
    S[G]=4
    for s,(v,p) in enumerate(zip(ORDERS if d==4 else ORD5,pivots(S,9,[P7]))):
        for j,b in enumerate(v):
            for a in range(b):
                assert not reduce_row({(a,j,*F):1},p), (d,s,j,b,a)
    if d==4:
        assert set(patterns(4))==set(CERT)|{((1,4),)}
        for pat in CERT:check_pattern(pat)
    return S

def check():
    assert cost(9,800,K,A)<LIMIT
    roots=[raw(i) for i in range(10)]
    assert not any(roots[3:])
    trace(roots[2])
    post(roots)
    top_two(roots[2])
    assert all(v<=roots[1].get(q,-1) for q,v in roots[0].items())
    early(roots[1],0)
    early(roots[2],2)
    small(roots)
    cut(roots[1],4)
    cut(roots[1],5)
    print('LINEAR_NONIC_OK')

if __name__=='__main__':
    check()
