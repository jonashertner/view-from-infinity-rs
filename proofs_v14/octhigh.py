"""Octic weight-five polar certificates. All arithmetic is exact."""
from collections import defaultdict
from itertools import product
from math import comb
from functools import cache
from flags import A,K,N,P,LIMIT,SCORES,cost
from sweep import stats
from polar import dual
from upper import reduce_row,put,matrix_orders,expansion

FEE=384

@cache
def hist(D,C):
    # Group the mixed exponents by horizontal degree and sum 1,t,t*t.
    B=221 if D==800 else 331
    G=[[0,0,0] for _ in range(5*B+3)]
    out={}
    for t in range(B+1):
        for v in range(min(C,t)+1):
            l=min(v,C-v)
            for j in range(l+1):
                r=G[2*t+v+j-min(2*(t-v)+3*(l-j),2*(C-v)+l-j)]
                r[0]+=1
                r[1]+=t
                r[2]+=t*t
        if t>=B-8:
            out[t]=[tuple(row) for row in G]
    return out

@cache
def stat(D,h,c,L):
    B,C={800:(221,156),1200:(331,234)}[D]
    return stats(D-8*int(h>0),B-h,L,hist(D,C-c)[B-h])

@cache
def cap(D,h,c):
    L={800:610,1200:915}[D]
    n,d,j,_=stat(D,0,0,L)
    m,e,r,slope=stat(D,h,c,L-5)
    assert min(n-m,d-e-8*m,slope)>0
    return 5*N+((n-m)*A*L-K*(d-e-8*m)-N*(j-r)-1)//slope-FEE

def profiles(H,C):
    return [(h,c) for h in range(2,H+1) for c in range(2,min(h+1,C)+1)]

def row(orders,q,d,i):
    z,e,w=q
    height=(8-z-e-w-i)*K+z+2*e+3*w
    mat=list(zip(*(orders[j,*q] for j in range(i,d+1))))
    vals=tuple(min(v+j*(1-m) for j,v in enumerate(V))
               for m in (0,1) for V in mat)
    return height,vals

def start(h0):
    S={(z,e,w):8-z-e-w-int(z+e+w>h0) for z,e,w in product(range(8),range(7),range(2))
       if z+e+w<=7 and z+2*e+3*w<=12 and e+2*w<=6}
    rounds=[]
    while True:
        H=max(map(sum,S))
        C=max(e+2*w for z,e,w in S)
        D=1200 if H<=5 and C<=3 else 800
        lim=min(cap(D,h,c) for h,c in profiles(H,C))
        O=matrix_orders(S,8-h0)
        costs={q:dual(tuple(row(O,q,d,i) for i in range(d+1))) for q,d in S.items()}
        kills=set(q for q,v in costs.items() if v<=lim)
        if not kills:
            print('H0 initial reductions',h0,rounds,sorted(S.items()))
            return S
        rounds.append((len(kills),min(lim-costs[q] for q in kills)))
        S={q:d-int(q in kills) for q,d in S.items() if d or q not in kills}

def add(row,piv):
    r=reduce_row(row,piv)
    if r:
        key=max(r)
        inv=pow(r[key],-1,P)
        piv[key]={i:n*inv%P for i,n in r.items()}

def coeff(S,probe,i,a):
    l,V=probe
    result={}
    for q,n in V.items():
        z,e,w=q
        assert z+2*e+3*w==5
        j=l-z-e-w
        assert j>=0
        if i+j<=S.get(q,-1):
            put(result,(a,j+i,*q),n*comb(j+i,j))
    return result

def pivots(S,L,rels):
    rows=[defaultdict(dict) for _ in range(L)]
    for (z,e,w),d in S.items():
        for i in range(d+1):
            for t,q,c in expansion(z,e,w,i):
                for a in range(L-t):
                    put(rows[a+t][q],(a,i,z,e,w),c)
    piv={}
    for a in range(L):
        for probe in rels:
            for i in range(9-probe[0]):
                add(coeff(S,probe,i,a),piv)
    yield piv.copy()
    for group in rows:
        for equation in group.values():
            add(equation,piv)
        yield piv.copy()

def credit(S,probe,T):
    vals=[]
    for s,piv in enumerate(T):
        miss=hit=s
        for i in range(9-probe[0]):
            for a in range(max(miss,hit-i)):
                if reduce_row(coeff(S,probe,i,a),piv):
                    miss=min(miss,a)
                    hit=min(hit,a+i)
                    break
        vals.append((miss,hit))
    return vals

def remaining(S,piv):
    return [q for q,d in S.items() if any(reduce_row({(0,i,*q):1},piv) for i in range(d+1))]

def walk(S,T,TREE):
    seen=set()
    slacks=[]
    maxroots=0
    def visit(node,rels):
        nonlocal maxroots
        seen.add(node)
        if node==-1:
            rem=remaining(S,next(pivots(S,T,rels)))
            assert all(z+2*e+3*w<=4 or (T==6 and (z,e,w)==(0,1,1))
                       for z,e,w in rem),(T,rem)
            return
        length,probes=TREE[node]
        basis=list(pivots(S,T,rels))
        rem=remaining(S,basis[0])
        H=max(map(sum,rem))
        C=max(e+2*w for z,e,w in rem)
        D=1200 if length>=800 else 800
        orders=[]
        roots=0
        for l,terms,weight,child in probes:
            assert weight>0 and -1<=child<node
            probe=l,{tuple(map(int,q)):n for q,n in terms}
            assert len(probe[1])==len(terms)
            orders.append(credit(S,probe,basis))
            roots+=8-l
            visit(child,rels+[probe])
        maxroots=max(maxroots,roots)
        for h,c in profiles(H,C):
            count,deg,_,_=stat(D,0,0,length)
            m,e,_,sigma=stat(D,h,c,length)
            n=count-m
            d=deg-e-8*m
            L0=610 if D==800 else 915
            m0,_,_,sig0=stat(D,H,C,L0-5)
            sig1=stat(D,h,c,L0-5)[3]
            r=sig1*(count-m0)
            u=n*sig0
            for mode in range(2):
                weights=[p[2] if not mode else max(1,(p[2]*r+u//2)//u) for p in probes]
                summed=[(sum(a*w for (a,b),w in zip(row,weights)),sum(b*w for (a,b),w in zip(row,weights)))
                        for row in zip(*orders)]
                charge=sum(w*((8-l)*K+5) for (l,terms,o,child),w in zip(probes,weights))
                L1=L0+((length-L0)*r+u//2)//u if mode else length
                found=False
                for offset in (0,-3,3,-6,6,-12,12,20,-20,30,-30):
                    q=L1+offset
                    sigma=stat(D,h,c,q)[3]
                    left=n*(q*A-charge)-K*d-FEE*sigma
                    assert min(n,d,sigma,left)>0
                    margins=[]
                    for s,(v,g) in enumerate(summed):
                        w=q+v-g
                        assert 0<w<=q
                        right=N*(stat(D,0,0,w)[2]-stat(D,h,c,w-s)[2]-n*v)
                        margins.append(left-right)
                    if min(margins)>0:
                        slacks.extend(margins)
                        found=True
                        break
                if found:break
            assert found,(T,node,h,c,H,C,length,weights,min(margins))
    visit(len(TREE)-1,[])
    assert seen==set(range(-1,len(TREE)))
    print('Depth cap nodes checks minimum-slack roots',T,len(TREE),len(slacks),min(slacks),maxroots)
    return maxroots

TREE0=[
    (610, ((3, (('120', 1),), 25, -1),)),
    (619, ((4, (('120', 1),), 19, 0),)),
    (659, ((2, (('011', 1),), 18, 1),)),
    (622, ((4, (('011', 1), ('201', 1065353216), ('310', -1)), 22, 2),)),
    (622, ((5, (('011', 1), ('201', -710235478), ('310', -710235478)), 22, 3),)),
    (640, ((3, (('011', 1), ('120', 1), ('201', 1)), 16, 4),)),
    (619, ((4, (('120', 1),), 13, 0),)),
    (668, ((2, (('011', 1),), 17, 6),)),
    (622, ((5, (('011', 1), ('310', 1065353216)), 22, 7),)),
    (640, ((3, (('011', 1), ('120', 1), ('201', 1)), 16, 8),)),
    (647, ((2, (('011', 1),), 15, -1),)),
    (619, ((4, (('011', 1),), 16, 10),)),
    (634, ((2, (('011', 1),), 15, -1),)),
    (633, ((3, (('011', 1),), 16, 12),)),
    (621, ((5, (('011', 1),), 16, 13),)),
    (952, ((6, (('011', 1),), 12, 11), (5, (('011', 1),), 12, 13), (7, (('011', 1),), 1, 14))),
    (622, ((3, (('120', 1),), 22, 15),)),
    (668, ((2, (('011', 1),), 17, 0),)),
    (613, ((4, (('011', 1), ('310', 3)), 16, 17),)),
    (610, ((4, (('011', 1), ('310', 3)), 16, 17),)),
    (953, ((4, (('120', 1),), 1, 16), (6, (('011', 1),), 12, 18), (5, (('011', 1), ('310', 1)), 12, 19))),
    (637, ((3, (('120', 1), ('201', 1)), 16, 20),)),
    (636, ((6, (('011', 1), ('201', 1)), 7, 9), (3, (('120', 1), ('201', 1)), 6, 20), (6, (('201', 1),), 7, 21))),
    (628, ((4, (('120', 1),), 26, 0),)),
    (619, ((4, (('310', 1),), 13, 23),)),
    (668, ((2, (('011', 1),), 17, 24),)),
    (621, ((5, (('011', 1), ('310', 1)), 16, 25),)),
    (621, ((4, (('120', 1), ('310', 4)), 5, 20), (5, (('011', 1), ('310', 1)), 8, 25), (7, (('011', 1),), 3, 26))),
    (637, ((3, (('120', 1), ('201', 1)), 16, 27),)),
    (622, ((4, (('120', 1), ('310', 4)), 11, 22), (6, (('201', 1),), 11, 28))),
    (668, ((2, (('011', 1),), 17, 24),)),
    (622, ((5, (('011', 1), ('310', 1065353216)), 22, 30),)),
    (640, ((3, (('011', 1), ('120', 1), ('201', 1)), 16, 31),)),
    (619, ((4, (('310', 1),), 13, -1),)),
    (648, ((3, (('120', 1),), 17, 33),)),
    (610, ((3, (('120', 1), ('201', 2)), 25, 34),)),
    (628, ((4, (('120', 1), ('201', 2)), 26, 35),)),
    (668, ((2, (('011', 1),), 17, 36),)),
    (621, ((5, (('011', 1), ('201', 1), ('310', -1)), 16, 37),)),
    (622, ((6, (('011', 1), ('201', 1)), 11, 32), (6, (('201', 1),), 11, 38))),
    (622, ((5, (('120', 1), ('310', 2)), 22, 39),)),
    (622, ((6, (('011', 1), ('201', 1), ('310', -1)), 11, 5), (6, (('120', 1),), 11, 40))),
    (622, ((5, (('120', 1), ('310', 2)), 22, 29),)),
    (633, ((6, (('011', 1), ('201', 1), ('310', -1)), 11, 5), (5, (('120', 1), ('310', 2)), 5, 29), (7, (('011', 1),), 1, 41), (6, (('120', 1),), 2, 42))),
    (622, ((5, (('120', 1),), 23, 23),)),
    (622, ((4, (('310', 1),), 17, 44),)),
    (665, ((2, (('011', 1),), 17, 45),)),
    (622, ((5, (('011', 1), ('201', -710235478), ('310', -710235478), ('500', 710235478)), 20, 46),)),
    (647, ((3, (('011', 1), ('120', 1), ('201', 1)), 15, 47),)),
    (647, ((2, (('011', 1),), 15, -1),)),
    (616, ((4, (('011', 1),), 16, 49),)),
    (640, ((3, (('011', 1), ('201', 1)), 16, 50),)),
    (639, ((3, (('201', 1),), 19, -1),)),
    (668, ((2, (('011', 1),), 17, 52),)),
    (621, ((5, (('011', 1), ('201', 1)), 16, 53),)),
    (622, ((6, (('011', 1), ('201', 1)), 11, 51), (6, (('201', 1),), 11, 54))),
    (621, ((3, (('120', 1),), 16, 55),)),
    (622, ((5, (('120', 1),), 20, 56),)),
    (663, ((2, (('011', 1),), 17, 23),)),
    (616, ((4, (('011', 1), ('310', -1)), 15, 58),)),
    (647, ((3, (('011', 1), ('120', 1), ('201', 1)), 15, 59),)),
    (616, ((4, (('011', 1), ('310', -1)), 10, 58),)),
    (637, ((3, (('011', 1), ('120', 1), ('201', 1)), 13, 61),)),
    (626, ((5, (('011', 1), ('201', 1)), 15, 62),)),
    (622, ((6, (('011', 1), ('201', 1)), 10, 60), (6, (('201', 1),), 10, 63))),
    (622, ((4, (('310', 1),), 17, 23),)),
    (665, ((2, (('011', 1),), 17, 65),)),
    (647, ((3, (('011', 1), ('120', 1), ('201', 1)), 15, 66),)),
    (626, ((5, (('011', 1), ('201', 1), ('310', -1), ('500', -3)), 15, 67),)),
    (629, ((5, (('120', 1), ('310', 2)), 10, 39), (4, (('120', 1), ('310', 2)), 6, 57), (5, (('120', 1), ('500', -2)), 4, 64), (6, (('201', 1),), 6, 68))),
    (622, ((5, (('120', 1), ('310', 2), ('500', 4)), 20, 69),)),
    (622, ((6, (('011', 1), ('201', 1), ('310', -1)), 10, 48), (6, (('120', 1),), 10, 70))),
    (622, ((5, (('500', 1),), 10, 43), (7, (('011', 1),), 10, 71))),
    (622, ((6, (('120', 1), ('310', 2)), 20, 72),)),
]

TREE2=[
    (622, ((3, (('120', 1),), 22, -1),)),
    (616, ((4, (('120', 1),), 11, 0),)),
    (649, ((4, (('120', 1),), 16, 0), (5, (('120', 1),), 16, 1))),
    (648, ((3, (('120', 1), ('201', 1)), 14, 2),)),
    (628, ((4, (('120', 1), ('310', 6)), 11, 3),)),
    (616, ((6, (('120', 1), ('310', 2)), 11, 4),)),
]

def check():
    from mixed import data
    for D,h,c,L in ((800,4,3,617),(1200,5,3,916)):
        B,C={800:(221,156),1200:(331,234)}[D]
        assert stat(D,h,c,L)[:3]==data(D-8,B-h,C-c,L)
    assert min(cap(800,h,c) for h,c in profiles(8,6))>=4*N
    assert min(cap(800,h,c) for h,c in profiles(7,6) if (h,c)!=(7,6))>=5*N
    assert cap(1200,7,6)==1319627>=5*N
    S0,S1,S2=map(start,range(3))
    ceilings={'000':8,'001':7,'010':7,'011':5,'020':5,'100':7,'101':5,
              '110':5,'120':3,'200':5,'201':3,'210':4,'300':4,'310':2,'400':2,'500':0}
    assert S1=={tuple(map(int,q)):d for q,d in ceilings.items()}
    ceilings.update({'011':6,'020':6,'101':6,'110':6,'200':6,'210':3,'300':3})
    del ceilings['500']
    assert S2=={tuple(map(int,q)):d for q,d in ceilings.items()}
    assert all(S1.get(q,-1)>=d for q,d in S0.items())
    roots=max(walk(S1,8,TREE0),walk(S2,6,TREE2))
    assert roots==12
    for a in SCORES:
        price=cost(8,1200,K,a)+12
        assert price<LIMIT
        print('Octic polar price',a,price,LIMIT-price)
    print('OCTHIGH_EXACT_OK')

if __name__=='__main__':
    check()
