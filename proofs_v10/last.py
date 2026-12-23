"""The final H=4 quadratic (E,W) degree family."""
from flags import A,K,N,P
from polar import row,dual,E2,Z4,budget
from upper import expansion, reduce_row
from collections import defaultdict

D=(2,1,0)
M=N-A
LIMIT=1257200

def matrix(sup,s,case):
    equations=defaultdict(dict)
    for (z,e,w),d in sup.items():
        for i in range(d+1):
            for t,q,c in expansion(z,e,w,i):
                for a in range(s-t):
                    equations[a+t,*q][a,i,z,e,w]=c
    piv={}
    for a in range(s):
        if sup[Z4]:
            equations['a',a]={(a,3,*E2):1,(a,1,*Z4):2}
        if case==1:
            equations['g',a]={(a,2,*E2):1,(a,0,*Z4):6}
        if case==2:
            equations['h',a]={(a,2,*E2):1,(a,0,*Z4):2,(a,1,*D):1}
    for r in equations.values():
        v=reduce_row(r,piv)
        if v:
            l=max(v)
            piv[l]={i:c*pow(v[l],-1,P)%P for i,c in v.items()}
    return piv

def test(a,e,d):
    sup={(0,0,0):7,(0,0,1):6,(0,1,0):6,(1,0,0):6,
         E2:e,(1,0,1):4,(1,1,0):4,(2,0,0):4,(3,0,0):3,Z4:a}
    if d>=0:sup[D]=d
    case=1 if a and d==-1 else 2 if not a and e==2 and d==1 else 0
    V=defaultdict(lambda:[0])
    for s in range(1,8):
        p=matrix(sup,s,0)
        def order(*terms):
            return next((b for b in range(s) if reduce_row(
                {(b,j,*q):c for j,q,c in terms},p)),s)
        if case==1:
            assert order((1,Z4,1))>=int(s>=2)+int(s>=6)+int(s>=7)
            assert order((2,E2,1),(0,Z4,6))>=int(s>=3)+int(s>=5)
        if case==2:
            assert order((0,Z4,1))>=int(s>=1)+int(s>=5)+int(s>=7)
            assert order((2,E2,1),(0,Z4,2),(1,D,1))>=int(s>=3)+int(s>=4)
        if case:p=matrix(sup,s,case)
        for q in [D,Z4,E2]:
            for j in range(sup.get(q,-1)+1):
                V[j,*q].append(order((j,q,1)))
    rows=tuple(row(V,q,sup[q],j) for q in [D,Z4,E2] if q in sup for j in range(sup[q]+1))
    value=dual(rows)
    if case==1:
        assert 2*K+4+2*N+3*K+4<LIMIT
        assert all(V[0,*Z4][s]>=int(s>=1)+int(s>=4) for s in range(8))
        assert all(V[1,*Z4][s]>=int(s>=2)+int(s>=6)+int(s>=7) for s in range(8))
        value=min(value,2*K+4+2*(3*K+4+M))
    if case==2:
        assert 2*(3*K+4)+3*K+4<LIMIT
    print('Z4 E2 Z2E degrees, additional identity, capped price',a,e,d,case,value)
    assert value<=LIMIT

if __name__=='__main__':
    assert budget(4,2)>=LIMIT
    for a,e in [(0,0),(0,1),(0,2),(1,3)]:
        for d in (-1,0,1):
            test(a,e,d)
    print('LAST_EXACT_OK')
