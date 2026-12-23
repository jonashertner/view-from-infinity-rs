"""Flag lengths on the complement of the graph of a repeated rational root."""
from rank12 import BOX12, correction, rank, N, K, A
from ewres import CEIL, BASE, ADDED, F, D, G, reduce_row, pivots
from nine import assign
from functools import cache

V4=('00000','10000','21000','21100','32110','43211','54321','54322','65432','76543')
V5=('000000','100000','210000','211000','321100','432111','543211','543221','654332','765433')
# (j, trace agrees, H) -> scale, constant, content, discriminant, trace, cross.
CERT={
    (3,1,3): (1, 10598571522, 1702650456, 0, 0, 34392418) ,
    (3,1,4): (7, 74532025848, 11919402766, 0, 0, 200320562) ,
    (3,1,5): (1, 10698692072, 1702889035, 0, 0, 22562138) ,
    (3,0,3): (3, 29997365399, 4110453485, 381328036, 1858217450, 0) ,
    (3,0,4): (1, 10035339963, 1368145209, 128798036, 617559254, 0) ,
    (3,0,5): (1, 10073333509, 1366040318, 130570186, 615620998, 0) ,
    (2,0,3): (2, 20465582278, 2781401026, 644185351, 848844973, 0) ,
    (2,0,4): (2, 20519266582, 2802895906, 655090663, 837623917, 0) ,
    (2,0,5): (2, 20575578048, 2825450350, 666533991, 825848377, 0) ,
    (2,1,3): (1, 11269298928, 1100707886, 0, 0, 0) ,
    (2,1,4): (3, 33902623624, 3319691978, 0, 0, 0) ,
    (2,1,5): (3, 34002024493, 3338091656, 0, 0, 0) ,
    (0,1,3): (1, 10131873361, 1491618291, 0, 0, 0) ,
    (0,1,4): (1, 10169778697, 1491302547, 0, 0, 0) ,
    (0,1,5): (1, 10209543335, 1490970864, 0, 0, 0) ,
}
D0,X,Y,T,_=BOX12
base=679

def physical():
    for d,rows in ((4,V4),(5,V5)):
        for h in (0,1):
            S={q:j+int(h and sum(q)==1) for q,j in CEIL.items()}
            S[F]=d
            S[G]=4
            rels=[BASE]
            if d==5:
                rels+=ADDED
                S[D]=0
            for s,pv in enumerate(pivots(S,9-h,rels)):
                for i,b in enumerate(map(int,rows[s])):
                    for l in range(b):
                        assert not reduce_row({(l,i,*F):1},pv),(d,h,s,i,l)
            print('Physical rows',d,h,'OK')

@cache
def info(H,L):
    n,d,j,_=rank((D0,X,Y,T,L))
    b,f,_,_=rank((D0-9,X-H,Y-3,T-5,L))
    co=[rank((D0-9,X-H,Y-3,T-5,L-s)) for s in range(10)]
    return n-b,d-f-9*b,[j-z[2]+70000000 for z in co],co[0][3]

def test(j,aligned,H):
    den,const,beta,ds,ts,cs=CERT[j,aligned,H]
    assert den>0 and min(const,beta,ds,ts,cs)>=0
    assert not aligned or ts==0
    assert j or ds==ts==cs==0
    gap=86 if j==0 else 62 if j==2 or aligned else 30
    r=5-j if j else 4
    n,d,small,sl=info(H,base)
    n1,d1,big,s2=info(H,base+gap)
    assert (n,d)==(n1,d1) and n>0 and d>0
    assert sl<=s2
    assert beta*r>=n*gap*den+ts+j*cs
    if j:
        assert beta>=(2*j-1)*ds+ts+cs
    rows=V5 if j else V4
    trials=0
    for s,row in enumerate(rows):
        v=list(map(int,row))
        assert all(0<=x-y<=1 for x,y in zip(v,v[1:]))
        for c in range(v[-1],s+1):
            for a in range(2):
                u=[max(0,x-c) for x in v[r*a:r*a+j+1]]
                if min(u)>0:
                    continue
                if aligned and j and not a and u[j-1]:
                    continue
                disc=assign(j,u) if j else 0
                tr=a*u[j-1] if j else 0
                cross=a*min(i+x for i,x in enumerate(u))
                assert den*(small if a else big)[s]<=const+beta*c+ds*disc+ts*tr+cs*cross
                trials+=1
    fee=12*3000000000+432*s2
    slack=den*(n*(A*base+gap*(A-K))-d*K-fee)
    slack-=const*N+beta*((7-j-r)*K+5)+K*(ds*j*(j-1)+ts+j*cs)
    assert slack>0
    print('Residual degree, equal mean, H, rows, dimension slack at least',j,aligned,H,trials,slack//den)

def check():
    physical()
    for l in (679,709,741,765):
        v,u=correction(9,5,3,5,(D0,X,Y,T,l))
        assert v<=70000000 and u<=3000000000
        print('Nonic corrections',l,v,u,flush=True)
    assert len(CERT)==15
    for j,h in ((0,1),(2,0),(2,1),(3,0),(3,1)):
        for H in (3,4,5):
            test(j,h,H)
    print('REPEATED_ROOT_OK')

if __name__=='__main__':
    check()
