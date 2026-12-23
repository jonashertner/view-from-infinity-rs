"""Repeated EW groups at degree eight when B=C=D=0."""
from roots14 import M,profiles,weight,divceil,disc,local,N,K,A,P
from tune14 import cutoff
from itertools import product,combinations
def data(p,rem=False):
 f,g,t=local() if not rem else (local(True),None,None)
 weights=sorted({M*j//i for i in range(1,9) for j in range(i+1)})
 parts=tuple(combinations(range(len(p)),2))
 align=K+5+N-A
 dims=[n for n,r,x in p]
 fees=[N]+[n*(n-1)*K+5*(2*n-1) for n in dims]+[dims[i]*dims[j]*K+5*(dims[i]+dims[j]) for i,j in parts]+[align]*len(p)+[7*n*K+5*(n+5)for n,r,x in p if not x]
 rows=[]
 for u in product(*(profiles(n)for n,r,x in p)):
    v=sum((a*r for a,(n,r,x)in zip(u,p)),())
    limits=[sum(min(h,x) for x in v)for h in weights]

    cc=[1]+[disc(a)for a in u]+[divceil(sum(min(a,b)for a in u[i]for b in u[j]))for i,j in parts]+[int(all(a))for a in u]
    for j in range(9):
        if any(z<weight(f[j],h) for h,z in zip(weights,limits)):continue
        def value(y):
            q=weight(g[j],y)
            return q if y==M else max(q,weight(t[j],y)-y)
        test=cc+[divceil(sum(value(y)for y in a))for a,(_,_,x)in zip(u,p) if not x]
        rows.append((j,test))

 return fees,rows
def cases():
 for n,r in [(6,1),(0,4)]:
    yield tuple(t for t in ((n,1,1),(r,2,1))if t[0]),True
    for a in range(n+1):
        for b in range(r+1):
            if a+b<=5:
                yield tuple(t for t in ((a,1,1),(n-a,1,0),(b,2,1),(r-b,2,0)) if t[0]),False

DUAL=(
    (32, 126, 3, 0, 14, 0, 0),
    (30, 98, 4, 0, 5, 0, 0, 0, 10),
    (8, 27, 0, 0, 2, 0, 2, 1),
    (24, 107, 0, 1, 0, 6, 0, 12, 0, 0, 0, 0, 0),
    (24, 107, 0, 1, 0, 6, 0, 12, 0, 0, 0, 0),
    (16, 59, 6, 3, 0, 0, 4, 4, 0, 0, 0, 0, 4),
    (13, 48, 5, 1, 0, 0, 2, 5, 0, 0, 5, 1),
    (26, 91, 3, 3, 0, 6, 8, 8, 0, 0, 0, 0, 5),
    (19, 64, 3, 1, 0, 2, 7, 5, 0, 0, 8, 2),
    (16, 59, 3, 6, 0, 0, 4, 4, 0, 0, 0, 0, 4),
    (8, 33, 1, 4, 0, 0, 6, 0, 0, 0, 0, 0),
    (24, 107, 1, 0, 0, 6, 12, 0, 0, 0, 0, 0, 0),
    (2, 7, 1, 0),
    (13, 42, 3, 0, 2),
    (1, 2, 0, 1, 0, 2, 0, 0),
    (1, 4, 1, 1, 0, 0, 0, 0),
    (1, 2, 1, 0, 0, 0, 2, 0),
    (5, 16, 3, 0),

)
def check():
 assert P>56*K+75
 out=[]
 for (p,rem),z in zip(cases(),DUAL,strict=True):
    fees,rows=data(p,rem)
    h,*mult=z
    assert h>0 and min(mult)>=0 and len(mult)==len(fees)
    def total(row):
        return sum(a*b for a,b in zip(mult,row,strict=True))
    for s,v in rows:assert s*h<=total(v)
    out.append(40+total(fees)//h)
    print('Blocks G_zero rows sum',p,rem,len(rows),out[-1])
 assert len(out)==18 and max(out)==1850151<=cutoff(K,A)
 print('REPEAT15_EXACT_OK')
if __name__=='__main__':check()
