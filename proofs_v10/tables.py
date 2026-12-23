"""All figures use exact arithmetic. Every column is a separate full-list alternative."""
from csv import writer
from itertools import product
from sys import argv
import flags
import sweep as wide
import pivot
from prices import fallback
N = 262144
KLO, KHI = 131272, 134920
LIMIT = 269648998068151729
CHECKS = (7065, 7068, 7070, 7072, 7100)
SCORES = dict(enumerate((
    178808, 178798, 178789, 178779, 178769, 178759, 178750, 178740, 178730,
    178721, 178711, 178701, 178692, 178682, 178672, 178663, 178653, 178643,
    178634, 178624, 178614, 178605, 178595, 178585, 178576, 178566, 178556,
    178547, 178537, 178527, 178518, 178508, 178498, 178489, 178479, 178469
), 7065))
CAPS = tuple((b,r,c,w) for b,r,c,w in product(
    range(5,31),range(4,13),range(2,7),range(1,5)) if 2*w <= c and 2*c-w <= r <= b+c)

def check_score(cb,a):
    assert (a-1)**12800 < (1 << (18*12800-cb)) < a**12800

def unconditional(b,w,k,a):
    if b==5:return flags.bound(k,a)
    if b==6:return flags.cost(6,800,k,a) if w>=2 else flags.cost(6,800,k,a)+23*(N*(k+1))**3//a**3
    if b==7:
        if w>=2:return flags.cost(7,800,k,a)
        return max(1+flags.cost(7,4800,k,a),pivot.bound(k,a))
    if b==8 and w>=2:return flags.cost(8,1204,k,a)+4 if w==2 else flags.cost(8,800,k,a)
    if b==9 and w==3:return flags.cost(9,800,k,a)
    return fallback(b,k,a)

def row(cb,k):
    a=SCORES[cb]
    assert 3*a>N+2*k and k+1<a
    vals=dict(score_cb=cb,A=a,h=k-131071,k=k,incidence_slack=3*a-N-2*k)
    for b in range(5,31):
        full=unconditional(b,1,k,a)
        if b<=7:
            assert full<LIMIT
        else:
            assert full>LIMIT
        vals['all_'+str(b)]=full
        vals['slack_all_'+str(b)]=LIMIT-full
        if b in (7,8,9):
            for w in range(2 if b<9 else 3,4):
                val=unconditional(b,w,k,a)
                assert val<LIMIT
                col='b'+str(b)+'_W'+str(w)
                vals[col]=val
                vals['slack_'+col]=LIMIT-val
        if b==6:
            cubic=unconditional(6,3,k,a)
            assert cubic<LIMIT
            vals['quadratic_or_cubicW6']=cubic
            vals['slack_quadratic_or_cubicW6']=LIMIT-cubic
        if b>5:
            conditional=wide.bound(b,k,a)
            assert conditional<LIMIT
            vals['site_test_'+str(b)]=conditional
            vals['slack_site_test_'+str(b)]=LIMIT-conditional
    return vals

def lookup(cb,h,b,r,c,w):
    assert cb in SCORES and 201<=h<=3849 and (b,r,c,w) in CAPS
    k=131071+h
    a=SCORES[cb]
    check_score(cb,a)
    print('cb h b r c w A',cb,h,b,r,c,w,a)
    val=unconditional(b,w,k,a)
    print('Exact W degree, unrestricted price and slack',val,LIMIT-val)
    if b>5:
        val=wide.bound(b,k,a)
        print('If site test passes, price and slack',val,LIMIT-val)

def tables():
    assert len(CAPS)==1202 and max(w for *_,w in CAPS)==3
    assert set(b for b,*_ in CAPS)==set(range(5,31))
    assert len(SCORES)==36 and tuple(SCORES[c] for c in CHECKS)==flags.SCORES
    for cb,a in SCORES.items():
        check_score(cb,a)
    for file,rows in (('grid.csv',product(CHECKS,range(KLO,KHI+1))),
                       ('centibits.csv',((cb,KHI) for cb in SCORES))):
        with open(file,'w',encoding='ascii',newline='') as f:
            out=writer(f,lineterminator='\n')
            out.writerow(row(7065,KHI))
            for cb,k in rows:
                v=row(cb,k)
                out.writerow(v.values())
                if file=='centibits.csv' and cb in CHECKS:
                    print('cb A k',cb,SCORES[cb],k)
                    for key in ['all_5','quadratic_or_cubicW6','all_6','all_7','b8_W2','b8_W3','b9_W3','site_test_30','all_30']:
                        print(key,v[key],'slack',LIMIT-v[key])
    print('Scores heights shapes represented',len(CHECKS),KHI-KLO+1,len(CAPS),
          len(CHECKS)*(KHI-KLO+1)*len(CAPS))
    print('Allowance fixed at 70.65. The columns are alternatives.')
    print('TABLES_EXACT_OK')

if __name__=='__main__':
    if len(argv)>1:
        lookup(*map(int,argv[1:]))
    else:
        tables()
