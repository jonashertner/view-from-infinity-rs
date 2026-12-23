"""Exact full-list alternatives for static equations."""
from csv import writer
from functools import cache
from itertools import product
from sys import argv
import tables12 as old
from tables12 import CHECKS,SCORES,LIMIT,KLO,KHI,CAPS,check_score
import curve13,cone13
import align13,ewseven,pair13,sq13
from rank13 import PRICE,WIDEPRICE
from flags import cost
from sensitiv import height
from flow import total
from isolated import maximum,isolate

@cache
def frontier(a):
    out=align13.schedule(a).copy()
    out[pair13.PAT]=3849
    out[ewseven.PAT]=max(out[ewseven.PAT],height(5,a,ewseven.threshold))
    assert len(out)==55 and min(out.values())>=201
    return out

@cache
def square(a,simple):
    pts=traces(simple)
    return height(5,a,lambda k,A:sq13.test(pts,k,A))

@cache
def traces(simple):
    return sq13.verify(simple)

def linear(k,a):
    return max(WIDEPRICE,cost(10,800,k,a)+18,total(10,k,a,4),total(10,k,a,5))

def full(cb,k,w):
    a=SCORES[cb]
    if w==1:
        if k-131071<=min(frontier(a).values()):
            return linear(k,a)
        return old.unconditional(10,1,k,a)
    if w==2:
        return PRICE
    assert w==3
    return old.cubic(10,k,a)

@cache
def end(a):
    return [maximum(30,KHI,a,j) for j in (True,False)]

def row(cb,k):
    vals=old.row(cb,k)
    a=SCORES[cb]
    p=frontier(a)
    cut=min(p.values())
    def put(key,val):
        vals[key]=val
        vals['slack_'+key]=LIMIT-val
    vals.update(h10=cut,patterns_at_max=sum(h==3849 for h in p.values()),
                patterns_paid=sum(h>=k-131071 for h in p.values()),
                h_sq8_U_simple=square(a,True),h_sq8_U_double=square(a,False))
    put('linear10_test',linear(k,a))
    put('b11_r5_noEW',cone13.value(11,k,a,5))
    put('b30_r4_c0_lam8',cone13.value(30,k,a,4,0,8))
    for name,special in (('b30_curve',False),('b30_linear_curve',True)):
        d,H,cost=curve13.general(30,k,a,special)
        vals[name+'_degree']=d
        vals[name+'_H']=H
        put(name,cost)
    packs=[full(cb,k,w) for w in (1,2,3)]
    for i,z in enumerate(packs,1):
        put('b10_W'+str(i),z)
    put('all_10',max(packs))
    for tag,d,mode in zip(('any','transverse'),end(a),(True,False)):
        vals['b30_Q_'+tag+'_degree']=d
        put('b30_Q_'+tag,isolate(30,k,a,d,mode))
        assert vals['slack_b30_Q_'+tag]>=0
    assert max(packs[1:])<=LIMIT and linear(k,a)<=LIMIT
    assert (vals['slack_all_10']>=0)==(k-131071<=cut)
    return vals

def lookup(cb,h,b,r,c,w):
    assert cb in SCORES and 201<=h<=3849 and (b,r,c,w) in CAPS
    if b!=10:
        old.lookup(cb,h,b,r,c,w)
        if w==1 and r==5 and b>=11:
            v=cone13.value(b,131071+h,SCORES[cb],5)
            print('Conditional on EW absent',v,LIMIT-v)
        return
    k=131071+h
    a=SCORES[cb]
    check_score(cb,a)
    x=full(cb,k,w)
    if w==1 and r<=4:
        x=min(x,total(10,k,a,4))
    print('cb h b r c w A',cb,h,b,r,c,w,a)
    print('Bound signed slack',x,LIMIT-x)
    if w==1:
        print('Unrestricted last certified height',min(frontier(a).values()))
        print('If an EW test applies',linear(k,a),LIMIT-linear(k,a))
        if r==5:
            print('Without EW',total(10,k,a,5),LIMIT-total(10,k,a,5))

def main():
    assert len(CAPS)==1202 and max(w for *_,w in CAPS)==3
    assert len(SCORES)==36 and tuple(SCORES[c] for c in CHECKS)==old.flags.SCORES
    for cb,a in SCORES.items():
        check_score(cb,a)
    with open('patterns.csv','w',encoding='ascii',newline='') as f:
        out=writer(f,lineterminator='\n')
        out.writerow(['score_cb','A','EW_Y_degree','groups_degree_times_multiplicity','last_h'])
        for cb,a in SCORES.items():
            for p,h in sorted(frontier(a).items()):
                out.writerow([cb,a,sum(i*j for i,j in p),' '.join(str(i)+'x'+str(j) for i,j in p),h])
    for file,rows in (('grid.csv',product(CHECKS,range(KLO,KHI+1))),
                       ('centibits.csv',((cb,KHI) for cb in SCORES))):
        with open(file,'w',encoding='ascii',newline='') as f:
            out=writer(f,lineterminator='\n')
            out.writerow(row(7065,KHI))
            for cb,k in rows:
                v=row(cb,k)
                out.writerow(v.values())
                if file=='centibits.csv' and cb in CHECKS:
                    u=row(cb,131071+v['h10'])
                    print('cb A h_end price slack patterns_max',cb,v['A'],v['h10'],u['all_10'],u['slack_all_10'],v['patterns_at_max'])
                    for key in ('all_9','b10_W2','b10_W3','linear10_test','all_10','all_30','b30_Q_any','b30_Q_transverse'):
                        print(key,v[key],'slack',v['slack_'+key])
    print('Grid rows, cap tuples grouped per row',len(CHECKS)*(KHI-KLO+1),len(CAPS))
    print('The fixed 70.65 allowance is used throughout. Columns are alternatives.')
    print('TABLES13_EXACT_OK')

if __name__=='__main__':
    if len(argv)>1:lookup(*map(int,argv[1:]))
    else:main()
