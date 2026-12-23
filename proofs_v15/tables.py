"""Whole-list alternatives and sufficient height schedules for v15."""
from csv import writer
from functools import cache
from itertools import product
from sys import argv
import tables14 as v14
import global15,groups15,center15,extra15
import tables12 as old
import tables13 as v13
import sep14 as sep, large14
from tables13 import CHECKS,SCORES,LIMIT,KLO,KHI,CAPS,check_score,cone13,total,ewseven,sq13
import clusters14 as cl, component14, polar14, group13, gcd13, pair14, tune14

def cutoff(k,a):
    return max(pair14.cutoff(k,a),tune14.cutoff(k,a))

def reach(a,target):
    lo,hi=200,3850
    def passes(h):
        k=131071+h
        return target(k,a)<=cutoff(k,a)
    while hi-lo>1:
        mid=(hi+lo)//2
        if passes(mid):lo=mid
        else:hi=mid
    assert lo==200 or passes(lo)
    assert hi==3850 or not passes(hi)
    return lo

@cache
def frontier(a):
    out=v14.frontier(a).copy()
    for p,end in groups15.schedule(a).items():
        out[p]=max(out[p],end)
    for p,end in extra15.schedule(a).items():
        out[p]=max(out[p],end)
    # Nonzero affine via split15. Zero affine via center15, light14,
    # polar14, roots14 and repeat15.
    for p in (((8,1),), ((6,1),(1,2)), ((4,2),)):
        out[p]=max(out[p],centered(a,True))
    assert all(out[p]>=h for p,h in v14.frontier(a).items())
    return out

@cache
def square(a,simple):
    return 3849

@cache
def irred_data(d):
    return [row for h in range(3) if gcd13.residual(h)[gcd13.F]>=d
            for stage in gcd13.steps(d,h) for row in stage]

@cache
def irred(a,d):
    return reach(a,lambda k,a:gcd13.bound(irred_data(d),k))

@cache
def centered(a,degenerate):
    return center15.endpoint(a) if degenerate==True else 3849

@cache
def support(b):
    return component14.price(b,KHI,min(SCORES.values()),0,0) if b==10 else component14.price(b,KHI,min(SCORES.values()),b-2,b-3)

def linear(k,a):
    return max(pair14.PRICE,tune14.PRICE,v13.linear(k,a))

def full(cb,k,w):
    a=SCORES[cb]
    if w==1 and k-131071<=min(frontier(a).values()):
        return linear(k,a)
    return v13.full(cb,k,w)

def row(cb,k):
    vals=v13.row(cb,k)
    a=SCORES[cb]
    p=frontier(a)
    cut=min(p.values())
    def put(key,val):
        vals[key]=val
        vals['slack_'+key]=LIMIT-val
    vals.update(h10=cut,patterns_at_max=sum(h==3849 for h in p.values()),
                patterns_paid=sum(h>=k-131071 for h in p.values()),
                h_sq8_U_simple=square(a,True),h_sq8_U_double=square(a,False),
                cut14=cutoff(k,a),h_sq8_zeroU_cd=centered(a,False),h_sq8_zeroU_c=centered(a,True),h_sq8_zeroU_D=centered(a,2),
                h_irred_7=irred(a,7),h_irred_8=irred(a,8))
    for b in (10,30):
        put('component_support_'+str(b),support(b))
    put('linear10_test',linear(k,a))
    put('b10_W1',full(cb,k,1))
    put('all_10',max(full(cb,k,w) for w in (1,2,3)))
    for b in range(11,31):
        hi,price=sep.uniform(a,b)
        vals['h'+str(b)]=hi
        assert 201<=hi<=3849 and price<=LIMIT
        if k-131071<=hi:
            put('all_'+str(b),price)
    vals['h_common']=min(vals['h'+str(b)] for b in range(10,31))
    put('all_degrees',max(vals['all_'+str(b)] for b in range(5,31)))
    assert (vals['slack_all_degrees']>=0)==(k-131071<=vals['h_common'])
    for b,r in ((10,5),(30,4),(30,5),(30,6),(30,12)):
        choices=[sep.limit(t,a,k) for t in sep.TRIALS if t[:2]==(b,r)]
        if (b,r) in large14.BIG:
            choices.append(large14.cap(b,r,k,a))
        vals['M_eta_'+str(b)+'_'+str(r)]=min(sep.N,max(choices))
    for b,r in ((21,4),(23,4),(25,4),(28,5),(30,4),(30,5),(30,6)):
        hi,fee=global15.endpoint(b,r,a)
        key='affine_coprime_'+str(b)+'_'+str(r)
        vals['last_'+key]=hi
        if hi>=k-131071:put(key,fee)
        else:
            vals[key]=''
            vals['slack_'+key]=''
    assert linear(k,a)<=LIMIT
    assert (vals['slack_all_10']>=0)==(k-131071<=cut)
    return vals

def lookup(cb,h,b,r,c,w):
    assert cb in SCORES and 201<=h<=3849 and (b,r,c,w) in CAPS
    if b>=11:
        a=SCORES[cb]
        end,price=sep.uniform(a,b)
        print('All-shape last certified height',end)
        if h<=end:
            print('Bound signed slack',price,LIMIT-price)
            return
        rows=[sep.end(b,j,*sep.ROWS[b,j][1:],a) for j in range(4 if b>20 else 5,r+1)]
        if rows and h<=min(x[0] for x in rows):
            print('Cap-specific whole-list bound signed slack',price,LIMIT-price)
            return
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
        out.writerow(['score_cb','A','EW_Y_degree','groups_degree_times_multiplicity','last_h','v14_last_h'])
        for cb,a in SCORES.items():
            for p,h in sorted(frontier(a).items()):
                out.writerow([cb,a,sum(i*j for i,j in p),' '.join(str(i)+'x'+str(j) for i,j in p),h,v14.frontier(a)[p]])
    for file,rows in (('grid.csv',product(CHECKS,range(KLO,KHI+1))),
                       ('centibits.csv',((cb,KHI) for cb in SCORES))):
        with open(file,'w',encoding='ascii',newline='') as f:
            out=writer(f,lineterminator='\n')
            out.writerow(row(7065,KHI))
            for cb,k in rows:
                a=SCORES[cb]
                v=row(cb,k)
                out.writerow(v.values())
                if file=='centibits.csv' and cb in CHECKS:
                    u=row(cb,131071+v['h10'])
                    print('cb A h_end price slack patterns_max',cb,v['A'],v['h10'],u['all_10'],u['slack_all_10'],v['patterns_at_max'])
                    print('sq8 nonzero U simple,double, zero U cd,c only,constant D, irreducible seven,eight',square(a,True),square(a,False),centered(a,False),centered(a,True),centered(a,2),irred(a,7),irred(a,8))
                    low=row(cb,131071+v['h_common'])
                    print('through 30 last h, upper, slack',low['h_common'],low['all_degrees'],low['slack_all_degrees'])
                    print('M_eta ceilings at K',*(v[key] for key in v if key.startswith('M_eta_')))
                    print('Open at max',[(pat,h) for pat,h in sorted(frontier(a).items()) if h<3849])
                    for key in ('all_9','b10_W2','b10_W3','linear10_test','all_10','all_30','b30_Q_any','b30_Q_transverse'):
                        print(key,v[key],'slack',v['slack_'+key])
    print('Grid rows, cap tuples grouped per row',len(CHECKS)*(KHI-KLO+1),len(CAPS))
    print('The fixed 70.65 allowance is used throughout. Columns are alternatives.')
    print('TABLES15_EXACT_OK')

if __name__=='__main__':
    if len(argv)>1:lookup(*map(int,argv[1:]))
    else:main()
