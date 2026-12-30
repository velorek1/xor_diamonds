"""Finite vertex check for the modular XOR component law. Python 3.9+."""
from itertools import product
from functools import lru_cache

SIDES = ((0,1),(2,3),(0,2),(1,3))
SIGNS = (1,-1,-1,1)
OFF = tuple(product(range(3),repeat=2))

def windows(d, values):
    out = set()
    for t in values:
        out.update([(0,t,t,0),(t,0,0,t)])
        for a,c in [(0,t),(1,t),(t,0),(t,-1)]:
            out.add((a,a-1,c,c+1))
            out.add((a,c,a-1,c+1))
    return {tuple(v%d for v in w) for w in out}

def xy(k,i,j):
    return (i if k%2 else -1-i, j if k//2 else -1-j)

def check(d,values):
    @lru_cache(None)
    def patch(w):
        r,seed = {},set()
        for k,t in enumerate(w):
            if t is None:
                continue
            for i,j in OFF:
                r[xy(k,i,j)] = (t+SIGNS[k]*(i^j))%d
            if t==0:
                seed.add(xy(k,0,0))
        s = seed.copy()
        q = list(s)
        for x,y in q:
            for i,j in product((-1,0,1),repeat=2):
                p = x+i,y+j
                if r.get(p)==0 and p not in s:
                    q.append(p)
                    s.add(p)
        e = h = 0
        for x,y in s:
            for i,j in [(0,1),(0,-1),(1,0),(-1,0)]:
                e += r.get((x+i,y+j)) in (1,d-1)
            for i in [-1,1]:
                h += ((x+i,y+1) in s and r.get((x+i,y)) ==
                      r.get((x,y+1)) == i%d)
        return s,(len(s),e,h)

    cases = windows(d,values)
    if d <= 13:
        # Enumerate four independent entries, bypassing the templates.
        expected = set()
        for a,b,c,e in product(range(d), repeat=4):
            if 0 not in (a,b,c,e):
                continue
            if ((a==e and b==c) or
                (b==(a-1)%d and e==(c+1)%d) or
                (c==(a-1)%d and e==(b+1)%d)):
                expected.add((a,b,c,e))
        assert cases==expected, ("coverage", d, sorted(expected-cases)[:3])
    for w in cases:
        def sub(ids):
            return patch(tuple(v if k in ids else None for k,v in enumerate(w)))
        singles = [sub([k]) for k in range(4)]
        for k,(sites,_) in enumerate(singles):
            diag = {xy(k,i,i) for i in range(3)} if w[k]==0 else set()
            assert sites==diag
        pred = [sum(a[i] for s,a in singles) for i in range(3)]
        union = set()
        for a,b in SIDES:
            if w[b]==0:
                a,b=b,a
            eligible = w[a]==0 and w[b] in (1,d-1)
            active = eligible and (w[b]+SIGNS[b])%d==0
            s,obs = sub([a,b])
            want = singles[a][0] | singles[b][0]
            if active:
                want.update((xy(b,0,1),xy(b,1,0)))
            assert s==want,(w,a,b,s,want)
            union.update(s)
            for i,v in enumerate((2*active, int(eligible)+7*active, int(active))):
                assert obs[i]==singles[a][1][i]+singles[b][1][i]+v,(w,a,b,obs)
                pred[i]+=v
        shared = w in [(0,1,1,0),(d-1,0,0,d-1)]
        if shared:
            pred = [x-y for x,y in zip(pred,(4,12,1))]
        s,obs = patch(w)
        assert s==union and tuple(pred)==obs,(w,pred,obs)
    return len(cases)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    for d in (5,7,9,11,13,1009):
        print(d,check(d,range(d)),"distinct windows")
    print("All checks passed")
