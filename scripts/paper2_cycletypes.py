from itertools import product
for N in [4,8,9,16,25]:
    types=set()
    pts=[(x,y) for x in range(N) for y in range(N)]
    for a,b,c,d in product(range(N),repeat=4):
        if (a*d-b*c)%N!=1: continue
        seen=set(); lens=[]
        for p in pts:
            if p in seen: continue
            q=p; L=0
            while True:
                seen.add(q); q=((a*q[0]+b*q[1])%N,(c*q[0]+d*q[1])%N); L+=1
                if q==p: break
            lens.append(L)
        types.add(tuple(sorted(lens)))
    print(N,len(types),flush=True)
