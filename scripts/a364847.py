import sys
from math import gcd
def N(m): return sum(1 for x in range(m) if (x*x-1)%m==0)
def formula(n): return sum(d*N(n//d) for d in range(1,n+1) if n%d==0)
def count(n):
    idx={}; mats=[]
    for a in range(n):
     for b in range(n):
      for c in range(n):
       for d in range(n):
        if (a*d-b*c-1)%n==0: idx[(a,b,c,d)]=len(mats); mats.append((a,b,c,d))
    par=list(range(len(mats)))
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    gens=[((1,1,0,1),(1,n-1,0,1)),((0,n-1,1,0),(0,1,n-1,0))]
    for u in range(1,n):
        if gcd(u,n)==1: gens.append(((u,0,0,1),(pow(u,-1,n) if n>1 else 0,0,0,1)))
    def mul(X,Y):
        a,b,c,d=X; e,f_,g,h=Y
        return ((a*e+b*g)%n,(a*f_+b*h)%n,(c*e+d*g)%n,(c*f_+d*h)%n)
    for i,M in enumerate(mats):
        for P,Pi in gens:
            j=idx[mul(mul(P,M),Pi)]
            ri,rj=f(i),f(j)
            if ri!=rj: par[ri]=rj
    return len({f(i) for i in range(len(mats))})
bad=[]
for n in range(1,int(sys.argv[1])+1):
    c=count(n) if n>1 else 1
    if c!=formula(n): bad.append((n,c,formula(n)))
    print(n,c,formula(n),flush=True)
print("mismatches",bad)
