from math import gcd
from itertools import product
def lcm(a,b): return a*b//gcd(a,b)
def expo(n, sl):
    E=1
    for a,b,c,d in product(range(n),repeat=4):
        det=(a*d-b*c)%n
        if (sl and det!=1%n) or gcd(det,n)!=1: continue
        X=(a,b,c,d); k=1
        while X!=(1%n,0,0,1%n):
            x0,x1,x2,x3=X; X=((x0*a+x1*c)%n,(x0*b+x1*d)%n,(x2*a+x3*c)%n,(x2*b+x3*d)%n); k+=1
        E=lcm(E,k)
    return E
for p,e in [(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(5,1),(7,1),(11,1)]:
    n=p**e
    g=expo(n,False); s=expo(n,True)
    pg=(p*p-1)*n; ps=(p*p-1)*n//2 if p>2 else 3*n
    print(n,g,pg,s,ps, g==pg and s==ps)
# A227784
def lev(n):
    if n==1: return 0
    F={pow(x,4,n) for x in range(n)}
    reach={0}; s=0
    while (n-1) not in reach:
        reach={(r+f)%n for r in reach for f in F}; s+=1
    return s
bad=[n for n in range(1,1001) if not ((lev(n)==15)==(n%16==0) and (lev(n)==7)==(n%16==8) and (n%16 in (0,8) or lev(n)<=4))]
print("A227784 bad",bad)
