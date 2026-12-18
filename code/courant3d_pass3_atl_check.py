#!/usr/bin/env python3
"""Pass 3 numerical cross-check of the ATL bound (1D exact reduction, not a proof)."""
import math, random, sys
# exact 1D reduction: mu = N(a s1 + |b s2| + |c s3| > 0) + N(-a s1 + |b s2| + |c s3| > 0)
def comps(vals):
    n=0; prev=False
    for v in vals:
        cur = v > 1e-12
        if cur and not prev: n+=1
        prev=cur
    return n
def mu(m1,m2,m3,a,b,c,N=6000):
    xs=[(i+0.5)/N for i in range(N)]
    s1=[a*math.sin(m1*math.pi*x) for x in xs]
    g=[abs(b*math.sin(m2*math.pi*x))+abs(c*math.sin(m3*math.pi*x)) for x in xs]
    return comps([u+v for u,v in zip(s1,g)])+comps([-u+v for u,v in zip(s1,g)])
cases=[(4,2,1),(4,3,2),(6,5,1),(6,5,2),(6,5,3),(5,3,1),(5,2,1),(7,6,2),(7,5,1),(9,8,4),(10,9,1),(8,7,3)]
random.seed(1)
for m1,m2,m3 in cases:
    best=0
    for t in range(1500):
        a=1.0
        r=random.uniform(0,2.0)*m1  # |b|m2+|c|m3 near a m1
        w=random.random()
        b=random.choice([-1,1])*r*w/m2; c=random.choice([-1,1])*r*(1-w)/m3
        best=max(best,mu(m1,m2,m3,a,b,c,N=2000))
    G=math.gcd(m1,math.gcd(m2,m3))
    print((m1,m2,m3),"max mu",best,"old",max(m1,2*m2,2*m3),"new",max(m1+2*G,2*max(m2,m3)))
