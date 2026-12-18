"""Exact checks from definitions. Standard library only, Python >= 3.9."""
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, isqrt, prod
from pathlib import Path


def data(seq):
    return [int(x) for line in Path(seq+'.seq').read_text().splitlines()
            if line[:2] in ('%S', '%T', '%U') for x in line.split()[2].strip(',').split(',')]


def partitions(i,k):
    if i == 0:
        yield ()
    for j in range(min(i,k),0,-1):
        for rest in partitions(i-j,j):
            yield (j,)+rest


def triangle(n):
    for i in range(n+1):
        for part in partitions(i,i):
            j=len(part)
            # [u^n] extraction, factors after dividing out the extended basis
            f=(-1)**(n-i+j+1)*(n-i+1)*prod(2*(n+2+2*t) for t in range(j))
            d=prod(factorial(r) for r in Counter(part).values())
            assert f%d==0
            yield f//d,part


def mean(n,v):
    # dimensionless r0=1 cases, harmonic absorbed into b/r0 and v_i*r0^(i-2)
    if n%2: return 0
    return sum(c*prod(v(i+2) for i in p)*F(comb(n+2*len(p),n//2+len(p)),2**(n+2*len(p)))
               for c,p in triangle(n))


def geometry(n):
    # Explicit columns, step levels measured from base. Remove only same-column steps.
    area=[0]*(2*n-1)
    count=[0]*(2*n-1)
    for d in range(n):
        visible=[]
        k=1
        while (h:=n+1-k*(k+1)//2-k*d)>0:
            if (h-1)%k==0:
                if k%2: visible.append(h)
                else: visible.pop()
            k+=1
        for pos in (n-1-d,n-1+d):
            count[pos]=len(visible)
            area[pos]=sum(visible)
    return area,count


def path(n):
    # A237591 run lengths, mirrored in A237593. Store x on each diagonal x-y.
    r=(isqrt(8*n+1)-1)//2
    s=[(n-k*(k+1)//2)//k+1 for k in range(1,r+1)]+[0]
    runs=[a-b for a,b in zip(s,s[1:])]
    x=n
    xs=[x]
    for i,length in enumerate(runs+runs[::-1]):
        for _ in range(length):
            if i%2: x-=1
            xs.append(x)
    assert x==0
    return xs


def numeric(n):
    # A280850 numerical matching, plus polygonal areas
    opened=[]
    areas={}
    lengths={}
    polygon=lambda j,m:m+j*m*(m-1)//2
    for k in range(1,(isqrt(8*n+1)-1)//2+1):
        w,r=divmod(2*n,k)
        w-=k
        if r or w%2==0: continue
        if k%2:
            opened.append(k)
            lengths[k]=w
            areas[k]=polygon(k,(w+1)//2)+polygon(k,(w-1)//2)
        else:
            j=opened.pop()
            lengths[j]=lengths[k]=(lengths[j]-w)//2
            areas[j]=2*polygon(j,lengths[j])
    order=sorted(lengths,key=lambda k:k if k%2 else 2*n+1-k)
    return sum(areas.values()),[lengths[k] for k in order]


def widths_to_lengths(widths):
    # Connected runs in each unit layer ordered by first column
    starts=[]
    out=[]
    for i,x in enumerate(widths+[0]):
        while len(starts)<x:
            starts.append(i)
        while len(starts)>x:
            j=starts.pop()
            out.append((j,i-j))
    return [length for _,length in sorted(out)]


def verify():
    ts=[c for n in range(10) for c,_ in triangle(n)]
    assert ts[:len(data("A276817"))]==data("A276817")
    print("Triangle terms checked",len(data("A276817")))
    for name,v in [('Kepler',lambda i:F((i-1)*(-1)**i,4)),
                   ('harmonic',lambda i:F((i+1)*(-1)**i,16)),
                   ('parity',lambda i:F(i,8) if i%2==0 else F(0))]:
        assert [mean(n,v) for n in range(21)]==[-1]+[0]*20
        print(name,"normalized Fourier mean through order 20: -1")
    seqs={a:[] for a in ('A347186','A347367','A280851','A249351')}
    prev=path(0)
    for n in range(1,1001):
        areas,counts=geometry(n)
        total,lengths=numeric(n)
        cur=path(n)
        widths=[x-y for x,y in zip(cur[1:-1],prev)]
        prev=cur
        assert total==sum(areas) and widths==counts
        assert widths_to_lengths(widths)==lengths
        assert sum(counts)==sum(i for i in range(1,n+1) if n%i==0)
        if n<=100:
            seqs['A347186'].append(total)
            seqs['A347367'].extend(areas)
            seqs['A280851'].extend(lengths)
            seqs['A249351'].extend(widths)
        if n in [4,15,75]: print(n,total,lengths)
    print("Ziggurat geometry, Dyck paths, numerical pairing, sigma agree n=1..1000")
    for a,l in seqs.items():
        b=data(a)
        assert b==l[:len(b)],a
        print(a,"prefix checked",len(b))


if __name__=="__main__": verify()
