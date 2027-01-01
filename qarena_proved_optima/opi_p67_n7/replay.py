"""Replay the p67-n7 proof from raw instance data. Python 3.10+, GCC, x86-64 AVX2."""
from pathlib import Path
import hashlib, subprocess, json, sys
if not __debug__: raise RuntimeError("Do not disable assertions")
root=Path(__file__).resolve().parent
def load(name,digest):
    data=(root/name).read_bytes()
    assert hashlib.sha256(data).hexdigest()==digest
    return json.loads(data)
I=load("p67-n7.json","2507fc532d636e5bb37287087c12e2a092ec8f80f70a03b80ab17f083f08ef4e")
assert (I['q'],I['n'],I['m'],I['field'])==(67,7,66,'prime')
T=[int(x,16) for x in I['targets']]
assert len(T)==66 and all(0<x<2**67 and x.bit_count()==33 for x in T)
def score(c):
    assert len(c)==7 and all(type(x)==int and 0<=x<67 for x in c)
    return sum((mask >> (sum(a*y**k for k,a in enumerate(c))%67))&1
               for y,mask in enumerate(T,1))
w=load("witness.json","1a7a03064c72a0151ef805d12b1360fe861e4d3374d14666089cf8d42c00a338")
assert list(w)==['coeffs'] and score(w['coeffs'])==60
print("Verified witness 1767, score 60",flush=True)
(root/'targets.h').write_text('static const char* targets[]={'+','.join('"'+x+'"' for x in I['targets'])+'};\n')
subprocess.run(['g++','-O3','-std=c++20','-mavx2','census.cpp','-o','census'],check=True,cwd=root)
def scan(a,b):
    p=subprocess.Popen(['./census',str(a),str(b)],cwd=root,stdout=subprocess.PIPE,text=True)
    end=a
    hits=[]
    for line in p.stdout:
        if line.startswith('HIT'):
            s,*c=map(int,line.split()[1:])
            assert s==score(c) and 60<=s<=66
            assert a<=sum(x*67**i for i,x in enumerate(c[2:]))<b
            hits.append((s,*c))
            print(line.strip(),flush=True)
        else:
            lo,hi,total,elapsed,speed,unit=line.split()
            assert int(lo)==a and end<int(hi)<=b
            end=int(hi)
            if (end-a)%50000000==0 or end==b:print(line.strip(),flush=True)
    assert p.wait()==0 and end==b
    return hits
if sys.argv[1:]==['--smoke']:
    i=sum(x*67**j for j,x in enumerate(w['coeffs'][2:]))
    assert (60,*w['coeffs']) in scan(i,i+1)
    print('Smoke test only. No global bound.')
elif not sys.argv[1:]:
    hits=scan(0,67**5)
    assert len(set(hits))==len(hits)==4 and all(h[0]==60 for h in hits)
    assert (60,*w['coeffs']) in hits
    print('Verified maximum 60 over',67**7,'polynomials')
else:
    raise SystemExit('Usage: python3 replay.py [--smoke]')
