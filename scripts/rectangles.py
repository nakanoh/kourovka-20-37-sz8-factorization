"""Reconstruct the Lean certificates from the archived audit. The Lean kernel
checks every decoder entry used in the proofs, with no dependence on Python."""
from generators import root, verify, gs
from collections import defaultdict
import sys, json
from functools import reduce
folder = root/'audit/kourovka_20_37'
pairs = json.loads((folder/'certificate.json').read_text())['Sz(8)']['rectangles']
unit = bytes(range(65))
alphabet = dict(zip('TDJ',gs))
def ev(w):
    return reduce(verify.mul, (alphabet[c] for c in w),unit)

words = {unit:''}
q = [unit]
for g in q:
    for c,p in alphabet.items():
        v=verify.mul(g,p)
        if v not in words:
            q.append(v)
            words[v]=words[g]+c
assert len(words)==29120
def triple(g): return (g[64],g[0],g[8])

def seeds():
    cols = defaultdict(list)
    for p in words:
        x,y,z=triple(p)
        cols[x,y].append(z)
    def pick(v):
        assert len(v)==7
        return next(a for a in range(1,4096) if len({(a*z%4999)%8 for z in v})==7)
    return {k:pick(v) for k,v in cols.items()}
seed=seeds()
def leanprod(w):
    return ' * '.join(w.lower()) or '1'
def choose(xs,off=0):
    if len(xs)==1: return xs[0]
    n=len(xs)//2
    return f'(bif Nat.ble x {off+n-1} then\n{choose(xs[:n],off)}\nelse\n{choose(xs[n:],off+n)})'
def func(name,ls,ty='Sz8'):
    return f'def {name} (x : ℕ) : {ty} :=\n'+choose(ls)+'\n\n'
def wr(name,s):
    p=root/'Sz'/f'{name}.lean'
    if '--write' in sys.argv and (not p.exists() or p.read_text()!=s): p.write_text(s)
    assert p.read_text()==s, name

def gen(n):
    rec=pairs[str(n)]
    a=rec["a"]
    b=29120//a
    def parse(key):return [bytes.fromhex(g) for g in rec[key]]
    H,K=[sorted(verify.closure(parse(k),rec[k.lower()])) for k in 'HK']
    A={verify.mul(h,x) for h in H for x in parse("X")}
    B={verify.mul(y,k) for y in parse("Y") for k in K}
    s=f'''module

public import Sz.Check

@[expose] public section
namespace Sz.Cert.P{n}

'''
    if n in (70,140):
        data=json.loads((folder/f'sz{n}.json').read_text())
        u,v=data['H']
        w,=data['K']
        X,Y=data['X'],data['Y']
        R,S,U=(7,2,13) if n==70 else (13,4,7)
        L=[u*i+v*j+x for i in range(R) for j in range(S) for x in X]
        M=[y+w*k for y in Y for k in range(U)]
        assert set(map(ev,L))==A and set(map(ev,M))==B
        print(n,'word sets agree with the archived rectangle')
        s+=func('xs',list(map(leanprod,X)))+func('ys',list(map(leanprod,Y)))
        s+=f'''def left (i : ℕ) : Sz8 :=
  ({leanprod(u)}) ^ (i / {S*len(X)}) * ({leanprod(v)}) ^ (i / {len(X)} % {S}) * xs (i % {len(X)})

def right (i : ℕ) : Sz8 :=
  ys (i / {U}) * ({leanprod(w)}) ^ (i % {U})

'''
    else:
        L=[words[h] for h in sorted(A)]
        M=[words[k] for k in sorted(B)]
        s+=func('left',list(map(leanprod,L)))+func('right',list(map(leanprod,M)))
    assert len(L)==a and len(M)==b
    lines=[0]*65
    for (x,y),m in seed.items():
        lines[x]|=m<<(172*y)
    seen=set()
    for i,p in enumerate(map(ev,L)):
        for k,v in enumerate(map(ev,M)):
            x,y,z=triple(verify.mul(p,v))
            t=(z*seed[x,y]%4999)%8
            assert (x,y,t) not in seen
            seen.add((x,y,t))
            lines[x]|=(1024*i+k)<<(172*y+12+20*t)
    assert len(seen)==29120
    s+=f'end Sz.Cert.P{n}\n'
    wr(f'Words{n}',s)
    s=f'''module

public import Sz.Words{n}
public import Sz.Order

@[expose] public section
namespace Sz.Cert.P{n}

set_option maxRecDepth 65536
set_option maxHeartbeats 200000000

'''
    def pack(els):
        return hex(int.from_bytes(b''.join(els),'little'))
    s+=func('pages',list(map(hex,lines)),'ℕ')
    s+=f'''def readIndex (x y z : ℕ) : ℕ :=
  let block := Nat.shiftRight (pages x) (Nat.mul 172 y)
  let slot := Nat.mod (Nat.mod (Nat.mul z (Nat.mod block 4096)) 4999) 8
  Nat.mod (Nat.shiftRight block (Nat.add 12 (Nat.mul 20 slot))) 1048576

def lhs : ℕ := {pack(map(ev,L))}

def rhs : ℕ := {pack(bytes(triple(ev(y))) for y in M)}

'''
    s+=f'''theorem checkLeft : ∀ i : Fin {a}, ∀ w : Fin 65,
    ((left i.val).val w).val = entry lhs (65*i.val+w.val) := by decide +kernel

'''
    s+=f'''theorem checkRight : ∀ i : Fin {b}, ((right i.val).val 64).val = entry rhs (3*i.val) ∧
    ((right i.val).val 0).val = entry rhs (3*i.val+1) ∧
    ((right i.val).val 8).val = entry rhs (3*i.val+2) := by decide +kernel

def test := row readIndex lhs rhs {b}

'''
    chunk=max(1,4096//b)
    terms=[]
    for i in range(0,a,chunk):
        count=min(chunk,a-i)
        s+=f'theorem block{i} : part test {i} {count} = true := by decide +kernel\n'
        terms.append(f'block{i}')
    total=terms[0]
    for term in terms[1:]:
        total=f'(join {total} {term})'
    s+=f'''
theorem result : Nat.card Sz8 = 29120 ∧ Exact {a} {b} left right :=
  certify left right order_le (by decide) (by decide) readIndex lhs rhs
    checkLeft checkRight {total}

end Sz.Cert.P{n}
'''
    wr(f'Direct{n}',s)
    print(n,a,b,len(seen),'PASS')
for i in (70,140,35,40,80,91,104,160):
    if '--test' not in sys.argv or i==70: gen(i)
