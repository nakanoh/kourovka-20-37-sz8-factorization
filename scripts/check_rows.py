"""Compare Lean's numerical rows and concrete Suzuki generators to the input."""
from generators import root, verify, gs
from functools import reduce
import ast, json
cert = json.loads((root/'audit/kourovka_20_37/certificate.json').read_text())
s = (root/'Sz/Coverage.lean').read_text()
rows = ast.literal_eval(s.split('def rows : List Row := ',1)[1].split('\n\n',1)[0])
assert len(rows)==len(verify.SPEC)==len(cert)==11
for (group,(size,orders,residual)),(n,d,e) in zip(verify.SPEC.items(),rows):
    row = cert[group]
    assert size==n==row['order']
    assert orders==d==list(map(int,row['subgroups']))
    assert sorted(map(int,row['rectangles']))==e
    assert residual==row['unresolved']==[]
    assert verify.pairs(size)==set(e)|{i for i in verify.pairs(size)
        if any(a%i==0 or a%(size//i)==0 for a in d)}
print('PASS Coverage.rows matches the eleven archived order and size lists')
def ev(s):
    return reduce(verify.mul,(dict(zip('TDJ',gs))[x] for x in s),bytes(range(65)))
expected={'448':['T','D'],'14':['D','J'],'52':['TJD','DTDTJDDTT'],'20':['TTJ','T']}
for k,ws in expected.items():
    supplied=[bytes.fromhex(b) for b in cert['Sz(8)']['subgroups'][k]]
    calculated=list(map(ev,ws))
    assert verify.closure(calculated,int(k))==verify.closure(supplied,int(k))
    print('PASS order',k,', '.join(ws),'same subgroup, same generator list =',supplied==calculated)
