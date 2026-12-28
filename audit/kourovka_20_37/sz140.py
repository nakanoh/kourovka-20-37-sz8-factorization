"""Check the new size pair alone. No import from the general verifier."""
from pathlib import Path
import copy
import json
import sys

# Coordinates of the powers of t in F_8, t^3=t+1.
POWERS = (1, 2, 4, 3, 6, 7, 5)


def prod(a, b):
    if not a or not b:
        return 0
    return POWERS[(POWERS.index(a) + POWERS.index(b)) % 7]


def step(symbol, i):
    if i == 64:
        return 0 if symbol == 'J' else 64
    if i == 0 and symbol == 'J':
        return 64
    x, y = divmod(i, 8)
    if symbol == 'T':
        return 8*(1 ^ x) + (y ^ x)
    if symbol == 'D':
        return 8*prod(x, 2) + prod(y, 7)
    z = (POWERS[6*POWERS.index(x) % 7] if x else 0) ^ prod(x, y)
    z ^= POWERS[4*POWERS.index(y) % 7] if y else 0
    if z == 0:
        raise ValueError('bad point')
    iz = POWERS[-POWERS.index(z)]
    return 8*prod(y, iz) + prod(x, iz)


I = tuple(range(65))
GEN = {s: tuple(step(s, i) for i in I) for s in 'TDJ'}


def compose(a, b):
    return tuple(a[i] for i in b)


def word(w):
    a = I
    for s in w:
        a = compose(a, GEN[s])
    return a


def key(a):
    return (a[64], a[0], a[8])


def ambient():
    if any(tuple(sorted(g)) != I for g in GEN.values()):
        raise ValueError('nonpermutation')
    # Triple collisions are resolved by full equality checks.
    Q = [I]
    reps = {key(I): I}
    for a in Q:
        for g in GEN.values():
            b = compose(a, g)
            if key(b) not in reps:
                reps[key(b)] = b
                Q.append(b)
            elif reps[key(b)] != b:
                raise ValueError('nontrivial triple stabilizer')
    if len(reps) != 29120:
        raise ValueError('unexpected order')
    return set(reps)


def check(D, points):
    if set(D) != set('HKXY'):
        raise ValueError('fields')
    for k, length in zip('HKXY', (2, 1, 4, 20)):
        if type(D[k]) is not list or len(D[k]) != length:
            raise ValueError('dimensions')
        if any(type(s) is not str or set(s) - set(GEN) for s in D[k]):
            raise ValueError('word alphabet')
    h, j = D['H']
    k, = D['K']
    A = [word(h*r+j*s+x) for r in range(13) for s in range(4) for x in D['X']]
    B = [word(y+k*t) for y in D['Y'] for t in range(7)]
    if len(set(A)) != 208 or len(set(B)) != 140:
        raise ValueError('factor size')
    # All elements are words in the generators. Distinct images of three
    # points distinguish the products without enumerating full products.
    triples = {(a[b[64]], a[b[0]], a[b[8]]) for a in A for b in B}
    if triples != points:
        raise ValueError('triple table')
    return len(triples)


if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('sz140.json')
    D = json.loads(path.read_text(encoding='utf-8'))
    points = ambient()
    print(f'Sz(8) order={len(points)} factors=208,140 triple_images={check(D, points)}')
    n = 0
    for field, ix, value, error in [('X', 1, '', 'factor size'), ('H', 0, '', 'factor size'),
                                  ('K', 0, 'T', 'factor size'), ('Y', 0, '', 'triple table'),
                                  ('X', 2, 'JT', 'triple table')]:
        bad = copy.deepcopy(D)
        bad[field][ix] = value
        try:
            check(bad, points)
        except ValueError as exc:
            if str(exc) != error:
                raise
            n += 1
        else:
            raise ValueError('accepted mutation')
    print(f'PASS. Word-certificate tamper rejections={n}/{n}')
