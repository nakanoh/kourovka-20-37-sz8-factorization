"""Check finite group certificates using permutation actions, without a solver."""
from itertools import product
from math import gcd, isqrt
import copy, json, sys
from pathlib import Path

# Rows specify exact orders, the subgroup orders to certify, and the unsupplied
# smaller factor sizes. The list's completeness as a simple-group list is external.
SPEC = {
    'L2(29)': (12180, [406, 30, 28, 60], []),
    'L2(31)': (14880, [465, 30, 32, 60, 24], []),
    'A8': (20160, [2520], []),
    'L3(4)': (20160, [960, 360, 168], []),
    'L2(37)': (25308, [666, 36, 38, 12], []),
    'U4(2)': (25920, [960, 648, 576], []),
    'Sz(8)': (29120, [448, 14, 52, 20], []),
    'L2(32)': (32736, [992, 66, 62], []),
    'L2(41)': (34440, [820, 40, 42, 24, 60], []),
    'L2(43)': (39732, [903, 42, 44, 12], []),
    'L2(47)': (51888, [1081, 46, 48], []),
}


class Invalid(ValueError):
    pass


def check(condition, message):
    if not condition:
        raise Invalid(message)


def mul(a, b):
    # a composed with b, using a byte lookup table for the images
    return b.translate(a + bytes(256 - len(a)))


def closure(s, maximum):
    out = [bytes(range(len(s[0])))]
    seen = set(out)
    for y in out:
        for x in s:
            z = mul(x, y)
            if z not in seen:
                seen.add(z)
                out.append(z)
                check(len(out) <= maximum, 'closure exceeds size bound')
    return seen


def fmul(a, b, q):
    # F2[t] reduced by t^2+t+1, t^3+t+1, or t^5+t^2+1.
    f = {4: 7, 8: 11, 32: 37}[q]
    z = 0
    for i in range(b.bit_length()):
        if b & (1 << i):
            z ^= a << i
    while z >= q:
        z ^= f << (z.bit_length() - f.bit_length())
    return z


def field(q):
    if q in (4, 8, 32):
        return lambda a, b: fmul(a, b, q), lambda a, b: a ^ b
    return lambda a, b: (a*b) % q, lambda a, b: (a+b) % q


def model(name):
    if name == 'A8':
        def cycle(i):
            s = list(range(8))
            s[0], s[1], s[i] = 1, i, 0
            return bytes(s)
        return [cycle(i) for i in range(2, 8)]
    q = int(name.split('(')[1][:-1])
    if name == 'U4(2)':
        q = 4
    t, add = field(q)
    def inverse(a):
        return next(i for i in range(1, q) if t(i, a) == 1)
    def normal(v):
        a = inverse(next(x for x in v if x))
        return tuple(t(x, a) for x in v)
    if name.startswith('L2'):
        # Upper transvections and inversion z |-> -1/z.
        plus = [bytes([add(z, a) for z in range(q)] + [q])
                for a in ([1, 2, 4, 8, 16] if q == 32 else [1])]
        neg = 1 if q == 32 else q - 1
        return plus + [bytes([q] + [t(neg, inverse(z)) for z in range(1, q)] + [0])]
    if name == 'Sz(8)':
        # Suzuki ovoid in PG(3,8), with Frobenius s=4.
        def p(a, k):
            r = 1
            for _ in range(k):
                r = t(r, a)
            return r
        pts = [(1, a, b, p(a, 6) ^ t(a, b) ^ p(b, 4))
               for a, b in product(range(8), repeat=2)] + [(0, 0, 0, 1)]
        shifts = [normal((u, x ^ u, y ^ x, z ^ x ^ y ^ u)) for u, x, y, z in pts]
        diag = [normal((u, t(2, x), t(p(2, 5), y), t(p(2, 6), z))) for u, x, y, z in pts]
        rev = [normal(v[::-1]) for v in pts]
        return [bytes(pts.index(x) for x in data) for data in (shifts, diag, rev)]
    dim = 3 if name == 'L3(4)' else 4
    pts = sorted({normal(v) for v in product(range(4), repeat=dim) if any(v)})
    if dim == 3:
        def elt(v, i, j, a):
            w = list(v)
            w[i] ^= t(a, w[j])
            return normal(w)
        return [bytes(pts.index(elt(v, i, j, a)) for v in pts)
                for i, j in [(0, 1), (1, 2), (2, 0)] for a in (1, 2)]
    def transvection(u, v):
        h = 0
        for x, y in zip(u, v):
            h ^= t(x, t(y, y))
        return normal([x ^ t(h, y) for x, y in zip(u, v)])
    return [bytes(pts.index(transvection(u, v)) for u in pts)
            for v in pts if sum(bool(x) for x in v) % 2 == 0]


def pairs(n):
    return {i for i in range(1, isqrt(n) + 1) if n % i == 0}


def verify_row(name, row, G):
    n, orders, omitted = SPEC[name]
    check(set(row) == {'order', 'subgroups', 'rectangles', 'unresolved'}, 'unexpected fields')
    check(type(row['order']) == int and row['order'] == n, 'wrong order')
    check(row['unresolved'] == omitted, 'wrong residual list')
    check(set(row['subgroups']) == set(map(str, orders)), 'subgroup inventory')
    def elts(A):
        check(type(A) is list and A, 'missing permutation list')
        check(all(type(s) is str for s in A), 'non-string element')
        try:
            E = [bytes.fromhex(s) for s in A]
        except ValueError:
            raise Invalid('hex encoding')
        check(all(e in G and e.hex() == s for e, s in zip(E, A)), 'invalid element')
        check(len(set(E)) == len(E), 'repeated element')
        return E
    for k in orders:
        U = closure(elts(row['subgroups'][str(k)]), k)
        check(len(U) == k and n % k == 0 and k <= 10000, 'subgroup of wrong order')
    need = {i for i in pairs(n) if all(k % i and k % (n//i) for k in orders)}
    check(set(omitted) <= need, 'unnecessary omission')
    check(set(row['rectangles']) == set(map(str, need-set(omitted))), 'rectangle inventory')
    count = 0
    for key, rect in row['rectangles'].items():
        check(set(rect) == {'H', 'K', 'X', 'Y', 'a', 'h', 'k'}, 'bad rectangle keys')
        a, h, k = [rect[i] for i in ('a', 'h', 'k')]
        check(all(type(z) is int and z > 0 for z in [a, h, k]), 'nonpositive size')
        check(n % a == 0 and min(a, n//a) == int(key), 'factor mismatch')
        H, K = closure(elts(rect['H']), h), closure(elts(rect['K']), k)
        X, Y = elts(rect['X']), elts(rect['Y'])
        check((len(H), len(K)) == (h, k) and gcd(h, k) == 1, 'wrong subgroup sizes')
        check(len(X)*h == a and len(Y)*k == n//a, 'incorrect dimensions')
        A = {mul(u, x) for u in H for x in X}
        B = {mul(y, v) for v in K for y in Y}
        check(len(A) == a and len(B) == n//a, 'factor size')
        # Direct products, independent of the double-coset exact cover search.
        check({mul(x, y) for x in A for y in B} == G, 'incomplete product')
        count += n
    return len(pairs(n)), len(need)-len(omitted), count


def validate(data):
    check(set(data) == set(SPEC), 'wrong group list')
    tests = total = hard = products = small = unresolved = 0
    for name, (n, orders, omitted) in SPEC.items():
        row = data[name]
        gens = model(name)
        check(all(sorted(x) == list(range(len(x))) for x in gens), 'bad model generator')
        G = closure(gens, n)
        check(len(G) == n, 'model order')
        m, d, p = verify_row(name, row, G)
        print(f'{name:7s} order={n}  subgroups={len(orders)}  pairs={m}  lift={m-d-len(omitted)}  direct={d}  products={p}  omitted={omitted}')
        total += m
        hard += d
        products += p
        small += len(orders)
        unresolved += len(omitted)
        corruptions = []
        test = copy.deepcopy(row)
        test['subgroups'].pop(str(orders[0]))
        corruptions.append((test, 'subgroup inventory'))
        if d:
            test = copy.deepcopy(row)
            key = next(iter(test['rectangles']))
            test['rectangles'].pop(key)
            corruptions.append((test, 'rectangle inventory'))
            # Substitute a different valid group element, preserving list sizes.
            test = copy.deepcopy(row)
            rect = test['rectangles'][key]
            rect['X'][0] = next(g.hex() for g in sorted(G) if g.hex() not in rect['X'])
            corruptions.append((test, 'incomplete product'))
        if name == 'Sz(8)':
            test = copy.deepcopy(row)
            test['unresolved'] = [70]
            corruptions.append((test, 'wrong residual list'))
        for bad, reason in corruptions:
            try:
                verify_row(name, bad, G)
            except Invalid as err:
                check(str(err) == reason, f'unexpected reject: {err} vs {reason}')
                tests += 1
            else:
                raise Invalid('mutation accepted')
    print(f'groups={len(data)}  subgroups={small}  unordered_pairs={total}  lifted={total-hard-unresolved}  direct={hard}  omitted={unresolved}')
    print(f'products_checked={products}  tamper_rejections={tests}/{tests}')
    print('PASS. Finite group calculations only. External inputs and scope are given in proof.md.')


if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('certificate.json')
    validate(json.loads(path.read_text(encoding='utf-8')))
