"""Reconstruct the three tables and the spanning tree used in Sz/Order.lean.

Lean proves every required relation pointwise, independently of this script.
"""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "audit" / "kourovka_20_37"))
from verify import fmul, model, mul


def translation(i):
    """(x,y) maps to (u+x,v+y+u^4 x), and infinity stays fixed."""
    u, v = divmod(i, 8)
    square = fmul(u, u, 8)
    fourth = fmul(square, square, 8)
    return bytes([8 * (u ^ x) + (v ^ y ^ fmul(fourth, x, 8))
                  for x in range(8) for y in range(8)] + [64])


def inverse(p):
    return bytes(p.index(i) for i in range(65))


def pack(data):
    return hex(int.from_bytes(bytes(data), "little"))


def check():
    source = (root / "Sz" / "Order.lean").read_text(encoding="utf-8")
    T, D, J = model("Sz(8)")
    translations = [translation(i) for i in range(64)]
    identity = bytes(range(65))
    powers = [identity]
    for _ in range(6):
        powers.append(mul(D, powers[-1]))
    B = {mul(u, d): (i, k) for i, u in enumerate(translations)
         for k, d in enumerate(powers)}
    if len(B) != 448:
        raise ValueError("repeated affine normal form")
    representatives = [mul(u, J) for u in translations] + [identity]
    # J R_i = R_{J i} U_a D^k. Recover the residual coordinates (a, k).
    residual = [B[mul(inverse(representatives[J[i]]), mul(J, r))]
                for i, r in enumerate(representatives)]
    expected = [pack(b"".join(translations)), pack(a for a, k in residual),
                pack(k for a, k in residual)]
    if re.findall(r"0x[0-9a-f]+", source) != expected:
        raise ValueError("translation or residual table mismatch")
    queue = [0]
    tree = []
    for i in queue:
        for name, g in [("shift", T), ("diag", D)]:
            n = g[i]
            if n not in queue:
                queue.append(n)
                tree.append(f"  have h{n} : Reach {n} := reach_{name} {i} h{i}")
    if sorted(queue) != list(range(64)) or "\n".join(tree) not in source:
        raise ValueError("affine spanning tree mismatch")
    print("PASS 64 translation rows, 65 residuals, 63 spanning-tree edges")


if __name__ == "__main__":
    check()
