#!/usr/bin/env python3
"""Write the certificate files EqualRuns/Cert/P<p>.lean for the orders 2 to 14.

Usage: python3 scripts/certificates.py [--check]     (needs numpy)
With --check the files are compared with the existing ones and nothing is written.

Nothing here has to be trusted: Lean checks every inequality, every ray and every potential.
"""
import sys
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path

import numpy as np

CERT = Path(__file__).resolve().parent.parent / "EqualRuns" / "Cert"


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def primitive(v):
    g = gcd(*v)
    return tuple(x // g for x in v)


def cut(rays, cons, l, dim):
    """Extreme rays of the cone after adding l.x >= 0 (double description, exact integers)."""
    zero = {r: frozenset(i for i, c in enumerate(cons) if dot(c, r) == 0) for r in rays}
    new = [r for r in rays if dot(l, r) >= 0]
    for r in rays:
        for s in rays:
            if not dot(l, r) > 0 > dot(l, s):
                continue
            common = zero[r] & zero[s]
            if len(common) < dim - 2 or any(common <= zero[t] for t in rays if t not in (r, s)):
                continue
            q = primitive([dot(l, r) * b - dot(l, s) * a for a, b in zip(r, s)])
            if q not in new:
                new.append(q)
    return new


def unit(dim):
    return [tuple(int(i == j) for j in range(dim)) for i in range(dim)]


def inequalities(p):
    """Retained thresholds K, longest retained run b, rows [-A, v...] meaning sum v_k h_k >= A."""
    prof = {}
    for R in range(p // 2 + 1, p + 1):
        counts = [min(R, p - j) for j in range(R)]
        prof[R] = [sum(max(k - m, 0) for m in counts) for k in range(p + 1)]

    def dominates(S, R):
        pairs = [(a * R, b * S) for a, b in zip(prof[S], prof[R])]
        return all(a <= b for a, b in pairs) and any(a < b for a, b in pairs)

    active = [R for R in prof if not any(dominates(S, R) for S in prof)]
    b = max(max(active), (p + 3) // 2)
    K = list(range(p - b + 2, b)) + [p]
    dim = len(K) + 1
    cons, rays = unit(dim), unit(dim)
    for R in active:
        l = tuple([prof[R][k] for k in K] + [-R])
        rays = cut(rays, cons, l, dim)
        cons.append(l)
    rows = {}
    for ray in rays:
        g = gcd(*ray[:-1])
        v = tuple(a // g for a in ray[:-1])
        bound = min(Fraction(sum(a * prof[R][k] for a, k in zip(v, K)), R) for R in active)
        if Fraction(ray[-1], g) == bound:
            rows[v] = [-bound.numerator] + [bound.denominator * a for a in v]
    # same order as the data files of the paper: by the values sum v_k (k-m)+ for m = 0, ..., p
    return K, b, [rows[v] for v in sorted(rows)]


def combination(x, S, cons):
    """d and natural numbers c with d x = sum c_i S_i."""
    x = [Fraction(a) for a in x]
    lam = [Fraction(0)] * len(S)
    val = [[dot(c, s) for c in cons] for s in S]
    while any(x):
        vx = [dot(c, x) for c in cons]
        assert min(vx) >= 0
        tight = {i for i, v in enumerate(vx) if v == 0}
        face = [i for i in range(len(S)) if all(val[i][j] == 0 for j in tight)]
        i = max(face, key=lambda i: sum(v == 0 for v in val[i]))
        t = min(vx[j] / val[i][j] for j in range(len(cons)) if val[i][j] > 0)
        lam[i] += t
        x = [a - t * b for a, b in zip(x, S[i])]
    d = lcm(*(a.denominator for a in lam))
    return d, [int(a * d) for a in lam]


def potential(p, row, K):
    """Potential on the contexts, packed in one integer with w bits per context."""
    A = -row[0]
    G = [sum(v * max(0, k - m) for v, k in zip(row[1:], K)) for m in range(p + 1)]
    N = 1 << (p - 1)
    s = np.arange(N)
    ones = np.array([bin(i).count("1") for i in range(N)])
    g = np.array(G)
    same, change = (2 * s) % N, N - 1 - (2 * s) % N
    c_same, c_change = g[ones] - A, g[p - ones] - A
    D = np.zeros(N, dtype=np.int64)
    while True:
        E = D.copy()
        np.minimum.at(E, same, D + c_same)
        np.minimum.at(E, change, D + c_change)
        if (E == D).all():
            break
        D = E
    D -= D.min()
    w = int(D.max()).bit_length()
    return A, G, w, int("".join(format(int(x), f"0{w}b") for x in D[::-1]), 2)


def lean_file(p):
    K, b, rows = inequalities(p)
    dim = len(K) + 1
    cons, rays, steps = unit(dim), unit(dim), []
    for l in rows:
        new = cut(rays, cons, l, dim)
        cons.append(tuple(l))
        certs = [combination([dot(l, r) * y - dot(l, s) * x for x, y in zip(r, s)], new, cons)
                 for r in rays for s in rays if dot(l, r) > 0 > dot(l, s)]
        A, G, w, W = potential(p, l, K)
        assert max(G) < 65536
        g = sum(x << (16 * i) for i, x in enumerate(G))
        cs = ", ".join(f"({d}, {c})" for d, c in certs)
        steps.append(f"  {{ row := {list(l)}\n    rays := {[list(r) for r in new]}\n"
                     f"    certs := [{cs}]\n    A := {A}, G := {hex(g)}, w := {w}\n    W := {hex(W)} }}")
        rays = new
    word = "inequality" if len(rows) == 1 else "inequalities"
    return (f"module\npublic import EqualRuns.Finite\n@[expose] public section\nnamespace C22\n\n"
            f"/-- Certificate for the order {p}: {len(rows)} {word}. -/\n"
            f"def cert{p} : List Step := [\n" + ",\n".join(steps) + "]\n\n"
            f"theorem check{p} : allOK {p} {b} cert{p} = true := by decide +kernel\nend C22\n")


if __name__ == "__main__":
    for p in range(2, 15):
        path, text = CERT / f"P{p}.lean", lean_file(p)
        if "--check" not in sys.argv:
            path.write_text(text)
        elif path.read_text() != text:
            sys.exit(f"{path.name} differs")
        print(path.name, "ok")
