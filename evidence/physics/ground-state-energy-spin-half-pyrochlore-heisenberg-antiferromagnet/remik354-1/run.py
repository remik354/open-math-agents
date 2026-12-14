"""Certified upper bound on the ground-state energy per site e_0 of the spin-1/2 pyrochlore
Heisenberg antiferromagnet, from an explicit product of 12-site cluster states.

Construction.  A periodic hard-hexagon covering of the pyrochlore lattice (8 hexagons per
48-site supercell) is grouped into 4 clusters of two adjacent hexagons each; the 4 clusters
are representatives of the 48 site-orbits of a superlattice, so their translates tile the lattice.
Each cluster C carries the state psi_C = lowest Sz=0 eigenvector of its own Hamiltonian
H_C = sum of S_i.S_j over ALL lattice bonds inside C, rounded to an integer vector and made exactly
symmetric under the global spin flip.  For the product state psi = (x)_C psi_C on any torus of
supercells, <S_i^a> = 0 exactly for every site (Sz eigenstate => <S^x>=<S^y>=0; flip symmetry
=> <S^z>=0), so every bond between different clusters contributes <S_i>.<S_j> = 0 and
    E_0(torus)/N <= <psi|H|psi>/(N <psi|psi>) = (1/48) sum_C <psi_C|H_C|psi_C>/<psi_C|psi_C>.
Letting the torus grow gives e_0 <= the same number.  All of this is checked below in exact
integer/rational arithmetic; floating point is used only to FIND the vectors.
"""
import json
from fractions import Fraction as F
from itertools import combinations, product

import numpy as np

B = [(0, 4, 4), (4, 0, 4), (4, 4, 0)]          # FCC primitive vectors (cube edge = 8)
BASIS = [(0, 0, 0), (0, 2, 2), (2, 0, 2), (2, 2, 0)]  # tetrahedron; NN distance^2 = 8
M = [[1, 0, 2], [0, 2, 0], [0, 0, 6]]                                          # superlattice rows (in the B basis), upper triangular
CLUSTERS = [[[[0, 0, -1], 2], [[0, 0, -1], 3], [[0, 0, 0], 0], [[0, 0, 0], 2], [[0, 1, -1], 0], [[0, 1, -1], 3], [[-1, 1, -1], 1], [[-1, 1, -1], 2], [[-1, 2, -2], 1], [[-1, 2, -2], 3], [[0, 1, -2], 2], [[0, 1, -2], 3]], [[[-1, 0, 1], 1], [[-1, 0, 1], 3], [[-1, 0, 2], 0], [[-1, 0, 2], 1], [[0, 0, 1], 0], [[0, 0, 1], 3], [[-2, 0, 3], 1], [[-2, 0, 3], 2], [[-2, 1, 2], 1], [[-2, 1, 2], 3], [[-1, 0, 2], 2], [[-1, 0, 2], 3]], [[[0, -1, 2], 1], [[0, -1, 2], 2], [[0, 0, 2], 0], [[0, 0, 2], 1], [[1, -1, 2], 0], [[1, -1, 2], 2], [[0, 0, 2], 2], [[0, 0, 2], 3], [[0, 0, 3], 0], [[0, 0, 3], 2], [[0, 1, 2], 0], [[0, 1, 2], 3]], [[[0, -1, 5], 1], [[0, -1, 5], 2], [[0, 0, 5], 0], [[0, 0, 5], 1], [[1, -1, 5], 0], [[1, -1, 5], 2], [[1, -1, 5], 1], [[1, -1, 5], 3], [[1, -1, 6], 0], [[1, -1, 6], 1], [[2, -1, 5], 0], [[2, -1, 5], 3]]]


def position(cell, s):
    return tuple(sum(cell[k] * B[k][x] for k in range(3)) + BASIS[s][x] for x in range(3))


def is_bond(p, q):
    return sum((a - b) ** 2 for a, b in zip(p, q)) == 8


def orbit_key(cell, s):
    """Canonical representative of cell modulo the row lattice of the upper-triangular M (exact)."""
    c = list(cell)
    for r in range(3):
        q = c[r] // M[r][r]
        for x in range(3):
            c[x] -= q * M[r][x]
    return (tuple(c), s)


def check_geometry():
    # every lattice site has exactly 6 nearest neighbours at distance^2 = 8
    p0 = [position((0, 0, 0), s) for s in range(4)]
    for s in range(4):
        cnt = 0
        for d in product(range(-1, 2), repeat=3):
            for t in range(4):
                if is_bond(p0[s], position(d, t)):
                    cnt += 1
        assert cnt == 6
    det = M[0][0] * M[1][1] * M[2][2]
    keys = [orbit_key(tuple(c), s) for cl in CLUSTERS for c, s in cl]
    assert len(keys) == 4 * det == 48 and len(set(keys)) == 48, "clusters must tile the lattice"


def cluster_bonds(cl):
    pts = [position(tuple(c), s) for c, s in cl]
    return [(i, j) for i, j in combinations(range(len(pts)), 2) if is_bond(pts[i], pts[j])]


def certified_energy(n, bonds):
    """Exact <v|H|v>/<v|v> for an integer, flip-symmetric Sz=0 vector v near the ground state."""
    states = [s for s in range(1 << n) if bin(s).count("1") == n // 2]
    idx = {s: i for i, s in enumerate(states)}
    dim = len(states)
    H = np.zeros((dim, dim))
    for i, j in bonds:
        for a, s in enumerate(states):
            if ((s >> i) & 1) == ((s >> j) & 1):
                H[a, a] += 0.25
            else:
                H[a, a] -= 0.25
                H[idx[s ^ (1 << i) ^ (1 << j)], a] += 0.5
    w, V = np.linalg.eigh(H)
    v = V[:, 0]
    full = (1 << n) - 1
    flip = np.array([idx[s ^ full] for s in states])
    sign = 1 if float(v @ v[flip]) >= 0 else -1
    v = (v + sign * v[flip]) / 2
    scale = 2 ** 40 / float(np.max(np.abs(v)))
    iv = [0] * dim
    for a, s in enumerate(states):
        b = flip[a]
        if a < b:
            x = int(round(float(v[a]) * scale))
            iv[a], iv[b] = x, sign * x
    # exact flip symmetry => <S^z_i> = 0 for every site (checked exactly)
    for i in range(n):
        assert sum(iv[a] ** 2 * (1 if (s >> i) & 1 else -1) for a, s in enumerate(states)) == 0
    num = 0  # <v|4H|v>
    for i, j in bonds:
        for a, s in enumerate(states):
            if ((s >> i) & 1) == ((s >> j) & 1):
                num += iv[a] * iv[a]
            else:
                num += -iv[a] * iv[a] + 2 * iv[a] * iv[idx[s ^ (1 << i) ^ (1 << j)]]
    den = 4 * sum(x * x for x in iv)
    assert den > 0
    return F(num, den), float(w[0])


def main():
    check_geometry()
    total = F(0)
    for cl in CLUSTERS:
        bonds = cluster_bonds(cl)
        assert len(cl) == 12
        e, e_float = certified_energy(12, bonds)
        print("cluster: %d sites, %d bonds, exact Rayleigh quotient %.12f (eigh %.12f)" % (len(cl), len(bonds), float(e), e_float))
        total += e
    ebound = total / 48
    hi = F(-(-ebound.numerator * 10 ** 7 // ebound.denominator), 10 ** 7)  # round up to 1e-7
    assert ebound <= hi < F(-46713, 100000)
    print("e_0 <= %s ~ %.10f" % (hi, float(ebound)))
    print(json.dumps({"interval": ["-3/4", "%d/%d" % (hi.numerator, hi.denominator)]}))


if __name__ == "__main__":
    main()
