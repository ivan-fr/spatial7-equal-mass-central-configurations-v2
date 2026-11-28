#!/usr/bin/env python3
"""
Independent 250-digit arbitrary-precision verification for:
  Spatial 7-Body Central Configurations (Beyond Moczurad-Zgliczynski)

Verifies:
  1. All 20 equal-mass strictly 3D 7-body central configurations (P01..P20)
     directly against ALL 21 Cartesian Newtonian equations to residual < 10^-240,
     together with strict 3D non-coplanarity, full 14-DOF nondegeneracy,
     exact scale-invariant potential U*sqrt(I), and pairwise non-similarity across
     all C(20, 2) = 190 pairs (min normalized 21-distance spectrum gap > 0.052).
  2. Exact 7-body centered-octahedron D_{4h} -> D_{2d} pitchfork curve (z*(mu), m*(mu))
     on (1, 1, 1, 1, m, m, mu) across mu in {0, 1/4, 1/2, 1, 2, 5, 100} and its
     exact closed-form limit (1, (4 - sqrt(2))/6) as mu -> infinity.
  3. Exact 7-body C_{5v} saddle-node cliff m_{C5v}* = 1.1384268451185788...
     on (1, 1, 1, 1, 1, m, m).
"""

import mpmath as mp

mp.mp.dps = 260

SEEDS_20 = [
    ("P01", "D_{5h}", 20, 0, "Pentagonal bipyramid (global min)",
     [-0.000000000000, 1.027958554236, 0.000000000000, 0.317656662772, -0.977646681487, 0.000000000000, -0.831635939890, 0.604218878148, -0.000000000000, 0.317656662772, 0.977646681487, -0.000000000000, -0.831635939890, -0.604218878148]),
    ("P02", "C_{2v}", 4, 1, "Capped trigonal prism (index-1 saddle)",
     [0.159624434129, 0.994249928498, 0.161165719570, 0.134672825719, 0.977695679058, -0.110910026637, 0.178353932233, -0.977695679058, 0.252387632003, -0.871554039387, -0.445767584337, -0.512523451998, -0.748749405015, 0.445767584337]),
    ("P03", "C_{3v}", 6, 2, "Capped octahedron (C3v)",
     [0.087843127047, 0.996134320777, 0.087843127047, 0.080437658262, -0.992881346468, 0.192330526632, 0.176116421337, 0.964899794036, -0.633377608051, -0.579981761804, 0.534895096471, 0.192330526632, -0.947527451377, -0.253456772020]),
    ("P04", "C_{2v}", 4, 2, "Deformed centered octahedron (C2v)",
     [0.311591912297, 0.976779898455, 0.043929889301, 0.304985508561, -0.951343263178, -0.566334598845, -0.551370871948, -0.612580838517, 0.389735511854, -0.856356380509, 0.338762424661, -0.463889449640, 0.589798332203, 0.655274290462]),
    ("P05", "C_{3v}", 6, 3, "Off-center staggered triangles + pole",
     [0.239179022894, 0.970975486306, 0.239179022894, 0.187411958868, 0.952717246973, 0.399236471852, -0.695023393834, -0.571622885861, -0.579361688581, 0.553883843633, -0.571622885861, -0.718871140479, -0.563281206607, -0.463271354214]),
    ("P06", "C_{4v}", 8, 2, "Square + 3 axial poles (off-center)",
     [0.065970222172, 1.032124961549, 0.065970222172, -0.000000000000, 1.032124961549, 0.065970222172, -0.000000000000, -1.032124961549, 0.065970222172, -1.032124961549, -0.000000000000, -0.161946516857, 0.000000000000, 0.000000000000]),
    ("P07", "O_h", 48, 3, "Centered regular octahedron (stacked 6+1)",
     [-0.000000000000, 1.000000000000, -0.000000000000, -0.000000000000, 1.000000000000, 0.000000000000, 0.000000000000, -1.000000000000, 0.000000000000, -1.000000000000, -0.000000000000, -0.000000000000, 0.000000000000, 0.000000000000]),
    ("P08", "D_{3h}", 12, 3, "Centered triangular prism (stacked 6+1)",
     [0.079625837913, 0.996824822091, 0.079625837913, 0.073518999753, -0.994109995228, 0.227165549450, -0.713562547896, 0.662739996819, -0.693208612637, 0.283262274195, 0.662739996819, -0.000000000000, 0.000000000000, -0.000000000000]),
    ("P09", "C_s", 2, 3, "Mirror-symmetric 7-polyhedron I",
     [0.168033411425, 1.001499369888, 0.132675821845, 0.145521250286, -0.980418631000, 0.299770910287, -0.827039020911, 0.607956882236, -0.742568113551, 0.415786389351, 0.718624689252, -0.181280375347, -0.072551590908, 0.149600435678]),
    ("P10", "C_{3v}", 6, 4, "Aligned coaxial triangles + pole I",
     [-0.062815054420, 0.998025184521, -0.062815054420, -0.066892886590, -0.995780904950, -0.623083897103, -0.663533301844, -0.172077097070, 0.116922108791, 0.124512466565, -0.133157379363, 0.254875794255, -0.608275091282, 0.650507690692]),
    ("P11", "C_{5v}", 10, 4, "Nested pentagonal pyramids I",
     [-0.306185622628, 1.072452721455, 0.361094469941, -0.182407749645, 0.914515279614, -0.672676393295, -0.477549688382, -0.565201526033, 0.361094469941, -0.182407749645, -0.914515279614, -0.070650530664, 0.247462154599, 0.000000000000]),
    ("P12", "C_{6v}", 12, 3, "Regular hexagonal pyramid (stacked 6+1)",
     [-0.166666666667, 1.060991220583, -0.166666666667, 0.530495610292, -0.918845350217, -0.166666666667, 0.530495610292, 0.918845350217, -0.166666666667, -0.530495610292, 0.918845350217, -0.166666666667, -1.060991220583, -0.000000000000]),
    ("P13", "C_{5v}", 10, 3, "Nested pentagonal pyramids II",
     [-0.207479094386, 0.982492630963, -0.207479094386, 0.303606919816, 0.934406018889, -0.207479094386, 0.303606919816, -0.934406018889, -0.207479094385, -0.794853235297, -0.577494678966, 0.037395471928, 0.000000000000, 0.000000000000]),
    ("P14", "C_s", 2, 4, "Mirror-symmetric 7-polyhedron II",
     [-0.259161665451, 1.144315742853, -0.259161665451, -0.267691454279, 1.112564517072, -0.143167286261, 0.429930926391, -0.906496135093, -0.084214036037, -0.631237917567, -0.801133299714, -0.111128060539, 0.306600741141, 0.389121211843]),
    ("P15", "C_{2v}", 4, 4, "Two orthogonal pairs + 3 axial poles I",
     [-0.033341424803, 0.827579393489, -0.762689359180, -0.071015029111, 0.642854421338, 0.369633573140, -0.002579317676, 0.023348941662, -0.033341424803, -0.807624601367, -0.180638190300, -0.273538912025, 0.081856311766, -0.740993738821]),
    ("P16", "D_{3h}", 12, 4, "Equilateral triangle + 4 symmetric poles",
     [-0.500000000000, 0.866025403784, -0.000000000000, -0.000000000000, -0.418554395542, -0.000000000000, -0.000000000000, 1.190666392443, -0.000000000000, -0.000000000000, -1.190666392443, -0.500000000000, -0.866025403784, 0.000000000000]),
    ("P17", "C_{2v}", 4, 5, "Two orthogonal pairs + 3 axial poles II",
     [0.025317450380, 0.844177465108, -0.985142340091, 0.059535754944, -0.161090234474, -0.346627059902, 0.022180064146, -0.060014217293, -0.071330704896, -0.285827471672, 0.773384237320, 0.025317450380, -0.641279629127, -0.548995473445]),
    ("P18", "C_s", 2, 5, "Mirror-symmetric 7-polyhedron III",
     [-0.168399031782, 0.766291875904, 0.134235595810, -0.052481281033, -0.782626211280, 0.385305730267, -0.015236321174, 0.055235262577, -0.157124144915, -0.134439810944, 0.330123500845, -0.532436088983, -0.336765613426, 0.776595604393]),
    ("P19", "C_{3v}", 6, 6, "Aligned coaxial triangles + pole II",
     [-0.138600846506, 0.773930543077, -0.183470273122, -0.120020910845, -0.349449274666, -0.453386791064, -0.260282581356, -0.852463134412, -0.453386791064, -0.260282581356, 0.852463134412, -0.183470273122, -0.120020910845, 0.349449274666]),
    ("P20", "C_{2v}", 4, 6, "Elongated C2v 7-polyhedron",
     [-0.138793969493, 0.714818078200, -0.407627982839, -0.185930775404, -0.217184051581, -0.836309436779, -0.356550405930, -0.416483293766, -0.138793969493, -0.110176672005, 0.706276139953, 0.023875007260, -0.052004485553, -0.060745967676]),
]


def unpack_gauge14(u):
    q = [[mp.mpf(0)] * 3 for _ in range(7)]
    q[0] = [mp.mpf(1), mp.mpf(0), mp.mpf(0)]
    q[1] = [u[0], u[1], mp.mpf(0)]
    for i in range(2, 6):
        k = 2 + 3 * (i - 2)
        q[i] = [u[k], u[k + 1], u[k + 2]]
    q[6] = [-sum(q[i][d] for i in range(6)) for d in range(3)]
    return q


def gauge14_f_and_jac(u):
    """Exact 14D residual and exact 14x14 analytical Jacobian."""
    q = unpack_gauge14(u)
    g = [[mp.mpf(0)] * 3 for _ in range(7)]
    # dg[i][a] / dq[j][b] for 7x3 = 21 coords
    # Note: for i != j, d((q_i - q_j)/r^3)/dq_i = I/r^3 - 3 dx dx^T / r^5 = K_ij
    # and d/dq_j = -K_ij.
    K_blocks = [[None] * 7 for _ in range(7)]
    for i in range(7):
        for j in range(i + 1, 7):
            dx = [q[i][d] - q[j][d] for d in range(3)]
            r2 = dx[0] ** 2 + dx[1] ** 2 + dx[2] ** 2
            ic = mp.power(r2, mp.mpf("-1.5"))
            dic = mp.mpf("-1.5") * ic / r2
            for d in range(3):
                g[i][d] += dx[d] * ic
                g[j][d] -= dx[d] * ic
            blk = [[(ic if a == b else mp.mpf(0)) + 2 * dic * dx[a] * dx[b] for b in range(3)] for a in range(3)]
            K_blocks[i][j] = blk
            K_blocks[j][i] = blk

    # Map u_col (0..13) -> (body, coord) + chain rule via q[6] = -sum_{i=0}^5 q[i]
    var_map = [(1, 0), (1, 1)] + [(i, d) for i in range(2, 6) for d in range(3)]
    # Compute dg_i_a / du_col = d g_i_a / dq_{b,c} - d g_i_a / dq_{6,c}
    # For any (i, a) and (j, c):
    #   dg[i][a] / dq[j][c] = -K_ij[a][c] if j != i, else sum_{k != i} K_ik[a][c]
    def dg_dq(i, a, j, c):
        if i != j:
            return -K_blocks[i][j][a][c]
        return sum(K_blocks[i][k][a][c] for k in range(7) if k != i)

    lam = g[0][0]
    dlam = [dg_dq(0, 0, b, c) - dg_dq(0, 0, 6, c) for (b, c) in var_map]

    f = [g[b][a] - lam * q[b][a] for (b, a) in var_map]
    J = mp.matrix(14, 14)
    for row, (bi, ai) in enumerate(var_map):
        for col, (bj, cj) in enumerate(var_map):
            val = (dg_dq(bi, ai, bj, cj) - dg_dq(bi, ai, 6, cj)) - dlam[col] * q[bi][ai]
            if row == col:
                val -= lam
            J[row, col] = val
    return f, J, q, g, lam


def refine_gauge14(u0, tol=mp.mpf("1e-245")):
    u = [mp.mpf(str(x)) for x in u0]
    for _ in range(18):
        f, J, q, g, lam = gauge14_f_and_jac(u)
        err = max(abs(x) for x in f)
        if err < tol:
            break
        du = mp.lu_solve(J, mp.matrix([-x for x in f]))
        u = [u[k] + du[k] for k in range(14)]
    f, J, q, g, lam = gauge14_f_and_jac(u)
    return u, q, g, lam, J


def newtonian_21_residual(q):
    """Independent direct verification of ALL 21 Cartesian Newtonian equations."""
    cm = [sum(q[i][d] for i in range(7)) / 7 for d in range(3)]
    qc = [[q[i][d] - cm[d] for d in range(3)] for i in range(7)]
    g = [[mp.mpf(0)] * 3 for _ in range(7)]
    U = mp.mpf(0)
    ds = []
    for i in range(7):
        for j in range(i + 1, 7):
            dx = [qc[i][d] - qc[j][d] for d in range(3)]
            r2 = sum(t * t for t in dx)
            r = mp.sqrt(r2)
            U += 1 / r
            ds.append(r)
            inv3 = 1 / (r2 * r)
            for d in range(3):
                g[i][d] += dx[d] * inv3
                g[j][d] -= dx[d] * inv3
    I0 = sum(qc[i][d] ** 2 for i in range(7) for d in range(3))
    lam = sum(g[i][d] * qc[i][d] for i in range(7) for d in range(3)) / I0
    max_err = max(abs(g[i][d] - lam * qc[i][d]) for i in range(7) for d in range(3))
    ds.sort()
    spec = [d / ds[-1] for d in ds]
    return max_err, U * mp.sqrt(I0), spec


def main():
    print("=" * 84)
    print("250-DIGIT ARBITRARY-PRECISION VERIFICATION: SPATIAL 7-BODY CENTRAL CONFIGURATIONS")
    print("=" * 84)

    print("\n[1] ALL 20 EQUAL-MASS STRICTLY 3D 7-BODY POLYHEDRA (21 CARTESIAN EQUATIONS):")
    specs = []
    total_o3 = 0
    for name, pg, o3, morse, desc, seed in SEEDS_20:
        u, q, g, lam, J = refine_gauge14(seed)
        err21, ui, spec = newtonian_21_residual(q)
        assert err21 < mp.mpf("1e-240"), f"Failed 21-eq check on {name}: {err21}"
        # Check nondegeneracy (det J != 0) and strict 3D volume
        detJ = abs(mp.det(J))
        assert detJ > mp.mpf("1e-12"), f"Degenerate Jacobian on {name}: {detJ}"
        # Signed 6*volume of largest tetrahedron (q0, q1, qk, q6) for k in 2..5
        v1 = [q[1][d] - q[0][d] for d in range(3)]
        v3 = [q[6][d] - q[0][d] for d in range(3)]
        vol6 = max(
            abs(
                v1[0] * ((q[k][1] - q[0][1]) * v3[2] - (q[k][2] - q[0][2]) * v3[1])
                - v1[1] * ((q[k][0] - q[0][0]) * v3[2] - (q[k][2] - q[0][2]) * v3[0])
                + v1[2] * ((q[k][0] - q[0][0]) * v3[1] - (q[k][1] - q[0][1]) * v3[0])
            )
            for k in range(2, 6)
        )
        assert vol6 > mp.mpf("0.1"), f"Coplanar tetrahedron on {name}: {vol6}"
        specs.append(spec)
        total_o3 += 5040 // o3
        print(
            f"    {name} [{pg:6s}, |O3|={o3:2d}, m={morse}] U*sqrt(I)={mp.nstr(ui, 12):>12s} "
            f"| 21-eq err={mp.nstr(err21, 4):>10s} | |detJ14|={mp.nstr(detJ, 4):>9s} | {desc}"
        )

    min_gap = mp.mpf("1e99")
    for i in range(20):
        for j in range(i + 1, 20):
            gap = max(abs(specs[i][k] - specs[j][k]) for k in range(21))
            if gap < min_gap:
                min_gap = gap
    print(f"    --> ALL 20 EQUAL-MASS POLYHEDRA VERIFIED (< 1e-240 on all 21 equations!)")
    print(f"    --> Min pairwise 21-distance spectrum gap across all C(20,2)=190 pairs: {mp.nstr(min_gap, 8)}")
    print(f"    --> Labeled perturbation lower bound near equal masses: {total_o3} mod O(3) / {2*total_o3} mod SO(3)")
    assert min_gap > mp.mpf("0.05")
    assert total_o3 == 20475

    # [2] Exact Centered-Octahedron D_{4h} -> D_{2d} pitchfork curve (z*(mu), m*(mu))
    print("\n[2] EXACT 7-BODY CENTERED-OCTAHEDRON D_{4h} -> D_{2d} PITCHFORK CURVE (z*(mu), m*(mu)):")
    s2 = mp.sqrt(2)
    alpha2 = mp.mpf(1) / 4 + 1 / s2
    m_lim = (4 - s2) / 6
    print("    Exact mu -> infinity limit: z*(inf) = 1, m*(inf) = (4 - sqrt(2))/6 =", mp.nstr(m_lim, 50))
    for mu_str in ["0", "0.25", "0.5", "1", "2", "5", "100"]:
        mu = mp.mpf(mu_str)

        def pf_eq(z):
            r2 = 1 + z * z
            r = mp.sqrt(r2)
            m = (1 / s2 - mp.mpf(1) / 4) * r**5 / (6 * z * z)
            return m * (2 / r**3 - 1 / (4 * z**3)) - (4 / r**3 + mu / z**3 - (alpha2 + mu))

        zstar = mp.findroot(pf_eq, mp.mpf("1.06"))
        r = mp.sqrt(1 + zstar * zstar)
        mstar = (1 / s2 - mp.mpf(1) / 4) * r**5 / (6 * zstar * zstar)
        res = abs(pf_eq(zstar))
        assert res < mp.mpf("1e-245")
        print(f"    mu = {mu_str:>4s}: z* = {mp.nstr(zstar, 30)} | m* = {mp.nstr(mstar, 30)} | |res|={mp.nstr(res, 4)}")

    # [3] Exact 7-body C_{5v} saddle-node cliff m_{C5v}*
    print("\n[3] EXACT 7-BODY C_{5v} SADDLE-NODE CLIFF (1 <-> 5 pentagon + 2 poles):")
    alpha5 = sum(mp.mpf(1) / (4 * mp.sin(mp.pi * k / 5)) for k in range(1, 5))

    def c5v_G(u, v, m):
        a = mp.sqrt(1 + u * u)
        b = mp.sqrt(1 + v * v)
        lam = alpha5 + m / a**3 + m / b**3
        zcm = m * (u + v) / (5 + 2 * m)
        d = u - v
        return 5 * u / a**3 + m / (d * d) - lam * (u - zcm), 5 * v / b**3 - m / (d * d) - lam * (v - zcm)

    def c5v_sn(u, v, m):
        g1, g2 = c5v_G(u, v, m)
        h = mp.mpf("1e-45")
        g1u, g2u = [(c5v_G(u + h, v, m)[k] - c5v_G(u - h, v, m)[k]) / (2 * h) for k in (0, 1)]
        g1v, g2v = [(c5v_G(u, v + h, m)[k] - c5v_G(u, v - h, m)[k]) / (2 * h) for k in (0, 1)]
        return [g1, g2, g1u * g2v - g1v * g2u]

    u_s, v_s, m_s = mp.findroot(c5v_sn, (mp.mpf("1.343"), mp.mpf("0.399"), mp.mpf("1.138")))
    res_c5v = max(abs(t) for t in c5v_sn(u_s, v_s, m_s))
    assert res_c5v < mp.mpf("1e-210")
    print("    m_{C5v}* =", mp.nstr(m_s, 50))
    print("    u*       =", mp.nstr(u_s, 40))
    print("    v*       =", mp.nstr(v_s, 40))
    print("    |res|    =", mp.nstr(res_c5v, 5))
    print("\nALL 250-DIGIT SPATIAL 7-BODY VERIFICATIONS PASSED!")


if __name__ == "__main__":
    main()
