#!/usr/bin/env python3
"""
End-to-end verification suite (v1.2.0) for:
  "Positive Unassisted Private Capacity from a PPT Entanglement-Breaking Quantum SWITCH"
  (QIQCOP Zoo op_60e7d41045fb107c:
     - Theorem 1: 3 <= d_min <= 49 (factored 2x5 H_2 x F_5, 96 ops, q = 1/5 noisy mixing,
                  P^(1) > 7.40e-10) & all-real D = 63 (H_12, 124 ops, P^(1) > 6.89e-8),
     - Theorem 2: All-real exact Q Choi at D = 74 (factored 4x4 H_4 x H_4, 146 ops,
                  q = 1/5 noisy mixing, P^(1) > 8.38e-7),
     - Theorem 3: Zero-midpoint, zero-dump MUB switch at D = 6 (12 ops, strictly interior PPT
                  min eig > +2.24e-3, P^<-> > 0 via n = 12 recurrence; proves 3 <= d_min^<-> <= 6),
     - Theorem 4: EXACT d_min^{PPT-ent} = 3 (11-op all-real exact Q Choi qutrit, strictly
                  interior PPT + exact rational realignment CCNR witness > 1.012 > 1).)

Runs under `python3 -W error` and verifies:
  1. Exact rational arithmetic (fractions.Fraction) certificates matching Lean 4 bit-for-bit.
  2. 80-digit mpmath bounds + 60-digit full-space PPT checks at D = 6 (36^2) and d = 3 (9^2).
  3. Complex Rank-1 Master Identity, exhaustive Kraus-pair interference & direct Kraus-level
     Eve Gram-matrix sector audits at D = 6, 49, 63, 74 (with zero analytic shortcuts).
  4. Full-space dense eigenvalue checks of ALL D^2 eigenvalues of J_+^{T_R} and J_-^{T_R}
     at d = 3 (9^2), D = 6 (36^2), D = 49 (2401^2), D = 63 (3969^2), and D = 74 (5476^2;
     skipped with --fast).
"""

import argparse
import math
import time
from fractions import Fraction
import numpy as np
import mpmath as mp


# ============================================================================
# 1. Exact Complex & Real Hadamard Matrices
# ============================================================================

def hadamard_2():
    H = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=np.complex128)
    assert np.allclose(H @ H.conj().T, 2.0 * np.eye(2))
    assert np.allclose(H[0, :], 1.0)
    return H


def fourier_3():
    w = np.exp(2j * np.pi / 3.0)
    idx = np.arange(3)
    F = w ** np.outer(idx, idx)
    assert np.allclose(F @ F.conj().T, 3.0 * np.eye(3))
    return F


def fourier_5():
    w = np.exp(2j * np.pi / 5.0)
    idx = np.arange(5)
    F = w ** np.outer(idx, idx)
    assert np.allclose(F @ F.conj().T, 5.0 * np.eye(5))
    assert np.allclose(F[0, :], 1.0)
    return F


def hadamard_4():
    H2 = hadamard_2()
    H = np.kron(H2, H2)
    assert np.allclose(H @ H.conj().T, 4.0 * np.eye(4))
    assert np.allclose(H[0, :], 1.0)
    return H


def hadamard_12():
    qr = {1, 3, 4, 5, 9}
    Q = np.zeros((11, 11), dtype=np.complex128)
    for i in range(11):
        for j in range(11):
            d = (i - j) % 11
            Q[i, j] = 1.0 if d in qr else -1.0
    H = np.ones((12, 12), dtype=np.complex128)
    H[1:, 1:] = Q
    assert np.allclose(H @ H.conj().T, 12.0 * np.eye(12))
    assert np.allclose(H[0, :], 1.0)
    return H


# ============================================================================
# 2. Closed-Form Builders: Factored D = 4*d_s + d_a + d_b + 2, D = 6 MUB, d = 3 Qutrit
# ============================================================================

def build_factored_channel(Ha, Hb, lam, mu, s, delta, dm_fac=1.25):
    """Build closed-form factored-midpoint EB channel D = 4*d_s + d_a + d_b + 2 (d_s = d_a * d_b)."""
    da = Ha.shape[0]
    db = Hb.shape[0]
    ds = da * db
    off_in = 0
    off_m1 = 2 * ds
    off_m2 = 2 * ds + da
    off_o = 2 * ds + da + db
    off_d = 4 * ds + da + db
    D = 4 * ds + da + db + 2
    sqd, sqa, sqb = math.sqrt(ds), math.sqrt(da), math.sqrt(db)

    def e(idx):
        v = np.zeros(D, dtype=np.complex128)
        v[idx] = 1.0
        return v

    f1 = [sum(Ha[ap, a] * e(off_m1 + a) for a in range(da)) / sqa for ap in range(da)]
    f2 = [sum(np.conj(Hb[bp, b]) * e(off_m2 + bp) for bp in range(db)) / sqb for b in range(db)]

    alpha_sq = (lam * mu) ** 2 * (1.0 + delta) / sqd
    alpha = math.sqrt(alpha_sq)
    delta_m = dm_fac * ((1.0 + lam ** 2) * s * mu) ** 2
    gam_sq = 1.0 - (1.0 + lam ** 2) * mu ** 2 - delta_m
    gam = math.sqrt(gam_sq)
    a0 = 1.0 - (1.0 + lam ** 2) * s ** 2 - alpha_sq
    b0 = (1.0 + lam ** 2) * s * mu
    sch0 = delta_m - b0 ** 2 / a0
    assert gam_sq > 0.0 and a0 > 0.0 and sch0 > 0.0

    phis, psis, labels = [], [], []
    for a in range(da):
        for b in range(db):
            j = a * db + b
            psis.append(e(off_o + j) + lam * f2[b])
            phis.append(s * e(off_in + ds + j) + (mu / sqb) * e(off_m1 + a))
            labels.append(("P", j))
    for ap in range(da):
        for bp in range(db):
            i = ap * db + bp
            psis.append(e(off_o + ds + i) + lam * f1[ap])
            phis.append(s * e(off_in + i) + (mu / sqa) * e(off_m2 + bp))
            labels.append(("Q", i))
    for i in range(ds):
        psis.append(alpha * e(off_in + i)); phis.append(e(off_in + i)); labels.append(("S0", i))
        psis.append(alpha * e(off_in + ds + i)); phis.append(e(off_in + ds + i)); labels.append(("S1", i))
    for a in range(da):
        psis.append(gam * e(off_m1 + a)); phis.append(e(off_m1 + a)); labels.append(("L1", a))
    for bp in range(db):
        psis.append(gam * e(off_m2 + bp)); phis.append(e(off_m2 + bp)); labels.append(("L2", bp))
    for i in range(ds):
        psis.append(e(off_d + 1)); phis.append(e(off_o + i)); labels.append(("O0", i))
        psis.append(e(off_d + 0)); phis.append(e(off_o + ds + i)); labels.append(("O1", i))
    psis.append(e(off_d + 0)); phis.append(e(off_d + 0)); labels.append(("Z0", 0))
    psis.append(e(off_d + 1)); phis.append(e(off_d + 1)); labels.append(("Z1", 0))
    for bp in range(db):
        u0_k = [sum(Ha[k, ap] * e(off_in + ap * db + bp) for ap in range(da)) / sqa for k in range(da)]
        for k in range(1, da):
            psis.append(e(off_d + 0)); phis.append(math.sqrt(a0) * u0_k[k]); labels.append(("Rem0", bp * (da + 1) + k))
        psis.append(e(off_d + 0)); phis.append(math.sqrt(a0) * u0_k[0] - (b0 / math.sqrt(a0)) * e(off_m2 + bp)); labels.append(("Rem0", bp * (da + 1)))
        psis.append(e(off_d + 0)); phis.append(math.sqrt(sch0) * e(off_m2 + bp)); labels.append(("Rem0", bp * (da + 1) + da))
    for a in range(da):
        u1_k = [sum(Hb[k, b] * e(off_in + ds + a * db + b) for b in range(db)) / sqb for k in range(db)]
        for k in range(1, db):
            psis.append(e(off_d + 1)); phis.append(math.sqrt(a0) * u1_k[k]); labels.append(("Rem1", a * (db + 1) + k))
        psis.append(e(off_d + 1)); phis.append(math.sqrt(a0) * u1_k[0] - (b0 / math.sqrt(a0)) * e(off_m1 + a)); labels.append(("Rem1", a * (db + 1)))
        psis.append(e(off_d + 1)); phis.append(math.sqrt(sch0) * e(off_m1 + a)); labels.append(("Rem1", a * (db + 1) + db))

    Phi = np.array(phis, dtype=np.complex128)
    Psi = np.array(psis, dtype=np.complex128)
    assert len(Phi) == 8 * ds + 2 * (da + db) + 2
    nrm2 = np.sum(np.abs(Psi) ** 2, axis=1)
    tp_err = float(np.max(np.abs((Phi.T * nrm2[None, :]) @ Phi.conj() - np.eye(D))))
    assert tp_err < 1e-14, f"TP error too large: {tp_err}"
    return Phi, Psi, labels, D, tp_err, (off_in, off_m1, off_m2, off_o, off_d, da, db, ds)


def build_mub_D6(alpha_sq=11 / 36, beta_sq=25 / 36):
    """Build closed-form zero-midpoint, zero-dump D = 6 MUB switch (12 rank-1 Kraus ops)."""
    D, ds = 6, 3
    w3 = np.exp(2j * np.pi / 3.0)
    idx = np.arange(3)
    U0 = (w3 ** (2 * np.outer(idx, idx))) / math.sqrt(3.0)
    U1 = (w3 ** np.outer(idx, idx)) / math.sqrt(3.0)
    alpha, beta = math.sqrt(alpha_sq), math.sqrt(beta_sq)
    phis, psis, labels = [], [], []
    for j in range(3):
        psi = np.zeros(D, dtype=np.complex128); psi[j] = beta
        phi = np.zeros(D, dtype=np.complex128); phi[3:] = U1[j, :]
        psis.append(psi); phis.append(phi); labels.append(("P", j))
    for i in range(3):
        psi = np.zeros(D, dtype=np.complex128); psi[3 + i] = beta
        phi = np.zeros(D, dtype=np.complex128); phi[:3] = U0[i, :]
        psis.append(psi); phis.append(phi); labels.append(("Q", i))
    for j in range(3):
        psi = np.zeros(D, dtype=np.complex128); psi[j] = alpha
        phi = np.zeros(D, dtype=np.complex128); phi[j] = 1.0
        psis.append(psi); phis.append(phi); labels.append(("S0", j))
    for i in range(3):
        psi = np.zeros(D, dtype=np.complex128); psi[3 + i] = alpha
        phi = np.zeros(D, dtype=np.complex128); phi[3 + i] = 1.0
        psis.append(psi); phis.append(phi); labels.append(("S1", i))
    Phi = np.array(phis, dtype=np.complex128)
    Psi = np.array(psis, dtype=np.complex128)
    assert len(Phi) == 12
    nrm2 = np.sum(np.abs(Psi) ** 2, axis=1)
    tp_err = float(np.max(np.abs((Phi.T * nrm2[None, :]) @ Phi.conj() - np.eye(D))))
    assert tp_err < 1e-14
    return Phi, Psi, labels, D, tp_err


def d3_exact_spec():
    """Exact rational specification of the 11-op all-real Q-Choi qutrit channel (Theorem 4)."""
    P_int = [[5, 2, 7], [-6, 5, 0], [-2, -8, 3], [-2, 2, 6], [5, 2, -2]]
    Q_int = [[10, 0, 0], [-2, 10, 0], [-1, 2, 10], [-10, 0, 3], [-4, -9, 0]]
    c = Fraction(24, 25)
    us = [[Fraction(P_int[a][i], 10) * c for i in range(3)] for a in range(5)]
    vs = [[Fraction(Q_int[a][i], 1) for i in range(3)] for a in range(5)]
    ws = [Fraction(1, sum(x * x for x in v)) for v in vs]
    R = [[Fraction(1 if i == j else 0) - sum(us[a][i] * us[a][j] for a in range(5)) for j in range(3)] for i in range(3)]
    dd = [R[i][i] - sum(abs(R[i][j]) for j in range(3) if j != i) for i in range(3)]
    for i in range(3):
        for j in range(i + 1, 3):
            rij = R[i][j]
            vec = [Fraction(0)] * 3; vec[i] = Fraction(1); vec[j] = Fraction(1 if rij > 0 else -1)
            us.append(vec); vs.append([Fraction(1), Fraction(0), Fraction(0)]); ws.append(abs(rij))
    for i in range(3):
        vec = [Fraction(0)] * 3; vec[i] = Fraction(1)
        us.append(vec); vs.append([Fraction(1), Fraction(0), Fraction(0)]); ws.append(dd[i])
    return us, vs, ws


# ============================================================================
# 3. Exact Rational Certificates (Matching Lean 4 v1.2.0 Bit-for-Bit)
# ============================================================================

def ln_series_bounds(q: Fraction, M: int):
    x = (q - 1) / (q + 1)
    x2 = x * x
    lo = Fraction(0); xp = x
    for m in range(M):
        lo += Fraction(2, 2 * m + 1) * xp
        xp *= x2
    hi = lo + Fraction(2, 2 * M + 1) * xp / (1 - x2)
    return lo, hi


def verify_exact_rational_certificates():
    print("=== 1. EXACT RATIONAL CERTIFICATES (MATCHING LEAN 4 v1.2.0) ===")
    ln2_lo = Fraction(6931471, 10000000)
    ln2_hi = Fraction(6931472, 10000000)
    l43_lo, l43_hi = ln_series_bounds(Fraction(4, 3), 6)
    l98_lo, l98_hi = ln_series_bounds(Fraction(9, 8), 5)
    assert ln2_lo < 2 * l43_lo + l98_lo and 2 * l43_hi + l98_hi < ln2_hi

    l54_lo, _ = ln_series_bounds(Fraction(5, 4), 6)
    log2_5_lo = Fraction(2321928, 1000000)
    assert log2_5_lo < 2 + l54_lo / ln2_hi
    h2_15_lo = log2_5_lo - Fraction(8, 5)

    c1_49, c2_49 = Fraction(4811, 3125), Fraction(608233, 1000000)
    c1_63, c2_63 = Fraction(197221, 125000), Fraction(294287, 500000)
    c1_74, c2_74 = Fraction(1643857, 1000000), Fraction(278197, 500000)
    c1_6,  c2_6  = Fraction(618483, 250000), Fraction(57261, 200000)
    assert 1 + ln_series_bounds(Fraction(125, 86), 5)[1] / ln2_lo <= c1_49
    assert ln_series_bounds(Fraction(125, 82), 5)[1] / ln2_lo <= c2_49
    assert 1 + ln_series_bounds(Fraction(100, 67), 5)[1] / ln2_lo <= c1_63
    assert ln_series_bounds(Fraction(200, 133), 5)[1] / ln2_lo <= c2_63
    assert 1 + ln_series_bounds(Fraction(25, 16), 5)[1] / ln2_lo <= c1_74
    assert ln_series_bounds(Fraction(25, 17), 5)[1] / ln2_lo <= c2_74
    assert 2 + ln_series_bounds(Fraction(25, 18), 5)[1] / ln2_lo <= c1_6
    assert ln_series_bounds(Fraction(50, 41), 5)[1] / ln2_lo <= c2_6

    def h2_gibbs(p, c1, c2):
        return p * c1 + (1 - p) * c2

    q_mix = Fraction(1, 5)
    slope = Fraction(6, 5)  # EXACT (1 - 2q) * log_2((1-q)/q) = (3/5)*2 = 6/5!

    # Theorem 1a: D = 49 (d_s = 10 = 2 x 5, H2 x F5, 96 ops)
    r10_lo, r10_hi = Fraction(31622, 10000), Fraction(31623, 10000)
    assert r10_lo ** 2 < 10 < r10_hi ** 2
    lam, mu, s, delta, dm = Fraction(1, 20), Fraction(3, 5), Fraction(1, 50), Fraction(1, 1000), Fraction(5, 4)
    alpha_sq_u = (lam * mu) ** 2 * (1 + delta) / r10_lo
    delta_m = dm * ((1 + lam ** 2) * s * mu) ** 2
    gam_sq = 1 - (1 + lam ** 2) * mu ** 2 - delta_m
    a0_l = 1 - (1 + lam ** 2) * s ** 2 - alpha_sq_u
    b0 = (1 + lam ** 2) * s * mu
    sch0_l = delta_m - b0 ** 2 / a0_l
    ppt_lhs_u = Fraction(1) / (1 + delta) + (lam * mu) ** 2 / (gam_sq * r10_lo)
    sig1 = Fraction(1, 2) * (lam * mu * s) ** 2
    w_u = (1 + delta) / r10_lo
    u_u = q_mix + (1 - 2 * q_mix) * (w_u / (1 + w_u))
    d_out = sig1 * ((1 + w_u) * (1 - h2_gibbs(u_u, c1_49, c2_49)) - w_u * (1 - h2_15_lo))
    tot_49 = 2 * (d_out - slope * (Fraction(1, 2) * (lam ** 2 * mu * s) ** 2 + Fraction(1, 2) * delta_m * (lam * s) ** 2))
    assert gam_sq > 0 and a0_l > 0 and sch0_l > 0 and ppt_lhs_u < 1 and tot_49 > Fraction(740, 10 ** 12)
    print(f"  [PASS] Theorem 1a (D=49, H2xF5, 96 ops, q=1/5): PPT_LHS_U={float(ppt_lhs_u):.6f} < 1, P^(1) >= {float(tot_49):.6e} > 7.40e-10")

    # Theorem 1b: D = 63 (all-real d_s = 12, H12, 124 ops)
    r12_lo, r12_hi = Fraction(34641, 10000), Fraction(34642, 10000)
    assert r12_lo ** 2 < 12 < r12_hi ** 2
    lam, mu, s, delta, dm = Fraction(1, 12), Fraction(3, 5), Fraction(1, 20), Fraction(1, 400), Fraction(5, 4)
    alpha_sq_u = (lam * mu) ** 2 * (1 + delta) / r12_lo
    delta_m = dm * ((1 + lam ** 2) * s * mu) ** 2
    gam_sq = 1 - (1 + lam ** 2) * mu ** 2 - delta_m
    a0_l = 1 - (1 + lam ** 2) * s ** 2 - alpha_sq_u
    b0 = (1 + lam ** 2) * s * mu
    sch0_l = delta_m - b0 ** 2 / a0_l
    ppt_lhs_u = Fraction(1) / (1 + delta) + (lam * mu) ** 2 / (gam_sq * r12_lo)
    sig1 = Fraction(1, 2) * (lam * mu * s) ** 2
    w_u = (1 + delta) / r12_lo
    u_u = q_mix + (1 - 2 * q_mix) * (w_u / (1 + w_u))
    d_out = sig1 * ((1 + w_u) * (1 - h2_gibbs(u_u, c1_63, c2_63)) - w_u * (1 - h2_15_lo))
    tot_63 = 2 * (d_out - slope * (Fraction(1, 2) * (lam ** 2 * mu * s) ** 2 + Fraction(1, 2) * delta_m * (lam * s) ** 2))
    assert gam_sq > 0 and a0_l > 0 and sch0_l > 0 and ppt_lhs_u < 1 and tot_63 > Fraction(689, 10 ** 10)
    print(f"  [PASS] Theorem 1b (D=63, H12 all-real, 124 ops, q=1/5): PPT_LHS_U={float(ppt_lhs_u):.6f} < 1, P^(1) >= {float(tot_63):.6e} > 6.89e-8")

    # Theorem 2: D = 74 (all-real exact Q Choi, d_s = 16 = 4 x 4, H4 x H4, 146 ops)
    lam, mu, s, delta, dm = Fraction(1, 8), Fraction(3, 5), Fraction(1, 10), Fraction(1, 200), Fraction(5, 4)
    sqd = Fraction(4, 1)
    alpha_sq = (lam * mu) ** 2 * (1 + delta) / sqd
    delta_m = dm * ((1 + lam ** 2) * s * mu) ** 2
    gam_sq = 1 - (1 + lam ** 2) * mu ** 2 - delta_m
    a0 = 1 - (1 + lam ** 2) * s ** 2 - alpha_sq
    b0 = (1 + lam ** 2) * s * mu
    sch0 = delta_m - b0 ** 2 / a0
    ppt_lhs = Fraction(1) / (1 + delta) + (lam * mu) ** 2 / (gam_sq * sqd)
    sig1 = Fraction(1, 2) * (lam * mu * s) ** 2
    w = (1 + delta) / sqd
    u = q_mix + (1 - 2 * q_mix) * (w / (1 + w))
    d_out = sig1 * ((1 + w) * (1 - h2_gibbs(u, c1_74, c2_74)) - w * (1 - h2_15_lo))
    tot_74 = 2 * (d_out - slope * (Fraction(1, 2) * (lam ** 2 * mu * s) ** 2 + Fraction(1, 2) * delta_m * (lam * s) ** 2))
    assert gam_sq > 0 and a0 > 0 and sch0 > 0 and ppt_lhs < 1 and tot_74 > Fraction(838, 10 ** 9)
    print(f"  [PASS] Theorem 2  (D=74, H4xH4 EXACT Q Choi, 146 ops, q=1/5): PPT_LHS={float(ppt_lhs):.6f} < 1, P^(1) >= {float(tot_74):.6e} > 8.38e-7")

    # Theorem 3: D = 6 (d_s = 3, 12 ops, zero-midpoint zero-dump MUB switch)
    r3_lo, r3_hi = Fraction(1732, 1000), Fraction(17321, 10000)
    assert r3_lo ** 2 < 3 < r3_hi ** 2
    a2_6, b2_6 = Fraction(11, 36), Fraction(25, 36)
    assert a2_6 + b2_6 == 1
    ppt_gap_6 = Fraction(1, 2) * (Fraction(4, 3) * a2_6 * b2_6 - (b2_6 ** 2) / r3_lo)
    w_6 = 2 * a2_6 / b2_6
    p12_6 = (w_6 ** 12) / (1 + w_6 ** 12)
    rate_6 = 1 - h2_gibbs(p12_6, c1_6, c2_6) - p12_6
    assert ppt_gap_6 > Fraction(224, 100000) and w_6 == Fraction(22, 25) and rate_6 > Fraction(148, 1000)
    print(f"  [PASS] Theorem 3  (D=6, 12 ops, zero-dump MUB): strict minPT >= {float(ppt_gap_6):.5e} > 2.24e-3, w=22/25, n=12 rate >= {float(rate_6):.6f} > 0.148")

    # Theorem 4: d = 3 (11-op all-real exact Q Choi qutrit: exact TP, Gershgorin+Cholesky PPT & CCNR > 1.01!)
    us, vs, ws = d3_exact_spec()
    m = 11
    for i in range(3):
        for j in range(3):
            val = sum(ws[a] * sum(x * x for x in vs[a]) * us[a][i] * us[a][j] for a in range(m))
            assert val == (1 if i == j else 0)
    C_raw = [[sum(us[a][k] * vs[b][k] for k in range(3)) for b in range(m)] for a in range(m)]
    Jp_TR = [[Fraction(0)] * 9 for _ in range(9)]
    Jm_TR = [[Fraction(0)] * 9 for _ in range(9)]
    for a in range(m):
        for b in range(m):
            wab = ws[a] * ws[b]; cab = C_raw[a][b]; cba = C_raw[b][a]
            v_ba = [us[b][r] * vs[a][c] for r in range(3) for c in range(3)]
            v_aa = [us[a][r] * vs[a][c] for r in range(3) for c in range(3)]
            v_bb = [us[b][r] * vs[b][c] for r in range(3) for c in range(3)]
            for i in range(9):
                for j in range(9):
                    tA = wab * cab * cab * v_ba[i] * v_ba[j]
                    tB = wab * cab * cba * v_aa[i] * v_bb[j]
                    Jp_TR[i][j] += Fraction(1, 2) * (tA + tB)
                    Jm_TR[i][j] += Fraction(1, 2) * (tA - tB)
    Jm = [[Jm_TR[(j // 3) * 3 + (i % 3)][(i // 3) * 3 + (j % 3)] for j in range(9)] for i in range(9)]
    tr_m = sum(Jm[i][i] for i in range(9))
    U_int = [
        [-64, -208, -22, -208, 328, 301, -22, 301, 774],
        [170, -354, -41, -86, 64, -158, -117, 792, -383],
        [-71, -841, -78, 111, 189, -165, -12, -428, -54],
        [170, -86, -117, -354, 64, 792, -41, -158, -383],
        [778, 34, -371, 34, -117, -135, -371, -135, 216],
        [-282, 177, -852, 133, 309, -41, 133, 50, -95],
        [-71, 111, -12, -841, 189, -428, -78, -165, -54],
        [-282, 133, 133, 177, 309, 50, -852, -41, -95],
        [380, 186, 278, 186, 767, -60, 278, -60, -131],
    ]
    G_Jp = [
        [507, 12, -50, 150, 74, -2, 55, -24, 27],
        [0, 484, 47, 130, -158, -120, 133, 58, 8],
        [0, 0, 386, 9, 13, -72, 61, -19, -82],
        [0, 0, 0, 535, -18, -22, -112, -20, -3],
        [0, 0, 0, 0, 324, 24, 44, 204, -8],
        [0, 0, 0, 0, 0, 243, 423, 37, -103],
        [0, 0, 0, 0, 0, 0, 212, -169, -16],
        [0, 0, 0, 0, 0, 0, 0, 387, 15],
        [0, 0, 0, 0, 0, 0, 0, 0, 147],
    ]
    G_Jm = [
        [222, -61, -90, 241, -60, -11, -127, 44, -5],
        [0, 341, 102, -75, 50, 123, -220, 90, -45],
        [0, 0, 362, 65, -56, -151, -10, -34, -51],
        [0, 0, 0, 477, 73, -69, -98, 20, 37],
        [0, 0, 0, 0, 178, -32, 78, 300, -18],
        [0, 0, 0, 0, 0, 193, -241, -84, 6],
        [0, 0, 0, 0, 0, 0, 225, 61, 56],
        [0, 0, 0, 0, 0, 0, 0, 336, 38],
        [0, 0, 0, 0, 0, 0, 0, 0, 97],
    ]
    G_IU = [
        [101, -1, -7, -1, -1, -2, -7, -2, 2],
        [0, 103, 6, -3, -1, -1, -3, 1, -5],
        [0, 0, 101, -3, -1, -2, -3, -1, -1],
        [0, 0, 0, 103, -1, 1, 6, -1, -5],
        [0, 0, 0, 0, 104, 2, -1, 2, 0],
        [0, 0, 0, 0, 0, 108, -1, 6, 0],
        [0, 0, 0, 0, 0, 0, 101, -2, -1],
        [0, 0, 0, 0, 0, 0, 0, 108, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 104],
    ]
    IU = [[Fraction(1 if i == j else 0) - Fraction(sum(U_int[k][i] * U_int[k][j] for k in range(9)), 1000000) for j in range(9)] for i in range(9)]

    def assert_strict_dd(M, G):
        for i in range(9):
            diag = M[i][i] - Fraction(sum(G[k][i] * G[k][i] for k in range(9)), 1000000)
            off = sum(abs(M[i][j] - Fraction(sum(G[k][i] * G[k][j] for k in range(9)), 1000000)) for j in range(9) if j != i)
            assert diag > off

    assert_strict_dd(Jp_TR, G_Jp)
    assert_strict_dd(Jm_TR, G_Jm)
    assert_strict_dd(IU, G_IU)
    wit = sum(Fraction(U_int[r1 * 3 + r2][b1 * 3 + b2], 1000) * Jm[r1 * 3 + b1][r2 * 3 + b2]
              for r1 in range(3) for r2 in range(3) for b1 in range(3) for b2 in range(3))
    assert tr_m > 0 and wit > Fraction(101, 100) * tr_m
    print(f"  [PASS] Theorem 4  (d=3, 11-op exact Q Choi qutrit): exact TP, strict DD PPT (Jp_TR, Jm_TR), "
          f"||U||_op < 1, Tr(U^T R(J_-))/Tr(J_-) = {float(wit/tr_m):.6f} > 1.01 > 1!")


# ============================================================================
# 4. 80-Digit mpmath Bounds & 60-Digit Full-Space Checks at D = 6 & d = 3
# ============================================================================

def verify_mpmath_high_precision():
    print("\n=== 2. HIGH-PRECISION MPMATH AUDIT (80-DIGIT BOUNDS + 60-DIGIT D=6 & d=3) ===")
    mp.mp.dps = 80

    def mp_h2(p):
        if p <= 0 or p >= 1:
            return mp.mpf(0)
        return -(p * mp.log(p) + (1 - p) * mp.log(1 - p)) / mp.log(2)

    q_mix = mp.mpf(1) / 5
    slope = mp.mpf(6) / 5
    for name, ds, lam_q, mu_q, s_q, del_q in [
        ("D=49 (d_s=10, H2xF5)", 10, Fraction(1, 20), Fraction(3, 5), Fraction(1, 50), Fraction(1, 1000)),
        ("D=63 (d_s=12, H12)",   12, Fraction(1, 12), Fraction(3, 5), Fraction(1, 20), Fraction(1, 400)),
        ("D=74 (d_s=16, H4xH4)", 16, Fraction(1, 8),  Fraction(3, 5), Fraction(1, 10), Fraction(1, 200)),
    ]:
        lam = mp.mpf(lam_q.numerator) / lam_q.denominator
        mu = mp.mpf(mu_q.numerator) / mu_q.denominator
        s = mp.mpf(s_q.numerator) / s_q.denominator
        delta = mp.mpf(del_q.numerator) / del_q.denominator
        sqd = mp.sqrt(ds)
        delta_m = (mp.mpf(5) / 4) * ((1 + lam ** 2) * s * mu) ** 2
        gam_sq = 1 - (1 + lam ** 2) * mu ** 2 - delta_m
        lhs = 1 / (1 + delta) + (lam * mu) ** 2 / (gam_sq * sqd)
        assert lhs < 1
        sig1 = mp.mpf("0.5") * (lam * mu * s) ** 2
        w = (1 + delta) / sqd
        u = q_mix + (1 - 2 * q_mix) * (w / (1 + w))
        d_out = sig1 * ((1 + w) * (1 - mp_h2(u)) - w * (1 - mp_h2(q_mix)))
        drag = slope * (mp.mpf("0.5") * (lam ** 2 * mu * s) ** 2 + mp.mpf("0.5") * delta_m * (lam * s) ** 2)
        tot = 2 * (d_out - drag)
        assert tot > 0
        print(f"  [PASS] 80-digit {name}: PPT_LHS={mp.nstr(lhs, 10)}, P^(1) >= {mp.nstr(tot, 8)} ({mp.nstr(tot / (2 * sig1), 5)} * sig)")

    # 60-digit full-space 36 x 36 Hermitian eigenvalue check of D = 6 (12 ops)!
    mp.mp.dps = 60
    w3 = mp.exp(2j * mp.pi / 3)
    sq3 = mp.sqrt(3)
    a6, b6 = mp.sqrt(mp.mpf(11) / 36), mp.sqrt(mp.mpf(25) / 36)
    U0 = [[(w3 ** (2 * i * j)) / sq3 for j in range(3)] for i in range(3)]
    U1 = [[(w3 ** (j * i)) / sq3 for i in range(3)] for j in range(3)]
    phis, psis = [], []
    for j in range(3):
        psi = [mp.mpc(0)] * 6; psi[j] = b6
        phi = [mp.mpc(0)] * 6
        for i in range(3): phi[3 + i] = U1[j][i]
        psis.append(psi); phis.append(phi)
    for i in range(3):
        psi = [mp.mpc(0)] * 6; psi[3 + i] = b6
        phi = [mp.mpc(0)] * 6
        for j in range(3): phi[j] = U0[i][j]
        psis.append(psi); phis.append(phi)
    for j in range(3):
        psi = [mp.mpc(0)] * 6; psi[j] = a6; phi = [mp.mpc(0)] * 6; phi[j] = mp.mpc(1)
        psis.append(psi); phis.append(phi)
    for i in range(3):
        psi = [mp.mpc(0)] * 6; psi[3 + i] = a6; phi = [mp.mpc(0)] * 6; phi[3 + i] = mp.mpc(1)
        psis.append(psi); phis.append(phi)

    C = [[sum(mp.conj(phis[a][k]) * psis[b][k] for k in range(6)) for b in range(12)] for a in range(12)]
    Jp = mp.zeros(36, 36); Jm = mp.zeros(36, 36)
    for a in range(12):
        for b in range(12):
            c2 = abs(C[a][b]) ** 2
            cc = C[a][b] * mp.conj(C[b][a])
            v_ba = [phis[b][r] * psis[a][c] for r in range(6) for c in range(6)]
            v_aa = [phis[a][r] * psis[a][c] for r in range(6) for c in range(6)]
            v_bb = [phis[b][r] * psis[b][c] for r in range(6) for c in range(6)]
            for i in range(36):
                for j in range(36):
                    tA = mp.mpf("0.5") * c2 * v_ba[i] * mp.conj(v_ba[j])
                    tB = mp.mpf("0.5") * cc * v_aa[i] * mp.conj(v_bb[j])
                    Jp[i, j] += tA + tB
                    Jm[i, j] += tA - tB
    evp = [mp.re(x) for x in mp.eighe(Jp, eigvals_only=True)]
    evm = [mp.re(x) for x in mp.eighe(Jm, eigvals_only=True)]
    exact_gap = mp.mpf("0.5") * (mp.mpf(4) / 3 * (mp.mpf(11) / 36) * (mp.mpf(25) / 36) - (mp.mpf(25) / 36) ** 2 / sq3)
    assert abs(min(evp) - exact_gap) < mp.mpf("1e-55") and abs(min(evm) - exact_gap) < mp.mpf("1e-55")
    print(f"  [PASS] 60-digit D = 6 (36 x 36 full space, ALL 12 ops): min(Jp_TR)={mp.nstr(min(evp), 10)}, "
          f"min(Jm_TR)={mp.nstr(min(evm), 10)} (exact analytic match to <1e-55!)")


# ============================================================================
# 5. Complex Master Identity, Exhaustive Interference & Direct Sector Audits
# ============================================================================

def S_vn_exact(M):
    ev = np.linalg.eigvalsh(0.5 * (M + M.conj().T))
    ev = ev[ev > 1e-18]
    return -float(np.sum(ev * np.log2(ev)))


def h2_flt(p):
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -(p * math.log2(p) + (1.0 - p) * math.log2(1.0 - p))


def verify_complex_master_identity():
    rng = np.random.default_rng(42)
    d, m = 4, 7
    Phi = rng.standard_normal((m, d)) + 1j * rng.standard_normal((m, d))
    Psi = rng.standard_normal((m, d)) + 1j * rng.standard_normal((m, d))
    C = Phi.conj() @ Psi.T
    V1 = C[:, :, None, None] * Phi.conj()[None, :, :, None] * Psi[:, None, None, :]
    Up = (0.5 * (V1 + V1.transpose(1, 0, 2, 3))).reshape(m * m, d * d)
    Um = (0.5 * (V1 - V1.transpose(1, 0, 2, 3))).reshape(m * m, d * d)
    Jp_naive = (Up.T @ Up.conj()).reshape(d, d, d, d).transpose(2, 1, 0, 3).reshape(d * d, d * d)
    Jm_naive = (Um.T @ Um.conj()).reshape(d, d, d, d).transpose(2, 1, 0, 3).reshape(d * d, d * d)
    V_diag = (Phi[:, :, None] * Psi[:, None, :]).reshape(m, d * d)
    B_TR = V_diag.T @ (C * C.T.conj()) @ V_diag.conj()
    M_k = np.einsum("ab,ac,ad->bcd", np.abs(C) ** 2, Psi, Psi.conj())
    A_TR = np.einsum("br,bs,bcd->rcsd", Phi, Phi.conj(), M_k, optimize=True).reshape(d * d, d * d)
    scale = max(float(np.max(np.abs(Jp_naive))), float(np.max(np.abs(Jm_naive))), 1.0)
    ep = float(np.max(np.abs(0.5 * (A_TR + B_TR) - Jp_naive))) / scale
    em = float(np.max(np.abs(0.5 * (A_TR - B_TR) - Jm_naive))) / scale
    assert ep < 1e-14 and em < 1e-14
    print(f"  [PASS] Complex Rank-1 Master Identity vs naive Choi PT: rel_err=({ep:.2e}, {em:.2e})")


def verify_factored_noisy_sectors(name, Ha, Hb, lam, mu, s, delta, q=0.2):
    Phi, Psi, labels, D, tp_err, meta = build_factored_channel(Ha, Hb, lam, mu, s, delta)
    off_in, off_m1, off_m2, off_o, off_d, da, db, ds = meta
    m = len(Phi)
    C = Phi.conj() @ Psi.T
    interfering = {(labels[a][0], labels[b][0]) for a in range(m) for b in range(m)
                   if a != b and abs(C[a, b] * np.conj(C[b, a])) > 1e-30}
    assert interfering == {("P", "Q"), ("Q", "P")}

    # Direct Kraus-level audit of output sector under noisy ensemble rho_0 = (1-q)sig0 + q sig1
    r0_in = np.array([(1.0 - q) / ds] * ds + [q / ds] * ds)
    r1_in = np.array([q / ds] * ds + [(1.0 - q) / ds] * ds)
    out_sl = slice(off_o, off_o + 2 * ds)
    in_sl = slice(off_in, off_in + 2 * ds)
    W_out_p = []
    for a in range(m):
        for b in range(m):
            ab = C[a, b] * np.outer(Psi[a, out_sl], Phi[b, in_sl].conj())
            ba = C[b, a] * np.outer(Psi[b, out_sl], Phi[a, in_sl].conj())
            wp = 0.5 * (ab + ba)
            if np.linalg.norm(wp) > 1e-18:
                W_out_p.append(wp)
    Wa = np.array(W_out_p)
    nw = len(W_out_p)
    B0 = np.einsum("kab,b,kcb->ac", Wa, r0_in, Wa.conj())
    t_out = float(np.real(np.trace(B0)))
    p_err_b = float(np.real(np.trace(B0[ds:, ds:]))) / t_out
    chiB = t_out * (1.0 - h2_flt(p_err_b))
    M0 = (Wa * np.sqrt(r0_in)[None, None, :]).reshape(nw, 4 * ds * ds)
    M1 = (Wa * np.sqrt(r1_in)[None, None, :]).reshape(nw, 4 * ds * ds)
    E0 = M0.conj().T @ M0; E1 = M1.conj().T @ M1
    Mb = np.hstack([M0, M1]) / math.sqrt(2.0); Eb = Mb.conj().T @ Mb
    chiE = S_vn_exact(Eb) - 0.5 * (S_vn_exact(E0) + S_vn_exact(E1))

    alpha_sq = (lam * mu) ** 2 * (1.0 + delta) / math.sqrt(ds)
    w_flip = 0.5 * s ** 2 * alpha_sq
    chiE_exp = w_flip * (1.0 - h2_flt(q))
    assert abs(chiE - chiE_exp) / chiE_exp < 1e-10
    assert chiB - chiE > 0.0
    print(f"  [PASS] {name}: D={D} ({da}x{db}), m={m}, TP={tp_err:.1e}, unique={{P,Q}}, "
          f"q={q}, chiB(OUT)={chiB:.4e}, chiE(OUT)={chiE:.4e} (rel_err={abs(chiE-chiE_exp)/chiE_exp:.1e}), "
          f"Delta_out(+)={chiB-chiE:+.4e}")
    return Phi, Psi, D


def verify_D6_direct_sectors():
    Phi, Psi, labels, D, tp_err = build_mub_D6()
    m = len(Phi)
    C = Phi.conj() @ Psi.T
    interfering = {(labels[a][0], labels[b][0]) for a in range(m) for b in range(m)
                   if a != b and abs(C[a, b] * np.conj(C[b, a])) > 1e-30}
    assert interfering == {("P", "Q"), ("Q", "P")}
    K = np.einsum("ai,aj->aij", Psi, Phi.conj())
    W = np.array([0.5 * (K[a] @ K[b] - K[b] @ K[a]) for a in range(m) for b in range(m)])

    def eve_mat(x, y):
        sx = slice(0, 3) if x == 0 else slice(3, 6)
        sy = slice(0, 3) if y == 0 else slice(3, 6)
        M = W[:, sy, sx].reshape(m * m, 9) / math.sqrt(3.0)
        return M @ M.conj().T

    E00, E11 = eve_mat(0, 0), eve_mat(1, 1)
    E01, E10 = eve_mat(0, 1), eve_mat(1, 0)
    c0 = float(np.real(np.trace(E00))); f0 = float(np.real(np.trace(E01)))
    diff_corr = float(np.linalg.norm(E00 - E11))
    ov = float(np.real(np.trace(E00 @ E01)))
    assert diff_corr < 1e-15 and abs(ov) < 1e-15 and abs(f0 / c0 - 22 / 25) < 1e-14
    print(f"  [PASS] D=6 (12 ops, zero-dump MUB): TP={tp_err:.1e}, unique={{P,Q}}, "
          f"corr={c0:.5f}, flip={f0:.5f}, w={f0/c0:.5f} (==22/25), ||E00-E11||={diff_corr:.2e}, Tr(E00 E01)={ov:.1e}")
    return Phi, Psi, D


# ============================================================================
# 6. Full-Space Dense Eigenvalue Verification
# ============================================================================

def verify_dense_full_pt(name, Phi, Psi, D, expect_strict_pos=None):
    t0 = time.time()
    m = len(Phi)
    C = Phi.conj() @ Psi.T
    V_diag = (Phi[:, :, None] * Psi[:, None, :]).reshape(m, D * D)
    B_TR = V_diag.T @ (C * C.T.conj()) @ V_diag.conj()
    M_k = np.einsum("ab,ac,ad->bcd", np.abs(C) ** 2, Psi, Psi.conj())
    A_TR = np.einsum("br,bs,bcd->rcsd", Phi, Phi.conj(), M_k, optimize=True).reshape(D * D, D * D)
    Jp_TR = 0.5 * (A_TR + B_TR)
    Jm_TR = 0.5 * (A_TR - B_TR)
    min_p = float(np.min(np.linalg.eigvalsh(0.5 * (Jp_TR + Jp_TR.conj().T))))
    min_m = float(np.min(np.linalg.eigvalsh(0.5 * (Jm_TR + Jm_TR.conj().T))))
    if expect_strict_pos is not None:
        assert min_p > expect_strict_pos and min_m > expect_strict_pos
    else:
        assert min_p > -1e-14 and min_m > -1e-14
    dt = time.time() - t0
    print(f"  [PASS] {name} FULL {D*D}x{D*D} dense eigvalsh ({dt:.1f}s): min(Jp_TR)={min_p:+.3e}, min(Jm_TR)={min_m:+.3e}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--fast", action="store_true", help="Skip 5476x5476 dense eigvalsh at D = 74")
    args = parser.parse_args()

    t_start = time.time()
    verify_exact_rational_certificates()
    verify_mpmath_high_precision()

    print("\n=== 3. MASTER IDENTITY, EXHAUSTIVE INTERFERENCE & DIRECT SECTOR AUDITS ===")
    verify_complex_master_identity()
    Phi6, Psi6, D6 = verify_D6_direct_sectors()
    Phi49, Psi49, D49 = verify_factored_noisy_sectors("D=49 (H2xF5)", hadamard_2(), fourier_5(), 1/20, 3/5, 1/50, 1/1000)
    Phi63, Psi63, D63 = verify_factored_noisy_sectors("D=63 (H12 real)", hadamard_12(), np.ones((1, 1), complex), 1/12, 3/5, 1/20, 1/400)
    Phi74, Psi74, D74 = verify_factored_noisy_sectors("D=74 (H4xH4 Q-Choi)", hadamard_4(), hadamard_4(), 1/8, 3/5, 1/10, 1/200)

    print("\n=== 4. DIRECT FULL-SPACE DENSE EIGENVALUE VERIFICATION OF J_+^{T_R} AND J_-^{T_R} ===")
    # d = 3 (11 ops) dense check + float CCNR
    us, vs, ws = d3_exact_spec()
    Phi3 = np.array([[float(x) for x in u] for u in us], dtype=np.complex128)
    Psi3 = np.array([[math.sqrt(float(ws[a])) * float(x) for x in vs[a]] for a in range(11)], dtype=np.complex128)
    verify_dense_full_pt("d=3 (11-op Q-Choi qutrit)", Phi3, Psi3, 3, expect_strict_pos=0.007)
    verify_dense_full_pt("D=6 (12-op MUB switch)", Phi6, Psi6, D6, expect_strict_pos=0.0022)
    verify_dense_full_pt("D=49 (H2xF5, 96 ops)", Phi49, Psi49, D49)
    verify_dense_full_pt("D=63 (H12 real, 124 ops)", Phi63, Psi63, D63)
    if not args.fast:
        verify_dense_full_pt("D=74 (H4xH4 Q-Choi, 146 ops)", Phi74, Psi74, D74)
    else:
        print("  [SKIP] D=74 dense 5476x5476 eigvalsh skipped (--fast).")

    print(f"\nALL v1.2.0 VERIFICATION CHECKS PASSED IN {time.time() - t_start:.1f}s.")


if __name__ == "__main__":
    main()
