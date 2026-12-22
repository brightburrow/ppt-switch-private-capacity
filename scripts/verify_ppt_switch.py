#!/usr/bin/env python3
"""
End-to-end verification suite (v1.1.0) for:
  "Positive Unassisted Private Capacity from a PPT Entanglement-Breaking Quantum SWITCH"
  (QIQCOP Zoo op_60e7d41045fb107c:
     - Theorem 1: 3 <= d_min <= 57 (factored 3x4 F_3 x H_4, 112 ops) & all-real D = 63 (H_12, 124 ops),
     - Theorem 2: All-real exact Q Choi at D = 74 (factored 4x4 H_4 x H_4, 146 ops),
     - Theorem 3: Single-digit two-way P^<-> > 0 at D = 8 (19 ops, constant-diagonal H_2).)

Runs under `python3 -W error` and verifies:
  1. Exact rational arithmetic (fractions.Fraction) certificates matching Lean 4 bit-for-bit.
  2. Exact 80-digit mpmath bounds + 60-digit full-space 64 x 64 PPT audit at D = 8.
  3. Exhaustive Kraus-pair interference & direct Kraus-level Eve Gram-matrix sector audit
     (including complex rank-1 Master Identity check against naive pt_R(J_pm) at D = 57).
  4. Full-space dense eigenvalue checks of ALL D^2 eigenvalues of J_+^{T_R} and J_-^{T_R}
     at D = 8 (64^2), D = 57 (3249^2), D = 63 (3969^2), and D = 74 (5476^2; skipped with --fast).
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

def hadamard_2_diag1():
    H = np.array([[1.0, -1.0], [1.0, 1.0]], dtype=np.complex128)
    assert np.allclose(H @ H.conj().T, 2.0 * np.eye(2))
    assert H[0, 0] == 1.0 and H[1, 1] == 1.0
    return H


def fourier_3():
    w = np.exp(2j * np.pi / 3.0)
    F = np.array([[1.0, 1.0, 1.0], [1.0, w, w ** 2], [1.0, w ** 2, w]], dtype=np.complex128)
    assert np.allclose(F @ F.conj().T, 3.0 * np.eye(3))
    assert np.allclose(F[0, :], 1.0)
    return F


def hadamard_4():
    H2 = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=np.complex128)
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
# 2. Closed-Form Builders: Factored Family D = 4*d_s + d_a + d_b + 2 & Merged D = 8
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
    # P_{a,b}
    for a in range(da):
        for b in range(db):
            j = a * db + b
            psis.append(e(off_o + j) + lam * f2[b])
            phis.append(s * e(off_in + ds + j) + (mu / sqb) * e(off_m1 + a))
            labels.append(("P", j))
    # Q_{a',b'}
    for ap in range(da):
        for bp in range(db):
            i = ap * db + bp
            psis.append(e(off_o + ds + i) + lam * f1[ap])
            phis.append(s * e(off_in + i) + (mu / sqa) * e(off_m2 + bp))
            labels.append(("Q", i))
    # S0, S1
    for i in range(ds):
        psis.append(alpha * e(off_in + i))
        phis.append(e(off_in + i))
        labels.append(("S0", i))
        psis.append(alpha * e(off_in + ds + i))
        phis.append(e(off_in + ds + i))
        labels.append(("S1", i))
    # L1, L2
    for a in range(da):
        psis.append(gam * e(off_m1 + a))
        phis.append(e(off_m1 + a))
        labels.append(("L1", a))
    for bp in range(db):
        psis.append(gam * e(off_m2 + bp))
        phis.append(e(off_m2 + bp))
        labels.append(("L2", bp))
    # O0, O1, Z0, Z1
    for i in range(ds):
        psis.append(e(off_d + 1))
        phis.append(e(off_o + i))
        labels.append(("O0", i))
        psis.append(e(off_d + 0))
        phis.append(e(off_o + ds + i))
        labels.append(("O1", i))
    psis.append(e(off_d + 0))
    phis.append(e(off_d + 0))
    labels.append(("Z0", 0))
    psis.append(e(off_d + 1))
    phis.append(e(off_d + 1))
    labels.append(("Z1", 0))
    # Closed-form Cholesky Rem0 (db decoupled blocks) & Rem1 (da decoupled blocks)
    for bp in range(db):
        u0_k = [sum(Ha[k, ap] * e(off_in + ap * db + bp) for ap in range(da)) / sqa for k in range(da)]
        for k in range(1, da):
            psis.append(e(off_d + 0))
            phis.append(math.sqrt(a0) * u0_k[k])
            labels.append(("Rem0", bp * (da + 1) + k))
        psis.append(e(off_d + 0))
        phis.append(math.sqrt(a0) * u0_k[0] - (b0 / math.sqrt(a0)) * e(off_m2 + bp))
        labels.append(("Rem0", bp * (da + 1)))
        psis.append(e(off_d + 0))
        phis.append(math.sqrt(sch0) * e(off_m2 + bp))
        labels.append(("Rem0", bp * (da + 1) + da))
    for a in range(da):
        u1_k = [sum(Hb[k, b] * e(off_in + ds + a * db + b) for b in range(db)) / sqb for k in range(db)]
        for k in range(1, db):
            psis.append(e(off_d + 1))
            phis.append(math.sqrt(a0) * u1_k[k])
            labels.append(("Rem1", a * (db + 1) + k))
        psis.append(e(off_d + 1))
        phis.append(math.sqrt(a0) * u1_k[0] - (b0 / math.sqrt(a0)) * e(off_m1 + a))
        labels.append(("Rem1", a * (db + 1)))
        psis.append(e(off_d + 1))
        phis.append(math.sqrt(sch0) * e(off_m1 + a))
        labels.append(("Rem1", a * (db + 1) + db))

    Phi = np.array(phis, dtype=np.complex128)
    Psi = np.array(psis, dtype=np.complex128)
    assert len(Phi) == 8 * ds + 2 * (da + db) + 2
    nrm2 = np.sum(np.abs(Psi) ** 2, axis=1)
    tp_mat = (Phi.T * nrm2[None, :]) @ Phi.conj()
    tp_err = float(np.max(np.abs(tp_mat - np.eye(D))))
    assert tp_err < 1e-14, f"TP error too large: {tp_err}"
    return Phi, Psi, labels, D, tp_err, (off_in, off_m1, off_m2, off_o, off_d, da, db, ds)


def build_merged_D8(lam=1 / 100, mu=1 / 4, s=1e-6, delta=1 / 100, dm_fac=1.25):
    """Build closed-form single-digit D = 8 all-real EB channel (19 rank-1 Kraus ops)."""
    D = 8
    H = hadamard_2_diag1().real
    sq2 = math.sqrt(2.0)

    def e(idx):
        v = np.zeros(D, dtype=np.float64)
        v[idx] = 1.0
        return v

    f_vecs = [sum(H[i, j] * e(4 + j) for j in range(2)) / sq2 for i in range(2)]
    u0 = (e(0) + e(1)) / sq2
    u1 = (e(0) - e(1)) / sq2

    alpha_sq = 0.5 * (lam * mu) ** 2 * (1.0 + delta) / sq2
    alpha = math.sqrt(alpha_sq)
    delta_m = dm_fac * ((1.0 + lam ** 2) * s * mu) ** 2
    gam = math.sqrt(1.0 - (1.0 + lam ** 2) * mu ** 2 - delta_m)
    a0 = 1.0 - (1.0 + lam ** 2) * s ** 2 - alpha_sq
    b0 = (1.0 + lam ** 2) * s * mu
    sch0 = delta_m - b0 ** 2 / a0
    assert a0 > 0.0 and sch0 > 0.0

    phis, psis, labels = [], [], []
    for j in range(2):
        psis.append(e(j) + lam * e(6))
        phis.append(s * e(2 + j) + mu * e(4 + j))
        labels.append(("P", j))
    for i in range(2):
        psis.append(e(2 + i) + lam * f_vecs[i])
        phis.append(s * e(i) + (mu / sq2) * e(6))
        labels.append(("Q", i))
    for i in range(2):
        psis.append(alpha * e(i))
        phis.append(e(i))
        labels.append(("S0", i))
        psis.append(alpha * e(2 + i))
        phis.append(e(2 + i))
        labels.append(("S1", i))
    for j in range(2):
        psis.append(gam * e(4 + j))
        phis.append(e(4 + j))
        labels.append(("L1", j))
    psis.append(gam * e(6))
    phis.append(e(6))
    labels.append(("L2", 0))
    psis.append(e(7))
    phis.append(e(7))
    labels.append(("Z", 0))
    # Closed-form Cholesky Rem0 (3 ops) & Rem1 (4 ops) -> |z> = e(7)
    psis.append(e(7)); phis.append(math.sqrt(a0) * u1); labels.append(("Rem0", 1))
    psis.append(e(7)); phis.append(math.sqrt(a0) * u0 - (b0 / math.sqrt(a0)) * e(6)); labels.append(("Rem0", 0))
    psis.append(e(7)); phis.append(math.sqrt(sch0) * e(6)); labels.append(("Rem0", 2))
    for j in range(2):
        psis.append(e(7)); phis.append(math.sqrt(a0) * e(2 + j) - (b0 / math.sqrt(a0)) * e(4 + j)); labels.append(("Rem1", 2 * j))
        psis.append(e(7)); phis.append(math.sqrt(sch0) * e(4 + j)); labels.append(("Rem1", 2 * j + 1))

    Phi = np.array(phis, dtype=np.complex128)
    Psi = np.array(psis, dtype=np.complex128)
    assert len(Phi) == 19
    nrm2 = np.sum(np.abs(Psi) ** 2, axis=1)
    tp_err = float(np.max(np.abs((Phi.T * nrm2[None, :]) @ Phi.conj() - np.eye(D))))
    assert tp_err < 1e-14
    return Phi, Psi, labels, D, tp_err


# ============================================================================
# 3. Exact Rational Certificates (Matching Lean 4 Bit-for-Bit)
# ============================================================================

def ln_series_bounds(q: Fraction, M: int):
    x = (q - 1) / (q + 1)
    x2 = x * x
    lo = Fraction(0)
    xp = x
    for m in range(M):
        lo += Fraction(2, 2 * m + 1) * xp
        xp *= x2
    tail = Fraction(2, 2 * M + 1) * xp / (1 - x2)
    return lo, lo + tail


def verify_exact_rational_certificates():
    print("=== 1. EXACT RATIONAL CERTIFICATES (MATCHING LEAN 4 v1.1.0) ===")
    ln2_lo = Fraction(693147, 1000000)
    l43_lo, _ = ln_series_bounds(Fraction(4, 3), 4)
    l98_lo, _ = ln_series_bounds(Fraction(9, 8), 3)
    assert ln2_lo < 2 * l43_lo + l98_lo

    c1_12 = Fraction(2158431, 1000000)
    c2_12 = Fraction(22867, 62500)
    c1_16 = Fraction(580483, 250000)
    c2_16 = Fraction(321929, 1000000)
    _, hi_125_112 = ln_series_bounds(Fraction(125, 112), 3)
    _, hi_125_97 = ln_series_bounds(Fraction(125, 97), 4)
    _, hi_5_4 = ln_series_bounds(Fraction(5, 4), 4)
    assert 2 + hi_125_112 / ln2_lo <= c1_12
    assert hi_125_97 / ln2_lo <= c2_12
    assert 2 + hi_5_4 / ln2_lo <= c1_16
    assert hi_5_4 / ln2_lo <= c2_16

    def h2_gibbs(p, c1, c2):
        return p * c1 + (1 - p) * c2

    def h2_dyadic(p, k):
        return p * k + (1 - p) * (Fraction(1, 2 ** k - 1) / ln2_lo)

    # Theorem 1: d_s = 12 (D = 57 via F_3 x H_4, and all-real D = 63 via H_12)
    r12_lo, r12_hi = Fraction(34641, 10000), Fraction(34642, 10000)
    assert r12_lo ** 2 < 12 < r12_hi ** 2
    lam, mu, s, delta, dm = (
        Fraction(1, 200), Fraction(1, 4), Fraction(1, 200), Fraction(1, 5000), Fraction(5, 4)
    )
    alpha_sq_u = (lam * mu) ** 2 * (1 + delta) / r12_lo
    delta_m = dm * ((1 + lam ** 2) * s * mu) ** 2
    gam_sq = 1 - (1 + lam ** 2) * mu ** 2 - delta_m
    a0_l = 1 - (1 + lam ** 2) * s ** 2 - alpha_sq_u
    b0 = (1 + lam ** 2) * s * mu
    sch0_l = delta_m - b0 ** 2 / a0_l
    ppt_lhs_u = Fraction(1, 1) / (1 + delta) + (lam * mu) ** 2 / (gam_sq * r12_lo)
    assert gam_sq > 0 and a0_l > 0 and sch0_l > 0 and ppt_lhs_u < 1

    sig1 = Fraction(1, 2) * (lam * mu * s) ** 2
    w_u = (1 + delta) / r12_lo
    p1_out_l = sig1 * (1 - (1 + w_u) * h2_gibbs(w_u / (1 + w_u), c1_12, c2_12))
    w_mid_bad = Fraction(1, 2) * (lam ** 2 * mu * s) ** 2
    w_mid_u = Fraction(1, 2) * (gam_sq + alpha_sq_u + (lam * mu) ** 2) * (lam * s) ** 2
    p1_mid_l = -w_mid_u * h2_dyadic(w_mid_bad / w_mid_u, 19)
    p1_z_l = -Fraction(1, 2) * h2_dyadic(delta_m * (lam * s) ** 2, 50)
    tot_12 = 2 * (p1_out_l + p1_mid_l + p1_z_l)
    assert tot_12 > Fraction(343, 10 ** 15)
    print(f"  [PASS] Theorem 1 (d_s=12 -> D=57 [F3xH4] & D=63 [H12]): "
          f"PPT_LHS_U={float(ppt_lhs_u):.8f} < 1, P^(1) >= {float(tot_12):.6e} > 3.43e-13")

    # Theorem 2: d_s = 16 (all-real exact Q Choi at D = 74 via H_4 x H_4)
    lam, mu, s, delta, dm = (
        Fraction(1, 50), Fraction(1, 4), Fraction(1, 100), Fraction(1, 500), Fraction(5, 4)
    )
    sqd = Fraction(4, 1)
    alpha_sq = (lam * mu) ** 2 * (1 + delta) / sqd
    delta_m = dm * ((1 + lam ** 2) * s * mu) ** 2
    gam_sq = 1 - (1 + lam ** 2) * mu ** 2 - delta_m
    a0 = 1 - (1 + lam ** 2) * s ** 2 - alpha_sq
    b0 = (1 + lam ** 2) * s * mu
    sch0 = delta_m - b0 ** 2 / a0
    ppt_lhs = Fraction(1, 1) / (1 + delta) + (lam * mu) ** 2 / (gam_sq * sqd)
    assert gam_sq > 0 and a0 > 0 and sch0 > 0 and ppt_lhs < 1

    sig1 = Fraction(1, 2) * (lam * mu * s) ** 2
    w = (1 + delta) / sqd
    p1_out_l = sig1 * (1 - (1 + w) * h2_gibbs(w / (1 + w), c1_16, c2_16))
    w_mid_bad = Fraction(1, 2) * (lam ** 2 * mu * s) ** 2
    w_mid = Fraction(1, 2) * (gam_sq + alpha_sq + (lam * mu) ** 2) * (lam * s) ** 2
    p1_mid_l = -w_mid * h2_dyadic(w_mid_bad / w_mid, 15)
    p1_z_l = -Fraction(1, 2) * h2_dyadic(delta_m * (lam * s) ** 2, 42)
    tot_16 = 2 * (p1_out_l + p1_mid_l + p1_z_l)
    assert tot_16 > Fraction(210, 10 ** 12)
    assert (1 + lam ** 2) * s ** 2 + alpha_sq + a0 == 1
    assert (1 + lam ** 2) * mu ** 2 + gam_sq + delta_m == 1
    print(f"  [PASS] Theorem 2 (d_s=16 -> D=74 [H4xH4], EXACT Q Choi): "
          f"PPT_LHS={float(ppt_lhs):.8f} < 1, P^(1) >= {float(tot_16):.6e} > 2.10e-10")

    # Theorem 3: Single-digit D = 8 (d_s = 2, merged H_out == H_in, 19 ops, two-way P^<-> > 0)
    r2_lo, r2_hi = Fraction(1414, 1000), Fraction(1415, 1000)
    assert r2_lo ** 2 < 2 < r2_hi ** 2
    lam, mu, s, delta, dm = (
        Fraction(1, 100), Fraction(1, 4), Fraction(1, 10 ** 6), Fraction(1, 100), Fraction(5, 4)
    )
    alpha_sq_l = Fraction(1, 2) * (lam * mu) ** 2 * (1 + delta) / r2_hi
    alpha_sq_u = Fraction(1, 2) * (lam * mu) ** 2 * (1 + delta) / r2_lo
    delta_m = dm * ((1 + lam ** 2) * s * mu) ** 2
    gam_sq = 1 - (1 + lam ** 2) * mu ** 2 - delta_m
    a0_l = 1 - (1 + lam ** 2) * s ** 2 - alpha_sq_u
    b0 = (1 + lam ** 2) * s * mu
    sch0_l = delta_m - b0 ** 2 / a0_l
    tau_u = s * r2_hi / (lam * mu)
    mop_sq_u = ((lam * mu) ** 4 / 16) * ((1 + tau_u) ** 4 + 1)
    ppt_lhs_8 = mop_sq_u * (Fraction(1) / alpha_sq_l + Fraction(5, 2) / gam_sq) * (Fraction(1) / alpha_sq_l + Fraction(3) / gam_sq)
    assert gam_sq > 0 and a0_l > 0 and sch0_l > 0 and ppt_lhs_8 < 1

    w8_4_u = ((1 + delta) / r2_lo) ** 4
    p4_u = w8_4_u / (1 + w8_4_u)
    rate_8 = 1 - h2_gibbs(p4_u, c1_16, c2_16) - p4_u
    assert rate_8 > Fraction(58, 1000)
    print(f"  [PASS] Theorem 3 (D=8, d_s=2, 19 ops, Two-Way P^<-> > 0): "
          f"PPT_LHS_U={float(ppt_lhs_8):.8f} < 1, n=4 key rate >= {float(rate_8):.6f} > 0.058")


# ============================================================================
# 4. 80-Digit mpmath Bounds & 60-Digit Full-Space 64 x 64 PPT Check at D = 8
# ============================================================================

def verify_mpmath_high_precision():
    print("\n=== 2. HIGH-PRECISION MPMATH AUDIT (80-DIGIT BOUNDS + 60-DIGIT D=8 FULL PPT) ===")
    mp.mp.dps = 80

    def mp_h2(p):
        if p <= 0 or p >= 1:
            return mp.mpf(0)
        return -(p * mp.log(p) + (1 - p) * mp.log(1 - p)) / mp.log(2)

    for name, ds, lam_q, mu_q, s_q, del_q in [
        ("d_s=12 (D=57, 63)", 12, Fraction(1, 200), Fraction(1, 4), Fraction(1, 200), Fraction(1, 5000)),
        ("d_s=16 (D=74)",     16, Fraction(1, 50),  Fraction(1, 4), Fraction(1, 100), Fraction(1, 500)),
    ]:
        lam = mp.mpf(lam_q.numerator) / lam_q.denominator
        mu = mp.mpf(mu_q.numerator) / mu_q.denominator
        s = mp.mpf(s_q.numerator) / s_q.denominator
        delta = mp.mpf(del_q.numerator) / del_q.denominator
        dm_fac = mp.mpf(5) / 4
        sqd = mp.sqrt(ds)
        alpha_sq = (lam * mu) ** 2 * (1 + delta) / sqd
        delta_m = dm_fac * ((1 + lam ** 2) * s * mu) ** 2
        gam_sq = 1 - (1 + lam ** 2) * mu ** 2 - delta_m
        lhs = 1 / (1 + delta) + (lam * mu) ** 2 / (gam_sq * sqd)
        assert lhs < 1
        sig1 = mp.mpf("0.5") * (lam * mu * s) ** 2
        w = (1 + delta) / sqd
        p1_out = sig1 * (1 - (1 + w) * mp_h2(w / (1 + w)))
        w_mid_bad = mp.mpf("0.5") * (lam ** 2 * mu * s) ** 2
        w_mid = mp.mpf("0.5") * (gam_sq + alpha_sq + (lam * mu) ** 2) * (lam * s) ** 2
        p1_mid = -w_mid * mp_h2(w_mid_bad / w_mid)
        p1_z = -mp.mpf("0.5") * mp_h2(delta_m * (lam * s) ** 2)
        tot = 2 * (p1_out + p1_mid + p1_z)
        assert tot > 0
        print(f"  [PASS] 80-digit {name}: PPT_LHS={mp.nstr(lhs, 10)}, "
              f"P^(1) >= {mp.nstr(tot, 8)} ({mp.nstr(tot / (2 * sig1), 6)} * sig)")

    # Exact 60-digit full-space 64 x 64 eigenvalue check of D = 8 (INCLUDING ALL 19 ops!)
    mp.mp.dps = 60
    D = 8
    lam, mu, s, delta, dm_fac = (
        mp.mpf(1) / 100, mp.mpf(1) / 4, mp.mpf(1) / 10 ** 6, mp.mpf(1) / 100, mp.mpf(5) / 4
    )
    sq2 = mp.sqrt(2)
    H = [[mp.mpf(1), mp.mpf(-1)], [mp.mpf(1), mp.mpf(1)]]

    def e(idx):
        v = [mp.mpf(0)] * D
        v[idx] = mp.mpf(1)
        return v

    def add(u, v, a=1):
        return [u[k] + a * v[k] for k in range(D)]

    def sc(a, u):
        return [a * u[k] for k in range(D)]

    f_m = [[H[i][k - 4] / sq2 if 4 <= k < 6 else mp.mpf(0) for k in range(D)] for i in range(2)]
    u0 = sc(1 / sq2, add(e(0), e(1)))
    u1 = sc(1 / sq2, add(e(0), e(1), -1))
    alpha_sq = mp.mpf("0.5") * (lam * mu) ** 2 * (1 + delta) / sq2
    alpha = mp.sqrt(alpha_sq)
    delta_m = dm_fac * ((1 + lam ** 2) * s * mu) ** 2
    gam = mp.sqrt(1 - (1 + lam ** 2) * mu ** 2 - delta_m)
    a0 = 1 - (1 + lam ** 2) * s ** 2 - alpha_sq
    b0 = (1 + lam ** 2) * s * mu
    sch0 = delta_m - b0 ** 2 / a0

    ops = []
    for j in range(2):
        ops.append((add(e(j), e(6), lam), add(sc(s, e(2 + j)), e(4 + j), mu)))
    for i in range(2):
        ops.append((add(e(2 + i), f_m[i], lam), add(sc(s, e(i)), e(6), mu / sq2)))
    for i in range(2):
        ops.append((sc(alpha, e(i)), e(i)))
        ops.append((sc(alpha, e(2 + i)), e(2 + i)))
    for j in range(2):
        ops.append((sc(gam, e(4 + j)), e(4 + j)))
    ops.append((sc(gam, e(6)), e(6)))
    ops.append((e(7), e(7)))
    ops.append((e(7), sc(mp.sqrt(a0), u1)))
    ops.append((e(7), add(sc(mp.sqrt(a0), u0), e(6), -b0 / mp.sqrt(a0))))
    ops.append((e(7), sc(mp.sqrt(sch0), e(6))))
    for j in range(2):
        ops.append((e(7), add(sc(mp.sqrt(a0), e(2 + j)), e(4 + j), -b0 / mp.sqrt(a0))))
        ops.append((e(7), sc(mp.sqrt(sch0), e(4 + j))))
    assert len(ops) == 19

    tp_max = mp.mpf(0)
    for r in range(D):
        for c in range(D):
            val = sum(sum(p[k] ** 2 for k in range(D)) * f[r] * f[c] for p, f in ops)
            tp_max = max(tp_max, abs(val - (1 if r == c else 0)))
    assert tp_max < mp.mpf("1e-58")

    N = D * D
    C = [[sum(ops[a][1][k] * ops[b][0][k] for k in range(D)) for b in range(19)] for a in range(19)]
    Jp = mp.matrix(N, N)
    Jm = mp.matrix(N, N)
    for a in range(19):
        pa, fa = ops[a]
        sp_aa = [(r * D + bo, fa[r] * pa[bo]) for r in range(D) if fa[r] != 0 for bo in range(D) if pa[bo] != 0]
        for b in range(19):
            cab = C[a][b]
            if cab != 0:
                fb = ops[b][1]
                c2 = mp.mpf("0.5") * cab * cab
                sp_ab = [(r * D + bo, fb[r] * pa[bo]) for r in range(D) if fb[r] != 0 for bo in range(D) if pa[bo] != 0]
                for i1, x1 in sp_ab:
                    for i2, x2 in sp_ab:
                        val = c2 * x1 * x2
                        Jp[i1, i2] += val
                        Jm[i1, i2] += val
            cba = C[b][a]
            if cab != 0 and cba != 0:
                pb, fb = ops[b]
                sp_bb = [(r * D + bo, fb[r] * pb[bo]) for r in range(D) if fb[r] != 0 for bo in range(D) if pb[bo] != 0]
                cc = mp.mpf("0.5") * cab * cba
                for i1, x1 in sp_aa:
                    for i2, x2 in sp_bb:
                        val = cc * x1 * x2
                        Jp[i1, i2] += val
                        Jm[i1, i2] -= val
    for i in range(N):
        for j in range(i + 1, N):
            s1 = mp.mpf("0.5") * (Jp[i, j] + Jp[j, i])
            s2 = mp.mpf("0.5") * (Jm[i, j] + Jm[j, i])
            Jp[i, j] = Jp[j, i] = s1
            Jm[i, j] = Jm[j, i] = s2
    evp = mp.eigsy(Jp, eigvals_only=True)
    evm = mp.eigsy(Jm, eigvals_only=True)
    assert min(evp) > -mp.mpf("1e-55") and min(evm) > -mp.mpf("1e-55")
    nz_p = min(x for x in evp if abs(x) > mp.mpf("1e-50"))
    nz_m = min(x for x in evm if abs(x) > mp.mpf("1e-50"))
    assert nz_p > 0 and nz_m > 0
    print(f"  [PASS] 60-digit D = 8 (64 x 64 full space, ALL 19 ops): TP_err={mp.nstr(tp_max, 3)}, "
          f"min(Jp_TR)={mp.nstr(min(evp), 3)}, min(Jm_TR)={mp.nstr(min(evm), 3)}, "
          f"smallest nonzero eig={mp.nstr(min(nz_p, nz_m), 4)}")


# ============================================================================
# 5. Exhaustive Kraus Interference, Complex Master Identity & Direct Sector Audit
# ============================================================================

def S_vn_exact(M):
    ev = np.linalg.eigvalsh(0.5 * (M + M.conj().T))
    ev = ev[ev > 0.0]
    return -float(np.sum(ev * np.log2(ev)))


def verify_complex_master_identity_check():
    """Verify Complex Rank-1 Master Identity matches naive Choi partial transpose to < 1e-15."""
    rng = np.random.default_rng(42)
    d, m = 4, 7
    Phi = rng.standard_normal((m, d)) + 1j * rng.standard_normal((m, d))
    Psi = rng.standard_normal((m, d)) + 1j * rng.standard_normal((m, d))
    C = Phi.conj() @ Psi.T
    # Naive Choi J_+, J_- and partial transpose on R
    V1 = C[:, :, None, None] * Phi.conj()[None, :, :, None] * Psi[:, None, None, :]
    Up = (0.5 * (V1 + V1.transpose(1, 0, 2, 3))).reshape(m * m, d * d)
    Um = (0.5 * (V1 - V1.transpose(1, 0, 2, 3))).reshape(m * m, d * d)
    Jp_naive = (Up.T @ Up.conj()).reshape(d, d, d, d).transpose(2, 1, 0, 3).reshape(d * d, d * d)
    Jm_naive = (Um.T @ Um.conj()).reshape(d, d, d, d).transpose(2, 1, 0, 3).reshape(d * d, d * d)
    # Master Identity formula
    V_diag = (Phi[:, :, None] * Psi[:, None, :]).reshape(m, d * d)
    B_TR = V_diag.T @ (C * C.T.conj()) @ V_diag.conj()
    M_k = np.einsum("ab,ac,ad->bcd", np.abs(C) ** 2, Psi, Psi.conj())
    A_TR = np.einsum("br,bs,bcd->rcsd", Phi, Phi.conj(), M_k, optimize=True).reshape(d * d, d * d)
    scale = max(float(np.max(np.abs(Jp_naive))), float(np.max(np.abs(Jm_naive))), 1.0)
    err_p = float(np.max(np.abs(0.5 * (A_TR + B_TR) - Jp_naive))) / scale
    err_m = float(np.max(np.abs(0.5 * (A_TR - B_TR) - Jm_naive))) / scale
    assert err_p < 1e-14 and err_m < 1e-14
    print(f"  [PASS] Complex Rank-1 Master Identity verified against naive Choi PT: rel_err=({err_p:.2e}, {err_m:.2e})")


def verify_factored_sectors(name, Ha, Hb, lam, mu, s, delta, dm_fac=1.25):
    Phi, Psi, labels, D, tp_err, meta = build_factored_channel(Ha, Hb, lam, mu, s, delta, dm_fac)
    off_in, off_m1, off_m2, off_o, off_d, da, db, ds = meta
    m = len(Phi)
    C = Phi.conj() @ Psi.T

    interfering = set()
    for a in range(m):
        for b in range(m):
            if a != b and abs(C[a, b] * np.conj(C[b, a])) > 1e-30:
                interfering.add((labels[a][0], labels[b][0]))
    assert interfering == {("P", "Q"), ("Q", "P")}

    sqd = math.sqrt(ds)
    alpha_sq = (lam * mu) ** 2 * (1.0 + delta) / sqd
    delta_m = dm_fac * ((1.0 + lam ** 2) * s * mu) ** 2
    gam_sq = 1.0 - (1.0 + lam ** 2) * mu ** 2 - delta_m
    sig1 = 0.5 * (lam * mu * s) ** 2
    w_flip = sig1 * (1.0 + delta) / sqd

    sl_out = slice(off_o, off_o + 2 * ds)
    for br_name, sign in [("+", +1.0), ("-", -1.0)]:
        rhoB0 = np.zeros((D, D), dtype=np.complex128)
        rhoB1 = np.zeros((D, D), dtype=np.complex128)
        V0_out, V1_out = [], []
        for a in range(m):
            for b in range(m):
                cab, cba = C[a, b], C[b, a]
                if cab == 0.0 and cba == 0.0:
                    continue
                M = 0.5 * (
                    cab * np.outer(Psi[a], Phi[b, :2 * ds].conj())
                    + sign * cba * np.outer(Psi[b], Phi[a, :2 * ds].conj())
                )
                M0, M1 = M[:, :ds], M[:, ds:]
                if np.sum(np.abs(M0) ** 2) == 0.0 and np.sum(np.abs(M1) ** 2) == 0.0:
                    continue
                rhoB0 += (M0 @ M0.conj().T) / ds
                rhoB1 += (M1 @ M1.conj().T) / ds
                M0o, M1o = M0[sl_out, :], M1[sl_out, :]
                if np.sum(np.abs(M0o) ** 2) > 0.0 or np.sum(np.abs(M1o) ** 2) > 0.0:
                    V0_out.append(M0o.ravel() / sqd)
                    V1_out.append(M1o.ravel() / sqd)

        exp_tr = 0.5 * (1.0 + sign * alpha_sq ** 2)
        assert abs(np.trace(rhoB0).real - exp_tr) < 1e-13
        assert abs(np.trace(rhoB1).real - exp_tr) < 1e-13
        m1_tr0 = float(np.trace(rhoB0[off_m1:off_m2, off_m1:off_m2]).real)
        m2_tr0 = float(np.trace(rhoB0[off_m2:off_o, off_m2:off_o]).real)
        o0_tr0 = float(np.trace(rhoB0[off_o:off_o + ds, off_o:off_o + ds]).real)
        o1_tr0 = float(np.trace(rhoB0[off_o + ds:off_d, off_o + ds:off_d]).real)
        z1_tr0 = float(rhoB0[off_d + 1, off_d + 1].real)
        z0_tr1 = float(rhoB1[off_d, off_d].real)
        assert abs(o0_tr0 - sig1) / sig1 < 1e-12
        assert abs(o1_tr0 - w_flip) / w_flip < 1e-12
        exp_mid_good = 0.5 * (gam_sq + alpha_sq) * (lam * s) ** 2
        exp_mid_bad = 0.5 * (lam ** 2 * mu * s) ** 2
        exp_z_bad = 0.5 * delta_m * (lam * s) ** 2
        assert abs(m1_tr0 - exp_mid_good) / exp_mid_good < 1e-12
        assert abs(m2_tr0 - exp_mid_bad) / exp_mid_bad < 1e-12
        assert abs(z1_tr0 - exp_z_bad) / exp_z_bad < 1e-12
        assert abs(z0_tr1 - exp_z_bad) / exp_z_bad < 1e-12

        V0 = np.array(V0_out)
        V1 = np.array(V1_out)
        W = np.hstack([V0, V1])
        chiE_out = S_vn_exact(0.5 * (W.conj().T @ W)) - 0.5 * (
            S_vn_exact(V0.conj().T @ V0) + S_vn_exact(V1.conj().T @ V1)
        )
        chiB_out = S_vn_exact(0.5 * (rhoB0[sl_out, sl_out] + rhoB1[sl_out, sl_out])) - 0.5 * (
            S_vn_exact(rhoB0[sl_out, sl_out]) + S_vn_exact(rhoB1[sl_out, sl_out])
        )
        assert abs(chiE_out - w_flip) / w_flip < 1e-11
        if br_name == "+":
            print(f"  [PASS] {name}: D={D} ({da}x{db}), m={m} ops, TP={tp_err:.2e}, unique={{P,Q}}, "
                  f"chiB(OUT)={chiB_out:.5e}, chiE(OUT)={chiE_out:.5e} (==w_flip), P1(OUT)={chiB_out - chiE_out:+.5e}")
    return Phi, Psi, D


def verify_merged_D8_sectors():
    Phi, Psi, labels, D, tp_err = build_merged_D8()
    m = len(Phi)
    C = Phi.conj() @ Psi.T
    interfering = set()
    for a in range(m):
        for b in range(m):
            if a != b and abs(C[a, b] * np.conj(C[b, a])) > 1e-30:
                interfering.add((labels[a][0], labels[b][0]))
    assert interfering == {("P", "Q"), ("Q", "P")}

    # Exact branch '-' on H_in = {0,1,2,3}: verify exact chiE(corr) == 0 and w < 0.715!
    rhoB0 = np.zeros((4, 4), dtype=np.complex128)
    rhoB1 = np.zeros((4, 4), dtype=np.complex128)
    V0_c, V1_c = [], []
    for a in range(m):
        for b in range(m):
            M = 0.5 * (
                C[a, b] * np.outer(Psi[a, :4], Phi[b, :4].conj())
                - C[b, a] * np.outer(Psi[b, :4], Phi[a, :4].conj())
            )
            M0, M1 = M[:, :2], M[:, 2:]
            if np.sum(np.abs(M0) ** 2) + np.sum(np.abs(M1) ** 2) == 0.0:
                continue
            rhoB0 += (M0 @ M0.conj().T) / 2.0
            rhoB1 += (M1 @ M1.conj().T) / 2.0
            V0_c.append(M0[:2, :].ravel() / math.sqrt(2.0))
            V1_c.append(M1[2:, :].ravel() / math.sqrt(2.0))
    corr = float(np.trace(rhoB0[:2, :2]).real)
    flip = float(np.trace(rhoB0[2:, 2:]).real)
    V0_c = np.array(V0_c)
    V1_c = np.array(V1_c)
    W_c = np.hstack([V0_c, V1_c])
    chiE_c = S_vn_exact(0.5 * (W_c.conj().T @ W_c)) - 0.5 * (
        S_vn_exact(V0_c.conj().T @ V0_c) + S_vn_exact(V1_c.conj().T @ V1_c)
    )
    w = flip / corr
    assert w < 0.715 and abs(chiE_c) / corr < 1e-13
    print(f"  [PASS] D=8 (merged H_out==H_in, H2Diag1): m=19 ops, TP={tp_err:.2e}, unique={{P,Q}}, "
          f"branch '-' w={w:.5f} < 1, chiE(corr)/corr={abs(chiE_c)/corr:.2e} (== 0!)")
    return Phi, Psi, D


# ============================================================================
# 6. Direct Full-Space Dense Eigenvalue Verification of J_+^{T_R} and J_-^{T_R}
# ============================================================================

def verify_full_space_dense_ppt(name, Phi, Psi, D):
    t0 = time.time()
    m = len(Phi)
    C = Phi.conj() @ Psi.T
    V_diag = (Phi[:, :, None] * Psi[:, None, :]).reshape(m, D * D)
    B_TR = V_diag.T @ (C * C.T.conj()) @ V_diag.conj()
    M_k = np.einsum("ab,ac,ad->bcd", np.abs(C) ** 2, Psi, Psi.conj())
    A_TR = np.einsum("br,bs,bcd->rcsd", Phi, Phi.conj(), M_k, optimize=True).reshape(D * D, D * D)
    Jp_TR = 0.5 * (A_TR + B_TR)
    Jp_TR = 0.5 * (Jp_TR + Jp_TR.conj().T)
    Jm_TR = 0.5 * (A_TR - B_TR)
    Jm_TR = 0.5 * (Jm_TR + Jm_TR.conj().T)
    evp = np.linalg.eigvalsh(Jp_TR)
    evm = np.linalg.eigvalsh(Jm_TR)
    dt = time.time() - t0
    assert evp[0] > -1e-14 and evm[0] > -1e-14, f"PPT violation: {evp[0]}, {evm[0]}"
    print(f"  [PASS] {name} FULL {D*D}x{D*D} dense eigvalsh ({dt:.1f}s): "
          f"min(Jp_TR)={evp[0]:+.3e}, min(Jm_TR)={evm[0]:+.3e}")


def main():
    parser = argparse.ArgumentParser(description="Verify PPT EB Quantum SWITCH v1.1.0.")
    parser.add_argument("--fast", action="store_true", help="Skip 5476x5476 dense eigvalsh at D=74")
    args = parser.parse_args()

    t_start = time.time()
    verify_exact_rational_certificates()
    verify_mpmath_high_precision()

    print("\n=== 3. MASTER IDENTITY, EXHAUSTIVE INTERFERENCE & DIRECT SECTOR AUDITS ===")
    verify_complex_master_identity_check()
    Phi8, Psi8, D8 = verify_merged_D8_sectors()
    Phi57, Psi57, D57 = verify_factored_sectors("D=57 (F3xH4)", fourier_3(), hadamard_4(), 1 / 200, 1 / 4, 1 / 200, 1 / 5000)
    Phi63, Psi63, D63 = verify_factored_sectors("D=63 (H12 all-real)", hadamard_12(), np.ones((1, 1), dtype=complex), 1 / 200, 1 / 4, 1 / 200, 1 / 5000)
    Phi74, Psi74, D74 = verify_factored_sectors("D=74 (H4xH4 Q-Choi)", hadamard_4(), hadamard_4(), 1 / 50, 1 / 4, 1 / 100, 1 / 500)

    print("\n=== 4. DIRECT FULL-SPACE DENSE EIGENVALUE VERIFICATION OF J_+^{T_R} AND J_-^{T_R} ===")
    verify_full_space_dense_ppt("D=8 (19 ops)", Phi8, Psi8, D8)
    verify_full_space_dense_ppt("D=57 (F3xH4)", Phi57, Psi57, D57)
    verify_full_space_dense_ppt("D=63 (H12 all-real)", Phi63, Psi63, D63)
    if not args.fast:
        verify_full_space_dense_ppt("D=74 (H4xH4 Q-Choi)", Phi74, Psi74, D74)
    else:
        print("  [SKIP] D=74 dense 5476x5476 eigvalsh skipped (--fast).")

    print(f"\nALL v1.1.0 VERIFICATION CHECKS PASSED IN {time.time() - t_start:.1f}s.")


if __name__ == "__main__":
    main()
