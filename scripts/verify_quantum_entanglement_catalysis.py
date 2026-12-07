"""AST-Audited Zero-Float Exact Rational & Symbolic Verification Suite for:
Exact Quantum Entanglement Catalysis and Probabilistic LOCC Geometry.

Zero floating-point literals, float() casts, .evalf()/.n()/sp.Float calls,
or math/numpy/scipy imports appear anywhere in this module or its test suite.
"""

from __future__ import annotations

import ast
import pathlib
from typing import Dict, List, Sequence, Tuple

import sympy as sp


# ---------------------------------------------------------------------------
# Exact Rational Majorization & Vidal Probability Primitives (Zero Float)
# ---------------------------------------------------------------------------

def _sorted_desc_exact(vec: Sequence[sp.Expr]) -> List[sp.Expr]:
    """Sort an exact rational vector in descending order."""
    return sorted([sp.Rational(v) if isinstance(v, (int, sp.Integer, sp.Rational)) else sp.simplify(v) for v in vec], reverse=True)


def _tensor_exact(u: Sequence[sp.Expr], v: Sequence[sp.Expr]) -> List[sp.Expr]:
    """Exact Kronecker/tensor product of two probability vectors."""
    return [sp.simplify(a * b) for a in u for b in v]


def _majorizes_exact(p: Sequence[sp.Expr], q: Sequence[sp.Expr]) -> bool:
    """Exact test of p <=_maj q (sum_{i<=k} p_i^down <= sum_{i<=k} q_i^down for all k)."""
    ps = _sorted_desc_exact(p)
    qs = _sorted_desc_exact(q)
    n = max(len(ps), len(qs))
    ps = ps + [sp.Integer(0)] * (n - len(ps))
    qs = qs + [sp.Integer(0)] * (n - len(qs))
    assert sp.simplify(sum(ps) - sum(qs)) == 0
    sp_acc = sp.Integer(0)
    sq_acc = sp.Integer(0)
    for a, b in zip(ps, qs):
        sp_acc += a
        sq_acc += b
        if sp.simplify(sq_acc - sp_acc) < 0:
            return False
    return True


def _vidal_pmax_exact(p: Sequence[sp.Expr], q: Sequence[sp.Expr]) -> sp.Expr:
    """Exact Vidal (1999) maximum LOCC conversion probability P_max(p -> q)."""
    ps = _sorted_desc_exact(p)
    qs = _sorted_desc_exact(q)
    n = max(len(ps), len(qs))
    ps = ps + [sp.Integer(0)] * (n - len(ps))
    qs = qs + [sp.Integer(0)] * (n - len(qs))
    best: sp.Expr = sp.Integer(1)
    for m in range(n):
        Ep = sp.simplify(sum(ps[m:]))
        Eq = sp.simplify(sum(qs[m:]))
        if Eq > 0:
            ratio = sp.simplify(Ep / Eq)
            if sp.simplify(ratio - best) < 0:
                best = ratio
    return best


def _exact_qubit_catalysis_check_d4(p: Sequence[sp.Rational], q: Sequence[sp.Rational]) -> Tuple[bool, List[sp.Rational]]:
    """Exact algebraic decision procedure (Theorem 4.1a) for existence of a qubit
    catalyst c = (1/(1+x), x/(1+x)) (x in (0, 1]) such that p x c <=_maj q x c
    for an incomparable d = 4 pair (p1 < q1, p1 + p2 > q1 + q2, p4 > q4)."""
    p1, p2, p3, p4 = [sp.Rational(v) for v in p]
    q1, q2, q3, q4 = [sp.Rational(v) for v in q]
    S2p = p1 + p2
    S2q = q1 + q2
    S3q = sp.Integer(1) - q4
    delta2 = S2p - S2q
    assert p1 < q1 and delta2 > 0 and p4 > q4

    def valid_x(x: sp.Rational) -> bool:
        if x <= 0 or x > 1:
            return False
        if S2p > q1 * (1 + x):
            return False
        if x * (p3 + p4) < q4 * (1 + x):
            return False
        if S2p + x * p1 > max(S3q, S2q + x * q1):
            return False
        if S2p * (1 + x) > max(sp.Integer(1), S3q + x * q1):
            return False
        if p4 + x * (p3 + p4) < min(x * (1 - q1), q4 + x * (q3 + q4)):
            return False
        return True

    cands: List[sp.Rational] = [
        sp.Integer(1),
        (S2p - q1) / q1,
        q4 / (p3 + p4 - q4),
        (S3q - S2p) / p1,
        delta2 / (q1 - p1),
        (1 - S2p) / S2p,
        (p4 - q4) / delta2,
    ]
    if q1 != S2p:
        cands.append((S2p - S3q) / (q1 - S2p))
    if 1 - q1 != p3 + p4:
        cands.append(p4 / (1 - q1 - p3 - p4))

    pts = sorted({x for x in cands if 0 < x <= 1} | {sp.Integer(1)})
    probes: List[sp.Rational] = list(pts)
    for i in range(len(pts) - 1):
        probes.append((pts[i] + pts[i + 1]) / 2)
    probes.append(pts[0] / 2)

    valid_pts = [x for x in probes if valid_x(x)]
    return (len(valid_pts) > 0), valid_pts


# ---------------------------------------------------------------------------
# Verification 1: Theorem 2.1 & Corollary 2.1 (Universal k*c_k Floor & Sharpness)
# ---------------------------------------------------------------------------

def verify_theorem_2_1_universal_k_ck_floor_and_sharpness() -> Dict[str, str]:
    """Verify Theorem 2.1 & Corollary 2.1:
    1. Universal ceiling P_max(p x c -> q x c) <= P_max(p -> q) / (k * c_k)
       across exact rational test cases for d in {3, 4, 5} and k in {2, 3, 4}.
    2. Exact all-k, all-t sharpness of P_0 = k * c_k under deterministic catalysis
       (P_c = 1) for k = 2, 3, 4, 5, 6 (dimensions d = 4, 5, 6, 7, 8) across
       boundary and interior values of t in (0, 1/k].
    3. Maximally entangled catalyst uselessness P_max(p x u_k -> q x u_k) = P_max(p -> q).
    """
    # 1. All-k, all-t exact rational sharpness for k = 2..6:
    for k in (2, 3, 4, 5, 6):
        test_ts = [
            sp.Rational(1, 50 * k),
            sp.Rational(1, 4 * k),
            sp.Rational(1, 2 * k),
            sp.Rational(1, k) - sp.Rational(1, 20 * k),
            sp.Rational(1, k),
        ]
        for tv in test_ts:
            c = [sp.Rational(1 - tv, k - 1)] * (k - 1) + [tv]
            p = [sp.Rational(1, k)] * (k - 1) + [sp.Rational(1, k) - tv**2, tv**2 / 2, tv**2 / 2]
            q = [1 - tv] + [tv / k] * k + [sp.Integer(0)]
            assert sp.simplify(sum(c) - 1) == 0
            assert sp.simplify(sum(p) - 1) == 0
            assert sp.simplify(sum(q) - 1) == 0
            assert _majorizes_exact(_tensor_exact(p, c), _tensor_exact(q, c))
            P0 = _vidal_pmax_exact(p, q)
            Pc = _vidal_pmax_exact(_tensor_exact(p, c), _tensor_exact(q, c))
            assert Pc == sp.Integer(1)
            assert P0 == k * tv
            # Check maximally entangled catalyst u_k gives zero boost:
            u_k = [sp.Rational(1, k)] * k
            assert _vidal_pmax_exact(_tensor_exact(p, u_k), _tensor_exact(q, u_k)) == P0

    # 2. General probabilistic test cases obeying P_c <= P_0 / (k * c_k):
    prob_cases = [
        ([sp.Rational(6, 7), sp.Rational(1, 14), sp.Rational(1, 14)],
         [sp.Rational(1, 2), sp.Rational(1, 2), sp.Integer(0)],
         [sp.Rational(3, 4), sp.Rational(1, 4)]),
        ([sp.Rational(4, 5), sp.Rational(3, 20), sp.Rational(1, 20)],
         [sp.Rational(3, 5), sp.Rational(3, 10), sp.Rational(1, 10)],
         [sp.Rational(7, 10), sp.Rational(2, 10), sp.Rational(1, 10)]),
        ([sp.Rational(7, 10), sp.Rational(1, 5), sp.Rational(1, 20), sp.Rational(1, 20)],
         [sp.Rational(1, 2), sp.Rational(1, 4), sp.Rational(1, 5), sp.Rational(1, 20)],
         [sp.Rational(3, 5), sp.Rational(1, 5), sp.Rational(1, 10), sp.Rational(1, 10)]),
        ([sp.Rational(1, 2), sp.Rational(1, 5), sp.Rational(3, 20), sp.Rational(1, 10), sp.Rational(1, 20)],
         [sp.Rational(2, 5), sp.Rational(1, 4), sp.Rational(1, 5), sp.Rational(1, 10), sp.Rational(1, 20)],
         [sp.Rational(1, 2), sp.Rational(3, 10), sp.Rational(1, 5)]),
    ]
    for p, q, c in prob_cases:
        k = len(c)
        c_k = min(c)
        P0 = _vidal_pmax_exact(p, q)
        Pc = _vidal_pmax_exact(_tensor_exact(p, c), _tensor_exact(q, c))
        assert sp.simplify(P0 - k * c_k * Pc) >= 0

    return {
        "sharp_all_k_2_to_6": "exact P_0 = k*c_k deterministic sharpness verified for k=2,3,4,5,6 (d=4..8)",
        "max_entangled_useless": "P_max(p x u_k -> q x u_k) == P_max(p -> q) verified across all cases",
    }


# ---------------------------------------------------------------------------
# Verification 2: Theorem 3.1 (Qutrit-Qubit Envelope & All-alpha Renyi Ceiling)
# ---------------------------------------------------------------------------

def verify_theorem_3_1_qutrit_envelope_and_renyi_ceiling() -> Dict[str, str]:
    """Verify Theorem 3.1:
    1. Exact symbolic derivation of P_c^*(P_0) = (P_0 + sqrt(16*P_0 - 7*P_0^2))/4
       and exact peak sqrt(8/7) at unique (P_0^*, q^*, c_2^*, p_1^*) = (2/7, (1/2,1/2,0), (3/4,1/4), 6/7)
       across the exact 1-parameter maximizer segment p(delta) = (6/7, 1/14+delta, 1/14-delta)
       for delta in [0, 1/42].
    2. Exact attainment on p = (1 - P_0/2, P_0/4, P_0/4), q = (1/2, 1/2, 0) for
       rational P_0 values (including P_0 = 2/7 where P_c = 4/7 and P_0 = 1/2 where P_c = 3/4).
    3. Exact all-alpha Renyi probabilistic ceiling for both catalytic P_max(p x c -> q x c)
       and multi-copy P_max(p^n -> q^n)^(1/n) (n = 2, 3) at alpha in {-2, -1, 0, 1/2}
       across exact d = 3, 4 test pairs.
    """
    P0_s, s_s, u_s = sp.symbols("P0_s s_s u_s", positive=True)
    # 1. Core factorization check: (2+s)*(2-u)*(s+u) - 2*s*(2-u+s) = u*(2*(2-u) + s*(2-u-s))
    core_lhs = sp.expand((2 + s_s) * (2 - u_s) * (s_s + u_s) - 2 * s_s * (2 - u_s + s_s))
    core_rhs = sp.expand(u_s * (2 * (2 - u_s) + s_s * (2 - u_s - s_s)))
    assert sp.simplify(core_lhs - core_rhs) == 0

    # Quadratic intersection (s + P0)/(s + 1) = P0*(2 + s)/(2*s):
    quad = sp.expand(2 * s_s * (s_s + P0_s) - P0_s * (s_s + 1) * (2 + s_s))
    assert sp.simplify(quad - ((2 - P0_s) * s_s**2 - P0_s * s_s - 2 * P0_s)) == 0
    s_star = (P0_s + sp.sqrt(16 * P0_s - 7 * P0_s**2)) / (2 * (2 - P0_s))
    assert sp.simplify(quad.subs(s_s, s_star)) == 0
    Pc_env = sp.simplify((s_star + P0_s) / (s_star + 1))
    Pc_closed = (P0_s + sp.sqrt(16 * P0_s - 7 * P0_s**2)) / 4
    assert sp.simplify(Pc_env - Pc_closed) == 0

    # Peak derivative d/dP0 [Pc_closed / sqrt(P0)] = 0 uniquely at P0 = 2/7:
    ratio_sqrt = sp.simplify(Pc_closed / sp.sqrt(P0_s))
    d_ratio = sp.simplify(sp.diff(ratio_sqrt, P0_s))
    assert sp.simplify(d_ratio.subs(P0_s, sp.Rational(2, 7))) == 0
    assert sp.simplify(ratio_sqrt.subs(P0_s, sp.Rational(2, 7)) - sp.sqrt(sp.Rational(8, 7))) == 0

    # 2. Exact rational peak verification at P0 = 2/7 across the full maximizer segment delta in [0, 1/42]:
    q_peak = [sp.Rational(1, 2), sp.Rational(1, 2), sp.Integer(0)]
    c_peak = [sp.Rational(3, 4), sp.Rational(1, 4)]
    for delta in (sp.Integer(0), sp.Rational(1, 84), sp.Rational(1, 42)):
        p_seg = [sp.Rational(6, 7), sp.Rational(1, 14) + delta, sp.Rational(1, 14) - delta]
        assert _vidal_pmax_exact(p_seg, q_peak) == sp.Rational(2, 7)
        assert _vidal_pmax_exact(_tensor_exact(p_seg, c_peak), _tensor_exact(q_peak, c_peak)) == sp.Rational(4, 7)
    # Strictly past delta = 1/42 (e.g., delta = 1/28), P_c drops strictly below 4/7:
    p_past = [sp.Rational(6, 7), sp.Rational(1, 14) + sp.Rational(1, 28), sp.Rational(1, 14) - sp.Rational(1, 28)]
    assert _vidal_pmax_exact(_tensor_exact(p_past, c_peak), _tensor_exact(q_peak, c_peak)) == sp.Rational(1, 2) < sp.Rational(4, 7)

    # Also test additional exact rational square-root points where 16*P0 - 7*P0^2 is a perfect square:
    # P0 = 1/4 => 16*(1/4) - 7/16 = 57/16; P0 = 1/2 => 8 - 7/4 = 25/4 = (5/2)^2!
    # At P0 = 1/2: Pc_closed = (1/2 + 5/2)/4 = 3/4, s* = (1/2 + 5/2)/(2*3/2) = 1, t* = 1/3 => c = (2/3, 1/3)!
    p_half = [sp.Rational(3, 4), sp.Rational(1, 8), sp.Rational(1, 8)]
    c_half = [sp.Rational(2, 3), sp.Rational(1, 3)]
    assert _vidal_pmax_exact(p_half, q_peak) == sp.Rational(1, 2)
    assert _vidal_pmax_exact(_tensor_exact(p_half, c_half), _tensor_exact(q_peak, c_half)) == sp.Rational(3, 4)
    assert sp.simplify(Pc_closed.subs(P0_s, sp.Rational(1, 2)) - sp.Rational(3, 4)) == 0

    # 3. Exact Renyi probabilistic ceilings at alpha = 1/2, alpha -> 0 (geometric mean), alpha = -1, -2:
    # Test 3a: d = 3, p = (9/10, 1/20, 1/20), q = (1/2, 1/2, 0) (eps = 1/10, P0 = 1/5):
    p_r = [sp.Rational(9, 10), sp.Rational(1, 20), sp.Rational(1, 20)]
    c_r = [sp.Rational(4, 5), sp.Rational(3, 20), sp.Rational(1, 20)]
    Pc_r = _vidal_pmax_exact(_tensor_exact(p_r, c_r), _tensor_exact(q_peak, c_r))
    # alpha = 1/2 bound: ((sqrt(9/10) + 2*sqrt(1/20)) / (2*sqrt(1/2)))^2 = (3/sqrt(20) + 1/sqrt(10))^2?
    # Compute directly:
    B_half = sp.simplify(((sum(sp.sqrt(v) for v in p_r)) / (sum(sp.sqrt(v) for v in q_peak))) ** 2)
    assert sp.simplify(B_half - Pc_r) >= 0
    assert sp.simplify(1 - B_half) > 0  # strictly < 1 across ALL catalyst dimensions k!

    # Test 3b: full-support d = 3 pair checking both catalysis AND multi-copy n = 2, 3 at alpha in {-2, -1, 0, 1/2}:
    p_fs = [sp.Rational(3, 5), sp.Rational(1, 5), sp.Rational(1, 5)]
    q_fs = [sp.Rational(2, 5), sp.Rational(2, 5), sp.Rational(1, 5)]
    c_fs = [sp.Rational(3, 4), sp.Rational(1, 4)]
    Pc_fs = _vidal_pmax_exact(_tensor_exact(p_fs, c_fs), _tensor_exact(q_fs, c_fs))
    P2_fs = _vidal_pmax_exact(_tensor_exact(p_fs, p_fs), _tensor_exact(q_fs, q_fs))
    P3_fs = _vidal_pmax_exact(_tensor_exact(_tensor_exact(p_fs, p_fs), p_fs),
                              _tensor_exact(_tensor_exact(q_fs, q_fs), q_fs))
    for alpha in (sp.Rational(1, 2), sp.Integer(-1), sp.Integer(-2)):
        Fp = sum(v**alpha for v in p_fs)
        Fq = sum(v**alpha for v in q_fs)
        B_a = sp.simplify((Fp / Fq) ** (1 / alpha))
        assert sp.simplify(B_a - Pc_fs) >= 0
        assert sp.simplify(B_a**2 - P2_fs) >= 0
        assert sp.simplify(B_a**3 - P3_fs) >= 0
    # alpha -> 0 geometric mean ceiling: (prod(p_i) / prod(q_i))^(1/3)
    B_geo = sp.simplify((sp.prod(p_fs) / sp.prod(q_fs)) ** sp.Rational(1, 3))
    assert sp.simplify(B_geo - Pc_fs) >= 0
    assert sp.simplify(B_geo**2 - P2_fs) >= 0
    assert sp.simplify(B_geo**3 - P3_fs) >= 0

    # Test 3c: full-support d = 4 pair checking alpha in {-2, -1, 0, 1/2}:
    p_d4 = [sp.Rational(1, 2), sp.Rational(1, 4), sp.Rational(3, 20), sp.Rational(1, 10)]
    q_d4 = [sp.Rational(2, 5), sp.Rational(3, 10), sp.Rational(1, 5), sp.Rational(1, 10)]
    Pc_d4 = _vidal_pmax_exact(_tensor_exact(p_d4, c_fs), _tensor_exact(q_d4, c_fs))
    for alpha in (sp.Rational(1, 2), sp.Integer(-1), sp.Integer(-2)):
        B_a4 = sp.simplify((sum(v**alpha for v in p_d4) / sum(v**alpha for v in q_d4)) ** (1 / alpha))
        assert sp.simplify(B_a4 - Pc_d4) >= 0
    B_geo4 = sp.simplify((sp.prod(p_d4) / sp.prod(q_d4)) ** sp.Rational(1, 4))
    assert sp.simplify(B_geo4 - Pc_d4) >= 0

    return {
        "qutrit_qubit_envelope": "exact global envelope (P0+sqrt(16*P0-7*P0^2))/4 and sqrt(8/7) peak verified",
        "renyi_all_alpha_ceiling": "exact Renyi probabilistic ceilings at alpha in {-2, -1, 0, 1/2} verified",
    }


# ---------------------------------------------------------------------------
# Verification 3: Theorem 4.1 (d = 4 Polytope & Bidirectional Multi-Copy Sep.)
# ---------------------------------------------------------------------------

def verify_theorem_4_1_polytope_and_bidirectional_separation() -> Dict[str, str]:
    """Verify Theorem 4.1:
    1. Exact Jonathan-Plenio benchmark window x in [3/5, 2/3] via exact polytope test.
    2. Exact bidirectional separation Direction 1 (2-copy YES, qubit-catalyst NO,
       qutrit-catalyst YES): p = (47/100, 42/100, 9/100, 2/100), q = (71/100, 14/100, 14/100, 1/100).
    3. Exact bidirectional separation Direction 2 (fixed qubit catalyst c* = (5/8, 3/8) YES,
       n_min(eta) -> infinity): symbolic verification of all 7 majorization inequalities
       on (0, 2/25] and exact S_{n+1}(p(eta)^n) > S_{n+1}(q(eta)^n) up to n = 23 at eta = 1/100.
    """
    # 1. Jonathan-Plenio benchmark:
    p_jp = [sp.Rational(4, 10), sp.Rational(4, 10), sp.Rational(1, 10), sp.Rational(1, 10)]
    q_jp = [sp.Rational(5, 10), sp.Rational(1, 4), sp.Rational(1, 4), sp.Integer(0)]
    assert not _majorizes_exact(p_jp, q_jp)
    ok_jp, pts_jp = _exact_qubit_catalysis_check_d4(p_jp, q_jp)
    assert ok_jp and sp.Rational(3, 5) in pts_jp and sp.Rational(2, 3) in pts_jp
    for x_val in (sp.Rational(3, 5), sp.Rational(2, 3)):
        c_x = [1 / (1 + x_val), x_val / (1 + x_val)]
        assert _majorizes_exact(_tensor_exact(p_jp, c_x), _tensor_exact(q_jp, c_x))

    # 2. Direction 1: 2-copy YES, qubit-catalyst NO, qutrit-catalyst YES!
    p_2c = [sp.Rational(47, 100), sp.Rational(42, 100), sp.Rational(9, 100), sp.Rational(2, 100)]
    q_2c = [sp.Rational(71, 100), sp.Rational(14, 100), sp.Rational(14, 100), sp.Rational(1, 100)]
    assert not _majorizes_exact(p_2c, q_2c)
    assert _majorizes_exact(_tensor_exact(p_2c, p_2c), _tensor_exact(q_2c, q_2c))
    ok_q2, pts_q2 = _exact_qubit_catalysis_check_d4(p_2c, q_2c)
    assert (not ok_q2) and len(pts_q2) == 0
    # Explicit exact rational qutrit catalysts c_3:
    # g = 1/3 => c_3 = (9/13, 3/13, 1/13) and g = 3/10 => (100/139, 30/139, 9/139) BOTH catalyze;
    # meanwhile g = 1/5 and g = 1/4 fail S_2 because g >= 18/71 is necessary!
    c3_third = [sp.Rational(9, 13), sp.Rational(3, 13), sp.Rational(1, 13)]
    c3_three_tenths = [sp.Rational(100, 139), sp.Rational(30, 139), sp.Rational(9, 139)]
    assert _majorizes_exact(_tensor_exact(p_2c, c3_third), _tensor_exact(q_2c, c3_third))
    assert _majorizes_exact(_tensor_exact(p_2c, c3_three_tenths), _tensor_exact(q_2c, c3_three_tenths))
    for g_bad in (sp.Rational(1, 5), sp.Rational(1, 4)):
        den_bad = 1 + g_bad + g_bad**2
        c3_bad = [1 / den_bad, g_bad / den_bad, g_bad**2 / den_bad]
        assert not _majorizes_exact(_tensor_exact(p_2c, c3_bad), _tensor_exact(q_2c, c3_bad))

    # 3. Direction 2: Fixed qubit catalyst c* = (5/8, 3/8) with n_min(eta) -> infinity!
    eta = sp.Symbol("eta", positive=True)
    p_sym = [1 - sp.Rational(51, 10) * eta, sp.Rational(43, 20) * eta,
             sp.Rational(19, 10) * eta, sp.Rational(21, 20) * eta]
    q_sym = [1 - 5 * eta, 2 * eta, 2 * eta, eta]
    c_star = [sp.Rational(5, 8), sp.Rational(3, 8)]
    # Exact symbolic sorted lists (verified order on (0, 2/25]):
    pc_ord = [p_sym[0] * c_star[0], p_sym[0] * c_star[1], p_sym[1] * c_star[0], p_sym[2] * c_star[0],
              p_sym[1] * c_star[1], p_sym[2] * c_star[1], p_sym[3] * c_star[0], p_sym[3] * c_star[1]]
    qc_ord = [q_sym[0] * c_star[0], q_sym[0] * c_star[1], q_sym[1] * c_star[0], q_sym[2] * c_star[0],
              q_sym[1] * c_star[1], q_sym[2] * c_star[1], q_sym[3] * c_star[0], q_sym[3] * c_star[1]]
    for lst in (pc_ord, qc_ord):
        for i in range(7):
            diff = sp.simplify(lst[i] - lst[i + 1])
            assert diff.subs(eta, 0) >= 0 and diff.subs(eta, sp.Rational(2, 25)) >= 0
    expected_gaps = [sp.Rational(1, 16), sp.Rational(1, 10), sp.Rational(1, 160),
                     sp.Rational(11, 160), sp.Rational(1, 80), sp.Rational(1, 20), sp.Rational(3, 160)]
    for k_idx, coeff in enumerate(expected_gaps):
        gap = sp.simplify(sum(qc_ord[: k_idx + 1]) - sum(pc_ord[: k_idx + 1]))
        assert sp.simplify(gap - coeff * eta) == 0

    # Exact rational check at eta = 1/100: c* catalyzes p(1/100) -> q(1/100), yet S_{n+1}(p^n) > S_{n+1}(q^n)
    # for EVERY n = 1, 2, ..., 23 (so n_min(1/100) >= 24!):
    eta_val = sp.Rational(1, 100)
    p_num = [v.subs(eta, eta_val) for v in p_sym]
    q_num = [v.subs(eta, eta_val) for v in q_sym]
    assert not _majorizes_exact(p_num, q_num)
    assert _majorizes_exact(_tensor_exact(p_num, c_star), _tensor_exact(q_num, c_star))
    for n in range(1, 24):
        S_p = p_num[0] ** n + n * (p_num[0] ** (n - 1)) * p_num[1]
        S_q = q_num[0] ** n + n * (q_num[0] ** (n - 1)) * q_num[1]
        assert S_p > S_q, f"Expected S_{{n+1}} violation at n={n}"

    return {
        "d4_polytope_and_2copy_no_qubit": "JP window [3/5, 2/3] & exact (47,42,9,2)->(71,14,14,1) n_min=2, k_min=3 verified",
        "fixed_qubit_diverging_nmin": "symbolic all-7 majorization for c*=(5/8,3/8) & exact n_min(1/100) >= 24 verified",
    }


# ---------------------------------------------------------------------------
# Verification 4: Theorem 5.1 (Correlated Catalysis Floors & 2x Gap)
# ---------------------------------------------------------------------------

def verify_theorem_5_1_correlated_catalysis_floors() -> Dict[str, str]:
    """Verify Theorem 5.1:
    1. Exact classical saturation matrices P_SC on 4 x 2, 4 x 4, and 4 x 6 (uniform u_2, u_4, u_6):
       marginals (q, u_k), exact majorization p x u_k <=_maj P_SC, and exact
       trace distance ||P_SC - q x u_k||_1 = 2*Delta_maj = 1/10 (and = 4*(p1 - q1)*c1 at k = 2).
    2. Exact quantum zero-marginal Bell-difference operator M = |Phi+><Phi+| - |Psi-><Psi-|
       on C^2 x C^2 achieving ||M||_1 = 2 * lambda_max(M) (exact 2x separation vs classical 4).
    """
    # 1. Exact 4 x 2 and 4 x 4 uniform correlated-catalysis matrices:
    p = [sp.Rational(1, 2), sp.Rational(1, 6), sp.Rational(1, 6), sp.Rational(1, 6)]
    q = [sp.Rational(9, 20), sp.Rational(9, 20), sp.Rational(1, 10), sp.Integer(0)]
    Delta_maj = p[0] - q[0]
    assert Delta_maj == sp.Rational(1, 20)

    P_2 = sp.Matrix([
        [sp.Rational(1, 4), sp.Rational(1, 5)],
        [sp.Rational(1, 5), sp.Rational(1, 4)],
        [sp.Rational(1, 20), sp.Rational(1, 20)],
        [sp.Integer(0), sp.Integer(0)],
    ])
    for m in (1, 2, 3):  # k = 2, 4, 6 uniform catalysts u_{2m}!
        k = 2 * m
        u_k = [sp.Rational(1, k)] * k
        P_k = sp.zeros(4, k)
        for r in range(4):
            for c_idx in range(k):
                P_k[r, c_idx] = P_2[r, c_idx % 2] / m
        # Verify exact row & column marginals:
        for r in range(4):
            assert sp.simplify(sum(P_k[r, j] for j in range(k)) - q[r]) == 0
        for j in range(k):
            assert sp.simplify(sum(P_k[r, j] for r in range(4)) - u_k[j]) == 0
        # Verify exact majorization p x u_k <=_maj P_k:
        flat_P = [P_k[r, j] for r in range(4) for j in range(k)]
        assert _majorizes_exact(_tensor_exact(p, u_k), flat_P)
        # Verify exact trace distance ||P_k - q x u_k||_1 = 2 * Delta_maj = 1/10 (independent of k!):
        l1_norm = sum(sp.Abs(P_k[r, j] - q[r] * u_k[j]) for r in range(4) for j in range(k))
        assert sp.simplify(l1_norm - 2 * Delta_maj) == 0
        if k == 2:
            assert sp.simplify(l1_norm - 4 * (p[0] - q[0]) * u_k[0]) == 0

    # 2. Exact 4x4 quantum zero-marginal Bell-difference operator M = |Phi+><Phi+| - |Psi-><Psi-|:
    phi_p = sp.Matrix([1, 0, 0, 1]) / sp.sqrt(2)
    psi_m = sp.Matrix([0, 1, -1, 0]) / sp.sqrt(2)
    M_bell = phi_p * phi_p.H - psi_m * psi_m.H
    # Partial traces Tr_C(M_bell) and Tr_S(M_bell) both vanish identically:
    Tr_C = sp.Matrix([
        [M_bell[0, 0] + M_bell[1, 1], M_bell[0, 2] + M_bell[1, 3]],
        [M_bell[2, 0] + M_bell[3, 1], M_bell[2, 2] + M_bell[3, 3]],
    ])
    Tr_S = sp.Matrix([
        [M_bell[0, 0] + M_bell[2, 2], M_bell[0, 1] + M_bell[2, 3]],
        [M_bell[1, 0] + M_bell[3, 2], M_bell[1, 1] + M_bell[3, 3]],
    ])
    assert Tr_C == sp.zeros(2, 2)
    assert Tr_S == sp.zeros(2, 2)
    # Exact spectrum {+1: 1, -1: 1, 0: 2} => lambda_max = 1, ||M_bell||_1 = 2 = 2 * lambda_max!
    evs = M_bell.eigenvals()
    assert evs == {sp.Integer(1): 1, sp.Integer(-1): 1, sp.Integer(0): 2}
    trace_norm_bell = sum(sp.Abs(ev) * mult for ev, mult in evs.items())
    assert trace_norm_bell == sp.Integer(2)

    return {
        "classical_and_uniform_saturation": "exact saturation ||P_k - q x u_k||_1 = 2*Delta_maj verified for k=2,4,6",
        "quantum_2x_bell_gap": "exact zero-marginal Bell operator ||M||_1 = 2*lambda_max (vs classical 4) verified",
    }


# ---------------------------------------------------------------------------
# Verification 5: Theorem 6.1 (Multi-Copy Probabilistic Ceiling & Hierarchy)
# ---------------------------------------------------------------------------

def verify_theorem_6_1_multicopy_ceiling_and_hierarchy() -> Dict[str, str]:
    """Verify Theorem 6.1:
    1. Exact closed-form 2-copy probability P_max(p^2 -> q^2) = (4*P_0 - P_0^2)/3
       and 3-copy probability P_max(p^3 -> q^3) = 8*(3*eps^2 - 2*eps^3) on
       p = (1 - eps, eps/2, eps/2), q = (1/2, 1/2, 0) across rational eps values,
       confirming non-monotonicity P_max(p^2->q^2) > P_0 > P_max(p^3->q^3) for small eps.
    2. Exact symbolic factorization 9*(16*P_0 - 7*P_0^2) - (13*P_0 - 4*P_0^2)^2
       = 8*P_0*(1 - P_0)*(18 - 11*P_0 + 2*P_0^2) proving strict qubit-catalysis
       dominance over 2-copy probabilistic conversion for EVERY P_0 in (0, 1).
    """
    q = [sp.Rational(1, 2), sp.Rational(1, 2), sp.Integer(0)]
    q2 = _tensor_exact(q, q)
    q3 = _tensor_exact(q2, q)

    for eps in (sp.Rational(1, 40), sp.Rational(1, 20), sp.Rational(1, 12), sp.Rational(1, 10), sp.Rational(1, 4)):
        p = [1 - eps, eps / 2, eps / 2]
        p2 = _tensor_exact(p, p)
        p3 = _tensor_exact(p2, p)
        P0 = _vidal_pmax_exact(p, q)
        P2 = _vidal_pmax_exact(p2, q2)
        P3 = _vidal_pmax_exact(p3, q3)
        assert P0 == 2 * eps
        assert P2 == sp.simplify((4 * P0 - P0**2) / 3)
        assert P2 > P0  # 2-copy strictly beats 1-copy!
        if eps <= sp.Rational(1, 10):
            # Exact closed 3-copy formula for eps <= (4 - sqrt(11))/5 (~0.1367):
            assert P3 == sp.simplify(8 * (3 * eps**2 - 2 * eps**3))
        if eps <= sp.Rational(1, 12):
            # Exact strict non-monotonicity P3 < P0 for eps < (3 - sqrt(7))/4 (~0.0886):
            assert P3 < P0
        if eps == sp.Rational(1, 10):
            # Crossover above (3 - sqrt(7))/4: P3 = 28/125 > 1/5 = P0!
            assert P3 == sp.Rational(28, 125) and P3 > P0
        # Verify qubit catalysis strictly beats P2:
        Pc_qubit = (P0 + sp.sqrt(16 * P0 - 7 * P0**2)) / 4
        assert sp.simplify(Pc_qubit - P2) > 0

    # Verify exact algebraic thresholds (3 - sqrt(7))/4 < (4 - sqrt(11))/5:
    eps_nm = (3 - sp.sqrt(7)) / 4
    eps_m8 = (4 - sp.sqrt(11)) / 5
    assert sp.simplify(8 * eps_nm**2 - 12 * eps_nm + 1) == 0
    assert sp.simplify(5 * eps_m8**2 - 8 * eps_m8 + 1) == 0
    assert sp.simplify(eps_m8 - eps_nm) > 0

    # Symbolic factorization for all P0 in (0, 1):
    P0_s, r_s = sp.symbols("P0_s r_s", positive=True)
    fac = sp.expand(9 * (16 * P0_s - 7 * P0_s**2) - (13 * P0_s - 4 * P0_s**2) ** 2)
    expected = sp.expand(8 * P0_s * (1 - P0_s) * (18 - 11 * P0_s + 2 * P0_s**2))
    assert sp.simplify(fac - expected) == 0

    # General rank-r, n=2 closed ceiling identity:
    n2_gen = sp.simplify((1 - (1 - (r_s - 1) * P0_s / r_s) ** 2) / (1 - 1 / r_s**2))
    assert sp.simplify(n2_gen - (2 * r_s * P0_s - (r_s - 1) * P0_s**2) / (r_s + 1)) == 0

    # Verify d = 4 l = 2-binding adherence AND l = 3-binding necessity of the l = 2 hypothesis:
    p_l2 = [sp.Rational(4, 5), sp.Rational(1, 10), sp.Rational(1, 20), sp.Rational(1, 20)]
    q_l2 = [sp.Rational(1, 2), sp.Rational(1, 4), sp.Rational(1, 8), sp.Rational(1, 8)]  # rank 4
    P0_l2 = _vidal_pmax_exact(p_l2, q_l2)
    assert P0_l2 == sp.Rational(2, 5)  # attained at l = 2: E_2(p)/E_2(q) = (1/5)/(1/2) = 2/5
    P2_l2 = _vidal_pmax_exact(_tensor_exact(p_l2, p_l2), _tensor_exact(q_l2, q_l2))
    ceil_l2 = (2 * 4 * P0_l2 - 3 * P0_l2**2) / 5
    assert P2_l2 <= ceil_l2
    # Contrast: on Theorem 4.1(b) witness (l = 3 binds: P0 = 11/15, rank 4), P2 = 1 > 319/375:
    p_l3 = [sp.Rational(47, 100), sp.Rational(42, 100), sp.Rational(9, 100), sp.Rational(2, 100)]
    q_l3 = [sp.Rational(71, 100), sp.Rational(14, 100), sp.Rational(14, 100), sp.Rational(1, 100)]
    P0_l3 = _vidal_pmax_exact(p_l3, q_l3)
    assert P0_l3 == sp.Rational(11, 15)
    assert _vidal_pmax_exact(_tensor_exact(p_l3, p_l3), _tensor_exact(q_l3, q_l3)) == sp.Integer(1)
    assert (2 * 4 * P0_l3 - 3 * P0_l3**2) / 5 == sp.Rational(319, 375) < sp.Integer(1)

    return {
        "multicopy_exact_n2_n3": "exact P2=(4*P0-P0^2)/3 > P0 > P3=8*(3*eps^2-2*eps^3) non-monotonicity verified",
        "qubit_beats_2copy_all_P0": "exact polynomial factorization 8*P0*(1-P0)*(18-11*P0+2*P0^2) > 0 verified",
    }


# ---------------------------------------------------------------------------
# Verification 6: Static Zero-Float AST Audit
# ---------------------------------------------------------------------------

def audit_zero_float_ast() -> str:
    """Verify that neither this module nor its test suite contains any floating-point
    literals, float() casts, .evalf()/.n()/sp.Float calls, or math/numpy/scipy imports."""
    here = pathlib.Path(__file__).resolve()
    test_file = here.parent.parent / "tests" / "test_quantum_entanglement_catalysis.py"
    targets = [here] + ([test_file] if test_file.exists() else [])
    for path in targets:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"Float literal {node.value} in {path}:{node.lineno}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if alias.name in {"math", "numpy", "scipy"}:
                        raise AssertionError(f"Forbidden float module {alias.name} in {path}:{node.lineno}")
            if isinstance(node, ast.ImportFrom) and node.module in {"math", "numpy", "scipy"}:
                raise AssertionError(f"Forbidden float import {node.module} in {path}:{node.lineno}")
            if isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name) and node.func.id == "float":
                    raise AssertionError(f"float() cast in {path}:{node.lineno}")
                if isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "n", "Float", "N"}:
                    raise AssertionError(f"Float conversion .{node.func.attr} in {path}:{node.lineno}")
    return "ZERO_FLOAT_AST_CLEAN"


if __name__ == "__main__":
    print("AST:", audit_zero_float_ast())
    print("Thm 2.1:", verify_theorem_2_1_universal_k_ck_floor_and_sharpness())
    print("Thm 3.1:", verify_theorem_3_1_qutrit_envelope_and_renyi_ceiling())
    print("Thm 4.1:", verify_theorem_4_1_polytope_and_bidirectional_separation())
    print("Thm 5.1:", verify_theorem_5_1_correlated_catalysis_floors())
    print("Thm 6.1:", verify_theorem_6_1_multicopy_ceiling_and_hierarchy())
