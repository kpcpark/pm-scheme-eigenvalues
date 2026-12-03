"""Standalone exact 0-error verification engine for the Perfect Matching Association Scheme.

Uses only the Python 3.10+ standard library and `sympy` for exact rational and polynomial
algebra (`0` floating-point arithmetic in all proof certificates; `max_abs_error == "0"`).

Primary source:
- H. Gupta, A. Herman, A. Lacaze-Masmonteil, R. Maleki, and K. Meagher,
  "On the Second Largest Eigenvalue of Certain Graphs in the Perfect Matching Association Scheme",
  The Electronic Journal of Combinatorics 33(3) (2026), #P3.39,
  DOI: 10.37236/15092, arXiv:2510.17135v2 (v2: 19 Nov 2025; EJC published 28 Aug 2026).

Certifies all theorems formalized in the standalone Lean 4.36.0 + Mathlib4 library
(`PMScheme.lean` + 6 modules: `PMScheme/Base.lean`, `PMScheme/SingleCycle.lean`,
`PMScheme/Localization.lean`, `PMScheme/GarlandAndJohnson.lean`,
`PMScheme/Conjecture61.lean`, `PMScheme/Conjecture13.lean`):
1. Concrete exact integer scheme checks on `M_4`, `M_6`, `M_8` (`v_mu`, `L0` + exact `W_1` rank
   `n(2n-3)`, `L2` preserving flip & scheme symmetry, `L5` commuting single-cycle factorization,
   degenerate `mu = [1^n]` identity) and explicit sharp `n = 4` eigenvectors (`A_{[2,2]}` gap
   `5 < 7`, `A_{[3,1]}` `phi^{[1^4]} = 8 > 4`, `A_{[2,1,1]}` `|phi^{[1^4]}| = 6 > 5`).
2. Exact symbolic `SymPy` and rational certificates for `L7` (`W_2`, `W_3`), `(I1)-(I5)`,
   all-`n` analytic `L9`/`L11` positivity, Garland telescoping & cubic decay (`n = 6..40`),
   `L10` flip-gap on `W_ge 4` (`n = 7..40`), and `L11` Pascal identity & `q`-bound (`n = 10..50`).
3. Exact `C_bound` Lean propagation (`n = 5..30`, including `n = 8` asymmetric `[-1/6, 1/4]`
   and `W_2, W_3 <= C(n)` at `n = 7..10`) and uniform valency bound `v_mu > 4n(n-1)` (`n = 5..15`,
   exact 3 exceptions `(5,[3,1,1],80)`, `(5,[2,2,1],60)`, `(6,[2,2,2],120)`).
4. Exact Jack (`alpha = 2`) zonal spherical tables over `Q` for `n = 2..12` (`12,646` pairs),
   verifying `L0`, `L6`, `L7`, `Theorem T1` (Conj. 6.1), `Theorem T2` (Conj. 1.3),
   `Theorem T2-Abs` (Sec. 6 abs-value), and all 5 sharp boundary witnesses including
   `(5, [2,2,1])` (`omega^{[1^5]} = 1/4 > 1/10`) and `(5, [4,1])` (`|-1/8| > 1/10`).
5. Static audit of all 7 standalone Lean 4.36.0 files (`24,377`L, `468` bare / `480` attr source
   theorems/lemmas), `scripts/check_axioms.lean` (`69` audited principal theorems), and pinned
   Mathlib4 manifest (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import json
import math
from pathlib import Path
import re
import time
from typing import Any

import sympy as sp

REPO_ROOT: Path = Path(__file__).resolve().parents[1]
LAKE_MANIFEST_REL: str = "lake-manifest.json"
CHECK_AXIOMS_REL: str = "scripts/check_axioms.lean"
EXPECTED_MATHLIB_REV: str = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
EXPECTED_AUDITED_AXIOMS: int = 69

ALLOWED_STANDARD_AXIOMS: frozenset[str] = frozenset({"Classical.choice", "Quot.sound", "propext"})
FORBIDDEN_LEAN_KEYWORDS: tuple[str, ...] = ("sorry", "axiom", "native_decide", "unsafe", "implemented_by")

STANDALONE_LEAN_SPECS: dict[str, dict[str, Any]] = {
    "PMScheme/Base.lean": {
        "lines": 5_223,
        "bare_src_thms": 118,
        "attr_src_thms": 130,
        "required_symbols": (
            "PM",
            "pmRel",
            "valency",
            "A_op",
            "A_op_isSymmetric",
            "W_le",
            "W_ge",
            "W_layer",
            "W_le_zero_eq_span_ones",
            "permAction_indB",
            "A_op_comm_permAction",
            "omegaW1",
            "L0_A_op_indB",
            "L0_A_op_W1",
            "L0_W1_ne_bot",
            "L0_finrank_W1",
            "A_op_mapsTo_W_le",
            "A_op_mapsTo_W_ge",
            "A_op_mapsTo_W_layer",
            "A_op_idPart",
            "L1_flip_gap_W1",
            "L1_flip_gap_Wge1",
            "L4_one_part_peeling_bilinear",
            "L4_flip_abs_bound",
            "L4_reduce_r1_ge_3_to_2",
            "L8_subset_avg_bilinear",
        ),
    },
    "PMScheme/SingleCycle.lean": {
        "lines": 3_205,
        "bare_src_thms": 66,
        "attr_src_thms": 66,
        "required_symbols": (
            "A_flip0",
            "A_flip0_isSymmetric",
            "A_flip0_lower_bound",
            "A_op_singleCycle_eq_comp",
            "A_flip0_comm_A_sub0",
            "L6_singleCycle",
            "L6_alternating_layer",
            "A_flip0_mapsTo_W_le",
            "A_sub0_mapsTo_W_le_one",
            "L5_base_4_W_ge_two",
            "L5_singleCycle_bounds",
            "L5_singleCycle_abs_Wge1",
            "pieceA_part1",
            "pieceA_part2",
            "L5_pieceA_n_sub_one_le_omegaW1",
            "L5_pieceA_n_sub_two_abs",
            "L5_n5_311_bound",
            "L5_n6_411_bounds",
        ),
    },
    "PMScheme/Localization.lean": {
        "lines": 7_085,
        "bare_src_thms": 141,
        "attr_src_thms": 141,
        "required_symbols": (
            "L7_master_localization",
            "omegaW2_2",
            "omegaW2_11",
            "omegaW2_2_eq",
            "omegaW2_11_eq",
            "L7_W2_eig_eq",
            "L7_W2_bounds",
            "omegaW3_3",
            "omegaW3_21",
            "omegaW3_111",
            "L7_W3_eig_eq",
            "L7_W3_bounds",
            "L7_W3_n5_eig_eq",
            "L7_W3_n5_bounds",
            "L7_n5_221_bounds",
            "L7_n5_r1_eq_2_C5",
            "L7_n6_222_W2",
            "L7_n6_r1_eq_2_asymmetric",
        ),
    },
    "PMScheme/GarlandAndJohnson.lean": {
        "lines": 4_493,
        "bare_src_thms": 76,
        "attr_src_thms": 76,
        "required_symbols": (
            "L9_garland_step",
            "L9_P0_step",
            "L9_P0_two_top",
            "L9_cubic_decay",
            "L9_P0_eq_zero",
            "L10_flip_gap_W_ge_top",
            "L10_flip_W_layer_gap",
            "L10_flip_gap_W_ge_4",
            "L10_flip_gap_W_ge_3_n6",
            "L11_q00_bound",
        ),
    },
    "PMScheme/Conjecture61.lean": {
        "lines": 1_635,
        "bare_src_thms": 29,
        "attr_src_thms": 29,
        "required_symbols": (
            "L2_preserving_flip_exists",
            "L3_laplacian_comparison",
            "valency_gt_four_flip",
            "valency_gt_80_n5",
            "theorem_T1_conjecture_6_1",
            "theorem_T1_flip_gap_exact",
        ),
    },
    "PMScheme/Conjecture13.lean": {
        "lines": 2_612,
        "bare_src_thms": 37,
        "attr_src_thms": 37,
        "required_symbols": (
            "B_val",
            "C_bound",
            "C_bound_le_B_val",
            "cert_I1",
            "cert_I2",
            "cert_I3",
            "cert_I4_W2_abs_le_B",
            "cert_I5_W3_abs_le_B",
            "A_op_onesPM",
            "theorem_T2_sec6_abs_value",
            "theorem_T2_conjecture_1_3",
        ),
    },
    "PMScheme.lean": {
        "lines": 124,
        "bare_src_thms": 1,
        "attr_src_thms": 1,
        "required_symbols": ("main_pm_scheme_summary",),
    },
}

PRIMARY_SOURCE_SCOPE: dict[str, Any] = {
    "primary_paper": (
        "Electronic Journal of Combinatorics 33(3) (2026), #P3.39, "
        "DOI: 10.37236/15092 / arXiv:2510.17135v2"
    ),
    "authors": "H. Gupta, A. Herman, A. Lacaze-Masmonteil, R. Maleki, K. Meagher",
    "companion_literature": [
        "I. G. Macdonald (Symmetric Functions and Hall Polynomials, Ch. VII.2): valencies v_mu, W_1 eigenvalue phi_mu^{[n-1,1]}, and alternating layer W_{n-1} eigenvalue v_mu (-1/2)^{n - l(mu)} (classical, NOT novel).",
        "P. Diaconis & S. Holmes (2002): flip-graph A_{[2, 1^{n-2}]} spectral gap 2n - 1 (classical, NOT novel).",
        "GHLM^2 (EJC 33(3) #P3.39, 2026) prior partial results: Sec. 3 Thm 3.1 (large-n trace for [n-k, mu']) and Sec. 4 Prop. 4.1, Thms 4.3-4.8 (7 specific families + SageMath verification for n <= 15).",
    ],
    "representation_bridge_note": (
        "Lean 4 directly proves permAction_indB, A_op_comm_permAction, ker T ~= Z (dim 2n - 1), "
        "L0_W1_ne_bot, and L0_finrank_W1 (finrank (W_layer n 1) = n*(2n - 3)), which forces the "
        "standard external S_{2n}-representation identification W_1^{(n)} ~= V_{[2n-2,2]} via "
        "M^{[2n-2,2]} = V_{[2n]} (+) V_{[2n-1,1]} (+) V_{[2n-2,2]} (IsSimpleModule is not formalized in Lean)."
    ),
    "resolved_claims": [
        "Novel Theorem T1 (Conjecture 6.1, GHLM^2 2026 Sec. 6): For ALL n >= 5, ALL mu |- n with mu not in {[1^n], [2, 1^{n-2}]}, and every nonzero f in W_ge n 1, (2n - 1) ||f||^2 < v_mu ||f||^2 - <f, A_mu f>, while A_{[2, 1^{n-2}]} attains exact gap 2n - 1 on W_1 != {0}.",
        "Novel Theorem T2 (Conjecture 1.3, GHLM^2 2026 Sec. 1): For ALL n >= 2, ALL mu |- n with r_1(mu) >= 2 or (mu = [n - 1, 1] and n != 4), and every f in W_ge n 2, <f, A_mu f> <= v_mu * omega^{[n-1,1]}(mu) * ||f||^2, attained on the n(2n - 3)-dimensional eigenspace W_1 = V_{[2n-2,2]} (including degenerate equality lambda_1 = lambda_2 = 1 for mu = [1^n], verbatim faithful to Conjecture 1.3).",
        "Novel Theorem T2-Abs (GHLM^2 2026 Sec. 6 absolute-value characterization): For ALL n >= 5, ALL mu |- n with r_1(mu) >= 2, and every f in W_ge n 2, |<f, A_mu f>| <= v_mu * omega^{[n-1,1]}(mu) * ||f||^2.",
        "Formalized Classical Companions (attributed, NOT novel): Macdonald Ch. VII.2 (L0 W_1 scalar action, finrank n(2n - 3), L6 alternating layer W_{n-1}) and Diaconis-Holmes 2002 (L1 flip-graph spectral gap 2n - 1).",
    ],
    "open_boundaries": [
        "Sharp n = 4 exclusions: A_{[2,2]} has v = 12 and eigenvalue 7 on [2,2], giving spectral gap 5 < 7 = gap(A_{[2,1,1]}) (Conj. 6.1 requires n >= 5); A_{[3,1]} has phi^{[1^4]} = 8 > 4 = phi^{[3,1]} (Conj. 1.3 requires n != 4 for [n - 1, 1]); A_{[2,1,1]} (r_1 = 2) has |phi^{[1^4]}| = |-6| = 6 > 5 = phi^{[3,1]} (Theorem T2-Abs requires n >= 5).",
        "Partitions with r_1(mu) <= 1 outside [n - 1, 1] (witnessed by (5, [2,2,1]) where omega^{[1^5]} = 1/4 > 1/10 = omega^{[4,1]}) lie outside Conjecture 1.3; moreover, characterizing all Sec. 6 absolute-value exceptions with r_1(mu) <= 1 (witnessed even for [n - 1, 1] by (5, [4,1]) where |omega^{[1^5]}| = |-1/8| > 1/10 = omega^{[4,1]}) remains open.",
    ],
}

# ---------------------------------------------------------------------------
# 1. Exact Combinatorial & Rational Helpers (0 Floats)
# ---------------------------------------------------------------------------


def dfact(k: int) -> int:
    """Exact odd/even double factorial k!! (1 for k <= 1)."""
    res = 1
    while k > 1:
        res *= k
        k -= 2
    return res


def partitions(n: int, max_part: int | None = None) -> list[tuple[int, ...]]:
    """Generate all integer partitions of n in reverse-lexicographic order."""
    if n == 0:
        return [()]
    if max_part is None:
        max_part = n
    out: list[tuple[int, ...]] = []
    for k in range(min(n, max_part), 0, -1):
        for tail in partitions(n - k, k):
            out.append((k,) + tail)
    return out


def valency(mu: tuple[int, ...]) -> int:
    """Exact valency v_mu = 2^{n - l(mu)} * n! / z_mu (Macdonald Ch. VII.2)."""
    n = sum(mu)
    cnt = Counter(mu)
    z_mu = 1
    for part, mult in cnt.items():
        z_mu *= (part**mult) * math.factorial(mult)
    return (2 ** (n - len(mu))) * math.factorial(n) // z_mu


def omega_w1(n: int, mu: tuple[int, ...]) -> Fraction:
    """Exact normalized W_1 = V_{[2n-2,2]} eigenvalue omega^{[n-1,1]}(mu)."""
    r1 = mu.count(1)
    return Fraction((2 * n - 1) * r1 - n, 2 * n * (n - 1))


def b_val(n: int) -> Fraction:
    """Exact r_1 = 2 W_1 normalized benchmark B(n) = (3n - 2) / (2n(n - 1))."""
    return Fraction(3 * n - 2, 2 * n * (n - 1))


def c_bound(n: int) -> Fraction:
    """Exact inductive bound C_bound(n) matching PMScheme/Conjecture13.lean."""
    table = {
        5: Fraction(1, 4),
        6: Fraction(1, 4),
        7: Fraction(7, 36),
        8: Fraction(5, 28),
        9: Fraction(301, 1944),
        10: Fraction(109, 756),
    }
    return table.get(n, b_val(n))


def gen_matchings(n: int) -> list[tuple[int, ...]]:
    """Generate all (2n - 1)!! fixed-point-free involutions on Fin (2n)."""
    out: list[tuple[int, ...]] = []
    arr = [-1] * (2 * n)

    def bt(first: int) -> None:
        while first < 2 * n and arr[first] != -1:
            first += 1
        if first == 2 * n:
            out.append(tuple(arr))
            return
        for partner in range(first + 1, 2 * n):
            if arr[partner] == -1:
                arr[first] = partner
                arr[partner] = first
                bt(first + 1)
                arr[first] = -1
                arr[partner] = -1

    bt(0)
    return out


def cycle_type_pm(s1: tuple[int, ...], s2: tuple[int, ...]) -> tuple[int, ...]:
    """Cycle partition mu |- n of the union M1 U M2 (halved cycle lengths of s1 * s2)."""
    m = len(s1)
    vis = [False] * m
    lens: list[int] = []
    for i in range(m):
        if not vis[i]:
            cur = i
            length = 0
            while not vis[cur]:
                vis[cur] = True
                cur = s1[s2[cur]]
                length += 1
            lens.append(length)
    cnt = Counter(lens)
    parts: list[int] = []
    for k, mult in cnt.items():
        assert mult % 2 == 0
        parts.extend([k] * (mult // 2))
    parts.sort(reverse=True)
    return tuple(parts)


# ---------------------------------------------------------------------------
# 2. Suite 1: Concrete Integer Schemes M_4, M_6, M_8 & Sharp n = 4 Witnesses
# ---------------------------------------------------------------------------


def verify_concrete_schemes() -> dict[str, Any]:
    """Exact integer matrix checks on M_4, M_6, M_8 + all three sharp n = 4 counterexamples."""
    checks: dict[str, bool] = {}

    for n in (2, 3, 4):
        ms = gen_matchings(n)
        assert len(ms) == dfact(2 * n - 1)
        parts = partitions(n)
        adj: dict[tuple[int, ...], list[list[int]]] = {mu: [] for mu in parts}
        for m1 in ms:
            row_by_mu: dict[tuple[int, ...], list[int]] = {mu: [] for mu in parts}
            for j, m2 in enumerate(ms):
                row_by_mu[cycle_type_pm(m1, m2)].append(j)
            for mu in parts:
                adj[mu].append(row_by_mu[mu])

        # Exact valencies v_mu and degenerate mu = [1^n] identity (lambda_1 = lambda_2 = 1)
        id_p = (1,) * n
        for mu in parts:
            v = valency(mu)
            assert all(len(row) == v for row in adj[mu])
        assert valency(id_p) == 1 and omega_w1(n, id_p) == Fraction(1, 1)
        assert all(adj[id_p][i] == [i] for i in range(len(ms)))
        checks[f"M{2*n}_valencies_and_idPart_exact"] = True

        # L2: preserving flip exists for every mu != [1^n] and scheme symmetry holds
        fl_p = (2,) + (1,) * (n - 2)
        for mu in parts:
            if mu == id_p:
                continue
            m_prime = adj[mu][0][0]
            p_pres = sum(1 for m2 in adj[fl_p][0] if m_prime in adj[mu][m2])
            p_tri = sum(1 for mp in adj[mu][0] if mp in adj[mu][adj[fl_p][0][0]])
            lb = sum(k * (k - 1) // 2 for k in mu)
            assert p_pres >= lb >= 1
            assert valency(fl_p) * p_tri == valency(mu) * p_pres
            assert p_tri >= 1
        checks[f"M{2*n}_L2_preserving_flip_and_symmetry"] = True

        # L0: action on 1_{B_e} and exact rank of span{1_{B_e}} over Q equals 1 + n(2n - 3)
        edges = [(u, v) for u in range(2 * n) for v in range(u + 1, 2 * n)]
        N = len(ms)
        ind_e = [[1 if m[u] == v else 0 for m in ms] for (u, v) in edges]
        for mu in parts:
            v = valency(mu)
            r1 = mu.count(1)
            a1 = Fraction(r1 * v, n)
            a0 = Fraction((n - r1) * v, 2 * n * (n - 1))
            for vec in ind_e[: min(6, len(ind_e))]:
                for i in range(N):
                    av = sum(vec[j] for j in adj[mu][i])
                    expected = a1 if vec[i] == 1 else a0
                    assert Fraction(av) == expected
        mat_e = sp.Matrix(ind_e)
        assert mat_e.rank() == 1 + n * (2 * n - 3)
        checks[f"M{2*n}_L0_W1_action_and_finrank"] = True

        # L5: exact commuting single-cycle factorization A_{[n]} = A_flip^(0) * A_{[n-1,1]}^(0)
        sc_p = (n,)
        sub_p = (n - 1, 1)
        a_fl0 = [[0] * N for _ in range(N)]
        a_sub0 = [[0] * N for _ in range(N)]
        for i in range(N):
            for j in adj[fl_p][i]:
                if ms[i][0] != ms[j][0]:
                    a_fl0[i][j] = 1
        for i in range(N):
            for j in adj[sub_p][i]:
                if ms[i][0] == ms[j][0]:
                    a_sub0[i][j] = 1
        for i in range(N):
            sc_set = set(adj[sc_p][i])
            for j in range(N):
                p1 = sum(a_fl0[i][k] * a_sub0[k][j] for k in range(N))
                p2 = sum(a_sub0[i][k] * a_fl0[k][j] for k in range(N))
                exp = 1 if j in sc_set else 0
                assert p1 == exp and p2 == exp
        checks[f"M{2*n}_L5_commuting_single_cycle_factorization"] = True

    # Explicit sharp n = 4 counterexamples on M_8 (105 matchings)
    ms4 = gen_matchings(4)
    N4 = len(ms4)
    adj4_22: list[list[int]] = [[] for _ in range(N4)]
    adj4_31: list[list[int]] = [[] for _ in range(N4)]
    adj4_211: list[list[int]] = [[] for _ in range(N4)]
    for i, m1 in enumerate(ms4):
        for j, m2 in enumerate(ms4):
            ct = cycle_type_pm(m1, m2)
            if ct == (2, 2):
                adj4_22[i].append(j)
            elif ct == (3, 1):
                adj4_31[i].append(j)
            elif ct == (2, 1, 1):
                adj4_211[i].append(j)

    # Sharpness witness 1: Conjecture 6.1 fails at n = 4 on A_{[2,2]} (gap = 5 < 7)
    def edges_in_0123(m: tuple[int, ...]) -> int:
        return sum(1 for u in range(4) if m[u] < 4) // 2

    vals_k = [edges_in_0123(m) for m in ms4]
    rep = {k: vals_k.index(k) for k in (0, 1, 2)}
    M_k = sp.Matrix([
        [sum(1 for j in adj4_22[rep[r]] if vals_k[j] == c) for c in (0, 1, 2)]
        for r in (0, 1, 2)
    ])
    ns7 = (M_k - 7 * sp.eye(3)).nullspace()
    assert len(ns7) == 1
    den7 = math.lcm(*[int(sp.fraction(sp.Rational(x))[1]) for x in ns7[0]])
    eig7_coeffs = [int(sp.Rational(x) * den7) for x in ns7[0]]
    w_22 = [eig7_coeffs[vals_k[i]] for i in range(N4)]
    assert any(x != 0 for x in w_22) and sum(w_22) == 0
    assert all(sum(w_22[j] for j in adj4_22[i]) == 7 * w_22[i] for i in range(N4))
    assert valency((2, 2)) == 12 and valency((2, 2)) - 7 == 5 < 2 * 4 - 1
    checks["Sharp_n4_Conj61_counterexample_A22_gap5_lt_7"] = True

    # Sharpness witnesses 2 & 3: exact 24-support bipartite Pfaffian alternating vector in W_3^{(4)}
    def bip_sign(m: tuple[int, ...]) -> int:
        perm: list[int] = []
        for i in range(4):
            p = m[2 * i]
            if p % 2 == 0:
                return 0
            perm.append((p - 1) // 2)
        inv = sum(1 for a in range(4) for b in range(a + 1, 4) if perm[a] > perm[b])
        return -1 if inv % 2 else 1

    w_alt = [bip_sign(m) for m in ms4]
    assert sum(abs(x) for x in w_alt) == 24 and sum(w_alt) == 0
    for u in range(8):
        for v in range(u + 1, 8):
            assert sum(w_alt[i] for i, m in enumerate(ms4) if m[u] == v) == 0

    # Witness 2: Conjecture 1.3 fails at n = 4 on A_{[3,1]} (phi^{[1^4]} = 8 > 4 = phi^{[3,1]})
    assert all(sum(w_alt[j] for j in adj4_31[i]) == 8 * w_alt[i] for i in range(N4))
    assert valency((3, 1)) * omega_w1(4, (3, 1)) == Fraction(4, 1)
    checks["Sharp_n4_Conj13_counterexample_A31_alt8_gt_W1_4"] = True

    # Witness 3: Theorem T2-Abs requires n >= 5 (at n = 4, A_{[2,1,1]} has r_1 = 2, |phi^{[1^4]}| = 6 > 5)
    assert all(sum(w_alt[j] for j in adj4_211[i]) == -6 * w_alt[i] for i in range(N4))
    assert (2, 1, 1).count(1) == 2 and valency((2, 1, 1)) * omega_w1(4, (2, 1, 1)) == Fraction(5, 1)
    checks["Sharp_n4_T2Abs_counterexample_A211_abs_alt6_gt_W1_5"] = True

    return {
        "passed": all(checks.values()),
        "max_abs_error": "0",
        "checks_count": len(checks),
        "checks": checks,
        "sharp_n4_A22_eig7_coeffs": eig7_coeffs,
        "sharp_n4_A31_alt_support": 24,
        "sharp_n4_A211_alt_eig": -6,
        "sharp_n4_A211_w1_eig": 5,
    }


# ---------------------------------------------------------------------------
# 3. Suite 2: Exact Symbolic Certificates L7, L9, L10, L11, & (I1)-(I5)
# ---------------------------------------------------------------------------


def verify_symbolic_certificates() -> dict[str, Any]:
    """Exact SymPy verification of L7 (W_2, W_3), (I1)-(I5), and L9/L10/L11 certificates."""
    n, r1, r2, r3, k, a, b = sp.symbols("n r1 r2 r3 k a b")
    c = sp.Symbol("c")
    checks: dict[str, bool] = {}

    # 1) Exact L7 r = 2 and r = 3 Mobius inversion formulas
    P_id = r1 * (r1 - 1) / (n * (n - 1))
    P_fl = r2 / (n * (n - 1))
    P_01 = r1 * (n - r1) / (n * (n - 1))
    P_02 = (n - r1 - 2 * r2) / (2 * n * (n - 1))
    P_em = sp.simplify(1 - P_id - 2 * P_fl - 2 * P_01 - 4 * P_02)
    ct_id = sp.simplify(P_id - 2 * P_01 / (2 * n - 4) + P_em / ((2 * n - 4) * (2 * n - 6)))
    ct_fl = sp.simplify(P_fl - 2 * P_02 / (2 * n - 4) + P_em / ((2 * n - 4) * (2 * n - 6)))
    w2_2 = sp.simplify(ct_id + 2 * ct_fl)
    w2_11 = sp.simplify(ct_id - ct_fl)
    lean_w2_2 = (
        (2 * n - 3) * (2 * n - 5) * (r1 * (r1 - 1) + 2 * r2)
        - 2 * (n - 2) * (2 * n - 3) * r1
        - n * (n - 3)
    ) / (4 * n * (n - 1) * (n - 2) * (n - 3))
    lean_w2_11 = (n - (2 * n - 1) * r1 + (2 * n - 2) * (r1 * (r1 - 1) - r2)) / (
        2 * n * (n - 1) * (n - 2)
    )
    checks["L7_W2_matches_Lean_exact"] = (
        sp.simplify(w2_2 - lean_w2_2) == 0 and sp.simplify(w2_11 - lean_w2_11) == 0
    )

    P3a = r1 * (r1 - 1) * (r1 - 2) / (n * (n - 1) * (n - 2))
    P3b = r1 * r2 / (n * (n - 1) * (n - 2))
    P3c = 3 * r3 / (4 * n * (n - 1) * (n - 2))
    P2a = r1 * (r1 - 1) * (n - r1) / (n * (n - 1) * (n - 2))
    P2b = r2 * (n - 2 - r1) / (n * (n - 1) * (n - 2))
    P2c = r1 * (n - r1 - 2 * r2) / (2 * n * (n - 1) * (n - 2))
    P2d = (n - r1 - 2 * r2 - 3 * r3) / (4 * n * (n - 1) * (n - 2))
    P1a = sp.simplify(r1 / n - P3a - 2 * P3b - 2 * P2a - 4 * P2c)
    P1b = sp.simplify((n - r1) / (2 * n * (n - 1)) - P3b - 2 * P3c - P2b - P2c - 4 * P2d)
    P0 = sp.simplify(
        1 - P3a - 6 * P3b - 8 * P3c - 3 * P2a - 6 * P2b - 12 * P2c - 24 * P2d - 3 * P1a - 12 * P1b
    )
    d1, d2, d3 = 2 * n - 6, (2 * n - 6) * (2 * n - 8), (2 * n - 6) * (2 * n - 8) * (2 * n - 10)
    c111 = sp.simplify(P3a - 3 * P2a / d1 + 3 * P1a / d2 - P0 / d3)
    c21 = sp.simplify(P3b - (P2b + 2 * P2c) / d1 + (P1a + 2 * P1b) / d2 - P0 / d3)
    c3 = sp.simplify(P3c - 3 * P2d / d1 + 3 * P1b / d2 - P0 / d3)
    w3_3 = sp.simplify(c111 + 6 * c21 + 8 * c3)
    w3_21 = sp.simplify(c111 + c21 - 2 * c3)
    w3_111 = sp.simplify(c111 - 3 * c21 + 2 * c3)
    checks["L7_W3_n5_221_exact"] = (
        w3_21.subs({n: 5, r1: 1, r2: 2, r3: 0}) == sp.Rational(1, 12)
        and w3_111.subs({n: 5, r1: 1, r2: 2, r3: 0}) == sp.Rational(-1, 20)
    )

    # 2) Positive polynomial certificates (I1)-(I5)
    Bn = (3 * n - 2) / (2 * n * (n - 1))
    wf4 = 1 - 4 * (2 * n - 7) / (n * (n - 1))
    num1 = sp.expand(sp.numer(sp.together(Bn - ((2 + wf4) / 3) * Bn.subs(n, n - 2))).subs(n, k + 13))
    checks["Cert_I1_c2_n_ge_13"] = num1 == 6 * k**2 + 68 * k + 58

    p3 = (n - 3) * (n - 5) / ((n - 1) * (n - 2))
    num2 = sp.expand(
        sp.numer(sp.together(Bn - (p3 + (1 - p3) / 4) * Bn.subs(n, n - 3))).subs(n, k + 8)
    )
    checks["Cert_I2_c3_n_ge_8"] = num2 == 9 * k**3 + 162 * k**2 + 885 * k + 1512

    pc = (n - c) * (n - c - 1) * (n - c - 2) / ((n - 1) * (n - 2) * (n - 4))
    pnc = c * (c - 1) * (c - 2) / ((n - 1) * (n - 2) * (n - 4))
    qub = sp.Rational(108, 1) / (n * (n - 1) * (n - 2) * (n - 3))
    bnd4 = qub + pnc / (2 * (c - 1)) + (pc + (1 - pc) / (2 * (c - 1))) * Bn.subs(n, n - c)
    poly4 = sp.Poly(
        sp.expand(sp.numer(sp.together(Bn - bnd4)).subs({n: 10 + 2 * a + b, c: 4 + a})), a, b
    )
    checks["Cert_I3_c_ge_4_n_ge_10_33_pos_monomials"] = (
        min(poly4.coeffs()) >= 12 and len(poly4.coeffs()) == 33
    )

    checks["Cert_I4_W2_both_endpoints_n_ge_6"] = all(
        min(sp.Poly(sp.expand(sp.numer(sp.together(e.subs(r2, end))).subs(n, k + 6)), k).all_coeffs()) >= 0
        for f in (w2_2.subs(r1, 2), w2_11.subs(r1, 2))
        for e in (Bn - f, Bn + f)
        for end in (0, (n - 2) / 2)
    )

    checks["Cert_I5_W3_all_3_vertices_n_ge_6"] = all(
        min(sp.Poly(sp.expand(sp.numer(sp.together(e.subs(v))).subs(n, k + 6)), k).all_coeffs()) >= 0
        for f in (w3_3.subs(r1, 2), w3_21.subs(r1, 2), w3_111.subs(r1, 2))
        for e in (Bn - f, Bn + f)
        for v in ({r2: 0, r3: 0}, {r2: (n - 2) / 2, r3: 0}, {r2: 0, r3: (n - 2) / 3})
    )

    # 3) All-n analytic L9 & L11 certificates
    p2_gap = sp.expand(3 * (n - 3) * (n - 4) - (n - 5) * (3 * n - 8)).subs(n, k + 6)
    pj_gap = sp.expand(
        (n - 4) * (2 * a + 5) * (n - a - 5) - (n - a - 6) * ((n - 4) * (2 * a + 5) + 4)
    ).subs(n, a + 7 + b)
    ar_gap = sp.expand(
        (2 * (a + 4) + 1) * (2 * (a + 4) + 4 + b - (a + 4)) - (2 * (a + 4) + 3) * (a + 5)
    )
    checks["Cert_L9_L11_all_n_analytic"] = (
        min(sp.Poly(p2_gap, k).all_coeffs()) > 0
        and min(sp.Poly(pj_gap, a, b).coeffs()) > 0
        and min(sp.Poly(ar_gap, a, b).coeffs()) > 0
    )

    # 4) Exact Garland telescoping & L10 flip-gap (n = 6..40) + L11 Pascal & q-bound (n = 10..50)
    gar_ok, gap_ok = True, True
    for ni in range(6, 41):
        R = {3: Fraction(0)}
        p0 = Fraction(1)
        for ki in range(4, ni - 1):
            mi = ni - ki
            R[ki] = Fraction(mi - 1, mi + 1) * R[ki - 1] + mi * (2 * mi - 1) + ki
            cl = mi * (mi - 1) * (2 * (ni - 3 - mi) + Fraction(ni, mi - 1) - Fraction(ni, ni - 4))
            if R[ki] != cl:
                gar_ok = False
        for mi in range(2, ni - 3):
            ki = ni - mi
            p0 *= R[ki] / ((ki + 1) * mi * (2 * mi - 1))
            if p0 > Fraction((ni - mi) * (ni - mi - 1) * (ni - mi - 2), (ni - 1) * (ni - 2) * (ni - 4)):
                gar_ok = False
        if ni >= 7:
            tgt = 4 * (2 * ni - 7)
            mid_ok = all(ri * (2 * ni - 2 * ri + 1) >= tgt for ri in range(4, ni - 3))
            if not (mid_ok and Fraction(7 * ni * (ni - 3), 6) >= tgt):
                gap_ok = False
    checks["L9_Garland_telescoping_and_cubic_n6_40"] = gar_ok
    checks["L10_flip_gap_Wge4_n7_40"] = gap_ok

    pas_ok = all(
        sum(math.comb(ri, u) * dfact(2 * u - 1) * dfact(2 * A - 2 * u - 1) for u in range(ri + 1))
        == (2**ri) * (math.factorial(A) // math.factorial(A - ri)) * dfact(2 * A - 2 * ri - 1)
        for A in range(2, 12)
        for ri in range(A)
    )
    q_ok = True
    for ni in range(10, 51):
        for ci in range(4, (ni - 2) // 2 + 1):
            for ri in range(4, ci + 1):
                num = math.factorial(2 * ri)
                den = math.factorial(ri)
                for j in range(1, ri + 1):
                    num *= (ci - j + 1) * (ni - ci - j + 1)
                    den *= (ni - j + 1) * (2 * ci - 2 * j + 1) * (2 * (ni - ci) - 2 * j + 1)
                if Fraction(num, den) > Fraction(9, 2 * math.comb(ni, 4)):
                    q_ok = False
    checks["L11_Pascal_and_q_bound_n10_50"] = pas_ok and q_ok

    checks = {key: bool(val) for key, val in checks.items()}
    return {
        "passed": all(checks.values()),
        "max_abs_error": "0",
        "checks_count": len(checks),
        "checks": checks,
        "w2_exprs": (w2_2, w2_11),
        "w3_exprs": (w3_3, w3_21, w3_111),
    }


# ---------------------------------------------------------------------------
# 4. Suite 3: C_bound Propagation (n = 5..30) & Uniform Valency (n = 5..15)
# ---------------------------------------------------------------------------


def verify_c_bound_and_valency(
    w2_exprs: tuple[Any, Any], w3_exprs: tuple[Any, Any, Any]
) -> dict[str, Any]:
    """Exact C_bound propagation (n = 5..30) matching Lean + uniform valency bound (n = 5..15)."""
    n, r1, r2, r3 = sp.symbols("n r1 r2 r3")
    checks: dict[str, bool] = {}

    prop_ok = True
    for ni in range(5, 31):
        Ci = c_bound(ni)
        Bi = b_val(ni)
        if Ci > Bi or Ci < 0:
            prop_ok = False
        if ni >= 7:
            wf = 1 - Fraction(4 * (2 * ni - 7), ni * (ni - 1))
            if ni == 8:
                p0m = (1 + 2 * wf) / 3
                c2b = max(
                    p0m * Fraction(1, 4) + (1 - p0m) * Fraction(1, 12),
                    p0m * Fraction(1, 6) + (1 - p0m) * Fraction(1, 8),
                )
            else:
                c2b = ((2 + wf) / 3) * c_bound(ni - 2)
            p3v = Fraction((ni - 3) * (ni - 5), (ni - 1) * (ni - 2))
            c3b = (p3v + (1 - p3v) * Fraction(1, 4)) * b_val(ni - 3) if ni >= 8 else Fraction(0)
            c4b = max(
                [
                    Fraction(9, 2 * math.comb(ni, 4))
                    + Fraction(ci * (ci - 1) * (ci - 2), (ni - 1) * (ni - 2) * (ni - 4) * 2 * (ci - 1))
                    + (
                        Fraction((ni - ci) * (ni - ci - 1) * (ni - ci - 2), (ni - 1) * (ni - 2) * (ni - 4))
                        + (
                            1
                            - Fraction(
                                (ni - ci) * (ni - ci - 1) * (ni - ci - 2),
                                (ni - 1) * (ni - 2) * (ni - 4),
                            )
                        )
                        * Fraction(1, 2 * (ci - 1))
                    )
                    * b_val(ni - ci)
                    for ci in range(4, (ni - 2) // 2 + 1)
                ],
                default=Fraction(0),
            )
            pA = Fraction(1, 2 * (ni - 3))
            if max(pA, c2b, c3b, c4b) > Ci:
                prop_ok = False
            if ni in (7, 8, 9, 10):
                vs = [
                    {r2: 0, r3: 0},
                    {r2: sp.Rational(ni - 2, 2), r3: 0},
                    {r2: 0, r3: sp.Rational(ni - 2, 3)},
                ]
                mw2 = max(
                    abs(Fraction(str(e.subs(r1, 2).subs(v).subs(n, ni))))
                    for e in w2_exprs
                    for v in vs[:2]
                )
                mw3 = max(
                    abs(Fraction(str(e.subs(r1, 2).subs(v).subs(n, ni))))
                    for e in w3_exprs
                    for v in vs
                )
                if mw2 > Ci or mw3 > Ci:
                    prop_ok = False
    checks["C_bound_Lean_propagation_n5_30"] = prop_ok

    exceptions: list[tuple[int, tuple[int, ...], int]] = []
    for ni in range(5, 16):
        id_p = (1,) * ni
        fl_p = (2,) + (1,) * (ni - 2)
        for mu in partitions(ni):
            if mu in (id_p, fl_p):
                continue
            v = valency(mu)
            if v <= 4 * ni * (ni - 1):
                exceptions.append((ni, mu, v))
    expected_exc = [(5, (3, 1, 1), 80), (5, (2, 2, 1), 60), (6, (2, 2, 2), 120)]
    checks["Uniform_valency_gt_4n_nm1_exact_3_exceptions_n5_15"] = sorted(exceptions) == sorted(
        expected_exc
    )

    checks = {key: bool(val) for key, val in checks.items()}
    return {
        "passed": all(checks.values()),
        "max_abs_error": "0",
        "checks_count": len(checks),
        "checks": checks,
        "boundary_exceptions": [[ni, list(mu), v] for (ni, mu, v) in exceptions],
    }


# ---------------------------------------------------------------------------
# 5. Suite 4: Exact Jack (alpha = 2) Zonal Spherical Tables (n = 2..12)
# ---------------------------------------------------------------------------


def compute_zonal_table(
    n: int,
) -> tuple[
    list[tuple[int, ...]],
    dict[tuple[int, ...], int],
    dict[tuple[int, ...], dict[tuple[int, ...], Fraction]],
]:
    """Exact Jack polynomial (alpha = 2) zonal spherical eigenvalue table over Q."""
    parts = partitions(n)
    m = len(parts)
    idx = {p: i for i, p in enumerate(parts)}
    D = [[Fraction(0)] * m for _ in range(m)]
    for j, kap in enumerate(parts):
        kp = list(kap) + [0] * (n - len(kap))
        D[j][j] = Fraction(sum(x * (x - 1) + (n - 1 - i) * x for i, x in enumerate(kp)))
        vals = sorted(set(kp), reverse=True)
        for a_i, u in enumerate(vals):
            for v in vals[a_i + 1 :]:
                for t in range(1, (u - v) // 2 + 1):
                    x, y = u - t, v + t
                    nu_l = list(kp)
                    nu_l.remove(u)
                    nu_l.remove(v)
                    nu_l.extend([x, y])
                    nu = tuple(sorted((w for w in nu_l if w > 0), reverse=True))
                    c_nu = Counter(nu_l)
                    mult = c_nu[x] * c_nu[y] if x > y else c_nu[x] * (c_nu[x] - 1) // 2
                    D[idx[nu]][j] += Fraction((u - v) * mult)

    j_mon: dict[tuple[int, ...], list[Fraction]] = {}
    for j, lam in enumerate(parts):
        c = [Fraction(0)] * m
        c[j] = Fraction(1)
        eig = D[j][j]
        for i in range(j + 1, m):
            rhs = sum(D[i][k] * c[k] for k in range(j, i))
            c[i] = Fraction(0) if rhs == 0 else rhs / (eig - D[i][i])
        j_mon[lam] = c

    p_in_m: dict[tuple[int, ...], dict[tuple[int, ...], Fraction]] = {(): {(): Fraction(1)}}
    pbs = {s: partitions(s) for s in range(n + 1)}
    for s in range(1, n + 1):
        for mu in pbs[s]:
            r, rest = mu[0], mu[1:]
            prev = p_in_m[rest]
            cur: dict[tuple[int, ...], Fraction] = {}
            for nu in pbs[s]:
                tot = Fraction(0)
                for v, mult in Counter(nu).items():
                    if v >= r:
                        rem = list(nu)
                        rem.remove(v)
                        if v > r:
                            rem.append(v - r)
                        val = prev.get(tuple(sorted(rem, reverse=True)), Fraction(0))
                        if val:
                            tot += mult * val
                if tot:
                    cur[nu] = tot
            p_in_m[mu] = cur

    P = [[p_in_m[parts[j]].get(parts[i], Fraction(0)) for j in range(m)] for i in range(m)]
    v_map = {mu: valency(mu) for mu in parts}
    idx_1n = idx[(1,) * n]
    omega: dict[tuple[int, ...], dict[tuple[int, ...], Fraction]] = {}
    for lam in parts:
        b_vec = j_mon[lam]
        a_vec = [Fraction(0)] * m
        for i in range(m - 1, -1, -1):
            a_vec[i] = (b_vec[i] - sum(P[i][j] * a_vec[j] for j in range(i + 1, m))) / P[i][i]
        a_1n = a_vec[idx_1n]
        omega[lam] = {parts[j]: a_vec[j] / (v_map[parts[j]] * a_1n) for j in range(m)}
    return parts, v_map, omega


def verify_zonal_tables(
    w2_exprs: tuple[Any, Any], w3_exprs: tuple[Any, Any, Any]
) -> dict[str, Any]:
    """Exact Jack zonal tables for n = 2..12 (`12,646` pairs) + all 5 sharp boundary witnesses."""
    n_sym, r1_sym, r2_sym, r3_sym = sp.symbols("n r1 r2 r3")
    w2_2, w2_11 = w2_exprs
    w3_3, w3_21, w3_111 = w3_exprs

    total_pairs = 0
    l0_ok = l6_ok = l7_ok = t1_ok = t2_ok = t2_abs_ok = True
    sharp_witnesses: dict[str, dict[str, Any]] = {}

    for ni in range(2, 13):
        parts, v_map, omega = compute_zonal_table(ni)
        id_p = (1,) * ni
        fl_p = (2,) + (1,) * (ni - 2)
        lam_top = (ni,)
        lam_w1 = (ni - 1, 1)
        lam_alt = (1,) * ni

        for mu in parts:
            total_pairs += len(parts)
            r1v, r2v, r3v = mu.count(1), mu.count(2), mu.count(3)

            if omega[lam_w1][mu] != omega_w1(ni, mu):
                l0_ok = False
            if omega[lam_alt][mu] != Fraction(-1, 2) ** (ni - len(mu)):
                l6_ok = False

            if ni >= 4:
                for lam, expr in (((ni - 2, 2), w2_2), ((ni - 2, 1, 1), w2_11)):
                    if omega[lam][mu] != Fraction(
                        str(expr.subs({n_sym: ni, r1_sym: r1v, r2_sym: r2v}))
                    ):
                        l7_ok = False
            if ni >= 6 and r1v == 2:
                for lam, expr in (
                    ((ni - 3, 3), w3_3),
                    ((ni - 3, 2, 1), w3_21),
                    ((ni - 3, 1, 1, 1), w3_111),
                ):
                    if omega[lam][mu] != Fraction(
                        str(expr.subs({n_sym: ni, r1_sym: r1v, r2_sym: r2v, r3_sym: r3v}))
                    ):
                        l7_ok = False

            if ni >= 5 and mu != id_p:
                min_gap = min(v_map[mu] * (1 - omega[lam][mu]) for lam in parts if lam != lam_top)
                if mu == fl_p:
                    if min_gap != Fraction(2 * ni - 1, 1):
                        t1_ok = False
                else:
                    if min_gap <= Fraction(2 * ni - 1, 1):
                        t1_ok = False

            if r1v >= 2 or (mu == (ni - 1, 1) and ni != 4):
                w1_val = omega[lam_w1][mu]
                if any(omega[lam][mu] > w1_val for lam in parts if lam != lam_top):
                    t2_ok = False

            if ni >= 5 and r1v >= 2:
                w1_val = omega[lam_w1][mu]
                if any(abs(omega[lam][mu]) > w1_val for lam in parts if lam != lam_top):
                    t2_abs_ok = False

            # Record all 5 sharp boundary witnesses directly from exact zonal tables
            if ni == 4 and mu == (2, 2):
                phi_22 = v_map[mu] * omega[(2, 2)][mu]
                gap = v_map[mu] - phi_22
                sharp_witnesses["n4_A22_conj61"] = {
                    "n": 4,
                    "mu": [2, 2],
                    "valency": v_map[mu],
                    "phi_22": str(phi_22),
                    "gap": str(gap),
                    "flip_gap": 7,
                    "strictly_below_flip_gap": gap < 7,
                }
            elif ni == 4 and mu == (3, 1):
                phi_w1 = v_map[mu] * omega[lam_w1][mu]
                phi_alt = v_map[mu] * omega[lam_alt][mu]
                sharp_witnesses["n4_A31_conj13"] = {
                    "n": 4,
                    "mu": [3, 1],
                    "phi_W1": str(phi_w1),
                    "phi_alt": str(phi_alt),
                    "alt_gt_W1": phi_alt > phi_w1,
                }
            elif ni == 4 and mu == (2, 1, 1):
                phi_w1 = v_map[mu] * omega[lam_w1][mu]
                phi_alt = v_map[mu] * omega[lam_alt][mu]
                sharp_witnesses["n4_A211_t2abs"] = {
                    "n": 4,
                    "mu": [2, 1, 1],
                    "r_1": r1v,
                    "phi_W1": str(phi_w1),
                    "phi_alt": str(phi_alt),
                    "abs_alt_gt_W1": abs(phi_alt) > phi_w1,
                }
            elif ni == 5 and mu == (2, 2, 1):
                sharp_witnesses["n5_A221_r1_1_conj13"] = {
                    "n": 5,
                    "mu": [2, 2, 1],
                    "r_1": r1v,
                    "omega_W1": str(omega[lam_w1][mu]),
                    "omega_alt": str(omega[lam_alt][mu]),
                    "alt_gt_W1": omega[lam_alt][mu] > omega[lam_w1][mu],
                }
            elif ni == 5 and mu == (4, 1):
                sharp_witnesses["n5_A41_r1_1_t2abs"] = {
                    "n": 5,
                    "mu": [4, 1],
                    "r_1": r1v,
                    "omega_W1": str(omega[lam_w1][mu]),
                    "omega_alt": str(omega[lam_alt][mu]),
                    "abs_alt_gt_W1": abs(omega[lam_alt][mu]) > omega[lam_w1][mu],
                }

    checks = {
        "Zonal_n2_12_L0_exact": l0_ok,
        "Zonal_n2_12_L6_exact": l6_ok,
        "Zonal_n2_12_L7_W2_W3_exact": l7_ok,
        "Zonal_n5_12_Theorem_T1_Conj61_strict": t1_ok,
        "Zonal_n2_12_Theorem_T2_Conj13": t2_ok,
        "Zonal_n5_12_Theorem_T2_Sec6_abs": t2_abs_ok,
        "Sharp_n4_A22_zonal_gap5_lt_7": bool(
            sharp_witnesses.get("n4_A22_conj61", {}).get("strictly_below_flip_gap")
        ),
        "Sharp_n4_A31_zonal_alt8_gt_4": bool(
            sharp_witnesses.get("n4_A31_conj13", {}).get("alt_gt_W1")
        ),
        "Sharp_n4_A211_zonal_abs_alt6_gt_5": bool(
            sharp_witnesses.get("n4_A211_t2abs", {}).get("abs_alt_gt_W1")
        ),
        "Sharp_n5_A221_zonal_r1_1_alt_gt_W1": bool(
            sharp_witnesses.get("n5_A221_r1_1_conj13", {}).get("alt_gt_W1")
        ),
        "Sharp_n5_A41_zonal_r1_1_abs_alt_gt_W1": bool(
            sharp_witnesses.get("n5_A41_r1_1_t2abs", {}).get("abs_alt_gt_W1")
        ),
    }
    checks = {key: bool(val) for key, val in checks.items()}
    return {
        "passed": all(checks.values()),
        "max_abs_error": "0",
        "checks_count": len(checks),
        "checks": checks,
        "zonal_pairs_verified": total_pairs,
        "sharp_witnesses": sharp_witnesses,
    }


# ---------------------------------------------------------------------------
# 5. Standalone Lean 4 Static Source & Manifest Audit
# ---------------------------------------------------------------------------


def _strip_lean_comments_and_strings(text: str) -> str:
    """Strip nested Lean /- ... -/ block comments, -- line comments, and string literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
                out.append(" ")
            elif ch == "\n":
                out.append("\n")
            i += 1
            continue
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _find_forbidden_lean_tokens(stripped_code: str) -> list[str]:
    hits: list[str] = []
    for kw in FORBIDDEN_LEAN_KEYWORDS:
        if re.search(rf"\b{re.escape(kw)}\b", stripped_code):
            hits.append(kw)
    return hits



def audit_lean_sources_static(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Static audit of all 7 standalone Lean files, check_axioms.lean, and lake-manifest.json."""
    bare_re = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\b")
    attr_re = re.compile(r"^\s*(?:@\[[^\]]+\]\s*)*(?:private\s+|protected\s+)?(?:theorem|lemma)\b")

    per_file: dict[str, dict[str, Any]] = {}
    total_lines = 0
    total_bare = 0
    total_attr = 0
    violations: list[str] = []

    for rel_path, spec in STANDALONE_LEAN_SPECS.items():
        fp = repo_root / rel_path
        if not fp.is_file():
            violations.append(f"Missing Lean file: {rel_path}")
            continue
        raw = fp.read_text(encoding="utf-8")
        lines = raw.splitlines()
        stripped = _strip_lean_comments_and_strings(raw)
        stripped_lines = stripped.splitlines()
        bare_cnt = sum(1 for ln in stripped_lines if bare_re.match(ln))
        attr_cnt = sum(1 for ln in stripped_lines if attr_re.match(ln))
        bad_kws = _find_forbidden_lean_tokens(stripped)
        if bad_kws:
            violations.append(f"Forbidden Lean keywords in {rel_path}: {bad_kws}")
        if len(lines) != spec["lines"]:
            violations.append(f"Line count mismatch in {rel_path}: {len(lines)} != {spec['lines']}")
        if bare_cnt != spec["bare_src_thms"]:
            violations.append(
                f"Bare theorem/lemma count mismatch in {rel_path}: {bare_cnt} != {spec['bare_src_thms']}"
            )
        if attr_cnt != spec["attr_src_thms"]:
            violations.append(
                f"Attr theorem/lemma count mismatch in {rel_path}: {attr_cnt} != {spec['attr_src_thms']}"
            )
        missing_syms = [
            sym
            for sym in spec["required_symbols"]
            if not re.search(rf"\b{re.escape(sym)}\b", stripped)
        ]
        if missing_syms:
            violations.append(f"Missing symbols in {rel_path}: {missing_syms}")

        total_lines += len(lines)
        total_bare += bare_cnt
        total_attr += attr_cnt
        per_file[rel_path] = {
            "lines": len(lines),
            "bare_src_thms": bare_cnt,
            "attr_src_thms": attr_cnt,
            "forbidden_keywords": bad_kws,
            "missing_symbols": missing_syms,
        }

    # Check scripts/check_axioms.lean
    ax_fp = repo_root / CHECK_AXIOMS_REL
    audited_axioms_count = 0
    if not ax_fp.is_file():
        violations.append(f"Missing axiom audit script: {CHECK_AXIOMS_REL}")
    else:
        ax_lines = ax_fp.read_text(encoding="utf-8").splitlines()
        audited_axioms_count = sum(
            1 for ln in ax_lines if ln.strip().startswith("#print axioms PMScheme.")
        )
        if audited_axioms_count != EXPECTED_AUDITED_AXIOMS:
            violations.append(
                f"Axiom script count mismatch: {audited_axioms_count} != {EXPECTED_AUDITED_AXIOMS}"
            )

    # Pinned Mathlib4 manifest audit
    manifest_fp = repo_root / LAKE_MANIFEST_REL
    manifest_info: dict[str, Any] = {}
    if not manifest_fp.is_file():
        violations.append(f"Missing manifest: {LAKE_MANIFEST_REL}")
    else:
        m_data = json.loads(manifest_fp.read_text(encoding="utf-8"))
        mathlib_pkg = next(
            (pkg for pkg in m_data.get("packages", []) if pkg.get("name") == "mathlib"), None
        )
        if not isinstance(mathlib_pkg, dict):
            violations.append("Missing mathlib package entry in lake-manifest.json")
        else:
            rev = mathlib_pkg.get("rev")
            in_rev = mathlib_pkg.get("inputRev")
            if rev != EXPECTED_MATHLIB_REV:
                violations.append(f"Unexpected mathlib rev: {rev!r} != {EXPECTED_MATHLIB_REV!r}")
            if in_rev != "v4.36.0":
                violations.append(f"Unexpected mathlib inputRev: {in_rev!r} != 'v4.36.0'")
            manifest_info = {"rev": rev, "inputRev": in_rev}

    return {
        "passed": len(violations) == 0,
        "max_abs_error": "0",
        "total_lines": total_lines,
        "total_bare_src_thms": total_bare,
        "total_attr_src_thms": total_attr,
        "audited_axioms_count": audited_axioms_count,
        "per_file": per_file,
        "mathlib_manifest": manifest_info,
        "violations": violations,
    }


def run_all_pm_scheme_verifications() -> dict[str, Any]:
    """Execute all 5 exact 0-error verification suites."""
    t0 = time.perf_counter()
    s1 = verify_concrete_schemes()
    s2 = verify_symbolic_certificates()
    s3 = verify_c_bound_and_valency(s2["w2_exprs"], s2["w3_exprs"])
    s4 = verify_zonal_tables(s2["w2_exprs"], s2["w3_exprs"])
    s5 = audit_lean_sources_static()

    s2_clean = {k: v for k, v in s2.items() if k not in ("w2_exprs", "w3_exprs")}
    sections: dict[str, Any] = {
        "section1_concrete_schemes_M4_M6_M8_and_sharp_n4": s1,
        "section2_symbolic_L7_L9_L10_L11_I1_I5": s2_clean,
        "section3_c_bound_propagation_and_valency": s3,
        "section4_exact_zonal_tables_n2_12": s4,
        "section5_lean_static_audit": s5,
    }

    elapsed = round(time.perf_counter() - t0, 3)
    return {
        "passed": all(r["passed"] for r in sections.values()),
        "max_abs_error": "0",
        "runtime_sec": elapsed,
        "scope": PRIMARY_SOURCE_SCOPE,
        "sections": sections,
    }


if __name__ == "__main__":
    report = run_all_pm_scheme_verifications()
    print(json.dumps(report, indent=2))
    raise SystemExit(0 if report["passed"] else 1)
