"""Pytest verification suite for the standalone PMScheme repository."""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import sys

VERIFY_DIR = Path(__file__).resolve().parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

import pm_scheme_verify as pv

ALLOWED_ENGINE_IMPORTS = frozenset(
    {
        "__future__",
        "collections",
        "fractions",
        "json",
        "math",
        "pathlib",
        "re",
        "sympy",
        "time",
        "typing",
    }
)


def _collect_import_roots(py_path: Path) -> set[str]:
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                roots.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            if node.level == 0 and node.module:
                roots.add(node.module.split(".")[0])
    return roots


def test_verifier_imports_and_no_dead_assignments() -> None:
    engine_path = VERIFY_DIR / "pm_scheme_verify.py"
    assert engine_path.is_file()
    roots = _collect_import_roots(engine_path)
    assert roots.issubset(ALLOWED_ENGINE_IMPORTS), roots - ALLOWED_ENGINE_IMPORTS

    tree = ast.parse(engine_path.read_text(encoding="utf-8"), filename=str(engine_path))
    assigned = {
        node.id
        for node in ast.walk(tree)
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store)
    }
    assert "p_mu_fl_mu" not in assigned
    assert "v_22_raw" not in assigned


def test_primary_source_scope_and_exact_helpers() -> None:
    scope = pv.PRIMARY_SOURCE_SCOPE
    assert "2510.17135v2" in scope["primary_paper"]
    assert "10.37236/15092" in scope["primary_paper"]
    assert "33(3)" in scope["primary_paper"]
    assert len(scope["companion_literature"]) == 3
    assert len(scope["resolved_claims"]) == 4
    assert len(scope["open_boundaries"]) == 2
    assert "IsSimpleModule" in scope["representation_bridge_note"]
    assert "V_{[2n-2,2]}" in scope["representation_bridge_note"]

    for n in range(2, 10):
        id_p = (1,) * n
        fl_p = (2,) + (1,) * (n - 2)
        assert pv.valency(id_p) == 1
        assert pv.omega_w1(n, id_p) == Fraction(1, 1)
        assert pv.valency(fl_p) == n * (n - 1)
        assert pv.valency(fl_p) * (1 - pv.omega_w1(n, fl_p)) == Fraction(2 * n - 1, 1)
        assert pv.c_bound(n) <= pv.b_val(n)
    assert pv.valency((2, 2)) == 12
    assert pv.valency((3, 1)) == 32
    assert pv.valency((2, 2, 1)) == 60
    assert pv.valency((3, 1, 1)) == 80
    assert pv.valency((4, 1)) == 240
    assert pv.valency((2, 2, 2)) == 120


def test_concrete_schemes_and_sharp_n4_counterexamples() -> None:
    res = pv.verify_concrete_schemes()
    assert res["passed"] is True
    assert res["max_abs_error"] == "0"
    assert res["checks_count"] == 15
    assert res["sharp_n4_A22_eig7_coeffs"] == [3, -2, 8]
    assert res["sharp_n4_A31_alt_support"] == 24
    assert res["sharp_n4_A211_alt_eig"] == -6
    assert res["sharp_n4_A211_w1_eig"] == 5
    assert res["checks"]["Sharp_n4_Conj61_counterexample_A22_gap5_lt_7"] is True
    assert res["checks"]["Sharp_n4_Conj13_counterexample_A31_alt8_gt_W1_4"] is True
    assert res["checks"]["Sharp_n4_T2Abs_counterexample_A211_abs_alt6_gt_W1_5"] is True


def test_symbolic_certificates_and_c_bound_valency() -> None:
    sym = pv.verify_symbolic_certificates()
    assert sym["passed"] is True
    assert sym["max_abs_error"] == "0"
    assert sym["checks_count"] == 11
    for key, val in sym["checks"].items():
        assert val is True, key

    cbv = pv.verify_c_bound_and_valency(sym["w2_exprs"], sym["w3_exprs"])
    assert cbv["passed"] is True
    assert cbv["max_abs_error"] == "0"
    assert cbv["checks_count"] == 2
    assert sorted(cbv["boundary_exceptions"]) == [
        [5, [2, 2, 1], 60],
        [5, [3, 1, 1], 80],
        [6, [2, 2, 2], 120],
    ]


def test_zonal_tables_n2_12_and_all_five_sharp_counterexamples() -> None:
    sym = pv.verify_symbolic_certificates()
    zon = pv.verify_zonal_tables(sym["w2_exprs"], sym["w3_exprs"])
    assert zon["passed"] is True
    assert zon["max_abs_error"] == "0"
    assert zon["zonal_pairs_verified"] == 12_646
    assert zon["checks_count"] == 11

    sw = zon["sharp_witnesses"]
    assert sw["n4_A22_conj61"]["gap"] == "5"
    assert sw["n4_A22_conj61"]["flip_gap"] == 7
    assert sw["n4_A22_conj61"]["strictly_below_flip_gap"] is True

    assert sw["n4_A31_conj13"]["phi_alt"] == "8"
    assert sw["n4_A31_conj13"]["phi_W1"] == "4"
    assert sw["n4_A31_conj13"]["alt_gt_W1"] is True

    assert sw["n4_A211_t2abs"]["r_1"] == 2
    assert sw["n4_A211_t2abs"]["phi_alt"] == "-6"
    assert sw["n4_A211_t2abs"]["phi_W1"] == "5"
    assert sw["n4_A211_t2abs"]["abs_alt_gt_W1"] is True

    assert sw["n5_A221_r1_1_conj13"]["r_1"] == 1
    assert sw["n5_A221_r1_1_conj13"]["omega_alt"] == "1/4"
    assert sw["n5_A221_r1_1_conj13"]["omega_W1"] == "1/10"
    assert sw["n5_A221_r1_1_conj13"]["alt_gt_W1"] is True

    assert sw["n5_A41_r1_1_t2abs"]["r_1"] == 1
    assert sw["n5_A41_r1_1_t2abs"]["omega_alt"] == "-1/8"
    assert sw["n5_A41_r1_1_t2abs"]["omega_W1"] == "1/10"
    assert sw["n5_A41_r1_1_t2abs"]["abs_alt_gt_W1"] is True


def test_standalone_lean_static_audit() -> None:
    lean = pv.audit_lean_sources_static()
    assert lean["passed"] is True, lean["violations"]
    assert lean["total_lines"] == 24_377
    assert lean["total_bare_src_thms"] == 468
    assert lean["total_attr_src_thms"] == 480
    assert lean["audited_axioms_count"] == 69
    assert len(lean["per_file"]) == 7
    assert lean["mathlib_manifest"]["rev"] == pv.EXPECTED_MATHLIB_REV
    assert lean["mathlib_manifest"]["inputRev"] == "v4.36.0"


def test_full_runner_json_roundtrip() -> None:
    summary = pv.run_all_pm_scheme_verifications()
    assert summary["passed"] is True
    assert summary["max_abs_error"] == "0"
    assert len(summary["sections"]) == 5
    decoded = json.loads(json.dumps(summary))
    assert decoded["passed"] is True
    assert decoded["max_abs_error"] == "0"
