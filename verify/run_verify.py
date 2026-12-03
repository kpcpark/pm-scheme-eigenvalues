"""Standalone exact verification runner for PMScheme.

Executes all 5 deterministic exact-arithmetic verification sections in
`pm_scheme_verify.py` (using Python 3.10+ standard library and `sympy`;
zero floating-point approximations, `max_abs_error == "0"`), exiting
non-zero if any check fails.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import pm_scheme_verify as pv


def main() -> int:
    summary = pv.run_all_pm_scheme_verifications()
    s1 = summary["sections"]["section1_concrete_schemes_M4_M6_M8_and_sharp_n4"]
    s2 = summary["sections"]["section2_symbolic_L7_L9_L10_L11_I1_I5"]
    s3 = summary["sections"]["section3_c_bound_propagation_and_valency"]
    s4 = summary["sections"]["section4_exact_zonal_tables_n2_12"]
    s5 = summary["sections"]["section5_lean_static_audit"]
    print(
        json.dumps(
            {
                "passed": summary["passed"],
                "max_abs_error": summary["max_abs_error"],
                "runtime_sec": summary["runtime_sec"],
                "section_passed": {k: v["passed"] for k, v in summary["sections"].items()},
                "counts": {
                    "concrete_M4_M6_M8_checks": s1["checks_count"],
                    "symbolic_L7_L9_L10_L11_I1_I5_checks": s2["checks_count"],
                    "c_bound_and_valency_checks": s3["checks_count"],
                    "uniform_valency_boundary_exceptions": s3["boundary_exceptions"],
                    "zonal_table_checks": s4["checks_count"],
                    "exact_zonal_pairs_n2_12": s4["zonal_pairs_verified"],
                    "sharp_witnesses_verified": sorted(s4["sharp_witnesses"].keys()),
                    "standalone_lean_lines": s5["total_lines"],
                    "standalone_lean_bare_src_thms": s5["total_bare_src_thms"],
                    "standalone_lean_attr_src_thms": s5["total_attr_src_thms"],
                    "audited_axioms_count": s5["audited_axioms_count"],
                },
            },
            indent=2,
        )
    )
    if not (summary["passed"] and summary["max_abs_error"] == "0"):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
