"""Standalone CLI for `economic-networks` (`python -m economic_networks {self-check,inspect,boundary}`)."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import sys
from typing import Any

from . import __version__
from .certificates import (
    certify_ballot_plurality_with_vk,
    certify_clearing_with_vk,
    certify_crn_cutset_with_vk,
    certify_governance_obstruction_with_vk,
    certify_held_out_oversight_with_vk,
    certify_shapley_interval_with_vk,
    verify_econ_receipt_integrity,
)
from .council_sheaf import (
    SIGNAL_ABSTENTION,
    SIGNAL_DISSENT,
    SIGNAL_ENDORSE,
    SIGNAL_UNHEARD_SILENCE,
    SIGNAL_VACANCY,
)
from .distant_field_bridges import certify_discrete_cent_clearing_resumable
from .oversight.matched_oversight import Row
from .shapley_exact import compile_shapley_roster

BOUNDARIES: list[dict[str, Any]] = [
  {
    "boundary_id": "ECON-B01",
    "title": "Discrete-Cent Eisenberg-Noe Clearing vs. Continuous Fixed Points & 10x Rounding Contagion",
    "statement": "Continuous Eisenberg-Noe clearing fixed points do not automatically survive cent-grid discretization (`cent_floor(x) = floor(100*x)`): rounding truncation can trigger discrete box infeasibility (`INFEASIBLE`) and multi-round rounding contagion cascades even when the underlying real clearing map admits a positive fixed point.",
    "witness_stable_ids": [
      "EconomicNetworks.SelfReference.DiscreteLatticeClearingNetworks"
    ],
    "severity": "sharp_wall"
  },
  {
    "boundary_id": "ECON-B02",
    "title": "Onsager Cutset Suppression Amplification & Zero-Cutset Unboundedness",
    "statement": "Suppressing a reaction or sheaf edge cutset S cannot erase harmonic cycle circulation: housekeeping EPR satisfies `||h_L||_L^4 <= cutsetEnergy * EPR`. When `cutsetEnergy == 0` with nonzero harmonic energy, the amplification lower bound is strictly `None` / `\"unbounded\"` and is never coerced to `0`.",
    "witness_stable_ids": [
      "EconomicNetworks.Hodge.ConductanceWeightedCRNHodge",
      "EconomicNetworks.Emergence.FederationSheafEpistemics"
    ],
    "severity": "sharp_wall"
  },
  {
    "boundary_id": "ECON-B03",
    "title": "4-Way Typed Council Non-Scalarizability & Hall Plurality Capacity",
    "statement": "No convex-fiber real scalar tally over weighted council members separates the 4-way typed governance states (`enact`, `blockDissent`, `deferSilence`, `haltVacancy`, `noQuorum`) on the weight-sorted 6-profile obstruction; strict plurality recovery (`ballot_coalition`) holds iff `gold_max > min_rival_cap` via Hall matching.",
    "witness_stable_ids": [
      "EconomicNetworks.Emergence.FederationSheafEpistemics"
    ],
    "severity": "regime_condition"
  },
  {
    "boundary_id": "ECON-B04",
    "title": "Partial-Observation Harsanyi-Shapley Intervals, Unbounded Widths & Layering Over `verification-kernel`",
    "statement": "Exact conditional Shapley intervals `[midpoint - radius, midpoint + radius]` require finite bounds on every unobserved coalition (any unobserved `width=None` yields `analytical_bound_status=\"unbounded\"`, `holds=False`, `bounded_incomplete`); `economic-networks` layers strictly one-way atop `verification-kernel` (`0` `torch`, `0` peer-domain dependencies, `0` reverse coupling).",
    "witness_stable_ids": [
      "EconomicNetworks.DecisionContracts.BoundedShapleyDesign",
      "EconomicNetworks.DecisionContracts.PairwiseShapleyRoster"
    ],
    "severity": "scope_boundary"
  }
]


def run_self_check() -> dict[str, Any]:
    """Run deterministic self-verification across all 6 Arena #15 certificate families & resumption parity."""
    # 1. Discrete-cent Eisenberg-Noe clearing (exact fixed point + Astra 3-bank subbox witness)
    p_bar = [Fraction(1, 1), Fraction(1, 1)]
    ext = [Fraction(1, 2), Fraction(1, 2)]
    liab = [[Fraction(0, 1), Fraction(1, 2)], [Fraction(1, 2), Fraction(0, 1)]]
    c_clear = certify_clearing_with_vk(p_bar, ext, liab, [0, 0], [100, 100])
    v_clear = verify_econ_receipt_integrity(c_clear)

    p3 = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]
    e3 = [Fraction(1, 100), Fraction(1, 100), Fraction(0, 1)]
    pi3 = [
        [Fraction(0, 1), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 2), Fraction(0, 1), Fraction(1, 2)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
    ]
    c_clear_sub = certify_clearing_with_vk(p3, e3, pi3, [0, 0, 0], [2, 2, 1])
    v_clear_sub = verify_econ_receipt_integrity(c_clear_sub)

    # 2. Exact-rational Onsager CRN Hodge + cutset EPR amplification & 2-triangle hobs0 refusal
    c_crn = certify_crn_cutset_with_vk(3, [(0, 1), (1, 2), (2, 0)], [1, 2, 3], [1, 1, 1], [0])
    v_crn = verify_econ_receipt_integrity(c_crn)
    c_crn_fail = certify_crn_cutset_with_vk(
        5, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)], [1] * 6, [0.001] * 6, [0]
    )
    v_crn_fail = verify_econ_receipt_integrity(c_crn_fail)

    # 3. Harsanyi-Shapley partial-observation interval + resumable query roster
    center = [Fraction(k, 16) for k in range(8)]
    widths = [Fraction(k % 3, 12) for k in range(8)]
    obs = {1: center[1] + widths[1], 6: center[6]}
    measured = list(center)
    measured[1] = obs[1]
    c_shap = certify_shapley_interval_with_vk(center, widths, obs, measured, 3)
    v_shap = verify_econ_receipt_integrity(c_shap)

    fresh = compile_shapley_roster(4, 2, [Fraction(1, 2)] * 16)
    ckpt = compile_shapley_roster(4, 2, [Fraction(1, 2)] * 16, stop_after_rosters=25)
    resumed = compile_shapley_roster(4, 2, [Fraction(1, 2)] * 16, resume=ckpt)
    resumption_exact = bool(
        fresh["result_sha256"] == resumed["result_sha256"]
        and fresh["optimal_radius"] == Fraction(2, 3)
    )

    # 4. Held-out oversight (finite + disconnected unbounded distinction)
    rows = [Row("t1", "c1", Fraction(1, 1)), Row("t1", "c2", Fraction(2, 1)), Row("t2", "c1", Fraction(3, 1))]
    c_ho = certify_held_out_oversight_with_vk(rows, "t2", "c2", proposed_value=Fraction(4, 1))
    v_ho = verify_econ_receipt_integrity(c_ho)
    c_ho_unb = certify_held_out_oversight_with_vk(rows, "t_iso", "c_iso")
    v_ho_unb = verify_econ_receipt_integrity(c_ho_unb)

    # 5. 4-way council governance non-scalarizability
    scores = {
        SIGNAL_ENDORSE: 1.0,
        SIGNAL_ABSTENTION: 0.0,
        SIGNAL_DISSENT: -1.0,
        SIGNAL_UNHEARD_SILENCE: -0.5,
        SIGNAL_VACANCY: -2.0,
    }
    c_gov = certify_governance_obstruction_with_vk([1.0, 2.0, 3.0, 4.0], scores, quorum=2)
    v_gov = verify_econ_receipt_integrity(c_gov)

    # 6. Hall bipartite plurality matching
    c_bal = certify_ballot_plurality_with_vk({0: ("g", "r"), 1: ("g", "s"), 2: ("r", "s")}, "g")
    v_bal = verify_econ_receipt_integrity(c_bal)

    all_ok = bool(
        v_clear["verified"] and c_clear["holds"]
        and v_clear_sub["verified"] and c_clear_sub["holds"]
        and c_clear_sub["summary"]["fixed_point_witness_cents"] == [1, 1, 1]
        and v_crn["verified"] and c_crn["holds"]
        and v_crn_fail["verified"] and (not c_crn_fail["holds"])
        and c_crn_fail["analytical_bound_status"] == "unavailable_hypothesis_failed"
        and "hobs0" in c_crn_fail["theorem_applicability"]["unsatisfied_hypotheses"]
        and v_shap["verified"] and c_shap["holds"]
        and resumption_exact
        and v_ho["verified"] and c_ho["holds"]
        and v_ho_unb["verified"] and (not c_ho_unb["holds"]) and c_ho_unb["analytical_bound_status"] == "unbounded"
        and v_gov["verified"] and c_gov["holds"]
        and v_bal["verified"] and c_bal["holds"]
    )
    return {
        "package": "economic-networks",
        "version": __version__,
        "all_pass": all_ok,
        "resumption_exact": resumption_exact,
        "checks": {
            "clearing_fp": c_clear["holds"],
            "clearing_subbox_witness": c_clear_sub["holds"] and c_clear_sub["summary"]["fixed_point_witness_cents"] == [1, 1, 1],
            "crn_cutset": c_crn["holds"],
            "crn_hobs0_refused": (not c_crn_fail["holds"]) and "hobs0" in c_crn_fail["theorem_applicability"]["unsatisfied_hypotheses"],
            "shapley_interval": c_shap["holds"],
            "shapley_roster_resumption": resumption_exact,
            "held_out_finite": c_ho["holds"],
            "held_out_unbounded_rejected": (not c_ho_unb["holds"]) and c_ho_unb["certificate_status"] == "bounded_incomplete",
            "governance_nonscalarizable": c_gov["holds"],
            "ballot_plurality": c_bal["holds"],
        },
        "receipt_digests": {
            "clearing": c_clear["receipt_sha256"],
            "crn": c_crn["receipt_sha256"],
            "shapley": c_shap["receipt_sha256"],
            "held_out": c_ho["receipt_sha256"],
            "governance": c_gov["receipt_sha256"],
            "ballot": c_bal["receipt_sha256"],
        },
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="economic-networks", description="Exact economic, Hodge, social-choice & Shapley networks CLI.")
    sub = ap.add_subparsers(dest="cmd")
    sub.add_parser("self-check", help="Run deterministic self-verification over all certificate families.")
    sub.add_parser("inspect", help="Print package version, module surface, and upstream dependency summary.")
    bp = sub.add_parser("boundary", help="Print known mathematical boundaries ECON-B01..ECON-B04.")
    bp.add_argument("boundary_id", nargs="?", default=None)
    args = ap.parse_args(argv)

    cmd = args.cmd or "inspect"
    if cmd == "self-check":
        rep = run_self_check()
        print(json.dumps(rep, indent=2, sort_keys=True))
        return 0 if rep["all_pass"] else 1
    if cmd == "boundary":
        if args.boundary_id:
            matches = [b for b in BOUNDARIES if b["boundary_id"] == args.boundary_id]
            if not matches:
                print(json.dumps({"error": f"Unknown boundary: {args.boundary_id}"}), file=sys.stderr)
                return 2
            print(json.dumps(matches[0], indent=2, ensure_ascii=False))
            return 0
        print(json.dumps(BOUNDARIES, indent=2, ensure_ascii=False))
        return 0

    info = {
        "package": "economic-networks",
        "version": __version__,
        "python_import": "economic_networks",
        "upstream_dependencies": ["numpy>=1.24", "verification-kernel>=0.1.0,<0.2"],
        "modules": [
            "economic_networks.distant_field_bridges",
            "economic_networks.council_sheaf",
            "economic_networks.ballot_coalition",
            "economic_networks._matching",
            "economic_networks.shapley_exact",
            "economic_networks.certificates",
            "economic_networks.cli",
            "economic_networks.oversight.contrast_centers",
            "economic_networks.oversight.matched_oversight",
            "economic_networks.oversight.held_out_oversight",
            "economic_networks.oversight.relative_measurements",
            "economic_networks.oversight.sequential_mechanism_audit",
        ],
        "boundary_ids": [b["boundary_id"] for b in BOUNDARIES],
    }
    print(json.dumps(info, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
