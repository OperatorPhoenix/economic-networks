"""Pass-4 Track B (`B3`) regression tests for `economic-networks` `v0.1.5` conditional Semantic C14 v3 provenance.

Exercises:
  - All 5 premise provenance classes (`verified`, `inherited`, `assumed`, `unresolved`, `refuted`),
  - Mandatory `assumption_tag` + `assumption_description` on every `"assumed"` premise,
  - Direct `P05-DEF-07` regression: `_make_theorem_applicability` + `_validate_theorem_applicability_struct`
    with `provenance_class="assumed", satisfied=True` succeeds cleanly under `certificate_status="conditional"`
    and refuses fail-closed under `certificate_status="exact"`,
  - Native `certify_crn_cutset_with_vk(..., assumed_premises=...)` and `certify_conditional_bundle_with_vk(...)`,
  - Multi-receipt composition via `compose_econ_receipts` (`exact + exact -> exact`,
    `exact + conditional -> conditional`, `conditional + bounded_incomplete -> bounded_incomplete`,
    `conditional + refuted -> bounded_incomplete & holds=False`),
  - Adversarial tampering: promoting `"assumed" -> "verified"`, forging `"exact"` over `"assumed"`,
    dropping an assumption during composition, claiming `holds=True` on `"unresolved"`/`"refuted"`,
    and case-folded/nested `algebraic_identity` summary overclaims (`VAR_TOTAL`, nested `var_total`).

Zero bare `assert`s; Python 3.10+ `-I -B -O -X utf8`-safe.
"""
from __future__ import annotations

import copy
from fractions import Fraction
import json
import unittest

import economic_networks as ec
from economic_networks import certificates as ecc


class TestEconomicNetworksPass4B3ConditionalC14(unittest.TestCase):
    def test_p05_def07_assumed_premise_struct_roundtrip_and_exact_refusal(self) -> None:
        ta = ecc._make_theorem_applicability(
            ecc.THM_CRN_CUTSET_AMP,
            [
                {
                    "lean_binder": "hL",
                    "statement": "forall e, 0 < L e",
                    "executable_check": "all(L > 0)",
                    "satisfied": True,
                    "provenance_class": "verified",
                    "evidence_ref": "test:hL",
                },
                {
                    "lean_binder": "hobs0",
                    "statement": "zero observed harmonic residual outside cutset",
                    "executable_check": "external_telemetry_assumption",
                    "satisfied": True,
                    "provenance_class": "assumed",
                    "assumption_tag": "ASSUMP-CRN-HOBS0",
                    "assumption_description": "Zero outside-cutset residual assumed from external sensor audit",
                    "evidence_ref": "test:assumed_hobs0",
                },
            ],
        )
        self.assertEqual(ta["applicability_status"], "conditionally_applicable")
        self.assertTrue(ta["all_hypotheses_satisfied"])
        self.assertFalse(ta["all_hypotheses_verified"])
        self.assertEqual(ta["assumed_hypotheses"], ["hobs0"])
        self.assertEqual(len(ta["assumptions_ledger"]), 1)

        # Valid under certificate_status="conditional"
        res = ecc._validate_theorem_applicability_struct(
            ta, holds=True, expected_fqn=ecc.THM_CRN_CUTSET_AMP, certificate_status="conditional"
        )
        self.assertEqual(res["applicability_status"], "conditionally_applicable")
        self.assertEqual(res["assumed_hypotheses"], ["hobs0"])

        # MUST refuse certificate_status="exact" when any premise is assumed!
        with self.assertRaises(ec.EconRefusal):
            ecc._validate_theorem_applicability_struct(
                ta, holds=True, expected_fqn=ecc.THM_CRN_CUTSET_AMP, certificate_status="exact"
            )

    def test_missing_assumption_metadata_and_inconsistent_provenance_refused(self) -> None:
        # Missing assumption_tag or assumption_description -> EconRefusal
        for bad_meta in (
            {"assumption_description": "desc only"},
            {"assumption_tag": "TAG-ONLY"},
            {"assumption_tag": "  ", "assumption_description": "desc"},
            {"assumption_tag": "TAG", "assumption_description": ""},
        ):
            with self.assertRaises(ec.EconRefusal):
                ecc._make_theorem_applicability(
                    ecc.THM_CRN_CUTSET_AMP,
                    [
                        {
                            "lean_binder": "hobs0",
                            "statement": "s",
                            "executable_check": "c",
                            "satisfied": True,
                            "provenance_class": "assumed",
                            **bad_meta,
                        }
                    ],
                )

        # Inconsistent provenance_class vs satisfied -> EconRefusal
        for prov, sat in (("assumed", False), ("verified", False), ("inherited", False), ("unresolved", True), ("refuted", True)):
            extra = {"assumption_tag": "T", "assumption_description": "D"} if prov == "assumed" else {}
            with self.assertRaises(ec.EconRefusal):
                ecc._make_theorem_applicability(
                    ecc.THM_CRN_CUTSET_AMP,
                    [
                        {
                            "lean_binder": "h0",
                            "statement": "s",
                            "executable_check": "c",
                            "satisfied": sat,
                            "provenance_class": prov,
                            **extra,
                        }
                    ],
                )

    def test_crn_conditional_receipt_json_reload_and_tamper_attacks(self) -> None:
        r_cond = ec.certify_crn_cutset_with_vk(
            3,
            [(0, 1), (1, 2), (2, 0)],
            [1, 2, 4],
            [1, 2, 4],
            [2],
            assumed_premises={
                "hobs0": {
                    "assumption_tag": "ASSUMP-CRN-EXT-HOBS0",
                    "assumption_description": "Outside-cutset zero residual declared as external assumption",
                }
            },
        )
        self.assertTrue(r_cond["holds"])
        self.assertEqual(r_cond["certificate_status"], "conditional")
        self.assertEqual(r_cond["theorem_applicability"]["applicability_status"], "conditionally_applicable")
        self.assertEqual(r_cond["theorem_applicability"]["assumed_hypotheses"], ["hobs0"])

        # JSON round-trip reload must verify cleanly
        reloaded = json.loads(json.dumps(r_cond))
        vinfo = ec.verify_econ_receipt_integrity(reloaded)
        self.assertTrue(vinfo["verified"])
        self.assertEqual(vinfo["certificate_status"], "conditional")
        self.assertEqual(vinfo["assumed_hypotheses"], ["hobs0"])

        # Tamper attack 1: promote certificate_status="conditional" -> "exact" (even recomputing hashes!)
        bad = copy.deepcopy(r_cond)
        bad["certificate_status"] = "exact"
        bad["receipt"]["certificate_status"] = "exact"
        proj = ecc._canonical_sha256({
            "proposition_id": bad["proposition_id"],
            "proposition_statement": bad["proposition_statement"],
            "holds": bad["holds"],
            "certificate_status": "exact",
            "analytical_bound_status": bad["analytical_bound_status"],
            "truncation_reasons": bad["truncation_reasons"],
            "scope_bounds": bad["scope_bounds"],
            "enclosure": bad["enclosure"],
            "summary": bad["summary"],
            "theorem_applicability": bad["theorem_applicability"],
            "vk_verdict_sha256": bad["vk_verdict"]["verdict_sha256"],
        })
        bad["decision_projection_sha256"] = proj
        bad["receipt"]["decision_projection_sha256"] = proj
        basis = {k: v for k, v in bad["receipt"].items() if k != "receipt_sha256"}
        rsha = ecc._canonical_sha256(basis)
        bad["receipt_sha256"] = rsha
        bad["receipt"]["receipt_sha256"] = rsha
        with self.assertRaises(ec.EconRefusal):
            ec.verify_econ_receipt_integrity(bad)

        # Cannot declare hobs0 assumed when observed measurement refutes it (cutset=[])
        with self.assertRaises(ec.EconRefusal):
            ec.certify_crn_cutset_with_vk(
                3,
                [(0, 1), (1, 2), (2, 0)],
                [1, 1, 1],
                [1, 1, 1],
                [],
                assumed_premises={
                    "hobs0": {
                        "assumption_tag": "BAD-OVERRIDE",
                        "assumption_description": "Attempting to assume refuted hobs0",
                    }
                },
            )

    def test_all_five_provenance_states_and_multi_receipt_composition(self) -> None:
        r_exact = ec.certify_crn_cutset_with_vk(3, [(0, 1), (1, 2), (2, 0)], [1, 1, 1], [1, 1, 1], [0])
        r_cond = ec.certify_conditional_bundle_with_vk(
            proposition_id="ECON-PROP-COND-DEMO",
            proposition_statement="Conditional clearing stability under inherited monotonicity and assumed solvency buffer.",
            theorem_fqn=ecc.THM_CLEARING_OBLIGATION_CAP,
            hypotheses=[
                {
                    "lean_binder": "hmono",
                    "statement": "Clearing operator is monotone on cent lattice",
                    "executable_check": "inherited_from_upstream_galois_receipt",
                    "satisfied": True,
                    "provenance_class": "inherited",
                    "evidence_ref": "upstream:galois",
                },
                {
                    "lean_binder": "hcap",
                    "statement": "Obligation cap holds externally",
                    "executable_check": "assumed_external_buffer",
                    "satisfied": True,
                    "provenance_class": "assumed",
                    "assumption_tag": "ASSUMP-OBCAP-01",
                    "assumption_description": "External credit facility guarantees pBar <= hi_cents",
                },
            ],
            emitted={"margin_cents": 5},
            predicates=[("positive solvency margin", "margin_cents", ">=", 1)],
            scope_bounds={"n_banks": 2},
            summary={"margin_cents": "5"},
        )
        self.assertEqual(r_cond["certificate_status"], "conditional")
        self.assertTrue(r_cond["holds"])
        ec.verify_econ_receipt_integrity(r_cond)

        # Unresolved premise -> bounded_incomplete & holds=False
        r_unres = ec.certify_conditional_bundle_with_vk(
            proposition_id="ECON-PROP-UNRES-DEMO",
            proposition_statement="Unresolved external liquidity bound blocks exact certification.",
            theorem_fqn=ecc.THM_CLEARING_DICHOTOMY,
            hypotheses=[
                {
                    "lean_binder": "hliq",
                    "statement": "External liquidity feed verified",
                    "executable_check": "pending_oracle",
                    "satisfied": False,
                    "provenance_class": "unresolved",
                }
            ],
            emitted={"available": 0},
            predicates=[("liquidity verified", "available", "==", 1)],
            scope_bounds={"n_banks": 2},
            summary={"available": False},
        )
        self.assertEqual(r_unres["certificate_status"], "bounded_incomplete")
        self.assertFalse(r_unres["holds"])
        self.assertEqual(r_unres["theorem_applicability"]["applicability_status"], "unresolved")
        ec.verify_econ_receipt_integrity(r_unres)

        # Refuted premise -> bounded_incomplete & holds=False
        r_ref = ec.certify_crn_cutset_with_vk(3, [(0, 1), (1, 2), (2, 0)], [1, 1, 1], [1, 1, 1], [])
        self.assertEqual(r_ref["certificate_status"], "bounded_incomplete")
        self.assertFalse(r_ref["holds"])
        self.assertEqual(r_ref["theorem_applicability"]["applicability_status"], "refuted")
        ec.verify_econ_receipt_integrity(r_ref)

        # Composition 1: exact + exact -> exact
        c_ex = ec.compose_econ_receipts(
            [r_exact, r_exact],
            proposition_id="ECON-COMP-EXACT",
            proposition_statement="Joint exact composition of two verified CRN cutset certificates.",
        )
        self.assertEqual(c_ex["certificate_status"], "exact")
        self.assertTrue(c_ex["holds"])
        ec.verify_econ_receipt_integrity(c_ex)

        # Composition 2: exact + conditional -> conditional (assumptions preserved, zero promotion!)
        c_cond = ec.compose_econ_receipts(
            [r_exact, r_cond],
            proposition_id="ECON-COMP-COND",
            proposition_statement="Joint composition preserving conditional assumption provenance without promotion.",
        )
        self.assertEqual(c_cond["certificate_status"], "conditional")
        self.assertEqual(c_cond["applicability_status"], "conditionally_applicable")
        self.assertTrue(c_cond["holds"])
        self.assertEqual(c_cond["theorem_applicability"]["assumed_hypotheses"], ["c1.hcap"])
        ec.verify_econ_receipt_integrity(c_cond)

        # Composition 3: conditional + refuted -> bounded_incomplete & holds=False
        c_ref = ec.compose_econ_receipts(
            [r_cond, r_ref],
            proposition_id="ECON-COMP-REF",
            proposition_statement="Joint composition downgrades to bounded_incomplete when any component is refuted.",
        )
        self.assertEqual(c_ref["certificate_status"], "bounded_incomplete")
        self.assertFalse(c_ref["holds"])
        ec.verify_econ_receipt_integrity(c_ref)

        # Adversarial composition tamper: promote c1.hcap from assumed -> verified and forge exact!
        tampered = copy.deepcopy(c_cond)
        for h in tampered["theorem_applicability"]["hypotheses"]:
            if h["lean_binder"] == "c1.hcap":
                h["provenance_class"] = "verified"
                h.pop("assumption_tag", None)
                h.pop("assumption_description", None)
        tampered["theorem_applicability"]["assumed_hypotheses"] = []
        tampered["theorem_applicability"]["assumptions_ledger"] = []
        tampered["theorem_applicability"]["provenance_counts"]["assumed"] = 0
        tampered["theorem_applicability"]["provenance_counts"]["verified"] += 1
        tampered["theorem_applicability"]["applicability_status"] = "unconditionally_applicable"
        tampered["theorem_applicability"]["all_hypotheses_verified"] = True
        tampered["certificate_status"] = "exact"
        tampered["applicability_status"] = "unconditionally_applicable"
        tampered["component_assumptions_ledger"] = []
        proj = ecc._canonical_sha256({
            "proposition_id": tampered["proposition_id"],
            "proposition_statement": tampered["proposition_statement"],
            "theorem_fqn": tampered["theorem_fqn"],
            "holds": tampered["holds"],
            "certificate_status": tampered["certificate_status"],
            "applicability_status": tampered["applicability_status"],
            "truncation_reasons": tampered["truncation_reasons"],
            "component_receipt_sha256s": tampered["component_receipt_sha256s"],
            "component_assumptions_ledger": tampered["component_assumptions_ledger"],
            "theorem_applicability": tampered["theorem_applicability"],
        })
        tampered["decision_projection_sha256"] = proj
        basis = {k: v for k, v in tampered.items() if k not in ("receipt_sha256", "components")}
        tampered["receipt_sha256"] = ecc._canonical_sha256(basis)
        with self.assertRaises(ec.EconRefusal):
            ec.verify_econ_receipt_integrity(tampered)

        # B3-DEF-02: erase component_assumptions_ledger on composed receipt (re-signed) -> MUST refuse!
        t_ledger = copy.deepcopy(c_cond)
        t_ledger["component_assumptions_ledger"] = []
        proj_l = ecc._canonical_sha256({
            "proposition_id": t_ledger["proposition_id"],
            "proposition_statement": t_ledger["proposition_statement"],
            "theorem_fqn": t_ledger["theorem_fqn"],
            "holds": t_ledger["holds"],
            "certificate_status": t_ledger["certificate_status"],
            "applicability_status": t_ledger["applicability_status"],
            "truncation_reasons": t_ledger["truncation_reasons"],
            "component_receipt_sha256s": t_ledger["component_receipt_sha256s"],
            "component_assumptions_ledger": t_ledger["component_assumptions_ledger"],
            "theorem_applicability": t_ledger["theorem_applicability"],
        })
        t_ledger["decision_projection_sha256"] = proj_l
        t_ledger["receipt_sha256"] = ecc._canonical_sha256(
            {k: v for k, v in t_ledger.items() if k not in ("receipt_sha256", "components")}
        )
        with self.assertRaises(ec.EconRefusal):
            ec.verify_econ_receipt_integrity(t_ledger)

        # B3-DEF-03: bare receipt dict with forged decision_projection_sha256 = "0"*64 (re-signed) -> MUST refuse!
        bare = copy.deepcopy(r_exact["receipt"])
        bare["decision_projection_sha256"] = "0" * 64
        bare["receipt_sha256"] = ecc._canonical_sha256({k: v for k, v in bare.items() if k != "receipt_sha256"})
        with self.assertRaises(ec.EconRefusal):
            ec.verify_econ_receipt_integrity(bare)

        # B3-DEF-01: tamper interpretation_tier on algebraic_identity THM_CRN_CUTSET_AMP + inject var_total -> MUST refuse!
        t_tier = copy.deepcopy(r_exact["receipt"])
        t_tier["theorem_applicability"]["interpretation_tier"] = "structural_invariance_law"
        t_tier["summary"]["var_total"] = "1"
        t_tier["decision_projection_sha256"] = ecc._canonical_sha256({
            "proposition_id": t_tier["proposition_id"],
            "proposition_statement": t_tier["proposition_statement"],
            "holds": t_tier["holds"],
            "certificate_status": t_tier["certificate_status"],
            "analytical_bound_status": t_tier["analytical_bound_status"],
            "truncation_reasons": t_tier["truncation_reasons"],
            "scope_bounds": t_tier["scope_bounds"],
            "enclosure": t_tier["enclosure"],
            "summary": t_tier["summary"],
            "theorem_applicability": t_tier["theorem_applicability"],
            "vk_verdict_sha256": t_tier["vk_verdict_sha256"],
        })
        t_tier["receipt_sha256"] = ecc._canonical_sha256({k: v for k, v in t_tier.items() if k != "receipt_sha256"})
        with self.assertRaises(ec.EconRefusal):
            ec.verify_econ_receipt_integrity(t_tier)

    def test_algebraic_identity_recursive_case_folded_overclaim_refusal(self) -> None:
        with self.assertRaises(ec.EconRefusal):
            ec.certify_conditional_bundle_with_vk(
                proposition_id="ECON-PROP-OVERCLAIM-1",
                proposition_statement="Exact algebraic Hodge identity with forbidden summary key.",
                theorem_fqn=ecc.THM_CRN_CUTSET_AMP,
                hypotheses=[
                    {
                        "lean_binder": "h0",
                        "statement": "exact",
                        "executable_check": "ok",
                        "satisfied": True,
                    }
                ],
                emitted={"err": 0},
                predicates=[("zero err", "err", "==", 0)],
                scope_bounds={"n": 3},
                summary={"nested": {"VAR_TOTAL": "1/2"}},
                interpretation_tier="algebraic_identity",
            )


if __name__ == "__main__":
    unittest.main()
