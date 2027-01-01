"""Standalone `-I -P -B -O`-safe unit test suite for `economic-networks` (`0` bare `assert`s).

Covers:
  1. Discrete-cent Eisenberg-Noe clearing (exact fixed point, rounding-contagion infeasibility,
     and Resumption Equivalence: interrupted == fresh bit-exact, mutated liabilities & forged checkpoints refused).
  2. Onsager conductance-weighted CRN Hodge & cutset EPR amplification (finite bound + zero-cutset unboundedness).
  3. 4-way council sheaf governance non-scalarizability (Theorem 3.3) & cellular-sheaf cutset suppression.
  4. Hall bipartite plurality matching & minimum gold coalitions (exhaustive 3-seat cross-check).
  5. Exact Harsanyi-Shapley intervals & optimal query-roster compilation (Resumption Equivalence, mutated widths
     refused on resume, unbounded `width=None` -> `holds=False, bounded_incomplete`, never coerced to `0`).
  6. Statistical oversight (`comparison_center`, `matched_fit`, `held_out_range` finite + disconnected unbounded,
     `relative_measurements`, `sequential_mechanism_audit`).
  7. Predicate Relevance, Bound Soundness & fail-closed outer-payload tamper refusals in `verify_econ_receipt_integrity`.
  8. CLI (`self-check`, `inspect`, `boundary`).
"""
from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import json
import unittest

import numpy as np

import economic_networks as econ
from economic_networks.cli import main as cli_main, run_self_check


class TestEconomicNetworks(unittest.TestCase):
    def test_01_clearing_and_resumption_equivalence(self) -> None:
        # 2-bank symmetric clearing: exact fixed point at (100, 100)
        p_bar = [Fraction(1, 1), Fraction(1, 1)]
        ext = [Fraction(1, 2), Fraction(1, 2)]
        liab = [[Fraction(0, 1), Fraction(1, 2)], [Fraction(1, 2), Fraction(0, 1)]]
        cert = econ.certify_clearing_with_vk(p_bar, ext, liab, [0, 0], [100, 100])
        self.assertTrue(cert["holds"])
        self.assertEqual(cert["summary"]["greatest_cents"], [100, 100])
        self.assertTrue(econ.verify_econ_receipt_integrity(cert)["verified"])

        # Multi-step descending cascade testing bit-exact resumption equivalence
        p_bar2 = [Fraction(1, 1), Fraction(1, 1)]
        ext2 = [Fraction(1, 10), Fraction(1, 10)]
        liab2 = [[Fraction(0, 1), Fraction(3, 5)], [Fraction(3, 5), Fraction(0, 1)]]
        fresh = econ.certify_discrete_cent_clearing_resumable(p_bar2, ext2, liab2, [0, 0], [100, 100])
        ckpt1 = econ.certify_discrete_cent_clearing_resumable(p_bar2, ext2, liab2, [0, 0], [100, 100], stop_after_steps=1)
        self.assertEqual(ckpt1["status"], "CHECKPOINT")
        self.assertEqual(ckpt1["certificate_status"], "bounded_incomplete")
        resumed = econ.certify_discrete_cent_clearing_resumable(p_bar2, ext2, liab2, [0, 0], [100, 100], resume=ckpt1)
        self.assertEqual(fresh, resumed)

        # Mutated liability matrix or forged checkpoint MUST be refused fail-closed
        liab2_mut = [[Fraction(0, 1), Fraction(7, 10)], [Fraction(3, 5), Fraction(0, 1)]]
        with self.assertRaises(ValueError):
            econ.certify_discrete_cent_clearing_resumable(p_bar2, ext2, liab2_mut, [0, 0], [100, 100], resume=ckpt1)
        forged_ckpt = copy.deepcopy(ckpt1)
        forged_ckpt["cur_cents"][0] = 99
        with self.assertRaises(ValueError):
            econ.certify_discrete_cent_clearing_resumable(p_bar2, ext2, liab2, [0, 0], [100, 100], resume=forged_ckpt)

        # Negative counterexample: box lower bound infeasible -> holds=False (Predicate Relevance)
        infeas = econ.certify_clearing_with_vk(p_bar2, ext2, liab2, [50, 50], [100, 100])
        self.assertFalse(infeas["holds"])
        self.assertEqual(infeas["summary"]["status"], "INFEASIBLE")
        self.assertTrue(econ.verify_econ_receipt_integrity(infeas)["verified"])

        # 3-bank obligation-cap-violated box [0,2]x[0,2]x[0,1]: greatest subsolution [2,2,1] != FP, witness [1,1,1]
        p3 = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]
        e3 = [Fraction(1, 100), Fraction(1, 100), Fraction(0, 1)]
        pi3 = [
            [Fraction(0, 1), Fraction(1, 2), Fraction(1, 2)],
            [Fraction(1, 2), Fraction(0, 1), Fraction(1, 2)],
            [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        ]
        c_sub = econ.certify_clearing_with_vk(p3, e3, pi3, [0, 0, 0], [2, 2, 1])
        self.assertTrue(c_sub["holds"])
        self.assertEqual(c_sub["certificate_status"], "exact")
        self.assertEqual(c_sub["summary"]["greatest_subsolution_cents"], [2, 2, 1])
        self.assertFalse(c_sub["summary"]["greatest_subsolution_is_fixed_point"])
        self.assertEqual(c_sub["summary"]["fixed_point_witness_cents"], [1, 1, 1])
        self.assertEqual(c_sub["summary"]["fixed_point_status"], "verified_witness_via_finite_subbox_search")
        self.assertTrue(econ.verify_econ_receipt_integrity(c_sub)["verified"])

        c_trunc = econ.certify_clearing_with_vk(p3, e3, pi3, [0, 0, 0], [2, 2, 1], max_exhaustive_box_cells=0)
        self.assertFalse(c_trunc["holds"])
        self.assertEqual(c_trunc["certificate_status"], "bounded_incomplete")
        self.assertEqual(c_trunc["summary"]["fixed_point_status"], "unresolved_greatest_subsolution_not_fixed_point")
        self.assertIsNone(c_trunc["summary"]["fixed_point_witness_cents"])
        self.assertTrue(econ.verify_econ_receipt_integrity(c_trunc)["verified"])

        c_cap_fail = econ.certify_clearing_with_vk(
            p3, e3, pi3, [0, 0, 0], [2, 2, 1], proposition="obligation_capped_fixed_point"
        )
        self.assertFalse(c_cap_fail["holds"])
        self.assertEqual(c_cap_fail["certificate_status"], "bounded_incomplete")
        self.assertEqual(c_cap_fail["analytical_bound_status"], "unavailable_hypothesis_failed")
        self.assertIn("hcap", c_cap_fail["theorem_applicability"]["unsatisfied_hypotheses"])
        self.assertTrue(econ.verify_econ_receipt_integrity(c_cap_fail)["verified"])

        c_gs = econ.certify_clearing_with_vk(
            p3, e3, pi3, [0, 0, 0], [2, 2, 1], proposition="greatest_subsolution_feasibility"
        )
        self.assertTrue(c_gs["holds"])
        self.assertEqual(c_gs["summary"]["greatest_subsolution_cents"], [2, 2, 1])
        self.assertTrue(econ.verify_econ_receipt_integrity(c_gs)["verified"])

    def test_02_onsager_crn_hodge_and_hobs0_enforcement(self) -> None:
        edges = [(0, 1), (1, 2), (2, 0)]
        cert = econ.certify_crn_cutset_with_vk(3, edges, [1, 2, 3], [1, 1, 1], [0])
        self.assertTrue(cert["holds"])
        self.assertEqual(cert["certificate_status"], "exact")
        self.assertEqual(cert["summary"]["pythagorean_err"], "0/1")
        self.assertEqual(cert["summary"]["outside_cutset_residual_energy"], "0/1")
        self.assertTrue(cert["summary"]["hobs0_satisfied"])
        self.assertTrue(econ.verify_econ_receipt_integrity(cert)["verified"])

        # Empty cutset on cycle: hobs0 fails -> amplification_lower_bound is None (never 0!)
        cert_empty = econ.certify_crn_cutset_with_vk(3, edges, [1, 2, 3], [1, 1, 1], [])
        self.assertFalse(cert_empty["holds"])
        self.assertEqual(cert_empty["certificate_status"], "bounded_incomplete")
        self.assertEqual(cert_empty["analytical_bound_status"], "unavailable_hypothesis_failed")
        self.assertIsNone(cert_empty["summary"]["amplification_lower_bound"])
        self.assertIn("hobs0", cert_empty["theorem_applicability"]["unsatisfied_hypotheses"])
        self.assertTrue(econ.verify_econ_receipt_integrity(cert_empty)["verified"])

        # 2-triangle graph with cutset=[0]: hobs0 fails at BOTH omega=0.001 AND omega=0.0001
        edges_2t = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]
        for om in (0.001, 0.0001):
            c2t = econ.certify_crn_cutset_with_vk(5, edges_2t, [1] * 6, [om] * 6, [0])
            self.assertFalse(c2t["holds"])
            self.assertEqual(c2t["certificate_status"], "bounded_incomplete")
            self.assertEqual(c2t["analytical_bound_status"], "unavailable_hypothesis_failed")
            self.assertIsNone(c2t["summary"]["amplification_lower_bound"])
            self.assertFalse(c2t["theorem_applicability"]["all_hypotheses_satisfied"])
            self.assertIn("hobs0", c2t["theorem_applicability"]["unsatisfied_hypotheses"])
            self.assertTrue(econ.verify_econ_receipt_integrity(c2t)["verified"])

    def test_03_council_sheaf_governance_and_cutset_suppression(self) -> None:
        scores = {
            econ.SIGNAL_ENDORSE: 1.0,
            econ.SIGNAL_ABSTENTION: 0.0,
            econ.SIGNAL_DISSENT: -1.0,
            econ.SIGNAL_UNHEARD_SILENCE: -0.5,
            econ.SIGNAL_VACANCY: -2.0,
        }
        cert = econ.certify_governance_obstruction_with_vk([1.0, 2.0, 3.0, 4.0], scores, quorum=2)
        self.assertTrue(cert["holds"])
        self.assertTrue(econ.verify_econ_receipt_integrity(cert)["verified"])

        # Quorum=1 violates hq2 (2 <= q) -> bounded_incomplete, holds=False
        cert_q1 = econ.certify_governance_obstruction_with_vk([1, 2, 3, 4], scores, quorum=1)
        self.assertFalse(cert_q1["holds"])
        self.assertEqual(cert_q1["certificate_status"], "bounded_incomplete")
        self.assertIn("hq2", cert_q1["theorem_applicability"]["unsatisfied_hypotheses"])
        self.assertTrue(econ.verify_econ_receipt_integrity(cert_q1)["verified"])

        d0 = econ.build_sheaf_coboundary(
            3, [(0, 1), (1, 2), (2, 0)], [1, 1, 1], [1, 1, 1],
            [np.array([[1.0]])] * 3, [np.array([[1.0]])] * 3,
        )
        sup = econ.certify_cutset_suppression(d0, np.array([1.0, 1.0, 1.0]), [0])
        self.assertGreaterEqual(sup["full_hidden_residual_sq"] + 1e-12, sup["amplification_lower_bound"])

    def test_04_ballot_coalition_plurality(self) -> None:
        self.assertTrue(econ.ballot_coalition.check())
        win_cert = econ.certify_ballot_plurality_with_vk({0: ("g", "r"), 1: ("g", "s"), 2: ("r", "s")}, "g")
        self.assertTrue(win_cert["holds"])
        self.assertTrue(econ.verify_econ_receipt_integrity(win_cert)["verified"])

        lose_cert = econ.certify_ballot_plurality_with_vk({0: ("r",), 1: ("r",), 2: ("g", "r")}, "g")
        self.assertFalse(lose_cert["holds"])
        self.assertTrue(econ.verify_econ_receipt_integrity(lose_cert)["verified"])

    def test_05_shapley_interval_bound_soundness_and_resumption(self) -> None:
        center = [Fraction(k, 16) for k in range(8)]
        widths = [Fraction(k % 3, 12) for k in range(8)]
        obs = {1: center[1] + widths[1], 6: center[6]}
        game_in = list(center)
        game_in[1] = obs[1]
        c_in = econ.certify_shapley_interval_with_vk(center, widths, obs, game_in, 3)
        self.assertTrue(c_in["holds"])
        self.assertTrue(econ.verify_econ_receipt_integrity(c_in)["verified"])

        # Negative counterexample: game outside fiber (hf_inBox violated) -> holds=False
        game_out = list(game_in)
        game_out[2] = Fraction(5, 1)
        c_out = econ.certify_shapley_interval_with_vk(center, widths, obs, game_out, 3)
        self.assertFalse(c_out["holds"])
        self.assertEqual(c_out["certificate_status"], "bounded_incomplete")
        self.assertIn("hf_inBox", c_out["theorem_applicability"]["unsatisfied_hypotheses"])
        self.assertTrue(econ.verify_econ_receipt_integrity(c_out)["verified"])

        # Negative counterexample: observed-query mismatch (hD violated) -> holds=False
        game_bad_obs = list(game_in)
        game_bad_obs[1] = obs[1] + Fraction(1, 100)
        c_bad_obs = econ.certify_shapley_interval_with_vk(center, widths, obs, game_bad_obs, 3)
        self.assertFalse(c_bad_obs["holds"])
        self.assertEqual(c_bad_obs["certificate_status"], "bounded_incomplete")
        self.assertIn("hD", c_bad_obs["theorem_applicability"]["unsatisfied_hypotheses"])
        self.assertTrue(econ.verify_econ_receipt_integrity(c_bad_obs)["verified"])

        # Unbounded free coalition width (`None`): MUST emit holds=False, bounded_incomplete, lower=upper=None
        widths_unb = list(widths)
        widths_unb[2] = None
        c_unb = econ.certify_shapley_interval_with_vk(center, widths_unb, obs, game_in, 3)
        self.assertFalse(c_unb["holds"])
        self.assertEqual(c_unb["certificate_status"], "bounded_incomplete")
        self.assertEqual(c_unb["analytical_bound_status"], "unbounded")
        self.assertIsNone(c_unb["summary"]["lower"])
        self.assertIsNone(c_unb["summary"]["upper"])
        self.assertTrue(econ.verify_econ_receipt_integrity(c_unb)["verified"])

        # Optimal 2-row roster on 4 players: multi-step Resumption Equivalence + mutated-width refusal
        w4 = [Fraction(1, 2)] * 16
        fresh = econ.compile_shapley_roster(4, 2, w4)
        self.assertEqual(fresh["optimal_radius"], Fraction(2, 3))
        ckpt1 = econ.compile_shapley_roster(4, 2, w4, stop_after_rosters=30)
        self.assertEqual(ckpt1["status"], "CHECKPOINT")
        ckpt2 = econ.compile_shapley_roster(4, 2, w4, resume=ckpt1, stop_after_rosters=40)
        self.assertEqual(ckpt2["status"], "CHECKPOINT")
        resumed = econ.compile_shapley_roster(4, 2, w4, resume=ckpt2)
        self.assertEqual(fresh["result_sha256"], resumed["result_sha256"])
        self.assertEqual(fresh["optimal_rosters"], resumed["optimal_rosters"])

        # Mutated coalition width on resume -> ValueError
        w4_mut = list(w4)
        w4_mut[5] = Fraction(1, 4)
        with self.assertRaises(ValueError):
            econ.compile_shapley_roster(4, 2, w4_mut, resume=ckpt1)

        # Forged incumbent roster inside checkpoint -> ValueError
        forged = copy.deepcopy(ckpt1)
        forged["best_radius"] = "0/1"
        with self.assertRaises(ValueError):
            econ.compile_shapley_roster(4, 2, w4, resume=forged)

    def test_06_statistical_oversight_and_unbounded_held_out(self) -> None:
        rad, scores = econ.comparison_center([[0, 1, 2], [0, 3, 2]], [(0, 1), (1, 0), (1, 2), (2, 1)])
        self.assertEqual(rad, Fraction(1, 1))
        self.assertEqual(len(scores), 3)

        rows = [
            econ.Row("t1", "c1", Fraction(1, 1)),
            econ.Row("t1", "c2", Fraction(2, 1)),
            econ.Row("t2", "c1", Fraction(3, 1)),
        ]
        fit = econ.matched_fit(rows)
        self.assertEqual(fit.radius, Fraction(0, 1))
        c_fin = econ.certify_held_out_oversight_with_vk(rows, "t2", "c2", proposed_value=Fraction(4, 1))
        self.assertTrue(c_fin["holds"])
        self.assertTrue(econ.verify_econ_receipt_integrity(c_fin)["verified"])

        # Disconnected task/cue -> unbounded (`None`, `holds=False`, `bounded_incomplete`)
        c_unb = econ.certify_held_out_oversight_with_vk(rows, "t_other", "c_other")
        self.assertFalse(c_unb["holds"])
        self.assertEqual(c_unb["analytical_bound_status"], "unbounded")
        self.assertEqual(c_unb["certificate_status"], "bounded_incomplete")
        self.assertTrue(econ.verify_econ_receipt_integrity(c_unb)["verified"])

        # Relative measurements (unbounded when fault disconnects a and b)
        self.assertIsNone(econ.worst_case_radius(2, [(0, 1, 1)], [{0}], 0, 1))
        self.assertEqual(econ.worst_case_radius(2, [(0, 1, 1), (0, 1, 1), (0, 1, 1)], [{0}, {1}, {2}], 0, 1), Fraction(1, 1))

        # Sequential adaptive audit
        opt = econ.best_audit(
            actions=("a",),
            observations=("o0", "o1"),
            mechanisms=("m0", "m1"),
            channel=lambda h, s, a: (Fraction(3, 4), Fraction(1, 4)) if h == "m0" else (Fraction(1, 4), Fraction(3, 4)),
            successor=lambda s, a, o: s,
            start=0,
            depth=1,
            weights=(Fraction(1, 1), Fraction(-1, 1)),
        )
        self.assertEqual(opt.value, Fraction(1, 2))

    def test_07_receipt_tamper_and_bound_soundness_refusals(self) -> None:
        center = [Fraction(k, 16) for k in range(8)]
        widths = [Fraction(k % 3, 12) for k in range(8)]
        obs = {1: center[1] + widths[1], 6: center[6]}
        game_in = list(center)
        game_in[1] = obs[1]
        bundle = econ.certify_shapley_interval_with_vk(center, widths, obs, game_in, 3)

        # 1. Outer summary tamper
        t1 = copy.deepcopy(bundle)
        t1["summary"]["lower"] = "99/1"
        with self.assertRaises(econ.EconRefusal):
            econ.verify_econ_receipt_integrity(t1)

        # 2. Outer enclosure tamper
        t2 = copy.deepcopy(bundle)
        t2["enclosure"]["upper"] = "0/1"
        with self.assertRaises(econ.EconRefusal):
            econ.verify_econ_receipt_integrity(t2)

        # 3. Receipt digest flip
        t3 = copy.deepcopy(bundle)
        h = t3["receipt"]["receipt_sha256"]
        t3["receipt"]["receipt_sha256"] = ("0" if h[0] != "0" else "1") + h[1:]
        with self.assertRaises(econ.EconRefusal):
            econ.verify_econ_receipt_integrity(t3)

        # 4. Inflating unbounded receipt to exact with recomputed hash MUST fail closed
        widths_unb = list(widths)
        widths_unb[2] = None
        unb = econ.certify_shapley_interval_with_vk(center, widths_unb, obs, game_in, 3)
        t4 = copy.deepcopy(unb["receipt"])
        t4["certificate_status"] = "exact"
        t4["truncation_reasons"] = []
        basis = {k: v for k, v in t4.items() if k != "receipt_sha256"}
        t4["receipt_sha256"] = hashlib.sha256(json.dumps(basis, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
        with self.assertRaises(econ.EconRefusal):
            econ.verify_econ_receipt_integrity(t4)

        # 5. Embedded vk_verdict tamper
        t5 = copy.deepcopy(bundle)
        t5["vk_verdict"]["holds"] = False
        with self.assertRaises(econ.EconRefusal):
            econ.verify_econ_receipt_integrity(t5)

        # 6. C14 theorem_applicability tamper: holds=True with all_hypotheses_satisfied=False (rehashed!) MUST fail closed
        t6 = copy.deepcopy(bundle["receipt"])
        t6["theorem_applicability"]["all_hypotheses_satisfied"] = False
        t6["theorem_applicability"]["unsatisfied_hypotheses"] = ["hf_inBox"]
        t6["theorem_applicability"]["hypotheses"][1]["satisfied"] = False
        basis6 = {k: v for k, v in t6.items() if k != "receipt_sha256"}
        t6["receipt_sha256"] = hashlib.sha256(json.dumps(basis6, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
        with self.assertRaises(econ.EconRefusal):
            econ.verify_econ_receipt_integrity(t6)

        # 7. C14 empty hypotheses list MUST fail closed
        t7 = copy.deepcopy(bundle)
        t7["receipt"]["theorem_applicability"]["hypotheses"] = []
        with self.assertRaises(econ.EconRefusal):
            econ.verify_econ_receipt_integrity(t7)

        # 8. C14 bogus theorem_fqn drift MUST fail closed
        t8 = copy.deepcopy(bundle)
        t8["receipt"]["theorem_applicability"]["theorem_fqn"] = "EconomicNetworks.Fake.bogus_thm"
        with self.assertRaises(econ.EconRefusal):
            econ.verify_econ_receipt_integrity(t8)

    def test_08_cli_commands(self) -> None:
        self.assertTrue(run_self_check()["all_pass"])
        self.assertEqual(cli_main(["self-check"]), 0)
        self.assertEqual(cli_main(["inspect"]), 0)
        self.assertEqual(cli_main(["boundary"]), 0)
        self.assertEqual(cli_main(["boundary", "ECON-B01"]), 0)


if __name__ == "__main__":
    unittest.main()
