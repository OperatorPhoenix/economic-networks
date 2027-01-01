"""Tests for economic-networks v0.1.1: 0 lstsq (exact Gauss-Jordan), Semantic C14 v3, exact dyadic floats, B4."""
from __future__ import annotations

from fractions import Fraction
import unittest

import numpy as np

import economic_networks as en
from economic_networks.council_sheaf import (
    certify_cutset_suppression,
    certify_sheaf_hodge,
    check_weighted_scalar_obstruction,
)
from economic_networks.distant_field_bridges import certify_conductance_crn_hodge, certify_crn_cutset_suppression
from economic_networks.certificates import (
    certify_crn_cutset_with_vk,
    verify_econ_receipt_integrity,
)


class TestEconomicNetworksV011Hardening(unittest.TestCase):
    def test_version_is_0_1_1(self) -> None:
        self.assertEqual(en.__version__, "0.1.6")

    def test_exact_gauss_jordan_hodge_crn_cancellation_overflow_underflow(self) -> None:
        # Triangle graph incidence matrix (3 edges, 3 vertices)
        d0 = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])
        # Scale down to 2^-600 (subnormal underflow attack B4-10)
        eps = Fraction(1, 2 ** 600)
        cert_u = certify_sheaf_hodge(d0, [eps, eps, eps])
        self.assertEqual(cert_u.harmonic_energy_exact, 3 * eps * eps)
        self.assertEqual(cert_u.pythagorean_err_exact, Fraction(0))

        # Catastrophic cancellation attack B4-11: [2^54, 1, -2^54] -> exact harmonic energy = 1/3!
        big = float(2 ** 54)
        cert_c = certify_sheaf_hodge(d0, np.array([big, 1.0, -big]))
        self.assertEqual(cert_c.harmonic_energy_exact, Fraction(1, 3))
        self.assertAlmostEqual(cert_c.harmonic_energy, 1.0 / 3.0, places=15)
        self.assertEqual(cert_c.pythagorean_err, 0.0)
        self.assertEqual(cert_c.adjoint_residual, 0.0)

        # Overflow attack B4-10: 1e200 -> finite, zero pythagorean error, no nan/inf
        cert_o = certify_sheaf_hodge(d0, np.array([1e200, 1e200, 1e200]))
        self.assertEqual(cert_o.pythagorean_err_exact, Fraction(0))
        self.assertFalse(np.isnan(cert_o.harmonic_energy))

        # Exact coboundary & zero omega -> amplification_ratio is None (never 0.0 or 1.6e32!)
        supp_zero = certify_cutset_suppression(d0, [0, 0, 0], [2])
        self.assertIsNone(supp_zero["amplification_ratio"])
        self.assertIsNone(supp_zero["amplification_lower_bound"])
        cob = (d0 @ np.array([2.0, 1.0, 0.0])).tolist()
        supp_cob = certify_cutset_suppression(d0, cob, [2])
        self.assertEqual(supp_cob["harmonic_energy_exact"], "0")
        self.assertIsNone(supp_cob["amplification_ratio"])

        # Sub-1e-12 weight scalar obstruction attack B4-07 (2^-50 weights must NOT false-collide)
        obs = check_weighted_scalar_obstruction(
            [2.0 ** -50, 2.0 ** -50, 2.0 ** -50],
            {"endorse": 1.0, "abstention": 0.0, "dissent": -1.0, "unheardSilence": -2.0, "vacancy": -3.0},
            quorum=2,
        )
        self.assertNotEqual(obs["reason"], "collision:P_abstain==P_q_enact")

        crn = certify_conductance_crn_hodge(3, [(0, 1), (1, 2), (2, 0)], [1.0, 2.0, 3.0], [2.0 ** -44] * 3)
        self.assertEqual(crn["exact_pythagorean_err"], "0")
        self.assertEqual(crn["exact_kcl_residual_sq"], "0")

    def test_semantic_c14_v3_fields_present_and_verified(self) -> None:
        r = certify_crn_cutset_with_vk(
            3, [(0, 1), (1, 2), (2, 0)], [1, 2, 3], [1, 1, 1], [2]
        )
        ta = r["theorem_applicability"]
        self.assertEqual(ta["schema_version"], "open-library-semantic-c14/v3")
        self.assertEqual(ta["applicability_status"], "unconditionally_applicable")
        self.assertIn("interpretation_tier", ta)
        self.assertIn("formal_constants", ta)
        self.assertIn("required_interpretation_obligations", ta)
        self.assertIn("provenance_counts", ta)
        self.assertTrue(verify_econ_receipt_integrity(r))

    def test_b4_dimensional_and_bool_nan_refusal(self) -> None:
        d0 = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])
        with self.assertRaises(ValueError):
            certify_sheaf_hodge(d0, np.array([1.0, 2.0]))  # shape mismatch
        with self.assertRaises(ValueError):
            certify_sheaf_hodge(d0, np.array([1.0, float("nan"), 0.0]))
        with self.assertRaises(ValueError):
            certify_cutset_suppression(d0, np.array([1.0, 1.0, 1.0]), [True])  # type: ignore[list-item]
        with self.assertRaises(ValueError):
            certify_cutset_suppression(d0, np.array([1.0, 1.0, 1.0]), [-1])


if __name__ == "__main__":
    unittest.main()
