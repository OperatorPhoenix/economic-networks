"""Cellular-sheaf Hodge decomposition, cutset suppression & 4-way typed council governance.

Pure stdlib + numpy, `-I -P -B -O`-safe (`0` bare `assert`s).
Paired to `EconomicNetworks.SelfReference.FederationSheafEpistemics`.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Sequence

import numpy as np

# ---------------------------------------------------------------------------
# 1. Federation Sheaf Epistemics & 4-Way Governance (T3)
# ---------------------------------------------------------------------------

SIGNAL_ENDORSE = "endorse"
SIGNAL_DISSENT = "dissent"
SIGNAL_ABSTENTION = "abstention"
SIGNAL_UNHEARD_SILENCE = "unheardSilence"
SIGNAL_VACANCY = "vacancy"

DECISION_ENACT = "enact"
DECISION_BLOCK_DISSENT = "blockDissent"
DECISION_NO_QUORUM = "noQuorum"
DECISION_DEFER_SILENCE = "deferSilence"
DECISION_HALT_VACANCY = "haltVacancy"


@dataclass(frozen=True)
class SheafHodgeCert:
    dim_h0: int
    dim_h1: int
    exact_energy: float
    harmonic_energy: float
    pythagorean_err: float
    adjoint_residual: float
    phi_star: np.ndarray
    harmonic: np.ndarray


def build_sheaf_coboundary(
    n_verts: int,
    edges: Sequence[tuple[int, int]],
    v_dims: Sequence[int],
    e_dims: Sequence[int],
    res_src: Sequence[np.ndarray],
    res_tgt: Sequence[np.ndarray],
) -> np.ndarray:
    """Assemble exact linear cellular-sheaf coboundary matrix delta_0 : C^0 -> C^1."""
    v_off = [0]
    for d in v_dims:
        v_off.append(v_off[-1] + int(d))
    e_off = [0]
    for d in e_dims:
        e_off.append(e_off[-1] + int(d))
    delta0 = np.zeros((e_off[-1], v_off[-1]), dtype=np.float64)
    for idx, (u, v) in enumerate(edges):
        er0, er1 = e_off[idx], e_off[idx + 1]
        delta0[er0:er1, v_off[v] : v_off[v + 1]] += np.asarray(res_tgt[idx], dtype=np.float64)
        delta0[er0:er1, v_off[u] : v_off[u + 1]] -= np.asarray(res_src[idx], dtype=np.float64)
    return delta0


def _safe_q_to_float(val: Any) -> float:
    """Convert exact Fraction to finite float without OverflowError (returns exact float when representable)."""
    try:
        return float(val)
    except OverflowError:
        return math.copysign(1.7976931348623157e+308, 1.0 if val >= 0 else -1.0)


def certify_sheaf_hodge(delta0: np.ndarray, omega: np.ndarray) -> SheafHodgeCert:
    """Exact L^2 cellular sheaf Hodge decomposition omega = delta_0 phi* + h over Q (exact Gauss-Jordan)."""
    from fractions import Fraction
    from verification_kernel.certificates.semantic_applicability import (
        exact_fraction_least_squares,
        validate_matrix_2d,
        validate_vector_1d,
    )
    d0_q = validate_matrix_2d(delta0, name="delta0")
    m_rows, n_cols = len(d0_q), len(d0_q[0])
    om_q = validate_vector_1d(omega, name="omega", expected_len=m_rows)
    phi_q, harm_q, rank_d0 = exact_fraction_least_squares(d0_q, om_q, name="sheaf_hodge")
    exact_q = tuple(om_q[i] - harm_q[i] for i in range(m_rows))
    om_e_q = sum((v * v for v in om_q), Fraction(0))
    exact_e_q = sum((v * v for v in exact_q), Fraction(0))
    harm_e_q = sum((v * v for v in harm_q), Fraction(0))
    pyth_err_q = abs(om_e_q - exact_e_q - harm_e_q)
    adj_q = [sum((d0_q[i][j] * harm_q[i] for i in range(m_rows)), Fraction(0)) for j in range(n_cols)]
    adj_sq_q = sum((v * v for v in adj_q), Fraction(0))
    cert = SheafHodgeCert(
        dim_h0=n_cols - rank_d0,
        dim_h1=m_rows - rank_d0,
        exact_energy=_safe_q_to_float(exact_e_q),
        harmonic_energy=_safe_q_to_float(harm_e_q),
        pythagorean_err=_safe_q_to_float(pyth_err_q),
        adjoint_residual=math.sqrt(_safe_q_to_float(adj_sq_q)) if adj_sq_q > Fraction(0) else 0.0,
        phi_star=np.asarray([_safe_q_to_float(v) for v in phi_q], dtype=np.float64),
        harmonic=np.asarray([_safe_q_to_float(v) for v in harm_q], dtype=np.float64),
    )
    object.__setattr__(cert, "exact_energy_exact", exact_e_q)
    object.__setattr__(cert, "harmonic_energy_exact", harm_e_q)
    object.__setattr__(cert, "pythagorean_err_exact", pyth_err_q)
    object.__setattr__(cert, "adjoint_residual_sq_exact", adj_sq_q)
    return cert


def certify_cutset_suppression(
    delta0: np.ndarray,
    omega: np.ndarray,
    suppressed_rows: Sequence[int],
) -> dict[str, Any]:
    """Verify multi_cycle_suppression_amplification on a suppressed edge cutset S (exact Gauss-Jordan over Q)."""
    from fractions import Fraction
    from verification_kernel.certificates.semantic_applicability import (
        exact_fraction_least_squares,
        validate_matrix_2d,
        validate_vector_1d,
    )
    d0_q = validate_matrix_2d(delta0, name="delta0")
    m_rows, n_cols = len(d0_q), len(d0_q[0])
    om_q = validate_vector_1d(omega, name="omega", expected_len=m_rows)
    s_list: list[int] = []
    for raw_i in suppressed_rows:
        if isinstance(raw_i, bool) or not isinstance(raw_i, int):
            raise ValueError(f"suppressed_rows must contain strict ints, got {raw_i!r}")
        if raw_i < 0 or raw_i >= m_rows:
            raise ValueError(f"suppressed row index {raw_i} out of range [0, {m_rows})")
        s_list.append(raw_i)
    s_set = set(s_list)
    cert = certify_sheaf_hodge(delta0, omega)
    _, harm_q, _ = exact_fraction_least_squares(d0_q, om_q, name="sheaf_hodge_full")
    harm_e_q = sum((v * v for v in harm_q), Fraction(0))
    obs_rows = [i for i in range(m_rows) if i not in s_set]
    if obs_rows:
        d0_obs_q = [d0_q[i] for i in obs_rows]
        om_obs_q = [om_q[i] for i in obs_rows]
        phi_supp_q, obs_res_q_vec, rank_obs = exact_fraction_least_squares(d0_obs_q, om_obs_q, name="sheaf_cutset_obs")
        obs_res_sq_q = sum((v * v for v in obs_res_q_vec), Fraction(0))
    else:
        phi_supp_q = tuple(Fraction(0) for _ in range(n_cols))
        rank_obs = 0
        obs_res_sq_q = Fraction(0)
    full_res_vec = [
        om_q[i] - sum((d0_q[i][j] * phi_supp_q[j] for j in range(n_cols)), Fraction(0))
        for i in range(m_rows)
    ]
    full_res_sq_q = sum((v * v for v in full_res_vec), Fraction(0))
    cutset_h_sq_q = sum((harm_q[i] * harm_q[i] for i in sorted(s_set)), Fraction(0))
    # Bound soundness: unavailable 0/0 or div-by-0 represented strictly as None (never synthetic 0.0)
    lower_bound_q = ((harm_e_q * harm_e_q) / cutset_h_sq_q) if (harm_e_q > Fraction(0) and cutset_h_sq_q > Fraction(0)) else None
    amp_ratio_q = (full_res_sq_q / harm_e_q) if harm_e_q > Fraction(0) else None
    return {
        "dim_h1_full": float(cert.dim_h1),
        "dim_h1_obs": float(len(obs_rows) - rank_obs),
        "harmonic_energy": _safe_q_to_float(harm_e_q),
        "harmonic_energy_exact": str(harm_e_q),
        "cutset_harmonic_energy": _safe_q_to_float(cutset_h_sq_q),
        "cutset_harmonic_energy_exact": str(cutset_h_sq_q),
        "observed_residual_sq": _safe_q_to_float(obs_res_sq_q),
        "full_hidden_residual_sq": _safe_q_to_float(full_res_sq_q),
        "full_hidden_residual_sq_exact": str(full_res_sq_q),
        "amplification_lower_bound": _safe_q_to_float(lower_bound_q) if lower_bound_q is not None else None,
        "amplification_lower_bound_exact": str(lower_bound_q) if lower_bound_q is not None else None,
        "amplification_ratio": _safe_q_to_float(amp_ratio_q) if amp_ratio_q is not None else None,
        "amplification_ratio_exact": str(amp_ratio_q) if amp_ratio_q is not None else None,
    }


def certify_sheaf_resolvent_gap(
    delta0: np.ndarray,
    x_star: np.ndarray,
    alpha: float,
    beta: float,
) -> dict[str, float]:
    """Verify sheaf_federation_viability_resolvent_opt exact eigenmode conflict gap."""
    d0 = np.asarray(delta0, dtype=np.float64)
    xs = np.asarray(x_star, dtype=np.float64)
    n = d0.shape[1]
    lap = d0.T @ d0
    eye = np.eye(n, dtype=np.float64)
    x_opt = np.linalg.solve(alpha * eye + beta * lap, alpha * xs)

    def phi_f(x: np.ndarray) -> float:
        return -alpha * float(np.dot(x - xs, x - xs)) - beta * float(x @ lap @ x)

    gap_direct = phi_f(x_opt) - phi_f(xs)
    eigvals, eigvecs = np.linalg.eigh(lap)
    coeffs = eigvecs.T @ xs
    gap_spectral = float(
        np.sum((beta ** 2 * np.maximum(eigvals, 0.0) ** 2 / (alpha + beta * np.maximum(eigvals, 0.0))) * (coeffs ** 2))
    )
    return {
        "phi_f_opt": phi_f(x_opt),
        "phi_f_local_max": phi_f(xs),
        "gap_direct": gap_direct,
        "gap_spectral": gap_spectral,
        "spectral_err": abs(gap_direct - gap_spectral),
    }


def canonical_governance_rule(profile: Sequence[str], quorum: int) -> str:
    """Exact 4-way typed governance state machine (`canonicalGovernanceRule`)."""
    if any(s == SIGNAL_VACANCY for s in profile):
        return DECISION_HALT_VACANCY
    if any(s == SIGNAL_UNHEARD_SILENCE for s in profile):
        return DECISION_DEFER_SILENCE
    if any(s == SIGNAL_DISSENT for s in profile):
        return DECISION_BLOCK_DISSENT
    n_endorse = sum(1 for s in profile if s == SIGNAL_ENDORSE)
    if n_endorse >= quorum:
        return DECISION_ENACT
    return DECISION_NO_QUORUM


def check_weighted_scalar_obstruction(
    weights: Sequence[float],
    score_map: dict[str, float],
    quorum: int,
) -> dict[str, object]:
    """Construct the exact weight-sorted 6-profile obstruction of Theorem 3.3 in exact Q arithmetic (0 float tol)."""
    from fractions import Fraction
    from verification_kernel.certificates.semantic_applicability import exact_dyadic, validate_vector_1d

    if isinstance(quorum, bool) or not isinstance(quorum, int):
        raise ValueError(f"quorum must be strict int, got {quorum!r}")
    w_q = list(validate_vector_1d(weights, name="weights"))
    n = len(w_q)
    w_sorted = sorted(w_q)
    s_q = {k: exact_dyadic(v, field_name=f"score_map[{k!r}]") for k, v in score_map.items()}

    def make_profile(kind: str) -> list[str]:
        prof = [SIGNAL_ABSTENTION] * n
        if kind == "all_abstain":
            return prof
        if kind == "all_endorse":
            return [SIGNAL_ENDORSE] * n
        for idx in range(n - quorum, n):
            prof[idx] = SIGNAL_ENDORSE
        if kind == "q_endorse":
            return prof
        pivot = n - quorum - 1
        prof[pivot] = kind
        return prof

    specs = [
        ("P_abstain", "all_abstain"),
        ("P_q_enact", "q_endorse"),
        ("P_dissent", SIGNAL_DISSENT),
        ("P_silence", SIGNAL_UNHEARD_SILENCE),
        ("P_vacancy", SIGNAL_VACANCY),
        ("P_all_enact", "all_endorse"),
    ]
    tallies_q: dict[str, Fraction] = {}
    tallies: dict[str, float] = {}
    decisions: dict[str, str] = {}
    for name, kind in specs:
        prof = make_profile(kind)
        tq = sum((w_sorted[i] * s_q[prof[i]] for i in range(n)), Fraction(0))
        tallies_q[name] = tq
        tallies[name] = _safe_q_to_float(tq)
        decisions[name] = canonical_governance_rule(prof, quorum)

    by_dec: dict[str, list[Fraction]] = {}
    for name, dec in decisions.items():
        by_dec.setdefault(dec, []).append(tallies_q[name])

    refuted = False
    reason = "none"
    names = list(tallies_q.keys())
    for i in range(len(names)):
        for j in range(i + 1, len(names)):
            if decisions[names[i]] != decisions[names[j]] and tallies_q[names[i]] == tallies_q[names[j]]:
                refuted = True
                reason = f"collision:{names[i]}=={names[j]}"
                break
        if refuted:
            break
    if not refuted:
        for dec, vals in by_dec.items():
            if len(vals) >= 2:
                lo, hi = min(vals), max(vals)
                for other_name, other_t in tallies_q.items():
                    if decisions[other_name] != dec and lo <= other_t <= hi:
                        refuted = True
                        reason = f"nonconvex_fiber:{other_name}_inside_{dec}"
                        break
            if refuted:
                break
    if not refuted:
        enact_vals: list[Fraction] = []
        other_vals: list[tuple[str, Fraction]] = []
        for pivot in range(n):
            endorsers = [i for i in range(n) if i != pivot][-quorum:]
            base_sum = sum((w_sorted[i] * s_q[SIGNAL_ENDORSE] for i in endorsers), Fraction(0))
            rest_abstain = sum(
                (w_sorted[i] * s_q[SIGNAL_ABSTENTION] for i in range(n) if i not in endorsers and i != pivot),
                Fraction(0),
            )
            enact_vals.append(base_sum + rest_abstain + w_sorted[pivot] * s_q[SIGNAL_ABSTENTION])
            enact_vals.append(base_sum + rest_abstain + w_sorted[pivot] * s_q[SIGNAL_ENDORSE])
            for sig in (SIGNAL_DISSENT, SIGNAL_UNHEARD_SILENCE, SIGNAL_VACANCY):
                other_vals.append((sig, base_sum + rest_abstain + w_sorted[pivot] * s_q[sig]))
        w_tot = sum(w_sorted, Fraction(0))
        enact_vals.append(w_tot * s_q[SIGNAL_ENDORSE])
        other_vals.append(("noQuorum", w_tot * s_q[SIGNAL_ABSTENTION]))
        e_lo, e_hi = min(enact_vals), max(enact_vals)
        for sig, val in other_vals:
            if e_lo <= val <= e_hi:
                refuted = True
                reason = f"convex_hull_intrusion:{sig}_in_enact"
                break
        if not refuted:
            dec_map: dict[str, list[Fraction]] = {SIGNAL_DISSENT: [], SIGNAL_UNHEARD_SILENCE: [], SIGNAL_VACANCY: []}
            for sig, val in other_vals:
                if sig in dec_map:
                    dec_map[sig].append(val)
            for d1, vals1 in dec_map.items():
                lo1, hi1 = min(vals1), max(vals1)
                for d2, vals2 in dec_map.items():
                    if d1 == d2:
                        continue
                    for v2 in vals2:
                        if lo1 <= v2 <= hi1:
                            refuted = True
                            reason = f"convex_hull_intrusion:{d2}_in_{d1}"
                            break
                    if refuted:
                        break
                if refuted:
                    break
            if not refuted and n >= 3:
                for p1 in range(n):
                    for p2 in range(n):
                        if p1 == p2:
                            continue
                        rem = [i for i in range(n) if i != p1 and i != p2]
                        t_a = sum((w_sorted[i] * s_q[SIGNAL_ABSTENTION] for i in rem), Fraction(0))
                        ds = t_a + w_sorted[p1] * s_q[SIGNAL_DISSENT] + w_sorted[p2] * s_q[SIGNAL_UNHEARD_SILENCE]
                        sa = t_a + w_sorted[p1] * s_q[SIGNAL_ABSTENTION] + w_sorted[p2] * s_q[SIGNAL_UNHEARD_SILENCE]
                        da = t_a + w_sorted[p1] * s_q[SIGNAL_DISSENT] + w_sorted[p2] * s_q[SIGNAL_ABSTENTION]
                        aa = t_a + w_sorted[p1] * s_q[SIGNAL_ABSTENTION] + w_sorted[p2] * s_q[SIGNAL_ABSTENTION]
                        dv = t_a + w_sorted[p1] * s_q[SIGNAL_DISSENT] + w_sorted[p2] * s_q[SIGNAL_VACANCY]
                        va = t_a + w_sorted[p1] * s_q[SIGNAL_ABSTENTION] + w_sorted[p2] * s_q[SIGNAL_VACANCY]
                        sv = t_a + w_sorted[p1] * s_q[SIGNAL_UNHEARD_SILENCE] + w_sorted[p2] * s_q[SIGNAL_VACANCY]
                        groups = {
                            DECISION_NO_QUORUM: [aa],
                            DECISION_BLOCK_DISSENT: [da],
                            DECISION_DEFER_SILENCE: [sa, ds],
                            DECISION_HALT_VACANCY: [va, dv, sv],
                        }
                        for g1, v1s in groups.items():
                            lo1, hi1 = min(v1s), max(v1s)
                            for g2, v2s in groups.items():
                                if g1 == g2:
                                    continue
                                for v2 in v2s:
                                    if lo1 <= v2 <= hi1:
                                        refuted = True
                                        reason = f"mixed_convex_intrusion:{g2}_in_{g1}"
                                        break
                                if refuted:
                                    break
                            if refuted:
                                break
                        if refuted:
                            break
                    if refuted:
                        break

    return {"refuted": refuted, "reason": reason, "tallies": tallies, "tallies_exact": {k: str(v) for k, v in tallies_q.items()}}
