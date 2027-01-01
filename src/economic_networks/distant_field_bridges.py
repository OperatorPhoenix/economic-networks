"""Discrete-cent Eisenberg-Noe clearing networks & Onsager conductance-weighted CRN Hodge.

Pure stdlib + numpy, `-I -P -B -O`-safe (`0` bare `assert`s).
Includes cryptographically model-bound step-checkpoint resumption (`certify_discrete_cent_clearing_resumable`),
exact finite subbox fixed-point search (`find_fixed_point_in_subbox_exact`), and exact-rational
`Fraction` Onsager CRN Hodge / cutset `hobs0` verification (`certify_conductance_crn_hodge_exact`,
`certify_crn_cutset_suppression_exact`).
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from fractions import Fraction
from typing import Any, Mapping, Sequence

import numpy as np

# ---------------------------------------------------------------------------
# 2. DiscreteLatticeClearingNetworks (n-ary Discrete-Cent Eisenberg-Noe)
# ---------------------------------------------------------------------------


def cent_val(k: int) -> Fraction:
    return Fraction(int(k), 100)


def cent_floor(x: Fraction) -> int:
    return math.floor(Fraction(x) * 100)


def eisenberg_noe_op(
    p_bar: Sequence[Fraction],
    ext_cash: Sequence[Fraction],
    rel_liab: Sequence[Sequence[Fraction]],
    p: Sequence[Fraction],
) -> list[Fraction]:
    """Exact Eisenberg-Noe clearing operator F_i(p) = min(pBar_i, extCash_i + sum_j relLiab[j][i] * p_j)."""
    n = len(p_bar)
    out: list[Fraction] = []
    for i in range(n):
        inflow = Fraction(ext_cash[i])
        for j in range(n):
            inflow += Fraction(rel_liab[j][i]) * Fraction(p[j])
        out.append(min(Fraction(p_bar[i]), inflow))
    return out


def verify_discrete_cent_feasible(
    p_bar: Sequence[Fraction],
    ext_cash: Sequence[Fraction],
    rel_liab: Sequence[Sequence[Fraction]],
    lo_cents: Sequence[int],
    hi_cents: Sequence[int],
    r_cents: Sequence[int],
) -> dict[str, object]:
    """Exact Galois verification of discrete-cent clearing sub-solution and fixed-point status."""
    n = len(p_bar)
    p_real = [cent_val(c) for c in r_cents]
    f_real = eisenberg_noe_op(p_bar, ext_cash, rel_liab, p_real)
    t_cents = [cent_floor(v) for v in f_real]
    in_box = all(int(lo_cents[i]) <= int(r_cents[i]) <= int(hi_cents[i]) for i in range(n))
    sub_real = all(p_real[i] <= f_real[i] for i in range(n))
    sub_lattice = all(int(r_cents[i]) <= t_cents[i] for i in range(n))
    exact_discrete_fp = all(int(r_cents[i]) == t_cents[i] for i in range(n))
    exact_real_fp = all(p_real[i] == f_real[i] for i in range(n))
    return {
        "in_box": in_box,
        "galois_equivalence_holds": sub_real == sub_lattice,
        "feasible": in_box and sub_lattice,
        "exact_discrete_fixed_point": in_box and exact_discrete_fp,
        "exact_real_fixed_point": in_box and exact_real_fp,
        "t_cents": t_cents,
    }


def find_fixed_point_in_subbox_exact(
    p_bar: Sequence[Fraction],
    ext_cash: Sequence[Fraction],
    rel_liab: Sequence[Sequence[Fraction]],
    lo_cents: Sequence[int],
    hi_subbox_cents: Sequence[int],
    *,
    max_exhaustive_box_cells: int = 4096,
) -> dict[str, object]:
    """Exhaustively scan `[lo_cents, hi_subbox_cents]` in reverse-lexicographic order for a discrete fixed point.

    Because `eisenbergNoe_discrete_clearing_dichotomy` proves every feasible sub-solution (hence every
    discrete fixed point in `[lo, hi]`) lies inside `[lo, r*]`, scanning `[lo, r*]` is complete whenever
    `prod(r*[i] - lo[i] + 1) <= max_exhaustive_box_cells`.
    """
    n = len(p_bar)
    lo_i = [int(v) for v in lo_cents]
    hi_i = [int(v) for v in hi_subbox_cents]
    if any(hi_i[i] < lo_i[i] for i in range(n)):
        return {
            "status": "NO_FIXED_POINT",
            "fixed_point_status": "infeasible_proven_by_exhaustive_subbox_search",
            "fixed_point_witness_cents": None,
            "cells_scanned": 0,
            "subbox_cell_count": 0,
        }
    cell_count = 1
    for i in range(n):
        cell_count *= hi_i[i] - lo_i[i] + 1
    if max_exhaustive_box_cells < 0 or cell_count > int(max_exhaustive_box_cells):
        return {
            "status": "UNRESOLVED",
            "fixed_point_status": "unresolved_greatest_subsolution_not_fixed_point",
            "fixed_point_witness_cents": None,
            "cells_scanned": 0,
            "subbox_cell_count": cell_count,
        }
    ranges = [range(hi_i[i], lo_i[i] - 1, -1) for i in range(n)]
    scanned = 0
    for cand in itertools.product(*ranges):
        scanned += 1
        f_real = eisenberg_noe_op(p_bar, ext_cash, rel_liab, [cent_val(c) for c in cand])
        t_cand = [cent_floor(v) for v in f_real]
        if t_cand == list(cand):
            return {
                "status": "FOUND",
                "fixed_point_status": "verified_witness_via_finite_subbox_search",
                "fixed_point_witness_cents": list(cand),
                "cells_scanned": scanned,
                "subbox_cell_count": cell_count,
            }
    return {
        "status": "NO_FIXED_POINT",
        "fixed_point_status": "infeasible_proven_by_exhaustive_subbox_search",
        "fixed_point_witness_cents": None,
        "cells_scanned": scanned,
        "subbox_cell_count": cell_count,
    }


def certify_discrete_cent_clearing(
    p_bar: Sequence[Fraction],
    ext_cash: Sequence[Fraction],
    rel_liab: Sequence[Sequence[Fraction]],
    lo_cents: Sequence[int],
    hi_cents: Sequence[int],
    *,
    max_exhaustive_box_cells: int = 4096,
) -> dict[str, object]:
    """Exact `n`-ary synchronous discrete-cent Eisenberg-Noe box dichotomy (`stepSync`).

    Separates `subsolution_status` (`greatest_feasible_subsolution` vs `infeasible_no_subsolution`),
    `obligation_cap_satisfied` (`hcap`), `hi_prefixed_satisfied`, `greatest_subsolution_cents`,
    `greatest_subsolution_is_fixed_point`, `fixed_point_status`, and `fixed_point_witness_cents`.
    """
    n = len(p_bar)
    if any(Fraction(v) < 0 for v in p_bar) or any(Fraction(v) < 0 for v in ext_cash):
        raise ValueError("p_bar and ext_cash must be nonnegative")
    for row in rel_liab:
        if any(Fraction(v) < 0 for v in row):
            raise ValueError("rel_liab entries must be nonnegative")
    lo_i = [int(v) for v in lo_cents]
    hi_i = [int(v) for v in hi_cents]
    obligation_cap_satisfied = all(Fraction(p_bar[i]) <= cent_val(hi_i[i]) for i in range(n))
    t_hi = [cent_floor(v) for v in eisenberg_noe_op(p_bar, ext_cash, rel_liab, [cent_val(c) for c in hi_i])]
    hi_prefixed_satisfied = all(t_hi[i] <= hi_i[i] for i in range(n))

    cur = list(hi_i)
    box_pot = sum(max(0, hi_i[i] - lo_i[i]) for i in range(n))
    steps = 0
    for step_idx in range(1, box_pot + 2):
        f_real = eisenberg_noe_op(p_bar, ext_cash, rel_liab, [cent_val(c) for c in cur])
        t_cur = [cent_floor(v) for v in f_real]
        nxt = [min(cur[i], t_cur[i]) for i in range(n)]
        steps = step_idx
        for j in range(n):
            if nxt[j] < lo_i[j]:
                return {
                    "status": "INFEASIBLE",
                    "subsolution_status": "infeasible_no_subsolution",
                    "obligation_cap_satisfied": obligation_cap_satisfied,
                    "hi_prefixed_satisfied": hi_prefixed_satisfied,
                    "greatest_subsolution_cents": None,
                    "greatest_subsolution_is_fixed_point": False,
                    "fixed_point_status": "infeasible_proven_by_subsolution_absence",
                    "fixed_point_witness_cents": None,
                    "drop_step": step_idx,
                    "drop_coord": j,
                    "drop_cents": nxt[j],
                    "lo_cents": lo_i[j],
                    "final_cents": nxt,
                }
        if nxt == cur:
            is_exact_fp = all(cur[i] == t_cur[i] for i in range(n))
            if is_exact_fp:
                fp_status = "greatest_subsolution_is_fixed_point"
                fp_witness: list[int] | None = list(cur)
                subbox_cells = 0
            else:
                scan = find_fixed_point_in_subbox_exact(
                    p_bar,
                    ext_cash,
                    rel_liab,
                    lo_i,
                    cur,
                    max_exhaustive_box_cells=max_exhaustive_box_cells,
                )
                fp_status = str(scan["fixed_point_status"])
                fp_witness = scan["fixed_point_witness_cents"]  # type: ignore[assignment]
                subbox_cells = int(scan["subbox_cell_count"])
            return {
                "status": "GREATEST",
                "subsolution_status": "greatest_feasible_subsolution",
                "obligation_cap_satisfied": obligation_cap_satisfied,
                "hi_prefixed_satisfied": hi_prefixed_satisfied,
                "steps": steps,
                "greatest_cents": list(cur),
                "greatest_subsolution_cents": list(cur),
                "greatest_vals": [cent_val(c) for c in cur],
                "exact_discrete_fixed_point": is_exact_fp,
                "greatest_subsolution_is_fixed_point": is_exact_fp,
                "fixed_point_status": fp_status,
                "fixed_point_witness_cents": fp_witness,
                "subbox_cell_count": subbox_cells,
            }
        cur = nxt
    return {
        "status": "INFEASIBLE",
        "subsolution_status": "infeasible_no_subsolution",
        "obligation_cap_satisfied": obligation_cap_satisfied,
        "hi_prefixed_satisfied": hi_prefixed_satisfied,
        "greatest_subsolution_cents": None,
        "greatest_subsolution_is_fixed_point": False,
        "fixed_point_status": "infeasible_proven_by_subsolution_absence",
        "fixed_point_witness_cents": None,
        "drop_step": steps,
        "drop_coord": next((i for i in range(n) if cur[i] < lo_i[i]), -1),
        "final_cents": cur,
    }


# ---------------------------------------------------------------------------
# 4. ConductanceWeightedCRNHodge (Onsager-Metric CRN Hodge & Cutset EPR)
# ---------------------------------------------------------------------------


def build_incidence_d0(n_verts: int, edges: Sequence[tuple[int, int]]) -> np.ndarray:
    """Directed graph coboundary d0 : R^V -> R^E with (d0 phi)(e) = phi(tgt e) - phi(src e)."""
    d0 = np.zeros((len(edges), n_verts), dtype=np.float64)
    for idx, (u, v) in enumerate(edges):
        d0[idx, int(v)] += 1.0
        d0[idx, int(u)] -= 1.0
    return d0


def certify_conductance_crn_hodge(
    n_verts: int,
    edges: Sequence[tuple[int, int]],
    conductances: Sequence[float],
    omega: Sequence[float],
) -> dict[str, object]:
    """Exact Onsager conductance-weighted C^1 Hodge decomposition over Q (exact Gauss-Jordan, 0 lstsq)."""
    from verification_kernel.certificates.semantic_applicability import (
        exact_fraction_least_squares,
        validate_vector_1d,
    )
    if isinstance(n_verts, bool) or not isinstance(n_verts, int) or n_verts < 1:
        raise ValueError(f"n_verts must be positive int, got {n_verts!r}")
    m_edges = len(edges)
    ell_q = validate_vector_1d(conductances, name="conductances", expected_len=m_edges)
    if any(le <= Fraction(0) for le in ell_q):
        raise ValueError("All Onsager conductances L_e must be strictly positive")
    om_q = validate_vector_1d(omega, name="omega", expected_len=m_edges)
    d0 = build_incidence_d0(n_verts, edges)
    d0_q = [[Fraction(int(round(float(d0[i, j])))) for j in range(n_verts)] for i in range(m_edges)]
    phi_q, h_q, _ = exact_fraction_least_squares(d0_q, om_q, weights=ell_q, name="crn_weighted_hodge")
    exact_q = tuple(om_q[i] - h_q[i] for i in range(m_edges))
    om_norm_sq_q = sum((ell_q[i] * om_q[i] * om_q[i] for i in range(m_edges)), Fraction(0))
    ex_norm_sq_q = sum((ell_q[i] * exact_q[i] * exact_q[i] for i in range(m_edges)), Fraction(0))
    h_norm_sq_q = sum((ell_q[i] * h_q[i] * h_q[i] for i in range(m_edges)), Fraction(0))
    pyth_err_q = abs(om_norm_sq_q - ex_norm_sq_q - h_norm_sq_q)
    kcl_vec = [
        sum((d0_q[i][j] * ell_q[i] * h_q[i] for i in range(m_edges)), Fraction(0))
        for j in range(n_verts)
    ]
    kcl_sq_q = sum((v * v for v in kcl_vec), Fraction(0))
    return {
        "phi_star": np.asarray([float(v) for v in phi_q], dtype=np.float64),
        "harmonic": np.asarray([float(v) for v in h_q], dtype=np.float64),
        "omega_norm_sq": float(om_norm_sq_q),
        "exact_norm_sq": float(ex_norm_sq_q),
        "harmonic_norm_sq": float(h_norm_sq_q),
        "pythagorean_err": float(pyth_err_q),
        "kcl_residual": math.sqrt(float(kcl_sq_q)),
        "exact_harmonic_norm_sq": str(h_norm_sq_q),
        "exact_pythagorean_err": str(pyth_err_q),
        "exact_kcl_residual_sq": str(kcl_sq_q),
    }


def certify_crn_cutset_suppression(
    n_verts: int,
    edges: Sequence[tuple[int, int]],
    conductances: Sequence[float],
    omega: Sequence[float],
    cutset: Sequence[int],
    phi_override: Sequence[float] | None = None,
) -> dict[str, float]:
    """Verify `conductance_weighted_cutset_entropy_amplification` on suppressed reaction cutset S (exact Q)."""
    from verification_kernel.certificates.semantic_applicability import (
        exact_fraction_least_squares,
        validate_vector_1d,
    )
    m_edges = len(edges)
    ell_q = validate_vector_1d(conductances, name="conductances", expected_len=m_edges)
    if any(le <= Fraction(0) for le in ell_q):
        raise ValueError("All Onsager conductances L_e must be strictly positive")
    om_q = validate_vector_1d(omega, name="omega", expected_len=m_edges)
    d0 = build_incidence_d0(n_verts, edges)
    d0_q = [[Fraction(int(round(float(d0[i, j])))) for j in range(n_verts)] for i in range(m_edges)]
    _, h_q, _ = exact_fraction_least_squares(d0_q, om_q, weights=ell_q, name="crn_weighted_hodge")
    h_norm_sq_q = sum((ell_q[i] * h_q[i] * h_q[i] for i in range(m_edges)), Fraction(0))

    s_idx_raw: list[int] = []
    for raw_e in cutset:
        if isinstance(raw_e, bool) or not isinstance(raw_e, int):
            raise ValueError(f"cutset must contain strict ints, got {raw_e!r}")
        if raw_e < 0 or raw_e >= m_edges:
            raise ValueError(f"cutset edge index {raw_e} out of range [0, {m_edges})")
        s_idx_raw.append(raw_e)
    s_idx = sorted(set(s_idx_raw))
    obs_idx = [e for e in range(m_edges) if e not in set(s_idx)]

    if phi_override is not None:
        phi_supp_q = validate_vector_1d(phi_override, name="phi_override", expected_len=n_verts)
    elif obs_idx:
        d0_obs_q = [d0_q[i] for i in obs_idx]
        om_obs_q = [om_q[i] for i in obs_idx]
        phi_supp_q, _, _ = exact_fraction_least_squares(d0_obs_q, om_obs_q, name="crn_cutset_obs")
    else:
        phi_supp_q = tuple(Fraction(0) for _ in range(n_verts))

    eff_aff_q = [
        om_q[i] - sum((d0_q[i][j] * phi_supp_q[j] for j in range(n_verts)), Fraction(0))
        for i in range(m_edges)
    ]
    obs_res_sq_q = sum((ell_q[i] * eff_aff_q[i] * eff_aff_q[i] for i in obs_idx), Fraction(0))
    epr_q = sum((ell_q[i] * eff_aff_q[i] * eff_aff_q[i] for i in range(m_edges)), Fraction(0))
    cutset_h_sq_q = sum((ell_q[i] * h_q[i] * h_q[i] for i in s_idx), Fraction(0))
    amp_lower_bound = float((h_norm_sq_q * h_norm_sq_q) / cutset_h_sq_q) if cutset_h_sq_q > Fraction(0) else math.inf
    amp_ratio = float(epr_q / h_norm_sq_q) if h_norm_sq_q > Fraction(0) else 0.0
    return {
        "harmonic_norm_sq": float(h_norm_sq_q),
        "cutset_weighted_energy": float(cutset_h_sq_q),
        "observed_epr_residual": float(obs_res_sq_q),
        "housekeeping_epr": float(epr_q),
        "cs_lhs": float(h_norm_sq_q * h_norm_sq_q),
        "cs_rhs": float(cutset_h_sq_q * epr_q),
        "amplification_lower_bound": amp_lower_bound,
        "amplification_ratio": amp_ratio,
    }


def _to_exact_crn_frac(val: object, name: str) -> Fraction:
    if isinstance(val, bool):
        raise ValueError(f"Boolean is not a valid rational for {name}")
    if isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError(f"Non-finite float for {name}: {val!r}")
        return Fraction(val)
    if isinstance(val, (int, Fraction, str)):
        try:
            return Fraction(val)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"Invalid rational for {name}: {val!r}") from exc
    raise ValueError(f"Unsupported type for {name}: {type(val).__name__}")


def _solve_weighted_laplacian_exact(
    n_verts: int,
    edges: Sequence[tuple[int, int]],
    weights: Sequence[Fraction],
    rhs_edge: Sequence[Fraction],
) -> list[Fraction]:
    """Exact `Fraction` solver for `(d0^T W d0) phi = d0^T W rhs_edge` pinning one vertex per component to 0."""
    n = int(n_verts)
    if n == 0:
        return []
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        ui, vi = int(u), int(v)
        adj[ui].append(vi)
        adj[vi].append(ui)

    # Identify connected components and pin the smallest vertex in each component to 0
    seen = [False] * n
    pinned: set[int] = set()
    for start in range(n):
        if seen[start]:
            continue
        pinned.add(start)
        stack = [start]
        seen[start] = True
        while stack:
            cur = stack.pop()
            for nb in adj[cur]:
                if not seen[nb]:
                    seen[nb] = True
                    stack.append(nb)

    free = [v for v in range(n) if v not in pinned]
    if not free:
        return [Fraction(0, 1)] * n
    pos = {v: idx for idx, v in enumerate(free)}
    m = len(free)
    mat: list[list[Fraction]] = [[Fraction(0, 1)] * (m + 1) for _ in range(m)]

    for (u, v), w_e, om_e in zip(edges, weights, rhs_edge):
        ui, vi = int(u), int(v)
        if ui == vi:
            continue
        # (d0 phi)(e) = phi(v) - phi(u); contribution to (d0^T W d0) and d0^T W om
        if vi in pos:
            iv = pos[vi]
            mat[iv][iv] += w_e
            mat[iv][m] += w_e * om_e
        if ui in pos:
            iu = pos[ui]
            mat[iu][iu] += w_e
            mat[iu][m] -= w_e * om_e
        if vi in pos and ui in pos:
            iv, iu = pos[vi], pos[ui]
            mat[iv][iu] -= w_e
            mat[iu][iv] -= w_e

    # Exact rational Gauss-Jordan elimination (symmetric positive definite on free vertices)
    for col in range(m):
        piv = None
        for row in range(col, m):
            if mat[row][col] != 0:
                piv = row
                break
        if piv is None:
            raise ValueError("Singular reduced weighted Laplacian on free vertices")
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
        pv = mat[col][col]
        for j in range(col, m + 1):
            mat[col][j] /= pv
        for row in range(m):
            if row == col or mat[row][col] == 0:
                continue
            factor = mat[row][col]
            for j in range(col, m + 1):
                mat[row][j] -= factor * mat[col][j]

    phi = [Fraction(0, 1)] * n
    for v, idx in pos.items():
        phi[v] = mat[idx][m]
    return phi


def certify_conductance_crn_hodge_exact(
    n_verts: int,
    edges: Sequence[tuple[int, int]],
    conductances: Sequence[Fraction | int | float | str],
    omega: Sequence[Fraction | int | float | str],
) -> dict[str, object]:
    """Exact `Fraction` Onsager conductance-weighted C^1 Hodge decomposition (0 rounding / 0 tolerance)."""
    if len(conductances) != len(edges) or len(omega) != len(edges):
        raise ValueError("conductances and omega must match len(edges)")
    ell = [_to_exact_crn_frac(v, f"conductances[{i}]") for i, v in enumerate(conductances)]
    if any(v <= 0 for v in ell):
        raise ValueError("All Onsager conductances L_e must be strictly positive")
    om = [_to_exact_crn_frac(v, f"omega[{i}]") for i, v in enumerate(omega)]

    phi_star = _solve_weighted_laplacian_exact(n_verts, edges, ell, om)
    exact = [phi_star[int(v)] - phi_star[int(u)] for u, v in edges]
    h_l = [om[i] - exact[i] for i in range(len(edges))]

    omega_norm_sq = sum((ell[i] * om[i] * om[i] for i in range(len(edges))), Fraction(0, 1))
    exact_norm_sq = sum((ell[i] * exact[i] * exact[i] for i in range(len(edges))), Fraction(0, 1))
    harmonic_norm_sq = sum((ell[i] * h_l[i] * h_l[i] for i in range(len(edges))), Fraction(0, 1))
    pyth_err = abs(omega_norm_sq - exact_norm_sq - harmonic_norm_sq)

    kcl_vec = [Fraction(0, 1)] * int(n_verts)
    for i, (u, v) in enumerate(edges):
        flow = ell[i] * h_l[i]
        kcl_vec[int(v)] += flow
        kcl_vec[int(u)] -= flow
    kcl_residual_sq = sum((x * x for x in kcl_vec), Fraction(0, 1))

    return {
        "phi_star": phi_star,
        "exact": exact,
        "harmonic": h_l,
        "omega_norm_sq": omega_norm_sq,
        "exact_norm_sq": exact_norm_sq,
        "harmonic_norm_sq": harmonic_norm_sq,
        "pythagorean_err": pyth_err,
        "kcl_residual_sq": kcl_residual_sq,
        "is_harmonic_exact": kcl_residual_sq == Fraction(0, 1),
        "is_decomp_exact": all(om[i] == exact[i] + h_l[i] for i in range(len(edges))),
    }


def certify_crn_cutset_suppression_exact(
    n_verts: int,
    edges: Sequence[tuple[int, int]],
    conductances: Sequence[Fraction | int | float | str],
    omega: Sequence[Fraction | int | float | str],
    cutset: Sequence[int],
    phi_override: Sequence[Fraction | int | float | str] | None = None,
) -> dict[str, object]:
    """Exact `Fraction` Onsager cutset suppression verifier enforcing `hobs0` with zero tolerance slack."""
    ell = [_to_exact_crn_frac(v, f"conductances[{i}]") for i, v in enumerate(conductances)]
    om = [_to_exact_crn_frac(v, f"omega[{i}]") for i, v in enumerate(omega)]
    hodge = certify_conductance_crn_hodge_exact(n_verts, edges, ell, om)
    h_l: list[Fraction] = hodge["harmonic"]  # type: ignore[assignment]
    h_norm_sq: Fraction = hodge["harmonic_norm_sq"]  # type: ignore[assignment]

    s_idx = sorted(set(int(e) for e in cutset))
    if any(e < 0 or e >= len(edges) for e in s_idx):
        raise ValueError(f"Cutset edge index out of range: {s_idx}")
    s_set = set(s_idx)
    obs_idx = [e for e in range(len(edges)) if e not in s_set]

    if phi_override is not None:
        if len(phi_override) != int(n_verts):
            raise ValueError("phi_override must have length n_verts")
        phi_supp = [_to_exact_crn_frac(v, f"phi_override[{i}]") for i, v in enumerate(phi_override)]
    elif obs_idx:
        obs_edges = [edges[e] for e in obs_idx]
        obs_w = [ell[e] for e in obs_idx]
        obs_om = [om[e] for e in obs_idx]
        phi_supp = _solve_weighted_laplacian_exact(n_verts, obs_edges, obs_w, obs_om)
    else:
        phi_supp = [Fraction(0, 1)] * int(n_verts)

    eff_aff = [om[i] - (phi_supp[int(v)] - phi_supp[int(u)]) for i, (u, v) in enumerate(edges)]
    outside_res_energy = sum((ell[e] * eff_aff[e] * eff_aff[e] for e in obs_idx), Fraction(0, 1))
    hobs0_satisfied = all(eff_aff[e] == Fraction(0, 1) for e in obs_idx) and outside_res_energy == Fraction(0, 1)
    epr = sum((ell[i] * eff_aff[i] * eff_aff[i] for i in range(len(edges))), Fraction(0, 1))
    cutset_h_sq = sum((ell[e] * h_l[e] * h_l[e] for e in s_idx), Fraction(0, 1))

    amp_lower_bound: Fraction | None
    if not hobs0_satisfied or (cutset_h_sq == Fraction(0, 1) and h_norm_sq > Fraction(0, 1)):
        amp_lower_bound = None
    elif cutset_h_sq == Fraction(0, 1):
        amp_lower_bound = Fraction(0, 1)
    else:
        amp_lower_bound = (h_norm_sq * h_norm_sq) / cutset_h_sq

    return {
        "hodge": hodge,
        "phi_supp": phi_supp,
        "eff_aff": eff_aff,
        "harmonic_norm_sq": h_norm_sq,
        "cutset_weighted_energy": cutset_h_sq,
        "outside_cutset_residual_energy": outside_res_energy,
        "hobs0_satisfied": hobs0_satisfied,
        "housekeeping_epr": epr,
        "cs_lhs": h_norm_sq * h_norm_sq,
        "cs_rhs": cutset_h_sq * epr,
        "amplification_lower_bound": amp_lower_bound,
    }


# ---------------------------------------------------------------------------
# Resumable Discrete-Cent Clearing (Cryptographically Model-Bound Checkpoints)
# ---------------------------------------------------------------------------


def _frac_str(x: Fraction | int | str) -> str:
    if isinstance(x, bool):
        raise ValueError("Boolean is not a rational clearing parameter")
    f = Fraction(x)
    return f"{f.numerator}/{f.denominator}"


def clearing_model_digest(
    p_bar: Sequence[Fraction | int | str],
    ext_cash: Sequence[Fraction | int | str],
    rel_liab: Sequence[Sequence[Fraction | int | str]],
    lo_cents: Sequence[int],
    hi_cents: Sequence[int],
) -> str:
    """Canonical SHA-256 binding exact rational liabilities, cash, and cent box bounds."""
    n = len(p_bar)
    if len(ext_cash) != n or len(rel_liab) != n or len(lo_cents) != n or len(hi_cents) != n:
        raise ValueError("Clearing inputs must share dimension n")
    for row in rel_liab:
        if len(row) != n:
            raise ValueError("rel_liab must be an n x n matrix")
    payload = {
        "schema": "econ_clearing_model/v1",
        "n": n,
        "p_bar": [_frac_str(v) for v in p_bar],
        "ext_cash": [_frac_str(v) for v in ext_cash],
        "rel_liab": [[_frac_str(v) for v in row] for row in rel_liab],
        "lo_cents": [int(v) for v in lo_cents],
        "hi_cents": [int(v) for v in hi_cents],
    }
    return hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()


def _clearing_checkpoint_digest(model_sha256: str, steps: int, cur_cents: Sequence[int]) -> str:
    payload = {
        "schema": "econ_clearing_checkpoint/v1",
        "model_sha256": model_sha256,
        "steps": int(steps),
        "cur_cents": [int(v) for v in cur_cents],
    }
    return hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()


def certify_discrete_cent_clearing_resumable(
    p_bar: Sequence[Fraction | int],
    ext_cash: Sequence[Fraction | int],
    rel_liab: Sequence[Sequence[Fraction | int]],
    lo_cents: Sequence[int],
    hi_cents: Sequence[int],
    *,
    resume: Mapping[str, Any] | None = None,
    stop_after_steps: int | None = None,
    max_exhaustive_box_cells: int = 4096,
) -> dict[str, Any]:
    """Synchronous discrete-cent Eisenberg-Noe dichotomy with model-bound checkpoint resumption.

    Guarantees Resumption Equivalence and separates subsolution feasibility from fixed-point existence:
      - Rejects mutated `p_bar`, `ext_cash`, `rel_liab`, `lo_cents`, `hi_cents` or forged checkpoints
        fail-closed with `ValueError`.
      - Resumed runs replay exact monotone step parity and return bit-identical results to fresh runs.
      - When `greatest_subsolution` is not itself a fixed point (`hcap` violated), performs an exact
        reverse-lexicographic scan of `[lo_cents, greatest_subsolution]` up to `max_exhaustive_box_cells`.
    """
    n = len(p_bar)
    if any(isinstance(v, bool) or Fraction(v) < 0 for v in p_bar) or any(
        isinstance(v, bool) or Fraction(v) < 0 for v in ext_cash
    ):
        raise ValueError("p_bar and ext_cash must be nonnegative exact rationals")
    for row in rel_liab:
        if any(isinstance(v, bool) or Fraction(v) < 0 for v in row):
            raise ValueError("rel_liab entries must be nonnegative exact rationals")
    if stop_after_steps is not None and (isinstance(stop_after_steps, bool) or int(stop_after_steps) < 1):
        raise ValueError("stop_after_steps must be a positive integer")
    if isinstance(max_exhaustive_box_cells, bool) or int(max_exhaustive_box_cells) < 0:
        raise ValueError("max_exhaustive_box_cells must be a nonnegative integer")

    p_bar_f = [Fraction(v) for v in p_bar]
    ext_f = [Fraction(v) for v in ext_cash]
    liab_f = [[Fraction(v) for v in row] for row in rel_liab]
    lo_i = [int(v) for v in lo_cents]
    hi_i = [int(v) for v in hi_cents]
    model_sha = clearing_model_digest(p_bar_f, ext_f, liab_f, lo_i, hi_i)

    obligation_cap_satisfied = all(p_bar_f[i] <= cent_val(hi_i[i]) for i in range(n))
    f_hi = eisenberg_noe_op(p_bar_f, ext_f, liab_f, [cent_val(c) for c in hi_i])
    hi_prefixed_satisfied = all(cent_floor(f_hi[i]) <= hi_i[i] for i in range(n))

    if resume is not None:
        if not isinstance(resume, Mapping):
            raise ValueError("resume checkpoint must be a Mapping")
        if resume.get("status") != "CHECKPOINT":
            raise ValueError(f"Expected CHECKPOINT status for resume, got {resume.get('status')!r}")
        if resume.get("model_sha256") != model_sha:
            raise ValueError("Checkpoint model_sha256 mismatch: clearing model mutated since checkpoint")
        cur_raw = resume.get("cur_cents")
        steps_prev = resume.get("steps")
        if not isinstance(cur_raw, (list, tuple)) or len(cur_raw) != n or isinstance(steps_prev, bool) or not isinstance(steps_prev, int) or steps_prev < 1:
            raise ValueError("Malformed checkpoint state")
        cur = [int(v) for v in cur_raw]
        exp_ckpt = _clearing_checkpoint_digest(model_sha, steps_prev, cur)
        if resume.get("checkpoint_sha256") != exp_ckpt:
            raise ValueError("Checkpoint checkpoint_sha256 mismatch: forged or tampered checkpoint")
        if any(cur[i] < lo_i[i] or cur[i] > hi_i[i] for i in range(n)):
            raise ValueError("Checkpoint cur_cents out of declared [lo_cents, hi_cents] box")
        # Independent monotonicity & replay invariant check: `steps_prev` applications from hi_i must match `cur`
        replay = list(hi_i)
        for _ in range(steps_prev):
            f_rep = eisenberg_noe_op(p_bar_f, ext_f, liab_f, [cent_val(c) for c in replay])
            t_rep = [cent_floor(v) for v in f_rep]
            replay = [min(replay[i], t_rep[i]) for i in range(n)]
        if replay != cur:
            raise ValueError("Checkpoint cur_cents failed independent replay against current clearing model")
        steps_done = steps_prev
    else:
        cur = list(hi_i)
        steps_done = 0

    box_pot = sum(max(0, hi_i[i] - lo_i[i]) for i in range(n))
    max_steps = box_pot + 1
    steps_this_call = 0

    while steps_done < max_steps:
        f_real = eisenberg_noe_op(p_bar_f, ext_f, liab_f, [cent_val(c) for c in cur])
        t_cur = [cent_floor(v) for v in f_real]
        nxt = [min(cur[i], t_cur[i]) for i in range(n)]
        steps_done += 1
        steps_this_call += 1
        for j in range(n):
            if nxt[j] < lo_i[j]:
                return {
                    "status": "INFEASIBLE",
                    "subsolution_status": "infeasible",
                    "obligation_cap_satisfied": obligation_cap_satisfied,
                    "hi_prefixed_satisfied": hi_prefixed_satisfied,
                    "certificate_status": "exact",
                    "truncation_reasons": [],
                    "model_sha256": model_sha,
                    "drop_step": steps_done,
                    "drop_coord": j,
                    "drop_cents": nxt[j],
                    "lo_cents": lo_i[j],
                    "final_cents": nxt,
                    "greatest_subsolution_cents": None,
                    "greatest_subsolution_is_fixed_point": False,
                    "fixed_point_status": "infeasible_proven_by_subsolution_absence",
                    "fixed_point_witness_cents": None,
                    "subbox_cell_count": 0,
                }
        if nxt == cur:
            is_exact_fp = all(cur[i] == t_cur[i] for i in range(n))
            if is_exact_fp:
                fp_status = "verified_witness_at_greatest_subsolution"
                fp_witness: list[int] | None = list(cur)
                subbox_cells = 1
            else:
                scan = find_fixed_point_in_subbox_exact(
                    p_bar_f,
                    ext_f,
                    liab_f,
                    lo_i,
                    cur,
                    max_exhaustive_box_cells=int(max_exhaustive_box_cells),
                )
                fp_status = scan["fixed_point_status"]
                fp_witness = scan["fixed_point_witness_cents"]
                subbox_cells = int(scan["subbox_cell_count"])
            return {
                "status": "GREATEST",
                "subsolution_status": "greatest_feasible_subsolution",
                "obligation_cap_satisfied": obligation_cap_satisfied,
                "hi_prefixed_satisfied": hi_prefixed_satisfied,
                "certificate_status": "exact",
                "truncation_reasons": [],
                "model_sha256": model_sha,
                "steps": steps_done,
                "greatest_cents": cur,
                "greatest_subsolution_cents": list(cur),
                "greatest_vals": [cent_val(c) for c in cur],
                "exact_discrete_fixed_point": is_exact_fp,
                "greatest_subsolution_is_fixed_point": is_exact_fp,
                "fixed_point_status": fp_status,
                "fixed_point_witness_cents": fp_witness,
                "subbox_cell_count": subbox_cells,
            }
        cur = nxt
        if stop_after_steps is not None and steps_this_call >= int(stop_after_steps):
            ckpt_sha = _clearing_checkpoint_digest(model_sha, steps_done, cur)
            return {
                "status": "CHECKPOINT",
                "certificate_status": "bounded_incomplete",
                "truncation_reasons": [f"checkpoint_paused:steps_done={steps_done}"],
                "model_sha256": model_sha,
                "checkpoint_sha256": ckpt_sha,
                "steps": steps_done,
                "cur_cents": cur,
            }

    return {
        "status": "INFEASIBLE",
        "subsolution_status": "infeasible",
        "obligation_cap_satisfied": obligation_cap_satisfied,
        "hi_prefixed_satisfied": hi_prefixed_satisfied,
        "certificate_status": "exact",
        "truncation_reasons": [],
        "model_sha256": model_sha,
        "drop_step": steps_done,
        "drop_coord": next((i for i in range(n) if cur[i] < lo_i[i]), -1),
        "final_cents": cur,
        "greatest_subsolution_cents": None,
        "greatest_subsolution_is_fixed_point": False,
        "fixed_point_status": "infeasible_proven_by_subsolution_absence",
        "fixed_point_witness_cents": None,
        "subbox_cell_count": 0,
    }
