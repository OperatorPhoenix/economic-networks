"""Exact rational Harsanyi-Shapley partial-observation interval & optimal query-roster engine.

Pure Python stdlib (`fractions.Fraction`), `-I -P -B -O`-safe (`0` bare `assert`s).
Implements:
  - Exact permutation-invariant Shapley gap utility coefficients `shapley_gap_coefficients(n, a, b)`
  - Exact Mobius-inversion Harsanyi dividends `harsanyi_dividends_exact(values)`
  - Exact conditional Shapley interval `[midpoint - radius, midpoint + radius]` with strict
    Bound Soundness (`None` / `"unbounded"` preserved for unobserved infinite-width coalitions,
    never coerced to `0`)
  - Cryptographically model-bound resumable query-roster compiler `compile_shapley_roster(...)`
    guaranteeing Resumption Equivalence (resumed == fresh bit-exact; mutated game/width/budget
    or forged checkpoints refused fail-closed with `ValueError`).
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
from itertools import combinations
import json
from math import comb, factorial
from typing import Any, Mapping, Sequence


def _to_exact_rational(val: Any, name: str) -> Fraction:
    if isinstance(val, bool) or not isinstance(val, (int, Fraction, str)):
        raise ValueError(f"Expected exact int/Fraction/str for {name}, got {type(val).__name__}")
    try:
        return Fraction(val)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"Invalid exact rational for {name}: {val!r}") from exc


def _frac_key(val: Fraction | None) -> str | None:
    if val is None:
        return None
    return f"{val.numerator}/{val.denominator}"


def shapley_gap_coefficients(n: int, player_a: int = 0, player_b: int = 1) -> tuple[Fraction, ...]:
    """Exact raw coalition utility weights `a[mask]` for `phi(player_a) - phi(player_b)`."""
    if isinstance(n, bool) or not isinstance(n, int) or n < 2:
        raise ValueError(f"Need integer n >= 2 players, got {n!r}")
    if isinstance(player_a, bool) or isinstance(player_b, bool) or not (0 <= player_a < n and 0 <= player_b < n) or player_a == player_b:
        raise ValueError(f"Need distinct players in 0..{n - 1}, got ({player_a}, {player_b})")
    bit_a = 1 << player_a
    bit_b = 1 << player_b
    out: list[Fraction] = []
    denom = factorial(n - 1)
    for mask in range(1 << n):
        has_a = bool(mask & bit_a)
        has_b = bool(mask & bit_b)
        if has_a == has_b:
            out.append(Fraction(0, 1))
        else:
            k = mask.bit_count()
            mag = Fraction(factorial(k - 1) * factorial(n - k - 1), denom)
            out.append(mag if has_a else -mag)
    return tuple(out)


def harsanyi_dividends_exact(values: Sequence[Fraction | int | str]) -> tuple[Fraction, ...]:
    """Exact Mobius inversion `d(S) = sum_{U subseteq S} (-1)^{|S|-|U|} v(U)` over `2^n` coalitions."""
    m = len(values)
    if m < 1 or (m & (m - 1)) != 0:
        raise ValueError(f"values length must be a power of 2, got {m}")
    v = tuple(_to_exact_rational(x, f"values[{i}]") for i, x in enumerate(values))
    divs: list[Fraction] = []
    for s in range(m):
        sc = s.bit_count()
        total = Fraction(0, 1)
        u = s
        while True:
            sign = 1 if ((sc - u.bit_count()) % 2 == 0) else -1
            total += sign * v[u]
            if u == 0:
                break
            u = (u - 1) & s
        divs.append(total)
    return tuple(divs)


def shapley_gap_exact(
    values: Sequence[Fraction | int | str],
    n: int,
    player_a: int = 0,
    player_b: int = 1,
) -> Fraction:
    """Exact rational Shapley gap `phi_a(v) - phi_b(v)` from `2^n` coalition utilities."""
    if len(values) != (1 << n):
        raise ValueError(f"Expected {1 << n} coalition values for n={n}, got {len(values)}")
    coeffs = shapley_gap_coefficients(n, player_a, player_b)
    v = tuple(_to_exact_rational(x, f"values[{i}]") for i, x in enumerate(values))
    return sum((c * val for c, val in zip(coeffs, v)), Fraction(0, 1))


def shapley_conditional_interval(
    center: Sequence[Fraction | int | str],
    widths: Sequence[Fraction | int | str | None],
    observed: Mapping[int, Fraction | int | str],
    n: int,
    player_a: int = 0,
    player_b: int = 1,
) -> dict[str, Any]:
    """Exact conditional Shapley interval `[midpoint - radius, midpoint + radius]` on a box fiber.

    Bound Soundness:
      - If any free coalition `k` with nonzero Shapley coefficient `a[k] != 0` has `widths[k] is None`
        (unbounded), returns `radius = None`, `lower = None`, `upper = None`,
        `analytical_bound_status = "unbounded"`, `certificate_status = "bounded_incomplete"`.
      - Never coerces `None` / unbounded to `Fraction(0)`.
    """
    m = 1 << n
    if len(center) != m or len(widths) != m:
        raise ValueError(f"center and widths must have length {m} for n={n}")
    coeffs = shapley_gap_coefficients(n, player_a, player_b)
    c_vals = [_to_exact_rational(x, f"center[{k}]") for k, x in enumerate(center)]
    w_vals: list[Fraction | None] = []
    for k, w in enumerate(widths):
        if w is None:
            w_vals.append(None)
        else:
            wf = _to_exact_rational(w, f"widths[{k}]")
            if wf < 0:
                raise ValueError(f"Negative coalition width at mask {k}: {wf}")
            w_vals.append(wf)

    obs_norm: dict[int, Fraction] = {}
    for k, val in observed.items():
        if isinstance(k, bool) or not isinstance(k, int) or not (0 <= k < m):
            raise ValueError(f"Observed coalition mask out of range: {k!r}")
        obs_norm[k] = _to_exact_rational(val, f"observed[{k}]")

    midpoint = sum((coeffs[k] * obs_norm.get(k, c_vals[k]) for k in range(m)), Fraction(0, 1))
    unbounded_masks = [k for k in range(m) if k not in obs_norm and coeffs[k] != 0 and w_vals[k] is None]
    if unbounded_masks:
        return {
            "n": n,
            "player_a": player_a,
            "player_b": player_b,
            "observed_masks": sorted(obs_norm.keys()),
            "midpoint": midpoint,
            "radius": None,
            "lower": None,
            "upper": None,
            "analytical_bound_status": "unbounded",
            "certificate_status": "bounded_incomplete",
            "truncation_reasons": [f"unbounded_free_coalition_masks:{unbounded_masks}"],
            "unbounded_masks": unbounded_masks,
        }

    radius = sum(
        (abs(coeffs[k]) * (w_vals[k] if w_vals[k] is not None else Fraction(0, 1)) for k in range(m) if k not in obs_norm and coeffs[k] != 0),
        Fraction(0, 1),
    )
    return {
        "n": n,
        "player_a": player_a,
        "player_b": player_b,
        "observed_masks": sorted(obs_norm.keys()),
        "midpoint": midpoint,
        "radius": radius,
        "lower": midpoint - radius,
        "upper": midpoint + radius,
        "analytical_bound_status": "certified_exact_box_interval",
        "certificate_status": "exact",
        "truncation_reasons": [],
        "unbounded_masks": [],
    }


def shapley_roster_model_digest(
    n: int,
    query_budget: int,
    widths: Sequence[Fraction | None],
    player_a: int,
    player_b: int,
    center: Sequence[Fraction] | None = None,
) -> str:
    """Canonical SHA-256 binding exact rational Shapley query-roster design inputs."""
    payload = {
        "schema": "econ_shapley_roster_model/v1",
        "n": int(n),
        "query_budget": int(query_budget),
        "player_a": int(player_a),
        "player_b": int(player_b),
        "widths": [_frac_key(w) for w in widths],
        "center": [_frac_key(c) for c in center] if center is not None else None,
    }
    return hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()


def _roster_checkpoint_digest(
    model_sha256: str,
    cursor: int,
    total_rosters: int,
    best_radius: Fraction | None,
    best_rosters: Sequence[tuple[int, ...]],
) -> str:
    payload = {
        "schema": "econ_shapley_roster_checkpoint/v1",
        "model_sha256": model_sha256,
        "cursor": int(cursor),
        "total_rosters": int(total_rosters),
        "best_radius": _frac_key(best_radius),
        "best_rosters": [list(r) for r in best_rosters],
    }
    return hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()


def _roster_radius(
    coeffs: Sequence[Fraction],
    widths: Sequence[Fraction | None],
    roster: Sequence[int],
) -> Fraction | None:
    chosen = set(roster)
    total = Fraction(0, 1)
    for k, (c, w) in enumerate(zip(coeffs, widths)):
        if k in chosen or c == 0:
            continue
        if w is None:
            return None
        total += abs(c) * w
    return total


def _compile_coalitional_game_shapley(
    players: Sequence[Any],
    game_v: Mapping[tuple[Any, ...], Fraction | int | str],
    *,
    resume: Mapping[str, Any] | None = None,
    stop_after: int | None = None,
) -> dict[str, Any]:
    """Exact Harsanyi dividends & Shapley values for a coalitional game with model-bound checkpoint resumption."""
    pl = tuple(players)
    if len(pl) < 1 or len(set(pl)) != len(pl):
        raise ValueError("players must be a nonempty sequence of distinct identifiers")
    if stop_after is not None and (isinstance(stop_after, bool) or int(stop_after) < 1):
        raise ValueError("stop_after must be a positive integer")

    subsets: list[tuple[Any, ...]] = []
    for k in range(len(pl) + 1):
        for comb_t in combinations(pl, k):
            subsets.append(comb_t)

    norm_game: dict[tuple[Any, ...], Fraction] = {}
    for sub in subsets:
        if sub not in game_v:
            raise ValueError(f"Missing coalition utility for subset {sub!r}")
        norm_game[sub] = _to_exact_rational(game_v[sub], f"game_v[{sub!r}]")

    model_payload = {
        "schema": "econ_coalitional_game_model/v1",
        "players": [str(p) for p in pl],
        "utilities": {",".join(str(x) for x in sub): _frac_key(val) for sub, val in norm_game.items()},
    }
    model_sha = hashlib.sha256(json.dumps(model_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    total_subsets = len(subsets)

    def _ckpt_sha(cur: int, partial_divs: Mapping[str, str]) -> str:
        cp = {
            "schema": "econ_coalitional_game_checkpoint/v1",
            "model_sha256": model_sha,
            "cursor": int(cur),
            "total_subsets": total_subsets,
            "partial_dividends": dict(partial_divs),
        }
        return hashlib.sha256(json.dumps(cp, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()

    cursor = 0
    div_map: dict[tuple[Any, ...], Fraction] = {}

    if resume is not None:
        if not isinstance(resume, Mapping):
            raise ValueError("resume checkpoint must be a Mapping")
        if resume.get("status") != "CHECKPOINT":
            raise ValueError(f"Expected CHECKPOINT status for resume, got {resume.get('status')!r}")
        if resume.get("model_sha256") != model_sha:
            raise ValueError("Checkpoint model_sha256 mismatch: coalitional game mutated since checkpoint")
        r_cursor = resume.get("cursor")
        r_total = resume.get("total_subsets")
        r_pdivs = resume.get("partial_dividends")
        if (
            isinstance(r_cursor, bool)
            or not isinstance(r_cursor, int)
            or not (0 < r_cursor <= total_subsets)
            or r_total != total_subsets
            or not isinstance(r_pdivs, Mapping)
        ):
            raise ValueError("Malformed coalitional game checkpoint")
        if resume.get("checkpoint_sha256") != _ckpt_sha(r_cursor, r_pdivs):
            raise ValueError("Checkpoint checkpoint_sha256 mismatch: forged or tampered checkpoint")
        for idx_check in range(r_cursor):
            sub = subsets[idx_check]
            k_str = ",".join(str(x) for x in sub)
            if k_str not in r_pdivs:
                raise ValueError(f"Missing dividend {k_str!r} in checkpoint")
            claimed_d = _to_exact_rational(r_pdivs[k_str], f"partial_dividends[{k_str!r}]")
            # Independent verification of checkpoint dividend against current game_v
            acc = Fraction(0, 1)
            k_len = len(sub)
            for m_len in range(k_len + 1):
                for u_sub in combinations(sub, m_len):
                    acc += ((-1) ** (k_len - m_len)) * norm_game[u_sub]
            if acc != claimed_d:
                raise ValueError(f"Checkpoint dividend for {sub!r} disagrees with current game_v")
            div_map[sub] = claimed_d
        cursor = r_cursor

    evaluated_now = 0
    for idx in range(cursor, total_subsets):
        sub = subsets[idx]
        k_len = len(sub)
        acc = Fraction(0, 1)
        for m_len in range(k_len + 1):
            for u_sub in combinations(sub, m_len):
                acc += ((-1) ** (k_len - m_len)) * norm_game[u_sub]
        div_map[sub] = acc
        evaluated_now += 1
        next_idx = idx + 1
        if stop_after is not None and evaluated_now >= int(stop_after) and next_idx < total_subsets:
            pdivs_str = {",".join(str(x) for x in s): _frac_key(d) for s, d in div_map.items()}
            csha = _ckpt_sha(next_idx, pdivs_str)
            ckpt_obj = {
                "status": "CHECKPOINT",
                "certificate_status": "bounded_incomplete",
                "truncation_reasons": [f"checkpoint_paused:subsets={next_idx}/{total_subsets}"],
                "model_sha256": model_sha,
                "checkpoint_sha256": csha,
                "cursor": next_idx,
                "total_subsets": total_subsets,
                "partial_dividends": pdivs_str,
            }
            return {**ckpt_obj, "checkpoint": ckpt_obj}

    shapley_vals: dict[Any, Fraction] = {}
    for p in pl:
        phi = Fraction(0, 1)
        for sub, d_val in div_map.items():
            if len(sub) >= 1 and p in sub:
                phi += d_val / len(sub)
        shapley_vals[p] = phi

    res_basis = {
        "schema": "econ_coalitional_game_result/v1",
        "model_sha256": model_sha,
        "dividends": {",".join(str(x) for x in s): _frac_key(d) for s, d in div_map.items()},
        "shapley_values": {str(p): _frac_key(v) for p, v in shapley_vals.items()},
    }
    return {
        "status": "COMPLETE",
        "certificate_status": "exact",
        "analytical_bound_status": "certified_exact_mobius_shapley",
        "truncation_reasons": [],
        "model_sha256": model_sha,
        "dividends": div_map,
        "shapley_values": shapley_vals,
        "result_sha256": hashlib.sha256(
            json.dumps(res_basis, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest(),
    }


def compile_shapley_roster(
    n_or_players: int | Sequence[Any],
    query_budget_or_game: int | Mapping[tuple[Any, ...], Fraction | int | str],
    widths: Sequence[Fraction | int | str | None] | None = None,
    *,
    player_a: int = 0,
    player_b: int = 1,
    center: Sequence[Fraction | int | str] | None = None,
    resume: Mapping[str, Any] | None = None,
    stop_after: int | None = None,
    stop_after_rosters: int | None = None,
) -> dict[str, Any]:
    """Compile exact Shapley values/dividends OR minimax `query_budget`-row query roster with model-bound resumption.

    Supports two exact calling forms:
      1. `compile_shapley_roster(players, game_v, *, resume=..., stop_after=...)`
         Computes exact Harsanyi dividends and Shapley values with model-bound checkpoint resumption.
      2. `compile_shapley_roster(n, query_budget, widths, *, player_a=0, player_b=1, resume=..., stop_after_rosters=...)`
         Exhaustively compiles minimax-radius `query_budget`-row query rosters with model-bound checkpoint resumption.
    """
    if not isinstance(n_or_players, int) or isinstance(n_or_players, bool):
        if not isinstance(query_budget_or_game, Mapping):
            raise ValueError("Coalitional game form requires (players: Sequence, game_v: Mapping)")
        limit = stop_after if stop_after is not None else stop_after_rosters
        return _compile_coalitional_game_shapley(
            n_or_players, query_budget_or_game, resume=resume, stop_after=limit
        )

    n = int(n_or_players)
    query_budget = int(query_budget_or_game)
    if widths is None:
        raise ValueError("Minimax query-roster form requires widths sequence of length 2**n")
    if stop_after_rosters is None and stop_after is not None:
        stop_after_rosters = stop_after
    m = 1 << n
    if isinstance(query_budget, bool) or not isinstance(query_budget, int) or not (0 <= query_budget <= m):
        raise ValueError(f"query_budget must be in 0..{m}, got {query_budget!r}")
    if len(widths) != m:
        raise ValueError(f"widths must have length {m} for n={n}, got {len(widths)}")
    if stop_after_rosters is not None and (isinstance(stop_after_rosters, bool) or int(stop_after_rosters) < 1):
        raise ValueError("stop_after_rosters must be a positive integer")

    coeffs = shapley_gap_coefficients(n, player_a, player_b)
    w_norm: list[Fraction | None] = []
    for k, w in enumerate(widths):
        if w is None:
            w_norm.append(None)
        else:
            wf = _to_exact_rational(w, f"widths[{k}]")
            if wf < 0:
                raise ValueError(f"Negative width at mask {k}: {wf}")
            w_norm.append(wf)

    c_norm: list[Fraction] | None = None
    if center is not None:
        if len(center) != m:
            raise ValueError(f"center must have length {m}, got {len(center)}")
        c_norm = [_to_exact_rational(c, f"center[{k}]") for k, c in enumerate(center)]

    model_sha = shapley_roster_model_digest(n, query_budget, w_norm, player_a, player_b, c_norm)
    total_rosters = comb(m, query_budget)

    cursor = 0
    best_radius: Fraction | None = None
    best_rosters: list[tuple[int, ...]] = []
    has_incumbent = False

    if resume is not None:
        if not isinstance(resume, Mapping):
            raise ValueError("resume checkpoint must be a Mapping")
        if resume.get("status") != "CHECKPOINT":
            raise ValueError(f"Expected CHECKPOINT status for resume, got {resume.get('status')!r}")
        if resume.get("model_sha256") != model_sha:
            raise ValueError("Checkpoint model_sha256 mismatch: coalitional game/widths mutated since checkpoint")
        r_cursor = resume.get("cursor")
        r_total = resume.get("total_rosters")
        if isinstance(r_cursor, bool) or not isinstance(r_cursor, int) or not (0 < r_cursor <= total_rosters) or r_total != total_rosters:
            raise ValueError("Malformed checkpoint cursor or total_rosters")
        raw_br = resume.get("best_radius")
        r_best_radius = None if raw_br is None else _to_exact_rational(raw_br, "resume.best_radius")
        raw_rosters = resume.get("best_rosters")
        if not isinstance(raw_rosters, (list, tuple)):
            raise ValueError("Malformed checkpoint best_rosters")
        r_best_rosters: list[tuple[int, ...]] = []
        for row in raw_rosters:
            if not isinstance(row, (list, tuple)) or len(row) != query_budget:
                raise ValueError(f"Malformed roster entry in checkpoint: {row!r}")
            rt = tuple(int(x) for x in row)
            if len(set(rt)) != query_budget or list(rt) != sorted(rt) or any(not (0 <= x < m) for x in rt):
                raise ValueError(f"Invalid coalition indices in checkpoint roster: {rt!r}")
            r_best_rosters.append(rt)

        exp_ckpt = _roster_checkpoint_digest(model_sha, r_cursor, total_rosters, r_best_radius, r_best_rosters)
        if resume.get("checkpoint_sha256") != exp_ckpt:
            raise ValueError("Checkpoint checkpoint_sha256 mismatch: forged or tampered checkpoint")

        # Independently re-verify every incumbent roster against current widths
        for rt in r_best_rosters:
            actual_rad = _roster_radius(coeffs, w_norm, rt)
            if actual_rad != r_best_radius:
                raise ValueError(
                    f"Checkpoint incumbent roster {rt} radius {actual_rad} disagrees with claimed {r_best_radius}"
                )
        cursor = r_cursor
        best_radius = r_best_radius
        best_rosters = r_best_rosters
        has_incumbent = len(best_rosters) > 0

    all_rosters = combinations(range(m), query_budget)
    evaluated_this_call = 0
    idx = 0
    for roster in all_rosters:
        if idx < cursor:
            idx += 1
            continue
        rad = _roster_radius(coeffs, w_norm, roster)
        if rad is not None:
            if not has_incumbent or best_radius is None or rad < best_radius:
                best_radius = rad
                best_rosters = [roster]
                has_incumbent = True
            elif rad == best_radius:
                best_rosters.append(roster)
        idx += 1
        evaluated_this_call += 1
        if stop_after_rosters is not None and evaluated_this_call >= int(stop_after_rosters) and idx < total_rosters:
            ckpt_sha = _roster_checkpoint_digest(model_sha, idx, total_rosters, best_radius, best_rosters)
            return {
                "status": "CHECKPOINT",
                "certificate_status": "bounded_incomplete",
                "analytical_bound_status": "checkpoint_incomplete",
                "truncation_reasons": [f"checkpoint_paused:evaluated={idx}/{total_rosters}"],
                "model_sha256": model_sha,
                "checkpoint_sha256": ckpt_sha,
                "cursor": idx,
                "total_rosters": total_rosters,
                "best_radius": best_radius,
                "best_rosters": [list(r) for r in best_rosters],
            }

    if not has_incumbent or best_radius is None:
        result_basis = {
            "schema": "econ_shapley_roster_result/v1",
            "model_sha256": model_sha,
            "total_rosters": total_rosters,
            "optimal_radius": None,
            "optimal_rosters": [],
            "analytical_bound_status": "unbounded",
            "certificate_status": "bounded_incomplete",
        }
        return {
            "status": "COMPLETE",
            "certificate_status": "bounded_incomplete",
            "analytical_bound_status": "unbounded",
            "truncation_reasons": ["all_rosters_unbounded_at_query_budget"],
            "model_sha256": model_sha,
            "total_rosters": total_rosters,
            "optimal_radius": None,
            "optimal_rosters": [],
            "result_sha256": hashlib.sha256(
                json.dumps(result_basis, sort_keys=True, separators=(",", ":")).encode("utf-8")
            ).hexdigest(),
        }

    roster_lists = [list(r) for r in best_rosters]
    result_basis = {
        "schema": "econ_shapley_roster_result/v1",
        "model_sha256": model_sha,
        "total_rosters": total_rosters,
        "optimal_radius": _frac_key(best_radius),
        "optimal_rosters": roster_lists,
        "analytical_bound_status": "certified_exhaustive_minimax",
        "certificate_status": "exact",
    }
    return {
        "status": "COMPLETE",
        "certificate_status": "exact",
        "analytical_bound_status": "certified_exhaustive_minimax",
        "truncation_reasons": [],
        "model_sha256": model_sha,
        "total_rosters": total_rosters,
        "optimal_radius": best_radius,
        "optimal_rosters": roster_lists,
        "result_sha256": hashlib.sha256(
            json.dumps(result_basis, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest(),
    }


__all__ = [
    "shapley_gap_coefficients",
    "harsanyi_dividends_exact",
    "shapley_gap_exact",
    "shapley_conditional_interval",
    "shapley_roster_model_digest",
    "compile_shapley_roster",
]
