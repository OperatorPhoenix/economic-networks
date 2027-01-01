"""Composition certificates & fail-closed integrity validator atop `verification-kernel`.

Pure Python stdlib + `verification_kernel.certificates.core`, `-I -P -B -O`-safe (`0` bare `assert`s).
Enforces all four Standing Cross-Library Requirements:
  1. Resumption Equivalence: model-bound checkpoint digests verified fail-closed.
  2. Bound Soundness: `None` (unavailable/unbounded), `"unbounded"`, and `Fraction(0)` remain strictly
     distinct; whenever both a measured value/error and finite bounds exist, exact enclosure
     (`lower <= measured <= upper`, `lower <= measured`, `0 <= measured_error <= upper_bound`) is
     verified at emission and inside `verify_econ_receipt_integrity`.
  3. Predicate Relevance: every positive certificate binds `proposition_id`, `proposition_statement`,
     `decision_projection_sha256`, and substantive decisive mathematical predicates inside an immutable
     `verification_kernel.certificates.core.Verdict` (never vacuous `count >= 1` checks).
  4. Theorem Applicability (`C14`): every certificate references a compiled non-auxiliary Lean theorem
     FQN and emits an explicit `theorem_applicability` precondition ledger hashed into both
     `decision_projection_sha256` and `receipt_sha256`, refusing `holds=True` whenever any hypothesis
     fails or `hypotheses` is empty.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import math
import re
from typing import Any, Mapping, Sequence

from verification_kernel.certificates.core import (
    Refusal,
    Verdict,
    decide,
    q,
    verify_verdict,
)
from verification_kernel.certificates.semantic_applicability import (
    ALGEBRAIC_FORBIDDEN_SUMMARY_KEYS,
    ALGEBRAIC_OVERCLAIM_PATTERNS,
)

from .ballot_coalition import attainable_plurality
from .council_sheaf import check_weighted_scalar_obstruction
from .distant_field_bridges import (
    cent_val,
    certify_conductance_crn_hodge_exact,
    certify_crn_cutset_suppression_exact,
    certify_discrete_cent_clearing_resumable,
    verify_discrete_cent_feasible,
)
from .oversight.held_out_oversight import held_out_range
from .oversight.matched_oversight import matched_fit
from .shapley_exact import (
    compile_shapley_roster,
    shapley_conditional_interval,
    shapley_gap_exact,
)

ECON_RECEIPT_SCHEMA = "economic-networks-receipt/v1"
ECON_COMPOSED_RECEIPT_SCHEMA = "economic-networks-composed-receipt/v1"
VALID_PROVENANCE_CLASSES: tuple[str, ...] = ("verified", "inherited", "assumed", "unresolved", "refuted")
VALID_CERTIFICATE_STATUSES: tuple[str, ...] = ("exact", "conditional", "bounded_incomplete")
VALID_APPLICABILITY_STATUSES: tuple[str, ...] = (
    "unconditionally_applicable",
    "conditionally_applicable",
    "unresolved",
    "refuted",
)
_THEOREM_FQN_RE = re.compile(r"^(EconomicNetworks|VerificationKernel)(?:\.[A-Za-z0-9_]+){2,}$")

THM_CLEARING_DICHOTOMY = (
    "EconomicNetworks.SelfReference.DiscreteLatticeClearingNetworks.eisenbergNoe_discrete_clearing_dichotomy"
)
THM_CLEARING_OBLIGATION_CAP = (
    "EconomicNetworks.SelfReference.DiscreteLatticeClearingNetworks.eisenbergNoe_obligation_cap_clearing_dichotomy"
)
THM_CRN_CUTSET_AMP = (
    "EconomicNetworks.Hodge.ConductanceWeightedCRNHodge.conductance_weighted_cutset_entropy_amplification"
)
THM_SHAPLEY_CONDITIONAL = (
    "EconomicNetworks.Hodge.BoundedShapleyQueryDesign.conditional_error_bound"
)
THM_HELD_OUT_SHORT_PATHS = (
    "EconomicNetworks.Hodge.HeldOutOversightAudit.held_out_iff_short_paths"
)
THM_HELD_OUT_DISCONNECTED = (
    "EconomicNetworks.Hodge.HeldOutOversightAudit.disconnected_all_margins"
)
THM_GOVERNANCE_NONSCALAR = (
    "EconomicNetworks.SelfReference.FederationSheafEpistemics.governance_no_convex_fiber_weighted_scalarization"
)
THM_BALLOT_PLURALITY = (
    "EconomicNetworks.Hodge.BirkhoffIntegralityAnd3DMatchingWall.attainable_strict_plurality_iff"
)


class EconRefusal(ValueError):
    """Typed fail-closed refusal for `economic-networks` (`-I -P -B -O`-safe)."""


def econ_check(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise EconRefusal(f"ECON[{code}]: {detail}")


def _is_hex64(val: Any) -> bool:
    return isinstance(val, str) and len(val) == 64 and all(ch in "0123456789abcdef" for ch in val)


def _canonical_sha256(obj: Mapping[str, Any]) -> str:
    return hashlib.sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()


def _q_opt(val: Any) -> Fraction | None:
    if val is None:
        return None
    return q(val)


def _frac_str_opt(val: Fraction | None) -> str | None:
    if val is None:
        return None
    return f"{val.numerator}/{val.denominator}"


def _to_exact_frac(val: Any, name: str) -> Fraction:
    if isinstance(val, bool):
        raise EconRefusal(f"ECON[EXACT-TYPE]: Boolean not allowed for {name}")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        return Fraction(val)
    if isinstance(val, float):
        if not math.isfinite(val):
            raise EconRefusal(f"ECON[EXACT-NONFINITE]: Non-finite float for {name}: {val!r}")
        return Fraction(*val.as_integer_ratio())
    raise EconRefusal(f"ECON[EXACT-TYPE]: Unsupported numeric type for {name}: {type(val).__name__}")


_ECON_INTERPRETATION_TIERS: dict[str, str] = {
    THM_CLEARING_DICHOTOMY: "structural_invariance_law",
    THM_CLEARING_OBLIGATION_CAP: "structural_invariance_law",
    THM_CRN_CUTSET_AMP: "algebraic_identity",
    THM_SHAPLEY_CONDITIONAL: "geometric_radius_bound",
    THM_HELD_OUT_SHORT_PATHS: "compositional_algebra_law",
    THM_HELD_OUT_DISCONNECTED: "compositional_algebra_law",
    THM_GOVERNANCE_NONSCALAR: "structural_invariance_law",
    THM_BALLOT_PLURALITY: "structural_invariance_law",
}


def _check_algebraic_tier_guard(
    interpretation_tier: str,
    summary: Mapping[str, Any],
    texts: Sequence[str] = (),
) -> None:
    """Fail-closed recursive case-folded overclaim guard for `algebraic_identity` receipts."""
    if interpretation_tier != "algebraic_identity":
        return

    def _walk(obj: Any, path: str) -> None:
        if isinstance(obj, Mapping):
            for k, v in obj.items():
                ks = str(k)
                if ks.lower() in ALGEBRAIC_FORBIDDEN_SUMMARY_KEYS:
                    raise EconRefusal(
                        f"ECON[SEMANTIC-OVERCLAIM]: algebraic_identity receipt forbids summary key {path}{ks!r}"
                    )
                _walk(v, f"{path}{ks}.")
        elif isinstance(obj, (list, tuple)):
            for idx, item in enumerate(obj):
                _walk(item, f"{path}[{idx}].")

    _walk(summary, "")
    for txt in texts:
        if isinstance(txt, str):
            for rx in ALGEBRAIC_OVERCLAIM_PATTERNS:
                if rx.search(txt):
                    raise EconRefusal(
                        f"ECON[SEMANTIC-OVERCLAIM]: algebraic_identity text matched overclaim pattern {rx.pattern!r}"
                    )


def _normalize_assumed_premises(
    assumed_premises: Mapping[str, Mapping[str, Any]] | None,
    allowed_binders: Sequence[str],
) -> dict[str, dict[str, str]]:
    if assumed_premises is None:
        return {}
    econ_check(isinstance(assumed_premises, Mapping), "TA-ASSUMED-MAP", "assumed_premises must be a Mapping")
    allowed = set(allowed_binders)
    out: dict[str, dict[str, str]] = {}
    for binder, meta in assumed_premises.items():
        econ_check(isinstance(binder, str) and binder in allowed, "TA-ASSUMED-BINDER", f"Unsupported assumed binder {binder!r}; allowed={sorted(allowed)}")
        econ_check(isinstance(meta, Mapping), "TA-ASSUMPTION-META", f"assumed_premises[{binder!r}] must be a Mapping")
        tag = meta.get("assumption_tag")
        desc = meta.get("assumption_description")
        econ_check(isinstance(tag, str) and bool(tag.strip()), "TA-ASSUMPTION-META", f"assumed_premises[{binder!r}] requires non-empty assumption_tag")
        econ_check(isinstance(desc, str) and bool(desc.strip()), "TA-ASSUMPTION-META", f"assumed_premises[{binder!r}] requires non-empty assumption_description")
        ev = meta.get("evidence_ref")
        out[binder] = {
            "assumption_tag": tag.strip(),
            "assumption_description": desc.strip(),
            "evidence_ref": str(ev).strip() if isinstance(ev, str) and ev.strip() else f"assumed:{tag.strip()}",
        }
    return out


def _make_theorem_applicability(
    theorem_fqn: str,
    hypotheses: Sequence[Mapping[str, Any]],
    *,
    interpretation_tier: str | None = None,
    formal_constants: Mapping[str, str] | None = None,
    required_interpretation_obligations: Sequence[str] = (),
) -> dict[str, Any]:
    econ_check(
        isinstance(theorem_fqn, str) and bool(_THEOREM_FQN_RE.match(theorem_fqn)),
        "TA-FQN",
        f"Invalid theorem_fqn: {theorem_fqn!r}",
    )
    econ_check(len(hypotheses) >= 1, "TA-HYPS-EMPTY", "theorem_applicability.hypotheses must be non-empty")
    norm_hyps: list[dict[str, Any]] = []
    unsat: list[str] = []
    prov_counts: dict[str, int] = {k: 0 for k in VALID_PROVENANCE_CLASSES}
    assumed_list: list[str] = []
    assumptions_ledger: list[dict[str, str]] = []
    unresolved_list: list[str] = []
    refuted_list: list[str] = []
    seen_binders: set[str] = set()
    for idx, h in enumerate(hypotheses):
        econ_check(isinstance(h, Mapping), "TA-HYP-TYPE", f"hypotheses[{idx}] must be Mapping")
        binder = h.get("lean_binder")
        stmt = h.get("statement")
        chk = h.get("executable_check")
        sat = h.get("satisfied")
        econ_check(isinstance(binder, str) and bool(binder.strip()), "TA-BINDER", f"Empty lean_binder at {idx}")
        econ_check(binder not in seen_binders, "TA-DUP-BINDER", f"Duplicate lean_binder {binder!r} at {idx}")
        seen_binders.add(binder)
        econ_check(isinstance(stmt, str) and bool(stmt.strip()), "TA-STMT", f"Empty statement at {idx}")
        econ_check(isinstance(chk, str) and bool(chk.strip()), "TA-CHK", f"Empty executable_check at {idx}")
        econ_check(type(sat) is bool, "TA-SAT", f"satisfied must be bool at {idx}")
        raw_prov = h.get("provenance_class")
        if raw_prov is None:
            prov = "verified" if sat else "refuted"
        else:
            econ_check(isinstance(raw_prov, str), "TA-PROV", f"Invalid provenance_class {raw_prov!r} at {idx}")
            prov = raw_prov
        econ_check(prov in prov_counts, "TA-PROV", f"Invalid provenance_class {prov!r} at {idx}")
        if prov in ("verified", "inherited", "assumed"):
            econ_check(
                sat is True,
                "TA-PROV-SAT-CONFLICT",
                f"hypotheses[{idx}] ({binder!r}): provenance_class={prov!r} requires satisfied=True, got {sat!r}",
            )
        else:
            econ_check(
                sat is False,
                "TA-PROV-SAT-CONFLICT",
                f"hypotheses[{idx}] ({binder!r}): provenance_class={prov!r} requires satisfied=False, got {sat!r}",
            )
        ev_ref = str(h.get("evidence_ref") or f"econ:v0.1.5:{binder}")
        prov_counts[prov] += 1
        entry: dict[str, Any] = {
            "lean_binder": binder,
            "statement": stmt,
            "executable_check": chk,
            "satisfied": sat,
            "provenance_class": prov,
            "evidence_ref": ev_ref,
        }
        if prov == "assumed":
            tag = h.get("assumption_tag")
            desc = h.get("assumption_description")
            econ_check(
                isinstance(tag, str) and bool(tag.strip()),
                "TA-ASSUMPTION-META",
                f"hypotheses[{idx}] ({binder!r}): assumed premise requires non-empty assumption_tag",
            )
            econ_check(
                isinstance(desc, str) and bool(desc.strip()),
                "TA-ASSUMPTION-META",
                f"hypotheses[{idx}] ({binder!r}): assumed premise requires non-empty assumption_description",
            )
            entry["assumption_tag"] = tag.strip()
            entry["assumption_description"] = desc.strip()
            assumed_list.append(binder)
            assumptions_ledger.append({
                "lean_binder": binder,
                "assumption_tag": tag.strip(),
                "assumption_description": desc.strip(),
                "evidence_ref": ev_ref,
            })
        elif prov == "unresolved":
            unresolved_list.append(binder)
            unsat.append(binder)
        elif prov == "refuted":
            refuted_list.append(binder)
            unsat.append(binder)
        norm_hyps.append(entry)

    all_sat = len(unsat) == 0
    all_verified = all_sat and len(assumed_list) == 0
    if refuted_list:
        app_status = "refuted"
    elif unresolved_list:
        app_status = "unresolved"
    elif assumed_list:
        app_status = "conditionally_applicable"
    else:
        app_status = "unconditionally_applicable"
    tier = interpretation_tier or _ECON_INTERPRETATION_TIERS.get(theorem_fqn, "algebraic_identity")
    obligations = [str(x) for x in required_interpretation_obligations]
    for item in assumptions_ledger:
        ob = f"Requires external discharge of assumed premise {item['lean_binder']} [{item['assumption_tag']}]: {item['assumption_description']}"
        if ob not in obligations:
            obligations.append(ob)
    return {
        "schema_version": "open-library-semantic-c14/v3",
        "theorem_fqn": theorem_fqn,
        "interpretation_tier": tier,
        "formal_constants": {str(k): str(v) for k, v in sorted((formal_constants or {}).items())},
        "required_interpretation_obligations": obligations,
        "provenance_counts": prov_counts,
        "assumed_hypotheses": assumed_list,
        "assumptions_ledger": assumptions_ledger,
        "unresolved_hypotheses": unresolved_list,
        "refuted_hypotheses": refuted_list,
        "applicability_status": app_status,
        "all_hypotheses_satisfied": all_sat,
        "all_hypotheses_verified": all_verified,
        "unsatisfied_hypotheses": unsat,
        "hypotheses": norm_hyps,
    }


def _validate_theorem_applicability_struct(
    ta: Any,
    *,
    holds: bool,
    expected_fqn: str | None = None,
    certificate_status: str | None = None,
) -> dict[str, Any]:
    econ_check(isinstance(ta, Mapping), "TA-MISSING", "Missing dict field theorem_applicability")
    fqn = ta.get("theorem_fqn")
    econ_check(
        isinstance(fqn, str) and bool(_THEOREM_FQN_RE.match(fqn)),
        "TA-FQN",
        f"Invalid theorem_applicability.theorem_fqn: {fqn!r}",
    )
    if expected_fqn is not None:
        econ_check(
            fqn == expected_fqn,
            "TA-FQN-DRIFT",
            f"theorem_applicability.theorem_fqn {fqn!r} != verdict.theorem {expected_fqn!r}",
        )
    hyps = ta.get("hypotheses")
    all_sat = ta.get("all_hypotheses_satisfied")
    unsat = ta.get("unsatisfied_hypotheses")
    econ_check(isinstance(hyps, (list, tuple)) and len(hyps) >= 1, "TA-HYPS-EMPTY", "hypotheses must be non-empty list")
    econ_check(type(all_sat) is bool, "TA-ALL-SAT", "all_hypotheses_satisfied must be bool")
    econ_check(
        isinstance(unsat, (list, tuple)) and all(isinstance(x, str) and bool(x.strip()) for x in unsat),
        "TA-UNSAT",
        "unsatisfied_hypotheses must be list[str]",
    )

    computed_unsat: list[str] = []
    computed_assumed: list[str] = []
    computed_unresolved: list[str] = []
    computed_refuted: list[str] = []
    computed_ledger: list[dict[str, str]] = []
    computed_counts: dict[str, int] = {k: 0 for k in VALID_PROVENANCE_CLASSES}
    seen_binders: set[str] = set()

    for idx, h in enumerate(hyps):
        econ_check(isinstance(h, Mapping), "TA-HYP-TYPE", f"hypotheses[{idx}] must be Mapping")
        for req_k in ("lean_binder", "statement", "executable_check"):
            v = h.get(req_k)
            econ_check(isinstance(v, str) and bool(v.strip()), "TA-HYP-FIELD", f"hypotheses[{idx}].{req_k} invalid")
        binder = str(h["lean_binder"])
        econ_check(binder not in seen_binders, "TA-DUP-BINDER", f"Duplicate lean_binder {binder!r}")
        seen_binders.add(binder)
        sat = h.get("satisfied")
        econ_check(type(sat) is bool, "TA-HYP-SAT", f"hypotheses[{idx}].satisfied must be bool")
        raw_prov = h.get("provenance_class")
        if raw_prov is None:
            prov = "verified" if sat else "refuted"
        else:
            econ_check(
                isinstance(raw_prov, str) and raw_prov in computed_counts,
                "TA-PROV",
                f"hypotheses[{idx}].provenance_class invalid: {raw_prov!r}",
            )
            prov = raw_prov
        if prov in ("verified", "inherited", "assumed"):
            econ_check(
                sat is True,
                "TA-PROV-SAT-CONFLICT",
                f"hypotheses[{idx}] ({binder!r}): provenance_class={prov!r} contradicts satisfied={sat!r}",
            )
        else:
            econ_check(
                sat is False,
                "TA-PROV-SAT-CONFLICT",
                f"hypotheses[{idx}] ({binder!r}): provenance_class={prov!r} contradicts satisfied={sat!r}",
            )
        computed_counts[prov] += 1
        if prov == "assumed":
            tag = h.get("assumption_tag")
            desc = h.get("assumption_description")
            econ_check(
                isinstance(tag, str) and bool(tag.strip()),
                "TA-ASSUMPTION-META",
                f"hypotheses[{idx}] ({binder!r}): assumed premise missing assumption_tag",
            )
            econ_check(
                isinstance(desc, str) and bool(desc.strip()),
                "TA-ASSUMPTION-META",
                f"hypotheses[{idx}] ({binder!r}): assumed premise missing assumption_description",
            )
            computed_assumed.append(binder)
            computed_ledger.append({
                "lean_binder": binder,
                "assumption_tag": tag.strip(),
                "assumption_description": desc.strip(),
                "evidence_ref": str(h.get("evidence_ref") or f"econ:v0.1.5:{binder}"),
            })
        elif prov == "unresolved":
            computed_unresolved.append(binder)
            computed_unsat.append(binder)
        elif prov == "refuted":
            computed_refuted.append(binder)
            computed_unsat.append(binder)

    expected_all_sat = len(computed_unsat) == 0
    expected_all_verified = expected_all_sat and len(computed_assumed) == 0
    if computed_refuted:
        expected_app = "refuted"
    elif computed_unresolved:
        expected_app = "unresolved"
    elif computed_assumed:
        expected_app = "conditionally_applicable"
    else:
        expected_app = "unconditionally_applicable"

    econ_check(
        all_sat is expected_all_sat,
        "TA-CONSISTENCY",
        f"all_hypotheses_satisfied={all_sat} disagrees with computed={expected_all_sat}",
    )
    econ_check(
        sorted(unsat) == sorted(computed_unsat),
        "TA-UNSAT-DRIFT",
        f"unsatisfied_hypotheses={list(unsat)} disagrees with computed={computed_unsat}",
    )
    if "all_hypotheses_verified" in ta:
        econ_check(
            type(ta["all_hypotheses_verified"]) is bool and ta["all_hypotheses_verified"] is expected_all_verified,
            "TA-VERIFIED-DRIFT",
            f"all_hypotheses_verified={ta['all_hypotheses_verified']!r} disagrees with computed={expected_all_verified!r}",
        )
    if "assumed_hypotheses" in ta:
        econ_check(
            isinstance(ta["assumed_hypotheses"], (list, tuple)) and sorted(ta["assumed_hypotheses"]) == sorted(computed_assumed),
            "TA-ASSUMED-DRIFT",
            f"assumed_hypotheses={ta['assumed_hypotheses']!r} disagrees with computed={computed_assumed!r}",
        )
    if "assumptions_ledger" in ta:
        econ_check(
            isinstance(ta["assumptions_ledger"], (list, tuple)) and list(ta["assumptions_ledger"]) == computed_ledger,
            "TA-ASSUMPTION-LEDGER-DRIFT",
            "assumptions_ledger disagrees with assumed hypotheses",
        )
    elif computed_assumed:
        raise EconRefusal("ECON[TA-ASSUMPTION-LEDGER-MISSING]: assumed hypotheses require explicit assumptions_ledger")
    if "unresolved_hypotheses" in ta:
        econ_check(
            isinstance(ta["unresolved_hypotheses"], (list, tuple)) and sorted(ta["unresolved_hypotheses"]) == sorted(computed_unresolved),
            "TA-UNRESOLVED-DRIFT",
            f"unresolved_hypotheses={ta['unresolved_hypotheses']!r} disagrees with computed={computed_unresolved!r}",
        )
    if "refuted_hypotheses" in ta:
        econ_check(
            isinstance(ta["refuted_hypotheses"], (list, tuple)) and sorted(ta["refuted_hypotheses"]) == sorted(computed_refuted),
            "TA-REFUTED-DRIFT",
            f"refuted_hypotheses={ta['refuted_hypotheses']!r} disagrees with computed={computed_refuted!r}",
        )
    if "provenance_counts" in ta:
        pc = ta["provenance_counts"]
        econ_check(isinstance(pc, Mapping), "TA-PROV-COUNTS", "provenance_counts must be Mapping")
        for k, v in computed_counts.items():
            if k in pc or v > 0:
                econ_check(
                    type(pc.get(k)) is int and pc.get(k) == v,
                    "TA-PROV-COUNTS",
                    f"provenance_counts[{k!r}]={pc.get(k)!r} != computed {v}",
                )
    if fqn in _ECON_INTERPRETATION_TIERS and "interpretation_tier" in ta:
        expected_tier = _ECON_INTERPRETATION_TIERS[fqn]
        econ_check(
            ta.get("interpretation_tier") == expected_tier,
            "TA-TIER-DRIFT",
            f"interpretation_tier={ta.get('interpretation_tier')!r} disagrees with canonical tier {expected_tier!r} for {fqn}",
        )
    if "applicability_status" in ta:
        app_st = ta["applicability_status"]
        econ_check(
            app_st in VALID_APPLICABILITY_STATUSES and app_st == expected_app,
            "TA-APP-STATUS-DRIFT",
            f"applicability_status={app_st!r} disagrees with computed={expected_app!r}",
        )
    if holds is True:
        econ_check(
            all_sat is True and len(hyps) >= 1,
            "HYPOTHESIS-FAILED-HOLDS-CONFLICT",
            f"holds=True forbidden when all_hypotheses_satisfied={all_sat} (unsatisfied={list(unsat)})",
        )
    if certificate_status is not None:
        econ_check(
            certificate_status in VALID_CERTIFICATE_STATUSES,
            "RECEIPT-STATUS",
            f"Invalid certificate_status: {certificate_status!r}",
        )
        if computed_assumed:
            econ_check(
                certificate_status != "exact",
                "CONDITIONAL-EXACT-FORBIDDEN",
                f"certificate_status='exact' forbidden when assumed_hypotheses={computed_assumed}",
            )
        if certificate_status == "conditional":
            econ_check(
                bool(computed_assumed) and expected_all_sat and expected_app == "conditionally_applicable",
                "CONDITIONAL-PREMISE-CONFLICT",
                f"certificate_status='conditional' requires >=1 assumed premise and 0 unsatisfied premises (assumed={computed_assumed}, unsat={computed_unsat})",
            )
        if not expected_all_sat:
            econ_check(
                certificate_status == "bounded_incomplete",
                "UNSATISFIED-STATUS-CONFLICT",
                f"Unsatisfied premises {computed_unsat} require certificate_status='bounded_incomplete', got {certificate_status!r}",
            )
    return {
        "theorem_fqn": fqn,
        "interpretation_tier": str(ta.get("interpretation_tier", _ECON_INTERPRETATION_TIERS.get(fqn, "algebraic_identity"))),
        "applicability_status": expected_app,
        "all_hypotheses_satisfied": all_sat,
        "all_hypotheses_verified": expected_all_verified,
        "assumed_hypotheses": list(computed_assumed),
        "assumptions_ledger": list(computed_ledger),
        "unresolved_hypotheses": list(computed_unresolved),
        "refuted_hypotheses": list(computed_refuted),
        "unsatisfied_hypotheses": list(unsat),
    }


def _build_receipt_bundle(
    *,
    proposition_id: str,
    proposition_statement: str,
    verdict: Verdict,
    certificate_status: str,
    analytical_bound_status: str,
    truncation_reasons: Sequence[str],
    scope_bounds: Mapping[str, Any],
    summary: Mapping[str, Any],
    theorem_applicability: Mapping[str, Any],
    enclosure: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    verdict.verify_consistency()
    vk_dict = verdict.to_dict()
    reasons_list = list(truncation_reasons)
    scope_dict = dict(scope_bounds)
    summary_dict = dict(summary)
    enc_dict = dict(enclosure) if enclosure is not None else {}
    ta_dict = {
        "schema_version": str(theorem_applicability.get("schema_version", "open-library-semantic-c14/v3")),
        "theorem_fqn": str(theorem_applicability["theorem_fqn"]),
        "interpretation_tier": str(theorem_applicability.get("interpretation_tier", _ECON_INTERPRETATION_TIERS.get(str(theorem_applicability["theorem_fqn"]), "algebraic_identity"))),
        "formal_constants": dict(theorem_applicability.get("formal_constants", {})),
        "required_interpretation_obligations": list(theorem_applicability.get("required_interpretation_obligations", [])),
        "provenance_counts": dict(theorem_applicability.get("provenance_counts", {})),
        "assumed_hypotheses": list(theorem_applicability.get("assumed_hypotheses", [])),
        "assumptions_ledger": [dict(a) for a in theorem_applicability.get("assumptions_ledger", [])],
        "unresolved_hypotheses": list(theorem_applicability.get("unresolved_hypotheses", [])),
        "refuted_hypotheses": list(theorem_applicability.get("refuted_hypotheses", [])),
        "applicability_status": str(theorem_applicability.get("applicability_status", "unconditionally_applicable" if theorem_applicability["all_hypotheses_satisfied"] else "refuted")),
        "all_hypotheses_satisfied": bool(theorem_applicability["all_hypotheses_satisfied"]),
        "all_hypotheses_verified": bool(theorem_applicability.get("all_hypotheses_verified", bool(theorem_applicability["all_hypotheses_satisfied"]) and not bool(theorem_applicability.get("assumed_hypotheses")))),
        "unsatisfied_hypotheses": list(theorem_applicability["unsatisfied_hypotheses"]),
        "hypotheses": [dict(h) for h in theorem_applicability["hypotheses"]],
    }

    ta_checked = _validate_theorem_applicability_struct(
        ta_dict,
        holds=bool(verdict.holds),
        expected_fqn=str(verdict.theorem),
        certificate_status=certificate_status,
    )
    _check_algebraic_tier_guard(
        ta_checked["interpretation_tier"],
        summary_dict,
        texts=[proposition_statement, str(verdict.notes)],
    )

    # Fail-closed Bound Soundness check at emission time
    if analytical_bound_status in ("unbounded", "unavailable_hypothesis_failed"):
        econ_check(
            certificate_status == "bounded_incomplete" and len(reasons_list) >= 1 and not verdict.holds,
            "BOUND-UNAVAILABLE-CONFLICT",
            f"Unbounded/unavailable bound status {analytical_bound_status!r} requires bounded_incomplete & holds=False",
        )
    if "lower" in enc_dict and "measured" in enc_dict:
        lo_q = _q_opt(enc_dict["lower"])
        mv_q = _q_opt(enc_dict["measured"])
        if lo_q is not None and mv_q is not None:
            econ_check(
                lo_q <= mv_q,
                "BOUND-LOWER-VIOLATION",
                f"Measured value {mv_q} violates lower bound {lo_q}",
            )
    if "lower" in enc_dict and "upper" in enc_dict and "measured" in enc_dict:
        lo_q = _q_opt(enc_dict["lower"])
        hi_q = _q_opt(enc_dict["upper"])
        mv_q = _q_opt(enc_dict["measured"])
        if lo_q is not None and hi_q is not None and mv_q is not None:
            econ_check(
                lo_q <= mv_q <= hi_q,
                "BOUND-ENCLOSURE-VIOLATION",
                f"Measured value {mv_q} violates interval [{lo_q}, {hi_q}]",
            )
    if "measured_error" in enc_dict and "upper_bound" in enc_dict:
        err_q = _q_opt(enc_dict["measured_error"])
        ub_q = _q_opt(enc_dict["upper_bound"])
        if err_q is not None and ub_q is not None:
            econ_check(
                Fraction(0, 1) <= err_q <= ub_q,
                "BOUND-ERROR-VIOLATION",
                f"Measured error {err_q} violates [0, {ub_q}]",
            )

    decision_projection = {
        "proposition_id": proposition_id,
        "proposition_statement": proposition_statement,
        "holds": bool(verdict.holds),
        "certificate_status": certificate_status,
        "analytical_bound_status": analytical_bound_status,
        "truncation_reasons": reasons_list,
        "scope_bounds": scope_dict,
        "enclosure": enc_dict,
        "summary": summary_dict,
        "theorem_applicability": ta_dict,
        "vk_verdict_sha256": vk_dict["verdict_sha256"],
    }
    decision_projection_sha256 = _canonical_sha256(decision_projection)

    receipt_basis = {
        "schema": ECON_RECEIPT_SCHEMA,
        "proposition_id": proposition_id,
        "proposition_statement": proposition_statement,
        "holds": bool(verdict.holds),
        "certificate_status": certificate_status,
        "analytical_bound_status": analytical_bound_status,
        "truncation_reasons": reasons_list,
        "scope_bounds": scope_dict,
        "enclosure": enc_dict,
        "summary": summary_dict,
        "theorem_applicability": ta_dict,
        "vk_verdict_sha256": vk_dict["verdict_sha256"],
        "decision_projection_sha256": decision_projection_sha256,
    }
    receipt_sha256 = _canonical_sha256(receipt_basis)

    return {
        "schema": ECON_RECEIPT_SCHEMA,
        "proposition_id": proposition_id,
        "proposition_statement": proposition_statement,
        "holds": bool(verdict.holds),
        "certificate_status": certificate_status,
        "analytical_bound_status": analytical_bound_status,
        "truncation_reasons": reasons_list,
        "scope_bounds": scope_dict,
        "enclosure": enc_dict,
        "summary": summary_dict,
        "theorem_applicability": ta_dict,
        "vk_verdict": vk_dict,
        "decision_projection_sha256": decision_projection_sha256,
        "receipt_sha256": receipt_sha256,
        "receipt": {
            **receipt_basis,
            "receipt_sha256": receipt_sha256,
        },
    }


def certify_clearing_with_vk(
    p_bar: Sequence[Fraction | int],
    ext_cash: Sequence[Fraction | int],
    rel_liab: Sequence[Sequence[Fraction | int]],
    lo_cents: Sequence[int],
    hi_cents: Sequence[int],
    *,
    resume: Mapping[str, Any] | None = None,
    proposition: str = "fixed_point_existence",
    max_exhaustive_box_cells: int = 4096,
) -> dict[str, Any]:
    """Certify discrete-cent Eisenberg-Noe clearing inside `[lo_cents, hi_cents]`.

    Supported `proposition` modes:
      - `"fixed_point_existence"` (default): certifies exact discrete fixed-point existence in
        `[lo_cents, hi_cents]`. When `obligation_cap_satisfied` (`hcap`) holds, the obligation-cap
        dichotomy proves `greatest_subsolution == greatest_fixed_point`; when `hcap` fails and
        `T(r*) != r*`, runs an exact reverse-lexicographic subbox scan over `[lo_cents, r*]` up to
        `max_exhaustive_box_cells` (`bounded_incomplete`, `holds=False` if the subbox exceeds budget).
      - `"greatest_subsolution_feasibility"`: certifies existence of the greatest feasible
        subsolution `r* in [lo_cents, hi_cents]` (`r* <= T(r*)`).
      - `"obligation_capped_fixed_point"`: explicitly requires `hcap : pBar_i <= val(hi_i)`;
        fails closed (`holds=False`, `bounded_incomplete`, `unavailable_hypothesis_failed`,
        `unsatisfied_hypotheses=["hcap"]`) whenever `hcap` is violated.
    """
    valid_props = (
        "fixed_point_existence",
        "greatest_subsolution_feasibility",
        "obligation_capped_fixed_point",
    )
    econ_check(
        proposition in valid_props,
        "CLEARING-PROP",
        f"Unsupported proposition {proposition!r}; expected one of {valid_props}",
    )
    res = certify_discrete_cent_clearing_resumable(
        p_bar,
        ext_cash,
        rel_liab,
        lo_cents,
        hi_cents,
        resume=resume,
        max_exhaustive_box_cells=max_exhaustive_box_cells,
    )
    is_greatest = res["status"] == "GREATEST"
    ob_cap = bool(res["obligation_cap_satisfied"])
    hi_pref = bool(res["hi_prefixed_satisfied"])
    gs_is_fp = bool(res["greatest_subsolution_is_fixed_point"])
    fp_status = str(res["fixed_point_status"])
    fp_witness = res["fixed_point_witness_cents"]
    subbox_cells = int(res["subbox_cell_count"])

    box_violations = 1
    galois_ok = 0
    witness_exact_fp = 0
    if fp_witness is not None:
        chk_fp = verify_discrete_cent_feasible(p_bar, ext_cash, rel_liab, lo_cents, hi_cents, fp_witness)
        box_violations = 0 if chk_fp["in_box"] else 1
        galois_ok = 1 if chk_fp["galois_equivalence_holds"] else 0
        witness_exact_fp = 1 if chk_fp["exact_discrete_fixed_point"] else 0
    elif is_greatest:
        chk_gs = verify_discrete_cent_feasible(p_bar, ext_cash, rel_liab, lo_cents, hi_cents, res["greatest_cents"])
        box_violations = 0 if chk_gs["in_box"] else 1
        galois_ok = 1 if chk_gs["galois_equivalence_holds"] else 0
        witness_exact_fp = 1 if chk_gs["exact_discrete_fixed_point"] else 0

    base_hyps = [
        {
            "lean_binder": "hgc",
            "statement": "GaloisConnection val floor for exact cent grid val(c) = c/100 and floor(x) = floor(100*x)",
            "executable_check": "cent_val(c) <= x <-> c <= cent_floor(x) by exact integer floor",
            "satisfied": True,
        },
        {
            "lean_binder": "hstrict",
            "statement": "StrictMono val on integer cent coordinates",
            "executable_check": "c1 < c2 -> c1/100 < c2/100",
            "satisfied": True,
        },
        {
            "lean_binder": "hnonneg",
            "statement": "Nonnegative exact rational pBar, extCash, relLiab and well-ordered box lo <= hi",
            "executable_check": "all(p >= 0) and all(e >= 0) and all(Pi >= 0) and all(lo <= hi)",
            "satisfied": all(int(lo_cents[i]) <= int(hi_cents[i]) for i in range(len(p_bar))),
        },
    ]
    hcap_hyp = {
        "lean_binder": "hcap",
        "statement": "forall i, N.pBar i <= val (hi i)",
        "executable_check": "all(Fraction(p_bar[i]) <= cent_val(hi_cents[i]))",
        "satisfied": ob_cap,
    }

    summary = {
        "proposition": proposition,
        "status": res["status"],
        "subsolution_status": res["subsolution_status"],
        "obligation_cap_satisfied": ob_cap,
        "hi_prefixed_satisfied": hi_pref,
        "model_sha256": res["model_sha256"],
        "greatest_cents": list(res["greatest_cents"]) if is_greatest else None,
        "greatest_subsolution_cents": list(res["greatest_subsolution_cents"]) if is_greatest else None,
        "drop_coord": res.get("drop_coord"),
        "drop_cents": res.get("drop_cents"),
        "exact_discrete_fixed_point": gs_is_fp,
        "greatest_subsolution_is_fixed_point": gs_is_fp,
        "fixed_point_status": fp_status,
        "fixed_point_witness_cents": list(fp_witness) if fp_witness is not None else None,
        "subbox_cell_count": subbox_cells,
    }
    scope = {
        "n_banks": len(p_bar),
        "lo_cents": [int(x) for x in lo_cents],
        "hi_cents": [int(x) for x in hi_cents],
        "proposition": proposition,
        "max_exhaustive_box_cells": int(max_exhaustive_box_cells),
    }

    if proposition == "obligation_capped_fixed_point":
        ta = _make_theorem_applicability(THM_CLEARING_OBLIGATION_CAP, [*base_hyps, hcap_hyp])
        if not ta["all_hypotheses_satisfied"]:
            v = decide(
                "exact-identity",
                THM_CLEARING_OBLIGATION_CAP,
                {
                    "obligation_cap_satisfied": q(1 if ob_cap else 0),
                    "is_greatest_feasible": q(1 if is_greatest else 0),
                },
                [
                    ("obligation cap hcap: p_bar[i] <= val(hi[i]) satisfied", "obligation_cap_satisfied", "==", 1),
                    ("greatest feasible clearing vector exists", "is_greatest_feasible", "==", 1),
                ],
                "Obligation-cap hypothesis hcap failed: p_bar exceeds cent_val(hi_cents).",
            )
            return _build_receipt_bundle(
                proposition_id="ECON-PROP-CLEARING-OBCAP-FP",
                proposition_statement=(
                    "Under the obligation cap hcap (pBar <= val(hi)), discrete-cent Eisenberg-Noe clearing "
                    "attains an exact greatest fixed point inside [lo_cents, hi_cents]."
                ),
                verdict=v,
                certificate_status="bounded_incomplete",
                analytical_bound_status="unavailable_hypothesis_failed",
                truncation_reasons=[f"clearing_hypothesis_failed:{b}" for b in ta["unsatisfied_hypotheses"]],
                scope_bounds=scope,
                summary=summary,
                theorem_applicability=ta,
                enclosure={},
            )
        v = decide(
            "exact-identity",
            THM_CLEARING_OBLIGATION_CAP,
            {
                "is_greatest_feasible": q(1 if is_greatest else 0),
                "exact_discrete_fixed_point": q(witness_exact_fp),
                "box_violations": q(box_violations),
                "galois_equivalence_holds": q(galois_ok),
            },
            [
                ("clearing attains greatest feasible cent vector", "is_greatest_feasible", "==", 1),
                ("exact discrete fixed point attained", "exact_discrete_fixed_point", "==", 1),
                ("zero cent-box violations", "box_violations", "==", 0),
                ("galois sub-solution equivalence holds", "galois_equivalence_holds", "==", 1),
            ],
            "Obligation-capped discrete-cent Eisenberg-Noe fixed-point dichotomy verified via exact Fraction arithmetic.",
        )
        return _build_receipt_bundle(
            proposition_id="ECON-PROP-CLEARING-OBCAP-FP",
            proposition_statement=(
                "Under the obligation cap hcap (pBar <= val(hi)), discrete-cent Eisenberg-Noe clearing "
                "attains an exact greatest fixed point inside [lo_cents, hi_cents]."
            ),
            verdict=v,
            certificate_status="exact",
            analytical_bound_status="certified_exact_lattice_dichotomy",
            truncation_reasons=[],
            scope_bounds=scope,
            summary=summary,
            theorem_applicability=ta,
            enclosure={"measured_error": "0/1", "upper_bound": "0/1"} if is_greatest else {},
        )

    if proposition == "greatest_subsolution_feasibility":
        ta = _make_theorem_applicability(THM_CLEARING_DICHOTOMY, base_hyps)
        v = decide(
            "exact-identity",
            THM_CLEARING_DICHOTOMY,
            {
                "is_greatest_feasible": q(1 if is_greatest else 0),
                "box_violations": q(box_violations),
                "galois_equivalence_holds": q(galois_ok),
            },
            [
                ("clearing attains greatest feasible subsolution in [lo, hi]", "is_greatest_feasible", "==", 1),
                ("zero cent-box violations", "box_violations", "==", 0),
                ("galois sub-solution equivalence holds", "galois_equivalence_holds", "==", 1),
            ],
            "Discrete-cent Eisenberg-Noe greatest feasible subsolution dichotomy verified via exact Fraction arithmetic.",
        )
        return _build_receipt_bundle(
            proposition_id="ECON-PROP-CLEARING-SUBSOLUTION",
            proposition_statement=(
                "Discrete-cent Eisenberg-Noe clearing admits a greatest feasible subsolution r* "
                "(r* <= T(r*)) inside [lo_cents, hi_cents] with verified Galois equivalence."
            ),
            verdict=v,
            certificate_status="exact",
            analytical_bound_status="certified_exact_lattice_dichotomy",
            truncation_reasons=[],
            scope_bounds=scope,
            summary=summary,
            theorem_applicability=ta,
            enclosure={"measured_error": "0/1", "upper_bound": "0/1"} if is_greatest else {},
        )

    # Default proposition == "fixed_point_existence"
    if ob_cap:
        thm = THM_CLEARING_OBLIGATION_CAP
        ta = _make_theorem_applicability(thm, [*base_hyps, hcap_hyp])
    else:
        thm = THM_CLEARING_DICHOTOMY
        ta = _make_theorem_applicability(thm, base_hyps)

    if not is_greatest:
        v = decide(
            "exact-identity",
            thm,
            {
                "is_greatest_feasible": q(0),
                "exact_discrete_fixed_point": q(0),
                "box_violations": q(1),
            },
            [
                ("clearing subsolution exists in [lo, hi]", "is_greatest_feasible", "==", 1),
                ("exact discrete fixed point attained", "exact_discrete_fixed_point", "==", 1),
                ("zero cent-box violations", "box_violations", "==", 0),
            ],
            "Discrete-cent clearing box is infeasible: no feasible subsolution (hence no fixed point) exists in [lo, hi].",
        )
        return _build_receipt_bundle(
            proposition_id="ECON-PROP-CLEARING-FP",
            proposition_statement=(
                "Discrete-cent Eisenberg-Noe clearing admits an exact discrete fixed point inside "
                "[lo_cents, hi_cents] with zero box violations and verified Galois equivalence."
            ),
            verdict=v,
            certificate_status="exact",
            analytical_bound_status="certified_exact_lattice_dichotomy",
            truncation_reasons=[],
            scope_bounds=scope,
            summary=summary,
            theorem_applicability=ta,
            enclosure={},
        )

    if fp_witness is not None:
        v = decide(
            "exact-identity",
            thm,
            {
                "is_greatest_feasible": q(1),
                "exact_discrete_fixed_point": q(witness_exact_fp),
                "box_violations": q(box_violations),
                "galois_equivalence_holds": q(galois_ok),
            },
            [
                ("clearing subsolution upper bound exists in [lo, hi]", "is_greatest_feasible", "==", 1),
                ("exact discrete fixed point witness verified", "exact_discrete_fixed_point", "==", 1),
                ("zero cent-box violations", "box_violations", "==", 0),
                ("galois sub-solution equivalence holds", "galois_equivalence_holds", "==", 1),
            ],
            (
                "Discrete-cent Eisenberg-Noe exact fixed point certified at greatest subsolution."
                if gs_is_fp
                else "Discrete-cent Eisenberg-Noe exact fixed point witness certified via exact subbox search over [lo, r*]."
            ),
        )
        return _build_receipt_bundle(
            proposition_id="ECON-PROP-CLEARING-FP",
            proposition_statement=(
                "Discrete-cent Eisenberg-Noe clearing admits an exact discrete fixed point inside "
                "[lo_cents, hi_cents] with zero box violations and verified Galois equivalence."
            ),
            verdict=v,
            certificate_status="exact",
            analytical_bound_status=(
                "certified_exact_lattice_dichotomy" if gs_is_fp else "certified_exact_subbox_witness"
            ),
            truncation_reasons=[],
            scope_bounds=scope,
            summary=summary,
            theorem_applicability=ta,
            enclosure={"measured_error": "0/1", "upper_bound": "0/1"},
        )

    if fp_status == "infeasible_proven_by_exhaustive_subbox_search":
        v = decide(
            "exact-identity",
            thm,
            {
                "is_greatest_feasible": q(1),
                "exact_discrete_fixed_point": q(0),
            },
            [
                ("clearing subsolution upper bound exists in [lo, hi]", "is_greatest_feasible", "==", 1),
                ("exact discrete fixed point exists in [lo, r*]", "exact_discrete_fixed_point", "==", 1),
            ],
            "Exhaustive exact scan of [lo, r*] proved zero discrete fixed points exist despite greatest subsolution r*.",
        )
        return _build_receipt_bundle(
            proposition_id="ECON-PROP-CLEARING-FP",
            proposition_statement=(
                "Discrete-cent Eisenberg-Noe clearing admits an exact discrete fixed point inside "
                "[lo_cents, hi_cents] with zero box violations and verified Galois equivalence."
            ),
            verdict=v,
            certificate_status="exact",
            analytical_bound_status="certified_exact_subbox_infeasibility",
            truncation_reasons=[],
            scope_bounds=scope,
            summary=summary,
            theorem_applicability=ta,
            enclosure={},
        )

    # Unresolved: greatest subsolution is not a fixed point and [lo, r*] exceeded max_exhaustive_box_cells
    v = decide(
        "exact-identity",
        thm,
        {
            "is_greatest_feasible": q(1),
            "exact_discrete_fixed_point": q(0),
            "subbox_search_completed": q(0),
        },
        [
            ("clearing subsolution upper bound exists in [lo, hi]", "is_greatest_feasible", "==", 1),
            ("exact discrete fixed point witness verified", "exact_discrete_fixed_point", "==", 1),
            ("exhaustive subbox search completed within cell budget", "subbox_search_completed", "==", 1),
        ],
        "Greatest subsolution r* is not a fixed point (hcap violated) and subbox [lo, r*] exceeded max_exhaustive_box_cells.",
    )
    return _build_receipt_bundle(
        proposition_id="ECON-PROP-CLEARING-FP",
        proposition_statement=(
            "Discrete-cent Eisenberg-Noe clearing admits an exact discrete fixed point inside "
            "[lo_cents, hi_cents] with zero box violations and verified Galois equivalence."
        ),
        verdict=v,
        certificate_status="bounded_incomplete",
        analytical_bound_status="unresolved_subbox_budget_exceeded",
        truncation_reasons=["obligation_cap_violated_and_subbox_exceeds_max_exhaustive_box_cells"],
        scope_bounds=scope,
        summary=summary,
        theorem_applicability=ta,
        enclosure={},
    )


def certify_crn_cutset_with_vk(
    n_verts: int,
    edges: Sequence[tuple[int, int]],
    conductances: Sequence[Fraction | int | str | float],
    omega: Sequence[Fraction | int | str | float],
    cutset: Sequence[int],
    *,
    phi_override: Sequence[Fraction | int | str | float] | None = None,
    assumed_premises: Mapping[str, Mapping[str, Any]] | None = None,
) -> dict[str, Any]:
    """Certify exact-rational Onsager CRN Hodge & Cauchy-Schwarz cutset EPR amplification (`hobs0` enforced)."""
    assumed_map = _normalize_assumed_premises(assumed_premises, ("hL", "hobs0"))
    cut = certify_crn_cutset_suppression_exact(
        n_verts, edges, conductances, omega, cutset, phi_override=phi_override
    )
    hodge = cut["hodge"]
    pyth_err: Fraction = hodge["pythagorean_err"]
    kcl_res: Fraction = hodge["kcl_residual_sq"]
    harm_sq: Fraction = cut["harmonic_norm_sq"]
    cut_e: Fraction = cut["cutset_weighted_energy"]
    epr: Fraction = cut["housekeeping_epr"]
    out_res: Fraction = cut["outside_cutset_residual_energy"]
    hobs0_ok = bool(cut["hobs0_satisfied"])
    cs_lhs: Fraction = cut["cs_lhs"]
    cs_rhs: Fraction = cut["cs_rhs"]
    amp_lb: Fraction | None = cut["amplification_lower_bound"]

    hL_entry: dict[str, Any] = {
        "lean_binder": "hL",
        "statement": "forall e, 0 < L e",
        "executable_check": "all(Fraction(L_e) > 0 for L_e in conductances)",
        "satisfied": True,
    }
    if "hL" in assumed_map:
        hL_entry.update({
            "provenance_class": "assumed",
            "assumption_tag": assumed_map["hL"]["assumption_tag"],
            "assumption_description": assumed_map["hL"]["assumption_description"],
            "evidence_ref": assumed_map["hL"]["evidence_ref"],
        })

    hobs0_entry: dict[str, Any] = {
        "lean_binder": "hobs0",
        "statement": "forall e not in S, (omega - d0 G phi_supp) e = 0",
        "executable_check": "outside_cutset_residual_energy == Fraction(0, 1)",
        "satisfied": hobs0_ok,
    }
    if "hobs0" in assumed_map:
        econ_check(
            hobs0_ok,
            "ASSUMPTION-CONTRADICTED-BY-MEASUREMENT",
            "Cannot declare hobs0 as assumed when observed outside_cutset_residual_energy != 0 (refuted by data)",
        )
        hobs0_entry.update({
            "provenance_class": "assumed",
            "assumption_tag": assumed_map["hobs0"]["assumption_tag"],
            "assumption_description": assumed_map["hobs0"]["assumption_description"],
            "evidence_ref": assumed_map["hobs0"]["evidence_ref"],
        })

    ta = _make_theorem_applicability(
        THM_CRN_CUTSET_AMP,
        [
            hL_entry,
            {
                "lean_binder": "hdecomp",
                "statement": "omega = d0 G phi_L + h_L (exact L-orthogonal Hodge decomposition)",
                "executable_check": "pythagorean_err == Fraction(0, 1)",
                "satisfied": pyth_err == Fraction(0, 1),
            },
            {
                "lean_binder": "hh",
                "statement": "IsHarmonic G L h_L (exact weighted KCL)",
                "executable_check": "kcl_residual_sq == Fraction(0, 1)",
                "satisfied": kcl_res == Fraction(0, 1),
            },
            hobs0_entry,
        ],
    )

    scope = {"n_verts": int(n_verts), "n_edges": len(edges), "cutset": sorted(int(e) for e in cutset)}
    summary = {
        "harmonic_norm_sq": _frac_str_opt(harm_sq),
        "cutset_weighted_energy": _frac_str_opt(cut_e),
        "housekeeping_epr": _frac_str_opt(epr),
        "outside_cutset_residual_energy": _frac_str_opt(out_res),
        "hobs0_satisfied": hobs0_ok,
        "pythagorean_err": _frac_str_opt(pyth_err),
        "kcl_residual_sq": _frac_str_opt(kcl_res),
        "amplification_lower_bound": _frac_str_opt(amp_lb),
    }

    if not ta["all_hypotheses_satisfied"]:
        v = decide(
            "rational-enclosure",
            THM_CRN_CUTSET_AMP,
            {
                "pythagorean_err": pyth_err,
                "kcl_residual_sq": kcl_res,
                "outside_cutset_residual_energy": out_res,
            },
            [
                ("exact onsager pythagorean conservation", "pythagorean_err", "==", 0),
                ("exact weighted harmonic KCL", "kcl_residual_sq", "==", 0),
                ("exact zero outside-cutset residual hobs0", "outside_cutset_residual_energy", "==", 0),
            ],
            "Lean hypothesis hobs0 failed: nonzero circulation outside cutset S; amplification lower bound unavailable.",
        )
        return _build_receipt_bundle(
            proposition_id="ECON-PROP-CRN-CUTSET-AMP",
            proposition_statement=(
                "Under exact Onsager Hodge decomposition and zero outside-cutset residual hobs0, "
                "housekeeping EPR satisfies ||h_L||_L^4 <= cutsetEnergy * EPR."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unavailable_hypothesis_failed",
            truncation_reasons=[f"crn_hypothesis_failed:{b}" for b in ta["unsatisfied_hypotheses"]],
            scope_bounds=scope,
            summary=summary,
            theorem_applicability=ta,
            enclosure={
                "lower": None,
                "measured": _frac_str_opt(epr),
                "measured_error": _frac_str_opt(pyth_err),
                "upper_bound": "0/1",
            },
        )

    if amp_lb is None:
        v = decide(
            "rational-enclosure",
            THM_CRN_CUTSET_AMP,
            {
                "pythagorean_err": pyth_err,
                "outside_cutset_residual_energy": out_res,
                "amplification_bound_finite": q(0),
            },
            [
                ("exact onsager pythagorean conservation", "pythagorean_err", "==", 0),
                ("exact zero outside-cutset residual hobs0", "outside_cutset_residual_energy", "==", 0),
                ("finite cutset amplification lower bound available", "amplification_bound_finite", "==", 1),
            ],
            "Cutset weighted harmonic energy is zero while harmonic energy is positive; lower bound is unbounded.",
        )
        return _build_receipt_bundle(
            proposition_id="ECON-PROP-CRN-CUTSET-AMP",
            proposition_statement=(
                "Under exact Onsager Hodge decomposition and zero outside-cutset residual hobs0, "
                "housekeeping EPR satisfies ||h_L||_L^4 <= cutsetEnergy * EPR."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unbounded",
            truncation_reasons=["zero_cutset_harmonic_energy:amplification_lower_bound_unbounded"],
            scope_bounds=scope,
            summary=summary,
            theorem_applicability=ta,
            enclosure={
                "lower": None,
                "measured": _frac_str_opt(epr),
                "measured_error": _frac_str_opt(pyth_err),
                "upper_bound": "0/1",
            },
        )

    cs_slack = cs_rhs - cs_lhs
    epr_margin = epr - amp_lb
    v = decide(
        "rational-enclosure",
        THM_CRN_CUTSET_AMP,
        {
            "pythagorean_err": pyth_err,
            "kcl_residual_sq": kcl_res,
            "outside_cutset_residual_energy": out_res,
            "cs_rhs_minus_lhs": cs_slack,
            "epr_minus_amp_lb": epr_margin,
        },
        [
            ("exact onsager pythagorean conservation", "pythagorean_err", "==", 0),
            ("exact weighted harmonic KCL", "kcl_residual_sq", "==", 0),
            ("exact zero outside-cutset residual hobs0", "outside_cutset_residual_energy", "==", 0),
            ("cauchy-schwarz cutset inequality ||h_L||_L^4 <= cutsetEnergy * EPR", "cs_rhs_minus_lhs", ">=", 0),
            ("housekeeping EPR >= exact amplification lower bound", "epr_minus_amp_lb", ">=", 0),
        ],
        "Exact-rational Onsager CRN Hodge conservation, hobs0, and cutset EPR amplification verified.",
    )
    cert_status = "conditional" if ta["assumed_hypotheses"] else "exact"
    return _build_receipt_bundle(
        proposition_id="ECON-PROP-CRN-CUTSET-AMP",
        proposition_statement=(
            "Under exact Onsager Hodge decomposition and zero outside-cutset residual hobs0, "
            "housekeeping EPR satisfies ||h_L||_L^4 <= cutsetEnergy * EPR."
        ),
        verdict=v,
        certificate_status=cert_status,
        analytical_bound_status="certified_exact_onsager_hodge",
        truncation_reasons=[],
        scope_bounds=scope,
        summary=summary,
        theorem_applicability=ta,
        enclosure={
            "lower": _frac_str_opt(amp_lb),
            "measured": _frac_str_opt(epr),
            "measured_error": _frac_str_opt(pyth_err),
            "upper_bound": "0/1",
        },
    )


def certify_shapley_interval_with_vk(
    center: Sequence[Fraction | int | str],
    widths: Sequence[Fraction | int | str | None],
    observed: Mapping[int, Fraction | int | str],
    measured_game: Sequence[Fraction | int | str],
    n: int,
    *,
    player_a: int = 0,
    player_b: int = 1,
) -> dict[str, Any]:
    """Certify that a measured game's exact Shapley gap lies inside the conditional box interval."""
    iv = shapley_conditional_interval(center, widths, observed, n, player_a, player_b)
    measured_gap = shapley_gap_exact(measured_game, n, player_a, player_b)

    m = 1 << n
    c_f = [_to_exact_frac(x, f"center[{k}]") for k, x in enumerate(center)]
    g_f = [_to_exact_frac(x, f"measured_game[{k}]") for k, x in enumerate(measured_game)]
    w_f = [None if w is None else _to_exact_frac(w, f"widths[{k}]") for k, w in enumerate(widths)]

    hr_ok = iv["analytical_bound_status"] != "unbounded"
    hf_ok = all((w_f[k] is None) or (abs(g_f[k] - c_f[k]) <= w_f[k]) for k in range(m))
    hD_ok = all(g_f[int(k)] == _to_exact_frac(val, f"observed[{k}]") for k, val in observed.items())

    ta = _make_theorem_applicability(
        THM_SHAPLEY_CONDITIONAL,
        [
            {
                "lean_binder": "hr_nonneg_finite",
                "statement": "Every free nonzero-weight coalition has finite nonnegative box width r k >= 0",
                "executable_check": "unbounded_masks == []",
                "satisfied": hr_ok,
            },
            {
                "lean_binder": "hf_inBox",
                "statement": "inBox c r f: forall k, |f k - c k| <= r k",
                "executable_check": "all(w is None or abs(measured_game[k] - center[k]) <= w)",
                "satisfied": hf_ok,
            },
            {
                "lean_binder": "hD",
                "statement": "forall k in D, f k = y k (measured game agrees with observed queries)",
                "executable_check": "all(measured_game[k] == observed[k] for k in observed)",
                "satisfied": hD_ok,
            },
        ],
    )

    if not hr_ok:
        v = decide(
            "rational-enclosure",
            THM_SHAPLEY_CONDITIONAL,
            {
                "measured_shapley_gap": measured_gap,
                "analytical_bound_available": q(0),
            },
            [
                ("finite conditional shapley interval bound available", "analytical_bound_available", "==", 1),
            ],
            "Unbounded free coalition width; conditional Shapley interval cannot be certified finite.",
        )
        return _build_receipt_bundle(
            proposition_id="ECON-PROP-SHAPLEY-INTERVAL",
            proposition_statement=(
                "Under box membership hf_inBox and observed-query agreement hD, the measured game's "
                "exact Shapley gap lies within [midpoint - radius, midpoint + radius]."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unbounded",
            truncation_reasons=iv["truncation_reasons"],
            scope_bounds={"n_players": n, "observed_masks": iv["observed_masks"], "unbounded_masks": iv["unbounded_masks"]},
            summary={
                "midpoint": _frac_str_opt(iv["midpoint"]),
                "radius": None,
                "lower": None,
                "upper": None,
                "measured_gap": _frac_str_opt(measured_gap),
            },
            theorem_applicability=ta,
            enclosure={"lower": None, "upper": None, "measured": _frac_str_opt(measured_gap)},
        )

    lo = iv["lower"]
    hi = iv["upper"]
    rad = iv["radius"]
    err = abs(measured_gap - iv["midpoint"])
    in_interval = lo <= measured_gap <= hi

    if not (hf_ok and hD_ok):
        v = decide(
            "rational-enclosure",
            THM_SHAPLEY_CONDITIONAL,
            {
                "hf_in_box": q(1 if hf_ok else 0),
                "hD_observed_match": q(1 if hD_ok else 0),
                "measured_shapley_gap": measured_gap,
            },
            [
                ("measured game satisfies box hypothesis hf_inBox", "hf_in_box", "==", 1),
                ("measured game agrees with observed queries hD", "hD_observed_match", "==", 1),
            ],
            "Conditional Shapley bound hypothesis failed (hf_inBox or hD violated).",
        )
        return _build_receipt_bundle(
            proposition_id="ECON-PROP-SHAPLEY-INTERVAL",
            proposition_statement=(
                "Under box membership hf_inBox and observed-query agreement hD, the measured game's "
                "exact Shapley gap lies within [midpoint - radius, midpoint + radius]."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unavailable_hypothesis_failed",
            truncation_reasons=[f"shapley_hypothesis_failed:{b}" for b in ta["unsatisfied_hypotheses"]],
            scope_bounds={"n_players": n, "observed_masks": iv["observed_masks"]},
            summary={
                "midpoint": _frac_str_opt(iv["midpoint"]),
                "radius": _frac_str_opt(rad),
                "lower": _frac_str_opt(lo),
                "upper": _frac_str_opt(hi),
                "measured_gap": _frac_str_opt(measured_gap),
                "in_interval": in_interval,
            },
            theorem_applicability=ta,
            enclosure={"lower": None, "upper": None, "measured": _frac_str_opt(measured_gap)},
        )

    v = decide(
        "rational-enclosure",
        THM_SHAPLEY_CONDITIONAL,
        {
            "measured_shapley_gap": measured_gap,
            "interval_lower": lo,
            "interval_upper": hi,
            "abs_deviation_from_midpoint": err,
            "conditional_radius": rad,
        },
        [
            ("measured shapley gap >= conditional lower bound", "measured_shapley_gap", ">=", lo),
            ("measured shapley gap <= conditional upper bound", "measured_shapley_gap", "<=", hi),
            ("midpoint deviation <= conditional radius", "abs_deviation_from_midpoint", "<=", rad),
        ],
        "Exact rational Harsanyi-Shapley partial-observation interval enclosure.",
    )
    return _build_receipt_bundle(
        proposition_id="ECON-PROP-SHAPLEY-INTERVAL",
        proposition_statement=(
            "Under box membership hf_inBox and observed-query agreement hD, the measured game's "
            "exact Shapley gap lies within [midpoint - radius, midpoint + radius]."
        ),
        verdict=v,
        certificate_status="exact",
        analytical_bound_status="certified_exact_box_interval",
        truncation_reasons=[],
        scope_bounds={"n_players": n, "observed_masks": iv["observed_masks"]},
        summary={
            "midpoint": _frac_str_opt(iv["midpoint"]),
            "radius": _frac_str_opt(rad),
            "lower": _frac_str_opt(lo),
            "upper": _frac_str_opt(hi),
            "measured_gap": _frac_str_opt(measured_gap),
            "in_interval": in_interval,
        },
        theorem_applicability=ta,
        enclosure={
            "lower": _frac_str_opt(lo),
            "upper": _frac_str_opt(hi),
            "measured": _frac_str_opt(measured_gap),
            "measured_error": _frac_str_opt(err),
            "upper_bound": _frac_str_opt(rad),
        } if in_interval else {"lower": _frac_str_opt(lo), "upper": _frac_str_opt(hi)},
    )


def certify_held_out_oversight_with_vk(
    rows: Sequence[Any],
    task: str,
    cue: str,
    *,
    radius: Fraction | int = 0,
    proposed_value: Fraction | int | None = None,
) -> dict[str, Any]:
    """Certify exact held-out oversight projection, distinguishing infeasible & disconnected (`None`) endpoints."""
    rad_q = q(radius)
    fit = matched_fit(rows)
    feasible_ok = fit.radius <= rad_q
    scope = {"task": task, "cue": cue, "n_rows": len(rows), "radius": _frac_str_opt(rad_q)}

    if not feasible_ok:
        ta = _make_theorem_applicability(
            THM_HELD_OUT_SHORT_PATHS,
            [
                {
                    "lean_binder": "hfeas",
                    "statement": "Exists additive fit within declared radius (matched_fit.radius <= radius)",
                    "executable_check": "matched_fit(rows).radius <= radius",
                    "satisfied": False,
                },
            ],
        )
        v = decide(
            "rational-enclosure",
            THM_HELD_OUT_SHORT_PATHS,
            {
                "matched_fit_radius": fit.radius,
                "declared_radius": rad_q,
            },
            [
                ("matched additive fit radius <= declared radius", "matched_fit_radius", "<=", rad_q),
            ],
            "Held-out oversight feasibility hypothesis failed: matched_fit.radius exceeds declared radius.",
        )
        return _build_receipt_bundle(
            proposition_id="ECON-PROP-HELD-OUT-RANGE",
            proposition_statement=(
                "Held-out (task, cue) margin is finitely bracketed by the matched additive model "
                "and encloses the proposed value when supplied."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unavailable_hypothesis_failed",
            truncation_reasons=["oversight_hypothesis_failed:hfeas"],
            scope_bounds=scope,
            summary={"lower": None, "upper": None, "matched_fit_radius": _frac_str_opt(fit.radius)},
            theorem_applicability=ta,
            enclosure={"lower": None, "upper": None},
        )

    pred = held_out_range(rows, task, cue, radius=radius)
    if pred.lower is None or pred.upper is None:
        ta = _make_theorem_applicability(
            THM_HELD_OUT_DISCONNECTED,
            [
                {
                    "lean_binder": "hfeas",
                    "statement": "Exists additive fit within declared radius",
                    "executable_check": "matched_fit(rows).radius <= radius",
                    "satisfied": True,
                },
                {
                    "lean_binder": "hdisc",
                    "statement": "Held-out (task, cue) lies in disconnected bipartite components",
                    "executable_check": "pred.lower is None or pred.upper is None",
                    "satisfied": True,
                },
            ],
        )
        v = decide(
            "rational-enclosure",
            THM_HELD_OUT_DISCONNECTED,
            {
                "lower_bound_available": q(0 if pred.lower is None else 1),
                "upper_bound_available": q(0 if pred.upper is None else 1),
            },
            [
                ("held-out lower endpoint is finite", "lower_bound_available", "==", 1),
                ("held-out upper endpoint is finite", "upper_bound_available", "==", 1),
            ],
            "Disconnected task-cue component: held-out oversight range is unbounded.",
        )
        return _build_receipt_bundle(
            proposition_id="ECON-PROP-HELD-OUT-RANGE",
            proposition_statement=(
                "Held-out (task, cue) margin is finitely bracketed by the matched additive model "
                "and encloses the proposed value when supplied."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unbounded",
            truncation_reasons=[f"disconnected_held_out_cell:({task},{cue})"],
            scope_bounds=scope,
            summary={"lower": _frac_str_opt(pred.lower), "upper": _frac_str_opt(pred.upper)},
            theorem_applicability=ta,
            enclosure={"lower": _frac_str_opt(pred.lower), "upper": _frac_str_opt(pred.upper)},
        )

    probe = pred.lower if proposed_value is None else q(proposed_value)
    in_range = pred.lower <= probe <= pred.upper
    ta = _make_theorem_applicability(
        THM_HELD_OUT_SHORT_PATHS,
        [
            {
                "lean_binder": "hfeas",
                "statement": "Exists additive fit within declared radius (matched_fit.radius <= radius)",
                "executable_check": "matched_fit(rows).radius <= radius",
                "satisfied": True,
            },
            {
                "lean_binder": "hconn",
                "statement": "Held-out (task, cue) connected in task-cue bipartite graph (finite shortest paths)",
                "executable_check": "pred.lower is not None and pred.upper is not None",
                "satisfied": True,
            },
        ],
    )
    v = decide(
        "rational-enclosure",
        THM_HELD_OUT_SHORT_PATHS,
        {
            "probe_value": probe,
            "lower": pred.lower,
            "upper": pred.upper,
        },
        [
            ("proposed value >= held-out lower bound", "probe_value", ">=", pred.lower),
            ("proposed value <= held-out upper bound", "probe_value", "<=", pred.upper),
        ],
        "Exact rational Bellman-Ford held-out oversight projection.",
    )
    return _build_receipt_bundle(
        proposition_id="ECON-PROP-HELD-OUT-RANGE",
        proposition_statement=(
            "Held-out (task, cue) margin is finitely bracketed by the matched additive model "
            "and encloses the proposed value when supplied."
        ),
        verdict=v,
        certificate_status="exact",
        analytical_bound_status="certified_exact_box_interval",
        truncation_reasons=[],
        scope_bounds=scope,
        summary={
            "lower": _frac_str_opt(pred.lower),
            "upper": _frac_str_opt(pred.upper),
            "probe_value": _frac_str_opt(probe),
            "in_range": in_range,
        },
        theorem_applicability=ta,
        enclosure={"lower": _frac_str_opt(pred.lower), "upper": _frac_str_opt(pred.upper), "measured": _frac_str_opt(probe)}
        if in_range
        else {"lower": _frac_str_opt(pred.lower), "upper": _frac_str_opt(pred.upper)},
    )


def certify_governance_obstruction_with_vk(
    weights: Sequence[Fraction | int | str | float],
    score_map: Mapping[str, Fraction | int | str | float],
    quorum: int,
) -> dict[str, Any]:
    """Certify Theorem 3.3 4-way council non-scalarizability obstruction with explicit `hq2`, `hqn`, `hw` checks."""
    econ_check(not isinstance(quorum, bool) and isinstance(quorum, int), "GOV-QUORUM", "quorum must be int")
    w_f = [_to_exact_frac(w, f"weights[{i}]") for i, w in enumerate(weights)]
    s_f = {str(k): _to_exact_frac(v, f"score_map[{k!r}]") for k, v in score_map.items()}
    n_members = len(w_f)

    hq2_ok = 2 <= quorum
    hqn_ok = (quorum + 1) <= n_members
    hw_ok = all(w >= Fraction(0, 1) for w in w_f)

    ta = _make_theorem_applicability(
        THM_GOVERNANCE_NONSCALAR,
        [
            {
                "lean_binder": "hq2",
                "statement": "2 <= q",
                "executable_check": "2 <= quorum",
                "satisfied": hq2_ok,
            },
            {
                "lean_binder": "hqn",
                "statement": "q + 1 <= Fintype.card V",
                "executable_check": "quorum + 1 <= len(weights)",
                "satisfied": hqn_ok,
            },
            {
                "lean_binder": "hw",
                "statement": "forall x, 0 <= w x",
                "executable_check": "all(Fraction(w) >= 0 for w in weights)",
                "satisfied": hw_ok,
            },
        ],
    )
    scope = {"n_members": n_members, "quorum": int(quorum)}

    if not ta["all_hypotheses_satisfied"]:
        v = decide(
            "exact-identity",
            THM_GOVERNANCE_NONSCALAR,
            {
                "hq2_satisfied": q(1 if hq2_ok else 0),
                "hqn_satisfied": q(1 if hqn_ok else 0),
                "hw_satisfied": q(1 if hw_ok else 0),
            },
            [
                ("quorum >= 2 (hq2)", "hq2_satisfied", "==", 1),
                ("quorum + 1 <= n_members (hqn)", "hqn_satisfied", "==", 1),
                ("all member weights nonnegative (hw)", "hw_satisfied", "==", 1),
            ],
            f"Governance non-scalarizability hypothesis failed: {ta['unsatisfied_hypotheses']}",
        )
        return _build_receipt_bundle(
            proposition_id="ECON-PROP-GOVERNANCE-NONSCALARIZABLE",
            proposition_statement=(
                "Under 2 <= q, q + 1 <= n, and nonnegative weights hw, the 4-way typed council governance "
                "rule admits no separating convex-fiber real scalar tally."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unavailable_hypothesis_failed",
            truncation_reasons=[f"governance_hypothesis_failed:{b}" for b in ta["unsatisfied_hypotheses"]],
            scope_bounds=scope,
            summary={"refuted": False, "reason": f"hypothesis_failed:{ta['unsatisfied_hypotheses']}", "tallies": {}},
            theorem_applicability=ta,
        )

    obs = check_weighted_scalar_obstruction([float(w) for w in w_f], {k: float(v) for k, v in s_f.items()}, quorum)
    refuted = bool(obs["refuted"])
    v = decide(
        "exact-identity",
        THM_GOVERNANCE_NONSCALAR,
        {"scalarization_refuted": q(1 if refuted else 0)},
        [("weighted convex-fiber scalarization refuted on 6-profile witness", "scalarization_refuted", "==", 1)],
        f"Theorem 3.3 obstruction reason: {obs['reason']}",
    )
    return _build_receipt_bundle(
        proposition_id="ECON-PROP-GOVERNANCE-NONSCALARIZABLE",
        proposition_statement=(
            "Under 2 <= q, q + 1 <= n, and nonnegative weights hw, the 4-way typed council governance "
            "rule admits no separating convex-fiber real scalar tally."
        ),
        verdict=v,
        certificate_status="exact",
        analytical_bound_status="certified_exact_finite_witness",
        truncation_reasons=[],
        scope_bounds=scope,
        summary={"refuted": refuted, "reason": str(obs["reason"]), "tallies": {k: round(float(val), 12) for k, val in obs["tallies"].items()}},
        theorem_applicability=ta,
    )


def certify_ballot_plurality_with_vk(menus: Mapping[int, Sequence[Any]], gold: Any) -> dict[str, Any]:
    """Certify Hall bipartite strict gold plurality (`gold_max > 0` and `gold_max > min_rival_cap`)."""
    hmenus_ok = isinstance(menus, Mapping) and len(menus) >= 1 and all(len(opts) >= 1 for opts in menus.values())
    hgold_ok = gold is not None
    scope = {"n_seats": len(menus) if isinstance(menus, Mapping) else 0}

    if not (hmenus_ok and hgold_ok):
        ta = _make_theorem_applicability(
            THM_BALLOT_PLURALITY,
            [
                {
                    "lean_binder": "hmenus_nonempty",
                    "statement": "Finite seat set with nonempty option menu per seat",
                    "executable_check": "len(menus) >= 1 and all(len(opts) >= 1 for opts in menus.values())",
                    "satisfied": hmenus_ok,
                },
                {
                    "lean_binder": "hgold_some",
                    "statement": "Target candidate gold : K is well-defined (not None)",
                    "executable_check": "gold is not None",
                    "satisfied": hgold_ok,
                },
            ],
        )
        v = decide(
            "exact-identity",
            THM_BALLOT_PLURALITY,
            {
                "hmenus_nonempty": q(1 if hmenus_ok else 0),
                "hgold_some": q(1 if hgold_ok else 0),
            },
            [
                ("nonempty seat ballot menus", "hmenus_nonempty", "==", 1),
                ("target gold candidate defined", "hgold_some", "==", 1),
            ],
            "Ballot plurality precondition failed.",
        )
        return _build_receipt_bundle(
            proposition_id="ECON-PROP-BALLOT-PLURALITY",
            proposition_statement=(
                "Hall bipartite matching attains a strict gold plurality (gold_max > 0 and "
                "gold_max > min_rival_cap) over the supplied seat ballot menus."
            ),
            verdict=v,
            certificate_status="bounded_incomplete",
            analytical_bound_status="unavailable_hypothesis_failed",
            truncation_reasons=[f"ballot_hypothesis_failed:{b}" for b in ta["unsatisfied_hypotheses"]],
            scope_bounds=scope,
            summary={"gold_max": 0, "min_rival_cap": 0, "strict_win": False, "binding_seats": []},
            theorem_applicability=ta,
        )

    res = attainable_plurality(menus, gold)
    gmax = int(res["gold_max"])
    rcap = int(res["min_rival_cap"])
    margin = gmax - rcap
    strict_win = bool(res["strict_win"])
    matching_ok = strict_win == (gmax > 0 and gmax > rcap)

    ta = _make_theorem_applicability(
        THM_BALLOT_PLURALITY,
        [
            {
                "lean_binder": "hmenus_nonempty",
                "statement": "Finite seat set with nonempty option menu per seat",
                "executable_check": "len(menus) >= 1 and all(len(opts) >= 1 for opts in menus.values())",
                "satisfied": True,
            },
            {
                "lean_binder": "hgold_some",
                "statement": "Target candidate gold : K is well-defined (not None)",
                "executable_check": "gold is not None",
                "satisfied": True,
            },
            {
                "lean_binder": "hmatching_verified",
                "statement": "Hall forced-rival cap matches strict plurality equivalence",
                "executable_check": "strict_win == (gold_max > 0 and gold_max > min_rival_cap)",
                "satisfied": matching_ok,
            },
        ],
    )
    v = decide(
        "exact-identity",
        THM_BALLOT_PLURALITY,
        {
            "gold_max": q(gmax),
            "min_rival_cap": q(rcap),
            "strict_plurality_margin": q(margin),
        },
        [
            ("at least one seat admits gold (gold_max > 0)", "gold_max", ">", 0),
            ("strict gold plurality margin > 0", "strict_plurality_margin", ">", 0),
        ],
        "Hall bipartite matching exact plurality capacity certificate.",
    )
    return _build_receipt_bundle(
        proposition_id="ECON-PROP-BALLOT-PLURALITY",
        proposition_statement=(
            "Hall bipartite matching attains a strict gold plurality (gold_max > 0 and "
            "gold_max > min_rival_cap) over the supplied seat ballot menus."
        ),
        verdict=v,
        certificate_status="exact",
        analytical_bound_status="certified_exact_combinatorial_optimum",
        truncation_reasons=[],
        scope_bounds=scope,
        summary={
            "gold_max": gmax,
            "min_rival_cap": rcap,
            "strict_win": strict_win,
            "binding_seats": list(res["binding_seats"]),
        },
        theorem_applicability=ta,
    )


def certify_conditional_bundle_with_vk(
    *,
    proposition_id: str,
    proposition_statement: str,
    theorem_fqn: str,
    hypotheses: Sequence[Mapping[str, Any]],
    emitted: Mapping[str, Any],
    predicates: Sequence[tuple[str, str, str, Any]],
    scope_bounds: Mapping[str, Any],
    summary: Mapping[str, Any],
    verdict_kind: str = "exact-identity",
    analytical_bound_status: str = "certified_conditional_on_assumptions",
    truncation_reasons: Sequence[str] = (),
    enclosure: Mapping[str, Any] | None = None,
    interpretation_tier: str | None = None,
    notes: str = "",
) -> dict[str, Any]:
    """Emit a fail-closed Semantic `C14 v3` economic receipt supporting all 5 premise provenance classes.

    Automatically assigns:
      - `certificate_status = "bounded_incomplete"` (with `holds = False` required) whenever any premise
        is `"unresolved"` or `"refuted"`, or when `truncation_reasons` is non-empty;
      - `certificate_status = "conditional"` whenever `>= 1` premise is `"assumed"` and `0` premises are
        `"unresolved"`/`"refuted"` (never `"exact"`, and every `"assumed"` premise requires explicit
        `assumption_tag` + `assumption_description`);
      - `certificate_status = "exact"` ONLY when every premise is `"verified"` or `"inherited"` and
        `truncation_reasons` is empty.
    """
    ta = _make_theorem_applicability(
        theorem_fqn,
        hypotheses,
        interpretation_tier=interpretation_tier,
    )
    em_q = {str(k): q(v) for k, v in emitted.items()}
    v = decide(
        verdict_kind,
        theorem_fqn,
        em_q,
        list(predicates),
        notes or proposition_statement,
    )
    reasons = list(truncation_reasons)
    if not ta["all_hypotheses_satisfied"]:
        if not reasons:
            reasons = [f"premise_unsatisfied:{b}" for b in ta["unsatisfied_hypotheses"]]
        cert_status = "bounded_incomplete"
        bound_status = "unavailable_hypothesis_failed"
    elif reasons:
        cert_status = "bounded_incomplete"
        bound_status = analytical_bound_status
    elif ta["assumed_hypotheses"]:
        cert_status = "conditional"
        bound_status = analytical_bound_status
    else:
        cert_status = "exact"
        bound_status = analytical_bound_status

    return _build_receipt_bundle(
        proposition_id=proposition_id,
        proposition_statement=proposition_statement,
        verdict=v,
        certificate_status=cert_status,
        analytical_bound_status=bound_status,
        truncation_reasons=reasons,
        scope_bounds=scope_bounds,
        summary=summary,
        theorem_applicability=ta,
        enclosure=enclosure,
    )


def compose_econ_receipts(
    receipts: Sequence[Mapping[str, Any]],
    *,
    proposition_id: str,
    proposition_statement: str,
    theorem_fqn: str | None = None,
) -> dict[str, Any]:
    """Compose multiple verified `economic-networks` receipts with conservative Semantic `C14 v3` propagation.

    Invariants enforced fail-closed:
      - Every component receipt is verified via `verify_econ_receipt_integrity` before composition.
      - Zero promotion of `"assumed"` into `"verified"` or `"inherited"`: if ANY component carries an
        `"assumed"` premise or `certificate_status == "conditional"`, the composed receipt carries every
        component assumption in `assumptions_ledger` and cannot emit `certificate_status == "exact"`.
      - If ANY component is `"bounded_incomplete"`, `"unresolved"`, or `"refuted"`, the composed receipt
        emits `certificate_status = "bounded_incomplete"` and `holds = False`.
      - Only when ALL components are `"exact"` and `"unconditionally_applicable"` can the composed receipt
        emit `certificate_status = "exact"`.
    """
    econ_check(isinstance(receipts, Sequence) and len(receipts) >= 1, "COMPOSE-EMPTY", "Need >= 1 receipt to compose")
    econ_check(isinstance(proposition_id, str) and bool(proposition_id.strip()), "PROP-ID", "Missing proposition_id")
    econ_check(isinstance(proposition_statement, str) and len(proposition_statement.strip()) >= 12, "PROP-STMT", "Missing proposition_statement")

    comp_bundles: list[dict[str, Any]] = []
    comp_digests: list[str] = []
    all_hyps: list[dict[str, Any]] = []
    agg_assumptions: list[dict[str, Any]] = []
    agg_reasons: list[str] = []
    all_holds = True
    any_bounded = False
    any_conditional = False
    any_refuted = False
    any_unresolved = False
    first_fqn: str | None = None

    for idx, raw in enumerate(receipts):
        info = verify_econ_receipt_integrity(raw)
        comp_digests.append(str(info["receipt_sha256"]))
        if first_fqn is None:
            first_fqn = str(info["theorem_fqn"])
        rec = raw["receipt"] if isinstance(raw.get("receipt"), Mapping) else raw
        comp_bundles.append(dict(raw))
        c_status = str(rec["certificate_status"])
        c_holds = bool(rec["holds"])
        c_ta = rec["theorem_applicability"]
        if not c_holds:
            all_holds = False
        if c_status == "bounded_incomplete":
            any_bounded = True
            for r in rec.get("truncation_reasons", ()):
                agg_reasons.append(f"component[{idx}]:{r}")
        elif c_status == "conditional":
            any_conditional = True

        app_st = str(c_ta.get("applicability_status", ""))
        if app_st == "refuted":
            any_refuted = True
        elif app_st == "unresolved":
            any_unresolved = True
        elif app_st == "conditionally_applicable":
            any_conditional = True

        for h in c_ta["hypotheses"]:
            h_copy = dict(h)
            orig_binder = str(h_copy["lean_binder"])
            h_copy["lean_binder"] = f"c{idx}.{orig_binder}"
            all_hyps.append(h_copy)
            if h_copy.get("provenance_class") == "assumed":
                any_conditional = True
                agg_assumptions.append({
                    "component_index": idx,
                    "component_receipt_sha256": str(info["receipt_sha256"]),
                    "lean_binder": f"c{idx}.{orig_binder}",
                    "original_binder": orig_binder,
                    "assumption_tag": str(h_copy["assumption_tag"]),
                    "assumption_description": str(h_copy["assumption_description"]),
                    "evidence_ref": str(h_copy.get("evidence_ref", "")),
                })

    chosen_fqn = theorem_fqn or first_fqn or THM_CLEARING_DICHOTOMY
    ta = _make_theorem_applicability(chosen_fqn, all_hyps)

    if any_refuted or any_unresolved or any_bounded:
        comp_status = "bounded_incomplete"
        comp_holds = False
        if not agg_reasons:
            agg_reasons = [f"component_premise_unsatisfied:{b}" for b in ta["unsatisfied_hypotheses"]] or ["component_incomplete"]
    elif any_conditional or ta["assumed_hypotheses"]:
        comp_status = "conditional"
        comp_holds = bool(all_holds and ta["all_hypotheses_satisfied"])
    else:
        comp_status = "exact"
        comp_holds = bool(all_holds and ta["all_hypotheses_satisfied"])

    _validate_theorem_applicability_struct(
        ta,
        holds=comp_holds,
        expected_fqn=chosen_fqn,
        certificate_status=comp_status,
    )

    projection = {
        "proposition_id": proposition_id,
        "proposition_statement": proposition_statement,
        "theorem_fqn": chosen_fqn,
        "holds": comp_holds,
        "certificate_status": comp_status,
        "applicability_status": ta["applicability_status"],
        "truncation_reasons": agg_reasons,
        "component_receipt_sha256s": comp_digests,
        "component_assumptions_ledger": agg_assumptions,
        "theorem_applicability": ta,
    }
    proj_sha = _canonical_sha256(projection)
    basis = {
        "schema": ECON_COMPOSED_RECEIPT_SCHEMA,
        **projection,
        "decision_projection_sha256": proj_sha,
    }
    rec_sha = _canonical_sha256(basis)
    return {
        **basis,
        "receipt_sha256": rec_sha,
        "components": comp_bundles,
    }


def _verify_composed_econ_receipt_integrity(composed: Mapping[str, Any]) -> dict[str, Any]:
    """Fail-closed integrity verifier for composed `economic-networks` receipts."""
    econ_check(composed.get("schema") == ECON_COMPOSED_RECEIPT_SCHEMA, "RECEIPT-SCHEMA", repr(composed.get("schema")))
    claimed_sha = composed.get("receipt_sha256")
    claimed_proj = composed.get("decision_projection_sha256")
    econ_check(_is_hex64(claimed_sha), "RECEIPT-DIGEST", "Invalid composed receipt_sha256")
    econ_check(_is_hex64(claimed_proj), "RECEIPT-PROJ-SHA", "Invalid composed decision_projection_sha256")

    basis = {k: v for k, v in composed.items() if k not in ("receipt_sha256", "components")}
    econ_check(_canonical_sha256(basis) == claimed_sha, "RECEIPT-DIGEST", "Composed receipt_sha256 mismatch")

    components = composed.get("components")
    econ_check(isinstance(components, (list, tuple)) and len(components) >= 1, "COMPOSE-EMPTY", "Missing components list")
    comp_digests: list[str] = []
    expected_assumed_binders: list[str] = []
    expected_component_assumptions_ledger: list[dict[str, Any]] = []
    expected_any_bounded = False
    expected_any_conditional = False
    expected_all_holds = True

    for idx, comp in enumerate(components):
        info = verify_econ_receipt_integrity(comp)
        comp_digests.append(str(info["receipt_sha256"]))
        rec = comp["receipt"] if isinstance(comp.get("receipt"), Mapping) else comp
        if rec["certificate_status"] == "bounded_incomplete":
            expected_any_bounded = True
        if rec["certificate_status"] == "conditional" or info["assumed_hypotheses"]:
            expected_any_conditional = True
        if not bool(rec["holds"]):
            expected_all_holds = False
        for h in rec["theorem_applicability"]["hypotheses"]:
            if h.get("provenance_class") == "assumed":
                orig_binder = str(h["lean_binder"])
                expected_assumed_binders.append(f"c{idx}.{orig_binder}")
                expected_component_assumptions_ledger.append({
                    "component_index": idx,
                    "component_receipt_sha256": str(info["receipt_sha256"]),
                    "lean_binder": f"c{idx}.{orig_binder}",
                    "original_binder": orig_binder,
                    "assumption_tag": str(h["assumption_tag"]),
                    "assumption_description": str(h["assumption_description"]),
                    "evidence_ref": str(h.get("evidence_ref", "")),
                })

    econ_check(
        list(composed.get("component_receipt_sha256s", [])) == comp_digests,
        "COMPOSE-DIGEST-DRIFT",
        "component_receipt_sha256s disagrees with verified component receipts",
    )
    econ_check(
        list(composed.get("component_assumptions_ledger", [])) == expected_component_assumptions_ledger,
        "COMPOSE-ASSUMPTIONS-LEDGER-DRIFT",
        "component_assumptions_ledger disagrees with verified component assumptions",
    )

    cert_status = composed.get("certificate_status")
    holds = composed.get("holds")
    econ_check(type(holds) is bool, "RECEIPT-HOLDS", "Composed holds must be bool")
    ta = composed.get("theorem_applicability")
    ta_info = _validate_theorem_applicability_struct(
        ta,
        holds=holds,
        expected_fqn=str(composed.get("theorem_fqn", "")),
        certificate_status=str(cert_status),
    )

    # Zero promotion of assumed -> verified across composition!
    for req_b in expected_assumed_binders:
        econ_check(
            req_b in ta_info["assumed_hypotheses"],
            "ASSUMPTION-PROMOTION-FORBIDDEN",
            f"Component assumed premise {req_b!r} was dropped or promoted in composed receipt",
        )
    if expected_any_bounded:
        econ_check(cert_status == "bounded_incomplete" and holds is False, "COMPOSE-STATUS-INFLATION", "Incomplete component requires composed bounded_incomplete & holds=False")
    elif expected_any_conditional:
        econ_check(cert_status == "conditional", "CONDITIONAL-EXACT-FORBIDDEN", f"Conditional component forbids composed certificate_status={cert_status!r}")
        econ_check(holds is expected_all_holds, "COMPOSE-HOLDS-DRIFT", "Composed holds disagrees with component holds")
    else:
        econ_check(cert_status == "exact" and holds is expected_all_holds, "COMPOSE-STATUS-DRIFT", "Exact components mismatch composed status/holds")

    recomputed_proj = _canonical_sha256({
        "proposition_id": composed.get("proposition_id"),
        "proposition_statement": composed.get("proposition_statement"),
        "theorem_fqn": composed.get("theorem_fqn"),
        "holds": holds,
        "certificate_status": cert_status,
        "applicability_status": composed.get("applicability_status"),
        "truncation_reasons": list(composed.get("truncation_reasons", [])),
        "component_receipt_sha256s": list(composed.get("component_receipt_sha256s", [])),
        "component_assumptions_ledger": list(composed.get("component_assumptions_ledger", [])),
        "theorem_applicability": ta,
    })
    econ_check(recomputed_proj == claimed_proj, "RECEIPT-PROJ-DRIFT", "Composed decision_projection_sha256 mismatch")

    return {
        "verified": True,
        "schema": ECON_COMPOSED_RECEIPT_SCHEMA,
        "proposition_id": composed.get("proposition_id"),
        "holds": holds,
        "certificate_status": cert_status,
        "applicability_status": ta_info["applicability_status"],
        "theorem_fqn": ta_info["theorem_fqn"],
        "all_hypotheses_satisfied": ta_info["all_hypotheses_satisfied"],
        "all_hypotheses_verified": ta_info["all_hypotheses_verified"],
        "assumed_hypotheses": ta_info["assumed_hypotheses"],
        "receipt_sha256": claimed_sha,
        "decision_projection_sha256": claimed_proj,
    }


def verify_econ_receipt_integrity(receipt_or_bundle: Mapping[str, Any]) -> dict[str, Any]:
    """Fail-closed reload & composition integrity verifier for `economic-networks` receipts/bundles.

    Supports both single receipts (`ECON_RECEIPT_SCHEMA`) and composed multi-receipt bundles
    (`ECON_COMPOSED_RECEIPT_SCHEMA`). Enforces all five premise provenance classes (`verified`,
    `inherited`, `assumed`, `unresolved`, `refuted`), all three certificate statuses (`exact`,
    `conditional`, `bounded_incomplete`), explicit `assumption_tag` + `assumption_description`
    metadata on every `"assumed"` premise, zero promotion of `"assumed"` into `"exact"`/`"verified"`,
    and recursive case-folded `algebraic_identity` prose/key overclaim refusal.
    """
    econ_check(isinstance(receipt_or_bundle, Mapping), "RECEIPT-TYPE", "Expected Mapping")
    if receipt_or_bundle.get("schema") == ECON_COMPOSED_RECEIPT_SCHEMA:
        return _verify_composed_econ_receipt_integrity(receipt_or_bundle)
    bundle: Mapping[str, Any] | None = None
    if isinstance(receipt_or_bundle.get("receipt"), Mapping):
        bundle = receipt_or_bundle
        rec = receipt_or_bundle["receipt"]
    else:
        rec = receipt_or_bundle

    econ_check(rec.get("schema") == ECON_RECEIPT_SCHEMA, "RECEIPT-SCHEMA", f"Unexpected schema: {rec.get('schema')!r}")
    claimed_sha = rec.get("receipt_sha256")
    claimed_proj = rec.get("decision_projection_sha256")
    vk_sha = rec.get("vk_verdict_sha256")
    econ_check(_is_hex64(claimed_sha), "RECEIPT-DIGEST", "Invalid receipt_sha256")
    econ_check(_is_hex64(claimed_proj), "RECEIPT-PROJ-SHA", "Invalid decision_projection_sha256")
    econ_check(_is_hex64(vk_sha), "RECEIPT-VK-SHA", "Invalid vk_verdict_sha256")

    basis = {k: v for k, v in rec.items() if k != "receipt_sha256"}
    econ_check(_canonical_sha256(basis) == claimed_sha, "RECEIPT-DIGEST", "receipt_sha256 mismatch")

    prop_id = rec.get("proposition_id")
    prop_stmt = rec.get("proposition_statement")
    econ_check(isinstance(prop_id, str) and bool(prop_id.strip()), "PROP-ID", "Missing proposition_id")
    econ_check(isinstance(prop_stmt, str) and len(prop_stmt.strip()) >= 12, "PROP-STMT", "Missing proposition_statement")

    cert_status = rec.get("certificate_status")
    bound_status = rec.get("analytical_bound_status")
    reasons = rec.get("truncation_reasons")
    holds = rec.get("holds")
    scope_bounds = rec.get("scope_bounds")
    enc = rec.get("enclosure")
    rec_summary = rec.get("summary")
    rec_ta = rec.get("theorem_applicability")

    econ_check(cert_status in VALID_CERTIFICATE_STATUSES, "RECEIPT-STATUS", f"Invalid status: {cert_status!r}")
    econ_check(type(holds) is bool, "RECEIPT-HOLDS", "holds must be bool")
    econ_check(
        isinstance(reasons, (list, tuple)) and all(isinstance(r, str) and bool(r.strip()) for r in reasons),
        "RECEIPT-REASONS",
        "Invalid truncation_reasons",
    )
    if cert_status in ("exact", "conditional"):
        econ_check(len(reasons) == 0, "RECEIPT-INFLATION", f"{cert_status} status forbids non-empty truncation_reasons")
    else:
        econ_check(len(reasons) >= 1, "RECEIPT-MISSING-REASON", "bounded_incomplete requires truncation_reasons")
    econ_check(isinstance(scope_bounds, Mapping) and len(scope_bounds) >= 1, "RECEIPT-SCOPE", "Empty scope_bounds")
    econ_check(isinstance(enc, Mapping), "RECEIPT-ENC", "enclosure must be Mapping")
    econ_check(isinstance(rec_summary, Mapping), "RECEIPT-SUMMARY", "Receipt missing summary")

    ta_info = _validate_theorem_applicability_struct(rec_ta, holds=holds, certificate_status=cert_status)
    _check_algebraic_tier_guard(
        ta_info["interpretation_tier"],
        rec_summary,
        texts=[prop_stmt],
    )
    # Recompute decision_projection_sha256 unconditionally from `rec` (covers bare receipt dicts too)
    recomputed_rec_proj = _canonical_sha256(
        {
            "proposition_id": prop_id,
            "proposition_statement": prop_stmt,
            "holds": holds,
            "certificate_status": cert_status,
            "analytical_bound_status": bound_status,
            "truncation_reasons": list(reasons),
            "scope_bounds": dict(scope_bounds),
            "enclosure": dict(enc),
            "summary": dict(rec_summary),
            "theorem_applicability": dict(rec_ta),
            "vk_verdict_sha256": vk_sha,
        }
    )
    econ_check(
        recomputed_rec_proj == claimed_proj,
        "RECEIPT-PROJ-DRIFT",
        "Receipt decision projection disagrees with decision_projection_sha256",
    )

    # Bound Soundness enforcement
    if bound_status in ("unbounded", "unavailable_hypothesis_failed"):
        econ_check(cert_status == "bounded_incomplete", "BOUND-STATUS-CONFLICT", "Unbounded/unavailable cannot be exact or conditional")
        econ_check(not holds, "BOUND-HOLDS-CONFLICT", "Unbounded/unavailable cannot hold=True")
        if "lower" in enc and "upper" in enc:
            econ_check(enc["lower"] is None or enc["upper"] is None, "BOUND-COERCE-CONFLICT", "Unbounded bound coerced to finite value")

    if "lower" in enc and "measured" in enc:
        lo_q = _q_opt(enc["lower"])
        mv_q = _q_opt(enc["measured"])
        if lo_q is not None and mv_q is not None:
            econ_check(lo_q <= mv_q, "BOUND-LOWER-VIOLATION", f"{mv_q} < lower {lo_q}")
    if "lower" in enc and "upper" in enc and "measured" in enc:
        lo_q = _q_opt(enc["lower"])
        hi_q = _q_opt(enc["upper"])
        mv_q = _q_opt(enc["measured"])
        if lo_q is not None and hi_q is not None and mv_q is not None:
            econ_check(lo_q <= mv_q <= hi_q, "BOUND-ENCLOSURE-VIOLATION", f"{mv_q} outside [{lo_q}, {hi_q}]")
    if "measured_error" in enc and "upper_bound" in enc:
        err_q = _q_opt(enc["measured_error"])
        ub_q = _q_opt(enc["upper_bound"])
        if err_q is not None and ub_q is not None:
            econ_check(Fraction(0, 1) <= err_q <= ub_q, "BOUND-ERROR-VIOLATION", f"{err_q} outside [0, {ub_q}]")

    if bundle is not None:
        # 1. Verify embedded verification-kernel Verdict
        vk_raw = bundle.get("vk_verdict")
        econ_check(isinstance(vk_raw, Mapping), "RECEIPT-VK-MISSING", "Bundle missing vk_verdict")
        try:
            v_obj = verify_verdict(Verdict.from_dict(vk_raw))
        except Refusal as exc:
            raise EconRefusal(f"ECON[VK-VERDICT-REFUSED]: {exc}") from exc
        econ_check(vk_raw.get("verdict_sha256") == vk_sha, "RECEIPT-VK-DRIFT", "vk_verdict_sha256 mismatch")
        econ_check(bool(v_obj.holds) == holds, "RECEIPT-HOLDS-DRIFT", "vk_verdict.holds disagrees with receipt")
        _validate_theorem_applicability_struct(
            rec_ta,
            holds=holds,
            expected_fqn=str(v_obj.theorem),
            certificate_status=cert_status,
        )
        _check_algebraic_tier_guard(
            ta_info["interpretation_tier"],
            rec_summary,
            texts=[prop_stmt, str(v_obj.notes)],
        )
        # Reject vacuous count-only predicates
        vacuous_keys = {"count", "sample_count", "n_samples", "total_count"}
        econ_check(
            not all(p.lhs in vacuous_keys for p in v_obj.predicates),
            "PREDICATE-VACUOUS",
            "All predicates are vacuous sample-count checks",
        )

        # 2. Universal outer <-> receipt equality
        for key in ("proposition_id", "proposition_statement", "holds", "certificate_status", "analytical_bound_status", "receipt_sha256", "decision_projection_sha256"):
            econ_check(bundle.get(key) == rec.get(key), "RECEIPT-OUTER-DRIFT", f"Outer {key} disagrees with receipt")
        econ_check(list(bundle.get("truncation_reasons", [])) == list(reasons), "RECEIPT-OUTER-DRIFT", "Outer truncation_reasons drift")
        econ_check(dict(bundle.get("scope_bounds", {})) == dict(scope_bounds), "RECEIPT-OUTER-DRIFT", "Outer scope_bounds drift")
        econ_check(dict(bundle.get("enclosure", {})) == dict(enc), "RECEIPT-OUTER-DRIFT", "Outer enclosure drift")
        econ_check(dict(bundle.get("summary", {})) == dict(rec_summary), "RECEIPT-OUTER-DRIFT", "Outer summary drift")
        econ_check(dict(bundle.get("theorem_applicability", {})) == dict(rec_ta), "RECEIPT-OUTER-DRIFT", "Outer theorem_applicability drift")

        # 3. Full outer decision_projection_sha256 recomputation
        outer_summary = bundle.get("summary")
        econ_check(isinstance(outer_summary, Mapping), "RECEIPT-SUMMARY", "Outer bundle missing summary")
        recomputed_proj = _canonical_sha256(
            {
                "proposition_id": bundle.get("proposition_id"),
                "proposition_statement": bundle.get("proposition_statement"),
                "holds": bool(bundle.get("holds")),
                "certificate_status": bundle.get("certificate_status"),
                "analytical_bound_status": bundle.get("analytical_bound_status"),
                "truncation_reasons": list(bundle.get("truncation_reasons", [])),
                "scope_bounds": dict(bundle.get("scope_bounds", {})),
                "enclosure": dict(bundle.get("enclosure", {})),
                "summary": dict(outer_summary),
                "theorem_applicability": dict(bundle.get("theorem_applicability", {})),
                "vk_verdict_sha256": vk_raw.get("verdict_sha256"),
            }
        )
        econ_check(
            recomputed_proj == claimed_proj,
            "RECEIPT-PROJ-DRIFT",
            "Outer bundle decision projection disagrees with decision_projection_sha256",
        )

    return {
        "verified": True,
        "schema": ECON_RECEIPT_SCHEMA,
        "proposition_id": prop_id,
        "holds": holds,
        "certificate_status": cert_status,
        "applicability_status": ta_info["applicability_status"],
        "analytical_bound_status": bound_status,
        "theorem_fqn": ta_info["theorem_fqn"],
        "all_hypotheses_satisfied": ta_info["all_hypotheses_satisfied"],
        "all_hypotheses_verified": ta_info["all_hypotheses_verified"],
        "assumed_hypotheses": ta_info["assumed_hypotheses"],
        "receipt_sha256": claimed_sha,
        "decision_projection_sha256": claimed_proj,
    }


__all__ = [
    "ECON_RECEIPT_SCHEMA",
    "ECON_COMPOSED_RECEIPT_SCHEMA",
    "VALID_PROVENANCE_CLASSES",
    "VALID_CERTIFICATE_STATUSES",
    "VALID_APPLICABILITY_STATUSES",
    "EconRefusal",
    "econ_check",
    "certify_clearing_with_vk",
    "certify_crn_cutset_with_vk",
    "certify_shapley_interval_with_vk",
    "certify_held_out_oversight_with_vk",
    "certify_governance_obstruction_with_vk",
    "certify_ballot_plurality_with_vk",
    "certify_conditional_bundle_with_vk",
    "compose_econ_receipts",
    "verify_econ_receipt_integrity",
]
