"""Exact rational statistical oversight, matched additive fits, Byzantine metrology & adaptive audits."""
from __future__ import annotations

from .contrast_centers import comparison_center
from .held_out_oversight import Prediction, endpoint_fit, held_out_range
from .matched_oversight import Fit, Row, check_fit, matched_fit, paired_change, witness_scope
from .relative_measurements import feasible_hull, worst_case_radius
from .sequential_mechanism_audit import Optimum, ReadPlan, best_audit, box_violation

__all__ = [
    "comparison_center",
    "Row",
    "Fit",
    "matched_fit",
    "check_fit",
    "witness_scope",
    "paired_change",
    "Prediction",
    "held_out_range",
    "endpoint_fit",
    "worst_case_radius",
    "feasible_hull",
    "ReadPlan",
    "Optimum",
    "best_audit",
    "box_violation",
]
