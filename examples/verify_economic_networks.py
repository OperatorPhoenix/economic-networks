#!/usr/bin/env python3
"""Runnable end-to-end verification example for `economic-networks` (`-I -P -B -O`-safe)."""
from __future__ import annotations

from fractions import Fraction
import json

import economic_networks as econ
from economic_networks.cli import run_self_check


def main() -> int:
    rep = run_self_check()
    if not rep["all_pass"]:
        raise RuntimeError(f"economic-networks self-check failed: {rep}")
    # Quick Shapley optimal 2-row query design on 4 players
    roster = econ.compile_shapley_roster(4, 2, [Fraction(1, 2)] * 16)
    if roster["optimal_radius"] != Fraction(2, 3):
        raise RuntimeError(f"Unexpected minimax Shapley radius: {roster['optimal_radius']}")
    print(json.dumps({"example_ok": True, "self_check": rep["checks"], "shapley_minimax_radius": str(roster["optimal_radius"])}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
