# economic-networks: Technical Reference

This document contains the package coordinates, CLI and Python API surface, Semantic `C14` v3 provenance rules, formal mathematical boundaries (`ECON-B01..ECON-B04`), Lean 4 theorem catalog (`EconomicNetworks`), and extended verification scripts moved out of [README.md](README.md).

---

## 1. Package and Build Coordinates

| Field | Value |
| :--- | :--- |
| PyPI Distribution | `economic-networks` (`v0.1.6`) |
| Python Import | `import economic_networks as econ` |
| CLI Entry Point | `economic-networks` / `python -I -B -O -m economic_networks {self-check,inspect,boundary}` |
| GitHub Repository | `https://github.com/OperatorPhoenix/economic-networks` |
| Python Dependencies | `numpy>=1.24`, `verification-kernel>=0.1.6,<0.2` (`0` PyTorch, `0` peer-domain dependencies, `0` bare `assert`s) |
| Runtime Isolation | Python `>=3.10`; `-I -B -O`-safe on Python `3.10`, `-I -P -B -O`-safe on Python `3.11+` |
| Lean 4 Package / Target | `economic-networks` / `EconomicNetworks` (`lake build EconomicNetworks --wfail`) |
| Lean 4 Toolchain and Pins | `leanprover/lean4:v4.32.1`, `mathlib@v4.32.1`, `verification-kernel@0.1.6` |
| License and Citation | `MITNC-1.1` (`LicenseRef-MITNC-1.1`; see `LICENSE`), `CITATION.cff` (`v1.2.0`) |

```bash
pip install verification-kernel economic-networks
lake build EconomicNetworks --wfail
```

---

## 2. Public CLI and Python API Reference

### 2.1 CLI Subcommands

```bash
python -I -B -O -m economic_networks self-check
python -I -B -O -m economic_networks inspect
python -I -B -O -m economic_networks boundary
python -I -B -O examples/verify_economic_networks.py
```

### 2.2 Core Python Certifiers and Proposition Semantics

#### Discrete-Cent Eisenberg–Noe Clearing
Entry points: `certify_clearing_with_vk`, `certify_discrete_cent_clearing_resumable`, `find_fixed_point_in_subbox_exact`.

The clearing operator is `F_i(p) = min(p_bar[i], ext_cash[i] + sum_j rel_liab[j][i] * p[j])`, with discrete valuation `cent_val(k) = Fraction(k, 100)` and conservative floor `cent_floor(x) = floor(100 * x)`. Three proposition modes stay separate:
1. `greatest_subsolution_feasibility`: greatest `r* in [lo, hi]` with `r* <= Phi_cent(r*)`.
2. `fixed_point_existence`: exact finite reverse-lexicographic subbox scan up to `max_exhaustive_box_cells = 4096`.
3. `obligation_capped_fixed_point`: requires `hcap` (`p_bar[i] <= cent_val(hi[i])` for all `i`); withheld fail-closed as `certificate_status = "bounded_incomplete"` when `hcap` fails.

Resumable checkpointing (`stop_after_steps`, `resume=ckpt`) binds every intermediate checkpoint to canonical `model_sha256` and rejects tampered checkpoints fail-closed.

#### Exact-Rational Onsager CRN and Cellular-Sheaf Hodge
Entry points: `certify_crn_cutset_with_vk`, `certify_conductance_crn_hodge`, `council_sheaf.certify_sheaf_hodge`.

Normal equations are solved by exact `Fraction` Gauss–Jordan elimination (zero `np.linalg.lstsq`, zero heuristic tolerances). Cutset amplification checks enforce `hobs0` (exact zero observed residual outside cutset `S`) before emitting housekeeping entropy production rate (EPR) bounds. When `hobs0` fails, the certifier returns `holds = False`, `analytical_bound_status = "unavailable_hypothesis_failed"`, and `"hobs0"` in `theorem_applicability["unsatisfied_hypotheses"]`.

Float-summary boundary: `economic_networks.council_sheaf.certify_sheaf_hodge` solves internally in exact `Fraction` arithmetic but stores Python `float` summary fields (`harmonic`, `harmonic_energy`), which can underflow or saturate at extreme scales (`2^-600`, `10^200`). By contrast, `certify_crn_cutset_with_vk` serializes and SHA-256-hashes exact `"p/q"` rational strings.

#### Conditional Semantic `C14` v3 Provenance
Entry points: `economic_networks.certificates`, `verify_econ_receipt_integrity`, `compose_econ_receipts`.

Five disjoint premise provenance classes (`verified`, `inherited`, `assumed`, `unresolved`, `refuted`) pair with three operational certificate statuses (`"exact"`, `"conditional"`, `"bounded_incomplete"`). Supplying `assumed_premises` requires non-empty `assumption_tag` and `assumption_description` (recorded in `assumptions_ledger`) and emits `certificate_status = "conditional"`, `applicability_status = "conditionally_applicable"`, and `all_hypotheses_verified = False`. Both `verify_econ_receipt_integrity` and `compose_econ_receipts` refuse fail-closed to promote an `"assumed"` premise into `"verified"` or `"exact"` (`CONDITIONAL-EXACT-FORBIDDEN`, `ASSUMPTION-PROMOTION-FORBIDDEN`), and recursively guard `algebraic_identity` receipts against probabilistic or empirical prose overclaims (`SEMANTIC-OVERCLAIM`).

#### Cooperative Games, Council Governance, Plurality, and Oversight
- `compile_shapley_roster` (resumable minimax partial-observation query design; optimal 2-row radius `Fraction(2, 3)` on 4 players) and `certify_shapley_interval_with_vk`.
- `certify_governance_obstruction_with_vk` (5-signal 4-way council non-scalarizability across `SIGNAL_ENDORSE`, `SIGNAL_ABSTENTION`, `SIGNAL_DISSENT`, `SIGNAL_UNHEARD_SILENCE`, `SIGNAL_VACANCY`).
- `certify_ballot_plurality_with_vk` (Hall bipartite matching) and `certify_held_out_oversight_with_vk` (finite vs. disconnected unbounded refusal).
- Downstream placement note: formal cost-holonomy arbitrage duality (`cbb_iff_dissipative_decomp`) is proved in `EconomicNetworks`; the downstream executable exact-`Fraction` multiplicative FX Bellman–Ford certifier (`certify_fx_log_ftap`, fundamental theorem of asset pricing / FTAP) ships in Layer-2 `relic-lenses`.

---

## 3. Formal Mathematical Boundaries (`ECON-B01..ECON-B04`)

- `ECON-B01` (`sharp_wall`): Discrete-Cent Eisenberg-Noe Clearing vs. Continuous Fixed Points and `10×` Rounding Contagion. Continuous Eisenberg-Noe clearing fixed points do not automatically survive cent-grid discretization (`cent_floor(x) = floor(100*x)`). Rounding truncation can trigger discrete box infeasibility (`INFEASIBLE`) and multi-round rounding contagion cascades even when the underlying real clearing map admits a positive fixed point.
- `ECON-B02` (`sharp_wall`): Onsager Cutset Suppression Amplification and Zero-Cutset Unboundedness. Suppressing a reaction or sheaf edge cutset `S` cannot erase harmonic cycle circulation: housekeeping EPR satisfies `||h_L||_L^4 <= cutsetEnergy * EPR`. When `cutsetEnergy == 0` with nonzero harmonic energy, the amplification lower bound is `None` / `"unbounded"` and is never coerced to `0`.
- `ECON-B03` (`regime_condition`): 4-Way Typed Council Non-Scalarizability and Hall Plurality Capacity. No convex-fiber real scalar tally over weighted council members separates the 4-way typed governance states (`enact`, `blockDissent`, `deferSilence`, `haltVacancy`, `noQuorum`) on the weight-sorted 6-profile obstruction. Strict plurality recovery (`ballot_coalition`) holds iff `gold_max > min_rival_cap` via Hall matching.
- `ECON-B04` (`scope_boundary`): Partial-Observation Harsanyi-Shapley Intervals, Unbounded Widths, and Layering Over `verification-kernel`. Exact conditional Shapley intervals `[midpoint - radius, midpoint + radius]` require finite bounds on every unobserved coalition; any unobserved `width=None` yields `analytical_bound_status="unbounded"`, `holds=False`, and `bounded_incomplete`. `economic-networks` layers one-way atop `verification-kernel` (`0` `torch`, `0` peer-domain dependencies, `0` reverse coupling).

---

## 4. Compiled Lean 4 Theorem Anchors and Manuscript Crosswalk

`EconomicNetworks` contains `100` compiled Lean 4 modules with `1,576` primary source declarations (`1,097` primary theorems) and `471` compiler auxiliaries (`2,047` total entries in `public_theorem_index.json`), compiled with `0 sorry` and standard axioms `[Classical.choice, Quot.sound, propext]`.

| Domain / Module (`EconomicNetworks.*`) | Key Validated Theorem Anchors |
| :--- | :--- |
| `SelfReference.DiscreteLatticeClearingNetworks` | `cent_galoisConnection`, `galois_nary_zero_imprecision_iff`, `eisenbergNoe_discrete_clearing_dichotomy`, `eisenbergNoe_obligation_cap_clearing_dichotomy`, `twoBank_continuous_vs_discrete_separation_witness`, `threeBank_exact_discrete_clearing_witness` |
| `Foundations.CellularSheafObstruction` | `sheaf_hodge_decomposition` |
| `Hodge.ConductanceWeightedCRNHodge` | `weighted_hodge_pythagorean`, `conductance_weighted_cutset_entropy_amplification`, `witness3_uniform_crn_exact_3x`, `witness3_heterogeneous_crn_cutset_and_cycle` |
| `Hodge.CostHolonomyAndArbitrage` | `cbb_iff_dissipative_decomp` |
| `Hodge.TwoBlocPivotality` | `exact_shuffle_grid_maximum` (`3/5` at `(3,3)`, `5/7` at `(3,4)`/`(4,4)`, `5/6` at `(5,5)`) |
| `Hodge.BoundedShapleyQueryDesign` | `conditional_error_bound` |
| `SelfReference.FederationSheafEpistemics` | `governance_no_convex_fiber_weighted_scalarization` |
| `Hodge.BirkhoffIntegralityAnd3DMatchingWall` | `attainable_strict_plurality_iff`, `cruseHalfVertex_integrality_gap_eight_lt_nine` |

Companion manuscripts: specialized paper `P05B` (*Exact Economic Networks: Discrete-Cent Lattice Clearing Dichotomies, Exact Rational Cellular-Sheaf Hodge Decomposition, Conditional Provenance Auditing, and Cooperative Power Obstructions*) and unified Layer-0/Layer-1 architectural survey `P05`.

Provenance: Phoenix directed the research questions, mathematical architecture, and adversarial falsification standards. Lean 4 formalizations and exact-rational Python certifiers were co-developed with AI research agents and checked independently by the Lean 4 kernel (`0 sorry`, three standard axioms) and zero-`torch` counterexample suites.




### Citation and External Literature

Cite this repository via [`CITATION.cff`](CITATION.cff) (or GitHub's *Cite this repository* sidebar) as `Phoenix (2027), economic-networks, https://github.com/OperatorPhoenix/economic-networks`. Primary external literature engaged across this package and companion manuscript P05B (and integrated P05) includes Shapley (1953, DOI `10.1515/9781400881970-018`), Eisenberg and Noe (2001, DOI `10.1287/mnsc.47.2.236.9835`), Jiang, Lim, Yao, and Ye (2011, DOI `10.1007/s10107-010-0419-x`), Hansen and Ghrist (2019, DOI `10.1007/s41468-019-00038-7`), Feinberg (2019, DOI `10.1007/978-3-030-03858-8`), and Ettehad and Foucart (2021, DOI `10.1137/20M1328476`). Full bibliographic records and BibTeX templates live in [`open-library/REFERENCES.md`](https://github.com/OperatorPhoenix/open-library/blob/main/REFERENCES.md).

---

## 5. Extended Verification Recipes (Verified Under `python -I -B -O`)

### 5.1 Discrete-Cent Eisenberg-Noe Clearing, Obligation Cap, and Subbox Witness Search

```python
from fractions import Fraction
import economic_networks as econ

p_bar = [Fraction(1, 1), Fraction(1, 1)]
ext_cash = [Fraction(1, 10), Fraction(1, 10)]
rel_liab = [[Fraction(0, 1), Fraction(3, 5)], [Fraction(3, 5), Fraction(0, 1)]]

fresh = econ.certify_discrete_cent_clearing_resumable(p_bar, ext_cash, rel_liab, [0, 0], [100, 100])
ckpt = econ.certify_discrete_cent_clearing_resumable(p_bar, ext_cash, rel_liab, [0, 0], [100, 100], stop_after_steps=1)
resumed = econ.certify_discrete_cent_clearing_resumable(p_bar, ext_cash, rel_liab, [0, 0], [100, 100], resume=ckpt)
econ.econ_check(fresh == resumed, "REF-CLEAR", "Resumed clearing disagreed with fresh run")
cert = econ.certify_clearing_with_vk(p_bar, ext_cash, rel_liab, [0, 0], [100, 100])
econ.econ_check(cert["holds"] and econ.verify_econ_receipt_integrity(cert)["verified"], "REF-CLEAR-CERT", "Clearing cert failed")

# When hcap (pBar <= val(hi)) fails, greatest subsolution [2,2,1] != FP; exact subbox scan finds [1,1,1]
p3 = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]
e3 = [Fraction(1, 100), Fraction(1, 100), Fraction(0, 1)]
pi3 = [[Fraction(0), Fraction(1, 2), Fraction(1, 2)], [Fraction(1, 2), Fraction(0), Fraction(1, 2)], [Fraction(0), Fraction(0), Fraction(0)]]
c_sub = econ.certify_clearing_with_vk(p3, e3, pi3, [0, 0, 0], [2, 2, 1])
econ.econ_check(c_sub["holds"] and c_sub["summary"]["fixed_point_witness_cents"] == [1, 1, 1], "REF-SUBBOX", "Subbox witness failed")
print("clearing fixed point (cents):", cert["summary"]["greatest_cents"], "subbox witness:", c_sub["summary"]["fixed_point_witness_cents"])
```

### 5.2 Exact-Rational Onsager CRN Hodge, Mandatory `hobs0`, and Cutset EPR Amplification

```python
import economic_networks as econ

edges = [(0, 1), (1, 2), (2, 0)]
cert = econ.certify_crn_cutset_with_vk(3, edges, [1, 2, 3], [1, 1, 1], [0])
econ.econ_check(cert["holds"] and econ.verify_econ_receipt_integrity(cert)["verified"], "REF-CRN", "CRN cert failed")
edges_2t = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]
cert_hobs0 = econ.certify_crn_cutset_with_vk(5, edges_2t, [1] * 6, [0.001] * 6, [0])
econ.econ_check(
    (not cert_hobs0["holds"])
    and cert_hobs0["analytical_bound_status"] == "unavailable_hypothesis_failed"
    and "hobs0" in cert_hobs0["theorem_applicability"]["unsatisfied_hypotheses"],
    "REF-CRN-HOBS0",
    "Expected hobs0 fail-closed refusal",
)
print("CRN exact amplification lower bound:", cert["summary"]["amplification_lower_bound"])
```

### 5.3 Partial-Observation Harsanyi-Shapley Intervals and Resumable Query Rosters

```python
from fractions import Fraction
import economic_networks as econ

w4 = [Fraction(1, 2)] * 16
fresh = econ.compile_shapley_roster(4, 2, w4)
ckpt = econ.compile_shapley_roster(4, 2, w4, stop_after_rosters=25)
resumed = econ.compile_shapley_roster(4, 2, w4, resume=ckpt)
econ.econ_check(fresh["result_sha256"] == resumed["result_sha256"], "REF-SHAP-RES", "Shapley resumption mismatch")
econ.econ_check(fresh["optimal_radius"] == Fraction(2, 3), "REF-SHAP-RAD", "Unexpected minimax radius")
print("optimal 2-row Shapley radius:", fresh["optimal_radius"], "count:", len(fresh["optimal_rosters"]))
```

### 5.4 4-Way Council Governance Obstruction, Hall Plurality, and Held-Out Oversight

```python
from fractions import Fraction
import economic_networks as econ

scores = {
    econ.SIGNAL_ENDORSE: 1.0,
    econ.SIGNAL_ABSTENTION: 0.0,
    econ.SIGNAL_DISSENT: -1.0,
    econ.SIGNAL_UNHEARD_SILENCE: -0.5,
    econ.SIGNAL_VACANCY: -2.0,
}
gov = econ.certify_governance_obstruction_with_vk([1.0, 2.0, 3.0, 4.0], scores, quorum=2)
bal = econ.certify_ballot_plurality_with_vk({0: ("g", "r"), 1: ("g", "s"), 2: ("r", "s")}, "g")
rows = [econ.Row("t1", "c1", Fraction(1, 1)), econ.Row("t1", "c2", Fraction(2, 1)), econ.Row("t2", "c1", Fraction(3, 1))]
ho = econ.certify_held_out_oversight_with_vk(rows, "t2", "c2", proposed_value=Fraction(4, 1))
for c in (gov, bal, ho):
    econ.econ_check(c["holds"] and econ.verify_econ_receipt_integrity(c)["verified"], "REF-GOV", str(c["proposition_id"]))
print("governance, plurality & held-out oversight verified:", gov["holds"], bal["holds"], ho["holds"])
```
