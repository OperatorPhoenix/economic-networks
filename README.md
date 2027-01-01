# economic-networks

**Exact discrete-cent clearing, rational Hodge flow decomposition, and conditional certificate auditing for economic networks.**

Interbank ledgers settle in whole cents, and standard floating-point linear algebra breaks down on ill-conditioned network cycles. `economic-networks` checks integer-cent payment clearing, splits directed flows into gradient and cyclic components in exact rational arithmetic, bounds partially observed cooperative games, and audits weighted council voting rules. Every runtime check produces a SHA-256-sealed receipt backed by Lean 4 proofs.

> API parameters, provenance schemas, formal boundaries, and Lean 4 anchors are in [REFERENCE.md](REFERENCE.md).

---

## Where Continuous Clearing and Floating-Point Hodge Break

### 1. Whole-cent settlement breaks continuous clearing intuition

Banks pay in integer cents (`floor(100 * x)`), because no institution can remit a fraction of a cent it does not hold. Floor rounding can shrink two banks clearing `10¢` continuously down to `(1¢, 0¢)`, a `10×` drop in clearing volume. Inside a truncated search box below nominal obligations, clamped descending iteration can also halt at a vector that is *not* a clearing fixed point even when a genuine fixed point exists inside the box.

Take three banks each owing `$1.00`, with external cash `(1¢, 1¢, 0¢)`. Bank 0 splits payouts 50/50 to Banks 1 and 2, Bank 1 splits 50/50 to Banks 0 and 2, and Bank 2 pays outside the loop. Inside `[0, 2] × [0, 2] × [0, 1]` cents, evaluating **`(2¢, 2¢, 1¢)`** gives inflows `(2¢, 2¢, 2¢)`. Every bank receives at least what it pays, so descending iteration stops at `(2, 2, 1)` as the greatest feasible payment subsolution, even though Bank 2 receives `2¢` and pays only `1¢`. Yet at **`(1¢, 1¢, 1¢)`** inside that box, inflows are `(1.5¢, 1.5¢, 1.0¢)` and floor-cent rounding yields `(1¢, 1¢, 1¢)`: an exact discrete clearing fixed point below `(2, 2, 1)`.

### 2. Floating-point Hodge solvers fail from both sides

On a 3-cycle, standard 64-bit least-squares (`lstsq`) and numerical tolerances produce both false amplification and missed cycles:

| Oriented 3-Cycle Flow | Exact Rational Solve (`economic-networks`) | Standard `float64` `lstsq` / `10^-4` Tolerance |
| :--- | :--- | :--- |
| `[2^54, 1, -2^54]` | Harmonic `[1/3, 1/3, 1/3]`, energy `1/3`, drift `0` | Harmonic `[4.0, 1.0, -4.0]`, energy `33.0` (`99×` inflation) |
| `[1/20000, 1/20000, 1/20000]` | Exact harmonic energy `3/400000000`, `3×` cutset amplification | Norm `≈ 8.66e-5 < 10^-4` (labeled conservative) |

### 3. Scalar voting rules and unlabeled assumptions hide structural failures

In five-signal councils (`endorse`, `abstention`, `dissent`, `unheardSilence`, `vacancy`), no weighted scalar tally preserves the four-way distinction among enact, block, defer, and halt. In multi-step audits, treating an external assumption as a verified premise turns conditional calculations into false unconditional guarantees. `economic-networks` certifies council non-scalarizability, exact Shapley query intervals, and Hall ballot plurality, and isolates assumed premises inside conditional receipts that cannot be promoted to exact.

---

## Quickstart

```bash
pip install verification-kernel economic-networks
```

Run the built-in deterministic self-check across all six certificate families from the terminal:

```bash
economic-networks self-check
```

Or verify the 3-bank `(2, 2, 1)` vs. `(1, 1, 1)` discrete-cent clearing separation and an exact-rational conductance-weighted Hodge cutset certificate in Python:

```python
from fractions import Fraction
import economic_networks as econ

p3 = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]
e3 = [Fraction(1, 100), Fraction(1, 100), Fraction(0, 1)]
pi3 = [
    [Fraction(0), Fraction(1, 2), Fraction(1, 2)],
    [Fraction(1, 2), Fraction(0), Fraction(1, 2)],
    [Fraction(0), Fraction(0), Fraction(0)],
]
clear = econ.certify_clearing_with_vk(p3, e3, pi3, [0, 0, 0], [2, 2, 1])
crn = econ.certify_crn_cutset_with_vk(3, [(0, 1), (1, 2), (2, 0)], [1, 2, 3], [1, 1, 1], [0])
print("Greatest subsolution:", clear["summary"]["greatest_subsolution_cents"])
print("Exact fixed point inside box:", clear["summary"]["fixed_point_witness_cents"])
print("Exact cutset amplification lower bound:", crn["summary"]["amplification_lower_bound"])
```

---

## What Is Proved and Where It Stops

When the box upper bound covers every bank's nominal obligation, descending iteration is proved in Lean 4 to reach an exact discrete clearing fixed point or prove infeasibility. Without that obligation cap, the solver separates greatest pre-fixed subsolutions from fixed-point existence via an exact finite subbox scan.

Conductance-weighted cutset entropy amplification (`3×` on uniform 3-cycles, `7×` on heterogeneous `(1, 2, 4)` cycles when the fast edge is cut) holds provided outside-cutset residuals vanish. Whenever that premise fails, the certifier refuses to emit a bound. If an analyst supplies an external assumption, the receipt is marked conditional. Verification then refuses to promote an assumed premise into an exact or verified certificate, even across composed multi-step receipts.

Every proof certifies a property of a declared static ledger or game structure, with zero empirical claims about live market prices or real-world elections. Exact rational elimination removes numerical drift at the cost of growing fraction bit-lengths on large dense graphs. Executable multiplicative foreign-exchange arbitrage checks (`certify_fx_log_ftap`) live downstream in `relic-lenses`. See [REFERENCE.md](REFERENCE.md) for CLI subcommands, APIs, formal boundaries, and Lean 4 theorem anchors.

---

## Adjacent Tools in the Library

The discrete-lattice dichotomies and sheaf Hodge obstructions proved here carry over to neighboring packages: `exact-numerics` uses the same order-theoretic machinery for IEEE-754 abstract interpretation, while `relic` and `theia-communities` apply cyclic frustration and council voting walls to institutional oversight.

- Companion papers (`P05B` and `P05`): [Phoenix Open Library](https://github.com/OperatorPhoenix/open-library) (*Exact Economic Networks: Discrete-Cent Lattice Clearing Dichotomies, Exact Rational Cellular-Sheaf Hodge Decomposition, Conditional Provenance Auditing, and Cooperative Power Obstructions*)
- Upstream foundation: [`verification-kernel`](https://github.com/OperatorPhoenix/verification-kernel)
- Adjacent repositories: [`exact-numerics`](https://github.com/OperatorPhoenix/exact-numerics), [`relic`](https://github.com/OperatorPhoenix/relic), [`theia-communities`](https://github.com/OperatorPhoenix/theia-communities)
- Technical reference and license: [REFERENCE.md](REFERENCE.md), `MITNC-1.1` (`LicenseRef-MITNC-1.1`; see `LICENSE` and `CITATION.cff`)
