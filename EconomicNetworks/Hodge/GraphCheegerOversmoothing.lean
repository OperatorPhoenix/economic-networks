import EconomicNetworks.Hodge.GraphCheegerOversmoothing.WeightedGraphCore
import EconomicNetworks.Hodge.GraphCheegerOversmoothing.CheegerHardHalf
import EconomicNetworks.Hodge.GraphCheegerOversmoothing.OversmoothingDichotomy

/-!
# Full Two-Sided Discrete Cheeger Inequality & Oversmoothing-vs-Bottleneck Dichotomy

Barrel umbrella re-exporting:
- `WeightedGraphCore`: weighted graph degree, volume, cut, conductance, Cheeger constant, Dirichlet
  energy, Rayleigh quotient, and the easy half `λ₂ ≤ 2 h_G`;
- `CheegerHardHalf`: volume-weighted median, measure-free threshold-sweep discrete coarea, the hard
  half `h_G² / 2 ≤ λ₂`, and the full two-sided theorem `h_G² / 2 ≤ λ₂ ≤ 2 h_G`;
- `OversmoothingDichotomy`: constant-sheaf spectral-gap bracket, exponential expander oversmoothing
  `(1 - η d h_G² / 2)^t`, eigenvalue-Jensen bottleneck slow decay `(1 - 2 η d ε)^t`, and barbell
  graph witnesses (`barbell8`, `weightedBarbell4Weights`).

Literature: Cheeger (1970); Alon & Milman (*JCTB* 1985); Chung (1997); Topping et al. (ICLR 2022,
`arXiv:2111.14522`).
-/
