import EconomicNetworks.Hodge.SinkhornOptimalTransportGeometry.KantorovichAndEntropicOT
import EconomicNetworks.Hodge.SinkhornOptimalTransportGeometry.SinkhornBirkhoffContraction
import EconomicNetworks.Hodge.SinkhornOptimalTransportGeometry.SinkhornSquaredHodgeConvergence

/-!
# Sinkhorn Optimal Transport Geometry, Entropic OT Hodge Invariance & Birkhoff–Hodge Contraction

Barrel umbrella re-exporting:
- `KantorovichAndEntropicOT`: Kantorovich–Rubinstein weak duality, exact discrete `W₁ = d_TV`
  attainment, Entropic OT Gibbs variational optimality, cost-shift invariance, and 4-corner Hodge /
  double-centering invariance (`Ω(log π*) = ε⁻¹ Ω(C)`);
- `SinkhornBirkhoffContraction`: Sinkhorn row/column Pythagorean KL descent, nonlinear
  Birkhoff–Bushell Hilbert projective contraction (`tanh(Ω(C) / (4 ε)) < 1`), and Sinkformer
  Dobrushin–Hodge contraction;
- `SinkhornSquaredHodgeConvergence`: diagonal-inversion Hilbert isometries, squared-Hodge `κ^(2t)`
  cycle contraction, runtime a-posteriori marginal TV certificates, primal coupling TV geometric
  rate, and the exact one-cycle `IsCoupling ↔ hodgeOscillation C = 0` criterion.

Literature: Birkhoff (1957); Kantorovich & Rubinstein (1958); Sinkhorn (1964); Franklin & Lorenz
(1989); Cuturi (NeurIPS 2013, `arXiv:1306.0895`); Peyré & Cuturi (`arXiv:1803.00567`); Sander et al.
(AISTATS 2022, `arXiv:2110.11773`).
-/
