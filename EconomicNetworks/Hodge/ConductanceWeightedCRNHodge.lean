import EconomicNetworks.Hodge.ConductanceWeightedCRNHodge.OnsagerMetricAndHodge
import EconomicNetworks.Hodge.ConductanceWeightedCRNHodge.CutsetAndCycleAmplification
import EconomicNetworks.Hodge.ConductanceWeightedCRNHodge.ConcreteCycleWitnesses

/-!
# Linear-Response Chemical Reaction Networks: Conductance-Weighted Hodge Decomposition & Cutset Localization of Hidden Housekeeping Entropy Production

Thin barrel re-exporting all three submodules of `EconomicNetworks.Hodge.ConductanceWeightedCRNHodge`:
1. `OnsagerMetricAndHodge`: Onsager conductance-weighted `C¹` metric, housekeeping EPR,
   exact Pythagorean split, Prigogine minimum EPR, weighted Hodge decomposition/uniqueness, and
   the 4-way Wegscheider/Kolmogoroff exact detailed balance characterization.
2. `CutsetAndCycleAmplification`: main cutset localization theorem for hidden housekeeping EPR
   under apparent detailed balance, impossibility corollary, and exact conductance-weighted
   single-edge suppressed-reaction false equilibrium amplification `L(e*) * ∑ (L e)⁻¹` on `C_n`.
3. `ConcreteCycleWitnesses`: heterogeneous 3-reaction cycle (`L = (1, 2, 4)`, `7×` fast-reaction
   and `(7/4)×` slow-reaction blowup + multi-edge cutset `{1, 2}`) and uniform `3×` witnesses.
-/
