-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import DynamoLaws.Support.MagneticThreshold.Defs.Further

/-! # Symmetric rearrangement: existence, comparison and potentials -/

@[expose] public section

open _root_.MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- The rearranged gas has the same integral of every power. -/
theorem IsRearrangement.lintegral_rpow {ρ σ : E3 → ℝ} (hρ : IsDensity ρ) (hσ : IsRearrangement ρ σ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ENNReal.ofReal (σ x ^ p) = ∫⁻ x, ENNReal.ofReal (ρ x ^ p) := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul volume (ae_of_all _ hσ.nonneg) hσ.measurable.aemeasurable hp,
    lintegral_rpow_eq_lintegral_meas_lt_mul volume (ae_of_all _ hρ.nonneg) hρ.integrable.aestronglyMeasurable.aemeasurable hp]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun c hc => ?_
  rw [hσ.volume_eq c hc]

end MagneticThreshold

end
