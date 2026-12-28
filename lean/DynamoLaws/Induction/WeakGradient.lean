-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Basic

/-!
# Classical gradients are weak gradients, and `L²` norms as integrals
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ENNReal Gradient

theorem weak_gradient_of_contDiff {ff ph : E3 → ℝ} (hf : ContDiff ℝ 1 ff) (hp1 : ContDiff ℝ 1 ph)
    (hs : HasCompactSupport ph) (ii : Fin 3) :
    ∫ xx, ff xx * (∇ ph xx) ii = -∫ xx, (∇ ff xx) ii * ph xx := by
  have hg : ∀ {ff : E3 → ℝ}, ContDiff ℝ 1 ff → ∀ xx, (∇ ff xx) ii = fderiv ℝ ff xx (basisVec ii) := by
    intro ff hf xx
    have h1 := (hf.differentiable one_ne_zero xx).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at h1
    rw [h1.fderiv, InnerProductSpace.toDual_apply_apply, basisVec, EuclideanSpace.inner_single_right]
    simp
  simp only [hg hp1, hg hf]
  have hcs : HasCompactSupport (fderiv ℝ ph) := hs.fderiv (𝕜 := ℝ)
  have c1 := hf.continuous_fderiv one_ne_zero
  have c2 := hp1.continuous_fderiv one_ne_zero
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (c1.clm_apply continuous_const).mul hp1.continuous
    · exact hs.mul_left
  · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact hf.continuous.mul (c2.clm_apply continuous_const)
    · refine HasCompactSupport.mul_left ?_
      exact hcs.comp_left (g := fun LL : E3 →L[ℝ] ℝ => LL (basisVec ii)) rfl
  · exact (hf.continuous.mul hp1.continuous).integrable_of_hasCompactSupport hs.mul_left
  · exact fun xx _ => hf.differentiable one_ne_zero xx
  · exact fun xx _ => hp1.differentiable one_ne_zero xx

theorem eLpNorm_two_eq {XX VV : Type*} [MeasurableSpace XX] [NormedAddCommGroup VV] {mm : Measure XX}
    {ff : XX → VV} (hf : MemLp ff 2 mm) :
    eLpNorm ff 2 mm = ENNReal.ofReal (Real.sqrt (∫ xx, ‖ff xx‖ ^ 2 ∂mm)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  congr 1
  simp

/-- `‖f‖_{L²}² = ∫ |f|²`. -/
theorem eLpNorm_two_sq {XX VV : Type*} [MeasurableSpace XX] [NormedAddCommGroup VV] {mm : Measure XX}
    {ff : XX → VV} (hf : MemLp ff 2 mm) : eLpNorm ff 2 mm ^ 2 = ENNReal.ofReal (∫ xx, ‖ff xx‖ ^ 2 ∂mm) := by
  have h0 : 0 ≤ ∫ xx, ‖ff xx‖ ^ 2 ∂mm := integral_nonneg fun xx => by positivity
  rw [eLpNorm_two_eq hf, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt h0]

end DynamoLaws
