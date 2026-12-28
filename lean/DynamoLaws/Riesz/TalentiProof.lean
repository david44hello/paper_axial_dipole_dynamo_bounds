-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Basic
public import DynamoLaws.Support.MagneticThreshold.Proofs.SharpSobolev

/-!
# The sharp Sobolev inequality is a theorem

The statement `TalentiInequality` follows from the proof of the sharp Sobolev inequality for
nonnegative Lipschitz functions with compact support.
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Gradient

theorem norm_fderiv_abs_le {ff : E3 → ℝ} (hf : Differentiable ℝ ff) (xx : E3) :
    ‖fderiv ℝ (fun yy => |ff yy|) xx‖ ≤ ‖fderiv ℝ ff xx‖ := by
  by_cases h0 : ff xx = 0
  · have hmin : IsLocalMin (fun yy => |ff yy|) xx :=
      .of_forall fun yy => by simp only [h0, abs_zero]; exact abs_nonneg _
    rw [hmin.fderiv_eq_zero, norm_zero]; exact norm_nonneg _
  · have h1 := (hasDerivAt_abs h0).comp_hasFDerivAt xx (hf xx).hasFDerivAt
    rw [show (fun yy => |ff yy|) = abs ∘ ff from rfl, h1.fderiv, norm_smul]
    have h2 : ‖((SignType.sign (ff xx) : SignType) : ℝ)‖ ≤ 1 := by
      rcases lt_or_gt_of_ne h0 with h | h <;> simp [h]
    exact mul_le_of_le_one_left (norm_nonneg _) h2

theorem sobolevS3_sq_inv : (sobolevS3 ^ 2)⁻¹ = 3 * (Real.pi / 2) ^ (4 / 3 : ℝ) := by
  have hp := Real.pi_pos
  have h1 : (4 / Real.pi ^ 2 : ℝ) = ((Real.pi / 2) ^ (2 : ℝ))⁻¹ := by
    rw [Real.rpow_two]; field_simp; norm_num
  have h2 : ((4 / Real.pi ^ 2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = ((Real.pi / 2) ^ (4 / 3 : ℝ))⁻¹ := by
    rw [h1, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
    norm_num
  rw [sobolevS3, mul_pow, h2, inv_pow, Real.sq_sqrt (by norm_num)]
  rw [mul_inv, inv_inv, inv_inv]

/-- **The sharp Sobolev inequality**, in the form used as `TalentiInequality`. -/
theorem talentiInequality : TalentiInequality := by
  intro ff hf hc
  have hf1 : ContDiff ℝ 1 ff := hf.of_le (by exact_mod_cast le_top)
  have hdiff : Differentiable ℝ ff := hf1.differentiable one_ne_zero
  obtain ⟨KK, hK⟩ := hf1.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have hvL : LipschitzWith KK fun xx => |ff xx| :=
    LipschitzWith.of_dist_le_mul fun xx yy => by
      refine le_trans ?_ (hK.dist_le_mul xx yy)
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_abs_sub_abs_le_abs_sub _ _
  have hvc : HasCompactSupport fun xx => |ff xx| := hc.comp_left (g := fun tt : ℝ => |tt|) abs_zero
  have hmain := MagneticThreshold.sharp_sobolev hvL hvc fun xx => abs_nonneg _
  have hcg := continuous_gradient hf1
  have hcs : HasCompactSupport (∇ ff) := by
    have := hc.fderiv (𝕜 := ℝ)
    exact this.comp_left (g := (InnerProductSpace.toDual ℝ E3).symm) (map_zero _)
  have hI2 : Integrable fun xx => ‖∇ ff xx‖ ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (hcg.norm.pow 2)
      (HasCompactSupport.comp_left (g := fun vv : E3 => ‖vv‖ ^ 2) hcs (by simp))
  have hle : ∫ xx, ‖fderiv ℝ (fun yy => |ff yy|) xx‖ ^ 2 ≤ ∫ xx, ‖∇ ff xx‖ ^ 2 := by
    apply integral_mono_of_nonneg (.of_forall fun xx => by positivity) hI2
    refine .of_forall fun xx => ?_
    have h1 : ‖∇ ff xx‖ = ‖fderiv ℝ ff xx‖ := (InnerProductSpace.toDual ℝ E3).symm.norm_map _
    simp only [h1]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_abs_le hdiff xx) 2
  have h6 : ∀ xx, |ff xx| ^ 6 = ff xx ^ 6 := fun xx => by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_abs, ← pow_mul]
  simp only [h6] at hmain
  have hS : 0 < sobolevS3 := by unfold sobolevS3; positivity
  -- norms as integrals
  have hm6 : MemLp ff 6 volume := hf1.continuous.memLp_of_hasCompactSupport hc
  have hm2 : MemLp (∇ ff) 2 volume := hcg.memLp_of_hasCompactSupport hcs
  have e6 : eLpNorm ff 6 volume = ENNReal.ofReal ((∫ xx, ff xx ^ 6) ^ (1 / 6 : ℝ)) := by
    rw [hm6.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    congr 1
    norm_num
    congr 1
    refine integral_congr_ae (.of_forall fun xx => ?_)
    exact h6 xx
  have e2 : eLpNorm (∇ ff) 2 volume = ENNReal.ofReal ((∫ xx, ‖∇ ff xx‖ ^ 2) ^ (1 / 2 : ℝ)) := by
    rw [hm2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    congr 1
    norm_num
  rw [e6, e2, ← ENNReal.ofReal_mul hS.le]
  apply ENNReal.ofReal_le_ofReal
  have hA : 0 ≤ ∫ xx, ff xx ^ 6 := integral_nonneg fun xx => by
    have : ff xx ^ 6 = (ff xx ^ 3) ^ 2 := by ring
    simp only [this]; positivity
  have hB : 0 ≤ ∫ xx, ‖∇ ff xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  apply le_of_sq_le_sq _ (by positivity)
  have s1 : ((∫ xx, ff xx ^ 6) ^ (1 / 6 : ℝ)) ^ 2 = (∫ xx, ff xx ^ 6) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA]; norm_num
  have s2 : ((∫ xx, ‖∇ ff xx‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 = ∫ xx, ‖∇ ff xx‖ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB]; norm_num
  rw [mul_pow, s1, s2]
  have h7 := hmain.trans hle
  rw [← sobolevS3_sq_inv, inv_mul_le_iff₀ (by positivity)] at h7
  exact h7

end DynamoLaws
