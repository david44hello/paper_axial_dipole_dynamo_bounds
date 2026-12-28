-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Defs

/-!
# The dual lower bound for the Ohmic dissipation

If all competitors have the same moment `∫ J·W = ∫ σ|W|²` against a field `W`, then `σ W` is the
unique minimizer of `∫ |J|²/σ`.
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

/-- Pointwise completion of the square, in `[0, ∞]`. -/
theorem ohmic_pointwise (ss : ℝ) (hs : 0 ≤ ss) (jj vv : E3) :
    ENNReal.ofReal (2 * ⟪jj, vv⟫ - ss * ‖vv‖ ^ 2) ≤ ‖jj‖ₑ ^ 2 / ENNReal.ofReal ss := by
  rcases hs.eq_or_lt with rfl | h
  · by_cases hj : jj = 0
    · simp [hj]
    · have h1 : ‖jj‖ₑ ^ 2 ≠ 0 := by simpa using hj
      simp [ENNReal.div_zero h1]
  · have e1 : ‖jj‖ₑ ^ 2 / ENNReal.ofReal ss = ENNReal.ofReal (‖jj‖ ^ 2 / ss) := by
      rw [ENNReal.ofReal_div_of_pos h, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [e1]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ h]
    have h2 := norm_sub_sq_real jj (ss • vv)
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h2
    nlinarith [sq_nonneg ‖jj - ss • vv‖]

theorem ofReal_integral_le {XX : Type*} [MeasurableSpace XX] {mu : Measure XX} {ff : XX → ℝ}
    (hf : Integrable ff mu) :
    ENNReal.ofReal (∫ xx, ff xx ∂mu) ≤ ∫⁻ xx, ENNReal.ofReal (ff xx) ∂mu := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le

variable {Om : Set E3} {sg : E3 → ℝ} {WW : E3 → E3}

/-- **Dual lower bound.** -/
theorem le_ohmic (hs : ∀ xx, 0 ≤ sg xx) {JJ : E3 → E3} {VV : ℝ}
    (hJW : IntegrableOn (fun xx => ⟪JJ xx, WW xx⟫) Om)
    (hW : IntegrableOn (fun xx => sg xx * ‖WW xx‖ ^ 2) Om)
    (h1 : ∫ xx in Om, ⟪JJ xx, WW xx⟫ = VV) (h2 : ∫ xx in Om, sg xx * ‖WW xx‖ ^ 2 = VV) :
    ENNReal.ofReal VV ≤ ohmic Om sg JJ := by
  have h3 : VV = ∫ xx in Om, (2 * ⟪JJ xx, WW xx⟫ - sg xx * ‖WW xx‖ ^ 2) := by
    rw [integral_sub (hJW.const_mul 2) hW, integral_const_mul, h1, h2]; ring
  calc ENNReal.ofReal VV
      ≤ ∫⁻ xx in Om, ENNReal.ofReal (2 * ⟪JJ xx, WW xx⟫ - sg xx * ‖WW xx‖ ^ 2) := by
        rw [h3]; exact ofReal_integral_le ((hJW.const_mul 2).sub hW)
    _ ≤ ohmic Om sg JJ := lintegral_mono fun xx => ohmic_pointwise _ (hs xx) _ _

/-- The dissipation of `σ W` is `∫ σ |W|²`. -/
theorem ohmic_smul (hs : ∀ xx, 0 ≤ sg xx)
    (hW : IntegrableOn (fun xx => sg xx * ‖WW xx‖ ^ 2) Om) :
    ohmic Om sg (fun xx => sg xx • WW xx) = ENNReal.ofReal (∫ xx in Om, sg xx * ‖WW xx‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal hW
    (.of_forall fun xx => mul_nonneg (hs xx) (sq_nonneg _))]
  apply lintegral_congr
  intro xx
  rcases (hs xx).eq_or_lt with h | h
  · simp [← h]
  · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_div_of_pos h,
      norm_smul, Real.norm_eq_abs, abs_of_pos h]
    congr 1; field_simp

/-- **Uniqueness.** A competitor with the minimal dissipation equals `σ W`. -/
theorem eq_of_ohmic_le (hs : ∀ xx, 0 ≤ sg xx) (hsm : AEStronglyMeasurable sg (volume.restrict Om))
    {JJ : E3 → E3} (hJm : AEStronglyMeasurable JJ (volume.restrict Om))
    {VV : ℝ}
    (hJW : IntegrableOn (fun xx => ⟪JJ xx, WW xx⟫) Om)
    (hW : IntegrableOn (fun xx => sg xx * ‖WW xx‖ ^ 2) Om)
    (h1 : ∫ xx in Om, ⟪JJ xx, WW xx⟫ = VV) (h2 : ∫ xx in Om, sg xx * ‖WW xx‖ ^ 2 = VV)
    (hle : ohmic Om sg JJ ≤ ENNReal.ofReal VV) :
    JJ =ᵐ[volume.restrict Om] fun xx => sg xx • WW xx := by
  have hV : 0 ≤ VV := by
    rw [← h2]; exact integral_nonneg fun xx => mul_nonneg (hs xx) (sq_nonneg _)
  have hfin : ohmic Om sg JJ ≠ ∞ := (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hm : AEMeasurable (fun xx => ‖JJ xx‖ₑ ^ 2 / ENNReal.ofReal (sg xx)) (volume.restrict Om) :=
    (hJm.eNorm.pow_const 2).div hsm.aemeasurable.ennreal_ofReal
  have hlt := ae_lt_top' hm hfin
  set QQ : E3 → ℝ := fun xx => (‖JJ xx‖ₑ ^ 2 / ENNReal.ofReal (sg xx)).toReal with hQ
  have hQint : IntegrableOn QQ Om := integrable_toReal_of_lintegral_ne_top hm hfin
  have hQval : ∫ xx in Om, QQ xx = (ohmic Om sg JJ).toReal := integral_toReal hm hlt
  have hQle : ∫ xx in Om, QQ xx ≤ VV := by
    rw [hQval]; exact ENNReal.toReal_le_of_le_ofReal hV hle
  have hform : ∀ᵐ xx ∂volume.restrict Om,
      0 ≤ QQ xx - (2 * ⟪JJ xx, WW xx⟫ - sg xx * ‖WW xx‖ ^ 2) ∧
      (QQ xx - (2 * ⟪JJ xx, WW xx⟫ - sg xx * ‖WW xx‖ ^ 2) = 0 → JJ xx = sg xx • WW xx) := by
    filter_upwards [hlt] with xx hx
    rcases (hs xx).eq_or_lt with h | h
    · have hj : JJ xx = 0 := by
        by_contra hj
        have h3 : ‖JJ xx‖ₑ ^ 2 ≠ 0 := by simpa using hj
        rw [← h, ENNReal.ofReal_zero, ENNReal.div_zero h3] at hx
        exact lt_irrefl _ hx
      simp [hQ, hj, ← h]
    · have e1 : QQ xx = ‖JJ xx‖ ^ 2 / sg xx := by
        rw [hQ]
        simp only [← ofReal_norm]
        rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_div_of_pos h,
          ENNReal.toReal_ofReal (by positivity)]
      have h4 := norm_sub_sq_real (JJ xx) (sg xx • WW xx)
      rw [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h4
      have e2 : QQ xx - (2 * ⟪JJ xx, WW xx⟫ - sg xx * ‖WW xx‖ ^ 2)
          = ‖JJ xx - sg xx • WW xx‖ ^ 2 / sg xx := by
        rw [e1, h4]; field_simp; ring
      rw [e2]
      refine ⟨by positivity, fun h5 => ?_⟩
      have h6 : ‖JJ xx - sg xx • WW xx‖ ^ 2 = 0 := by
        rcases div_eq_zero_iff.1 h5 with h7 | h7
        · exact h7
        · exact absurd h7 h.ne'
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6))
  have hDint : IntegrableOn
      (fun xx => QQ xx - (2 * ⟪JJ xx, WW xx⟫ - sg xx * ‖WW xx‖ ^ 2)) Om :=
    hQint.sub ((hJW.const_mul 2).sub hW)
  have hD0 : ∫ xx in Om, (QQ xx - (2 * ⟪JJ xx, WW xx⟫ - sg xx * ‖WW xx‖ ^ 2)) = 0 := by
    apply le_antisymm
    · have e5 : ∫ xx in Om, (QQ xx - (2 * ⟪JJ xx, WW xx⟫ - sg xx * ‖WW xx‖ ^ 2))
          = (∫ xx in Om, QQ xx) - ∫ xx in Om, (2 * ⟪JJ xx, WW xx⟫ - sg xx * ‖WW xx‖ ^ 2) :=
        integral_sub hQint ((hJW.const_mul 2).sub hW)
      have e6 : ∫ xx in Om, (2 * ⟪JJ xx, WW xx⟫ - sg xx * ‖WW xx‖ ^ 2)
          = (∫ xx in Om, 2 * ⟪JJ xx, WW xx⟫) - ∫ xx in Om, sg xx * ‖WW xx‖ ^ 2 :=
        integral_sub (hJW.const_mul 2) hW
      rw [e5, e6, integral_const_mul, h1, h2]; linarith
    · exact integral_nonneg_of_ae (hform.mono fun xx h => h.1)
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hform.mono fun xx h => h.1) hDint).1 hD0
  filter_upwards [hz, hform] with xx h3 h4 using h4.2 h3

end DynamoLaws
