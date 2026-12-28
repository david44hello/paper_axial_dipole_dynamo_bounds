-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.FluxGradient

/-!
# Square integrability of decaying fields and of their azimuthal averages
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- A continuous field that is `O(r⁻³)` obeys `|B| ≤ C (1+r)⁻³` everywhere, and so does its azimuthal
average. -/
theorem exists_decay_bound {BB : E3 → E3} (hB : Continuous BB)
    (hdec : ∃ CC R0 : ℝ, 0 < R0 ∧ ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3) :
    ∃ CC : ℝ, 0 ≤ CC ∧ ∀ xx, ‖BB xx‖ ≤ CC * (1 + ‖xx‖) ^ (-3 : ℝ) ∧
      ‖axMeanField BB xx‖ ≤ CC * (1 + ‖xx‖) ^ (-3 : ℝ) := by
  obtain ⟨C0, R0, hR0, hd0⟩ := hdec
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall (0 : E3) R0).exists_bound_of_continuousOn hB.continuousOn
  obtain ⟨C2, hC2, hdec⟩ : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ xx, ‖BB xx‖ ≤ C2 * (1 + ‖xx‖) ^ (-3 : ℝ) := by
    have hC1' : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0 (by simp [hR0.le]))
    have hC0 : 0 ≤ |C0| := abs_nonneg _
    refine ⟨C1 * (1 + R0) ^ 3 + |C0| * ((1 + R0) / R0) ^ 3, by positivity, fun xx => ?_⟩
    have hp : 0 < 1 + ‖xx‖ := by positivity
    rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rcases le_or_gt ‖xx‖ R0 with h | h
    · have h1 := hC1 xx (by rwa [mem_closedBall_zero_iff])
      calc ‖BB xx‖ * (1 + ‖xx‖) ^ 3 ≤ C1 * (1 + R0) ^ 3 := by gcongr
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have hx : 0 < ‖xx‖ := hR0.trans h
      have h1 := (hd0 xx h.le).trans (div_le_div_of_nonneg_right (le_abs_self C0) (by positivity))
      have h2 : 1 + ‖xx‖ ≤ (1 + R0) / R0 * ‖xx‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hR0]; nlinarith
      calc ‖BB xx‖ * (1 + ‖xx‖) ^ 3 ≤ |C0| / ‖xx‖ ^ 3 * ((1 + R0) / R0 * ‖xx‖) ^ 3 := by gcongr
        _ = |C0| * ((1 + R0) / R0) ^ 3 := by field_simp
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  refine ⟨C2, hC2, fun xx => ⟨hdec xx, ?_⟩⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : ‖∫ ta in (0 : ℝ)..2 * Real.pi, rotZ (-ta) (BB (rotZ ta xx))‖
      ≤ C2 * (1 + ‖xx‖) ^ (-3 : ℝ) * |2 * Real.pi - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro ta _
    rw [norm_rotZ]
    have := hdec (rotZ ta xx)
    rwa [norm_rotZ] at this
  rw [sub_zero, abs_of_pos hpi] at h1
  rw [axMeanField, norm_smul, Real.norm_of_nonneg (inv_pos.2 hpi).le, inv_mul_le_iff₀ hpi]
  linarith

theorem memLp_two_of_decay {VV : Type*} [NormedAddCommGroup VV] {FF : E3 → VV} {CC : ℝ}
    (hF : AEStronglyMeasurable FF volume) (hC : 0 ≤ CC)
    (hd : ∀ xx, ‖FF xx‖ ≤ CC * (1 + ‖xx‖) ^ (-3 : ℝ)) : MemLp FF 2 volume := by
  have h1 : MemLp (fun xx : E3 => (1 + ‖xx‖) ^ (-3 : ℝ)) 2 volume := by
    have hpp : ∀ xx : E3, 1 + ‖xx‖ ≠ 0 := fun xx => by positivity
    have hc : Continuous fun xx : E3 => (1 + ‖xx‖) ^ (-3 : ℝ) :=
      (continuous_const.add continuous_norm).rpow_const fun xx => Or.inl (hpp xx)
    rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
    have h2 := integrable_one_add_norm (E := E3) (μ := volume) (r := 6) (by
      rw [finrank_euclideanSpace_fin]; norm_num)
    refine h2.congr (.of_forall fun xx => ?_)
    have hp : 0 < 1 + ‖xx‖ := by positivity
    simp only []
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
  refine (h1.const_mul CC).mono hF (.of_forall fun xx => ?_)
  have hp : 0 ≤ CC * (1 + ‖xx‖) ^ (-3 : ℝ) := by positivity
  rw [Real.norm_of_nonneg hp]
  exact hd xx

end DynamoLaws
