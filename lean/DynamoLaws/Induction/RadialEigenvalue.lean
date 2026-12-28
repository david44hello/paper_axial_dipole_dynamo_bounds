-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.RadialPolar
public import DynamoLaws.Induction.RadialTrial
public import DynamoLaws.Induction.RadialIdentity
public import DynamoLaws.Induction.WeakGradient

/-!
# The radial eigenvalue `μ₁(χ)`
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient ENNReal NNReal

theorem radialEigenvalue_bddBelow (ri ro : ℝ) :
    ∀ qq ∈ {qq | ∃ ww GG, RadialTrial ww GG ∧ IntegrableOn (fun xx => ww xx ^ 2) (shell ri ro) ∧
      0 < ∫ xx in shell ri ro, ww xx ^ 2 ∧
      qq = ro ^ 2 * (∫ xx, ‖GG xx‖ ^ 2) / ∫ xx in shell ri ro, ww xx ^ 2}, 0 ≤ qq := by
  rintro qq ⟨ww, GG, -, -, h1, rfl⟩
  have h2 : 0 ≤ ∫ xx, ‖GG xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  positivity

theorem radialEigenvalue_nonneg (ri ro : ℝ) : 0 ≤ radialEigenvalue ri ro :=
  Real.sInf_nonneg (radialEigenvalue_bddBelow ri ro)

/-- The defining inequality of `μ₁`. -/
theorem radialEigenvalue_le {ri ro : ℝ} {ww : E3 → ℝ} {GG : E3 → E3} (hw : RadialTrial ww GG)
    (hi : IntegrableOn (fun xx => ww xx ^ 2) (shell ri ro)) :
    radialEigenvalue ri ro * ∫ xx in shell ri ro, ww xx ^ 2 ≤ ro ^ 2 * ∫ xx, ‖GG xx‖ ^ 2 := by
  have h0 : 0 ≤ ∫ xx in shell ri ro, ww xx ^ 2 := integral_nonneg fun xx => by positivity
  have h2 : 0 ≤ ∫ xx, ‖GG xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  rcases h0.eq_or_lt with h | h
  · rw [← h, mul_zero]; positivity
  · rw [← le_div_iff₀ h]
    exact csInf_le ⟨0, radialEigenvalue_bddBelow ri ro⟩ ⟨ww, GG, hw, hi, h, rfl⟩

theorem le_radialEigenvalue_one {ch mm : ℝ} (hne : ∃ ww GG, RadialTrial ww GG ∧
      IntegrableOn (fun xx => ww xx ^ 2) (shell ch 1) ∧ 0 < ∫ xx in shell ch 1, ww xx ^ 2)
    (h : ∀ ww GG, RadialTrial ww GG → IntegrableOn (fun xx => ww xx ^ 2) (shell ch 1) →
      mm * ∫ xx in shell ch 1, ww xx ^ 2 ≤ ∫ xx, ‖GG xx‖ ^ 2) : mm ≤ radialEigenvalue ch 1 := by
  obtain ⟨w0, G0, a1, a2, a3⟩ := hne
  unfold radialEigenvalue
  refine le_csInf ⟨_, ⟨w0, G0, a1, a2, a3, rfl⟩⟩ ?_
  rintro qq ⟨ww, GG, h1, h2, h3, rfl⟩
  rw [one_pow, one_mul, le_div_iff₀ h3]
  exact h ww GG h1 h2

/-- `μ₁(0) = π²`. -/
theorem radialEigenvalue_ball : radialEigenvalue 0 1 = Real.pi ^ 2 := by
  obtain ⟨w0, G0, a1, a2, a3, a4⟩ := exists_radialTrial_ball
  apply le_antisymm
  · refine csInf_le ⟨0, radialEigenvalue_bddBelow 0 1⟩ ⟨w0, G0, a1, a2, a3, ?_⟩
    rw [a4]; field_simp
  · apply le_radialEigenvalue_one ⟨w0, G0, a1, a2, a3⟩
    intro ww GG hw _
    have := (radialTrial_smooth_bound (cc := 1) (measurableSet_shell 0 1) (isBounded_shell' 0 1)
      (sq_nonneg Real.pi) (fun WW h1 h2 h3 => by
        rw [one_mul]; exact radial_smooth_bound_ball h1 h2 h3) hw).2
    rwa [one_mul] at this

/-- `μ₁(χ) ≥ π²` on every shell. -/
theorem pi_sq_le_radialEigenvalue {ch : ℝ} (h0 : 0 ≤ ch) (h1 : ch < 1) :
    Real.pi ^ 2 ≤ radialEigenvalue ch 1 := by
  rcases h0.eq_or_lt with rfl | hc
  · exact radialEigenvalue_ball.ge
  obtain ⟨w0, G0, a1, a2, a3, -⟩ := exists_radialTrial_shell hc h1
  apply le_radialEigenvalue_one ⟨w0, G0, a1, a2, a3⟩
  intro ww GG hw _
  obtain ⟨b1, b2⟩ := radialTrial_smooth_bound (cc := 1) (measurableSet_shell 0 1) (isBounded_shell' 0 1)
    (sq_nonneg Real.pi) (fun WW h1 h2 h3 => by
      rw [one_mul]; exact radial_smooth_bound_ball h1 h2 h3) hw
  rw [one_mul] at b2
  refine le_trans ?_ b2
  gcongr
  · exact .of_forall fun xx => by positivity
  · exact shell_subset le_rfl h0

/-- **Theorem 3, two-sided bound for `μ₁(χ)`**:
`3/(1-χ) - 9 ≤ μ₁(χ) ≤ 3/(1-χ) + 4/χ` for `0 < χ < 1`. -/
theorem radialEigenvalue_bounds {ch : ℝ} (h0 : 0 < ch) (h1 : ch < 1) :
    3 / (1 - ch) - 9 ≤ radialEigenvalue ch 1 ∧
      radialEigenvalue ch 1 ≤ 3 / (1 - ch) + 4 / ch := by
  obtain ⟨w0, G0, a1, a2, a3, a4⟩ := exists_radialTrial_shell h0 h1
  constructor
  · rcases le_or_gt (3 / (1 - ch) - 9) 0 with hn | hp
    · exact hn.trans (radialEigenvalue_nonneg _ _)
    apply le_radialEigenvalue_one ⟨w0, G0, a1, a2, a3⟩
    intro ww GG hw _
    have := (radialTrial_smooth_bound (cc := 1) (measurableSet_shell ch 1) (isBounded_shell' ch 1)
      hp.le (fun WW b1 b2 b3 => by
        rw [one_mul]; exact radial_smooth_bound_shell b1 b2 b3 h0 h1) hw).2
    rwa [one_mul] at this
  · refine (csInf_le ⟨0, radialEigenvalue_bddBelow ch 1⟩ ⟨w0, G0, a1, a2, a3, rfl⟩).trans ?_
    rw [one_pow, one_mul, div_le_iff₀ a3]
    exact a4

/-- **Theorem 3, thin-shell asymptotics**: `(1-χ) μ₁(χ) → 3` as `χ → 1⁻`. -/
theorem radialEigenvalue_thin_shell :
    Tendsto (fun ch => (1 - ch) * radialEigenvalue ch 1) (𝓝[<] 1) (𝓝 3) := by
  have hmem : ∀ᶠ ch : ℝ in 𝓝[<] 1, 0 < ch ∧ ch < 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos)] with ch h1 h2
      using ⟨h2, h1⟩
  have hl : Tendsto (fun ch : ℝ => 3 - 9 * (1 - ch)) (𝓝[<] 1) (𝓝 3) := by
    have : ContinuousAt (fun ch : ℝ => 3 - 9 * (1 - ch)) 1 := by fun_prop
    have h2 := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using h2
  have hu : Tendsto (fun ch : ℝ => 3 + 4 * (1 - ch) / ch) (𝓝[<] 1) (𝓝 3) := by
    have : ContinuousAt (fun ch : ℝ => 3 + 4 * (1 - ch) / ch) 1 := by
      apply ContinuousAt.add continuousAt_const
      exact ContinuousAt.div (by fun_prop) continuousAt_id one_ne_zero
    have h2 := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hmem] with ch h
    have h3 : 0 < 1 - ch := by linarith [h.2]
    have h4 := mul_le_mul_of_nonneg_left (radialEigenvalue_bounds h.1 h.2).1 h3.le
    calc 3 - 9 * (1 - ch) = (1 - ch) * (3 / (1 - ch) - 9) := by field_simp
      _ ≤ _ := h4
  · filter_upwards [hmem] with ch h
    have h3 : 0 < 1 - ch := by linarith [h.2]
    have h4 := mul_le_mul_of_nonneg_left (radialEigenvalue_bounds h.1 h.2).2 h3.le
    calc _ ≤ (1 - ch) * (3 / (1 - ch) + 4 / ch) := h4
      _ = _ := by have := h.1.ne'; field_simp

theorem radialEigenvalue_pos {ri ro : ℝ} (hi : 0 ≤ ri) (hio : ri < ro) :
    0 < radialEigenvalue ri ro := by
  have ho := lt_of_le_of_lt hi hio
  rw [radialEigenvalue_scale hi ho]
  exact lt_of_lt_of_le (by positivity) (pi_sq_le_radialEigenvalue (div_nonneg hi ho.le)
    ((div_lt_one ho).2 hio))

/-- The radial variable `w = x·B` of a solution is a trial function. -/
theorem radialTrial_radialField {mu0 : ℝ} {Om : Set E3} {JJ BB : E3 → E3} (hB : Continuous BB)
    (hdec : ∃ CC R0 : ℝ, 0 < R0 ∧ ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3)
    (hF : IsFieldOf mu0 Om JJ BB) (hO : MeasurableSet Om) (hb : Bornology.IsBounded Om)
    (hJ : IntegrableOn JJ Om) (hw : ContDiff ℝ 1 (radialField BB)) :
    RadialTrial (radialField BB) (∇ (radialField BB)) where
  locallyIntegrable := hw.continuous.locallyIntegrable
  gradient_mem := by
    rw [memLp_two_iff_integrable_sq_norm (continuous_gradient hw).aestronglyMeasurable]
    exact (integral_gradient_radialField_sq hB hdec hF hO hb hJ hw).1
  weak_gradient ph hph hs ii :=
    weak_gradient_of_contDiff hw (hph.of_le (by exact_mod_cast le_top)) hs ii
  zero_mean := .of_forall fun _ hr => sphere_mean_radialField hB hF.gauss hr

end DynamoLaws
