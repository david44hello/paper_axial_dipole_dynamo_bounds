-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.Time

/-!
# Young's inequality in time and passage to long-time averages
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- `α a + d ≤ P √a` gives `α² a + 2α d ≤ P²`. -/
theorem young_sq {al aa dd PP : ℝ} (hal : 0 < al) (ha : 0 ≤ aa) (h : al * aa + dd ≤ PP * Real.sqrt aa) :
    al ^ 2 * aa + 2 * al * dd ≤ PP ^ 2 := by
  have h1 := Real.sq_sqrt ha
  nlinarith [sq_nonneg (al * Real.sqrt aa - PP)]

theorem HasTimeAverage.const_mul {Tk : ℕ → ℝ} {FF : ℝ → ℝ≥0∞} {LL : ℝ≥0∞} (h : HasTimeAverage Tk FF LL)
    {cc : ℝ≥0∞} (hc : cc ≠ ∞) : HasTimeAverage Tk (fun tt => cc * FF tt) (cc * LL) := by
  unfold HasTimeAverage at h ⊢
  have h1 := ENNReal.Tendsto.const_mul h (Or.inr hc)
  refine h1.congr fun kk => ?_
  rw [lintegral_const_mul' _ _ hc]
  ring

/-- Averaging `k e + c y' ≤ F` for a bounded path `y`; `F = ∞` is allowed. -/
theorem average_of_linear {Tk : ℕ → ℝ} (hT : Tendsto Tk atTop atTop) {kk cc CC : ℝ} (hk : 0 ≤ kk)
    {ee yy dy : ℝ → ℝ} {FF : ℝ → ℝ≥0∞} (he : ∀ tt, 0 ≤ ee tt)
    (hy : ∀ TT, 0 ≤ TT → IntervalIntegrable dy volume 0 TT ∧ yy TT - yy 0 = ∫ tt in (0 : ℝ)..TT, dy tt)
    (hb : ∀ TT, 0 ≤ TT → |yy TT| ≤ CC)
    (hle : ∀ᵐ tt, 0 < tt → FF tt ≠ ∞ → kk * ee tt + cc * dy tt ≤ (FF tt).toReal) {LE LF : ℝ≥0∞}
    (hE : HasTimeAverage Tk (fun tt => ENNReal.ofReal (ee tt)) LE) (hF : HasTimeAverage Tk FF LF) :
    ENNReal.ofReal kk * LE ≤ LF := by
  refine timeAverage_le hT (yy := fun tt => cc * yy tt) (dy := fun tt => cc * dy tt) (CC := |cc| * CC)
    ?_ ?_ ?_ (hE.const_mul ENNReal.ofReal_ne_top) hF
  · intro TT hTT
    refine ⟨(hy TT hTT).1.const_mul cc, ?_⟩
    rw [intervalIntegral.integral_const_mul, ← (hy TT hTT).2]; ring
  · intro TT hTT
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb TT hTT) (abs_nonneg _)
  · filter_upwards [hle] with tt h ht
    by_cases hF0 : FF tt = ∞
    · rw [hF0]; simp
    have h1 := h ht hF0
    rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_toReal hF0]
    have h2 : 0 ≤ kk * ee tt := mul_nonneg hk (he tt)
    have h3 : 0 ≤ (FF tt).toReal := ENNReal.toReal_nonneg
    rcases le_total 0 (cc * dy tt) with h4 | h4
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h4), add_zero, ← ENNReal.ofReal_add h2 h4]
      exact ENNReal.ofReal_le_ofReal h1
    · rw [ENNReal.ofReal_of_nonpos h4, add_zero, ← ENNReal.ofReal_add h3 (neg_nonneg.2 h4)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The essential bound of a measurable function by its `L^∞` norm. -/
theorem ae_norm_le_toReal {XX VV : Type*} [MeasurableSpace XX] [NormedAddCommGroup VV] {mm : Measure XX}
    {ff : XX → VV} (hf : AEStronglyMeasurable ff mm) (h : eLpNorm ff ∞ mm ≠ ∞) :
    ∀ᵐ xx ∂mm, ‖ff xx‖ ≤ (eLpNorm ff ∞ mm).toReal := by
  rw [eLpNorm_exponent_top hf] at h ⊢
  filter_upwards [ae_le_eLpNormEssSup (f := ff) (μ := mm)] with xx hx
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono h hx

/-- Cauchy–Schwarz for nonnegative functions. -/
theorem integral_mul_le_sqrt {XX : Type*} [MeasurableSpace XX] {mm : Measure XX} {ff gg : XX → ℝ}
    (hf0 : ∀ xx, 0 ≤ ff xx) (hg0 : ∀ xx, 0 ≤ gg xx) (hf : AEStronglyMeasurable ff mm)
    (hg : AEStronglyMeasurable gg mm) (hf2 : Integrable (fun xx => ff xx ^ 2) mm)
    (hg2 : Integrable (fun xx => gg xx ^ 2) mm) :
    ∫ xx, ff xx * gg xx ∂mm ≤ Real.sqrt (∫ xx, ff xx ^ 2 ∂mm) * Real.sqrt (∫ xx, gg xx ^ 2 ∂mm) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have e2 : ENNReal.ofReal 2 = 2 := by simp
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (.of_forall hf0) (.of_forall hg0)
    (by rw [e2]; exact (memLp_two_iff_integrable_sq hf).2 hf2)
    (by rw [e2]; exact (memLp_two_iff_integrable_sq hg).2 hg2)
  simp only [Real.rpow_two] at h1
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact h1

end DynamoLaws
