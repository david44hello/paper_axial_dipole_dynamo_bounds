-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Defs

/-!
# Exponential decay of absolutely continuous functions
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient ENNReal NNReal

/-- Gronwall's inequality for an absolutely continuous function given as an integral. -/
theorem decay_of_integral {yy dy : ℝ → ℝ} {cc : ℝ} (hy : ∀ TT, 0 ≤ TT →
      IntervalIntegrable dy volume 0 TT ∧ yy TT - yy 0 = ∫ tt in (0 : ℝ)..TT, dy tt)
    (hle : ∀ᵐ tt, 0 < tt → dy tt ≤ -cc * yy tt) {TT : ℝ} (hT : 0 ≤ TT) :
    yy TT ≤ yy 0 * Real.exp (-cc * TT) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 TT)
  have hmem : ∀ᵐ xx ∂μ, xx ∈ Ioc 0 TT := ae_restrict_mem measurableSet_Ioc
  have hdy : Integrable dy μ := (hy TT hT).1.1
  have hexp_cont : Continuous (fun tt : ℝ => Real.exp (cc * tt)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hexp_int : Integrable (fun tt : ℝ => Real.exp (cc * tt)) μ :=
    (hexp_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hftc : ∀ aa bb : ℝ,
      ∫ tt in aa..bb, cc * Real.exp (cc * tt) = Real.exp (cc * bb) - Real.exp (cc * aa) := by
    intro aa bb
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro tt _
      have h1 : HasDerivAt (fun x : ℝ => cc * x) cc tt := by
        simpa only [mul_one] using (hasDerivAt_id' tt).const_mul cc
      convert h1.exp using 1
      ring
    · exact (continuous_const.mul hexp_cont).intervalIntegrable aa bb
  have hg_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.exp (cc * p.1) * dy p.2) (μ.prod μ) :=
    (hexp_cont.comp continuous_fst).aestronglyMeasurable.mul
      (hdy.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hg_int : Integrable (fun p : ℝ × ℝ => Real.exp (cc * p.1) * dy p.2) (μ.prod μ) := by
    rw [integrable_prod_iff hg_meas]
    refine ⟨Eventually.of_forall fun tt => hdy.const_mul (Real.exp (cc * tt)), ?_⟩
    have hnorm : (fun tt => ∫ ss, ‖Real.exp (cc * tt) * dy ss‖ ∂μ) =
        fun tt => Real.exp (cc * tt) * ∫ ss, ‖dy ss‖ ∂μ := by
      ext tt
      simp_rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), integral_const_mul]
    rw [hnorm]
    exact hexp_int.mul_const _
  let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let F : ℝ → ℝ → ℝ := fun tt ss =>
    S.indicator (fun p : ℝ × ℝ => Real.exp (cc * p.1) * dy p.2) (tt, ss)
  have hF : Integrable (Function.uncurry F) (μ.prod μ) := hg_int.indicator hS
  have hinner_left : ∀ tt ∈ Ioc 0 TT,
      ∫ ss, F tt ss ∂μ = Real.exp (cc * tt) * (yy tt - yy 0) := by
    intro tt htt
    have hfeq : ∀ ss, F tt ss =
        (Iio tt).indicator (fun ss => Real.exp (cc * tt) * dy ss) ss := by
      intro ss
      by_cases h : ss < tt <;> simp [F, S, Set.indicator, h]
    have hinter : Iio tt ∩ Ioc 0 TT = Ioo 0 tt := by
      ext ss
      simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, le_trans h2.le htt.2⟩
    simp_rw [hfeq]
    rw [integral_indicator measurableSet_Iio]
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Iio, hinter,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le htt.1.le, ← (hy tt htt.1.le).2]
  have hinner_right : ∀ ss ∈ Ioc 0 TT,
      cc * ∫ tt, F tt ss ∂μ = (Real.exp (cc * TT) - Real.exp (cc * ss)) * dy ss := by
    intro ss hss
    have hfeq : ∀ tt, F tt ss =
        (Ioi ss).indicator (fun tt => Real.exp (cc * tt) * dy ss) tt := by
      intro tt
      by_cases h : ss < tt <;> simp [F, S, Set.indicator, h]
    have hinter : Ioi ss ∩ Ioc 0 TT = Ioc ss TT := by
      ext tt
      simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, lt_trans hss.1 h1, h2⟩
    simp_rw [hfeq]
    rw [integral_indicator measurableSet_Ioi]
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Ioi, hinter, integral_mul_const,
      ← mul_assoc, ← integral_const_mul, ← intervalIntegral.integral_of_le hss.2, hftc ss TT]
  have hswap_c : cc * ∫ tt, (∫ ss, F tt ss ∂μ) ∂μ = cc * ∫ ss, (∫ tt, F tt ss ∂μ) ∂μ :=
    congrArg (cc * ·) (integral_integral_swap hF)
  have hlhs : cc * ∫ tt, (∫ ss, F tt ss ∂μ) ∂μ =
      ∫ tt, cc * Real.exp (cc * tt) * (yy tt - yy 0) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hmem] with tt htt
    rw [hinner_left tt htt, ← mul_assoc]
  have hrhs : cc * ∫ ss, (∫ tt, F tt ss ∂μ) ∂μ =
      ∫ ss, (Real.exp (cc * TT) - Real.exp (cc * ss)) * dy ss ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hmem] with ss hss
    exact hinner_right ss hss
  have h_exp_dy : Integrable (fun ss => Real.exp (cc * ss) * dy ss) μ := by
    refine (hdy.norm.const_mul (Real.exp (|cc| * TT))).mono'
      (hexp_cont.aestronglyMeasurable.mul hdy.aestronglyMeasurable) ?_
    filter_upwards [hmem] with ss hss
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    calc cc * ss ≤ |cc * ss| := le_abs_self _
      _ = |cc| * |ss| := abs_mul cc ss
      _ = |cc| * ss := by rw [abs_of_pos hss.1]
      _ ≤ |cc| * TT := mul_le_mul_of_nonneg_left hss.2 (abs_nonneg cc)
  have h_exp_y_sub : Integrable (fun tt => Real.exp (cc * tt) * (yy tt - yy 0)) μ := by
    refine hF.integral_prod_left.congr ?_
    filter_upwards [hmem] with tt htt
    exact hinner_left tt htt
  have h_exp_y : Integrable (fun tt => Real.exp (cc * tt) * yy tt) μ :=
    (h_exp_y_sub.add (hexp_int.mul_const (yy 0))).congr
      (Eventually.of_forall fun tt => by simp only [Pi.add_apply]; ring)
  have h_c_exp_y : Integrable (fun tt => cc * Real.exp (cc * tt) * yy tt) μ :=
    (h_exp_y.const_mul cc).congr (Eventually.of_forall fun tt => by ring)
  have h_c_exp_y0 : Integrable (fun tt => cc * Real.exp (cc * tt) * yy 0) μ :=
    (hexp_int.const_mul cc).mul_const (yy 0)
  have hdy_eq : ∫ ss, dy ss ∂μ = yy TT - yy 0 := by
    dsimp only [μ]
    rw [← intervalIntegral.integral_of_le hT, ← (hy TT hT).2]
  have hrhs_split : ∫ ss, (Real.exp (cc * TT) - Real.exp (cc * ss)) * dy ss ∂μ =
      Real.exp (cc * TT) * (yy TT - yy 0) - ∫ ss, Real.exp (cc * ss) * dy ss ∂μ := by
    have hsub : (fun ss => (Real.exp (cc * TT) - Real.exp (cc * ss)) * dy ss) =
        fun ss => Real.exp (cc * TT) * dy ss - Real.exp (cc * ss) * dy ss := by
      ext ss; ring
    rw [hsub, integral_sub (hdy.const_mul (Real.exp (cc * TT))) h_exp_dy,
      integral_const_mul, hdy_eq]
  have hconst_int : ∫ tt, cc * Real.exp (cc * tt) * yy 0 ∂μ =
      (Real.exp (cc * TT) - 1) * yy 0 := by
    rw [integral_mul_const]
    dsimp only [μ]
    rw [← intervalIntegral.integral_of_le hT, hftc 0 TT, mul_zero, Real.exp_zero]
  have hident : Real.exp (cc * TT) * yy TT - yy 0 =
      ∫ tt, Real.exp (cc * tt) * (dy tt + cc * yy tt) ∂μ := by
    have h1 : ∫ tt, cc * Real.exp (cc * tt) * (yy tt - yy 0) ∂μ =
        Real.exp (cc * TT) * (yy TT - yy 0) - ∫ ss, Real.exp (cc * ss) * dy ss ∂μ := by
      rw [← hlhs, hswap_c, hrhs, hrhs_split]
    have h2 : ∫ tt, cc * Real.exp (cc * tt) * (yy tt - yy 0) ∂μ =
        (∫ tt, cc * Real.exp (cc * tt) * yy tt ∂μ) - (Real.exp (cc * TT) - 1) * yy 0 := by
      have hsub : (fun tt => cc * Real.exp (cc * tt) * (yy tt - yy 0)) =
          fun tt => cc * Real.exp (cc * tt) * yy tt - cc * Real.exp (cc * tt) * yy 0 := by
        ext tt; ring
      rw [hsub, integral_sub h_c_exp_y h_c_exp_y0, hconst_int]
    have h3 : ∫ tt, Real.exp (cc * tt) * (dy tt + cc * yy tt) ∂μ =
        (∫ tt, Real.exp (cc * tt) * dy tt ∂μ) + ∫ tt, cc * Real.exp (cc * tt) * yy tt ∂μ := by
      have hadd : (fun tt => Real.exp (cc * tt) * (dy tt + cc * yy tt)) =
          fun tt => Real.exp (cc * tt) * dy tt + cc * Real.exp (cc * tt) * yy tt := by
        ext tt; ring
      rw [hadd, integral_add h_exp_dy h_c_exp_y]
    rw [h3]
    rw [mul_sub] at h1
    rw [sub_mul, one_mul] at h2
    linarith
  have hle_int : ∫ tt, Real.exp (cc * tt) * (dy tt + cc * yy tt) ∂μ ≤ 0 := by
    have hle_μ : ∀ᵐ tt ∂μ, 0 < tt → dy tt ≤ -cc * yy tt := ae_restrict_of_ae hle
    have hnn : 0 ≤ ∫ tt, -(Real.exp (cc * tt) * (dy tt + cc * yy tt)) ∂μ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hle_μ, hmem] with tt h1 h2
      change 0 ≤ -(Real.exp (cc * tt) * (dy tt + cc * yy tt))
      have h3 : dy tt + cc * yy tt ≤ 0 := by linarith [h1 h2.1]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) h3)
    rw [integral_neg] at hnn
    linarith
  have hle_final : Real.exp (cc * TT) * yy TT ≤ yy 0 := by linarith
  calc yy TT = Real.exp (-cc * TT) * (Real.exp (cc * TT) * yy TT) := by
        have hzero : -cc * TT + cc * TT = 0 := by ring
        rw [← mul_assoc, ← Real.exp_add, hzero, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-cc * TT) * yy 0 :=
        mul_le_mul_of_nonneg_left hle_final (Real.exp_nonneg _)
    _ = yy 0 * Real.exp (-cc * TT) := mul_comm _ _

end DynamoLaws
