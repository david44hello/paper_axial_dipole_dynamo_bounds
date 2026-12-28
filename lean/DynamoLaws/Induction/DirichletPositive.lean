-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Defs
public import DynamoLaws.Basic
public import DynamoLaws.Induction.WeakGradient

/-!
# Positivity of the first Dirichlet eigenvalue
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal NNReal

private lemma sobolevS3_nonneg' : 0 ≤ sobolevS3 := by
  unfold sobolevS3
  positivity

/-- The gradient of `φ` vanishes outside the closed support of `φ`. -/
private lemma gradient_eq_zero_off {ph : E3 → ℝ} {xx : E3} (hx : xx ∉ tsupport ph) :
    ∇ ph xx = 0 := by
  have h1 : fderiv ℝ ph xx = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ (Function.mem_support.mpr h))
  simp [gradient, h1]

open scoped ContDiff in
/-- Poincaré inequality for test functions, from the Sobolev and Hölder inequalities. -/
private lemma poincare_test (hTa : TalentiInequality) {Om : Set E3}
    (hb : Bornology.IsBounded Om) : ∃ KK : ℝ, 0 ≤ KK ∧ ∀ ph : E3 → ℝ, ContDiff ℝ ∞ ph →
      HasCompactSupport ph → tsupport ph ⊆ Om →
      ∫ xx in Om, ph xx ^ 2 ≤ KK * ∫ xx in Om, ‖∇ ph xx‖ ^ 2 := by
  have hV : (volume.restrict Om : Measure E3) Set.univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top.ne
  set VV : ℝ≥0∞ := (volume.restrict Om : Measure E3) Set.univ ^
    (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) with hVV
  have hVt : VV ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hV
  refine ⟨(sobolevS3 * VV.toReal) ^ 2, sq_nonneg _, fun ph hph hcs hsub => ?_⟩
  have hc1 : ContDiff ℝ 1 ph := hph.of_le (by exact_mod_cast le_top)
  have hgc : Continuous (∇ ph) := continuous_gradient hc1
  have hgs : HasCompactSupport (∇ ph) :=
    HasCompactSupport.intro hcs fun xx hx => gradient_eq_zero_off hx
  have m1 : MemLp ph 2 (volume.restrict Om) :=
    (hph.continuous.memLp_of_hasCompactSupport hcs).restrict Om
  have m2 : MemLp (∇ ph) 2 (volume.restrict Om) :=
    (hgc.memLp_of_hasCompactSupport hgs).restrict Om
  have e1 : eLpNorm (fun xx => ∇ ph xx) 2 volume = eLpNorm (∇ ph) 2 (volume.restrict Om) := by
    refine (eLpNorm_restrict_eq_of_support_subset hgc.aestronglyMeasurable fun xx hx => ?_).symm
    by_contra h
    exact hx (gradient_eq_zero_off fun h2 => h (hsub h2))
  have h1 : eLpNorm ph 2 (volume.restrict Om) ≤
      ENNReal.ofReal sobolevS3 * eLpNorm (∇ ph) 2 (volume.restrict Om) * VV := by
    calc eLpNorm ph 2 (volume.restrict Om)
        ≤ eLpNorm ph 6 (volume.restrict Om) * VV :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) m1.aestronglyMeasurable
      _ ≤ eLpNorm ph 6 volume * VV := by
          gcongr
          exact Measure.restrict_le_self
      _ ≤ _ := by
          rw [← e1]
          gcongr
          exact hTa ph hph hcs
  rw [eLpNorm_two_eq m1, eLpNorm_two_eq m2, ← ENNReal.ofReal_toReal hVt,
    ← ENNReal.ofReal_mul sobolevS3_nonneg',
    ← ENNReal.ofReal_mul (mul_nonneg sobolevS3_nonneg' (Real.sqrt_nonneg _))] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg sobolevS3_nonneg'
    (Real.sqrt_nonneg _)) ENNReal.toReal_nonneg)).mp h1
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  have p1 : 0 ≤ ∫ xx in Om, ‖ph xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  have p2 : 0 ≤ ∫ xx in Om, ‖∇ ph xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  rw [Real.sq_sqrt p1, mul_pow, mul_pow, Real.sq_sqrt p2] at h3
  simp only [Real.norm_eq_abs, sq_abs] at h3
  calc _ ≤ _ := h3
    _ = _ := by ring

open scoped ContDiff in
/-- There is a test function in `Ω` with positive `L²` norm. -/
private lemma exists_test {Om : Set E3} (hO : IsOpen Om) (hne : Om.Nonempty) :
    ∃ ph : E3 → ℝ, ContDiff ℝ ∞ ph ∧ HasCompactSupport ph ∧ tsupport ph ⊆ Om ∧
      0 < ∫ xx in Om, ph xx ^ 2 := by
  obtain ⟨cc, hcc⟩ := hne
  obtain ⟨rr, hr, hsub⟩ := Metric.isOpen_iff.mp hO cc hcc
  let bp : ContDiffBump cc := ⟨rr / 4, rr / 2, by positivity, by linarith⟩
  have hts : tsupport bp ⊆ Om := by
    rw [bp.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change rr / 2 < rr; linarith)).trans hsub
  refine ⟨bp, bp.contDiff, bp.hasCompactSupport, hts, ?_⟩
  have hc : Continuous fun xx => bp xx ^ 2 := bp.continuous.pow 2
  have hs : HasCompactSupport fun xx => bp xx ^ 2 :=
    bp.hasCompactSupport.comp_left (g := fun tt : ℝ => tt ^ 2) (by norm_num)
  have h0 : ∫ xx in Om, bp xx ^ 2 = ∫ xx, bp xx ^ 2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun xx hx => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hts h)]
    norm_num
  rw [h0]
  refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs (fun xx => sq_nonneg _) (x := cc) ?_
  have h1 : bp cc = 1 := bp.one_of_mem_closedBall (Metric.mem_closedBall_self (by
    change (0 : ℝ) ≤ rr / 4; positivity))
  rw [h1]
  norm_num

/-- `λ_D(Ω) > 0` for bounded, open, nonempty `Ω`. -/
theorem dirichletEigenvalue_pos (hTa : TalentiInequality) {Om : Set E3} (hO : IsOpen Om)
    (hb : Bornology.IsBounded Om) (hne : Om.Nonempty) : 0 < dirichletEigenvalue Om := by
  obtain ⟨KK, hK, hP⟩ := poincare_test hTa hb
  obtain ⟨ph, h1, h2, h3, h4⟩ := exists_test hO hne
  have hc : (0 : ℝ) < 1 / (KK + 1) := by positivity
  refine hc.trans_le (le_csInf ⟨_, ph, h1, h2, h3, h4, rfl⟩ ?_)
  rintro qq ⟨ps, s1, s2, s3, s4, rfl⟩
  have h5 := hP ps s1 s2 s3
  have h6 : 0 ≤ ∫ xx in Om, ‖∇ ps xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  rw [div_le_div_iff₀ (by positivity) s4]
  linarith

end DynamoLaws
