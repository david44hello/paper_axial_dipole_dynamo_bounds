-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Support.MagneticThreshold.Proofs.RearrangedEnergy

/-! # The sharp constant of the Sobolev inequality in three dimensions, and the bound for the energy -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- The function `p ↦ ½ ∫₀^p √(1 - (t/M)²) dt`. -/
def sobH (M p : ℝ) : ℝ := ∫ t in (0 : ℝ)..p, 1 / 2 * √(1 - (t / M) ^ 2)

theorem sobH_hasDerivAt (M p : ℝ) : HasDerivAt (sobH M) (1 / 2 * √(1 - (p / M) ^ 2)) p := by
  have hc : Continuous fun t : ℝ => 1 / 2 * √(1 - (t / M) ^ 2) := by fun_prop
  exact (hc.integral_hasStrictDerivAt 0 p).hasDerivAt

theorem sobH_lipschitz (M : ℝ) : LipschitzWith 1 (sobH M) := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun p => (sobH_hasDerivAt M p).differentiableAt) fun p => ?_
  rw [(sobH_hasDerivAt M p).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (by positivity), NNReal.coe_one]
  have h : √(1 - (p / M) ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (p / M)])
  linarith

theorem sobH_zero (M : ℝ) : sobH M 0 = 0 := by simp [sobH]

theorem integral_sqrt_half : ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) = Real.pi / 4 := by
  have hc : Continuous fun x : ℝ => √(1 - x ^ 2) := by fun_prop
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) (-1) 0) (hc.intervalIntegrable (μ := volume) 0 1)
  have h2 : ∫ x in (-1 : ℝ)..0, √(1 - x ^ 2) = ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) := by
    have h3 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) fun x : ℝ => √(1 - x ^ 2)
    simp only [neg_sq, neg_zero] at h3
    exact h3.symm
  rw [integral_sqrt_one_sub_sq, h2] at h1
  linarith

theorem sobH_self {M : ℝ} (hM : 0 < M) : sobH M M = Real.pi * M / 8 := by
  have h := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := M) (fun x : ℝ => √(1 - x ^ 2)) hM.ne'
  rw [zero_div, div_self hM.ne', integral_sqrt_half, smul_eq_mul] at h
  rw [sobH, intervalIntegral.integral_const_mul, h]
  ring

/-- The pointwise inequality behind the sharp constant. -/
theorem sobolev_pointwise {s v d M : ℝ} (hM : 0 < M) (hP₀ : 0 ≤ s * v ^ 2) (hP : s * v ^ 2 ≤ M) :
    |1 / 2 * √(1 - (s * v ^ 2 / M) ^ 2) * (v ^ 2 + s * (2 * v * d))| ≤
      s ^ 2 * d ^ 2 + 1 / 2 * (v ^ 2 + s * (2 * v * d)) - 1 / (4 * M ^ 2) * (s ^ 2 * v ^ 6) := by
  have hu₀ : 0 ≤ s * v ^ 2 / M := by positivity
  have hu₁ : s * v ^ 2 / M ≤ 1 := (div_le_one hM).2 hP
  have hq := Real.sq_sqrt (show 0 ≤ 1 - (s * v ^ 2 / M) ^ 2 by nlinarith)
  have hq' : (√(1 - (s * v ^ 2 / M) ^ 2)) ^ 2 = 1 - 1 / M ^ 2 * (s ^ 2 * v ^ 4) := by
    rw [hq]
    field_simp
  generalize √(1 - (s * v ^ 2 / M) ^ 2) = q at hq'
  have h1 : s ^ 2 * d ^ 2 + 1 / 2 * (v ^ 2 + s * (2 * v * d)) - 1 / (4 * M ^ 2) * (s ^ 2 * v ^ 6) = (v / 2 + s * d) ^ 2 + (v * q / 2) ^ 2 := by
    have h2 : 1 / (4 * M ^ 2) * (s ^ 2 * v ^ 6) = v ^ 2 / 4 * (1 / M ^ 2 * (s ^ 2 * v ^ 4)) := by
      field_simp
    rw [h2]
    linear_combination (-(v ^ 2 / 4)) * hq'
  rw [h1, abs_le]
  constructor <;> nlinarith [sq_nonneg (v / 2 + s * d - v * q / 2), sq_nonneg (v / 2 + s * d + v * q / 2)]

/-- The inequality on the half-line. `V` is the profile of a radial function. -/
theorem sobolev_profile {V : ℝ → ℝ} {K : ℝ≥0} (hV : LipschitzWith K V) (hV₀ : ∀ s, 0 ≤ V s) {R : ℝ} (hR : 0 < R) (hs : ∀ s, R ≤ s → V s = 0) :
    3 * Real.pi / 8 * (2 / Real.pi * ∫ s in Ioi (0 : ℝ), s ^ 2 * V s ^ 6) ^ (1 / 3 : ℝ) ≤ ∫ s in Ioi (0 : ℝ), s ^ 2 * deriv V s ^ 2 := by
  have hπ := Real.pi_pos
  have hVc := hV.continuous
  -- both integrals live on `[0, R]`
  have hsub : Ioc 0 R ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  have hN : ∫ s in Ioi (0 : ℝ), s ^ 2 * V s ^ 6 = ∫ s in (0 : ℝ)..R, s ^ 2 * V s ^ 6 := by
    rw [intervalIntegral.integral_of_le hR.le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub fun s hs' => ?_
    have h1 : R < s := by
      by_contra h
      exact hs'.2 ⟨hs'.1, not_lt.1 h⟩
    simp [hs s h1.le]
  have hE : ∫ s in Ioi (0 : ℝ), s ^ 2 * deriv V s ^ 2 = ∫ s in (0 : ℝ)..R, s ^ 2 * deriv V s ^ 2 := by
    rw [intervalIntegral.integral_of_le hR.le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub fun s hs' => ?_
    have h1 : R < s := by
      by_contra h
      exact hs'.2 ⟨hs'.1, not_lt.1 h⟩
    have h2 : V =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [lt_mem_nhds h1] with t ht
      exact hs t ht.le
    simp [h2.deriv_eq]
  rw [hN, hE]
  have hE₀ : 0 ≤ ∫ s in (0 : ℝ)..R, s ^ 2 * deriv V s ^ 2 := intervalIntegral.integral_nonneg hR.le fun s _ => by positivity
  have hNi : IntervalIntegrable (fun s => s ^ 2 * V s ^ 6) volume 0 R := (by fun_prop : Continuous fun s => s ^ 2 * V s ^ 6).intervalIntegrable _ _
  have hN₀ : 0 ≤ ∫ s in (0 : ℝ)..R, s ^ 2 * V s ^ 6 := intervalIntegral.integral_nonneg hR.le fun s _ => by
    have := hV₀ s
    positivity
  have hdV : ∀ s, |deriv V s| ≤ K := fun s => by
    rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz hV
  have hEi : IntervalIntegrable (fun s => s ^ 2 * deriv V s ^ 2) volume 0 R := by
    have h1 : IntervalIntegrable (fun s => deriv V s ^ 2) volume 0 R := by
      refine (intervalIntegrable_const (c := (K : ℝ) ^ 2)).mono_fun ((measurable_deriv V).pow_const 2).aestronglyMeasurable (ae_of_all _ fun s => ?_)
      beta_reduce
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [neg_le_of_abs_le (hdV s)]) (le_of_abs_le (hdV s))
    exact h1.continuousOn_mul (by fun_prop)
  -- the function `P = s V²`
  let P : ℝ → ℝ := fun s => s * V s ^ 2
  have hPc : Continuous P := by fun_prop
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hR.le) hPc.continuousOn
  have hP₀ : ∀ s ∈ Icc 0 R, 0 ≤ P s := fun s hs' => mul_nonneg hs'.1 (sq_nonneg _)
  have hPM : ∀ s ∈ Icc 0 R, P s ≤ P s₀ := fun s hs' => hmax hs'
  rcases (hP₀ s₀ hs₀).eq_or_lt with hM | hM
  · have h0 : ∫ s in (0 : ℝ)..R, s ^ 2 * V s ^ 6 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro s hs'
      rw [uIcc_of_le hR.le] at hs'
      have h1 : P s = 0 := le_antisymm ((hPM s hs').trans hM.symm.le) (hP₀ s hs')
      have h2 : s ^ 2 * V s ^ 6 = P s ^ 2 * V s ^ 2 := by simp only [P]; ring
      simp [h2, h1]
    rw [h0, mul_zero, Real.zero_rpow (by norm_num), mul_zero]
    exact hE₀
  set M := P s₀ with hMdef
  have hAid : ∀ c d : ℝ, AbsolutelyContinuousOnInterval (fun s : ℝ => s) c d := fun c d =>
    (LipschitzWith.id.lipschitzOnWith).absolutelyContinuousOnInterval
  have hAV : ∀ c d : ℝ, AbsolutelyContinuousOnInterval V c d := fun c d => hV.lipschitzOnWith.absolutelyContinuousOnInterval
  have hAP : ∀ c d : ℝ, AbsolutelyContinuousOnInterval P c d := fun c d => by
    have h1 := (hAid c d).fun_mul ((hAV c d).fun_mul (hAV c d))
    have h2 : P = fun s => s * (V s * V s) := by funext s; simp only [P]; ring
    rw [h2]
    exact h1
  let F : ℝ → ℝ := sobH M ∘ P
  have hAF : ∀ c d : ℝ, AbsolutelyContinuousOnInterval F c d := fun c d => (sobH_lipschitz M).comp_absolutelyContinuousOnInterval (hAP c d)
  have hP0 : P 0 = 0 := by simp [P]
  have hPR : P R = 0 := by simp [P, hs R le_rfl]
  have hF0 : F 0 = 0 := by simp [F, hP0, sobH_zero]
  have hFR : F R = 0 := by simp [F, hPR, sobH_zero]
  have hFs : F s₀ = Real.pi * M / 8 := sobH_self hM
  have hdP : ∀ s, DifferentiableAt ℝ V s → HasDerivAt P (V s ^ 2 + s * (2 * V s * deriv V s)) s := by
    intro s hd
    have h1 := (hasDerivAt_id s).mul (hd.hasDerivAt.pow 2)
    refine h1.congr_deriv ?_
    simp
  have hae : ∀ᵐ s, DifferentiableAt ℝ V s := hV.ae_differentiableAt
  -- the variation of `F`
  have hFi : ∀ c d : ℝ, IntervalIntegrable (fun s => |deriv F s|) volume c d := fun c d => (hAF c d).intervalIntegrable_deriv.abs
  have hvar : Real.pi * M / 4 ≤ ∫ s in (0 : ℝ)..R, |deriv F s| := by
    have h1 : F s₀ - F 0 ≤ ∫ s in (0 : ℝ)..s₀, |deriv F s| := by
      rw [← (hAF 0 s₀).integral_deriv_eq_sub]
      exact intervalIntegral.integral_mono_on hs₀.1 (hAF 0 s₀).intervalIntegrable_deriv (hFi 0 s₀) fun s _ => le_abs_self _
    have h2 : -(F R - F s₀) ≤ ∫ s in s₀..R, |deriv F s| := by
      rw [← (hAF s₀ R).integral_deriv_eq_sub, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_mono_on hs₀.2 (hAF s₀ R).intervalIntegrable_deriv.neg (hFi s₀ R) fun s _ => neg_le_abs _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hFi 0 s₀) (hFi s₀ R)]
    rw [hF0, hFs] at h1
    rw [hFR, hFs] at h2
    linarith
  have hPint : ∫ s in (0 : ℝ)..R, deriv P s = 0 := by rw [(hAP 0 R).integral_deriv_eq_sub, hP0, hPR, sub_zero]
  have hkey : ∫ s in (0 : ℝ)..R, |deriv F s| ≤ (∫ s in (0 : ℝ)..R, s ^ 2 * deriv V s ^ 2) - 1 / (4 * M ^ 2) * ∫ s in (0 : ℝ)..R, s ^ 2 * V s ^ 6 := by
    have h1 : ∫ s in (0 : ℝ)..R, (s ^ 2 * deriv V s ^ 2 + 1 / 2 * deriv P s - 1 / (4 * M ^ 2) * (s ^ 2 * V s ^ 6)) =
        (∫ s in (0 : ℝ)..R, s ^ 2 * deriv V s ^ 2) - 1 / (4 * M ^ 2) * ∫ s in (0 : ℝ)..R, s ^ 2 * V s ^ 6 := by
      rw [intervalIntegral.integral_sub (hEi.add ((hAP 0 R).intervalIntegrable_deriv.const_mul _)) (hNi.const_mul _),
        intervalIntegral.integral_add hEi ((hAP 0 R).intervalIntegrable_deriv.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hPint, mul_zero, add_zero]
    rw [← h1]
    refine intervalIntegral.integral_mono_ae_restrict hR.le (hFi 0 R)
      ((hEi.add ((hAP 0 R).intervalIntegrable_deriv.const_mul _)).sub (hNi.const_mul _)) ?_
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with s hd hs'
    have h2 := hdP s hd
    have h3 : HasDerivAt F (1 / 2 * √(1 - (P s / M) ^ 2) * (V s ^ 2 + s * (2 * V s * deriv V s))) s := (sobH_hasDerivAt M (P s)).comp s h2
    beta_reduce
    rw [h3.deriv, h2.deriv]
    exact sobolev_pointwise hM (hP₀ s hs') (hPM s hs')
  -- the last step: `a³ + 2 M³ ≥ 3 a M²`
  generalize (∫ s in (0 : ℝ)..R, s ^ 2 * V s ^ 6) = N at *
  generalize (∫ s in (0 : ℝ)..R, s ^ 2 * deriv V s ^ 2) = E at *
  have h2N : 0 ≤ 2 / Real.pi * N := by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = (2 / Real.pi * N) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have ha₀ : 0 ≤ a := by rw [ha]; positivity
  have ha3 : a ^ 3 = 2 / Real.pi * N := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul h2N]
    norm_num
  rw [← ha]
  have hNa : N = Real.pi * a ^ 3 / 2 := by
    rw [ha3]
    field_simp
  have h1 : Real.pi * M / 4 + 1 / (4 * M ^ 2) * N ≤ E := by linarith
  refine le_trans ?_ h1
  have h2 : Real.pi * M / 4 + 1 / (4 * M ^ 2) * N - 3 * Real.pi / 8 * a = Real.pi / (8 * M ^ 2) * ((a - M) ^ 2 * (a + 2 * M)) := by
    rw [hNa]
    field_simp
    ring
  have h3 : 0 ≤ Real.pi / (8 * M ^ 2) * ((a - M) ^ 2 * (a + 2 * M)) := by positivity
  linarith

/-- The integral of a radial function in polar coordinates. -/
theorem integral_radial (F : ℝ → ℝ) : ∫ x : E3, F ‖x‖ = 4 * Real.pi * ∫ s in Ioi (0 : ℝ), s ^ 2 * F s := by
  have h := integral_fun_norm_addHaar (volume : Measure E3) F
  have h1 : volume.real (Metric.ball (0 : E3) 1) = 4 * Real.pi / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by have := Real.pi_pos; positivity)]
    ring
  rw [h, h1, finrank_euclideanSpace_fin]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring_nf

/-- The numbers of the sharp constant. -/
theorem sobolev_const_eq {I : ℝ} (hI : 0 ≤ I) :
    4 * Real.pi * (3 * Real.pi / 8 * (2 / Real.pi * (I / (4 * Real.pi))) ^ (1 / 3 : ℝ)) = 3 * (Real.pi / 2) ^ (4 / 3 : ℝ) * I ^ (1 / 3 : ℝ) := by
  have hπ := Real.pi_pos
  have h0 : 0 ≤ Real.pi / 2 := by positivity
  have h1 : (Real.pi / 2) ^ (4 / 3 : ℝ) = ((Real.pi / 2) ^ 4) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  have h2' : ∀ a : ℝ, 0 ≤ a → a = (a ^ 3) ^ (1 / 3 : ℝ) := fun a ha => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  have h2 := h2' (Real.pi ^ 2 / 2) (by positivity)
  have h3 : (Real.pi / 2) ^ (4 / 3 : ℝ) * I ^ (1 / 3 : ℝ) = Real.pi ^ 2 / 2 * (2 / Real.pi * (I / (4 * Real.pi))) ^ (1 / 3 : ℝ) := by
    rw [h1, h2, ← Real.mul_rpow (by positivity) hI, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  rw [mul_assoc 3, h3]
  ring

/-- The sharp Sobolev inequality for Lipschitz functions with compact support. -/
theorem sharp_sobolev {v : E3 → ℝ} {K : ℝ≥0} (hv : LipschitzWith K v) (hs : HasCompactSupport v) (hv₀ : ∀ x, 0 ≤ v x) :
    3 * (Real.pi / 2) ^ (4 / 3 : ℝ) * (∫ x, v x ^ 6) ^ (1 / 3 : ℝ) ≤ ∫ x, ‖fderiv ℝ v x‖ ^ 2 := by
  have hπ := Real.pi_pos
  obtain ⟨τ, hτ, ⟨K', hK'⟩, hen⟩ := polyaSzego v ⟨K, hv⟩ hs hv₀
  have hτs := hτ.hasCompactSupport hs
  refine le_trans ?_ hen
  -- the two integrals of the sixth power are equal
  have hvd : IsDensity v := ⟨hv₀, hv.continuous.integrable_of_hasCompactSupport hs, hv.continuous.memLp_of_hasCompactSupport hs⟩
  have h6 : ∫ x, v x ^ 6 = ∫ x, τ x ^ 6 := by
    have h1 := hτ.lintegral_rpow hvd (p := 6) (by norm_num)
    have h2 : ∀ t : ℝ, t ^ (6 : ℝ) = t ^ 6 := fun t => by exact_mod_cast Real.rpow_natCast t 6
    simp only [h2] at h1
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => pow_nonneg (hv₀ x) 6) (hv.continuous.pow 6).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => pow_nonneg (hτ.nonneg x) 6) (hK'.continuous.pow 6).aestronglyMeasurable, h1]
  -- the profile
  let e : E3 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let V : ℝ → ℝ := fun s => τ (|s| • e)
  have hne : ∀ s : ℝ, ‖|s| • e‖ = |s| := fun s => by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_abs]
  have hVL : LipschitzWith K' V := by
    refine LipschitzWith.of_dist_le_mul fun s t => (hK'.dist_le_mul _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ K'.coe_nonneg
    rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Real.dist_eq]
    exact abs_abs_sub_abs_le_abs_sub s t
  have hrad : ∀ x y : E3, 0 < ‖x‖ → ‖x‖ = ‖y‖ → τ x = τ y := fun x y hx hxy =>
    le_antisymm (hτ.decreasing y x (hxy ▸ hx) hxy.symm.le) (hτ.decreasing x y hx hxy.le)
  have hτV : ∀ x : E3, x ≠ 0 → τ x = V ‖x‖ := by
    intro x hx
    refine hrad x _ (norm_pos_iff.2 hx) ?_
    rw [hne, abs_norm]
  obtain ⟨r₀, hr₀⟩ := hτs.isCompact.isBounded.subset_closedBall (0 : E3)
  have hR : 0 < max r₀ 0 + 1 := by positivity
  have hVR : ∀ s, max r₀ 0 + 1 ≤ s → V s = 0 := by
    intro s hs'
    by_contra hne'
    have h1 := hr₀ (subset_tsupport τ hne')
    rw [mem_closedBall_zero_iff, hne] at h1
    linarith [le_abs_self s, le_max_left r₀ 0]
  have hprof := sobolev_profile hVL (fun s => hτ.nonneg _) hR hVR
  have hne0 : ∀ᵐ x : E3, x ≠ 0 := by
    have h1 : volume ({0} : Set E3) = 0 := measure_singleton 0
    exact measure_eq_zero_iff_ae_notMem.1 h1
  have hI6 : ∫ x, τ x ^ 6 = 4 * Real.pi * ∫ s in Ioi (0 : ℝ), s ^ 2 * V s ^ 6 := by
    rw [← integral_radial fun s => V s ^ 6]
    refine integral_congr_ae ?_
    filter_upwards [hne0] with x hx
    rw [hτV x hx]
  -- the radial derivative
  have hder : ∀ᵐ x : E3, deriv V ‖x‖ ^ 2 ≤ ‖fderiv ℝ τ x‖ ^ 2 := by
    filter_upwards [hne0, hK'.ae_differentiableAt (μ := (volume : Measure E3))] with x hx hd
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    let u : E3 := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      simp only [u]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'.ne']
    have hxu : ‖x‖ • u = x := by
      simp only [u]
      rw [smul_smul, mul_inv_cancel₀ hx'.ne', one_smul]
    have h1 : HasDerivAt (fun s : ℝ => s • u) u ‖x‖ := by simpa using (hasDerivAt_id ‖x‖).smul_const u
    have h2 : HasFDerivAt τ (fderiv ℝ τ x) (‖x‖ • u) := by
      rw [hxu]
      exact hd.hasFDerivAt
    have h3 : HasDerivAt (fun s : ℝ => τ (s • u)) (fderiv ℝ τ x u) ‖x‖ := h2.comp_hasDerivAt _ h1
    have h4 : V =ᶠ[𝓝 ‖x‖] fun s : ℝ => τ (s • u) := by
      filter_upwards [lt_mem_nhds hx'] with s hs'
      refine hrad _ _ ?_ ?_
      · rw [hne]
        exact abs_pos.2 hs'.ne'
      · rw [hne, norm_smul, hu, mul_one, Real.norm_eq_abs]
    rw [(h3.congr_of_eventuallyEq h4).deriv]
    have h5 := (fderiv ℝ τ x).le_opNorm u
    rw [hu, mul_one, Real.norm_eq_abs] at h5
    exact sq_le_sq' (by linarith [neg_le_of_abs_le h5]) (le_of_abs_le h5)
  have hgrad : 4 * Real.pi * ∫ s in Ioi (0 : ℝ), s ^ 2 * deriv V s ^ 2 ≤ ∫ x, ‖fderiv ℝ τ x‖ ^ 2 := by
    rw [← integral_radial fun s => deriv V s ^ 2]
    exact integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) ((memLp_fderiv_lipschitz hK' hτs).integrable_norm_pow two_ne_zero) hder
  refine le_trans ?_ hgrad
  have hI₀ : 0 ≤ ∫ x, τ x ^ 6 := integral_nonneg fun x => pow_nonneg (hτ.nonneg x) 6
  have hNI : ∫ s in Ioi (0 : ℝ), s ^ 2 * V s ^ 6 = (∫ x, τ x ^ 6) / (4 * Real.pi) := by
    rw [hI6]
    field_simp
  rw [hNI] at hprof
  rw [h6, ← sobolev_const_eq hI₀]
  exact mul_le_mul_of_nonneg_left hprof (by positivity)

end MagneticThreshold

end
