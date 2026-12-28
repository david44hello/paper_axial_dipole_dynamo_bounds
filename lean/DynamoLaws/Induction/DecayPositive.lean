-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Defs
public import DynamoLaws.Basic
public import DynamoLaws.Riesz.BiotSavart
public import DynamoLaws.Induction.NonaxisymmetricField
public import DynamoLaws.Induction.WeakGradient

/-!
# Positivity of the non-axisymmetric free-decay eigenvalue
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal NNReal

private lemma vec_apply_0 (a b c : ℝ) : (!₂[a, b, c] : E3) 0 = a := rfl
private lemma vec_apply_1 (a b c : ℝ) : (!₂[a, b, c] : E3) 1 = b := rfl
private lemma vec_apply_2 (a b c : ℝ) : (!₂[a, b, c] : E3) 2 = c := rfl

private lemma ext_E3 {aa bb : E3} (h0 : aa 0 = bb 0) (h1 : aa 1 = bb 1) (h2 : aa 2 = bb 2) :
    aa = bb := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma basisVec_0_0 : basisVec 0 0 = 1 := by simp [basisVec]
private lemma basisVec_0_1 : basisVec 0 1 = 0 := by simp [basisVec]
private lemma basisVec_0_2 : basisVec 0 2 = 0 := by simp [basisVec]
private lemma basisVec_1_0 : basisVec 1 0 = 0 := by simp [basisVec]
private lemma basisVec_1_1 : basisVec 1 1 = 1 := by simp [basisVec]
private lemma basisVec_1_2 : basisVec 1 2 = 0 := by simp [basisVec]
private lemma basisVec_2_0 : basisVec 2 0 = 0 := by simp [basisVec]
private lemma basisVec_2_1 : basisVec 2 1 = 0 := by simp [basisVec]
private lemma basisVec_2_2 : basisVec 2 2 = 1 := by simp [basisVec]

private lemma vec_eq_sum_basis (a b c : ℝ) :
    (!₂[a, b, c] : E3) = a • basisVec 0 + b • basisVec 1 + c • basisVec 2 := by
  ext i
  fin_cases i <;> simp [basisVec, vec_apply_0, vec_apply_1, vec_apply_2]

private lemma real_inner_mul (a b : ℝ) : ⟪a, b⟫ = a * b := by
  have h1 : ⟪(1 : ℝ), (1 : ℝ)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_one, one_pow]
  calc ⟪a, b⟫ = ⟪a • (1 : ℝ), b • (1 : ℝ)⟫ := by simp only [smul_eq_mul, mul_one]
    _ = a * (b * ⟪(1 : ℝ), (1 : ℝ)⟫) := by rw [real_inner_smul_left, real_inner_smul_right]
    _ = a * b := by rw [h1, mul_one]

private lemma inner_E3 (aa bb : E3) : ⟪aa, bb⟫ = aa 0 * bb 0 + aa 1 * bb 1 + aa 2 * bb 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [real_inner_mul]

private lemma toDual_apply_eq (x y : E3) : InnerProductSpace.toDual ℝ E3 x y = ⟪x, y⟫ := by
  first | rfl | simp

private lemma norm_sq_E3 (xx : E3) : ‖xx‖ ^ 2 = xx 0 ^ 2 + xx 1 ^ 2 + xx 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E3]
  ring

private lemma norm_basisVec (ii : Fin 3) : ‖basisVec ii‖ = 1 := by
  have hsq : ‖basisVec ii‖ ^ 2 = 1 := by
    rw [norm_sq_E3]
    fin_cases ii <;> simp [basisVec]
  nlinarith [norm_nonneg (basisVec ii)]

private lemma inner_basisVec (aa : E3) (ii : Fin 3) : ⟪aa, basisVec ii⟫ = aa ii := by
  rw [inner_E3]
  fin_cases ii <;> simp [basisVec]

private def coordCLM (ii : Fin 3) : E3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun xx => xx ii
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma coordCLM_apply (ii : Fin 3) (xx : E3) : coordCLM ii xx = xx ii := rfl

private lemma cross_0 (aa bb : E3) : cross aa bb 0 = aa 1 * bb 2 - aa 2 * bb 1 := rfl
private lemma cross_1 (aa bb : E3) : cross aa bb 1 = aa 2 * bb 0 - aa 0 * bb 2 := rfl
private lemma cross_2 (aa bb : E3) : cross aa bb 2 = aa 0 * bb 1 - aa 1 * bb 0 := rfl

private lemma cross_zero_left (bb : E3) : cross 0 bb = 0 := by
  apply ext_E3 <;> simp [cross_0, cross_1, cross_2]

private lemma cross_add_left (aa bb cc : E3) : cross (aa + bb) cc = cross aa cc + cross bb cc := by
  ext i
  fin_cases i <;> simp [cross_0, cross_1, cross_2] <;> ring

private lemma cross_smul_left (rr : ℝ) (aa bb : E3) : cross (rr • aa) bb = rr • cross aa bb := by
  ext i
  fin_cases i <;> simp [cross_0, cross_1, cross_2] <;> ring

private lemma norm_cross_le (aa bb : E3) : ‖cross aa bb‖ ≤ ‖aa‖ * ‖bb‖ := by
  have hsq : ‖cross aa bb‖ ^ 2 ≤ (‖aa‖ * ‖bb‖) ^ 2 := by
    rw [mul_pow, norm_sq_E3, norm_sq_E3, norm_sq_E3, cross_0, cross_1, cross_2]
    nlinarith [sq_nonneg (aa 0 * bb 0 + aa 1 * bb 1 + aa 2 * bb 2)]
  nlinarith [norm_nonneg (cross aa bb), mul_nonneg (norm_nonneg aa) (norm_nonneg bb)]

private lemma inner_cross_cyclic (aa bb cc : E3) : ⟪aa, cross bb cc⟫ = ⟪bb, cross cc aa⟫ := by
  rw [inner_E3, inner_E3, cross_0, cross_1, cross_2, cross_0, cross_1, cross_2]
  ring

private lemma continuous_cross {X : Type*} [TopologicalSpace X] {ff gg : X → E3}
    (hf : Continuous ff) (hg : Continuous gg) : Continuous (fun x => cross (ff x) (gg x)) := by
  have heq : (fun x => cross (ff x) (gg x)) = fun x =>
      (ff x 1 * gg x 2 - ff x 2 * gg x 1) • basisVec 0 +
      (ff x 2 * gg x 0 - ff x 0 * gg x 2) • basisVec 1 +
      (ff x 0 * gg x 1 - ff x 1 * gg x 0) • basisVec 2 := by
    funext x
    exact vec_eq_sum_basis _ _ _
  rw [heq]
  have hc : ∀ i : Fin 3, Continuous (fun x => ff x i) :=
    fun i => (coordCLM i).continuous.comp hf
  have hd : ∀ i : Fin 3, Continuous (fun x => gg x i) :=
    fun i => (coordCLM i).continuous.comp hg
  exact (((((hc 1).mul (hd 2)).sub ((hc 2).mul (hd 1))).smul continuous_const).add
    ((((hc 2).mul (hd 0)).sub ((hc 0).mul (hd 2))).smul continuous_const)).add
    ((((hc 0).mul (hd 1)).sub ((hc 1).mul (hd 0))).smul continuous_const)


/-! ### A radial cut-off -/

private def bump14 : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def cutoff (RR : ℝ) (xx : E3) : ℝ := bump14 (‖xx‖ ^ 2 / RR ^ 2)

private def cutoffCoeff (RR : ℝ) (xx : E3) : ℝ :=
  deriv bump14 (‖xx‖ ^ 2 / RR ^ 2) * (2 / RR ^ 2)

private lemma cutoff_nonneg (RR : ℝ) (xx : E3) : 0 ≤ cutoff RR xx := bump14.nonneg

private lemma cutoff_le_one (RR : ℝ) (xx : E3) : cutoff RR xx ≤ 1 := bump14.le_one

private lemma cutoff_eq_one {RR : ℝ} (hR : 0 < RR) {xx : E3} (hx : ‖xx‖ ≤ RR) :
    cutoff RR xx = 1 := by
  apply bump14.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change ‖xx‖ ^ 2 / RR ^ 2 ≤ 1
  rw [div_le_one (pow_pos hR 2)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

private lemma cutoff_eq_zero {RR : ℝ} (hR : 0 < RR) {xx : E3} (hx : 2 * RR ≤ ‖xx‖) :
    cutoff RR xx = 0 := by
  apply bump14.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change 4 ≤ ‖xx‖ ^ 2 / RR ^ 2
  rw [le_div_iff₀ (pow_pos hR 2)]
  have h1 : (2 * RR) ^ 2 ≤ ‖xx‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
  linarith

private lemma deriv_bump14_eq_zero_of_lt {uu : ℝ} (h0 : 0 ≤ uu) (h1 : uu < 1) :
    deriv bump14 uu = 0 := by
  have hev : (bump14 : ℝ → ℝ) =ᶠ[𝓝 uu] fun _ => (1 : ℝ) := by
    refine Filter.eventuallyEq_of_mem
      (Metric.isOpen_ball.mem_nhds (show uu ∈ Metric.ball (0 : ℝ) 1 by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)) ?_
    intro t ht
    exact bump14.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
  rw [hev.deriv_eq, deriv_const]

private lemma deriv_bump14_eq_zero_of_gt {uu : ℝ} (h4 : 4 < uu) :
    deriv bump14 uu = 0 := by
  have hev : (bump14 : ℝ → ℝ) =ᶠ[𝓝 uu] fun _ => (0 : ℝ) := by
    refine Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds h4) ?_
    intro t ht
    apply bump14.zero_of_le_dist
    simp only [dist_zero_right, dist_zero_left, Real.norm_eq_abs,
      abs_of_pos (lt_trans (by norm_num) ht)]
    exact le_of_lt ht
  rw [hev.deriv_eq, deriv_const]

private lemma cutoffCoeff_eq_zero_of_lt {RR : ℝ} (hR : 0 < RR) {xx : E3} (hx : ‖xx‖ < RR) :
    cutoffCoeff RR xx = 0 := by
  unfold cutoffCoeff
  have hlt : ‖xx‖ ^ 2 / RR ^ 2 < 1 := by
    rw [div_lt_one (pow_pos hR 2)]
    exact pow_lt_pow_left₀ hx (norm_nonneg _) (by norm_num)
  rw [deriv_bump14_eq_zero_of_lt (by positivity) hlt, zero_mul]

private lemma tendsto_nat_add_one_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_ge b
  exact ⟨N, fun n hn => by
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith⟩

private lemma deriv_bump14_eq_zero_of_ge {uu : ℝ} (h4 : 4 ≤ uu) :
    deriv bump14 uu = 0 := by
  rcases eq_or_lt_of_le h4 with rfl | hgt
  · have hcont : Continuous (deriv bump14) :=
      (bump14.contDiff (n := 1)).continuous_deriv (by simp)
    have hlim : Tendsto (fun n : ℕ => deriv bump14 (4 + 1 / ((n : ℝ) + 1)))
        atTop (𝓝 (deriv bump14 4)) := by
      have harg : Tendsto (fun n : ℕ => (4 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 4) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := (4 : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_nat_add_one_atTop)
      exact (hcont.tendsto 4).comp harg
    have hlim0 : Tendsto (fun n : ℕ => deriv bump14 (4 + 1 / ((n : ℝ) + 1)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n => (deriv_bump14_eq_zero_of_gt (by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)).symm
    exact tendsto_nhds_unique hlim hlim0
  · exact deriv_bump14_eq_zero_of_gt hgt

private lemma cutoffCoeff_eq_zero_of_gt {RR : ℝ} (hR : 0 < RR) {xx : E3} (hx : 2 * RR < ‖xx‖) :
    cutoffCoeff RR xx = 0 := by
  unfold cutoffCoeff
  have hgt : 4 < ‖xx‖ ^ 2 / RR ^ 2 := by
    rw [lt_div_iff₀ (pow_pos hR 2)]
    have h1 : (2 * RR) ^ 2 < ‖xx‖ ^ 2 := pow_lt_pow_left₀ hx (by positivity) (by norm_num)
    linarith
  rw [deriv_bump14_eq_zero_of_gt hgt, zero_mul]

private lemma cutoffCoeff_eq_zero_of_ge {RR : ℝ} (hR : 0 < RR) {xx : E3} (hx : 2 * RR ≤ ‖xx‖) :
    cutoffCoeff RR xx = 0 := by
  unfold cutoffCoeff
  have hge : 4 ≤ ‖xx‖ ^ 2 / RR ^ 2 := by
    rw [le_div_iff₀ (pow_pos hR 2)]
    have h1 : (2 * RR) ^ 2 ≤ ‖xx‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    linarith
  rw [deriv_bump14_eq_zero_of_ge hge, zero_mul]

private lemma exists_bound_deriv_bump14 : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ t : ℝ, |deriv bump14 t| ≤ Cb := by
  have hcont : Continuous (deriv bump14) :=
    (bump14.contDiff (n := 1)).continuous_deriv (by simp)
  rcases (isCompact_closedBall (0 : ℝ) 4).exists_bound_of_continuousOn hcont.continuousOn
    with ⟨Cb, hCb⟩
  refine ⟨max Cb 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Metric.closedBall (0 : ℝ) 4
  · have := hCb t ht
    rw [Real.norm_eq_abs] at this
    exact le_trans this (le_max_left _ _)
  · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht
    have hev : (bump14 : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      refine Filter.eventuallyEq_of_mem
        ((isCompact_closedBall (0 : ℝ) 4).isClosed.isOpen_compl.mem_nhds (by
          rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le]
          exact ht)) ?_
      intro u hu
      apply bump14.zero_of_le_dist
      rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hu
      exact le_of_lt hu
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _

private lemma contDiff_norm_sq_E3 : ContDiff ℝ 1 (fun xx : E3 => ‖xx‖ ^ 2) := by
  have heq : (fun xx : E3 => ‖xx‖ ^ 2) = fun xx =>
      coordCLM 0 xx * coordCLM 0 xx + coordCLM 1 xx * coordCLM 1 xx +
        coordCLM 2 xx * coordCLM 2 xx := by
    funext xx
    rw [norm_sq_E3]
    change xx 0 ^ 2 + xx 1 ^ 2 + xx 2 ^ 2 = xx 0 * xx 0 + xx 1 * xx 1 + xx 2 * xx 2
    ring
  rw [heq]
  exact (((coordCLM 0).contDiff.mul (coordCLM 0).contDiff).add
    ((coordCLM 1).contDiff.mul (coordCLM 1).contDiff)).add
    ((coordCLM 2).contDiff.mul (coordCLM 2).contDiff)

private lemma hasGradientAt_norm_sq_E3 (xx : E3) :
    HasGradientAt (fun yy : E3 => ‖yy‖ ^ 2) ((2 : ℝ) • xx) xx := by
  have heq : (fun yy : E3 => ‖yy‖ ^ 2) = fun yy =>
      coordCLM 0 yy * coordCLM 0 yy + coordCLM 1 yy * coordCLM 1 yy +
        coordCLM 2 yy * coordCLM 2 yy := by
    funext yy
    rw [norm_sq_E3]
    change yy 0 ^ 2 + yy 1 ^ 2 + yy 2 ^ 2 = yy 0 * yy 0 + yy 1 * yy 1 + yy 2 * yy 2
    ring
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have h0 := (coordCLM 0).hasFDerivAt (x := xx) |>.fun_mul ((coordCLM 0).hasFDerivAt (x := xx))
  have h1 := (coordCLM 1).hasFDerivAt (x := xx) |>.fun_mul ((coordCLM 1).hasFDerivAt (x := xx))
  have h2 := (coordCLM 2).hasFDerivAt (x := xx) |>.fun_mul ((coordCLM 2).hasFDerivAt (x := xx))
  convert (h0.fun_add h1).fun_add h2 using 1
  ext vv
  simp [toDual_apply_eq, real_inner_smul_left, inner_E3, coordCLM_apply] <;> ring

private lemma contDiff_cutoff (RR : ℝ) : ContDiff ℝ 1 (cutoff RR) :=
  bump14.contDiff.comp (contDiff_norm_sq_E3.div_const (RR ^ 2))

private lemma continuous_cutoffCoeff (RR : ℝ) : Continuous (cutoffCoeff RR) :=
  (((bump14.contDiff (n := 1)).continuous_deriv (by simp)).comp
    (contDiff_norm_sq_E3.continuous.div_const (RR ^ 2))).mul continuous_const

private lemma hasGradientAt_cutoff (RR : ℝ) (xx : E3) :
    HasGradientAt (cutoff RR) (cutoffCoeff RR xx • xx) xx := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hu : HasFDerivAt (fun yy : E3 => ‖yy‖ ^ 2 / RR ^ 2)
      ((RR ^ 2)⁻¹ • InnerProductSpace.toDual ℝ E3 ((2 : ℝ) • xx)) xx := by
    have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_norm_sq_E3 xx)).const_mul (RR ^ 2)⁻¹
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun yy => by
      simp [div_eq_inv_mul])
  have hb : HasDerivAt bump14 (deriv bump14 (‖xx‖ ^ 2 / RR ^ 2)) (‖xx‖ ^ 2 / RR ^ 2) :=
    ((bump14.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  change HasFDerivAt ((bump14 : ℝ → ℝ) ∘ fun yy : E3 => ‖yy‖ ^ 2 / RR ^ 2)
    (InnerProductSpace.toDual ℝ E3 (cutoffCoeff RR xx • xx)) xx
  convert hb.comp_hasFDerivAt xx hu using 1
  ext vv
  simp [cutoffCoeff, toDual_apply_eq, real_inner_smul_left, div_eq_mul_inv] <;> ring


/-! ### Averages by a probability density do not increase `L^p` norms -/

private lemma eLpNorm_average_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ww : E3 → ℝ} (hw : Continuous ww) (h0 : ∀ tt, 0 ≤ ww tt) (hi : Integrable ww volume)
    (h1 : ∫ tt, ww tt = 1) {gg : E3 → F} (hg : AEStronglyMeasurable gg volume)
    {pp : ℝ≥0∞} (hp : 1 ≤ pp) (hpt : pp ≠ ⊤)
    (hm : AEStronglyMeasurable (fun xx => ∫ tt, ww tt • gg (xx - tt)) volume) :
    eLpNorm (fun xx => ∫ tt, ww tt • gg (xx - tt)) pp volume ≤ eLpNorm gg pp volume := by
  have hp0 : pp ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr1 : 1 ≤ pp.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hpt hp
  have hr0 : 0 < pp.toReal := zero_lt_one.trans_le hr1
  let we : E3 → ℝ≥0∞ := fun tt => ENNReal.ofReal (ww tt)
  have hwe : Measurable we := ENNReal.measurable_ofReal.comp hw.measurable
  have hwe1 : ∫⁻ tt, we tt = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), h1, ENNReal.ofReal_one]
  let nu : Measure E3 := volume.withDensity we
  have hnu : IsProbabilityMeasure nu := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hwe1]⟩
  have hac : nu ≪ volume := withDensity_absolutelyContinuous _ _
  have hgx : ∀ xx : E3, AEStronglyMeasurable (fun tt => gg (xx - tt)) volume := fun xx =>
    hg.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left (volume : Measure E3) xx).quasiMeasurePreserving
  have hpt1 : ∀ xx : E3, ‖∫ tt, ww tt • gg (xx - tt)‖ₑ ^ pp.toReal
      ≤ ∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal := by
    intro xx
    have a1 : ‖∫ tt, ww tt • gg (xx - tt)‖ₑ ≤ ∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun tt => ?_))
      rw [eNorm_smul, Real.eNorm_of_nonneg (h0 tt)]
    have a2 := eLpNorm'_le_eLpNorm'_of_exponent_le zero_lt_one hr1 nu ((hgx xx).mono_ac hac)
    rw [eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm] at a2
    simp only [ENNReal.rpow_one, one_div, inv_one] at a2
    have a3 : ∫⁻ tt, ‖gg (xx - tt)‖ₑ ∂nu = ∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ :=
      lintegral_withDensity_eq_lintegral_mul₀ hwe.aemeasurable (hgx xx).eNorm
    have a4 : ∫⁻ tt, ‖gg (xx - tt)‖ₑ ^ pp.toReal ∂nu
        = ∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal :=
      lintegral_withDensity_eq_lintegral_mul₀ hwe.aemeasurable ((hgx xx).eNorm.pow_const _)
    rw [a3, a4] at a2
    calc ‖∫ tt, ww tt • gg (xx - tt)‖ₑ ^ pp.toReal
        ≤ ((∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal) ^ (pp.toReal)⁻¹) ^ pp.toReal :=
          ENNReal.rpow_le_rpow (a1.trans a2) hr0.le
      _ = _ := ENNReal.rpow_inv_rpow hr0.ne' _
  have hprod : AEMeasurable (Function.uncurry fun (xx tt : E3) => we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal)
      ((volume : Measure E3).prod volume) := by
    have b1 : AEStronglyMeasurable (fun zz : E3 × E3 => gg (zz.1 - zz.2))
        ((volume : Measure E3).prod volume) :=
      hg.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant (volume : Measure E3) volume)
    exact (hwe.comp measurable_snd).aemeasurable.mul (b1.eNorm.pow_const _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∫⁻ xx, ‖∫ tt, ww tt • gg (xx - tt)‖ₑ ^ pp.toReal
      ≤ ∫⁻ xx, ∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal := lintegral_mono hpt1
    _ = ∫⁻ tt, ∫⁻ xx, we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal := lintegral_lintegral_swap hprod
    _ = ∫⁻ tt, we tt * ∫⁻ xx, ‖gg xx‖ₑ ^ pp.toReal := by
        refine lintegral_congr fun tt => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (fun xx => ‖gg xx‖ₑ ^ pp.toReal) tt]
    _ = ∫⁻ xx, ‖gg xx‖ₑ ^ pp.toReal := by
        rw [lintegral_mul_const _ hwe, hwe1, one_mul]


/-! ### Coordinates, divergence and the divergence theorem -/

private lemma clm_add_apply (f g : E3 →L[ℝ] ℝ) (x : E3) : (f + g) x = f x + g x := rfl
private lemma clm_sub_apply (f g : E3 →L[ℝ] ℝ) (x : E3) : (f - g) x = f x - g x := rfl
private lemma clm_smul_apply (c : ℝ) (f : E3 →L[ℝ] ℝ) (x : E3) : (c • f) x = c * f x := rfl

private lemma curl_0 (FF : E3 → E3) (xx : E3) :
    curl FF xx 0 = fderiv ℝ FF xx (basisVec 1) 2 - fderiv ℝ FF xx (basisVec 2) 1 := rfl
private lemma curl_1 (FF : E3 → E3) (xx : E3) :
    curl FF xx 1 = fderiv ℝ FF xx (basisVec 2) 0 - fderiv ℝ FF xx (basisVec 0) 2 := rfl
private lemma curl_2 (FF : E3 → E3) (xx : E3) :
    curl FF xx 2 = fderiv ℝ FF xx (basisVec 0) 1 - fderiv ℝ FF xx (basisVec 1) 0 := rfl

private lemma continuous_co (ii : Fin 3) : Continuous fun xx : E3 => xx ii := (coordCLM ii).continuous

private lemma inner_grad (gg : E3 → ℝ) (xx vv : E3) : ⟪∇ gg xx, vv⟫ = fderiv ℝ gg xx vv := by
  simp [gradient]

private lemma grad_co (gg : E3 → ℝ) (xx : E3) (ii : Fin 3) :
    (∇ gg xx) ii = fderiv ℝ gg xx (basisVec ii) := by
  rw [← inner_basisVec, inner_grad]

private lemma hasFDerivAt_co {VV : E3 → E3} {xx : E3} (hV : DifferentiableAt ℝ VV xx) (ii : Fin 3) :
    HasFDerivAt (fun yy => VV yy ii) ((coordCLM ii).comp (fderiv ℝ VV xx)) xx :=
  (coordCLM ii).hasFDerivAt.comp xx hV.hasFDerivAt

private lemma hasFDerivAt_id_co (xx : E3) (ii : Fin 3) :
    HasFDerivAt (fun yy : E3 => yy ii) (coordCLM ii) xx := (coordCLM ii).hasFDerivAt

/-- The divergence of a vector field. -/
private def dive (VV : E3 → E3) (xx : E3) : ℝ :=
  fderiv ℝ VV xx (basisVec 0) 0 + fderiv ℝ VV xx (basisVec 1) 1 + fderiv ℝ VV xx (basisVec 2) 2

private lemma dive_of {VV : E3 → E3} {LL : Fin 3 → E3 →L[ℝ] ℝ} {xx : E3}
    (h : ∀ ii, HasFDerivAt (fun yy => VV yy ii) (LL ii) xx) :
    dive VV xx = LL 0 (basisVec 0) + LL 1 (basisVec 1) + LL 2 (basisVec 2) := by
  have hd : DifferentiableAt ℝ VV xx :=
    differentiableAt_euclidean.2 fun ii => (h ii).differentiableAt
  have h1 : ∀ ii vv, fderiv ℝ VV xx vv ii = LL ii vv := fun ii vv => by
    rw [← (hasFDerivAt_co hd ii).unique (h ii)]; rfl
  simp only [dive, h1]

private lemma integral_fderiv_zero {ww : E3 → ℝ} (hw : ContDiff ℝ 1 ww) (hs : HasCompactSupport ww)
    (vv : E3) : Integrable (fun xx => fderiv ℝ ww xx vv) ∧ ∫ xx, fderiv ℝ ww xx vv = 0 := by
  have h1 : Integrable (fun xx => fderiv ℝ ww xx vv) :=
    ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply (𝕜 := ℝ) vv)
  refine ⟨h1, ?_⟩
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3))
    (f := fun _ => (1 : ℝ)) (g := ww) (v := vv) (by simp) (by simpa using h1)
    (by simpa using hw.continuous.integrable_of_hasCompactSupport hs)
    (fun xx _ => differentiableAt_const _) (fun xx _ => hw.differentiable one_ne_zero xx)
  simpa using h2

private lemma integral_dive {VV : E3 → E3} (hV : ContDiff ℝ 1 VV) (hs : HasCompactSupport VV) :
    ∫ xx, dive VV xx = 0 := by
  have h1 : ∀ ii : Fin 3, ∀ vv, Integrable (fun xx => fderiv ℝ VV xx vv ii) ∧
      ∫ xx, fderiv ℝ VV xx vv ii = 0 := fun ii vv => by
    have h2 := integral_fderiv_zero (contDiff_euclidean.1 hV ii)
      (hs.comp_left (g := fun yy : E3 => yy ii) rfl) vv
    have h3 : ∀ xx, fderiv ℝ (fun yy => VV yy ii) xx vv = fderiv ℝ VV xx vv ii := fun xx => by
      rw [(hasFDerivAt_co (hV.differentiable one_ne_zero xx) ii).fderiv]; rfl
    simpa only [h3] using h2
  unfold dive
  rw [integral_add ((h1 0 _).1.fun_add (h1 1 _).1) (h1 2 _).1, integral_add (h1 0 _).1 (h1 1 _).1,
    (h1 0 _).2, (h1 1 _).2, (h1 2 _).2]
  simp

private lemma continuous_curl {FF : E3 → E3} (hF : ContDiff ℝ 1 FF) : Continuous (curl FF) := by
  have hc : ∀ ii jj : Fin 3, Continuous (fun xx => fderiv ℝ FF xx (basisVec ii) jj) := fun ii jj =>
    (continuous_co jj).comp ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have heq : curl FF = fun xx => curl FF xx 0 • basisVec 0 + curl FF xx 1 • basisVec 1
      + curl FF xx 2 • basisVec 2 := by
    funext xx; exact vec_eq_sum_basis _ _ _
  rw [heq]
  exact ((((hc 1 2).sub (hc 2 1)).smul continuous_const).add
    (((hc 2 0).sub (hc 0 2)).smul continuous_const)).add
    (((hc 0 1).sub (hc 1 0)).smul continuous_const)

/-! ### The three divergences -/

private lemma dive_cross {AA BB : E3 → E3} {xx : E3} (hA : DifferentiableAt ℝ AA xx)
    (hB : DifferentiableAt ℝ BB xx) :
    dive (fun yy => cross (AA yy) (BB yy)) xx = ⟪BB xx, curl AA xx⟫ - ⟪curl BB xx, AA xx⟫ := by
  have ha := hasFDerivAt_co hA
  have hb := hasFDerivAt_co hB
  have h0 := ((ha 1).fun_mul (hb 2)).fun_sub ((ha 2).fun_mul (hb 1))
  have h1 := ((ha 2).fun_mul (hb 0)).fun_sub ((ha 0).fun_mul (hb 2))
  have h2 := ((ha 0).fun_mul (hb 1)).fun_sub ((ha 1).fun_mul (hb 0))
  have hh := dive_of (VV := fun yy => cross (AA yy) (BB yy)) (xx := xx) (LL := ![_, _, _])
    (fun ii => by fin_cases ii; exacts [h0, h1, h2])
  rw [hh, inner_E3, inner_E3]
  simp only [curl_0, curl_1, curl_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    clm_sub_apply, clm_add_apply, clm_smul_apply,
    ContinuousLinearMap.comp_apply, coordCLM_apply, smul_eq_mul]
  ring

private lemma dive_smul {ph : E3 → ℝ} {BB : E3 → E3} {xx : E3} (hp : DifferentiableAt ℝ ph xx)
    (hB : DifferentiableAt ℝ BB xx) :
    dive (fun yy => ph yy • BB yy) xx = ⟪BB xx, ∇ ph xx⟫ + ph xx * dive BB xx := by
  have hb := hasFDerivAt_co hB
  have hh := dive_of (VV := fun yy => ph yy • BB yy) (xx := xx)
    (LL := fun ii => ph xx • (coordCLM ii).comp (fderiv ℝ BB xx) + BB xx ii • fderiv ℝ ph xx)
    (fun ii => hp.hasFDerivAt.fun_mul (hb ii))
  rw [hh, inner_E3]
  simp only [grad_co, dive,
    clm_sub_apply, clm_add_apply, clm_smul_apply,
    ContinuousLinearMap.comp_apply, coordCLM_apply, smul_eq_mul]
  ring

/-- The Pohozaev field `(x·b) b - |b|² x/2`. -/
private def pohField (BB : E3 → E3) (xx : E3) : E3 := ⟪xx, BB xx⟫ • BB xx - (‖BB xx‖ ^ 2 / 2) • xx

private lemma dive_poh {BB : E3 → E3} {xx : E3} (hB : DifferentiableAt ℝ BB xx)
    (hd : dive BB xx = 0) :
    dive (pohField BB) xx = ⟪curl BB xx, cross (BB xx) xx⟫ - ‖BB xx‖ ^ 2 / 2 := by
  have hb := hasFDerivAt_co hB
  have hx := hasFDerivAt_id_co xx
  have hS := (((hx 0).fun_mul (hb 0)).fun_add ((hx 1).fun_mul (hb 1))).fun_add ((hx 2).fun_mul (hb 2))
  have hN := (((hb 0).fun_mul (hb 0)).fun_add ((hb 1).fun_mul (hb 1))).fun_add ((hb 2).fun_mul (hb 2))
  have hc : ∀ yy ii, pohField BB yy ii
      = (yy 0 * BB yy 0 + yy 1 * BB yy 1 + yy 2 * BB yy 2) * BB yy ii
        - (1 / 2 : ℝ) * ((BB yy 0 * BB yy 0 + BB yy 1 * BB yy 1 + BB yy 2 * BB yy 2) * yy ii) := by
    intro yy ii
    simp only [pohField, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_E3, norm_sq_E3]
    ring
  have hh := dive_of (VV := pohField BB) (xx := xx) (fun ii => by
    simp only [hc]
    exact (hS.fun_mul (hb ii)).fun_sub ((hN.fun_mul (hx ii)).const_mul (1 / 2 : ℝ)))
  have hd' : fderiv ℝ BB xx (basisVec 2) 2
      = -(fderiv ℝ BB xx (basisVec 0) 0 + fderiv ℝ BB xx (basisVec 1) 1) := by
    unfold dive at hd; linarith
  rw [hh, inner_E3, norm_sq_E3]
  simp only [curl_0, curl_1, curl_2, cross_0, cross_1, cross_2,
    clm_sub_apply, clm_add_apply, clm_smul_apply,
    ContinuousLinearMap.comp_apply, coordCLM_apply, smul_eq_mul, basisVec_0_0, basisVec_0_1,
    basisVec_0_2, basisVec_1_0, basisVec_1_1, basisVec_1_2, basisVec_2_0, basisVec_2_1,
    basisVec_2_2, hd']
  ring

/-! ### The bound for smooth fields -/

private lemma exists_cutoffCoeff_bound : ∃ CC : ℝ, 0 ≤ CC ∧ ∀ RR : ℝ, 0 < RR → ∀ xx : E3,
    |cutoffCoeff RR xx| * ‖xx‖ ^ 2 ≤ CC := by
  obtain ⟨Cb, hCb, hb⟩ := exists_bound_deriv_bump14
  refine ⟨8 * Cb, by positivity, fun RR hR xx => ?_⟩
  rcases le_or_gt (2 * RR) ‖xx‖ with h | h
  · rw [cutoffCoeff_eq_zero_of_ge hR h]; simpa using hCb
  · have h1 : ‖xx‖ ^ 2 ≤ (2 * RR) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h.le 2
    have h2 : |cutoffCoeff RR xx| ≤ Cb * (2 / RR ^ 2) := by
      rw [cutoffCoeff, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 / RR ^ 2 by positivity)]
      exact mul_le_mul_of_nonneg_right (hb _) (by positivity)
    calc |cutoffCoeff RR xx| * ‖xx‖ ^ 2 ≤ Cb * (2 / RR ^ 2) * (2 * RR) ^ 2 := by gcongr
      _ = 8 * Cb := by field_simp; ring

private lemma abs_inner_poh_le (BB : E3 → E3) (xx : E3) :
    |⟪xx, pohField BB xx⟫| ≤ ‖xx‖ ^ 2 * ‖BB xx‖ ^ 2 := by
  have h1 : ⟪xx, pohField BB xx⟫ = ⟪xx, BB xx⟫ ^ 2 - ‖BB xx‖ ^ 2 / 2 * ‖xx‖ ^ 2 := by
    rw [pohField, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]; ring
  have h2 : ⟪xx, BB xx⟫ ^ 2 ≤ ‖xx‖ ^ 2 * ‖BB xx‖ ^ 2 := by
    rw [← mul_pow]; exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)
  have h3 : 0 ≤ ‖xx‖ ^ 2 * ‖BB xx‖ ^ 2 := by positivity
  rw [h1, abs_le]
  constructor <;> nlinarith [sq_nonneg ⟪xx, BB xx⟫]

private lemma contDiff_poh {BB : E3 → E3} (hB : ContDiff ℝ 1 BB) : ContDiff ℝ 1 (pohField BB) :=
  ((contDiff_id.inner ℝ hB).smul hB).sub (((hB.norm_sq ℝ).div_const 2).smul contDiff_id)

/-- `∫ |b|²/2 = ∫ (∇ × b)·(b × x)` for divergence-free `b ∈ L²` whose curl has compact support. -/
private lemma pohozaev {BB : E3 → E3} (hB : ContDiff ℝ 1 BB) (hd : ∀ xx, dive BB xx = 0)
    (h2 : Integrable fun xx => ‖BB xx‖ ^ 2) (hK : Integrable fun xx => ⟪curl BB xx, cross (BB xx) xx⟫) :
    ∫ xx, ‖BB xx‖ ^ 2 = 2 * ∫ xx, ⟪curl BB xx, cross (BB xx) xx⟫ := by
  obtain ⟨CC, hC0, hC⟩ := exists_cutoffCoeff_bound
  let rn : ℕ → ℝ := fun nn => (nn : ℝ) + 1
  have hrn : ∀ nn, 0 < rn nn := fun nn => by positivity
  let GG : E3 → ℝ := fun xx => ⟪curl BB xx, cross (BB xx) xx⟫ - ‖BB xx‖ ^ 2 / 2
  let FF : ℕ → E3 → ℝ := fun nn xx =>
    cutoffCoeff (rn nn) xx * ⟪xx, pohField BB xx⟫ + cutoff (rn nn) xx * GG xx
  have hGc : Continuous GG :=
    ((continuous_curl hB).inner (continuous_cross hB.continuous continuous_id)).sub
      ((hB.continuous.norm.pow 2).div_const 2)
  have hGi : Integrable GG := hK.sub (h2.div_const 2)
  have hF0 : ∀ nn, ∫ xx, FF nn xx = 0 := fun nn => by
    have h3 : HasCompactSupport (cutoff (rn nn)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (2 * rn nn))
        fun xx hx => by
          rw [mem_closedBall_zero_iff]
          by_contra h
          exact hx (cutoff_eq_zero (hrn nn) (not_le.1 h).le)
    rw [← integral_dive ((contDiff_cutoff (rn nn)).smul (contDiff_poh hB)) h3.smul_right]
    refine integral_congr_ae (ae_of_all _ fun xx => ?_)
    have h4 := dive_smul (ph := cutoff (rn nn)) (BB := pohField BB) (xx := xx)
      ((contDiff_cutoff (rn nn)).differentiable one_ne_zero xx)
      ((contDiff_poh hB).differentiable one_ne_zero xx)
    rw [(hasGradientAt_cutoff (rn nn) xx).gradient,
      dive_poh (hB.differentiable one_ne_zero xx) (hd xx), real_inner_smul_right,
      real_inner_comm] at h4
    exact h4.symm
  have hlim : Tendsto (fun nn => ∫ xx, FF nn xx) atTop (𝓝 (∫ xx, GG xx)) := by
    refine tendsto_integral_of_dominated_convergence (fun xx => CC * ‖BB xx‖ ^ 2 + |GG xx|)
      (fun nn => ?_) ((h2.const_mul CC).add hGi.abs) (fun nn => ae_of_all _ fun xx => ?_)
      (ae_of_all _ fun xx => ?_)
    · exact (((continuous_cutoffCoeff _).mul (continuous_id.inner (contDiff_poh hB).continuous)).add
        ((contDiff_cutoff _).continuous.mul hGc)).aestronglyMeasurable
    · have h3 := abs_inner_poh_le BB xx
      have h4 := hC (rn nn) (hrn nn) xx
      have h5 : |cutoff (rn nn) xx| ≤ 1 := by
        rw [abs_of_nonneg (cutoff_nonneg _ _)]; exact cutoff_le_one _ _
      calc ‖FF nn xx‖ ≤ |cutoffCoeff (rn nn) xx * ⟪xx, pohField BB xx⟫| + |cutoff (rn nn) xx * GG xx| :=
            abs_add_le _ _
        _ = |cutoffCoeff (rn nn) xx| * |⟪xx, pohField BB xx⟫| + |cutoff (rn nn) xx| * |GG xx| := by
            rw [abs_mul, abs_mul]
        _ ≤ |cutoffCoeff (rn nn) xx| * (‖xx‖ ^ 2 * ‖BB xx‖ ^ 2) + 1 * |GG xx| := by gcongr
        _ = (|cutoffCoeff (rn nn) xx| * ‖xx‖ ^ 2) * ‖BB xx‖ ^ 2 + |GG xx| := by ring
        _ ≤ _ := by gcongr
    · obtain ⟨NN, hN⟩ := exists_nat_gt ‖xx‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop NN] with nn hn
      have h3 : ‖xx‖ < rn nn := by
        have : (NN : ℝ) ≤ nn := by exact_mod_cast hn
        change ‖xx‖ < (nn : ℝ) + 1
        linarith
      change GG xx = cutoffCoeff (rn nn) xx * _ + cutoff (rn nn) xx * GG xx
      rw [cutoffCoeff_eq_zero_of_lt (hrn nn) h3, cutoff_eq_one (hrn nn) h3.le]
      ring
  have h3 : ∫ xx, GG xx = 0 := by
    refine tendsto_nhds_unique hlim ?_
    simp only [hF0]
    exact tendsto_const_nhds
  have h4 : ∫ xx, GG xx = (∫ xx, ⟪curl BB xx, cross (BB xx) xx⟫) - (∫ xx, ‖BB xx‖ ^ 2) / 2 := by
    change ∫ xx, (⟪curl BB xx, cross (BB xx) xx⟫ - ‖BB xx‖ ^ 2 / 2) = _
    rw [integral_sub hK (h2.div_const 2), integral_div]
  linarith

private lemma smooth_bound {BB : E3 → E3} (hB : ContDiff ℝ 1 BB) (hd : ∀ xx, dive BB xx = 0)
    (h2 : Integrable fun xx => ‖BB xx‖ ^ 2) {RR : ℝ} (hR : 0 < RR)
    (hs : ∀ xx, RR < ‖xx‖ → curl BB xx = 0) :
    ∫ xx, ‖BB xx‖ ^ 2 ≤ 4 * RR ^ 2 * ∫ xx, ‖curl BB xx‖ ^ 2 := by
  have hcs : HasCompactSupport (curl BB) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) RR) fun xx hx => by
      rw [mem_closedBall_zero_iff]
      by_contra h
      exact hx (hs xx (not_le.1 h))
  have hc := continuous_curl hB
  have hK : Integrable fun xx => ⟪curl BB xx, cross (BB xx) xx⟫ := by
    refine (hc.inner (continuous_cross hB.continuous continuous_id)).integrable_of_hasCompactSupport ?_
    refine hcs.mono fun xx hx => ?_
    contrapose! hx
    have h0 : curl BB xx = 0 := by simpa using hx
    simp [h0]
  have hK2 : Integrable fun xx => ‖curl BB xx‖ ^ 2 := by
    refine (hc.norm.pow 2).integrable_of_hasCompactSupport ?_
    exact hcs.comp_left (g := fun vv : E3 => ‖vv‖ ^ 2) (by simp)
  have h3 := pohozaev hB hd h2 hK
  have h4 : ∫ xx, ⟪curl BB xx, cross (BB xx) xx⟫
      ≤ ∫ xx, (1 / 4 * ‖BB xx‖ ^ 2 + RR ^ 2 * ‖curl BB xx‖ ^ 2) := by
    refine integral_mono hK ((h2.const_mul _).add (hK2.const_mul _)) fun xx => ?_
    simp only []
    rcases le_or_gt ‖xx‖ RR with h | h
    · calc ⟪curl BB xx, cross (BB xx) xx⟫ ≤ ‖curl BB xx‖ * ‖cross (BB xx) xx‖ := real_inner_le_norm _ _
        _ ≤ ‖curl BB xx‖ * (‖BB xx‖ * RR) := by
            gcongr; exact (norm_cross_le _ _).trans (by gcongr)
        _ ≤ _ := by nlinarith [sq_nonneg (1 / 2 * ‖BB xx‖ - RR * ‖curl BB xx‖)]
    · rw [hs xx h, inner_zero_left]; positivity
  rw [integral_add (h2.const_mul _) (hK2.const_mul _), integral_const_mul, integral_const_mul] at h4
  linarith

/-! ### Mollification of the trial fields -/

private lemma curl_smul_const {ps : E3 → ℝ} {xx : E3} (hd : DifferentiableAt ℝ ps xx) (aa : E3) :
    curl (fun yy => ps yy • aa) xx
      = !₂[fderiv ℝ ps xx (basisVec 1) * aa 2 - fderiv ℝ ps xx (basisVec 2) * aa 1,
        fderiv ℝ ps xx (basisVec 2) * aa 0 - fderiv ℝ ps xx (basisVec 0) * aa 2,
        fderiv ℝ ps xx (basisVec 0) * aa 1 - fderiv ℝ ps xx (basisVec 1) * aa 0] := by
  have h1 : fderiv ℝ (fun yy => ps yy • aa) xx = (fderiv ℝ ps xx).smulRight aa :=
    (hd.hasFDerivAt.smul_const aa).fderiv
  rw [curl, h1]
  rfl

private lemma fderiv_shift {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff) (xx tt vv : E3) :
    fderiv ℝ (fun yy => ff (xx - yy)) tt vv = -fderiv ℝ ff (xx - tt) vv := by
  have h1 := ((hf.differentiable one_ne_zero (xx - tt)).hasFDerivAt).comp tt
    ((hasFDerivAt_id (𝕜 := ℝ) tt).const_sub xx)
  have h2 : fderiv ℝ (fun yy => ff (xx - yy)) tt = _ := h1.fderiv
  rw [h2]
  simp

/-- The average of a field with weight `w`. -/
private def avg (ww : E3 → ℝ) (BB : E3 → E3) (xx : E3) : E3 := ∫ tt, ww tt • BB (xx - tt)

private lemma contDiff_avg {ww : E3 → ℝ} (hw : ContDiff ℝ 1 ww) (hs : HasCompactSupport ww)
    {BB : E3 → E3} (hB : LocallyIntegrable BB volume) : ContDiff ℝ 1 (avg ww BB) :=
  hs.contDiff_convolution_left (n := 1) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E3 →L[ℝ] E3) hw hB

private lemma avg_co {ww : E3 → ℝ} (hw : ContDiff ℝ 1 ww) (hs : HasCompactSupport ww)
    {BB : E3 → E3} (hB : LocallyIntegrable BB volume) (xx : E3) (jj : Fin 3) :
    avg ww BB xx jj = ∫ tt, ww (xx - tt) * BB tt jj := by
  have hint : Integrable (fun tt => ww tt • BB (xx - tt)) volume :=
    hs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E3 →L[ℝ] E3)
      hw.continuous hB xx
  have h1 : avg ww BB xx jj = ∫ tt, (ww tt • BB (xx - tt)) jj :=
    ((coordCLM jj).integral_comp_comm hint).symm
  rw [h1, ← integral_sub_left_eq_self _ volume xx]
  refine integral_congr_ae (ae_of_all _ fun yy => ?_)
  simp only [sub_sub_cancel, PiLp.smul_apply, smul_eq_mul]

private lemma fderiv_avg_co {ww : E3 → ℝ} (hw : ContDiff ℝ 1 ww) (hs : HasCompactSupport ww)
    {BB : E3 → E3} (hB : LocallyIntegrable BB volume) (xx uu : E3) (jj : Fin 3) :
    Integrable (fun tt => fderiv ℝ ww (xx - tt) uu * BB tt jj) ∧
    fderiv ℝ (avg ww BB) xx uu jj = ∫ tt, fderiv ℝ ww (xx - tt) uu * BB tt jj := by
  let LL : ℝ →L[ℝ] E3 →L[ℝ] E3 := ContinuousLinearMap.lsmul ℝ ℝ
  have hcomp : CompleteSpace (E3 →L[ℝ] E3) := FiniteDimensional.completeSpace ℝ (E3 →L[ℝ] E3)
  have hfd : fderiv ℝ (avg ww BB) xx = ∫ tt, (LL.precompL E3) (fderiv ℝ ww tt) (BB (xx - tt)) :=
    (hs.hasFDerivAt_convolution_left LL hw hB xx).fderiv
  have hint1 : Integrable (fun tt => (LL.precompL E3) (fderiv ℝ ww tt) (BB (xx - tt))) volume :=
    (hs.fderiv ℝ).convolutionExists_left (LL.precompL E3) (hw.continuous_fderiv one_ne_zero) hB xx
  let TT : (E3 →L[ℝ] E3) →L[ℝ] ℝ := (coordCLM jj).comp (ContinuousLinearMap.apply ℝ E3 uu)
  have hT : ∀ tt, TT ((LL.precompL E3) (fderiv ℝ ww tt) (BB (xx - tt)))
      = fderiv ℝ ww tt uu * BB (xx - tt) jj := fun tt => rfl
  have h2 : Integrable fun tt => fderiv ℝ ww tt uu * BB (xx - tt) jj := by
    simpa only [hT] using TT.integrable_comp hint1
  constructor
  · simpa only [sub_sub_cancel] using h2.comp_sub_left xx
  · have h3 : fderiv ℝ (avg ww BB) xx uu jj = ∫ tt, fderiv ℝ ww tt uu * BB (xx - tt) jj := by
      have h4 := TT.integral_comp_comm hint1
      simp only [hT] at h4
      rw [h4, ← hfd]; rfl
    rw [h3, ← integral_sub_left_eq_self _ volume xx]
    simp only [sub_sub_cancel]

private lemma dive_avg {Om : Set E3} {KK bb : E3 → E3} (hF : IsFieldOf 1 Om KK bb) {ww : E3 → ℝ}
    (hw : ContDiff ℝ 1 ww) (hs : HasCompactSupport ww) (xx : E3) : dive (avg ww bb) xx = 0 := by
  have hd := fun uu jj => fderiv_avg_co hw hs hF.locallyIntegrable xx uu jj
  have hps : ContDiff ℝ 1 fun yy => ww (xx - yy) := hw.comp (contDiff_const.sub contDiff_id)
  have h1 := hF.gauss (fun yy => ww (xx - yy)) hps (hs.comp_homeomorph (Homeomorph.subLeft xx))
  have h2 : ∀ yy, ⟪bb yy, ∇ (fun yy => ww (xx - yy)) yy⟫
      = -(fderiv ℝ ww (xx - yy) (basisVec 0) * bb yy 0 + fderiv ℝ ww (xx - yy) (basisVec 1) * bb yy 1
        + fderiv ℝ ww (xx - yy) (basisVec 2) * bb yy 2) := fun yy => by
    rw [inner_E3]; simp only [grad_co, fderiv_shift hw]; ring
  simp only [h2] at h1
  rw [integral_neg, integral_add ((hd _ 0).1.fun_add (hd _ 1).1) (hd _ 2).1,
    integral_add (hd _ 0).1 (hd _ 1).1] at h1
  rw [dive, (hd _ 0).2, (hd _ 1).2, (hd _ 2).2]
  linarith

private lemma curl_avg {Om : Set E3} (hO : MeasurableSet Om) {KK bb : E3 → E3}
    (hF : IsFieldOf 1 Om KK bb) (hKl : LocallyIntegrable (Om.indicator KK) volume) {ww : E3 → ℝ}
    (hw : ContDiff ℝ 1 ww) (hs : HasCompactSupport ww) (xx : E3) :
    curl (avg ww bb) xx = avg ww (Om.indicator KK) xx := by
  have hd := fun uu jj => fderiv_avg_co hw hs hF.locallyIntegrable xx uu jj
  have hps : ContDiff ℝ 1 fun yy => ww (xx - yy) := hw.comp (contDiff_const.sub contDiff_id)
  have hpc : HasCompactSupport fun yy => ww (xx - yy) := hs.comp_homeomorph (Homeomorph.subLeft xx)
  have h1 : ∀ jj : Fin 3, ∫ yy, ⟪bb yy, curl (fun yy => ww (xx - yy) • basisVec jj) yy⟫
      = avg ww (Om.indicator KK) xx jj := fun jj => by
    rw [hF.ampere (fun yy => ww (xx - yy) • basisVec jj) (hps.smul contDiff_const) hpc.smul_right,
      one_mul, avg_co hw hs hKl, ← integral_indicator hO]
    refine integral_congr_ae (ae_of_all _ fun yy => ?_)
    by_cases h : yy ∈ Om
    · simp only [indicator_of_mem h, real_inner_smul_right, inner_basisVec]
    · simp [indicator_of_notMem h]
  have hdf : ∀ yy, DifferentiableAt ℝ (fun yy => ww (xx - yy)) yy := fun yy =>
    hps.differentiable one_ne_zero yy
  refine ext_E3 ?_ ?_ ?_
  · rw [← h1 0, curl_0, (hd _ 2).2, (hd _ 1).2, ← integral_sub (hd _ 2).1 (hd _ 1).1]
    refine integral_congr_ae (ae_of_all _ fun yy => ?_)
    simp only [curl_smul_const (hdf yy), inner_E3, fderiv_shift hw, vec_apply_0, vec_apply_1,
      vec_apply_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, basisVec_0_0, basisVec_0_1, basisVec_0_2]
    ring
  · rw [← h1 1, curl_1, (hd _ 0).2, (hd _ 2).2, ← integral_sub (hd _ 0).1 (hd _ 2).1]
    refine integral_congr_ae (ae_of_all _ fun yy => ?_)
    simp only [curl_smul_const (hdf yy), inner_E3, fderiv_shift hw, vec_apply_0, vec_apply_1,
      vec_apply_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, basisVec_1_0, basisVec_1_1, basisVec_1_2]
    ring
  · rw [← h1 2, curl_2, (hd _ 1).2, (hd _ 0).2, ← integral_sub (hd _ 1).1 (hd _ 0).1]
    refine integral_congr_ae (ae_of_all _ fun yy => ?_)
    simp only [curl_smul_const (hdf yy), inner_E3, fderiv_shift hw, vec_apply_0, vec_apply_1,
      vec_apply_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, basisVec_2_0, basisVec_2_1, basisVec_2_2]
    ring

/-- The lower bound: `‖b‖_{L²(ℝ³)} ≤ 2 (R+1) ‖K‖_{L²(Ω)}` for `Ω ⊆ B_R`. -/
private lemma trial_bound {Om : Set E3} (hO : MeasurableSet Om) {RR : ℝ} (hR : 0 ≤ RR)
    (hOR : ∀ xx ∈ Om, ‖xx‖ ≤ RR) {KK bb : E3 → E3} (hF : IsFieldOf 1 Om KK bb)
    (hK : MemLp KK 2 (volume.restrict Om)) (hb : MemLp bb 2 volume) :
    ∫ xx, ‖bb xx‖ ^ 2 ≤ 4 * (RR + 1) ^ 2 * ∫ xx in Om, ‖KK xx‖ ^ 2 := by
  have hKi : MemLp (Om.indicator KK) 2 volume := (memLp_indicator_iff_restrict hO.nullMeasurableSet).2 hK
  have hKl : LocallyIntegrable (Om.indicator KK) volume := hKi.locallyIntegrable (by norm_num)
  let ph : ℕ → ContDiffBump (0 : E3) := fun nn =>
    ⟨1 / 2 * (1 / (nn + 1 : ℝ)), 1 / (nn + 1 : ℝ), by positivity, by
      have : (0 : ℝ) < 1 / (nn + 1 : ℝ) := by positivity
      linarith⟩
  have hro : ∀ nn, (ph nn).rOut ≤ 1 := fun nn => by
    change 1 / ((nn : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg nn : (0 : ℝ) ≤ nn)]
  let wn : ℕ → E3 → ℝ := fun nn => (ph nn).normed volume
  have hw : ∀ nn, ContDiff ℝ 1 (wn nn) := fun nn => (ph nn).contDiff_normed
  have hs : ∀ nn, HasCompactSupport (wn nn) := fun nn => (ph nn).hasCompactSupport_normed
  have hle : ∀ nn {BB : E3 → E3}, MemLp BB 2 volume →
      MemLp (avg (wn nn) BB) 2 volume ∧ eLpNorm (avg (wn nn) BB) 2 volume ≤ eLpNorm BB 2 volume := by
    intro nn BB hB
    have hm := (contDiff_avg (hw nn) (hs nn) (hB.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable
      (μ := (volume : Measure E3))
    have h1 : eLpNorm (avg (wn nn) BB) 2 volume ≤ eLpNorm BB 2 volume :=
      eLpNorm_average_le (ph nn).continuous_normed (ph nn).nonneg_normed (ph nn).integrable_normed
        (ph nn).integral_normed hB.aestronglyMeasurable (by norm_num) (by norm_num) hm
    exact ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (h1.trans_lt hB.eLpNorm_lt_top), h1⟩
  have hbn : ∀ nn, eLpNorm (avg (wn nn) bb) 2 volume
      ≤ ENNReal.ofReal (2 * (RR + 1)) * eLpNorm (Om.indicator KK) 2 volume := by
    intro nn
    have hc := fun xx => curl_avg hO hF hKl (hw nn) (hs nn) xx
    have h0 : ∀ xx, RR + 1 < ‖xx‖ → curl (avg (wn nn) bb) xx = 0 := fun xx hx => by
      rw [hc xx, avg]
      refine integral_eq_zero_of_ae (ae_of_all _ fun tt => ?_)
      by_cases h : ‖tt‖ < (ph nn).rOut
      · have h1 : xx - tt ∉ Om := fun h2 => by
          have h3 := hOR _ h2
          have h4 := norm_sub_norm_le xx tt
          have h5 := hro nn
          linarith
        simp [indicator_of_notMem h1]
      · have h1 : wn nn tt = 0 := by
          by_contra h2
          have h3 : tt ∈ Function.support ((ph nn).normed volume) := h2
          rw [(ph nn).support_normed_eq, mem_ball_zero_iff] at h3
          exact h h3
        simp [h1]
    have h1 := smooth_bound (contDiff_avg (hw nn) (hs nn) hF.locallyIntegrable)
      (dive_avg hF (hw nn) (hs nn))
      ((memLp_two_iff_integrable_sq_norm (hle nn hb).1.aestronglyMeasurable).1 (hle nn hb).1)
      (show 0 < RR + 1 by linarith) h0
    simp only [hc] at h1
    have h2 : eLpNorm (avg (wn nn) bb) 2 volume
        ≤ ENNReal.ofReal (2 * (RR + 1)) * eLpNorm (avg (wn nn) (Om.indicator KK)) 2 volume := by
      rw [eLpNorm_two_eq (hle nn hb).1, eLpNorm_two_eq (hle nn hKi).1,
        ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
      rw [show 4 * (RR + 1) ^ 2 = (2 * (RR + 1)) ^ 2 by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by linarith)]
    exact h2.trans (by gcongr; exact (hle nn hKi).2)
  have hlim : ∀ᵐ xx, Tendsto (fun nn => avg (wn nn) bb xx) atTop (𝓝 (bb xx)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := ph) (K := 2) ?_
      (Eventually.of_forall fun nn => ?_) hF.locallyIntegrable
    · exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · change 1 / ((nn : ℝ) + 1) ≤ 2 * (1 / 2 * (1 / ((nn : ℝ) + 1)))
      linarith
  have h1 : eLpNorm bb 2 volume
      ≤ ENNReal.ofReal (2 * (RR + 1)) * eLpNorm (Om.indicator KK) 2 volume :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbn)
      (fun nn => (hle nn hb).1.aestronglyMeasurable) hb.aestronglyMeasurable hlim
  have h2 := pow_le_pow_left' h1 2
  have h3 : ∫ xx, ‖Om.indicator KK xx‖ ^ 2 = ∫ xx in Om, ‖KK xx‖ ^ 2 := by
    rw [← integral_indicator hO]
    refine integral_congr_ae (ae_of_all _ fun xx => ?_)
    by_cases h : xx ∈ Om
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  have h4 : 0 ≤ ∫ xx in Om, ‖KK xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  rw [mul_pow, eLpNorm_two_sq hb, eLpNorm_two_sq hKi, h3, ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  linarith

/-! ### A trial field in every open set

For `g ∈ C_c^∞(Ω)` let `f = ∂_φ g` be the derivative along the rotation about the axis and
`b = ∇ × (f e_z)`. The azimuthal average of `f`, and with it that of `b`, vanishes. -/

section Trial

open scoped ContDiff

/-- The generator `x ↦ e_z × x` of the rotations about the axis. -/
private def rotGen : E3 →L[ℝ] E3 :=
  (coordCLM 0).smulRight (basisVec 1) - (coordCLM 1).smulRight (basisVec 0)

private lemma rotGen_apply (xx : E3) : rotGen xx = xx 0 • basisVec 1 - xx 1 • basisVec 0 := rfl

private lemma rotGen_e0 : rotGen (basisVec 0) = basisVec 1 := by
  rw [rotGen_apply, basisVec_0_0, basisVec_0_1]; simp

private lemma rotGen_e1 : rotGen (basisVec 1) = -basisVec 0 := by
  rw [rotGen_apply, basisVec_1_0, basisVec_1_1]; simp

/-- The derivative along the rotation about the axis. -/
private def rotDer (gg : E3 → ℝ) (xx : E3) : ℝ := fderiv ℝ gg xx (rotGen xx)

/-- The curl of `f e_z`. -/
private def curlZ (ff : E3 → ℝ) (xx : E3) : E3 :=
  fderiv ℝ ff xx (basisVec 1) • basisVec 0 - fderiv ℝ ff xx (basisVec 0) • basisVec 1

private lemma curlZ_0 (ff : E3 → ℝ) (xx : E3) : curlZ ff xx 0 = fderiv ℝ ff xx (basisVec 1) := by
  simp [curlZ, basisVec_0_0, basisVec_1_0]
private lemma curlZ_1 (ff : E3 → ℝ) (xx : E3) : curlZ ff xx 1 = -fderiv ℝ ff xx (basisVec 0) := by
  simp [curlZ, basisVec_0_1, basisVec_1_1]
private lemma curlZ_2 (ff : E3 → ℝ) (xx : E3) : curlZ ff xx 2 = 0 := by
  simp [curlZ, basisVec_0_2, basisVec_1_2]

private lemma contDiff_rotDer {gg : E3 → ℝ} (hg : ContDiff ℝ ∞ gg) : ContDiff ℝ ∞ (rotDer gg) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply rotGen.contDiff

private lemma contDiff_curlZ {ff : E3 → ℝ} (hf : ContDiff ℝ ∞ ff) : ContDiff ℝ ∞ (curlZ ff) := by
  have h1 := hf.fderiv_right (m := ∞) (by simp)
  exact ((h1.clm_apply contDiff_const).smul contDiff_const).sub
    ((h1.clm_apply contDiff_const).smul contDiff_const)

private lemma tsupport_rotDer (gg : E3 → ℝ) : tsupport (rotDer gg) ⊆ tsupport gg := by
  refine closure_minimal (fun xx hx => ?_) (isClosed_tsupport gg)
  refine support_fderiv_subset ℝ fun h => hx ?_
  simp [rotDer, h]

private lemma tsupport_curlZ (ff : E3 → ℝ) : tsupport (curlZ ff) ⊆ tsupport ff := by
  refine closure_minimal (fun xx hx => ?_) (isClosed_tsupport ff)
  refine support_fderiv_subset ℝ fun h => hx ?_
  simp [curlZ, h]

private lemma curl_eq_zero_of_notMem {BB : E3 → E3} {xx : E3} (hx : xx ∉ tsupport BB) :
    curl BB xx = 0 := by
  have h : fderiv ℝ BB xx = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  refine ext_E3 ?_ ?_ ?_ <;> simp [curl_0, curl_1, curl_2, h]

private lemma snd_symm {gg : E3 → ℝ} (hg : ContDiff ℝ ∞ gg) (xx uu vv : E3) :
    fderiv ℝ (fderiv ℝ gg) xx uu vv = fderiv ℝ (fderiv ℝ gg) xx vv uu :=
  (hg.contDiffAt.isSymmSndFDerivAt (by simp)) uu vv

private lemma hasFDerivAt_partial {gg : E3 → ℝ} (hg : ContDiff ℝ ∞ gg) (xx uu : E3) :
    HasFDerivAt (fun yy => fderiv ℝ gg yy uu)
      ((ContinuousLinearMap.apply ℝ ℝ uu).comp (fderiv ℝ (fderiv ℝ gg) xx)) xx :=
  (ContinuousLinearMap.apply ℝ ℝ uu).hasFDerivAt.comp xx
    (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) xx).hasFDerivAt

private lemma dive_curlZ {ff : E3 → ℝ} (hf : ContDiff ℝ ∞ ff) (xx : E3) : dive (curlZ ff) xx = 0 := by
  have h0 := hasFDerivAt_partial hf xx (basisVec 1)
  have h1 := (hasFDerivAt_partial hf xx (basisVec 0)).fun_neg
  have h2 : HasFDerivAt (fun _ : E3 => (0 : ℝ)) (0 : E3 →L[ℝ] ℝ) xx := hasFDerivAt_const (0 : ℝ) xx
  have hh := dive_of (VV := curlZ ff) (xx := xx)
    (LL := ![(ContinuousLinearMap.apply ℝ ℝ (basisVec 1)).comp (fderiv ℝ (fderiv ℝ ff) xx),
      -(ContinuousLinearMap.apply ℝ ℝ (basisVec 0)).comp (fderiv ℝ (fderiv ℝ ff) xx), 0]) (fun ii => by
    fin_cases ii
    · exact h0.congr_of_eventuallyEq (Eventually.of_forall fun yy => curlZ_0 ff yy)
    · exact h1.congr_of_eventuallyEq (Eventually.of_forall fun yy => curlZ_1 ff yy)
    · exact h2.congr_of_eventuallyEq (Eventually.of_forall fun yy => curlZ_2 ff yy))
  rw [hh]
  have h2 := snd_symm hf xx (basisVec 0) (basisVec 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change fderiv ℝ (fderiv ℝ ff) xx (basisVec 0) (basisVec 1)
    + -(fderiv ℝ (fderiv ℝ ff) xx (basisVec 1) (basisVec 0)) + 0 = 0
  rw [h2]; ring

/-- A continuously differentiable field with compact support in `Ω` is the field of its curl. -/
private lemma isFieldOf_curl {Om : Set E3} {BB : E3 → E3} (hB : ContDiff ℝ 1 BB)
    (hs : HasCompactSupport BB) (hO : tsupport BB ⊆ Om) (hd : ∀ xx, dive BB xx = 0) :
    IsFieldOf 1 Om (curl BB) BB where
  locallyIntegrable := hB.continuous.locallyIntegrable
  ampere := fun Ph hP hPs => by
    have hcs : HasCompactSupport (curl BB) :=
      HasCompactSupport.of_support_subset_isCompact hs fun xx hx => by
        by_contra h
        exact hx (curl_eq_zero_of_notMem h)
    have i1 : Integrable fun xx => ⟪BB xx, curl Ph xx⟫ :=
      (hB.continuous.inner (continuous_curl hP)).integrable_of_hasCompactSupport
        (hs.mono fun xx hx => by contrapose! hx; simp_all)
    have i2 : Integrable fun xx => ⟪curl BB xx, Ph xx⟫ :=
      ((continuous_curl hB).inner hP.continuous).integrable_of_hasCompactSupport
        (hcs.mono fun xx hx => by contrapose! hx; simp_all)
    have hcd : ContDiff ℝ 1 fun yy => cross (Ph yy) (BB yy) := by
      have hp := contDiff_euclidean.1 hP
      have hb := contDiff_euclidean.1 hB
      refine contDiff_euclidean.2 fun ii => ?_
      fin_cases ii
      · exact ((hp 1).mul (hb 2)).sub ((hp 2).mul (hb 1))
      · exact ((hp 2).mul (hb 0)).sub ((hp 0).mul (hb 2))
      · exact ((hp 0).mul (hb 1)).sub ((hp 1).mul (hb 0))
    have hcc : HasCompactSupport fun yy => cross (Ph yy) (BB yy) :=
      hPs.mono fun xx hx => by
        contrapose! hx
        have h0 : Ph xx = 0 := by simpa using hx
        simp [h0, cross_zero_left]
    have h1 := integral_dive hcd hcc
    simp only [dive_cross (hP.differentiable one_ne_zero _) (hB.differentiable one_ne_zero _)] at h1
    rw [integral_sub i1 i2, sub_eq_zero] at h1
    rw [h1, one_mul]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun xx hx => ?_).symm
    rw [curl_eq_zero_of_notMem fun h => hx (hO h), inner_zero_left]
  gauss := fun ph hp hps => by
    have h1 := integral_dive (hp.smul hB) (hps.smul_right (f' := BB))
    have h2 : ∀ xx, dive (fun yy => ph yy • BB yy) xx = ⟪BB xx, ∇ ph xx⟫ := fun xx => by
      rw [dive_smul (hp.differentiable one_ne_zero xx) (hB.differentiable one_ne_zero xx), hd]; ring
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun xx => (h2 xx).symm)

private lemma rotZ_eq (tt : ℝ) (xx : E3) : rotZ tt xx =
    (Real.cos tt * xx 0 - Real.sin tt * xx 1) • basisVec 0
      + (Real.sin tt * xx 0 + Real.cos tt * xx 1) • basisVec 1 + xx 2 • basisVec 2 :=
  vec_eq_sum_basis _ _ _

private lemma hasDerivAt_rotZ (xx : E3) (tt : ℝ) :
    HasDerivAt (fun ss => rotZ ss xx) (rotGen (rotZ tt xx)) tt := by
  have h1 := (((Real.hasDerivAt_cos tt).mul_const (xx 0)).fun_sub
    ((Real.hasDerivAt_sin tt).mul_const (xx 1))).smul_const (basisVec 0)
  have h2 := (((Real.hasDerivAt_sin tt).mul_const (xx 0)).fun_add
    ((Real.hasDerivAt_cos tt).mul_const (xx 1))).smul_const (basisVec 1)
  have h3 := (h1.fun_add h2).add_const (xx 2 • basisVec 2)
  have h4 : (fun ss => rotZ ss xx) = fun ss =>
    (Real.cos ss * xx 0 - Real.sin ss * xx 1) • basisVec 0
      + (Real.sin ss * xx 0 + Real.cos ss * xx 1) • basisVec 1 + xx 2 • basisVec 2 := by
    funext ss; exact rotZ_eq ss xx
  rw [h4]
  convert h3 using 1
  have h5 : rotZ tt xx 0 = Real.cos tt * xx 0 - Real.sin tt * xx 1 := rfl
  have h6 : rotZ tt xx 1 = Real.sin tt * xx 0 + Real.cos tt * xx 1 := rfl
  rw [rotGen_apply, h5, h6]
  module

private lemma hasDerivAt_along {gg : E3 → ℝ} (hg : ContDiff ℝ ∞ gg) (xx : E3) (tt : ℝ) :
    HasDerivAt (fun ss => gg (rotZ ss xx)) (rotDer gg (rotZ tt xx)) tt :=
  ((hg.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt tt (hasDerivAt_rotZ xx tt)

private lemma fderiv_rotDer {gg : E3 → ℝ} (hg : ContDiff ℝ ∞ gg) (xx uu : E3) :
    fderiv ℝ (rotDer gg) xx uu
      = fderiv ℝ (fderiv ℝ gg) xx (rotGen xx) uu + fderiv ℝ gg xx (rotGen uu) := by
  have h1 : HasFDerivAt (fderiv ℝ gg) (fderiv ℝ (fderiv ℝ gg) xx) xx :=
    (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) xx).hasFDerivAt
  have h2 : HasFDerivAt (rotDer gg) _ xx := h1.clm_apply (rotGen.hasFDerivAt (x := xx))
  rw [h2.fderiv, ← snd_symm hg xx uu (rotGen xx)]
  change fderiv ℝ gg xx (rotGen uu) + fderiv ℝ (fderiv ℝ gg) xx uu (rotGen xx) = _
  ring

private lemma axMeanField_curlZ {gg : E3 → ℝ} (hg : ContDiff ℝ ∞ gg) (xx : E3) :
    axMeanField (curlZ (rotDer gg)) xx = 0 := by
  let G0 : ℝ → ℝ := fun ss => fderiv ℝ gg (rotZ ss xx) (basisVec 0)
  let G1 : ℝ → ℝ := fun ss => fderiv ℝ gg (rotZ ss xx) (basisVec 1)
  have hG : ∀ (uu : E3) (tt : ℝ), HasDerivAt (fun ss => fderiv ℝ gg (rotZ ss xx) uu)
      (fderiv ℝ (fderiv ℝ gg) (rotZ tt xx) (rotGen (rotZ tt xx)) uu) tt := fun uu tt => by
    have h1 := hasFDerivAt_partial hg (rotZ tt xx) uu
    have h2 := h1.comp_hasDerivAt (f := fun ss => rotZ ss xx) tt (hasDerivAt_rotZ xx tt)
    exact h2
  let HH : ℝ → E3 := fun ss => (Real.cos ss * G1 ss - Real.sin ss * G0 ss) • basisVec 0
    + (-(Real.sin ss * G1 ss) - Real.cos ss * G0 ss) • basisVec 1
  have hH : ∀ tt, HasDerivAt HH (rotZ (-tt) (curlZ (rotDer gg) (rotZ tt xx))) tt := by
    intro tt
    have h0 := hG (basisVec 0) tt
    have h1 := hG (basisVec 1) tt
    have h2 := (((Real.hasDerivAt_cos tt).fun_mul h1).fun_sub
      ((Real.hasDerivAt_sin tt).fun_mul h0)).smul_const (basisVec 0)
    have h3 := (((Real.hasDerivAt_sin tt).fun_mul h1).fun_neg.fun_sub
      ((Real.hasDerivAt_cos tt).fun_mul h0)).smul_const (basisVec 1)
    convert h2.fun_add h3 using 1
    rw [rotZ_eq, curlZ_0, curlZ_1, curlZ_2, fderiv_rotDer hg, fderiv_rotDer hg, rotGen_e0, rotGen_e1,
      Real.cos_neg, Real.sin_neg, map_neg]
    module
  have hc : Continuous fun tt => rotZ (-tt) (curlZ (rotDer gg) (rotZ tt xx)) := by
    have h1 : Continuous fun tt => curlZ (rotDer gg) (rotZ tt xx) :=
      (contDiff_curlZ (contDiff_rotDer hg)).continuous.comp
        (continuous_iff_continuousAt.2 fun tt => (hasDerivAt_rotZ xx tt).continuousAt)
    have h2 := fun ii => (continuous_co ii).comp h1
    have h3 : (fun tt => rotZ (-tt) (curlZ (rotDer gg) (rotZ tt xx))) = fun tt => _ :=
      funext fun tt => rotZ_eq _ _
    rw [h3]
    have hcos : Continuous fun tt : ℝ => Real.cos (-tt) := Real.continuous_cos.comp continuous_neg
    have hsin : Continuous fun tt : ℝ => Real.sin (-tt) := Real.continuous_sin.comp continuous_neg
    exact ((((hcos.mul (h2 0)).sub (hsin.mul (h2 1))).smul continuous_const).add
      (((hsin.mul (h2 0)).add (hcos.mul (h2 1))).smul continuous_const)).add
      ((h2 2).smul continuous_const)
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
    (fun tt _ => hH tt) (hc.intervalIntegrable _ _)
  have h5 : rotZ (2 * Real.pi) xx = rotZ 0 xx := by simp [rotZ]
  have h6 : HH (2 * Real.pi) = HH 0 := by
    simp only [HH, G0, G1, h5, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
  rw [axMeanField, h4, h6, sub_self, smul_zero]

/-- A function with compact support whose derivative along `e_x` vanishes is zero. -/
private lemma eq_zero_of_partial {ff : E3 → ℝ} (hf : ContDiff ℝ ∞ ff) (hs : HasCompactSupport ff)
    (h0 : ∀ xx, fderiv ℝ ff xx (basisVec 0) = 0) (xx : E3) : ff xx = 0 := by
  obtain ⟨RR, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : E3)
  have h1 : ∀ ss : ℝ, HasDerivAt (fun ss : ℝ => ff (xx + ss • basisVec 0)) 0 ss := fun ss => by
    have h2 : HasDerivAt (fun ss : ℝ => xx + ss • basisVec 0) (basisVec 0) ss := by
      simpa using ((hasDerivAt_id ss).smul_const (basisVec 0)).const_add xx
    have h3 := ((hf.differentiable (by simp)) (xx + ss • basisVec 0)).hasFDerivAt.comp_hasDerivAt ss h2
    rwa [h0] at h3
  have h2 := is_const_of_deriv_eq_zero (fun ss => (h1 ss).differentiableAt) (fun ss => (h1 ss).deriv)
    0 (|RR| + ‖xx‖ + 1)
  simp only [zero_smul, add_zero] at h2
  rw [h2]
  by_contra h3
  have h4 := hR (subset_tsupport ff h3)
  rw [mem_closedBall_zero_iff] at h4
  have h5 := norm_sub_norm_le ((|RR| + ‖xx‖ + 1) • basisVec 0) (-xx)
  rw [sub_neg_eq_add, add_comm _ xx, norm_smul, norm_basisVec, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at h5
  linarith [le_abs_self RR]

/-- A point off the axis. -/
private lemma exists_off_axis {Om : Set E3} (hO : IsOpen Om) (hne : Om.Nonempty) :
    ∃ pp ∈ Om, 0 < pp 0 ^ 2 + pp 1 ^ 2 := by
  obtain ⟨xx, hx⟩ := hne
  by_cases h : 0 < xx 0 ^ 2 + xx 1 ^ 2
  · exact ⟨xx, hx, h⟩
  have h0 : xx 0 = 0 := by nlinarith [sq_nonneg (xx 0), sq_nonneg (xx 1)]
  obtain ⟨ep, hep, hb⟩ := Metric.isOpen_iff.1 hO xx hx
  refine ⟨xx + (ep / 2) • basisVec 0, hb ?_, ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_basisVec, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  · have h1 : (xx + (ep / 2) • basisVec 0) 0 = ep / 2 := by simp [h0, basisVec_0_0]
    rw [h1]; positivity

private lemma exists_trial {Om : Set E3} (hO : IsOpen Om) (hne : Om.Nonempty) :
    ∃ BB : E3 → E3, ContDiff ℝ 1 BB ∧ HasCompactSupport BB ∧ tsupport BB ⊆ Om ∧
      (∀ xx, dive BB xx = 0) ∧ axMeanField BB = 0 ∧ 0 < ∫ xx, ‖BB xx‖ ^ 2 := by
  obtain ⟨pp, hp, hp0⟩ := exists_off_axis hO hne
  obtain ⟨ep, hep, hb⟩ := Metric.isOpen_iff.1 hO pp hp
  set sq := Real.sqrt (pp 0 ^ 2 + pp 1 ^ 2) with hsq
  have hs0 : 0 < sq := Real.sqrt_pos.2 hp0
  have hs2 : sq ^ 2 = pp 0 ^ 2 + pp 1 ^ 2 := Real.sq_sqrt hp0.le
  set rr := min (ep / 2) sq with hrr
  have hr0 : 0 < rr := lt_min (by positivity) hs0
  let gb : ContDiffBump pp := ⟨rr / 2, rr, by positivity, by linarith⟩
  have hg : ContDiff ℝ ∞ (gb : E3 → ℝ) := gb.contDiff
  have hgs : HasCompactSupport (gb : E3 → ℝ) := gb.hasCompactSupport
  have hgO : tsupport (gb : E3 → ℝ) ⊆ Om := by
    rw [gb.tsupport_eq]
    refine Subset.trans (fun yy hy => ?_) hb
    have h1 : dist yy pp ≤ rr := hy
    have h2 : rr ≤ ep / 2 := min_le_left _ _
    rw [Metric.mem_ball]
    linarith
  have hf := contDiff_rotDer hg
  have hB := contDiff_curlZ hf
  have hfs : HasCompactSupport (rotDer gb) := hgs.of_isClosed_subset (isClosed_tsupport _) (tsupport_rotDer _)
  have hBt : tsupport (curlZ (rotDer gb)) ⊆ tsupport (gb : E3 → ℝ) :=
    (tsupport_curlZ _).trans (tsupport_rotDer _)
  have hBs : HasCompactSupport (curlZ (rotDer gb)) := hgs.of_isClosed_subset (isClosed_tsupport _) hBt
  refine ⟨curlZ (rotDer gb), hB.of_le (by simp), hBs, hBt.trans hgO, dive_curlZ hf,
    funext fun xx => axMeanField_curlZ hg xx, ?_⟩
  obtain ⟨xx, hx⟩ : ∃ xx, curlZ (rotDer gb) xx ≠ 0 := by
    by_contra! h
    have h1 : ∀ xx, fderiv ℝ (rotDer gb) xx (basisVec 0) = 0 := fun xx => by
      have h2 := curlZ_1 (rotDer gb) xx
      rw [h xx] at h2
      simpa using h2.symm
    have h2 := eq_zero_of_partial hf hfs h1
    have h3 : ∀ ss, HasDerivAt (fun ss => gb (rotZ ss pp)) 0 ss := fun ss => by
      have h4 := hasDerivAt_along hg pp ss
      rwa [h2] at h4
    have h4 := is_const_of_deriv_eq_zero (fun ss => (h3 ss).differentiableAt) (fun ss => (h3 ss).deriv)
      0 Real.pi
    have h5 : rotZ 0 pp = pp := by apply ext_E3 <;> simp [rotZ]
    have h6 : gb (rotZ Real.pi pp) = 0 := by
      refine gb.zero_of_le_dist ?_
      change rr ≤ dist (rotZ Real.pi pp) pp
      refine (min_le_right _ _).trans ?_
      rw [dist_eq_norm]
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
      rw [norm_sq_E3, hs2]
      have e0 : (rotZ Real.pi pp - pp) 0 = -2 * pp 0 := by simp [rotZ]; ring
      have e1 : (rotZ Real.pi pp - pp) 1 = -2 * pp 1 := by simp [rotZ]; ring
      rw [e0, e1]
      nlinarith [sq_nonneg (pp 0), sq_nonneg (pp 1), sq_nonneg ((rotZ Real.pi pp - pp) 2)]
    have h7 : gb pp = 1 := gb.one_of_mem_closedBall (Metric.mem_closedBall_self gb.rIn_pos.le)
    simp only [h5, h6, h7] at h4
    exact one_ne_zero h4
  exact (hB.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hBs.comp_left (g := fun vv : E3 => ‖vv‖ ^ 2) (by simp)) (fun yy => by positivity)
    (x := xx) (by simpa using hx)

end Trial

/-- `λ₁^na(Ω) > 0` for bounded, open, nonempty `Ω`. -/
theorem decayEigenvalue_pos (hTa : TalentiInequality) {Om : Set E3} (hO : IsOpen Om)
    (hb : Bornology.IsBounded Om) (hne : Om.Nonempty) : 0 < decayEigenvalue Om := by
  obtain ⟨R0, hR0⟩ := hb.subset_closedBall (0 : E3)
  have hOR : ∀ xx ∈ Om, ‖xx‖ ≤ max R0 0 := fun xx hx =>
    (mem_closedBall_zero_iff.1 (hR0 hx)).trans (le_max_left _ _)
  have hR : 0 ≤ max R0 0 := le_max_right _ _
  have hc : 0 < (4 * (max R0 0 + 1) ^ 2)⁻¹ := by positivity
  refine hc.trans_le (le_csInf ?_ ?_)
  · obtain ⟨BB, h1, h2, h3, h4, h5, h6⟩ := exists_trial hO hne
    have hcs : HasCompactSupport (curl BB) :=
      HasCompactSupport.of_support_subset_isCompact h2 fun xx hx => by
        by_contra h
        exact hx (curl_eq_zero_of_notMem h)
    exact ⟨_, curl BB, BB,
      ((continuous_curl h1).memLp_of_hasCompactSupport hcs).restrict Om,
      isFieldOf_curl h1 h2 h3 h4, h1.continuous.memLp_of_hasCompactSupport h2,
      by rw [h5], h6, rfl⟩
  · rintro qq ⟨KK, bb, hK, hF, hbm, -, hpos, rfl⟩
    rw [le_div_iff₀ hpos, inv_mul_le_iff₀ (by positivity)]
    exact trial_bound hO.measurableSet hR hOR hF hK hbm

end DynamoLaws
