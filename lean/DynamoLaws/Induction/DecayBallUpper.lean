-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Basic
public import DynamoLaws.Gubbins.Radial
public import DynamoLaws.Induction.RadialTrial
public import DynamoLaws.Induction.FieldDecay

/-!
# The slowest non-axisymmetric decay mode of a ball
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal NNReal

/-! ### Vector algebra and the cut-off -/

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


private lemma clm_add_apply (f g : E3 →L[ℝ] ℝ) (x : E3) : (f + g) x = f x + g x := rfl
private lemma clm_sub_apply (f g : E3 →L[ℝ] ℝ) (x : E3) : (f - g) x = f x - g x := rfl
private lemma clm_neg_apply (f : E3 →L[ℝ] ℝ) (x : E3) : (-f) x = -f x := rfl
private lemma clm_zero_apply (x : E3) : (0 : E3 →L[ℝ] ℝ) x = 0 := rfl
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

/-! ### Locally Lipschitz functions -/

private lemma ll_comp {XX YY ZZ : Type*} [PseudoEMetricSpace XX] [NormedAddCommGroup YY] [NormedSpace ℝ YY]
    [NormedAddCommGroup ZZ] [NormedSpace ℝ ZZ] {mm : XX → YY} {ff : YY → ZZ} (hm : LocallyLipschitz mm)
    (hf : ∀ xx, ContDiffAt ℝ 1 ff (mm xx)) : LocallyLipschitz fun xx => ff (mm xx) := by
  intro xx
  obtain ⟨K1, t1, ht1, h1⟩ := (hf xx).exists_lipschitzOnWith
  obtain ⟨K2, t2, ht2, h2⟩ := hm xx
  refine ⟨K1 * K2, t2 ∩ mm ⁻¹' t1, inter_mem ht2 (hm.continuous.continuousAt.preimage_mem_nhds ht1), ?_⟩
  exact h1.comp (h2.mono inter_subset_left) fun yy hy => hy.2

private lemma ll_mul {XX : Type*} [PseudoEMetricSpace XX] {ff gg : XX → ℝ} (hf : LocallyLipschitz ff)
    (hg : LocallyLipschitz gg) : LocallyLipschitz fun xx => ff xx * gg xx :=
  ll_comp (mm := fun xx => (ff xx, gg xx)) (ff := fun pp : ℝ × ℝ => pp.1 * pp.2) (hf.prodMk hg)
    fun _ => (contDiff_fst.mul contDiff_snd).contDiffAt

private lemma ll_add {XX : Type*} [PseudoEMetricSpace XX] {ff gg : XX → ℝ} (hf : LocallyLipschitz ff)
    (hg : LocallyLipschitz gg) : LocallyLipschitz fun xx => ff xx + gg xx :=
  ll_comp (mm := fun xx => (ff xx, gg xx)) (ff := fun pp : ℝ × ℝ => pp.1 + pp.2) (hf.prodMk hg)
    fun _ => (contDiff_fst.add contDiff_snd).contDiffAt

private lemma ll_sub {XX : Type*} [PseudoEMetricSpace XX] {ff gg : XX → ℝ} (hf : LocallyLipschitz ff)
    (hg : LocallyLipschitz gg) : LocallyLipschitz fun xx => ff xx - gg xx :=
  ll_comp (mm := fun xx => (ff xx, gg xx)) (ff := fun pp : ℝ × ℝ => pp.1 - pp.2) (hf.prodMk hg)
    fun _ => (contDiff_fst.sub contDiff_snd).contDiffAt

private lemma ll_const (cc : ℝ) : LocallyLipschitz fun _ : E3 => cc := LocallyLipschitz.const cc

private lemma ll_co (ii : Fin 3) : LocallyLipschitz fun xx : E3 => xx ii :=
  (coordCLM ii).contDiff.locallyLipschitz

private lemma lipschitz_of_compactSupport {ff : E3 → ℝ} (hf : LocallyLipschitz ff)
    (hs : HasCompactSupport ff) : ∃ KK : ℝ≥0, LipschitzWith KK ff := by
  obtain ⟨TT, hT⟩ := hs.isBounded.subset_closedBall (0 : E3)
  have h0 : ∀ xx : E3, TT < ‖xx‖ → ff xx = 0 := fun xx hx => by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have := hT h
    rw [mem_closedBall_zero_iff] at this
    linarith
  obtain ⟨K1, h1⟩ := (hf.locallyLipschitzOn (s := Metric.closedBall (0 : E3) (TT + 1))).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall _ _)
  obtain ⟨M0, hM⟩ := hf.continuous.bounded_above_of_compact_support hs
  have hM0 : 0 ≤ M0 := (norm_nonneg _).trans (hM 0)
  have hfar : ∀ xx yy : E3, TT + 1 < ‖xx‖ → dist (ff xx) (ff yy) ≤ M0 * dist xx yy := by
    intro xx yy hx
    rw [h0 xx (by linarith), dist_zero_left]
    rcases lt_or_ge TT ‖yy‖ with h | h
    · rw [h0 yy h, norm_zero]; positivity
    · have h2 : 1 ≤ dist xx yy := by
        rw [dist_eq_norm]; linarith [norm_sub_norm_le xx yy]
      calc ‖ff yy‖ ≤ M0 * 1 := by simpa using hM yy
        _ ≤ _ := by gcongr
  refine ⟨K1 + ⟨M0, hM0⟩, LipschitzWith.of_dist_le_mul fun xx yy => ?_⟩
  have hd : 0 ≤ dist xx yy := dist_nonneg
  have hK : (0 : ℝ) ≤ K1 := K1.2
  have hc : ((K1 + ⟨M0, hM0⟩ : ℝ≥0) : ℝ) = K1 + M0 := rfl
  rw [hc, add_mul]
  rcases lt_or_ge (TT + 1) ‖xx‖ with hx | hx
  · linarith [hfar xx yy hx, mul_nonneg hK hd]
  rcases lt_or_ge (TT + 1) ‖yy‖ with hy | hy
  · have := hfar yy xx hy
    rw [dist_comm, dist_comm yy xx] at this
    linarith [mul_nonneg hK hd]
  · have := h1.dist_le_mul xx (by simpa using hx) yy (by simpa using hy)
    linarith [mul_nonneg hM0 hd]

private lemma integral_lineDeriv_zero {ff : E3 → ℝ} (hf : LocallyLipschitz ff) (hs : HasCompactSupport ff)
    (vv : E3) : Integrable (fun xx => lineDeriv ℝ ff xx vv) ∧ ∫ xx, lineDeriv ℝ ff xx vv = 0 := by
  obtain ⟨KK, hK⟩ := lipschitz_of_compactSupport hf hs
  have h0 : Function.support (fun xx => lineDeriv ℝ ff xx vv) ⊆ tsupport ff := by
    intro xx hx
    by_contra h
    apply hx
    have h1 : ff =ᶠ[𝓝 xx] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 h
    change lineDeriv ℝ ff xx vv = 0
    rw [h1.lineDeriv_eq]
    simp [lineDeriv]
  constructor
  · rw [← integrableOn_iff_integrable_of_support_subset h0]
    exact (hK.locallyIntegrable_lineDeriv (μ := volume) vv).integrableOn_isCompact hs
  · have h1 := (LipschitzWith.const (α := E3) (1 : ℝ)).integral_lineDeriv_mul_eq (μ := volume) hK hs (-vv)
    have h2 : ∀ xx : E3, lineDeriv ℝ (fun _ : E3 => (1 : ℝ)) xx (-vv) = 0 := fun xx => by simp [lineDeriv]
    simp only [h2, zero_mul, integral_zero, neg_neg, mul_one] at h1
    exact h1.symm

private lemma integral_dive {VV : E3 → E3} (hV : ∀ ii, LocallyLipschitz fun xx => VV xx ii)
    (hs : HasCompactSupport VV) : ∫ xx, dive VV xx = 0 := by
  have hsi : ∀ ii, HasCompactSupport fun xx => VV xx ii := fun ii =>
    hs.comp_left (g := fun yy : E3 => yy ii) rfl
  have h1 := fun ii => integral_lineDeriv_zero (hV ii) (hsi ii) (basisVec ii)
  have hd : ∀ᵐ xx : E3, ∀ ii, DifferentiableAt ℝ (fun yy => VV yy ii) xx := by
    rw [ae_all_iff]
    intro ii
    obtain ⟨KK, hK⟩ := lipschitz_of_compactSupport (hV ii) (hsi ii)
    exact hK.ae_differentiableAt
  have h2 : ∀ᵐ xx : E3, dive VV xx = lineDeriv ℝ (fun yy => VV yy 0) xx (basisVec 0)
      + lineDeriv ℝ (fun yy => VV yy 1) xx (basisVec 1) + lineDeriv ℝ (fun yy => VV yy 2) xx (basisVec 2) := by
    filter_upwards [hd] with xx hx
    rw [dive_of (fun ii => (hx ii).hasFDerivAt), (hx 0).lineDeriv_eq_fderiv, (hx 1).lineDeriv_eq_fderiv,
      (hx 2).lineDeriv_eq_fderiv]
  rw [integral_congr_ae h2, integral_add ((h1 0).1.fun_add (h1 1).1) (h1 2).1,
    integral_add (h1 0).1 (h1 1).1, (h1 0).2, (h1 1).2, (h1 2).2]
  simp

/-! ### The entire function `C` with `C(r²) = cos r` -/

private def cosCoeff (nn : ℕ) : ℝ := (-1) ^ nn / ((2 * nn).factorial : ℝ)

private def cosC : ℝ → ℝ := FormalMultilinearSeries.ofScalarsSum (E := ℝ) cosCoeff

private lemma cosC_sq (rr : ℝ) : cosC (rr ^ 2) = Real.cos rr := by
  rw [cosC, FormalMultilinearSeries.ofScalarsSum_eq_tsum, ← (Real.hasSum_cos rr).tsum_eq]
  refine tsum_congr fun nn => ?_
  rw [cosCoeff, smul_eq_mul, pow_mul]
  ring

private lemma contDiff_cosC {nn : WithTop ℕ∞} : ContDiff ℝ nn cosC := by
  have hrad : (FormalMultilinearSeries.ofScalars ℝ cosCoeff).radius = ⊤ := by
    apply FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto
    · refine Eventually.of_forall fun nn => ?_
      unfold cosCoeff; positivity
    · have h1 : ∀ nn : ℕ, ‖cosCoeff nn.succ‖ / ‖cosCoeff nn‖ = 1 / ((2 * (nn : ℝ) + 1) * (2 * nn + 2)) := by
        intro nn
        have h2 : ((2 * (nn + 1)).factorial : ℝ) = (2 * nn + 2) * ((2 * nn + 1) * (2 * nn).factorial) := by
          rw [show 2 * (nn + 1) = (2 * nn + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have h3 : ((2 * nn).factorial : ℝ) ≠ 0 := by positivity
        rw [cosCoeff, cosCoeff, norm_div, norm_div, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_pow,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Nat.succ_eq_add_one, h2]
        field_simp
      simp only [h1]
      have h4 : Tendsto (fun nn : ℕ => 1 / ((nn : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      refine squeeze_zero (fun nn => by positivity) (fun nn => ?_) h4
      have h5 : (0 : ℝ) ≤ nn := Nat.cast_nonneg nn
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
  have h1 := ((FormalMultilinearSeries.ofScalars ℝ cosCoeff).hasFPowerSeriesOnBall
    (by rw [hrad]; exact ENNReal.zero_lt_top)).analyticOnNhd
  rw [hrad] at h1
  apply AnalyticOnNhd.contDiff
  intro xx _
  exact h1 xx (by simp)

/-! ### The profile inside -/

private def in0 : ℝ → ℝ := fun zz => 4 * deriv (deriv cosC) zz
private def in1 : ℝ → ℝ := deriv in0
private def in2 : ℝ → ℝ := deriv in1

private lemma contDiff_deriv_top {ff : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) ff) : ContDiff ℝ (⊤ : ℕ∞) (deriv ff) :=
  (contDiff_infty_iff_deriv.1 hf).2

private lemma contDiff_in0 : ContDiff ℝ (⊤ : ℕ∞) in0 :=
  contDiff_const.mul (contDiff_deriv_top (contDiff_deriv_top contDiff_cosC))
private lemma contDiff_in1 : ContDiff ℝ (⊤ : ℕ∞) in1 := contDiff_deriv_top contDiff_in0

private lemma hasDerivAt_top {ff : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) ff) (zz : ℝ) :
    HasDerivAt ff (deriv ff zz) zz := (hf.differentiable (by simp) zz).hasDerivAt

private lemma hasDerivAt_top_sq {ff : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) ff) (rr : ℝ) :
    HasDerivAt (fun ss => ff (ss ^ 2)) (deriv ff (rr ^ 2) * (2 * rr)) rr := by
  have h1 : HasDerivAt (fun ss : ℝ => ss ^ 2) (2 * rr) rr := by simpa using hasDerivAt_pow 2 rr
  exact (hasDerivAt_top hf (rr ^ 2)).comp rr h1

private lemma in0_sq (rr : ℝ) : rr ^ 3 * in0 (rr ^ 2) = Real.sin rr - rr * Real.cos rr := by
  have h1 : ∀ ss : ℝ, deriv cosC (ss ^ 2) * (2 * ss) = -Real.sin ss := fun ss => by
    have h2 := hasDerivAt_top_sq contDiff_cosC ss
    simp only [cosC_sq] at h2
    exact h2.unique (Real.hasDerivAt_cos ss)
  have h3 := (hasDerivAt_top_sq (contDiff_deriv_top contDiff_cosC) rr).fun_mul ((hasDerivAt_id' rr).const_mul 2)
  simp only [h1] at h3
  have h4 := h3.unique (Real.hasDerivAt_sin rr).fun_neg
  have h5 := h1 rr
  rw [in0]
  linear_combination rr * h4 - h5

private lemma in1_sq (rr : ℝ) :
    3 * rr ^ 2 * in0 (rr ^ 2) + 2 * rr ^ 4 * in1 (rr ^ 2) = rr * Real.sin rr := by
  have h1 := (hasDerivAt_pow 3 rr).fun_mul (hasDerivAt_top_sq contDiff_in0 rr)
  simp only [in0_sq] at h1
  have h2 := (Real.hasDerivAt_sin rr).fun_sub ((hasDerivAt_id' rr).fun_mul (Real.hasDerivAt_cos rr))
  have h3 := h1.unique h2
  rw [in1]
  push_cast at h3
  linear_combination h3

private lemma in2_sq (rr : ℝ) :
    6 * rr * in0 (rr ^ 2) + 14 * rr ^ 3 * in1 (rr ^ 2) + 4 * rr ^ 5 * in2 (rr ^ 2)
      = Real.sin rr + rr * Real.cos rr := by
  have h1 := (((hasDerivAt_pow 2 rr).const_mul 3).fun_mul (hasDerivAt_top_sq contDiff_in0 rr)).fun_add
    (((hasDerivAt_pow 4 rr).const_mul 2).fun_mul (hasDerivAt_top_sq contDiff_in1 rr))
  simp only [in1_sq] at h1
  have h2 := (hasDerivAt_id' rr).fun_mul (Real.hasDerivAt_sin rr)
  have h3 := h1.unique h2
  rw [in2]
  rw [← in1] at h3
  push_cast at h3
  linear_combination h3

private lemma in_ode {zz : ℝ} (hz : 0 < zz) : 4 * zz * in2 zz + 10 * in1 zz = -in0 zz := by
  obtain ⟨rr, hr, rfl⟩ : ∃ rr : ℝ, 0 < rr ∧ rr ^ 2 = zz := ⟨√zz, Real.sqrt_pos.2 hz, Real.sq_sqrt hz.le⟩
  have h0 := in0_sq rr
  have h1 := in1_sq rr
  have h2 := in2_sq rr
  have h3 : rr ^ 4 * (4 * rr ^ 2 * in2 (rr ^ 2) + 10 * in1 (rr ^ 2) + in0 (rr ^ 2)) = 0 := by
    linear_combination rr * h2 + rr * h0 - 2 * h1
  have h4 := (mul_eq_zero.1 h3).resolve_left (by positivity)
  linarith

/-! ### The profile outside -/

private def ou0 (zz : ℝ) : ℝ := Real.pi * zz ^ (-3 / 2 : ℝ)
private def ou1 (zz : ℝ) : ℝ := -(3 / 2) * Real.pi * zz ^ (-5 / 2 : ℝ)
private def ou2 (zz : ℝ) : ℝ := 15 / 4 * Real.pi * zz ^ (-7 / 2 : ℝ)

private lemma hasDerivAt_ou0 {zz : ℝ} (hz : 0 < zz) : HasDerivAt ou0 (ou1 zz) zz := by
  have h1 := (Real.hasDerivAt_rpow_const (x := zz) (p := (-3 / 2 : ℝ)) (Or.inl hz.ne')).const_mul Real.pi
  have h2 : ou1 zz = Real.pi * (-3 / 2 * zz ^ (-3 / 2 - 1 : ℝ)) := by
    rw [ou1, show (-3 / 2 - 1 : ℝ) = -5 / 2 by norm_num]; ring
  rw [h2]; exact h1

private lemma hasDerivAt_ou1 {zz : ℝ} (hz : 0 < zz) : HasDerivAt ou1 (ou2 zz) zz := by
  have h1 := (Real.hasDerivAt_rpow_const (x := zz) (p := (-5 / 2 : ℝ)) (Or.inl hz.ne')).const_mul
    (-(3 / 2) * Real.pi)
  have h2 : ou2 zz = -(3 / 2) * Real.pi * (-5 / 2 * zz ^ (-5 / 2 - 1 : ℝ)) := by
    rw [ou2, show (-5 / 2 - 1 : ℝ) = -7 / 2 by norm_num]; ring
  rw [h2]; exact h1

private lemma ou_ode {zz : ℝ} (hz : 0 < zz) : 4 * zz * ou2 zz + 10 * ou1 zz = 0 := by
  have h1 : zz * zz ^ (-7 / 2 : ℝ) = zz ^ (-5 / 2 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one zz]
    rw [← Real.rpow_add hz]; norm_num
  rw [ou1, ou2, ← h1]; ring

private lemma contDiffAt_ou0 {zz : ℝ} (hz : 0 < zz) : ContDiffAt ℝ 1 ou0 zz :=
  contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hz.ne')
private lemma contDiffAt_ou1 {zz : ℝ} (hz : 0 < zz) : ContDiffAt ℝ 1 ou1 zz :=
  contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hz.ne')

private lemma ou0_sq {rr : ℝ} (hr : 0 < rr) : ou0 (rr ^ 2) = Real.pi / rr ^ 3 := by
  have h1 : (rr ^ 2) ^ (-3 / 2 : ℝ) = (rr ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast rr 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast rr 3, ← Real.rpow_neg hr.le]
    norm_num
  rw [ou0, h1]; ring

private lemma ou1_sq {rr : ℝ} (hr : 0 < rr) : ou1 (rr ^ 2) = -(3 / 2) * Real.pi / rr ^ 5 := by
  have h1 : (rr ^ 2) ^ (-5 / 2 : ℝ) = (rr ^ 5)⁻¹ := by
    rw [← Real.rpow_natCast rr 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast rr 5, ← Real.rpow_neg hr.le]
    norm_num
  rw [ou1, h1]; ring

private lemma match0 : in0 (Real.pi ^ 2) = ou0 (Real.pi ^ 2) := by
  have hp := Real.pi_pos
  have h1 := in0_sq Real.pi
  rw [Real.sin_pi, Real.cos_pi] at h1
  rw [ou0_sq hp, eq_div_iff (by positivity)]
  linarith

private lemma match1 : in1 (Real.pi ^ 2) = ou1 (Real.pi ^ 2) := by
  have hp := Real.pi_pos
  have h1 := in1_sq Real.pi
  rw [Real.sin_pi, match0, ou0_sq hp] at h1
  rw [ou1_sq hp, eq_div_iff (by positivity)]
  have h2 : 3 * Real.pi ^ 2 * (Real.pi / Real.pi ^ 3) = 3 := by field_simp
  linear_combination Real.pi / 2 * h1 - Real.pi / 2 * h2

/-! ### The profile -/

private def pr0 (zz : ℝ) : ℝ := if zz ≤ Real.pi ^ 2 then in0 zz else ou0 zz
private def pr1 (zz : ℝ) : ℝ := if zz ≤ Real.pi ^ 2 then in1 zz else ou1 zz

private lemma pr0_eq (zz : ℝ) :
    pr0 zz = in0 (min zz (Real.pi ^ 2)) + ou0 (max zz (Real.pi ^ 2)) - ou0 (Real.pi ^ 2) := by
  rw [pr0]
  split_ifs with h
  · rw [min_eq_left h, max_eq_right h]; ring
  · rw [min_eq_right (not_le.1 h).le, max_eq_left (not_le.1 h).le, match0]; ring

private lemma pr1_eq (zz : ℝ) :
    pr1 zz = in1 (min zz (Real.pi ^ 2)) + ou1 (max zz (Real.pi ^ 2)) - ou1 (Real.pi ^ 2) := by
  rw [pr1]
  split_ifs with h
  · rw [min_eq_left h, max_eq_right h]; ring
  · rw [min_eq_right (not_le.1 h).le, max_eq_left (not_le.1 h).le, match1]; ring

private lemma ll_pr0 {zf : E3 → ℝ} (hz : LocallyLipschitz zf) : LocallyLipschitz fun xx => pr0 (zf xx) := by
  simp only [pr0_eq]
  have hp := Real.pi_pos
  exact ll_sub (ll_add (ll_comp (hz.min_const _) fun _ => (contDiff_in0.of_le (by simp)).contDiffAt)
    (ll_comp (hz.max_const _) fun _ => contDiffAt_ou0 (lt_max_of_lt_right (by positivity)))) (ll_const _)

private lemma ll_pr1 {zf : E3 → ℝ} (hz : LocallyLipschitz zf) : LocallyLipschitz fun xx => pr1 (zf xx) := by
  simp only [pr1_eq]
  have hp := Real.pi_pos
  exact ll_sub (ll_add (ll_comp (hz.min_const _) fun _ => (contDiff_in1.of_le (by simp)).contDiffAt)
    (ll_comp (hz.max_const _) fun _ => contDiffAt_ou1 (lt_max_of_lt_right (by positivity)))) (ll_const _)

private lemma pr_deriv {zz : ℝ} (h0 : 0 < zz) (h1 : zz ≠ Real.pi ^ 2) :
    ∃ h2 : ℝ, HasDerivAt pr0 (pr1 zz) zz ∧ HasDerivAt pr1 h2 zz ∧
      4 * zz * h2 + 10 * pr1 zz = -(if zz < Real.pi ^ 2 then pr0 zz else 0) := by
  rcases lt_or_gt_of_ne h1 with h | h
  · have e0 : pr0 =ᶠ[𝓝 zz] in0 := by
      filter_upwards [isOpen_Iio.mem_nhds h] with yy hy
      exact ite_eq_left (le_of_lt hy)
    have e1 : pr1 =ᶠ[𝓝 zz] in1 := by
      filter_upwards [isOpen_Iio.mem_nhds h] with yy hy
      exact ite_eq_left (le_of_lt hy)
    refine ⟨in2 zz, ?_, ?_, ?_⟩
    · rw [e1.eq_of_nhds]; exact (hasDerivAt_top contDiff_in0 zz).congr_of_eventuallyEq e0
    · exact (hasDerivAt_top contDiff_in1 zz).congr_of_eventuallyEq e1
    · rw [ite_eq_left h, e1.eq_of_nhds, e0.eq_of_nhds]; exact in_ode h0
  · have e0 : pr0 =ᶠ[𝓝 zz] ou0 := by
      filter_upwards [isOpen_Ioi.mem_nhds h] with yy hy
      exact ite_eq_right (not_le.2 hy)
    have e1 : pr1 =ᶠ[𝓝 zz] ou1 := by
      filter_upwards [isOpen_Ioi.mem_nhds h] with yy hy
      exact ite_eq_right (not_le.2 hy)
    refine ⟨ou2 zz, ?_, ?_, ?_⟩
    · rw [e1.eq_of_nhds]; exact (hasDerivAt_ou0 h0).congr_of_eventuallyEq e0
    · exact (hasDerivAt_ou1 h0).congr_of_eventuallyEq e1
    · rw [ite_eq_right (not_lt.2 h.le), e1.eq_of_nhds, neg_zero]; exact ou_ode h0

/-! ### The vector potential and the field -/

private def zq (kk : ℝ) (xx : E3) : ℝ := kk ^ 2 * (xx 0 * xx 0 + xx 1 * xx 1 + xx 2 * xx 2)

private lemma zq_eq (kk : ℝ) (xx : E3) : zq kk xx = (kk * ‖xx‖) ^ 2 := by
  rw [zq, mul_pow, norm_sq_E3]; ring

/-- The vector potential `g(|x|) e₀ × x`. -/
private def potA (kk : ℝ) (xx : E3) : E3 :=
  !₂[0, -(pr0 (zq kk xx) * xx 2), pr0 (zq kk xx) * xx 1]

/-- The field, the curl of the vector potential. -/
private def magB (kk : ℝ) (xx : E3) : E3 :=
  !₂[2 * pr0 (zq kk xx) + 2 * zq kk xx * pr1 (zq kk xx) - 2 * kk ^ 2 * pr1 (zq kk xx) * xx 0 * xx 0,
    -(2 * kk ^ 2 * pr1 (zq kk xx) * xx 0 * xx 1), -(2 * kk ^ 2 * pr1 (zq kk xx) * xx 0 * xx 2)]

private lemma curl_of {VV : E3 → E3} {LL : Fin 3 → E3 →L[ℝ] ℝ} {xx : E3}
    (h : ∀ ii, HasFDerivAt (fun yy => VV yy ii) (LL ii) xx) :
    curl VV xx 0 = LL 2 (basisVec 1) - LL 1 (basisVec 2) ∧
    curl VV xx 1 = LL 0 (basisVec 2) - LL 2 (basisVec 0) ∧
    curl VV xx 2 = LL 1 (basisVec 0) - LL 0 (basisVec 1) := by
  have hd : DifferentiableAt ℝ VV xx :=
    differentiableAt_euclidean.2 fun ii => (h ii).differentiableAt
  have h1 : ∀ ii vv, fderiv ℝ VV xx vv ii = LL ii vv := fun ii vv => by
    rw [← (hasFDerivAt_co hd ii).unique (h ii)]; rfl
  simp only [curl_0, curl_1, curl_2, h1, and_self]

private lemma exists_dz (kk : ℝ) (xx : E3) : ∃ dz : E3 →L[ℝ] ℝ, HasFDerivAt (zq kk) dz xx ∧
    ∀ vv, dz vv = 2 * kk ^ 2 * (xx 0 * vv 0 + xx 1 * vv 1 + xx 2 * vv 2) := by
  have h := fun ii => hasFDerivAt_id_co xx ii
  refine ⟨_, ((((h 0).fun_mul (h 0)).fun_add ((h 1).fun_mul (h 1))).fun_add
    ((h 2).fun_mul (h 2))).const_mul (kk ^ 2), fun vv => ?_⟩
  simp only [clm_add_apply, clm_smul_apply, coordCLM_apply]
  ring

private lemma field_derivs {kk : ℝ} {xx : E3} {h2 : ℝ}
    (hd0 : HasDerivAt pr0 (pr1 (zq kk xx)) (zq kk xx)) (hd1 : HasDerivAt pr1 h2 (zq kk xx)) :
    DifferentiableAt ℝ (potA kk) xx ∧ DifferentiableAt ℝ (magB kk) xx ∧ curl (potA kk) xx = magB kk xx ∧
    curl (magB kk) xx = -(kk ^ 2 * (4 * zq kk xx * h2 + 10 * pr1 (zq kk xx))) • (!₂[0, -xx 2, xx 1] : E3) ∧
    dive (magB kk) xx = 0 := by
  obtain ⟨dz, hz, hdz⟩ := exists_dz kk xx
  have h := fun ii => hasFDerivAt_id_co xx ii
  have hp0 : HasFDerivAt (fun yy => pr0 (zq kk yy)) (pr1 (zq kk xx) • dz) xx := hd0.comp_hasFDerivAt xx hz
  have hp1 : HasFDerivAt (fun yy => pr1 (zq kk yy)) (h2 • dz) xx := hd1.comp_hasFDerivAt xx hz
  have a0 : HasFDerivAt (fun yy => potA kk yy 0) (0 : E3 →L[ℝ] ℝ) xx := hasFDerivAt_const (0 : ℝ) xx
  have a1 := (hp0.fun_mul (h 2)).fun_neg
  have a2 := hp0.fun_mul (h 1)
  have b0 := ((hp0.const_mul 2).fun_add ((hz.const_mul 2).fun_mul hp1)).fun_sub
    (((hp1.const_mul (2 * kk ^ 2)).fun_mul (h 0)).fun_mul (h 0))
  have b1 := (((hp1.const_mul (2 * kk ^ 2)).fun_mul (h 0)).fun_mul (h 1)).fun_neg
  have b2 := (((hp1.const_mul (2 * kk ^ 2)).fun_mul (h 0)).fun_mul (h 2)).fun_neg
  have ha : ∀ ii, HasFDerivAt (fun yy => potA kk yy ii) ((![_, _, _] : Fin 3 → E3 →L[ℝ] ℝ) ii) xx :=
    fun ii => by fin_cases ii; exacts [a0, a1, a2]
  have hb : ∀ ii, HasFDerivAt (fun yy => magB kk yy ii) ((![_, _, _] : Fin 3 → E3 →L[ℝ] ℝ) ii) xx :=
    fun ii => by fin_cases ii; exacts [b0, b1, b2]
  have ca := curl_of ha
  have cb := curl_of hb
  have db := dive_of hb
  have hzz : zq kk xx = kk ^ 2 * (xx 0 * xx 0 + xx 1 * xx 1 + xx 2 * xx 2) := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, clm_sub_apply, clm_add_apply,
    clm_smul_apply, clm_neg_apply, clm_zero_apply, coordCLM_apply, hdz,
    basisVec_0_0, basisVec_0_1, basisVec_0_2, basisVec_1_0, basisVec_1_1, basisVec_1_2, basisVec_2_0,
    basisVec_2_1, basisVec_2_2] at ca cb db
  obtain ⟨ca0, ca1, ca2⟩ := ca
  obtain ⟨cb0, cb1, cb2⟩ := cb
  refine ⟨differentiableAt_euclidean.2 fun ii => (ha ii).differentiableAt,
    differentiableAt_euclidean.2 fun ii => (hb ii).differentiableAt, ?_, ?_, ?_⟩
  · apply ext_E3
    · rw [ca0]
      change _ = 2 * pr0 (zq kk xx) + 2 * zq kk xx * pr1 (zq kk xx) - 2 * kk ^ 2 * pr1 (zq kk xx) * xx 0 * xx 0
      linear_combination (-(2 * pr1 (zq kk xx))) * hzz
    · rw [ca1]; change _ = -(2 * kk ^ 2 * pr1 (zq kk xx) * xx 0 * xx 1); ring
    · rw [ca2]; change _ = -(2 * kk ^ 2 * pr1 (zq kk xx) * xx 0 * xx 2); ring
  · apply ext_E3
    · rw [cb0]; change _ = -(kk ^ 2 * (4 * zq kk xx * h2 + 10 * pr1 (zq kk xx))) * 0; ring
    · rw [cb1]; change _ = -(kk ^ 2 * (4 * zq kk xx * h2 + 10 * pr1 (zq kk xx))) * -xx 2; ring
    · rw [cb2]; change _ = -(kk ^ 2 * (4 * zq kk xx * h2 + 10 * pr1 (zq kk xx))) * xx 1; ring
  · rw [db]
    linear_combination (4 * kk ^ 2 * xx 0 * h2) * hzz

private lemma ll_zq (kk : ℝ) : LocallyLipschitz (zq kk) :=
  ll_mul (ll_const _) (ll_add (ll_add (ll_mul (ll_co 0) (ll_co 0)) (ll_mul (ll_co 1) (ll_co 1)))
    (ll_mul (ll_co 2) (ll_co 2)))

private lemma ll_neg {ff : E3 → ℝ} (hf : LocallyLipschitz ff) : LocallyLipschitz fun xx => -ff xx := by
  simpa using ll_sub (ll_const 0) hf

private lemma ll_potA (kk : ℝ) (ii : Fin 3) : LocallyLipschitz fun xx => potA kk xx ii := by
  have h0 := ll_pr0 (ll_zq kk)
  fin_cases ii
  · exact ll_const 0
  · exact ll_neg (ll_mul h0 (ll_co 2))
  · exact ll_mul h0 (ll_co 1)

private lemma ll_magB (kk : ℝ) (ii : Fin 3) : LocallyLipschitz fun xx => magB kk xx ii := by
  have h0 := ll_pr0 (ll_zq kk)
  have h1 := ll_pr1 (ll_zq kk)
  have h2 := ll_mul (ll_mul (ll_const (2 * kk ^ 2)) h1) (ll_co 0)
  fin_cases ii
  · exact ll_sub (ll_add (ll_mul (ll_const 2) h0) (ll_mul (ll_mul (ll_const 2) (ll_zq kk)) h1))
      (ll_mul h2 (ll_co 0))
  · exact ll_neg (ll_mul h2 (ll_co 1))
  · exact ll_neg (ll_mul h2 (ll_co 2))

private lemma continuous_of_ll {VV : E3 → E3} (hV : ∀ ii, LocallyLipschitz fun xx => VV xx ii) :
    Continuous VV := by
  have heq : VV = fun xx => VV xx 0 • basisVec 0 + VV xx 1 • basisVec 1 + VV xx 2 • basisVec 2 := by
    funext xx
    rw [← vec_eq_sum_basis]
    exact ext_E3 rfl rfl rfl
  rw [heq]
  exact (((hV 0).continuous.smul continuous_const).add ((hV 1).continuous.smul continuous_const)).add
    ((hV 2).continuous.smul continuous_const)

private lemma continuous_potA (kk : ℝ) : Continuous (potA kk) := continuous_of_ll (ll_potA kk)
private lemma continuous_magB (kk : ℝ) : Continuous (magB kk) := continuous_of_ll (ll_magB kk)

private lemma ll_cross {PP QQ : E3 → E3} (hP : ∀ ii, LocallyLipschitz fun xx => PP xx ii)
    (hQ : ∀ ii, LocallyLipschitz fun xx => QQ xx ii) (ii : Fin 3) :
    LocallyLipschitz fun xx => cross (PP xx) (QQ xx) ii := by
  fin_cases ii
  · exact ll_sub (ll_mul (hP 1) (hQ 2)) (ll_mul (hP 2) (hQ 1))
  · exact ll_sub (ll_mul (hP 2) (hQ 0)) (ll_mul (hP 0) (hQ 2))
  · exact ll_sub (ll_mul (hP 0) (hQ 1)) (ll_mul (hP 1) (hQ 0))

/-- The current. -/
private def curK (kk : ℝ) (xx : E3) : E3 := kk ^ 2 • potA kk xx

private lemma ae_facts {RR : ℝ} (hR : 0 < RR) : ∀ᵐ xx : E3,
    DifferentiableAt ℝ (potA (Real.pi / RR)) xx ∧ DifferentiableAt ℝ (magB (Real.pi / RR)) xx ∧
    curl (potA (Real.pi / RR)) xx = magB (Real.pi / RR) xx ∧
    curl (magB (Real.pi / RR)) xx = (Metric.ball (0 : E3) RR).indicator (curK (Real.pi / RR)) xx ∧
    dive (magB (Real.pi / RR)) xx = 0 := by
  have hp := Real.pi_pos
  have h1 : ∀ᵐ xx : E3, xx ∉ Metric.sphere (0 : E3) RR := by
    rw [ae_iff]; simp only [not_not]; exact Measure.addHaar_sphere (volume : Measure E3) 0 RR
  have h2 : ∀ᵐ xx : E3, xx ∉ ({0} : Set E3) := by
    rw [ae_iff]; simp
  filter_upwards [h1, h2] with xx hx1 hx2
  set kk := Real.pi / RR with hkk
  have hk : 0 < kk := by positivity
  have hx : 0 < ‖xx‖ := norm_pos_iff.2 (by simpa using hx2)
  have hkR : kk * RR = Real.pi := by rw [hkk]; field_simp
  have hx3 : ‖xx‖ ≠ RR := by simpa using hx1
  have hlt : zq kk xx < Real.pi ^ 2 ↔ ‖xx‖ < RR := by
    rw [zq_eq, ← hkR, pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero,
      mul_lt_mul_iff_right₀ hk]
  have hne : zq kk xx ≠ Real.pi ^ 2 := by
    rw [zq_eq, ← hkR]
    intro h
    exact hx3 (mul_left_cancel₀ hk.ne' ((pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h))
  obtain ⟨h2, hd0, hd1, hode⟩ := pr_deriv (zz := zq kk xx) (by rw [zq_eq]; positivity) hne
  obtain ⟨r1, r2, r3, r4, r5⟩ := field_derivs hd0 hd1
  refine ⟨r1, r2, r3, ?_, r5⟩
  rw [r4, hode]
  by_cases h : ‖xx‖ < RR
  · rw [indicator_of_mem (by simpa using h), ite_eq_left (hlt.2 h), curK]
    apply ext_E3
    · change -(kk ^ 2 * -pr0 (zq kk xx)) * 0 = kk ^ 2 * 0; ring
    · change -(kk ^ 2 * -pr0 (zq kk xx)) * -xx 2 = kk ^ 2 * -(pr0 (zq kk xx) * xx 2); ring
    · change -(kk ^ 2 * -pr0 (zq kk xx)) * xx 1 = kk ^ 2 * (pr0 (zq kk xx) * xx 1); ring
  · rw [indicator_of_notMem (by simpa using h), ite_eq_right (fun h3 => h (hlt.1 h3))]
    simp

/-! ### The field of the current -/

private lemma integrable_ind {RR : ℝ} {ff : E3 → ℝ} (hf : Continuous ff) :
    Integrable ((Metric.ball (0 : E3) RR).indicator ff) := by
  rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) RR)).mono_set
    Metric.ball_subset_closedBall

private lemma ind_inner {RR : ℝ} (KK PP : E3 → E3) (xx : E3) :
    ⟪(Metric.ball (0 : E3) RR).indicator KK xx, PP xx⟫
      = (Metric.ball (0 : E3) RR).indicator (fun yy => ⟪KK yy, PP yy⟫) xx := by
  by_cases h : xx ∈ Metric.ball (0 : E3) RR
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, inner_zero_left]

private lemma continuous_curK (kk : ℝ) : Continuous (curK kk) := by
  have h1 : Continuous fun xx => kk ^ 2 • potA kk xx := (continuous_potA kk).fun_const_smul (kk ^ 2)
  exact h1

private lemma isFieldOf_magB {RR : ℝ} (hR : 0 < RR) :
    IsFieldOf 1 (Metric.ball 0 RR) (curK (Real.pi / RR)) (magB (Real.pi / RR)) where
  locallyIntegrable := (continuous_magB _).locallyIntegrable
  ampere := fun Ph hP hPs => by
    have i1 : Integrable fun xx => ⟪magB (Real.pi / RR) xx, curl Ph xx⟫ := by
      refine ((continuous_magB _).inner (continuous_curl hP)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hPs fun xx hx => ?_)
      by_contra h
      apply hx
      have h1 : curl Ph xx = 0 := by
        have h2 : fderiv ℝ Ph xx = 0 := by
          by_contra h3
          exact h (support_fderiv_subset ℝ h3)
        apply ext_E3 <;> simp [curl_0, curl_1, curl_2, h2]
      simp [h1]
    have i2 := integrable_ind (RR := RR) ((continuous_curK (Real.pi / RR)).inner hP.continuous)
    have hPl : ∀ ii, LocallyLipschitz fun xx => Ph xx ii := fun ii =>
      (contDiff_euclidean.1 hP ii).locallyLipschitz
    have hcc : HasCompactSupport fun yy => cross (Ph yy) (magB (Real.pi / RR) yy) :=
      hPs.mono fun xx hx => by
        contrapose! hx
        have h0 : Ph xx = 0 := by simpa using hx
        simp [h0, cross_zero_left]
    have h1 := integral_dive (ll_cross hPl (ll_magB (Real.pi / RR))) hcc
    have h2 : ∀ᵐ xx : E3, dive (fun yy => cross (Ph yy) (magB (Real.pi / RR) yy)) xx
        = ⟪magB (Real.pi / RR) xx, curl Ph xx⟫
          - (Metric.ball (0 : E3) RR).indicator (fun yy => ⟪curK (Real.pi / RR) yy, Ph yy⟫) xx := by
      filter_upwards [ae_facts hR] with xx hx
      rw [dive_cross (hP.differentiable one_ne_zero _) hx.2.1, hx.2.2.2.1, ind_inner]
    rw [integral_congr_ae h2, integral_sub i1 i2, integral_indicator Metric.isOpen_ball.measurableSet,
      sub_eq_zero] at h1
    rw [h1, one_mul]
  gauss := fun ph hp hps => by
    have h1 := integral_dive (VV := fun yy => ph yy • magB (Real.pi / RR) yy)
      (fun ii => ll_mul hp.locallyLipschitz (ll_magB (Real.pi / RR) ii))
      (hps.smul_right (f' := magB (Real.pi / RR)))
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [ae_facts hR] with xx hx
    rw [dive_smul (hp.differentiable one_ne_zero xx) hx.2.1, hx.2.2.2.2]; ring

/-! ### Decay and the energy identity -/

private lemma magB_eq (kk : ℝ) (xx : E3) : magB kk xx =
    (2 * pr0 (zq kk xx) + 2 * zq kk xx * pr1 (zq kk xx)) • basisVec 0
      - (2 * kk ^ 2 * pr1 (zq kk xx) * xx 0) • xx := by
  apply ext_E3
  · change _ = _ * basisVec 0 0 - _ * xx 0
    rw [basisVec_0_0, mul_one]; rfl
  · change _ = _ * basisVec 0 1 - _ * xx 1
    rw [basisVec_0_1, mul_zero, zero_sub]; rfl
  · change _ = _ * basisVec 0 2 - _ * xx 2
    rw [basisVec_0_2, mul_zero, zero_sub]; rfl

private lemma abs_coord_le (xx : E3) (ii : Fin 3) : ‖xx ii‖ ≤ ‖xx‖ := PiLp.norm_apply_le xx ii

private lemma pr_far {kk rr : ℝ} (h : Real.pi ≤ kk * rr) :
    pr0 ((kk * rr) ^ 2) = Real.pi / (kk * rr) ^ 3 ∧ pr1 ((kk * rr) ^ 2) = -(3 / 2) * Real.pi / (kk * rr) ^ 5 := by
  have hp := Real.pi_pos
  have h0 : 0 < kk * rr := hp.trans_le h
  rw [pr0, pr1, ← ou0_sq h0, ← ou1_sq h0]
  rcases h.eq_or_lt with h1 | h1
  · rw [← h1, ite_eq_left le_rfl, ite_eq_left le_rfl]; exact ⟨match0, match1⟩
  · have h2 : ¬ (kk * rr) ^ 2 ≤ Real.pi ^ 2 := not_le.2 (pow_lt_pow_left₀ h1 hp.le two_ne_zero)
    rw [ite_eq_right h2, ite_eq_right h2]; exact ⟨rfl, rfl⟩

private lemma magB_far {kk : ℝ} (hk : 0 < kk) {xx : E3} (h : Real.pi ≤ kk * ‖xx‖) :
    ‖magB kk xx‖ ≤ 4 * Real.pi / kk ^ 3 / ‖xx‖ ^ 3 := by
  have hp := Real.pi_pos
  have h0 : 0 < kk * ‖xx‖ := hp.trans_le h
  have hx : 0 < ‖xx‖ := pos_of_mul_pos_right h0 hk.le
  obtain ⟨e0, e1⟩ := pr_far h
  have h1 : 2 * pr0 (zq kk xx) + 2 * zq kk xx * pr1 (zq kk xx) = -(Real.pi / (kk * ‖xx‖) ^ 3) := by
    rw [zq_eq, e0, e1]; field_simp; ring
  have h2 : ‖magB kk xx‖ ≤ Real.pi / (kk * ‖xx‖) ^ 3 + 3 * Real.pi / (kk * ‖xx‖) ^ 5 * kk ^ 2 * ‖xx‖ * ‖xx‖ := by
    rw [magB_eq, h1]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_basisVec, mul_one, norm_neg, Real.norm_of_nonneg (by positivity)]
    · rw [norm_smul, zq_eq, e1, norm_mul]
      have h3 : ‖2 * kk ^ 2 * (-(3 / 2) * Real.pi / (kk * ‖xx‖) ^ 5)‖ = 3 * Real.pi / (kk * ‖xx‖) ^ 5 * kk ^ 2 := by
        rw [show 2 * kk ^ 2 * (-(3 / 2) * Real.pi / (kk * ‖xx‖) ^ 5)
          = -(3 * Real.pi / (kk * ‖xx‖) ^ 5 * kk ^ 2) by ring, norm_neg, Real.norm_of_nonneg (by positivity)]
      rw [h3]
      gcongr
      exact abs_coord_le xx 0
  refine h2.trans (le_of_eq ?_)
  field_simp; ring

private lemma magB_decay {RR : ℝ} (hR : 0 < RR) : ∃ CC : ℝ, 0 ≤ CC ∧
    ∀ xx, ‖magB (Real.pi / RR) xx‖ ≤ CC * (1 + ‖xx‖) ^ (-3 : ℝ) := by
  have hp := Real.pi_pos
  obtain ⟨CC, h0, h1⟩ := exists_decay_bound (continuous_magB (Real.pi / RR))
    ⟨_, RR, hR, fun xx hx => magB_far (by positivity) (by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR]; gcongr)⟩
  exact ⟨CC, h0, fun xx => (h1 xx).1⟩

private lemma potA_bound {RR : ℝ} (hR : 0 < RR) : ∃ CC : ℝ, 0 ≤ CC ∧
    ∀ xx, ‖potA (Real.pi / RR) xx‖ ≤ CC := by
  have hp := Real.pi_pos
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall (0 : E3) RR).exists_bound_of_continuousOn
    (continuous_potA (Real.pi / RR)).continuousOn
  have hC0 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0 (by simp [hR.le]))
  set kk := Real.pi / RR with hkk
  have hk : 0 < kk := by positivity
  refine ⟨C1 + 1 / kk, by positivity, fun xx => ?_⟩
  rcases le_or_gt ‖xx‖ RR with h | h
  · have := hC1 xx (by simpa using h)
    have h2 : 0 ≤ 1 / kk := by positivity
    linarith
  · have hx : 0 < ‖xx‖ := hR.trans h
    have h1 : Real.pi ≤ kk * ‖xx‖ := by
      rw [hkk, div_mul_eq_mul_div, le_div_iff₀ hR]; gcongr
    have h3 : ‖potA kk xx‖ ≤ Real.pi / (kk * ‖xx‖) ^ 3 * ‖xx‖ := by
      have h4 : ‖potA kk xx‖ ^ 2 ≤ (Real.pi / (kk * ‖xx‖) ^ 3 * ‖xx‖) ^ 2 := by
        have h5 : ‖potA kk xx‖ ^ 2 = pr0 (zq kk xx) ^ 2 * (xx 1 ^ 2 + xx 2 ^ 2) := by
          rw [norm_sq_E3]
          change (0 : ℝ) ^ 2 + (-(pr0 (zq kk xx) * xx 2)) ^ 2 + (pr0 (zq kk xx) * xx 1) ^ 2 = _
          ring
        have h6 : xx 1 ^ 2 + xx 2 ^ 2 ≤ ‖xx‖ ^ 2 := by
          rw [norm_sq_E3 xx]; nlinarith [sq_nonneg (xx 0)]
        rw [h5, zq_eq, (pr_far h1).1, mul_pow (Real.pi / (kk * ‖xx‖) ^ 3) ‖xx‖ 2]
        gcongr
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4
    have h6 : Real.pi / (kk * ‖xx‖) ^ 3 * ‖xx‖ ≤ 1 / kk := by
      have h7 : 1 ≤ kk * ‖xx‖ := by linarith [Real.pi_gt_three]
      have h8 : Real.pi / (kk * ‖xx‖) ^ 3 * ‖xx‖ = Real.pi / (kk * ‖xx‖) * (1 / (kk * ‖xx‖)) * (1 / kk) := by
        field_simp
      rw [h8]
      have h9 : Real.pi / (kk * ‖xx‖) ≤ 1 := (div_le_one (by positivity)).2 h1
      have h10 : 1 / (kk * ‖xx‖) ≤ 1 := (div_le_one (by positivity)).2 h7
      have h11 : Real.pi / (kk * ‖xx‖) * (1 / (kk * ‖xx‖)) ≤ 1 * 1 := by gcongr
      calc _ ≤ 1 * 1 * (1 / kk) := by gcongr
        _ = 1 / kk := by ring
    linarith

private lemma memLp_magB {RR : ℝ} (hR : 0 < RR) : MemLp (magB (Real.pi / RR)) 2 volume := by
  obtain ⟨CC, h0, h1⟩ := magB_decay hR
  exact memLp_two_of_decay (continuous_magB _).aestronglyMeasurable h0 h1

private lemma energy {RR : ℝ} (hR : 0 < RR) : ∫ xx, ‖magB (Real.pi / RR) xx‖ ^ 2
    = ∫ xx in Metric.ball 0 RR, ⟪curK (Real.pi / RR) xx, potA (Real.pi / RR) xx⟫ := by
  obtain ⟨CB, hB0, hB⟩ := magB_decay hR
  obtain ⟨CA, hA0, hA⟩ := potA_bound hR
  obtain ⟨CC, hC0, hC⟩ := exists_cutoffCoeff_bound
  have hae := ae_facts hR
  have i1 : Integrable fun xx => ‖magB (Real.pi / RR) xx‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (memLp_magB hR).aestronglyMeasurable).1 (memLp_magB hR)
  set kk := Real.pi / RR
  let GG : E3 → ℝ := fun xx => ‖magB kk xx‖ ^ 2
    - (Metric.ball (0 : E3) RR).indicator (fun yy => ⟪curK kk yy, potA kk yy⟫) xx
  have i2 := integrable_ind (RR := RR) ((continuous_curK kk).inner (continuous_potA kk))
  have iG : Integrable GG := i1.sub i2
  let HH : ℕ → E3 → ℝ := fun nn xx =>
    ⟪cross (potA kk xx) (magB kk xx), cutoffCoeff ((nn : ℝ) + 1) xx • xx⟫ + cutoff ((nn : ℝ) + 1) xx * GG xx
  have hzero : ∀ nn, ∫ xx, HH nn xx = 0 := by
    intro nn
    have hT : (0 : ℝ) < (nn : ℝ) + 1 := by positivity
    have hcs : HasCompactSupport (cutoff ((nn : ℝ) + 1)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : E3) (2 * ((nn : ℝ) + 1))) fun xx hx => ?_
      by_contra h
      rw [mem_closedBall_zero_iff, not_le] at h
      exact hx (cutoff_eq_zero hT h.le)
    have h1 := integral_dive (VV := fun yy => cutoff ((nn : ℝ) + 1) yy • cross (potA kk yy) (magB kk yy))
      (fun ii => ll_mul (contDiff_cutoff _).locallyLipschitz (ll_cross (ll_potA kk) (ll_magB kk) ii))
      (hcs.smul_right (f' := fun yy => cross (potA kk yy) (magB kk yy)))
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hae] with xx hx
    have hdc : DifferentiableAt ℝ (fun yy => cross (potA kk yy) (magB kk yy)) xx := by
      have ha := fun ii => (hasFDerivAt_co hx.1 ii).differentiableAt
      have hb := fun ii => (hasFDerivAt_co hx.2.1 ii).differentiableAt
      refine differentiableAt_euclidean.2 fun ii => ?_
      fin_cases ii
      · exact ((ha 1).fun_mul (hb 2)).fun_sub ((ha 2).fun_mul (hb 1))
      · exact ((ha 2).fun_mul (hb 0)).fun_sub ((ha 0).fun_mul (hb 2))
      · exact ((ha 0).fun_mul (hb 1)).fun_sub ((ha 1).fun_mul (hb 0))
    rw [dive_smul ((contDiff_cutoff _).differentiable one_ne_zero xx) hdc, dive_cross hx.1 hx.2.1,
      hx.2.2.1, hx.2.2.2.1, ind_inner, real_inner_self_eq_norm_sq, (hasGradientAt_cutoff _ xx).gradient]
  have hbound : ∀ nn, ∀ᵐ xx : E3, ‖HH nn xx‖ ≤ CA * CB * (2 * CC) * (1 + ‖xx‖) ^ (-4 : ℝ) + ‖GG xx‖ := by
    intro nn
    refine ae_of_all _ fun xx => ?_
    have hT : (0 : ℝ) < (nn : ℝ) + 1 := by positivity
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rcases lt_or_ge ‖xx‖ ((nn : ℝ) + 1) with h | h
      · rw [cutoffCoeff_eq_zero_of_lt hT h, zero_smul, inner_zero_right, norm_zero]; positivity
      · have hx1 : 1 ≤ ‖xx‖ := le_trans (by linarith [(Nat.cast_nonneg nn : (0 : ℝ) ≤ nn)]) h
        have hx0 : 0 < ‖xx‖ := by linarith
        have h1 : |cutoffCoeff ((nn : ℝ) + 1) xx| * ‖xx‖ ≤ 2 * CC * (1 + ‖xx‖) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          have h2 := hC _ hT xx
          calc |cutoffCoeff ((nn : ℝ) + 1) xx| * ‖xx‖ * (1 + ‖xx‖)
              ≤ |cutoffCoeff ((nn : ℝ) + 1) xx| * ‖xx‖ * (2 * ‖xx‖) := by gcongr; linarith
            _ = 2 * (|cutoffCoeff ((nn : ℝ) + 1) xx| * ‖xx‖ ^ 2) := by ring
            _ ≤ 2 * CC := by gcongr
        calc ‖⟪cross (potA kk xx) (magB kk xx), cutoffCoeff ((nn : ℝ) + 1) xx • xx⟫‖
            ≤ ‖cross (potA kk xx) (magB kk xx)‖ * ‖cutoffCoeff ((nn : ℝ) + 1) xx • xx‖ := norm_inner_le_norm _ _
          _ ≤ (‖potA kk xx‖ * ‖magB kk xx‖) * (|cutoffCoeff ((nn : ℝ) + 1) xx| * ‖xx‖) := by
            rw [norm_smul, Real.norm_eq_abs]
            gcongr
            exact norm_cross_le _ _
          _ ≤ (CA * (CB * (1 + ‖xx‖) ^ (-3 : ℝ))) * (2 * CC * (1 + ‖xx‖) ^ (-1 : ℝ)) := by
            gcongr
            · exact hA xx
            · exact hB xx
          _ = CA * CB * (2 * CC) * ((1 + ‖xx‖) ^ (-3 : ℝ) * (1 + ‖xx‖) ^ (-1 : ℝ)) := by ring
          _ = CA * CB * (2 * CC) * (1 + ‖xx‖) ^ (-4 : ℝ) := by
            rw [← Real.rpow_add (by positivity)]; norm_num
    · rw [norm_mul, Real.norm_of_nonneg (cutoff_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one _ _)
  have hint : Integrable fun xx : E3 => CA * CB * (2 * CC) * (1 + ‖xx‖) ^ (-4 : ℝ) + ‖GG xx‖ := by
    refine Integrable.fun_add (Integrable.const_mul ?_ _) iG.norm
    exact integrable_one_add_norm (E := E3) (μ := volume) (r := 4) (by
      rw [finrank_euclideanSpace_fin]; norm_num)
  have hmeas : ∀ nn, AEStronglyMeasurable (HH nn) volume := by
    intro nn
    refine AEStronglyMeasurable.add ?_ ((contDiff_cutoff _).continuous.aestronglyMeasurable.mul
      iG.aestronglyMeasurable)
    exact ((continuous_cross (continuous_potA kk) (continuous_magB kk)).inner
      ((continuous_cutoffCoeff _).smul continuous_id)).aestronglyMeasurable
  have hlim : ∀ᵐ xx : E3, Tendsto (fun nn => HH nn xx) atTop (𝓝 (GG xx)) := by
    refine ae_of_all _ fun xx => ?_
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N0, hN⟩ := exists_nat_gt ‖xx‖
    filter_upwards [eventually_ge_atTop N0] with nn hn
    have h1 : ‖xx‖ < (nn : ℝ) + 1 := by
      have : (N0 : ℝ) ≤ nn := Nat.cast_le.2 hn
      linarith
    have hT : (0 : ℝ) < (nn : ℝ) + 1 := by positivity
    simp only [HH]
    rw [cutoffCoeff_eq_zero_of_lt hT h1, cutoff_eq_one hT h1.le, zero_smul, inner_zero_right, zero_add, one_mul]
  have h1 := tendsto_integral_of_dominated_convergence _ hmeas hint hbound hlim
  simp only [hzero] at h1
  have h2 : ∫ xx, GG xx = 0 := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [integral_sub i1 i2, integral_indicator Metric.isOpen_ball.measurableSet, sub_eq_zero] at h2
  exact h2

/-! ### No azimuthal mean -/

private lemma axMeanField_magB (kk : ℝ) (xx : E3) : axMeanField (magB kk) xx = 0 := by
  let M0 : ℝ := 2 * pr0 (zq kk xx) + 2 * zq kk xx * pr1 (zq kk xx)
  let c0 : ℝ := 2 * kk ^ 2 * pr1 (zq kk xx)
  let U0 : E3 := M0 • basisVec 0 - (c0 * xx 0) • xx
  let U1 : E3 := (c0 * xx 1) • xx - M0 • basisVec 1
  have h1 : ∀ tt : ℝ, rotZ (-tt) (magB kk (rotZ tt xx)) = Real.cos tt • U0 + Real.sin tt • U1 := by
    intro tt
    have hz : zq kk (rotZ tt xx) = zq kk xx := by rw [zq_eq, zq_eq, norm_rotZ]
    have r0 : rotZ tt xx 0 = Real.cos tt * xx 0 - Real.sin tt * xx 1 := rfl
    have r1 : rotZ tt xx 1 = Real.sin tt * xx 0 + Real.cos tt * xx 1 := rfl
    have r2 : rotZ tt xx 2 = xx 2 := rfl
    have hs := Real.sin_sq_add_cos_sq tt
    have B0 : magB kk (rotZ tt xx) 0 = M0 - c0 * rotZ tt xx 0 * rotZ tt xx 0 := by
      rw [magB, hz]; rfl
    have B1 : magB kk (rotZ tt xx) 1 = -(c0 * rotZ tt xx 0 * rotZ tt xx 1) := by
      rw [magB, hz]; rfl
    have B2 : magB kk (rotZ tt xx) 2 = -(c0 * rotZ tt xx 0 * rotZ tt xx 2) := by
      rw [magB, hz]; rfl
    apply ext_E3
    · change Real.cos (-tt) * magB kk (rotZ tt xx) 0 - Real.sin (-tt) * magB kk (rotZ tt xx) 1
        = Real.cos tt * (M0 * basisVec 0 0 - c0 * xx 0 * xx 0) + Real.sin tt * (c0 * xx 1 * xx 0 - M0 * basisVec 1 0)
      rw [Real.cos_neg, Real.sin_neg, B0, B1, r0, r1, basisVec_0_0, basisVec_1_0]
      linear_combination (-(c0 * (Real.cos tt * xx 0 - Real.sin tt * xx 1) * xx 0)) * hs
    · change Real.sin (-tt) * magB kk (rotZ tt xx) 0 + Real.cos (-tt) * magB kk (rotZ tt xx) 1
        = Real.cos tt * (M0 * basisVec 0 1 - c0 * xx 0 * xx 1) + Real.sin tt * (c0 * xx 1 * xx 1 - M0 * basisVec 1 1)
      rw [Real.cos_neg, Real.sin_neg, B0, B1, r0, r1, basisVec_0_1, basisVec_1_1]
      linear_combination (-(c0 * (Real.cos tt * xx 0 - Real.sin tt * xx 1) * xx 1)) * hs
    · change magB kk (rotZ tt xx) 2
        = Real.cos tt * (M0 * basisVec 0 2 - c0 * xx 0 * xx 2) + Real.sin tt * (c0 * xx 1 * xx 2 - M0 * basisVec 1 2)
      rw [B2, r0, r2, basisVec_0_2, basisVec_1_2]
      ring
  rw [axMeanField]
  simp only [h1]
  have i0 : IntervalIntegrable (fun tt => Real.cos tt • U0) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.smul continuous_const).intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun tt => Real.sin tt • U1) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.smul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i0 i1, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, integral_cos, integral_sin]
  simp

private lemma energy_pos {RR : ℝ} (hR : 0 < RR) : 0 < ∫ xx, ‖magB (Real.pi / RR) xx‖ ^ 2 := by
  have hp := Real.pi_pos
  have i1 : Integrable fun xx => ‖magB (Real.pi / RR) xx‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (memLp_magB hR).aestronglyMeasurable).1 (memLp_magB hR)
  rw [integral_pos_iff_support_of_nonneg (fun xx => by positivity) i1]
  have hc : Continuous fun xx => ‖magB (Real.pi / RR) xx‖ ^ 2 := (continuous_magB _).norm.pow 2
  refine hc.isOpen_support.measure_pos volume ⟨RR • basisVec 1, ?_⟩
  have hn : ‖RR • basisVec 1‖ = RR := by
    rw [norm_smul, norm_basisVec, mul_one, Real.norm_of_nonneg hR.le]
  have hx0 : (RR • basisVec 1 : E3) 0 = 0 := by
    change RR * basisVec 1 0 = 0
    rw [basisVec_1_0, mul_zero]
  have hk : Real.pi / RR * RR = Real.pi := by field_simp
  have h1 : zq (Real.pi / RR) (RR • basisVec 1) = (Real.pi / RR * RR) ^ 2 := by rw [zq_eq, hn]
  obtain ⟨e0, e1⟩ := pr_far (kk := Real.pi / RR) (rr := RR) hk.ge
  have h2 : magB (Real.pi / RR) (RR • basisVec 1) = (-(1 / Real.pi ^ 2)) • basisVec 0 := by
    rw [magB_eq, hx0, h1, e0, e1, hk, mul_zero, zero_smul, sub_zero]
    congr 1
    field_simp; ring
  rw [Function.mem_support, h2, norm_smul, norm_basisVec, mul_one, norm_neg]
  have h3 : 1 / Real.pi ^ 2 ≠ 0 := by positivity
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 h3)

/-- The slowest decay mode: a current `K` in the ball of radius `R` and its field `b` without azimuthal mean
with `∫_{B_R} |K|² = (π²/R²) ∫_{ℝ³} |b|²`. -/
theorem exists_decay_ball {RR : ℝ} (hR : 0 < RR) :
    ∃ KK bb : E3 → E3, MemLp KK 2 (volume.restrict (Metric.ball 0 RR)) ∧
      IsFieldOf 1 (Metric.ball 0 RR) KK bb ∧ MemLp bb 2 volume ∧ axMeanField bb =ᵐ[volume] 0 ∧
      0 < ∫ xx, ‖bb xx‖ ^ 2 ∧
      ∫ xx in Metric.ball 0 RR, ‖KK xx‖ ^ 2 = Real.pi ^ 2 / RR ^ 2 * ∫ xx, ‖bb xx‖ ^ 2 := by
  refine ⟨curK (Real.pi / RR), magB (Real.pi / RR), ?_, isFieldOf_magB hR, memLp_magB hR,
    ae_of_all _ fun xx => axMeanField_magB _ xx, energy_pos hR, ?_⟩
  · rw [memLp_two_iff_integrable_sq_norm (continuous_curK _).aestronglyMeasurable]
    exact (((continuous_curK (Real.pi / RR)).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E3) RR)).mono_set Metric.ball_subset_closedBall
  · rw [energy hR, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun xx => ?_)
    change ‖curK (Real.pi / RR) xx‖ ^ 2 = Real.pi ^ 2 / RR ^ 2 * ⟪curK (Real.pi / RR) xx, potA (Real.pi / RR) xx⟫
    rw [curK, norm_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_pow, Real.norm_eq_abs, sq_abs]
    ring

end DynamoLaws
