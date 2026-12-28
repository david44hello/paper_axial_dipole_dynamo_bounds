-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Sphere.Gap

/-!
# The spectral gap of the sphere on functions with zero mean
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology MvPolynomial
open scoped ContDiff RealInnerProductSpace Gradient ENNReal ComplexConjugate InnerProductSpace

/-! ### Basic Euclidean and cross-product helpers -/

private lemma ext_E3 {xx yy : E3} (h0 : xx 0 = yy 0) (h1 : xx 1 = yy 1) (h2 : xx 2 = yy 2) :
    xx = yy := by
  ext i
  fin_cases i <;> assumption

private lemma vec3_zero (a b c : ℝ) : (!₂[a, b, c] : E3) 0 = a := by simp
private lemma vec3_one (a b c : ℝ) : (!₂[a, b, c] : E3) 1 = b := by simp
private lemma vec3_two (a b c : ℝ) : (!₂[a, b, c] : E3) 2 = c := by simp

private lemma basisVec_apply (ii jj : Fin 3) :
    basisVec ii jj = if jj = ii then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

private lemma cross_basis_zero (xx : E3) :
    cross (basisVec 0) xx = !₂[0, -xx 2, xx 1] := by
  apply ext_E3 <;> simp [cross, basisVec_apply]

private lemma cross_basis_one (xx : E3) :
    cross (basisVec 1) xx = !₂[xx 2, 0, -xx 0] := by
  apply ext_E3 <;> simp [cross, basisVec_apply]

private lemma cross_basis_two (xx : E3) :
    cross (basisVec 2) xx = !₂[-xx 1, xx 0, 0] := by
  apply ext_E3 <;> simp [cross, basisVec_apply]

private def crossLinear (ii : Fin 3) : E3 →ₗ[ℝ] E3 where
  toFun xx := cross (basisVec ii) xx
  map_add' xx yy := by
    apply ext_E3 <;> simp [cross, vec3_zero, vec3_one, vec3_two] <;> ring
  map_smul' cc xx := by
    apply ext_E3 <;> simp [cross, vec3_zero, vec3_one, vec3_two] <;> ring

private def crossCLM (ii : Fin 3) : E3 →L[ℝ] E3 :=
  (crossLinear ii).toContinuousLinearMap

private lemma cross_add (ii : Fin 3) (xx yy : E3) :
    cross (basisVec ii) (xx + yy) = cross (basisVec ii) xx + cross (basisVec ii) yy :=
  (crossLinear ii).map_add xx yy

private lemma cross_smul (ii : Fin 3) (cc : ℝ) (xx : E3) :
    cross (basisVec ii) (cc • xx) = cc • cross (basisVec ii) xx :=
  (crossLinear ii).map_smul cc xx

private lemma cross_triple_self (ii : Fin 3) (xx : E3) :
    cross (basisVec ii) (cross (basisVec ii) (cross (basisVec ii) xx)) =
      -cross (basisVec ii) xx := by
  fin_cases ii <;> apply ext_E3 <;>
    simp [cross_basis_zero, cross_basis_one, cross_basis_two] <;> ring

private lemma norm_sq_E3 (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_E3 (a b : E3) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_vec3 (g : E3) (a b c : ℝ) :
    inner ℝ g (!₂[a, b, c] : E3) = g 0 * a + g 1 * b + g 2 * c := by
  rw [inner_E3, vec3_zero, vec3_one, vec3_two]

private lemma norm_cross_sq_eq_sum_inner (g om : E3) :
    ‖cross g om‖ ^ 2 = ∑ ii : Fin 3, (inner ℝ g (cross (basisVec ii) om)) ^ 2 := by
  rw [norm_sq_E3, Fin.sum_univ_three, cross_basis_zero, cross_basis_one, cross_basis_two,
    inner_vec3, inner_vec3, inner_vec3, cross, vec3_zero, vec3_one, vec3_two]
  ring

private lemma rotD_ofReal (ii : Fin 3) {WW : E3 → ℝ} (hW : ContDiff ℝ 1 WW) (xx : E3) :
    rotD ii (fun yy => (WW yy : ℂ)) xx =
      ((inner ℝ (∇ WW xx) (cross (basisVec ii) xx) : ℝ) : ℂ) := by
  have hd : HasFDerivAt WW (fderiv ℝ WW xx) xx := (hW.differentiable one_ne_zero xx).hasFDerivAt
  have hcomp : HasFDerivAt (fun yy => (WW yy : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ WW xx)) xx :=
    Complex.ofRealCLM.hasFDerivAt.comp xx hd
  rw [rotD, hcomp.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  congr 1
  have hg : HasGradientAt WW (∇ WW xx) xx := (hW.differentiable one_ne_zero xx).hasGradientAt
  have hfg : fderiv ℝ WW xx = (InnerProductSpace.toDual ℝ E3) (∇ WW xx) :=
    (hasGradientAt_iff_hasFDerivAt.1 hg).fderiv
  rw [hfg, InnerProductSpace.toDual_apply_apply]

/-! ### Complex inner product and sphere integration helpers -/

private lemma inner_self_re {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

private lemma inner_self_im_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : (⟪x, x⟫_ℂ).im = 0 := by
  have h := congrArg Complex.im (inner_conj_symm x x)
  simp only [Complex.conj_im] at h
  linarith

private lemma inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [inner_self_re]
  · simp [inner_self_im_zero]

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z), Complex.normSq_apply]
  ring

private lemma two_mul_re_mul_conj_le (a b : ℂ) :
    2 * (a * conj b).re ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [complex_norm_sq_eq a, complex_norm_sq_eq b]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]

private lemma integrable_sphere_real {FF : E3 → ℝ} (hF : Continuous FF) :
    Integrable (fun ww : S2 => FF ww) sphereMeasure := by
  have h := integrable_sphere (Complex.continuous_ofReal.comp hF)
  simpa [Function.comp] using Complex.reCLM.integrable_comp h

private lemma memLp_sphere {FF : E3 → ℂ} (hF : Continuous FF) :
    MemLp (fun ww : S2 => FF ww) 2 sphereMeasure := by
  haveI : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (univ : Set S2)).exists_bound_of_continuousOn
    (f := fun ww : S2 => FF ww) (hF.comp continuous_subtypeVal).continuousOn
  exact MemLp.of_bound (hF.comp continuous_subtypeVal).aestronglyMeasurable M
    (Eventually.of_forall fun ww => hM ww (mem_univ ww))

/-! ### Rotations on the sphere and `C¹` integration by parts -/

private lemma rotAxis_zero_angle (ii : Fin 3) (xx : E3) : rotAxis ii 0 xx = xx := by
  simp [rotAxis]

private lemma rotAxis_zero_axis (tt : ℝ) (xx : E3) :
    rotAxis 0 tt xx =
      !₂[xx 0, Real.cos tt * xx 1 - Real.sin tt * xx 2,
        Real.sin tt * xx 1 + Real.cos tt * xx 2] := by
  apply ext_E3 <;> simp [rotAxis, cross_basis_zero] <;> ring

private lemma rotAxis_one_axis (tt : ℝ) (xx : E3) :
    rotAxis 1 tt xx =
      !₂[Real.cos tt * xx 0 + Real.sin tt * xx 2, xx 1,
        -Real.sin tt * xx 0 + Real.cos tt * xx 2] := by
  apply ext_E3 <;> simp [rotAxis, cross_basis_one] <;> ring

private lemma rotAxis_two_axis (tt : ℝ) (xx : E3) :
    rotAxis 2 tt xx =
      !₂[Real.cos tt * xx 0 - Real.sin tt * xx 1,
        Real.sin tt * xx 0 + Real.cos tt * xx 1, xx 2] := by
  rw [rotAxis_two]; rfl

private lemma rotAxis_neg_left (ii : Fin 3) (tt : ℝ) (xx : E3) :
    rotAxis ii (-tt) (rotAxis ii tt xx) = xx := by
  have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
  rcases hii with rfl | rfl | rfl
  · apply ext_E3
    · simp [rotAxis, cross_basis_zero, vec3_zero, vec3_one, vec3_two] <;> ring
    · simp [rotAxis, cross_basis_zero, vec3_zero, vec3_one, vec3_two, Real.sin_neg, Real.cos_neg]
      linear_combination xx 1 * Real.sin_sq_add_cos_sq tt
    · simp [rotAxis, cross_basis_zero, vec3_zero, vec3_one, vec3_two, Real.sin_neg, Real.cos_neg]
      linear_combination xx 2 * Real.sin_sq_add_cos_sq tt
  · apply ext_E3
    · simp [rotAxis, cross_basis_one, vec3_zero, vec3_one, vec3_two, Real.sin_neg, Real.cos_neg]
      linear_combination xx 0 * Real.sin_sq_add_cos_sq tt
    · simp [rotAxis, cross_basis_one, vec3_zero, vec3_one, vec3_two] <;> ring
    · simp [rotAxis, cross_basis_one, vec3_zero, vec3_one, vec3_two, Real.sin_neg, Real.cos_neg]
      linear_combination xx 2 * Real.sin_sq_add_cos_sq tt
  · apply ext_E3
    · simp [rotAxis, cross_basis_two, vec3_zero, vec3_one, vec3_two, Real.sin_neg, Real.cos_neg]
      linear_combination xx 0 * Real.sin_sq_add_cos_sq tt
    · simp [rotAxis, cross_basis_two, vec3_zero, vec3_one, vec3_two, Real.sin_neg, Real.cos_neg]
      linear_combination xx 1 * Real.sin_sq_add_cos_sq tt
    · simp [rotAxis, cross_basis_two, vec3_zero, vec3_one, vec3_two] <;> ring

private lemma rotAxis_neg_right (ii : Fin 3) (tt : ℝ) (xx : E3) :
    rotAxis ii tt (rotAxis ii (-tt) xx) = xx := by
  simpa using rotAxis_neg_left ii (-tt) xx

private lemma continuous_rotAxis_pair (ii : Fin 3) :
    Continuous (fun p : ℝ × E3 => rotAxis ii p.1 p.2) := by
  unfold rotAxis
  exact (continuous_snd.add
    ((Real.continuous_sin.comp continuous_fst).smul ((crossCLM ii).continuous.comp continuous_snd))).add
    (((continuous_const.sub (Real.continuous_cos.comp continuous_fst))).smul
      ((crossCLM ii).continuous.comp ((crossCLM ii).continuous.comp continuous_snd)))

private lemma continuous_rotAxisS (ii : Fin 3) (tt : ℝ) : Continuous (rotAxisS ii tt) := by
  apply Continuous.subtype_mk
  exact (continuous_rotAxis_pair ii).comp (continuous_const.prodMk continuous_subtypeVal)

private def rotAxisS_homeo (ii : Fin 3) (tt : ℝ) : S2 ≃ₜ S2 where
  toFun := rotAxisS ii tt
  invFun := rotAxisS ii (-tt)
  left_inv ww := Subtype.ext (rotAxis_neg_left ii tt ww)
  right_inv ww := Subtype.ext (rotAxis_neg_right ii tt ww)
  continuous_toFun := continuous_rotAxisS ii tt
  continuous_invFun := continuous_rotAxisS ii (-tt)

private lemma hasDerivAt_rotAxis' (ii : Fin 3) (tt : ℝ) (xx : E3) :
    HasDerivAt (fun s => rotAxis ii s xx) (cross (basisVec ii) (rotAxis ii tt xx)) tt := by
  have h1 : HasDerivAt (fun s => xx + Real.sin s • cross (basisVec ii) xx +
      (1 - Real.cos s) • cross (basisVec ii) (cross (basisVec ii) xx))
      ((0 + Real.cos tt • cross (basisVec ii) xx) +
        (0 - -Real.sin tt) • cross (basisVec ii) (cross (basisVec ii) xx)) tt :=
    ((hasDerivAt_const tt xx).fun_add
      ((Real.hasDerivAt_sin tt).smul_const (cross (basisVec ii) xx))).fun_add
      (((hasDerivAt_const tt (1 : ℝ)).fun_sub (Real.hasDerivAt_cos tt)).smul_const
        (cross (basisVec ii) (cross (basisVec ii) xx)))
  have h2 : cross (basisVec ii) (rotAxis ii tt xx) =
      ((0 + Real.cos tt • cross (basisVec ii) xx) +
        (0 - -Real.sin tt) • cross (basisVec ii) (cross (basisVec ii) xx)) := by
    rw [rotAxis, cross_add, cross_add, cross_smul, cross_smul, cross_triple_self]
    module
  rw [h2]
  exact h1

private lemma hasDerivAt_comp_rotAxis (ii : Fin 3) {FF : E3 → ℂ} (hF : ContDiff ℝ 1 FF)
    (tt : ℝ) (xx : E3) :
    HasDerivAt (fun s => FF (rotAxis ii s xx)) (rotD ii FF (rotAxis ii tt xx)) tt := by
  have hd : HasFDerivAt FF (fderiv ℝ FF (rotAxis ii tt xx)) (rotAxis ii tt xx) :=
    (hF.differentiable one_ne_zero (rotAxis ii tt xx)).hasFDerivAt
  exact hd.comp_hasDerivAt tt (hasDerivAt_rotAxis' ii tt xx)

private lemma continuous_rotD_c1 (ii : Fin 3) {FF : E3 → ℂ} (hF : ContDiff ℝ 1 FF) :
    Continuous (rotD ii FF) :=
  (hF.continuous_fderiv one_ne_zero).clm_apply (crossCLM ii).continuous

private lemma integral_rotD_c1 (ii : Fin 3) {FF : E3 → ℂ} (hF : ContDiff ℝ 1 FF) :
    ∫ ww : S2, rotD ii FF ww ∂sphereMeasure = 0 := by
  have hrotF : Continuous (rotD ii FF) := continuous_rotD_c1 ii hF
  have hbound : ∀ ε : ℝ, 0 < ε →
      ‖∫ ww : S2, rotD ii FF ww ∂sphereMeasure‖ ≤ ε * (sphereMeasure (Set.univ : Set S2)).toReal := by
    intro ε hε
    haveI : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    haveI : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    let φ : Set.Icc (0 : ℝ) 1 × S2 → ℂ := fun p => rotD ii FF (rotAxis ii p.1.1 p.2.1)
    have hφ_cont : Continuous φ :=
      hrotF.comp ((continuous_rotAxis_pair ii).comp
        ((continuous_subtypeVal.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp continuous_snd)))
    have hφ_uc : UniformContinuous φ := CompactSpace.uniformContinuous_of_continuous hφ_cont
    obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp hφ_uc ε hε
    let t : ℝ := min (δ / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hδ) one_pos
    have ht_le1 : t ≤ 1 := min_le_right _ _
    have ht_ltδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hpt : ∀ ww : S2,
        ‖FF (rotAxis ii t ww) - FF ww - t • rotD ii FF ww‖ ≤ ε * t := by
      intro ww
      let h : ℝ → ℂ := fun s => FF (rotAxis ii s ww) - s • rotD ii FF ww
      have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t,
          HasDerivWithinAt h (rotD ii FF (rotAxis ii s ww) - rotD ii FF ww) (Set.Icc 0 t) s := by
        intro s _
        have hd1 := hasDerivAt_comp_rotAxis ii hF s ww
        have hd2 : HasDerivAt (fun r : ℝ => r • rotD ii FF ww) (rotD ii FF ww) s := by
          simpa using (hasDerivAt_id s).smul_const (rotD ii FF ww)
        exact (hd1.fun_sub hd2).hasDerivWithinAt
      have hbd : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖rotD ii FF (rotAxis ii s ww) - rotD ii FF ww‖ ≤ ε := by
        intro s hs
        have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht_le1⟩
        have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        have hda : dist ((⟨s, hs1⟩ : Set.Icc (0 : ℝ) 1), ww)
            ((⟨0, h01⟩ : Set.Icc (0 : ℝ) 1), ww) < δ := by
          rw [Prod.dist_eq, dist_self, Subtype.dist_eq, Real.dist_eq, sub_zero,
            abs_of_nonneg hs.1, max_eq_left hs.1]
          exact lt_of_le_of_lt hs.2 ht_ltδ
        have hlt := hdist hda
        simp only [φ, rotAxis_zero_angle, dist_eq_norm] at hlt
        exact le_of_lt hlt
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
        (convex_Icc 0 t) ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩
      have hsub : h t - h 0 = FF (rotAxis ii t ww) - FF ww - t • rotD ii FF ww := by
        simp only [h, rotAxis_zero_angle, zero_smul, sub_zero]
        abel
      rw [hsub, sub_zero, Real.norm_eq_abs, abs_of_pos ht_pos] at hmvt
      exact hmvt
    have hF_rot_cont : Continuous (fun xx : E3 => FF (rotAxis ii t xx)) :=
      hF.continuous.comp ((continuous_rotAxis_pair ii).comp (continuous_const.prodMk continuous_id))
    have hrot_int :
        ∫ ww : S2, FF (rotAxis ii t ww) ∂sphereMeasure = ∫ ww : S2, FF ww ∂sphereMeasure :=
      (measurePreserving_rotAxisS ii t).integral_comp
        (rotAxisS_homeo ii t).measurableEmbedding (fun ww : S2 => FF ww)
    have hint_eq :
        ∫ ww : S2, (FF (rotAxis ii t ww) - FF ww - t • rotD ii FF ww) ∂sphereMeasure =
          -(t • ∫ ww : S2, rotD ii FF ww ∂sphereMeasure) := by
      have hi1 := integrable_sphere hF_rot_cont
      have hi2 := integrable_sphere hF.continuous
      have hi3 : Integrable (fun ww : S2 => t • rotD ii FF ww) sphereMeasure :=
        (integrable_sphere hrotF).smul t
      have hi12 : Integrable (fun ww : S2 => FF (rotAxis ii t ww) - FF ww) sphereMeasure :=
        hi1.sub hi2
      rw [integral_sub hi12 hi3, integral_sub hi1 hi2, hrot_int, sub_self, zero_sub,
        integral_smul]
    have hnorm_le :
        t * ‖∫ ww : S2, rotD ii FF ww ∂sphereMeasure‖ ≤
          (sphereMeasure (Set.univ : Set S2)).toReal * (ε * t) := by
      calc t * ‖∫ ww : S2, rotD ii FF ww ∂sphereMeasure‖
          = ‖-(t • ∫ ww : S2, rotD ii FF ww ∂sphereMeasure)‖ := by
              rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        _ = ‖∫ ww : S2, (FF (rotAxis ii t ww) - FF ww - t • rotD ii FF ww) ∂sphereMeasure‖ := by
              rw [hint_eq]
        _ ≤ ∫ ww : S2, ‖FF (rotAxis ii t ww) - FF ww - t • rotD ii FF ww‖ ∂sphereMeasure :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ _ : S2, (ε * t) ∂sphereMeasure := by
              refine integral_mono ?_ (integrable_const _) hpt
              exact ((integrable_sphere hF_rot_cont).sub (integrable_sphere hF.continuous) |>.sub
                ((integrable_sphere hrotF).smul t)).norm
        _ = (sphereMeasure (Set.univ : Set S2)).toReal * (ε * t) := by
              rw [integral_const, smul_eq_mul, Measure.real_def]
    nlinarith
  have hnorm_zero : ‖∫ ww : S2, rotD ii FF ww ∂sphereMeasure‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖∫ ww : S2, rotD ii FF ww ∂sphereMeasure‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    set M := (sphereMeasure (Set.univ : Set S2)).toReal
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    have hε : 0 < ‖∫ ww : S2, rotD ii FF ww ∂sphereMeasure‖ / (2 * (M + 1)) := by positivity
    have hle := hbound _ hε
    have hlt : ‖∫ ww : S2, rotD ii FF ww ∂sphereMeasure‖ / (2 * (M + 1)) * M <
        ‖∫ ww : S2, rotD ii FF ww ∂sphereMeasure‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  exact norm_eq_zero.mp hnorm_zero

private lemma rotD_mul_c1 (ii : Fin 3) {FF GG : E3 → ℂ} (hF : ContDiff ℝ 1 FF)
    (hG : ContDiff ℝ 1 GG) (xx : E3) :
    rotD ii (fun yy => FF yy * GG yy) xx = rotD ii FF xx * GG xx + FF xx * rotD ii GG xx := by
  have dF := (hF.differentiable one_ne_zero xx).hasFDerivAt
  have dG := (hG.differentiable one_ne_zero xx).hasFDerivAt
  have dFG := dF.fun_mul dG
  rw [rotD, rotD, rotD, dFG.fderiv]
  simp <;> ring

private lemma integral_rotD_mul_c1 (ii : Fin 3) {FF GG : E3 → ℂ} (hF : ContDiff ℝ 1 FF)
    (hG : ContDiff ℝ 1 GG) :
    ∫ ww : S2, rotD ii FF ww * GG ww ∂sphereMeasure
      = -∫ ww : S2, FF ww * rotD ii GG ww ∂sphereMeasure := by
  have h0 := integral_rotD_c1 ii (hF.mul hG)
  have h1 : (fun ww : S2 => rotD ii (fun yy => FF yy * GG yy) ww) =
      fun ww : S2 => rotD ii FF ww * GG ww + FF ww * rotD ii GG ww := by
    ext ww; exact rotD_mul_c1 ii hF hG ww
  have hi1 : Integrable (fun ww : S2 => rotD ii FF ww * GG ww) sphereMeasure :=
    integrable_sphere (FF := fun yy => rotD ii FF yy * GG yy)
      ((continuous_rotD_c1 ii hF).mul hG.continuous)
  have hi2 : Integrable (fun ww : S2 => FF ww * rotD ii GG ww) sphereMeasure :=
    integrable_sphere (FF := fun yy => FF yy * rotD ii GG yy)
      (hF.continuous.mul (continuous_rotD_c1 ii hG))
  rw [h1, integral_add hi1 hi2] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-! ### Transitivity of rotations and positivity of `sphereMeasure` on open sets -/

private lemma exists_cos_sin {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have ha1 : -1 ≤ a := by nlinarith
  have ha2 : a ≤ 1 := by nlinarith
  have hsq : Real.sqrt (1 - a ^ 2) = |b| := by
    rw [show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hb : 0 ≤ b
  · refine ⟨Real.arccos a, Real.cos_arccos ha1 ha2, ?_⟩
    rw [Real.sin_arccos, hsq, abs_of_nonneg hb]
  · refine ⟨-Real.arccos a, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos ha1 ha2]
    · rw [Real.sin_neg, Real.sin_arccos, hsq, abs_of_neg (not_le.mp hb), neg_neg]

private def northPole : S2 :=
  ⟨basisVec 2, by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖basisVec 2‖ ^ 2 = 1 := by
      rw [norm_sq_E3]
      simp [basisVec_apply]
    nlinarith [norm_nonneg (basisVec 2)]⟩

private lemma exists_rot_to_north (ww : S2) :
    ∃ θ φ : ℝ, rotAxisS 1 θ (rotAxisS 2 φ ww) = northPole := by
  set x := (ww : E3) 0
  set y := (ww : E3) 1
  set z := (ww : E3) 2
  have hnorm : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere ww
    have h2 : ‖(ww : E3)‖ ^ 2 = 1 := by rw [h, one_pow]
    rwa [norm_sq_E3] at h2
  set r := Real.sqrt (x ^ 2 + y ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hφ : ∃ φ : ℝ, rotAxis 2 φ ww = !₂[r, 0, z] := by
    by_cases hr : r = 0
    · have hxy : x ^ 2 + y ^ 2 = 0 := by rw [← hr_sq, hr]; ring
      have hx : x = 0 := by nlinarith
      have hy : y = 0 := by nlinarith
      refine ⟨0, ?_⟩
      apply ext_E3 <;> simp [rotAxis_zero_angle, hr, hx, hy, x, y, z]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr)
      have hunit : (x / r) ^ 2 + (y / r) ^ 2 = 1 := by
        field_simp
        linarith
      obtain ⟨α, hca, hsa⟩ := exists_cos_sin hunit
      refine ⟨-α, ?_⟩
      apply ext_E3
      · rw [rotAxis_two_axis, vec3_zero, vec3_zero, Real.cos_neg, Real.sin_neg, hca, hsa]
        change x / r * x - -(y / r) * y = r
        field_simp
        linarith
      · rw [rotAxis_two_axis, vec3_one, vec3_one, Real.cos_neg, Real.sin_neg, hca, hsa]
        change -(y / r) * x + x / r * y = 0
        ring
      · rw [rotAxis_two_axis, vec3_two, vec3_two]
  obtain ⟨φ, hφ_eq⟩ := hφ
  have hzr : z ^ 2 + r ^ 2 = 1 := by linarith
  obtain ⟨β, hcb, hsb⟩ := exists_cos_sin hzr
  refine ⟨-β, φ, ?_⟩
  apply Subtype.ext
  change rotAxis 1 (-β) (rotAxis 2 φ ww) = basisVec 2
  rw [hφ_eq]
  apply ext_E3
  · simp [rotAxis_one_axis, basisVec_apply, hcb, hsb]; ring
  · simp [rotAxis_one_axis, basisVec_apply]
  · simp [rotAxis_one_axis, basisVec_apply, hcb, hsb]; linarith

private lemma eq_zero_of_integral_nonneg_eq_zero {FF : E3 → ℝ} (hF : Continuous FF)
    (hnn : ∀ ww : S2, 0 ≤ FF ww)
    (h0 : ∫ ww : S2, FF ww ∂sphereMeasure = 0) (w0 : S2) : FF w0 = 0 := by
  have hc : Continuous (fun ww : S2 => FF ww) := hF.comp continuous_subtypeVal
  have hae : (fun ww : S2 => FF ww) =ᵐ[sphereMeasure] fun _ => (0 : ℝ) :=
    (integral_eq_zero_iff_of_nonneg hnn (integrable_sphere_real hF)).1 h0
  exact congrFun ((Continuous.ae_eq_iff_eq sphereMeasure hc continuous_const).1 hae) w0

/-! ### Polynomial rotation generators and `so(3)` commutation relations -/

private lemma polyFun_C (cc : ℂ) (xx : E3) : polyFun (C cc) xx = cc := by
  simp [polyFun]

private lemma polyFun_X (ii : Fin 3) (xx : E3) : polyFun (X ii) xx = ((xx ii : ℝ) : ℂ) := by
  simp [polyFun]

private lemma polyFun_add (pp qq : MvPolynomial (Fin 3) ℂ) (xx : E3) :
    polyFun (pp + qq) xx = polyFun pp xx + polyFun qq xx := by
  simp [polyFun]

private lemma polyFun_mul (pp qq : MvPolynomial (Fin 3) ℂ) (xx : E3) :
    polyFun (pp * qq) xx = polyFun pp xx * polyFun qq xx := by
  simp [polyFun]

private def coordCLM (ii : Fin 3) : E3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj ii)

private lemma coordCLM_apply (ii : Fin 3) (xx : E3) :
    coordCLM ii xx = ((xx ii : ℝ) : ℂ) := by
  simp [coordCLM]

private lemma sum_smul_coordCLM_apply (f : Fin 3 → ℂ) (v : E3) :
    (∑ jj : Fin 3, f jj • coordCLM jj) v = ∑ jj : Fin 3, f jj * coordCLM jj v := by
  simp [smul_eq_mul]

private lemma pderiv_X_eq (jj kk : Fin 3) :
    pderiv jj (X kk : MvPolynomial (Fin 3) ℂ) = if jj = kk then 1 else 0 := by
  dsimp only [X]
  rw [pderiv_monomial]
  by_cases h : jj = kk
  · subst h
    simp [monomial_zero']
  · simp [Finsupp.single_apply, h, Ne.symm h]

private lemma pderiv_mul' (ii : Fin 3) (pp qq : MvPolynomial (Fin 3) ℂ) :
    pderiv ii (pp * qq) = pderiv ii pp * qq + pp * pderiv ii qq := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

private lemma pderiv_comm' (ii jj : Fin 3) (pp : MvPolynomial (Fin 3) ℂ) :
    pderiv ii (pderiv jj pp) = pderiv jj (pderiv ii pp) := by
  induction pp using MvPolynomial.induction_on with
  | C a => simp [pderiv_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [pderiv_mul', map_add, hp]
    have h1 : pderiv ii (pderiv jj (X k : MvPolynomial (Fin 3) ℂ)) = 0 := by
      rw [pderiv_X_eq]; split_ifs <;> simp [pderiv_C]
    have h2 : pderiv jj (pderiv ii (X k : MvPolynomial (Fin 3) ℂ)) = 0 := by
      rw [pderiv_X_eq]; split_ifs <;> simp [pderiv_C]
    rw [h1, h2]
    ring

private lemma hasFDerivAt_polyFun (pp : MvPolynomial (Fin 3) ℂ) (xx : E3) :
    HasFDerivAt (polyFun pp) (∑ jj : Fin 3, polyFun (pderiv jj pp) xx • coordCLM jj) xx := by
  induction pp using MvPolynomial.induction_on
  next cc =>
    have hfun : polyFun (C cc) = fun _ => cc := by ext y; exact polyFun_C cc y
    have hder : (∑ jj : Fin 3, polyFun (pderiv jj (C cc)) xx • coordCLM jj) = 0 := by
      ext v
      rw [sum_smul_coordCLM_apply]
      simp [polyFun]
    rw [hfun, hder]
    exact hasFDerivAt_const cc xx
  next p q hp hq =>
    have hfun : polyFun (p + q) = fun y => polyFun p y + polyFun q y := by
      ext y; exact polyFun_add p q y
    have hder : (∑ jj : Fin 3, polyFun (pderiv jj (p + q)) xx • coordCLM jj) =
        (∑ jj : Fin 3, polyFun (pderiv jj p) xx • coordCLM jj) +
        (∑ jj : Fin 3, polyFun (pderiv jj q) xx • coordCLM jj) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun jj _ => ?_
      rw [map_add, polyFun_add]
      ext v
      simp [smul_eq_mul, add_mul]
    rw [hfun, hder]
    exact hp.add hq
  next p kk hp =>
    have hfun : polyFun (p * X kk) = fun y => polyFun p y * coordCLM kk y := by
      ext y; rw [polyFun_mul, polyFun_X, coordCLM_apply]
    rw [hfun]
    have hm := hp.mul (coordCLM kk).hasFDerivAt
    convert hm using 1
    ext v
    have hterm (jj : Fin 3) :
        polyFun (pderiv jj (p * X kk)) xx * coordCLM jj v =
          (if jj = kk then polyFun p xx * coordCLM jj v else 0) +
            coordCLM kk xx * (polyFun (pderiv jj p) xx * coordCLM jj v) := by
      rw [Derivation.leibniz, pderiv_X_eq]
      split_ifs with h
      · simp [polyFun, coordCLM_apply, smul_eq_mul]
        ring
      · simp [polyFun, coordCLM_apply, smul_eq_mul]
        ring
    have hrhs : (polyFun p xx • coordCLM kk +
          coordCLM kk xx • ∑ jj : Fin 3, polyFun (pderiv jj p) xx • coordCLM jj) v =
        polyFun p xx * coordCLM kk v +
          coordCLM kk xx * ∑ jj : Fin 3, polyFun (pderiv jj p) xx * coordCLM jj v := by
      simp [smul_eq_mul]
    rw [sum_smul_coordCLM_apply, hrhs]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp

private lemma fderiv_polyFun_apply (pp : MvPolynomial (Fin 3) ℂ) (xx vv : E3) :
    fderiv ℝ (polyFun pp) xx vv =
      ∑ jj : Fin 3, polyFun (pderiv jj pp) xx * ((vv jj : ℝ) : ℂ) := by
  rw [(hasFDerivAt_polyFun pp xx).fderiv]
  simp [coordCLM_apply]

private def rotDPoly (ii : Fin 3) (pp : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  match ii with
  | 0 => X 1 * pderiv 2 pp - X 2 * pderiv 1 pp
  | 1 => X 2 * pderiv 0 pp - X 0 * pderiv 2 pp
  | 2 => X 0 * pderiv 1 pp - X 1 * pderiv 0 pp

private lemma rotD_polyFun (ii : Fin 3) (pp : MvPolynomial (Fin 3) ℂ) :
    rotD ii (polyFun pp) = polyFun (rotDPoly ii pp) := by
  ext xx
  rw [rotD, fderiv_polyFun_apply, Fin.sum_univ_three]
  fin_cases ii <;>
    simp [rotDPoly, cross, vec3_zero, vec3_one, vec3_two, basisVec_apply, polyFun] <;>
    ring

private lemma rotDPoly_zero (ii : Fin 3) : rotDPoly ii 0 = 0 := by
  fin_cases ii <;> simp [rotDPoly]

private lemma rotDPoly_one (ii : Fin 3) : rotDPoly ii 1 = 0 := by
  have h1 : ∀ jj : Fin 3, pderiv jj (1 : MvPolynomial (Fin 3) ℂ) = 0 := fun jj => by
    rw [← map_one C, pderiv_C]
  fin_cases ii <;> simp [rotDPoly, h1]

private lemma rotDPoly_add (ii : Fin 3) (p q : MvPolynomial (Fin 3) ℂ) :
    rotDPoly ii (p + q) = rotDPoly ii p + rotDPoly ii q := by
  fin_cases ii <;> simp only [rotDPoly, map_add] <;> ring

private lemma rotDPoly_sub (ii : Fin 3) (p q : MvPolynomial (Fin 3) ℂ) :
    rotDPoly ii (p - q) = rotDPoly ii p - rotDPoly ii q := by
  fin_cases ii <;> simp only [rotDPoly, map_sub] <;> ring

private lemma rotDPoly_smul (ii : Fin 3) (c : ℂ) (p : MvPolynomial (Fin 3) ℂ) :
    rotDPoly ii (c • p) = c • rotDPoly ii p := by
  fin_cases ii <;> simp only [rotDPoly, Derivation.map_smul, smul_sub, mul_smul_comm]

private lemma rotDPoly_mul (ii : Fin 3) (p q : MvPolynomial (Fin 3) ℂ) :
    rotDPoly ii (p * q) = rotDPoly ii p * q + p * rotDPoly ii q := by
  fin_cases ii <;> simp only [rotDPoly, pderiv_mul'] <;> ring

private lemma rotDPoly_pow_of_eig (ii : Fin 3) {p : MvPolynomial (Fin 3) ℂ} {c : ℂ}
    (hp : rotDPoly ii p = C c * p) (k : ℕ) :
    rotDPoly ii (p ^ k) = C ((k : ℂ) * c) * p ^ k := by
  induction k with
  | zero => simp [rotDPoly_one]
  | succ k ih =>
    have hC : (C (((k + 1 : ℕ) : ℂ) * c) : MvPolynomial (Fin 3) ℂ) = C ((k : ℂ) * c) + C c := by
      rw [← map_add]
      congr 1
      push_cast
      ring
    rw [pow_succ, rotDPoly_mul, ih, hp, hC]
    ring

private lemma rotDPoly_comm_01 (pp : MvPolynomial (Fin 3) ℂ) :
    rotDPoly 0 (rotDPoly 1 pp) - rotDPoly 1 (rotDPoly 0 pp) = -rotDPoly 2 pp := by
  have h01 := pderiv_comm' 0 1 pp
  have h02 := pderiv_comm' 0 2 pp
  have h12 := pderiv_comm' 1 2 pp
  simp only [rotDPoly, map_sub, pderiv_mul', pderiv_X_eq]
  simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add]
  rw [h01, h02, h12]
  ring

private lemma rotDPoly_comm_12 (pp : MvPolynomial (Fin 3) ℂ) :
    rotDPoly 1 (rotDPoly 2 pp) - rotDPoly 2 (rotDPoly 1 pp) = -rotDPoly 0 pp := by
  have h01 := pderiv_comm' 0 1 pp
  have h02 := pderiv_comm' 0 2 pp
  have h12 := pderiv_comm' 1 2 pp
  simp only [rotDPoly, map_sub, pderiv_mul', pderiv_X_eq]
  simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add]
  rw [h01, h02, h12]
  ring

private lemma rotDPoly_comm_20 (pp : MvPolynomial (Fin 3) ℂ) :
    rotDPoly 2 (rotDPoly 0 pp) - rotDPoly 0 (rotDPoly 2 pp) = -rotDPoly 1 pp := by
  have h01 := pderiv_comm' 0 1 pp
  have h02 := pderiv_comm' 0 2 pp
  have h12 := pderiv_comm' 1 2 pp
  simp only [rotDPoly, map_sub, pderiv_mul', pderiv_X_eq]
  simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add]
  rw [h01, h02, h12]
  ring

/-! ### Total-degree bounds -/

private lemma totalDegree_monomial_le' (t : Fin 3 →₀ ℕ) (a : ℂ) :
    (monomial t a).totalDegree ≤ t.sum (fun _ e => e) := by
  rw [totalDegree]
  refine Finset.sup_le fun b hb => ?_
  rw [mem_support_iff, coeff_monomial] at hb
  split_ifs at hb with h
  · subst h; exact le_rfl
  · exact absurd rfl hb

private lemma totalDegree_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 3) ℂ)
    {n : ℕ} (h : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_pow_le' (p : MvPolynomial (Fin 3) ℂ) (k : ℕ) :
    (p ^ k).totalDegree ≤ k * p.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_right ih _)

private lemma totalDegree_X_mul_pderiv_monomial_le (jj kk : Fin 3) (s : Fin 3 →₀ ℕ) (c : ℂ) :
    (X jj * pderiv kk (monomial s c)).totalDegree ≤ s.sum (fun _ e => e) := by
  rw [pderiv_monomial]
  by_cases h0 : s kk = 0
  · simp [h0]
  · dsimp only [X]
    rw [monomial_mul]
    refine le_trans (totalDegree_monomial_le' _ _) ?_
    have hle : ∀ i : Fin 3, Finsupp.single kk 1 i ≤ s i := by
      intro i
      by_cases hi : i = kk
      · subst hi; simp [Nat.one_le_iff_ne_zero.mpr h0]
      · simp [Finsupp.single_apply, hi, Ne.symm hi]
    have hsum_single (a : Fin 3) : (∑ i : Fin 3, Finsupp.single a 1 i) = 1 := by
      simp [Finsupp.single_apply]
    have hsub : (∑ i : Fin 3, (s i - Finsupp.single kk 1 i)) + 1 = ∑ i : Fin 3, s i := by
      calc (∑ i : Fin 3, (s i - Finsupp.single kk 1 i)) + 1
          = (∑ i : Fin 3, (s i - Finsupp.single kk 1 i)) + ∑ i : Fin 3, Finsupp.single kk 1 i := by
            rw [hsum_single kk]
        _ = ∑ i : Fin 3, (s i - Finsupp.single kk 1 i + Finsupp.single kk 1 i) :=
            (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin 3, s i := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finset.sum_add_distrib, hsum_single]
    omega

private lemma totalDegree_X_mul_pderiv_le (jj kk : Fin 3) (pp : MvPolynomial (Fin 3) ℂ) :
    (X jj * pderiv kk pp).totalDegree ≤ pp.totalDegree := by
  conv_lhs => rw [pp.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine totalDegree_sum_le pp.support _ fun s hs => ?_
  exact (totalDegree_X_mul_pderiv_monomial_le jj kk s (pp.coeff s)).trans
    (Finset.le_sup (f := fun t : Fin 3 →₀ ℕ => t.sum (fun _ e => e)) hs)

private lemma totalDegree_rotDPoly_le (ii : Fin 3) (pp : MvPolynomial (Fin 3) ℂ) :
    (rotDPoly ii pp).totalDegree ≤ pp.totalDegree := by
  fin_cases ii <;>
    exact (totalDegree_sub _ _).trans
      (max_le (totalDegree_X_mul_pderiv_le _ _ pp) (totalDegree_X_mul_pderiv_le _ _ pp))

/-! ### Operators `L_i` and Casimir `A = -∑ L_i²` on `polySpace N` -/

private lemma polyL2_rotDPoly_eq_zero (ii : Fin 3) {pp : MvPolynomial (Fin 3) ℂ}
    (h : polyL2 pp = 0) : polyL2 (rotDPoly ii pp) = 0 := by
  have hinner : ⟪polyL2 (rotDPoly ii pp), polyL2 (rotDPoly ii pp)⟫_ℂ = 0 := by
    have he : spherePair (polyFun (rotDPoly ii pp)) (polyFun (rotDPoly ii pp)) =
        spherePair (polyFun (rotDPoly ii pp)) (rotD ii (polyFun pp)) := by rw [rotD_polyFun]
    rw [inner_polyL2, he]
    have hsp := spherePair_rotD ii (contDiff_polyFun (rotDPoly ii pp)) (contDiff_polyFun pp)
    have hsp' : spherePair (polyFun (rotDPoly ii pp)) (rotD ii (polyFun pp)) =
        -spherePair (rotD ii (polyFun (rotDPoly ii pp))) (polyFun pp) := by
      rw [hsp, neg_neg]
    rw [hsp', rotD_polyFun, ← inner_polyL2, h, inner_zero_right, neg_zero]
  exact inner_self_eq_zero.mp hinner

private lemma polyL2_rotDPoly_congr (ii : Fin 3) {pp qq : MvPolynomial (Fin 3) ℂ}
    (h : polyL2 pp = polyL2 qq) : polyL2 (rotDPoly ii pp) = polyL2 (rotDPoly ii qq) := by
  have h0 : polyL2 (pp - qq) = 0 := by rw [map_sub, h, sub_self]
  have h1 := polyL2_rotDPoly_eq_zero ii h0
  rw [rotDPoly_sub, map_sub] at h1
  exact sub_eq_zero.mp h1

private def rotDOpFun (N : ℕ) (ii : Fin 3) (v : polySpace N) : polySpace N :=
  let h := exists_of_mem_polySpace v.2
  ⟨polyL2 (rotDPoly ii h.choose),
    mem_polySpace ((totalDegree_rotDPoly_le ii h.choose).trans h.choose_spec.1)⟩

private lemma rotDOpFun_polyL2 (N : ℕ) (ii : Fin 3) (pp : MvPolynomial (Fin 3) ℂ)
    (hp : pp.totalDegree ≤ N) :
    (rotDOpFun N ii ⟨polyL2 pp, mem_polySpace hp⟩ : L2S) = polyL2 (rotDPoly ii pp) := by
  dsimp only [rotDOpFun]
  exact polyL2_rotDPoly_congr ii (exists_of_mem_polySpace (mem_polySpace hp)).choose_spec.2

private def rotDOp (N : ℕ) (ii : Fin 3) : polySpace N →ₗ[ℂ] polySpace N where
  toFun := rotDOpFun N ii
  map_add' u v := by
    obtain ⟨p, hp, hpu⟩ := exists_of_mem_polySpace u.2
    obtain ⟨q, hq, hqv⟩ := exists_of_mem_polySpace v.2
    have hu : u = ⟨polyL2 p, mem_polySpace hp⟩ := Subtype.ext hpu.symm
    have hv : v = ⟨polyL2 q, mem_polySpace hq⟩ := Subtype.ext hqv.symm
    have hpq : (p + q).totalDegree ≤ N := (totalDegree_add p q).trans (max_le hp hq)
    have huv : u + v = ⟨polyL2 (p + q), mem_polySpace hpq⟩ := by
      apply Subtype.ext; simp [hu, hv, map_add]
    apply Subtype.ext
    change (rotDOpFun N ii (u + v) : L2S) = (rotDOpFun N ii u : L2S) + (rotDOpFun N ii v : L2S)
    rw [huv, hu, hv, rotDOpFun_polyL2, rotDOpFun_polyL2, rotDOpFun_polyL2, rotDPoly_add, map_add]
    all_goals assumption
  map_smul' c v := by
    obtain ⟨p, hp, hpv⟩ := exists_of_mem_polySpace v.2
    have hv : v = ⟨polyL2 p, mem_polySpace hp⟩ := Subtype.ext hpv.symm
    have hcp : (c • p).totalDegree ≤ N := by
      rw [smul_eq_C_mul]
      exact (totalDegree_mul _ _).trans (by simp [hp])
    have hcv : c • v = ⟨polyL2 (c • p), mem_polySpace hcp⟩ := by
      apply Subtype.ext; simp [hv, map_smul]
    apply Subtype.ext
    change (rotDOpFun N ii (c • v) : L2S) = c • (rotDOpFun N ii v : L2S)
    rw [hcv, hv, rotDOpFun_polyL2, rotDOpFun_polyL2, rotDPoly_smul, map_smul]
    all_goals assumption

private lemma rotDOp_polyL2 (N : ℕ) (ii : Fin 3) (pp : MvPolynomial (Fin 3) ℂ)
    (hp : pp.totalDegree ≤ N) :
    (rotDOp N ii ⟨polyL2 pp, mem_polySpace hp⟩ : L2S) = polyL2 (rotDPoly ii pp) :=
  rotDOpFun_polyL2 N ii pp hp

private lemma inner_rotDOp_left (N : ℕ) (ii : Fin 3) (u v : polySpace N) :
    ⟪rotDOp N ii u, v⟫_ℂ = -⟪u, rotDOp N ii v⟫_ℂ := by
  obtain ⟨p, hp, hpu⟩ := exists_of_mem_polySpace u.2
  obtain ⟨q, hq, hqv⟩ := exists_of_mem_polySpace v.2
  have hu : u = ⟨polyL2 p, mem_polySpace hp⟩ := Subtype.ext hpu.symm
  have hv : v = ⟨polyL2 q, mem_polySpace hq⟩ := Subtype.ext hqv.symm
  subst hu; subst hv
  change ⟪(rotDOp N ii ⟨polyL2 p, mem_polySpace hp⟩ : L2S), polyL2 q⟫_ℂ =
    -⟪polyL2 p, (rotDOp N ii ⟨polyL2 q, mem_polySpace hq⟩ : L2S)⟫_ℂ
  rw [rotDOp_polyL2, rotDOp_polyL2, inner_polyL2, inner_polyL2, ← rotD_polyFun, ← rotD_polyFun]
  · exact spherePair_rotD ii (contDiff_polyFun p) (contDiff_polyFun q)
  all_goals assumption

private lemma rotDOp_comm_01 (N : ℕ) (v : polySpace N) :
    rotDOp N 0 (rotDOp N 1 v) - rotDOp N 1 (rotDOp N 0 v) = -rotDOp N 2 v := by
  obtain ⟨p, hp, hpv⟩ := exists_of_mem_polySpace v.2
  have hv : v = ⟨polyL2 p, mem_polySpace hp⟩ := Subtype.ext hpv.symm
  subst hv
  apply Subtype.ext
  have h1 : (rotDOp N 1 ⟨polyL2 p, mem_polySpace hp⟩) =
      ⟨polyL2 (rotDPoly 1 p), mem_polySpace ((totalDegree_rotDPoly_le 1 p).trans hp)⟩ :=
    Subtype.ext (rotDOp_polyL2 N 1 p hp)
  have h0 : (rotDOp N 0 ⟨polyL2 p, mem_polySpace hp⟩) =
      ⟨polyL2 (rotDPoly 0 p), mem_polySpace ((totalDegree_rotDPoly_le 0 p).trans hp)⟩ :=
    Subtype.ext (rotDOp_polyL2 N 0 p hp)
  change (rotDOp N 0 (rotDOp N 1 ⟨polyL2 p, mem_polySpace hp⟩) : L2S) -
      (rotDOp N 1 (rotDOp N 0 ⟨polyL2 p, mem_polySpace hp⟩) : L2S) =
    -(rotDOp N 2 ⟨polyL2 p, mem_polySpace hp⟩ : L2S)
  rw [h1, h0, rotDOp_polyL2, rotDOp_polyL2, rotDOp_polyL2, ← map_sub, rotDPoly_comm_01, map_neg]
  all_goals first | assumption | exact (totalDegree_rotDPoly_le _ p).trans hp

private lemma rotDOp_comm_12 (N : ℕ) (v : polySpace N) :
    rotDOp N 1 (rotDOp N 2 v) - rotDOp N 2 (rotDOp N 1 v) = -rotDOp N 0 v := by
  obtain ⟨p, hp, hpv⟩ := exists_of_mem_polySpace v.2
  have hv : v = ⟨polyL2 p, mem_polySpace hp⟩ := Subtype.ext hpv.symm
  subst hv
  apply Subtype.ext
  have h2 : (rotDOp N 2 ⟨polyL2 p, mem_polySpace hp⟩) =
      ⟨polyL2 (rotDPoly 2 p), mem_polySpace ((totalDegree_rotDPoly_le 2 p).trans hp)⟩ :=
    Subtype.ext (rotDOp_polyL2 N 2 p hp)
  have h1 : (rotDOp N 1 ⟨polyL2 p, mem_polySpace hp⟩) =
      ⟨polyL2 (rotDPoly 1 p), mem_polySpace ((totalDegree_rotDPoly_le 1 p).trans hp)⟩ :=
    Subtype.ext (rotDOp_polyL2 N 1 p hp)
  change (rotDOp N 1 (rotDOp N 2 ⟨polyL2 p, mem_polySpace hp⟩) : L2S) -
      (rotDOp N 2 (rotDOp N 1 ⟨polyL2 p, mem_polySpace hp⟩) : L2S) =
    -(rotDOp N 0 ⟨polyL2 p, mem_polySpace hp⟩ : L2S)
  rw [h2, h1, rotDOp_polyL2, rotDOp_polyL2, rotDOp_polyL2, ← map_sub, rotDPoly_comm_12, map_neg]
  all_goals first | assumption | exact (totalDegree_rotDPoly_le _ p).trans hp

private lemma rotDOp_comm_20 (N : ℕ) (v : polySpace N) :
    rotDOp N 2 (rotDOp N 0 v) - rotDOp N 0 (rotDOp N 2 v) = -rotDOp N 1 v := by
  obtain ⟨p, hp, hpv⟩ := exists_of_mem_polySpace v.2
  have hv : v = ⟨polyL2 p, mem_polySpace hp⟩ := Subtype.ext hpv.symm
  subst hv
  apply Subtype.ext
  have h0 : (rotDOp N 0 ⟨polyL2 p, mem_polySpace hp⟩) =
      ⟨polyL2 (rotDPoly 0 p), mem_polySpace ((totalDegree_rotDPoly_le 0 p).trans hp)⟩ :=
    Subtype.ext (rotDOp_polyL2 N 0 p hp)
  have h2 : (rotDOp N 2 ⟨polyL2 p, mem_polySpace hp⟩) =
      ⟨polyL2 (rotDPoly 2 p), mem_polySpace ((totalDegree_rotDPoly_le 2 p).trans hp)⟩ :=
    Subtype.ext (rotDOp_polyL2 N 2 p hp)
  change (rotDOp N 2 (rotDOp N 0 ⟨polyL2 p, mem_polySpace hp⟩) : L2S) -
      (rotDOp N 0 (rotDOp N 2 ⟨polyL2 p, mem_polySpace hp⟩) : L2S) =
    -(rotDOp N 1 ⟨polyL2 p, mem_polySpace hp⟩ : L2S)
  rw [h0, h2, rotDOp_polyL2, rotDOp_polyL2, rotDOp_polyL2, ← map_sub, rotDPoly_comm_20, map_neg]
  all_goals first | assumption | exact (totalDegree_rotDPoly_le _ p).trans hp

private def casimirOp (N : ℕ) : polySpace N →ₗ[ℂ] polySpace N :=
  -(∑ ii : Fin 3, (rotDOp N ii).comp (rotDOp N ii))

private lemma casimirOp_apply (N : ℕ) (v : polySpace N) :
    casimirOp N v = -(rotDOp N 0 (rotDOp N 0 v) + rotDOp N 1 (rotDOp N 1 v) +
      rotDOp N 2 (rotDOp N 2 v)) := by
  rw [casimirOp, Fin.sum_univ_three]
  rfl

private lemma inner_casimirOp (N : ℕ) (u v : polySpace N) :
    ⟪u, casimirOp N v⟫_ℂ = ∑ ii : Fin 3, ⟪rotDOp N ii u, rotDOp N ii v⟫_ℂ := by
  rw [casimirOp_apply, inner_neg_right, inner_add_right, inner_add_right, Fin.sum_univ_three,
    inner_rotDOp_left, inner_rotDOp_left, inner_rotDOp_left]
  ring

private lemma casimirOp_symm (N : ℕ) (u v : polySpace N) :
    ⟪casimirOp N u, v⟫_ℂ = ⟪u, casimirOp N v⟫_ℂ := by
  rw [← inner_conj_symm (𝕜 := ℂ) (casimirOp N u) v, inner_casimirOp, map_sum, inner_casimirOp]
  refine Finset.sum_congr rfl fun ii _ => inner_conj_symm _ _

private lemma inner_self_casimirOp_re (N : ℕ) (v : polySpace N) :
    (⟪v, casimirOp N v⟫_ℂ).re = ∑ ii : Fin 3, ‖rotDOp N ii v‖ ^ 2 := by
  rw [inner_casimirOp, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Complex.add_re, inner_self_re]

private lemma ps_inner_smul_right (N : ℕ) (c : ℂ) (u v : polySpace N) :
    ⟪u, c • v⟫_ℂ = c * ⟪u, v⟫_ℂ := by
  change ⟪(u : L2S), c • (v : L2S)⟫_ℂ = c * ⟪(u : L2S), (v : L2S)⟫_ℂ
  exact inner_smul_right _ _ _

private lemma ps_inner_smul_left (N : ℕ) (c : ℂ) (u v : polySpace N) :
    ⟪c • u, v⟫_ℂ = conj c * ⟪u, v⟫_ℂ := by
  change ⟪c • (u : L2S), (v : L2S)⟫_ℂ = conj c * ⟪(u : L2S), (v : L2S)⟫_ℂ
  exact inner_smul_left _ _ _

private def constV (N : ℕ) : polySpace N :=
  ⟨polyL2 1, mem_polySpace (by simp)⟩

private lemma rotDOp_constV (N : ℕ) (ii : Fin 3) : rotDOp N ii (constV N) = 0 := by
  apply Subtype.ext
  change (rotDOp N ii ⟨polyL2 1, mem_polySpace (by simp)⟩ : L2S) = 0
  rw [rotDOp_polyL2 N ii 1 (by simp), rotDPoly_one, map_zero]

private lemma casimirOp_constV (N : ℕ) : casimirOp N (constV N) = 0 := by
  rw [casimirOp_apply, rotDOp_constV, rotDOp_constV, rotDOp_constV]
  simp

/-! ### Integer-eigenvalue decomposition of `L_2` on `polySpace N` -/

private def zPlus : MvPolynomial (Fin 3) ℂ := X 0 + C Complex.I * X 1
private def zMinus : MvPolynomial (Fin 3) ℂ := X 0 - C Complex.I * X 1
private def zZero : MvPolynomial (Fin 3) ℂ := X 2

private lemma rotDPoly_two_zPlus : rotDPoly 2 zPlus = C Complex.I * zPlus := by
  have hI : C Complex.I * C Complex.I = (-1 : MvPolynomial (Fin 3) ℂ) := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  simp only [rotDPoly, zPlus, map_add, pderiv_mul', pderiv_C, pderiv_X_eq, Fin.reduceEq,
    ↓reduceIte, zero_mul, mul_one, mul_zero, zero_add, add_zero]
  linear_combination -hI * X 1

private lemma rotDPoly_two_zMinus : rotDPoly 2 zMinus = C (-Complex.I) * zMinus := by
  have hI : C Complex.I * C Complex.I = (-1 : MvPolynomial (Fin 3) ℂ) := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  simp only [rotDPoly, zMinus, map_sub, pderiv_mul', pderiv_C, pderiv_X_eq, Fin.reduceEq,
    ↓reduceIte, zero_mul, mul_one, mul_zero, zero_add, add_zero, map_neg]
  linear_combination -hI * X 1

private lemma rotDPoly_two_zZero : rotDPoly 2 zZero = C 0 * zZero := by
  simp [rotDPoly, zZero, pderiv_X_eq]

private lemma rotDPoly_two_zMonomial (a b c : ℕ) :
    rotDPoly 2 (zPlus ^ a * zMinus ^ b * zZero ^ c) =
      C (Complex.I * ((a : ℤ) - (b : ℤ))) * (zPlus ^ a * zMinus ^ b * zZero ^ c) := by
  rw [rotDPoly_mul, rotDPoly_mul,
    rotDPoly_pow_of_eig 2 rotDPoly_two_zPlus a,
    rotDPoly_pow_of_eig 2 rotDPoly_two_zMinus b,
    rotDPoly_pow_of_eig 2 rotDPoly_two_zZero c]
  simp only [Int.cast_sub, Int.cast_natCast, map_mul, map_sub, map_neg, mul_zero, map_zero,
    zero_mul, add_zero]
  ring

private lemma totalDegree_zPlus_le : zPlus.totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X])
    ((totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])))

private lemma totalDegree_zMinus_le : zMinus.totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X])
    ((totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])))

private lemma totalDegree_zZero_le : zZero.totalDegree ≤ 1 := by
  simp [zZero, totalDegree_X]

private lemma totalDegree_zMonomial_le (a b k0 k1 c : ℕ) :
    (zPlus ^ a * zMinus ^ b * X 0 ^ k0 * X 1 ^ k1 * zZero ^ c).totalDegree ≤
      a + b + k0 + k1 + c := by
  have ha : (zPlus ^ a).totalDegree ≤ a :=
    (totalDegree_pow_le' zPlus a).trans (by simpa using Nat.mul_le_mul_left a totalDegree_zPlus_le)
  have hb : (zMinus ^ b).totalDegree ≤ b :=
    (totalDegree_pow_le' zMinus b).trans
      (by simpa using Nat.mul_le_mul_left b totalDegree_zMinus_le)
  have hk0 : ((X 0 : MvPolynomial (Fin 3) ℂ) ^ k0).totalDegree ≤ k0 :=
    (totalDegree_pow_le' (X 0) k0).trans (by simp [totalDegree_X])
  have hk1 : ((X 1 : MvPolynomial (Fin 3) ℂ) ^ k1).totalDegree ≤ k1 :=
    (totalDegree_pow_le' (X 1) k1).trans (by simp [totalDegree_X])
  have hc : (zZero ^ c).totalDegree ≤ c :=
    (totalDegree_pow_le' zZero c).trans (by simpa using Nat.mul_le_mul_left c totalDegree_zZero_le)
  have h1 := (totalDegree_mul (zPlus ^ a) (zMinus ^ b)).trans (Nat.add_le_add ha hb)
  have h2 := (totalDegree_mul _ ((X 0 : MvPolynomial (Fin 3) ℂ) ^ k0)).trans (Nat.add_le_add h1 hk0)
  have h3 := (totalDegree_mul _ ((X 1 : MvPolynomial (Fin 3) ℂ) ^ k1)).trans (Nat.add_le_add h2 hk1)
  exact (totalDegree_mul _ (zZero ^ c)).trans (Nat.add_le_add h3 hc)

private lemma X_zero_eq :
    (X 0 : MvPolynomial (Fin 3) ℂ) = C (1 / 2 : ℂ) * zPlus + C (1 / 2 : ℂ) * zMinus := by
  have hhalf : C (1 / 2 : ℂ) + C (1 / 2 : ℂ) = (1 : MvPolynomial (Fin 3) ℂ) := by
    rw [← map_add]; norm_num
  simp only [zPlus, zMinus]
  linear_combination -hhalf * X 0

private lemma X_one_eq :
    (X 1 : MvPolynomial (Fin 3) ℂ) =
      C (-(Complex.I / 2)) * zPlus + C (Complex.I / 2) * zMinus := by
  have h1 : C (-(Complex.I / 2)) + C (Complex.I / 2) = (0 : MvPolynomial (Fin 3) ℂ) := by
    rw [← map_add]; simp
  have h2 : C (-(Complex.I / 2)) * C Complex.I - C (Complex.I / 2) * C Complex.I =
      (1 : MvPolynomial (Fin 3) ℂ) := by
    rw [← map_mul, ← map_mul, ← map_sub]
    have hI : -(Complex.I / 2) * Complex.I - Complex.I / 2 * Complex.I = 1 := by
      calc -(Complex.I / 2) * Complex.I - Complex.I / 2 * Complex.I
          = -(Complex.I * Complex.I) := by ring
        _ = 1 := by rw [Complex.I_mul_I]; ring
    rw [hI, map_one]
  simp only [zPlus, zMinus]
  linear_combination -h1 * X 0 - h2 * X 1

private def eigSumSubmodule (N : ℕ) : Submodule ℂ (polySpace N) where
  carrier := {v | ∃ f : ℤ → polySpace N,
    (∀ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), rotDOp N 2 (f m) = (Complex.I * (m : ℂ)) • f m) ∧
    v = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m}
  zero_mem' := ⟨fun _ => 0, fun _ _ => by simp, by simp⟩
  add_mem' := by
    rintro u v ⟨fu, hfu, rfl⟩ ⟨fv, hfv, rfl⟩
    refine ⟨fun m => fu m + fv m, fun m hm => ?_, Finset.sum_add_distrib.symm⟩
    rw [map_add, hfu m hm, hfv m hm, smul_add]
  smul_mem' := by
    rintro c v ⟨fv, hfv, rfl⟩
    refine ⟨fun m => c • fv m, fun m hm => ?_, Finset.smul_sum⟩
    rw [map_smul, hfv m hm, smul_comm]

private lemma zMonomial_mem_eigSum (N a b c : ℕ) (hdeg : a + b + c ≤ N) :
    ⟨polyL2 (zPlus ^ a * zMinus ^ b * zZero ^ c),
      mem_polySpace (by
        have h := totalDegree_zMonomial_le a b 0 0 c
        simpa using h.trans (by omega))⟩ ∈ eigSumSubmodule N := by
  let p := zPlus ^ a * zMinus ^ b * zZero ^ c
  have hp : p.totalDegree ≤ N := by
    have h := totalDegree_zMonomial_le a b 0 0 c
    simpa [p] using h.trans (by omega)
  let v0 : polySpace N := ⟨polyL2 p, mem_polySpace hp⟩
  let m0 : ℤ := (a : ℤ) - (b : ℤ)
  have hm0 : m0 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    rw [Finset.mem_Icc]; omega
  have heig : rotDOp N 2 v0 = (Complex.I * (m0 : ℂ)) • v0 := by
    apply Subtype.ext
    change (rotDOp N 2 v0 : L2S) = (Complex.I * (m0 : ℂ)) • polyL2 p
    have hm : ((m0 : ℤ) : ℂ) = ((a : ℤ) : ℂ) - ((b : ℤ) : ℂ) := by simp [m0]
    rw [rotDOp_polyL2 N 2 p hp]
    change polyL2 (rotDPoly 2 (zPlus ^ a * zMinus ^ b * zZero ^ c)) = _
    rw [rotDPoly_two_zMonomial, ← smul_eq_C_mul, map_smul, hm]
  refine ⟨fun m => if m = m0 then v0 else 0, fun m _ => ?_, ?_⟩
  · by_cases h : m = m0
    · simp only [h, if_true]; exact heig
    · simp [h]
  · rw [Finset.sum_ite_eq', if_pos hm0]

private lemma zMonomial_X1_mem_eigSum (N k1 : ℕ) :
    ∀ a b c : ℕ, (hdeg : a + b + k1 + c ≤ N) →
      ⟨polyL2 (zPlus ^ a * zMinus ^ b * X 1 ^ k1 * zZero ^ c),
        mem_polySpace (by
          have h := totalDegree_zMonomial_le a b 0 k1 c
          simpa using h.trans (by omega))⟩ ∈ eigSumSubmodule N := by
  induction k1 with
  | zero =>
    intro a b c hdeg
    simpa using zMonomial_mem_eigSum N a b c (by omega)
  | succ k1 ih =>
    intro a b c hdeg
    have h1 := ih (a + 1) b c (by omega)
    have h2 := ih a (b + 1) c (by omega)
    have hcomb := Submodule.add_mem (eigSumSubmodule N)
      (Submodule.smul_mem (eigSumSubmodule N) (-(Complex.I / 2)) h1)
      (Submodule.smul_mem (eigSumSubmodule N) (Complex.I / 2) h2)
    convert hcomb using 1
    apply Subtype.ext
    change polyL2 (zPlus ^ a * zMinus ^ b * X 1 ^ (k1 + 1) * zZero ^ c) =
      (-(Complex.I / 2)) • polyL2 (zPlus ^ (a + 1) * zMinus ^ b * X 1 ^ k1 * zZero ^ c) +
      (Complex.I / 2) • polyL2 (zPlus ^ a * zMinus ^ (b + 1) * X 1 ^ k1 * zZero ^ c)
    rw [← map_smul, ← map_smul, ← map_add, smul_eq_C_mul, smul_eq_C_mul]
    congr 1
    rw [pow_succ, pow_succ, pow_succ, X_one_eq]
    ring

private lemma zMonomial_X0_X1_mem_eigSum (N k0 : ℕ) :
    ∀ a b k1 c : ℕ, (hdeg : a + b + k0 + k1 + c ≤ N) →
      ⟨polyL2 (zPlus ^ a * zMinus ^ b * X 0 ^ k0 * X 1 ^ k1 * zZero ^ c),
        mem_polySpace ((totalDegree_zMonomial_le a b k0 k1 c).trans hdeg)⟩ ∈
        eigSumSubmodule N := by
  induction k0 with
  | zero =>
    intro a b k1 c hdeg
    simpa using zMonomial_X1_mem_eigSum N k1 a b c (by omega)
  | succ k0 ih =>
    intro a b k1 c hdeg
    have h1 := ih (a + 1) b k1 c (by omega)
    have h2 := ih a (b + 1) k1 c (by omega)
    have hcomb := Submodule.add_mem (eigSumSubmodule N)
      (Submodule.smul_mem (eigSumSubmodule N) (1 / 2 : ℂ) h1)
      (Submodule.smul_mem (eigSumSubmodule N) (1 / 2 : ℂ) h2)
    convert hcomb using 1
    apply Subtype.ext
    change polyL2 (zPlus ^ a * zMinus ^ b * X 0 ^ (k0 + 1) * X 1 ^ k1 * zZero ^ c) =
      (1 / 2 : ℂ) • polyL2 (zPlus ^ (a + 1) * zMinus ^ b * X 0 ^ k0 * X 1 ^ k1 * zZero ^ c) +
      (1 / 2 : ℂ) • polyL2 (zPlus ^ a * zMinus ^ (b + 1) * X 0 ^ k0 * X 1 ^ k1 * zZero ^ c)
    rw [← map_smul, ← map_smul, ← map_add, smul_eq_C_mul, smul_eq_C_mul]
    congr 1
    rw [pow_succ, pow_succ, pow_succ, X_zero_eq]
    ring

private lemma mem_eigSumSubmodule (N : ℕ) (v : polySpace N) : v ∈ eigSumSubmodule N := by
  obtain ⟨p, hp, hpv⟩ := exists_of_mem_polySpace v.2
  have hv : v = ⟨polyL2 p, mem_polySpace hp⟩ := Subtype.ext hpv.symm
  subst hv
  have hmon : ∀ (s : Fin 3 →₀ ℕ) (hs : s ∈ p.support),
      ⟨polyL2 (monomial s (p.coeff s)),
        mem_polySpace ((totalDegree_monomial_le' s (p.coeff s)).trans
          ((Finset.le_sup (f := fun t : Fin 3 →₀ ℕ => t.sum (fun _ e => e)) hs).trans
            hp))⟩ ∈ eigSumSubmodule N := by
    intro s hs
    have hs_deg : s 0 + s 1 + s 2 ≤ N := by
      have h1 : s.sum (fun _ e => e) ≤ N :=
        (Finset.le_sup (f := fun t : Fin 3 →₀ ℕ => t.sum (fun _ e => e)) hs).trans hp
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
    have hbase := zMonomial_X0_X1_mem_eigSum N (s 0) 0 0 (s 1) (s 2) (by omega)
    have hsmul := Submodule.smul_mem (eigSumSubmodule N) (p.coeff s) hbase
    convert hsmul using 1
    apply Subtype.ext
    change polyL2 (monomial s (p.coeff s)) =
      (p.coeff s) • polyL2 (zPlus ^ 0 * zMinus ^ 0 * X 0 ^ s 0 * X 1 ^ s 1 * zZero ^ s 2)
    rw [← map_smul, smul_eq_C_mul]
    congr 1
    rw [MvPolynomial.monomial_eq]
    have hprod : ∏ i ∈ s.support, (X i : MvPolynomial (Fin 3) ℂ) ^ s i =
        ∏ i : Fin 3, (X i : MvPolynomial (Fin 3) ℂ) ^ s i := by
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [Finsupp.mem_support_iff, not_not] at hi
      simp [hi]
    rw [Finsupp.prod, hprod, Fin.prod_univ_three]
    simp [zZero]
  have hattach : (∑ s ∈ p.support.attach,
      (⟨polyL2 (monomial s.1 (p.coeff s.1)),
        mem_polySpace ((totalDegree_monomial_le' s.1 (p.coeff s.1)).trans
          ((Finset.le_sup (f := fun t : Fin 3 →₀ ℕ => t.sum (fun _ e => e)) s.2).trans hp))⟩ :
        polySpace N)) ∈ eigSumSubmodule N :=
    Submodule.sum_mem (eigSumSubmodule N) fun s _ => hmon s.1 s.2
  convert hattach using 1
  apply Subtype.ext
  rw [Submodule.coe_sum]
  change polyL2 p = ∑ s ∈ p.support.attach, polyL2 (monomial s.1 (p.coeff s.1))
  rw [← map_sum, Finset.sum_attach p.support (fun s => monomial s (p.coeff s)), ← p.as_sum]

/-! ### Ladder operators and spectral gap on `polySpace N` -/

private lemma casimirOp_comm' (N : ℕ) (jj : Fin 3) (v : polySpace N) :
    casimirOp N (rotDOp N jj v) = rotDOp N jj (casimirOp N v) := by
  set L0 := rotDOp N 0
  set L1 := rotDOp N 1
  set L2 := rotDOp N 2
  have c01 : ∀ x, L0 (L1 x) - L1 (L0 x) = -L2 x := rotDOp_comm_01 N
  have c12 : ∀ x, L1 (L2 x) - L2 (L1 x) = -L0 x := rotDOp_comm_12 N
  have c20 : ∀ x, L2 (L0 x) - L0 (L2 x) = -L1 x := rotDOp_comm_20 N
  have sq_comm : ∀ (A B C : polySpace N →ₗ[ℂ] polySpace N),
      (∀ x, A (B x) - B (A x) = C x) →
      ∀ x, A (A (B x)) - B (A (A x)) = A (C x) + C (A x) := by
    intro A B C h x
    have h1 := congrArg A (h x)
    rw [map_sub] at h1
    have h2 := h (A x)
    calc A (A (B x)) - B (A (A x))
        = (A (A (B x)) - A (B (A x))) + (A (B (A x)) - B (A (A x))) := by abel
      _ = A (C x) + C (A x) := by rw [h1, h2]
  have step : ∀ x, L0 (L0 (rotDOp N jj x)) + L1 (L1 (rotDOp N jj x)) +
      L2 (L2 (rotDOp N jj x)) =
      rotDOp N jj (L0 (L0 x) + L1 (L1 x) + L2 (L2 x)) := by
    intro x
    fin_cases jj
    · have h1 := sq_comm L1 L0 L2 (fun y => by
        have := c01 y; calc L1 (L0 y) - L0 (L1 y) = -(L0 (L1 y) - L1 (L0 y)) := by abel
          _ = L2 y := by rw [this, neg_neg]) x
      have h2 := sq_comm L2 L0 (-L1) (fun y => by simpa using c20 y) x
      simp only [LinearMap.neg_apply, map_neg] at h2
      simp only [map_add]
      have hdiff : (L0 (L0 (L0 x)) + L1 (L1 (L0 x)) + L2 (L2 (L0 x))) -
          (L0 (L0 (L0 x)) + L0 (L1 (L1 x)) + L0 (L2 (L2 x))) = 0 := by
        calc _ = (L1 (L1 (L0 x)) - L0 (L1 (L1 x))) + (L2 (L2 (L0 x)) - L0 (L2 (L2 x))) := by abel
          _ = (L1 (L2 x) + L2 (L1 x)) + (-L2 (L1 x) + -L1 (L2 x)) := by rw [h1, h2]
          _ = 0 := by abel
      exact sub_eq_zero.mp hdiff
    · have h0 := sq_comm L0 L1 (-L2) (fun y => by simpa using c01 y) x
      have h2 := sq_comm L2 L1 L0 (fun y => by
        have := c12 y; calc L2 (L1 y) - L1 (L2 y) = -(L1 (L2 y) - L2 (L1 y)) := by abel
          _ = L0 y := by rw [this, neg_neg]) x
      simp only [LinearMap.neg_apply, map_neg] at h0
      simp only [map_add]
      have hdiff : (L0 (L0 (L1 x)) + L1 (L1 (L1 x)) + L2 (L2 (L1 x))) -
          (L1 (L0 (L0 x)) + L1 (L1 (L1 x)) + L1 (L2 (L2 x))) = 0 := by
        calc _ = (L0 (L0 (L1 x)) - L1 (L0 (L0 x))) + (L2 (L2 (L1 x)) - L1 (L2 (L2 x))) := by abel
          _ = (-L0 (L2 x) + -L2 (L0 x)) + (L2 (L0 x) + L0 (L2 x)) := by rw [h0, h2]
          _ = 0 := by abel
      exact sub_eq_zero.mp hdiff
    · have h0 := sq_comm L0 L2 L1 (fun y => by
        have := c20 y; calc L0 (L2 y) - L2 (L0 y) = -(L2 (L0 y) - L0 (L2 y)) := by abel
          _ = L1 y := by rw [this, neg_neg]) x
      have h1 := sq_comm L1 L2 (-L0) (fun y => by simpa using c12 y) x
      simp only [LinearMap.neg_apply, map_neg] at h1
      simp only [map_add]
      have hdiff : (L0 (L0 (L2 x)) + L1 (L1 (L2 x)) + L2 (L2 (L2 x))) -
          (L2 (L0 (L0 x)) + L2 (L1 (L1 x)) + L2 (L2 (L2 x))) = 0 := by
        calc _ = (L0 (L0 (L2 x)) - L2 (L0 (L0 x))) + (L1 (L1 (L2 x)) - L2 (L1 (L1 x))) := by abel
          _ = (L0 (L1 x) + L1 (L0 x)) + (-L1 (L0 x) + -L0 (L1 x)) := by rw [h0, h1]
          _ = 0 := by abel
      exact sub_eq_zero.mp hdiff
  rw [casimirOp_apply, casimirOp_apply, map_neg, step]

private def jPlus (N : ℕ) (v : polySpace N) : polySpace N :=
  rotDOp N 0 v + Complex.I • rotDOp N 1 v

private def jMinus (N : ℕ) (v : polySpace N) : polySpace N :=
  rotDOp N 0 v - Complex.I • rotDOp N 1 v

private lemma inner_jPlus_left (N : ℕ) (u v : polySpace N) :
    ⟪jPlus N u, v⟫_ℂ = ⟪u, -jMinus N v⟫_ℂ := by
  simp only [jPlus, jMinus, inner_add_left, ps_inner_smul_left, Complex.conj_I, inner_rotDOp_left,
    inner_neg_right, inner_sub_right, ps_inner_smul_right]
  ring

private lemma inner_jMinus_left (N : ℕ) (u v : polySpace N) :
    ⟪jMinus N u, v⟫_ℂ = ⟪u, -jPlus N v⟫_ℂ := by
  simp only [jPlus, jMinus, inner_sub_left, ps_inner_smul_left, Complex.conj_I, inner_rotDOp_left,
    inner_neg_right, inner_add_right, ps_inner_smul_right]
  ring

private lemma neg_jMinus_jPlus (N : ℕ) (v : polySpace N) :
    -jMinus N (jPlus N v) = casimirOp N v + rotDOp N 2 (rotDOp N 2 v) +
      Complex.I • rotDOp N 2 v := by
  have h01 := rotDOp_comm_01 N v
  simp only [jMinus, jPlus, map_add, map_smul, smul_add, smul_smul, Complex.I_mul_I,
    neg_one_smul, casimirOp_apply]
  have h1 : Complex.I • rotDOp N 0 (rotDOp N 1 v) - Complex.I • rotDOp N 1 (rotDOp N 0 v) =
      -(Complex.I • rotDOp N 2 v) := by
    refine (smul_sub _ _ _).symm.trans ?_
    rw [h01]
    exact smul_neg _ _
  calc -(rotDOp N 0 (rotDOp N 0 v) + Complex.I • rotDOp N 0 (rotDOp N 1 v) -
        (Complex.I • rotDOp N 1 (rotDOp N 0 v) + -rotDOp N 1 (rotDOp N 1 v)))
      = -(rotDOp N 0 (rotDOp N 0 v) + rotDOp N 1 (rotDOp N 1 v)) -
        (Complex.I • rotDOp N 0 (rotDOp N 1 v) - Complex.I • rotDOp N 1 (rotDOp N 0 v)) := by abel
    _ = -(rotDOp N 0 (rotDOp N 0 v) + rotDOp N 1 (rotDOp N 1 v)) -
        -(Complex.I • rotDOp N 2 v) := by rw [h1]
    _ = -(rotDOp N 0 (rotDOp N 0 v) + rotDOp N 1 (rotDOp N 1 v) + rotDOp N 2 (rotDOp N 2 v)) +
        rotDOp N 2 (rotDOp N 2 v) + Complex.I • rotDOp N 2 v := by abel

private lemma neg_jPlus_jMinus (N : ℕ) (v : polySpace N) :
    -jPlus N (jMinus N v) = casimirOp N v + rotDOp N 2 (rotDOp N 2 v) -
      Complex.I • rotDOp N 2 v := by
  have h01 := rotDOp_comm_01 N v
  simp only [jMinus, jPlus, map_sub, map_smul, smul_sub, smul_smul, Complex.I_mul_I,
    neg_one_smul, casimirOp_apply]
  have h1 : Complex.I • rotDOp N 0 (rotDOp N 1 v) - Complex.I • rotDOp N 1 (rotDOp N 0 v) =
      -(Complex.I • rotDOp N 2 v) := by
    refine (smul_sub _ _ _).symm.trans ?_
    rw [h01]
    exact smul_neg _ _
  calc -(rotDOp N 0 (rotDOp N 0 v) - Complex.I • rotDOp N 0 (rotDOp N 1 v) +
        (Complex.I • rotDOp N 1 (rotDOp N 0 v) - -rotDOp N 1 (rotDOp N 1 v)))
      = -(rotDOp N 0 (rotDOp N 0 v) + rotDOp N 1 (rotDOp N 1 v)) +
        (Complex.I • rotDOp N 0 (rotDOp N 1 v) - Complex.I • rotDOp N 1 (rotDOp N 0 v)) := by abel
    _ = -(rotDOp N 0 (rotDOp N 0 v) + rotDOp N 1 (rotDOp N 1 v)) +
        -(Complex.I • rotDOp N 2 v) := by rw [h1]
    _ = -(rotDOp N 0 (rotDOp N 0 v) + rotDOp N 1 (rotDOp N 1 v) + rotDOp N 2 (rotDOp N 2 v)) +
        rotDOp N 2 (rotDOp N 2 v) - Complex.I • rotDOp N 2 v := by abel

private lemma norm_jPlus_sq_of_eig (N : ℕ) {v : polySpace N} {lam : ℝ} {m : ℤ}
    (hA : casimirOp N v = (lam : ℂ) • v) (hL2 : rotDOp N 2 v = (Complex.I * (m : ℂ)) • v) :
    ‖jPlus N v‖ ^ 2 = (lam - (m : ℝ) * ((m : ℝ) + 1)) * ‖v‖ ^ 2 := by
  rw [← inner_self_re, inner_jPlus_left, neg_jMinus_jPlus, hA, hL2, map_smul, hL2, smul_smul,
    smul_smul]
  have hc : ((lam : ℂ) + Complex.I * (m : ℂ) * (Complex.I * (m : ℂ)) +
      Complex.I * (Complex.I * (m : ℂ))) = (((lam - (m : ℝ) * ((m : ℝ) + 1) : ℝ) : ℂ)) := by
    push_cast
    linear_combination ((m : ℂ) ^ 2 + (m : ℂ)) * Complex.I_mul_I
  have hv : (lam : ℂ) • v + (Complex.I * (m : ℂ) * (Complex.I * (m : ℂ))) • v +
      (Complex.I * (Complex.I * (m : ℂ))) • v =
      (((lam - (m : ℝ) * ((m : ℝ) + 1) : ℝ) : ℂ)) • v := by
    rw [← add_smul, ← add_smul, hc]
  rw [hv, ps_inner_smul_right, inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma norm_jMinus_sq_of_eig (N : ℕ) {v : polySpace N} {lam : ℝ} {m : ℤ}
    (hA : casimirOp N v = (lam : ℂ) • v) (hL2 : rotDOp N 2 v = (Complex.I * (m : ℂ)) • v) :
    ‖jMinus N v‖ ^ 2 = (lam - (m : ℝ) * ((m : ℝ) - 1)) * ‖v‖ ^ 2 := by
  rw [← inner_self_re, inner_jMinus_left, neg_jPlus_jMinus, hA, hL2, map_smul, hL2, smul_smul,
    smul_smul]
  have hc : ((lam : ℂ) + Complex.I * (m : ℂ) * (Complex.I * (m : ℂ)) -
      Complex.I * (Complex.I * (m : ℂ))) = (((lam - (m : ℝ) * ((m : ℝ) - 1) : ℝ) : ℂ)) := by
    push_cast
    linear_combination ((m : ℂ) ^ 2 - (m : ℂ)) * Complex.I_mul_I
  have hv : (lam : ℂ) • v + (Complex.I * (m : ℂ) * (Complex.I * (m : ℂ))) • v -
      (Complex.I * (Complex.I * (m : ℂ))) • v =
      (((lam - (m : ℝ) * ((m : ℝ) - 1) : ℝ) : ℂ)) • v := by
    rw [← add_smul, ← sub_smul, hc]
  rw [hv, ps_inner_smul_right, inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma eig_ge_two_of_ne_zero_mode (N : ℕ) {v : polySpace N} (hv : v ≠ 0) {lam : ℝ}
    {m : ℤ} (hm : m ≠ 0) (hA : casimirOp N v = (lam : ℂ) • v)
    (hL2 : rotDOp N 2 v = (Complex.I * (m : ℂ)) • v) : 2 ≤ lam := by
  have hvn : 0 < ‖v‖ ^ 2 := by positivity
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have h0 : 0 ≤ (lam - (m : ℝ) * ((m : ℝ) - 1)) * ‖v‖ ^ 2 := by
      rw [← norm_jMinus_sq_of_eig N hA hL2]; positivity
    have h1 : (m : ℝ) * ((m : ℝ) - 1) ≤ lam := by nlinarith
    nlinarith
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hpos
    have h0 : 0 ≤ (lam - (m : ℝ) * ((m : ℝ) + 1)) * ‖v‖ ^ 2 := by
      rw [← norm_jPlus_sq_of_eig N hA hL2]; positivity
    have h1 : (m : ℝ) * ((m : ℝ) + 1) ≤ lam := by nlinarith
    nlinarith

private def zeroMeanPolySpace (N : ℕ) : Submodule ℂ (polySpace N) where
  carrier := {v | ⟪constV N, v⟫_ℂ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    have hu' : ⟪constV N, u⟫_ℂ = 0 := hu
    have hv' : ⟪constV N, v⟫_ℂ = 0 := hv
    change ⟪constV N, u + v⟫_ℂ = 0
    rw [inner_add_right, hu', hv', add_zero]
  smul_mem' := by
    intro c v hv
    have hv' : ⟪constV N, v⟫_ℂ = 0 := hv
    change ⟪constV N, c • v⟫_ℂ = 0
    rw [ps_inner_smul_right, hv', mul_zero]

private lemma casimirOp_mem_zeroMeanPolySpace (N : ℕ) {v : polySpace N} :
    casimirOp N v ∈ zeroMeanPolySpace N := by
  change ⟪constV N, casimirOp N v⟫_ℂ = 0
  rw [← casimirOp_symm, casimirOp_constV, inner_zero_left]

private lemma eq_zero_of_casimirOp_eq_zero (N : ℕ) (hμ : sphereMeasure (Set.univ : Set S2) ≠ 0)
    {v : polySpace N} (hv0 : v ∈ zeroMeanPolySpace N) (hA : casimirOp N v = 0) : v = 0 := by
  obtain ⟨p, hp, hpv⟩ := exists_of_mem_polySpace v.2
  have hv_eq : v = ⟨polyL2 p, mem_polySpace hp⟩ := Subtype.ext hpv.symm
  subst hv_eq
  have hsum : ∑ ii : Fin 3, ‖rotDOp N ii ⟨polyL2 p, mem_polySpace hp⟩‖ ^ 2 = 0 := by
    rw [← inner_self_casimirOp_re, hA, inner_zero_right, Complex.zero_re]
  have hrot_zero : ∀ (ii : Fin 3) (ww : S2), rotD ii (polyFun p) ww = 0 := by
    intro ii ww
    have hterm : ‖rotDOp N ii ⟨polyL2 p, mem_polySpace hp⟩‖ ^ 2 = 0 := by
      have hge : ∀ jj ∈ (Finset.univ : Finset (Fin 3)),
          0 ≤ ‖rotDOp N jj ⟨polyL2 p, mem_polySpace hp⟩‖ ^ 2 := fun _ _ => sq_nonneg _
      exact (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum ii (Finset.mem_univ ii)
    have hint0 : ∫ om : S2, ‖rotD ii (polyFun p) om‖ ^ 2 ∂sphereMeasure = 0 := by
      have h1 : ‖rotDOp N ii ⟨polyL2 p, mem_polySpace hp⟩‖ ^ 2 =
          ‖polyL2 (rotDPoly ii p)‖ ^ 2 := by
        rw [← rotDOp_polyL2 N ii p hp]; rfl
      rw [h1, norm_polyL2_sq] at hterm
      simpa [rotD_polyFun] using hterm
    have hcont : Continuous (fun xx : E3 => ‖rotD ii (polyFun p) xx‖ ^ 2) :=
      ((contDiff_rotD ii (contDiff_polyFun p)).continuous.norm).pow 2
    have hsq := eq_zero_of_integral_nonneg_eq_zero hcont (fun _ => sq_nonneg _) hint0 ww
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hrot_inv : ∀ (ii : Fin 3) (tt : ℝ) (ww : S2),
      polyFun p (rotAxis ii tt ww) = polyFun p ww := by
    intro ii tt ww
    have hpc1 : ContDiff ℝ 1 (polyFun p) :=
      (contDiff_polyFun p).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    have hd : ∀ s : ℝ, HasDerivAt (fun r => polyFun p (rotAxis ii r ww)) 0 s := by
      intro s
      have h := hasDerivAt_comp_rotAxis ii hpc1 s ww
      have hz : rotD ii (polyFun p) (rotAxis ii s ww) = 0 := hrot_zero ii (rotAxisS ii s ww)
      rwa [hz] at h
    have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) tt 0
    simpa [rotAxis_zero_angle] using hconst
  set c : ℂ := polyFun p northPole
  have hpf_const : ∀ ww : S2, polyFun p ww = c := by
    intro ww
    obtain ⟨θ, φ, hrot⟩ := exists_rot_to_north ww
    have h1 := (hrot_inv 2 φ ww).symm
    have h2 := (hrot_inv 1 θ (rotAxisS 2 φ ww)).symm
    have h3 : (rotAxis 1 θ (rotAxis 2 φ ww)) = (northPole : E3) := congrArg Subtype.val hrot
    calc polyFun p ww = polyFun p (rotAxis 2 φ ww) := h1
      _ = polyFun p (rotAxis 1 θ (rotAxis 2 φ ww)) := h2
      _ = c := congrArg (polyFun p) h3
  have hmean : ⟪constV N, ⟨polyL2 p, mem_polySpace hp⟩⟫_ℂ =
      ((sphereMeasure (Set.univ : Set S2)).toReal : ℂ) * c := by
    change ⟪polyL2 1, polyL2 p⟫_ℂ = _
    rw [inner_polyL2, spherePair]
    have hfun : (fun ww : S2 => conj (polyFun 1 ww) * polyFun p ww) = fun _ => c := by
      funext ww
      have hone : polyFun 1 (ww : E3) = 1 := by simp [polyFun]
      rw [hone, hpf_const ww, map_one, one_mul]
    rw [hfun, integral_const, Measure.real_def, Complex.real_smul]
  have h0 : ((sphereMeasure (Set.univ : Set S2)).toReal : ℂ) * c = 0 := by
    rw [← hmean]; exact hv0
  have hμ_real : (sphereMeasure (Set.univ : Set S2)).toReal ≠ 0 := by
    intro h
    have h1 := (ENNReal.toReal_eq_zero_iff _).mp h
    exact hμ (h1.resolve_right (measure_ne_top sphereMeasure Set.univ))
  have hc0 : c = 0 := (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hμ_real)
  apply Subtype.ext
  have hnorm0 : ‖polyL2 p‖ ^ 2 = 0 := by
    rw [norm_polyL2_sq]
    simp [hpf_const, hc0]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

private lemma eigenvalue_ge_two (N : ℕ) (hμ : sphereMeasure (Set.univ : Set S2) ≠ 0)
    {v : polySpace N} (hv0 : v ∈ zeroMeanPolySpace N) (hvne : v ≠ 0) {lam : ℝ}
    (hA : casimirOp N v = (lam : ℂ) • v) : 2 ≤ lam := by
  have hvn : 0 < ‖v‖ ^ 2 := by positivity
  have hlam_nn : 0 ≤ lam := by
    have hre : (⟪v, casimirOp N v⟫_ℂ).re = lam * ‖v‖ ^ 2 := by
      rw [hA, ps_inner_smul_right, inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hge : 0 ≤ (⟪v, casimirOp N v⟫_ℂ).re := by
      rw [inner_self_casimirOp_re]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hlam_pos : 0 < lam := by
    refine lt_of_le_of_ne hlam_nn ?_
    intro h0
    rw [← h0, Complex.ofReal_zero, zero_smul] at hA
    exact hvne (eq_zero_of_casimirOp_eq_zero N hμ hv0 hA)
  obtain ⟨f, hf, hsum⟩ := mem_eigSumSubmodule N v
  have hex : ∃ m0 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hvne (by rw [hsum, Finset.sum_eq_zero hall])
  obtain ⟨m0, hm0, hfm0_ne⟩ := hex
  have horth : ∀ {m1 m2 : ℤ} {u1 u2 : polySpace N}, m1 ≠ m2 →
      rotDOp N 2 u1 = (Complex.I * (m1 : ℂ)) • u1 →
      rotDOp N 2 u2 = (Complex.I * (m2 : ℂ)) • u2 → ⟪u1, u2⟫_ℂ = 0 := by
    intro m1 m2 u1 u2 hne h1 h2
    have hmul : (Complex.I * (m2 : ℂ)) * ⟪u1, u2⟫_ℂ = (Complex.I * (m1 : ℂ)) * ⟪u1, u2⟫_ℂ := by
      calc (Complex.I * (m2 : ℂ)) * ⟪u1, u2⟫_ℂ
          = ⟪u1, (Complex.I * (m2 : ℂ)) • u2⟫_ℂ := (ps_inner_smul_right N _ u1 u2).symm
        _ = ⟪u1, rotDOp N 2 u2⟫_ℂ := by rw [h2]
        _ = -⟪rotDOp N 2 u1, u2⟫_ℂ := by rw [inner_rotDOp_left, neg_neg]
        _ = -⟪(Complex.I * (m1 : ℂ)) • u1, u2⟫_ℂ := by rw [h1]
        _ = -(conj (Complex.I * (m1 : ℂ)) * ⟪u1, u2⟫_ℂ) := by rw [ps_inner_smul_left]
        _ = (Complex.I * (m1 : ℂ)) * ⟪u1, u2⟫_ℂ := by
              simp [map_mul, Complex.conj_I, map_intCast]
    have hsub : (Complex.I * (m2 : ℂ) - Complex.I * (m1 : ℂ)) * ⟪u1, u2⟫_ℂ = 0 := by
      linear_combination hmul
    refine (mul_eq_zero.mp hsub).resolve_left ?_
    intro h0
    apply hne
    have h0' : Complex.I * (m2 : ℂ) = Complex.I * (m1 : ℂ) := sub_eq_zero.mp h0
    exact (Int.cast_injective (mul_left_cancel₀ Complex.I_ne_zero h0')).symm
  have hAm0 : casimirOp N (f m0) = (lam : ℂ) • f m0 := by
    let g : ℤ → polySpace N := fun m => casimirOp N (f m) - (lam : ℂ) • f m
    have hg_eig : ∀ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        rotDOp N 2 (g m) = (Complex.I * (m : ℂ)) • g m := by
      intro m hm
      change rotDOp N 2 (casimirOp N (f m) - (lam : ℂ) • f m) =
        (Complex.I * (m : ℂ)) • (casimirOp N (f m) - (lam : ℂ) • f m)
      rw [map_sub, ← casimirOp_comm', hf m hm, map_smul, map_smul, hf m hm]
      module
    have hg_sum : ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m = 0 := by
      simp only [g, Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum, ← hsum, hA, sub_self]
    have hinner : ⟪g m0, g m0⟫_ℂ = 0 := by
      have h0 : ⟪g m0, ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m⟫_ℂ = 0 := by
        rw [hg_sum, inner_zero_right]
      rw [inner_sum] at h0
      rw [Finset.sum_eq_single m0] at h0
      · exact h0
      · intro m hm hne
        exact horth (Ne.symm hne) (hg_eig m0 hm0) (hg_eig m hm)
      · intro hnot; exact absurd hm0 hnot
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)
  by_cases hm0_zero : m0 = 0
  · subst hm0_zero
    have hL2_0 : rotDOp N 2 (f 0) = 0 := by simpa using hf 0 hm0
    let w : polySpace N := jPlus N (f 0)
    have hAw : casimirOp N w = (lam : ℂ) • w := by
      change casimirOp N (rotDOp N 0 (f 0) + Complex.I • rotDOp N 1 (f 0)) =
        (lam : ℂ) • (rotDOp N 0 (f 0) + Complex.I • rotDOp N 1 (f 0))
      rw [map_add, map_smul, casimirOp_comm', casimirOp_comm', hAm0, map_smul, map_smul]
      module
    have hL2w : rotDOp N 2 w = (Complex.I * ((1 : ℤ) : ℂ)) • w := by
      have h20 := rotDOp_comm_20 N (f 0)
      have h12 := rotDOp_comm_12 N (f 0)
      rw [hL2_0, map_zero, sub_zero] at h20
      rw [hL2_0, map_zero, zero_sub] at h12
      have h21 : rotDOp N 2 (rotDOp N 1 (f 0)) = rotDOp N 0 (f 0) := neg_inj.mp h12
      simp only [w, jPlus, map_add, map_smul, h20, h21, Int.cast_one, mul_one, smul_add,
        smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    have hw_norm : ‖w‖ ^ 2 = lam * ‖f 0‖ ^ 2 := by
      simpa [w] using norm_jPlus_sq_of_eig N hAm0 (hf 0 hm0)
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0, norm_zero, zero_pow two_ne_zero] at hw_norm
      have hfn : 0 < ‖f 0‖ ^ 2 := by positivity
      nlinarith
    exact eig_ge_two_of_ne_zero_mode N hw_ne one_ne_zero hAw hL2w
  · exact eig_ge_two_of_ne_zero_mode N hfm0_ne hm0_zero hAm0 (hf m0 hm0)

private lemma symmetric_gap {FF : Type*} [NormedAddCommGroup FF] [InnerProductSpace ℂ FF]
    [FiniteDimensional ℂ FF] {TT : FF →ₗ[ℂ] FF} (hT : TT.IsSymmetric)
    (heig : ∀ (vv : FF) (lam : ℝ), vv ≠ 0 → TT vv = (lam : ℂ) • vv → 2 ≤ lam) (vv : FF) :
    2 * ‖vv‖ ^ 2 ≤ (⟪vv, TT vv⟫_ℂ).re := by
  let bb := hT.eigenvectorBasis rfl
  let ev := hT.eigenvalues rfl
  have hb : ∀ kk, TT (bb kk) = (ev kk : ℂ) • bb kk := fun kk => hT.apply_eigenvectorBasis rfl kk
  have hev : ∀ kk, 2 ≤ ev kk := fun kk =>
    heig (bb kk) (ev kk) (bb.orthonormal.ne_zero kk) (hb kk)
  have hsum : (⟪vv, TT vv⟫_ℂ).re = ∑ kk, ev kk * ‖⟪bb kk, vv⟫_ℂ‖ ^ 2 := by
    rw [← bb.sum_inner_mul_inner vv (TT vv), Complex.re_sum]
    refine Finset.sum_congr rfl fun kk _ => ?_
    rw [← hT (bb kk) vv, hb kk, inner_smul_left, Complex.conj_ofReal,
      ← inner_conj_symm vv (bb kk)]
    have hz : conj ⟪bb kk, vv⟫_ℂ * ((ev kk : ℂ) * ⟪bb kk, vv⟫_ℂ) =
        ((ev kk * ‖⟪bb kk, vv⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.conj_mul']
      ring
    rw [hz, Complex.ofReal_re]
  rw [hsum, ← bb.sum_sq_norm_inner_right vv, Finset.mul_sum]
  exact Finset.sum_le_sum fun kk _ => mul_le_mul_of_nonneg_right (hev kk) (sq_nonneg _)

private lemma symmetric_gap_sub {FF : Type*} [NormedAddCommGroup FF] [InnerProductSpace ℂ FF]
    [FiniteDimensional ℂ FF] {TT : FF →ₗ[ℂ] FF} (hT : TT.IsSymmetric) (SS : Submodule ℂ FF)
    (hS : ∀ vv ∈ SS, TT vv ∈ SS)
    (heig : ∀ vv ∈ SS, ∀ lam : ℝ, vv ≠ 0 → TT vv = (lam : ℂ) • vv → 2 ≤ lam)
    (vv : FF) (hv : vv ∈ SS) : 2 * ‖vv‖ ^ 2 ≤ (⟪vv, TT vv⟫_ℂ).re :=
  symmetric_gap (hT.restrict_invariant hS)
    (fun xx lam hx hA => heig xx.1 xx.2 lam (fun h => hx (Subtype.ext h))
      (congrArg Subtype.val hA)) ⟨vv, hv⟩

private lemma casimirOp_gap_zeroMean (N : ℕ) (hμ : sphereMeasure (Set.univ : Set S2) ≠ 0)
    (v : zeroMeanPolySpace N) : 2 * ‖v.1‖ ^ 2 ≤ (⟪v.1, casimirOp N v.1⟫_ℂ).re := by
  have hsymm : (casimirOp N).IsSymmetric := casimirOp_symm N
  have hinv : ∀ x ∈ zeroMeanPolySpace N, casimirOp N x ∈ zeroMeanPolySpace N :=
    fun _ _ => casimirOp_mem_zeroMeanPolySpace N
  exact symmetric_gap_sub hsymm (zeroMeanPolySpace N) hinv
    (fun x hx lam hne hA => eigenvalue_ge_two N hμ hx hne hA) v.1 v.2

private lemma poly_zero_mean_gap (hμ : sphereMeasure (Set.univ : Set S2) ≠ 0)
    (pp : MvPolynomial (Fin 3) ℂ) (h0 : ∫ ww : S2, polyFun pp ww ∂sphereMeasure = 0) :
    2 * ∫ ww : S2, ‖polyFun pp ww‖ ^ 2 ∂sphereMeasure
      ≤ ∑ ii : Fin 3, ∫ ww : S2, ‖rotD ii (polyFun pp) ww‖ ^ 2 ∂sphereMeasure := by
  let N := pp.totalDegree
  let v : polySpace N := ⟨polyL2 pp, mem_polySpace le_rfl⟩
  have hv_mem : v ∈ zeroMeanPolySpace N := by
    change ⟪polyL2 1, polyL2 pp⟫_ℂ = 0
    rw [inner_polyL2, spherePair]
    simpa [polyFun] using h0
  have hgap := casimirOp_gap_zeroMean N hμ ⟨v, hv_mem⟩
  rw [inner_self_casimirOp_re] at hgap
  have hlhs : ‖v‖ ^ 2 = ∫ ww : S2, ‖polyFun pp ww‖ ^ 2 ∂sphereMeasure := by
    change ‖polyL2 pp‖ ^ 2 = _
    exact norm_polyL2_sq pp
  have hrhs : ∑ ii : Fin 3, ‖rotDOp N ii v‖ ^ 2 =
      ∑ ii : Fin 3, ∫ ww : S2, ‖rotD ii (polyFun pp) ww‖ ^ 2 ∂sphereMeasure := by
    refine Finset.sum_congr rfl fun ii _ => ?_
    have h1 : ‖rotDOp N ii v‖ ^ 2 = ‖polyL2 (rotDPoly ii pp)‖ ^ 2 := by
      rw [← rotDOp_polyL2 N ii pp le_rfl]; rfl
    rw [h1, norm_polyL2_sq]
    simp [rotD_polyFun]
  rw [hlhs, hrhs] at hgap
  exact hgap

/-! ### Main theorem -/

/-- Functions with zero mean on the unit sphere satisfy `∮ |∇_S W|² ≥ 2 ∮ W²`; `|∇_S W| = |∇W × ω|`. -/
theorem sphere_zero_mean_gap {WW : E3 → ℝ} (hW : ContDiff ℝ 1 WW)
    (h0 : ∫ om : S2, WW om ∂sphereMeasure = 0) :
    2 * ∫ om : S2, WW om ^ 2 ∂sphereMeasure
      ≤ ∫ om : S2, ‖cross (∇ WW (om : E3)) om‖ ^ 2 ∂sphereMeasure := by
  by_cases hμ : sphereMeasure (Set.univ : Set S2) = 0
  · have hzero : sphereMeasure = 0 := Measure.measure_univ_eq_zero.mp hμ
    simp [hzero]
  · let Wc : E3 → ℂ := fun xx => (WW xx : ℂ)
    have hWc : ContDiff ℝ 1 Wc := Complex.ofRealCLM.contDiff.comp hW
    have hWc_mem : MemLp (fun ww : S2 => Wc ww) 2 sphereMeasure := memLp_sphere hWc.continuous
    let W_L2 : L2S := hWc_mem.toLp (fun ww : S2 => Wc ww)
    have hW_coe : W_L2 =ᵐ[sphereMeasure] fun ww : S2 => Wc ww := hWc_mem.coeFn_toLp
    have hW_norm : ‖W_L2‖ ^ 2 = ∫ om : S2, WW om ^ 2 ∂sphereMeasure := by
      rw [← inner_self_re W_L2, L2.inner_def]
      have h2 : (fun om : S2 => ⟪W_L2 om, W_L2 om⟫_ℂ) =ᵐ[sphereMeasure]
          fun om : S2 => ((WW om ^ 2 : ℝ) : ℂ) := by
        filter_upwards [hW_coe] with om hom
        rw [hom, inner_self_eq_ofReal_norm_sq]
        simp [Wc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae h2]
      have hint : Integrable (fun om : S2 => WW om ^ 2) sphereMeasure :=
        integrable_sphere_real (hW.continuous.pow 2)
      have hcomp := Complex.ofRealCLM.integral_comp_comm hint
      simp only [Complex.ofRealCLM_apply] at hcomp
      rw [hcomp, Complex.ofReal_re]
    have hW_mean : ⟪polyL2 1, W_L2⟫_ℂ = 0 := by
      rw [inner_polyL2_left]
      have h1 : (fun ww : S2 => W_L2 ww * conj (polyFun 1 ww)) =ᵐ[sphereMeasure]
          fun ww : S2 => (WW ww : ℂ) := by
        filter_upwards [hW_coe] with ww hww
        simp [hww, Wc, polyFun]
      rw [integral_congr_ae h1]
      have hcomp := Complex.ofRealCLM.integral_comp_comm (integrable_sphere_real hW.continuous)
      simp only [Complex.ofRealCLM_apply] at hcomp
      rw [hcomp, h0, Complex.ofReal_zero]
    have hgrad_eq : ∫ om : S2, ‖cross (∇ WW (om : E3)) om‖ ^ 2 ∂sphereMeasure =
        ∑ ii : Fin 3, ∫ om : S2, ‖rotD ii Wc om‖ ^ 2 ∂sphereMeasure := by
      have hpt : ∀ om : S2,
          ‖cross (∇ WW (om : E3)) om‖ ^ 2 = ∑ ii : Fin 3, ‖rotD ii Wc om‖ ^ 2 := by
        intro om
        rw [norm_cross_sq_eq_sum_inner]
        refine Finset.sum_congr rfl fun ii _ => ?_
        rw [rotD_ofReal ii hW om, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hint : ∀ ii : Fin 3, Integrable (fun om : S2 => ‖rotD ii Wc om‖ ^ 2) sphereMeasure :=
        fun ii => integrable_sphere_real ((continuous_rotD_c1 ii hWc).norm.pow 2)
      simp_rw [hpt]
      exact integral_finsetSum _ fun ii _ => hint ii
    have hbound : ∀ N : ℕ, 2 * ‖(polySpace N).starProjection W_L2‖ ^ 2 ≤
        ∑ ii : Fin 3, ∫ om : S2, ‖rotD ii Wc om‖ ^ 2 ∂sphereMeasure := by
      intro N
      have hproj_mem : (polySpace N).starProjection W_L2 ∈ polySpace N :=
        Submodule.starProjection_apply_mem (polySpace N) W_L2
      obtain ⟨pN, hpN_deg, hpN_eq⟩ := exists_of_mem_polySpace hproj_mem
      have hproj_inner : ∀ u ∈ polySpace N,
          ⟪u, (polySpace N).starProjection W_L2⟫_ℂ = ⟪u, W_L2⟫_ℂ := by
        intro u hu
        have horth : W_L2 - (polySpace N).starProjection W_L2 ∈ (polySpace N)ᗮ :=
          Submodule.sub_starProjection_mem_orthogonal W_L2
        have h0' := (Submodule.mem_orthogonal _ _).mp horth u hu
        rw [inner_sub_right] at h0'
        exact (sub_eq_zero.mp h0').symm
      have hpN_zero : ∫ ww : S2, polyFun pN ww ∂sphereMeasure = 0 := by
        have h1 : ⟪polyL2 1, polyL2 pN⟫_ℂ = 0 := by
          rw [hpN_eq, hproj_inner (polyL2 1) (mem_polySpace (by simp)), hW_mean]
        rw [inner_polyL2, spherePair] at h1
        simpa [polyFun] using h1
      have hgap := poly_zero_mean_gap hμ pN hpN_zero
      obtain ⟨qN, hqN_deg, hqN_eq⟩ := exists_laplacian_polyFun pN
      have hq_inner : ⟪polyL2 qN, polyL2 pN⟫_ℂ = ⟪polyL2 qN, W_L2⟫_ℂ := by
        rw [hpN_eq]
        exact hproj_inner (polyL2 qN) (mem_polySpace (hqN_deg.trans hpN_deg))
      have hlhs : ⟪polyL2 qN, polyL2 pN⟫_ℂ =
          -∑ ii : Fin 3, ((∫ ww : S2, ‖rotD ii (polyFun pN) ww‖ ^ 2 ∂sphereMeasure : ℝ) : ℂ) := by
        rw [inner_polyL2, ← hqN_eq, spherePair_laplacian (contDiff_polyFun pN) (contDiff_polyFun pN)]
        congr 1
        refine Finset.sum_congr rfl fun ii _ => spherePair_self _
      have hrhs : ⟪polyL2 qN, W_L2⟫_ℂ =
          -∑ ii : Fin 3, ∫ ww : S2, rotD ii Wc ww * conj (rotD ii (polyFun pN) ww) ∂sphereMeasure := by
        rw [inner_polyL2_left]
        have hae : (fun ww : S2 => W_L2 ww * conj (polyFun qN ww)) =ᵐ[sphereMeasure]
            fun ww : S2 => ∑ ii : Fin 3,
              Wc ww * rotD ii (fun yy => conj (rotD ii (polyFun pN) yy)) ww := by
          filter_upwards [hW_coe] with ww hww
          rw [hww, ← hqN_eq, sphereLaplacian, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ii _ => ?_
          rw [rotD_conj ii (contDiff_rotD ii (contDiff_polyFun pN)) ww]
        rw [integral_congr_ae hae]
        have hint : ∀ ii : Fin 3, Integrable
            (fun ww : S2 => Wc ww * rotD ii (fun yy => conj (rotD ii (polyFun pN) yy)) ww)
            sphereMeasure := fun ii =>
          integrable_sphere (hWc.continuous.mul
            (contDiff_rotD ii (contDiff_conj (contDiff_rotD ii (contDiff_polyFun pN)))).continuous)
        have hsum_int :
            ∫ ww : S2, (∑ ii : Fin 3,
              Wc ww * rotD ii (fun yy => conj (rotD ii (polyFun pN) yy)) ww) ∂sphereMeasure =
            ∑ ii : Fin 3,
              ∫ ww : S2, Wc ww * rotD ii (fun yy => conj (rotD ii (polyFun pN) yy)) ww
                ∂sphereMeasure := integral_finsetSum _ fun ii _ => hint ii
        rw [hsum_int, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ii _ => ?_
        have hGc1 : ContDiff ℝ 1 (fun yy => conj (rotD ii (polyFun pN) yy)) :=
          (contDiff_conj (contDiff_rotD ii (contDiff_polyFun pN))).of_le
            (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
        have hibp := integral_rotD_mul_c1 ii hWc hGc1
        rw [hibp, neg_neg]
      rw [hlhs, hrhs] at hq_inner
      have hpos_eq :
          ∑ ii : Fin 3, ((∫ ww : S2, ‖rotD ii (polyFun pN) ww‖ ^ 2 ∂sphereMeasure : ℝ) : ℂ) =
          ∑ ii : Fin 3,
            ∫ ww : S2, rotD ii Wc ww * conj (rotD ii (polyFun pN) ww) ∂sphereMeasure :=
        neg_inj.mp hq_inner
      have hre_eq :
          ∑ ii : Fin 3, ∫ ww : S2, ‖rotD ii (polyFun pN) ww‖ ^ 2 ∂sphereMeasure =
          ∑ ii : Fin 3,
            ∫ ww : S2, (rotD ii Wc ww * conj (rotD ii (polyFun pN) ww)).re ∂sphereMeasure := by
        have hre := congrArg Complex.re hpos_eq
        simp only [Fin.sum_univ_three, Complex.add_re, Complex.ofReal_re] at hre
        rw [Fin.sum_univ_three, Fin.sum_univ_three, hre]
        have hcomm : ∀ ii : Fin 3,
            (∫ ww : S2, rotD ii Wc ww * conj (rotD ii (polyFun pN) ww) ∂sphereMeasure).re =
            ∫ ww : S2, (rotD ii Wc ww * conj (rotD ii (polyFun pN) ww)).re ∂sphereMeasure := by
          intro ii
          have hint := integrable_sphere ((continuous_rotD_c1 ii hWc).mul
            (contDiff_conj (contDiff_rotD ii (contDiff_polyFun pN))).continuous)
          exact (Complex.reCLM.integral_comp_comm hint).symm
        rw [hcomm 0, hcomm 1, hcomm 2]
      have hcs :
          ∑ ii : Fin 3, ∫ ww : S2, ‖rotD ii (polyFun pN) ww‖ ^ 2 ∂sphereMeasure ≤
          ∑ ii : Fin 3, ∫ ww : S2, ‖rotD ii Wc ww‖ ^ 2 ∂sphereMeasure := by
        have h2 :
            2 * ∑ ii : Fin 3, ∫ ww : S2, ‖rotD ii (polyFun pN) ww‖ ^ 2 ∂sphereMeasure ≤
            (∑ ii : Fin 3, ∫ ww : S2, ‖rotD ii Wc ww‖ ^ 2 ∂sphereMeasure) +
            ∑ ii : Fin 3, ∫ ww : S2, ‖rotD ii (polyFun pN) ww‖ ^ 2 ∂sphereMeasure := by
          conv_lhs => rw [hre_eq]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun ii _ => ?_
          have hi1 : Integrable (fun ww : S2 => ‖rotD ii Wc ww‖ ^ 2) sphereMeasure :=
            integrable_sphere_real ((continuous_rotD_c1 ii hWc).norm.pow 2)
          have hi2 : Integrable (fun ww : S2 => ‖rotD ii (polyFun pN) ww‖ ^ 2) sphereMeasure :=
            integrable_sphere_real ((contDiff_rotD ii (contDiff_polyFun pN)).continuous.norm.pow 2)
          have hi3 : Integrable (fun ww : S2 =>
              2 * (rotD ii Wc ww * conj (rotD ii (polyFun pN) ww)).re) sphereMeasure :=
            (integrable_sphere_real (Complex.continuous_re.comp
              ((continuous_rotD_c1 ii hWc).mul
                (contDiff_conj (contDiff_rotD ii (contDiff_polyFun pN))).continuous))).const_mul 2
          rw [← integral_const_mul, ← integral_add hi1 hi2]
          exact integral_mono hi3 (hi1.add hi2) fun ww => two_mul_re_mul_conj_le _ _
        linarith
      rw [← hpN_eq, norm_polyL2_sq]
      exact hgap.trans hcs
    have htend : Tendsto (fun N => 2 * ‖(polySpace N).starProjection W_L2‖ ^ 2) atTop
        (𝓝 (2 * ‖W_L2‖ ^ 2)) :=
      ((tendsto_proj W_L2).norm.pow 2).const_mul 2
    have hlim := le_of_tendsto htend (Eventually.of_forall hbound)
    rwa [hW_norm, ← hgrad_eq] at hlim

end DynamoLaws
