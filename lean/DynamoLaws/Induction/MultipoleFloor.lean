-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.FluxGradient
public import DynamoLaws.Gubbins.Oblate
public import DynamoLaws.Gubbins.Constraint
public import DynamoLaws.Sphere.Rotation

/-!
# Dirichlet floors for a known zonal spectrum
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal

/-! ### Basic vector algebra and calculus on `E3` -/

private lemma inner_e3 (aa bb : E3) :
    ⟪aa, bb⟫ = aa 0 * bb 0 + aa 1 * bb 1 + aa 2 * bb 2 := by
  have hreal : ∀ a b : ℝ, ⟪a, b⟫ = a * b := by
    intro a b
    calc ⟪a, b⟫ = ⟪a • (1 : ℝ), b • (1 : ℝ)⟫ := by simp
      _ = a * (b * ⟪(1 : ℝ), (1 : ℝ)⟫) := by
        rw [real_inner_smul_left, real_inner_comm, real_inner_smul_left]
      _ = a * b := by rw [real_inner_self_eq_norm_sq]; simp
  rw [PiLp.inner_apply, Fin.sum_univ_three, hreal, hreal, hreal]

private lemma continuous_coord (kk : Fin 3) : Continuous (fun xx : E3 => xx kk) := by
  have h : (fun xx : E3 => xx kk) = ⇑(EuclideanSpace.proj kk) := by
    ext y; simp
  rw [h]
  exact (EuclideanSpace.proj kk).continuous

private lemma contDiff_coord (kk : Fin 3) : ContDiff ℝ 1 (fun xx : E3 => xx kk) := by
  have h : (fun xx : E3 => xx kk) = ⇑(EuclideanSpace.proj kk : E3 →L[ℝ] ℝ) := by
    ext y; simp
  rw [h]
  exact (EuclideanSpace.proj kk : E3 →L[ℝ] ℝ).contDiff

private lemma hasFDerivAt_coord (kk : Fin 3) (xx : E3) :
    HasFDerivAt (fun yy : E3 => yy kk) (EuclideanSpace.proj kk : E3 →L[ℝ] ℝ) xx := by
  have h : (fun xx : E3 => xx kk) = ⇑(EuclideanSpace.proj kk : E3 →L[ℝ] ℝ) := by
    ext y; simp
  rw [h]
  exact (EuclideanSpace.proj kk : E3 →L[ℝ] ℝ).hasFDerivAt

private lemma continuous_smul_sphere (rr : ℝ) : Continuous (fun ww : S2 => rr • (ww : E3)) :=
  continuous_subtypeVal.const_smul rr

private lemma continuous_vec3 {α : Type*} [TopologicalSpace α] {g0 g1 g2 : α → ℝ}
    (h0 : Continuous g0) (h1 : Continuous g1) (h2 : Continuous g2) :
    Continuous (fun a => (!₂[g0 a, g1 a, g2 a] : E3)) := by
  have heq : (fun a => (!₂[g0 a, g1 a, g2 a] : E3)) =
      fun a => g0 a • basisVec 0 + g1 a • basisVec 1 + g2 a • basisVec 2 := by
    funext a; ext k; fin_cases k <;> simp [basisVec]
  rw [heq]
  exact ((h0.smul continuous_const).add (h1.smul continuous_const)).add (h2.smul continuous_const)

private lemma fderiv_eq_inner_gradient {ph : E3 → ℝ} {xx : E3} (hd : DifferentiableAt ℝ ph xx)
    (vv : E3) : fderiv ℝ ph xx vv = ⟪vv, ∇ ph xx⟫ := by
  have hf : HasFDerivAt ph (InnerProductSpace.toDual ℝ E3 (∇ ph xx)) xx :=
    hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt
  rw [hf.fderiv, real_inner_comm]
  simp

private lemma norm_sq_e3 (xx : E3) : ‖xx‖ ^ 2 = xx 0 ^ 2 + xx 1 ^ 2 + xx 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e3]
  ring

private lemma inner_basisVec_right (aa : E3) (ii : Fin 3) : ⟪aa, basisVec ii⟫ = aa ii := by
  fin_cases ii <;> simp [inner_e3, basisVec]

private lemma inner_basisVec_left (aa : E3) (ii : Fin 3) : ⟪basisVec ii, aa⟫ = aa ii := by
  rw [real_inner_comm, inner_basisVec_right]

private lemma azimuthal_apply (xx : E3) : azimuthal xx = !₂[-xx 1, xx 0, 0] := by
  ext k; fin_cases k <;> simp [azimuthal, cross, basisVec]

private lemma continuous_azimuthal : Continuous azimuthal := by
  have h : azimuthal = fun xx : E3 => (!₂[-xx 1, xx 0, 0] : E3) := funext azimuthal_apply
  rw [h]
  exact continuous_vec3 (continuous_coord 1).neg (continuous_coord 0) continuous_const

private lemma continuous_cross {α : Type*} [TopologicalSpace α] {f g : α → E3}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => cross (f a) (g a)) := by
  unfold cross
  exact continuous_vec3
    ((((continuous_coord 1).comp hf).mul ((continuous_coord 2).comp hg)).sub
      (((continuous_coord 2).comp hf).mul ((continuous_coord 1).comp hg)))
    ((((continuous_coord 2).comp hf).mul ((continuous_coord 0).comp hg)).sub
      (((continuous_coord 0).comp hf).mul ((continuous_coord 2).comp hg)))
    ((((continuous_coord 0).comp hf).mul ((continuous_coord 1).comp hg)).sub
      (((continuous_coord 1).comp hf).mul ((continuous_coord 0).comp hg)))

private lemma inner_cross_left (aa bb cc : E3) : ⟪cross aa bb, cc⟫ = ⟪bb, cross cc aa⟫ := by
  simp only [inner_e3, cross, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma cross_self_azimuthal (xx : E3) :
    cross xx (azimuthal xx) = ‖xx‖ ^ 2 • basisVec 2 - xx 2 • xx := by
  ext k; fin_cases k <;> simp [cross, azimuthal_apply, basisVec, norm_sq_e3] <;> ring

private lemma azimuthal_smul (rr : ℝ) (xx : E3) : azimuthal (rr • xx) = rr • azimuthal xx := by
  ext k; fin_cases k <;> simp [azimuthal_apply]

private lemma cross_smul_right (aa bb : E3) (cc : ℝ) :
    cross aa (cc • bb) = cc • cross aa bb := by
  ext k; fin_cases k <;> simp [cross] <;> ring

private lemma cross_smul_left (cc : ℝ) (aa bb : E3) :
    cross (cc • aa) bb = cc • cross aa bb := by
  ext k; fin_cases k <;> simp [cross] <;> ring

/-! ### Rotations about the polar axis -/

private lemma rotZ_add (tt : ℝ) (xx yy : E3) : rotZ tt (xx + yy) = rotZ tt xx + rotZ tt yy := by
  ext k; fin_cases k <;> simp [rotZ] <;> ring

private lemma rotZ_smul (tt cc : ℝ) (xx : E3) : rotZ tt (cc • xx) = cc • rotZ tt xx := by
  ext k; fin_cases k <;> simp [rotZ] <;> ring

private lemma rotZ_neg_rotZ (tt : ℝ) (xx : E3) : rotZ (-tt) (rotZ tt xx) = xx := by
  ext k; fin_cases k <;> simp [rotZ, Real.cos_neg, Real.sin_neg]
  · calc Real.cos tt * (Real.cos tt * xx 0 - Real.sin tt * xx 1) +
          Real.sin tt * (Real.sin tt * xx 0 + Real.cos tt * xx 1)
        = (Real.cos tt ^ 2 + Real.sin tt ^ 2) * xx 0 := by ring
      _ = xx 0 := by rw [Real.cos_sq_add_sin_sq]; ring
  · calc -(Real.sin tt * (Real.cos tt * xx 0 - Real.sin tt * xx 1)) +
          Real.cos tt * (Real.sin tt * xx 0 + Real.cos tt * xx 1)
        = (Real.sin tt ^ 2 + Real.cos tt ^ 2) * xx 1 := by ring
      _ = xx 1 := by rw [Real.sin_sq_add_cos_sq]; ring

private lemma rotZ_rotZ_neg (tt : ℝ) (xx : E3) : rotZ tt (rotZ (-tt) xx) = xx := by
  simpa using rotZ_neg_rotZ (-tt) xx

private def rotZEquiv (tt : ℝ) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := rotZ tt
  map_add' := rotZ_add tt
  map_smul' := rotZ_smul tt
  invFun := rotZ (-tt)
  left_inv := rotZ_neg_rotZ tt
  right_inv := rotZ_rotZ_neg tt
  norm_map' := norm_rotZ tt

private lemma inner_rotZ_neg_left (tt : ℝ) (xx yy : E3) :
    ⟪rotZ (-tt) xx, yy⟫ = ⟪xx, rotZ tt yy⟫ := by
  rw [← (rotZEquiv tt).inner_map_map (rotZ (-tt) xx) yy]
  change ⟪rotZ tt (rotZ (-tt) xx), rotZ tt yy⟫ = ⟪xx, rotZ tt yy⟫
  rw [rotZ_rotZ_neg]

private lemma rotZ_basisVec_two (tt : ℝ) : rotZ tt (basisVec 2) = basisVec 2 := by
  ext k; fin_cases k <;> simp [rotZ, basisVec]

private lemma rotZ_apply_two (tt : ℝ) (xx : E3) : rotZ tt xx 2 = xx 2 := by
  simp [rotZ]

private lemma continuous_rotZ_uncurry : Continuous (fun p : ℝ × E3 => rotZ p.1 p.2) := by
  unfold rotZ
  exact continuous_vec3
    (((Real.continuous_cos.comp continuous_fst).mul ((continuous_coord 0).comp continuous_snd)).sub
      ((Real.continuous_sin.comp continuous_fst).mul ((continuous_coord 1).comp continuous_snd)))
    (((Real.continuous_sin.comp continuous_fst).mul ((continuous_coord 0).comp continuous_snd)).add
      ((Real.continuous_cos.comp continuous_fst).mul ((continuous_coord 1).comp continuous_snd)))
    ((continuous_coord 2).comp continuous_snd)

private lemma continuous_rotS_uncurry : Continuous (fun p : ℝ × S2 => rotS p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_rotZ_uncurry.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))

private def rotSHomeo (tt : ℝ) : S2 ≃ₜ S2 where
  toFun := rotS tt
  invFun := rotS (-tt)
  left_inv ww := Subtype.ext (rotZ_neg_rotZ tt ww)
  right_inv ww := Subtype.ext (rotZ_rotZ_neg tt ww)
  continuous_toFun := continuous_rotS_uncurry.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_rotS_uncurry.comp (continuous_const.prodMk continuous_id)

/-! ### Sphere measure, polar coordinates, and rotational invariance -/

private lemma finrank_E3 : Module.finrank ℝ E3 = 3 := by
  simp [E3]

private lemma sphereMeasure_real_univ : sphereMeasure.real (univ : Set S2) = 4 * Real.pi := by
  rw [Measure.real_def, sphereMeasure, Measure.toSphere_apply_univ, finrank_E3,
    EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp
  ring

private lemma integral_volumeIoiPow_two (g : ℝ → ℝ) :
    ∫ r : Ioi (0 : ℝ), g r ∂(Measure.volumeIoiPow 2) =
      ∫ r in Ioi (0 : ℝ), r ^ 2 * g r := by
  rw [Measure.volumeIoiPow,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (by filter_upwards with r; finiteness)]
  rw [← integral_subtype_comap measurableSet_Ioi (fun r : ℝ => r ^ 2 * g r)]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have hr : 0 ≤ (r : ℝ) := le_of_lt r.2
  simp [smul_eq_mul, ENNReal.toReal_ofReal (pow_nonneg hr 2), Real.norm_of_nonneg hr, hr]

private lemma integrable_volumeIoiPow_two {g : ℝ → ℝ}
    (h : Integrable (fun r : Ioi (0 : ℝ) => g r) (Measure.volumeIoiPow 2)) :
    IntegrableOn (fun r => r ^ 2 * g r) (Ioi 0) := by
  rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (by filter_upwards with r; finiteness)] at h
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  refine h.congr (Eventually.of_forall fun r => ?_)
  have hr : 0 ≤ (r : ℝ) := le_of_lt r.2
  simp [smul_eq_mul, ENNReal.toReal_ofReal (pow_nonneg hr 2), Real.norm_of_nonneg hr, hr]

private lemma integral_polar_eq {f : E3 → ℝ} (hf : Integrable f) :
    IntegrableOn (fun r : ℝ => r ^ 2 * ∫ ww : S2, f (r • (ww : E3)) ∂sphereMeasure) (Ioi 0) ∧
    ∫ x : E3, f x = ∫ r in Ioi (0 : ℝ), r ^ 2 * ∫ ww : S2, f (r • (ww : E3)) ∂sphereMeasure := by
  let Φ := homeomorphUnitSphereProd E3
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by rw [finrank_E3]
  have mp : MeasurePreserving Φ ((volume : Measure E3).comap Subtype.val)
      (sphereMeasure.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) :=
    Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E3)
  have mp_symm : MeasurePreserving Φ.symm
      (sphereMeasure.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)))
      ((volume : Measure E3).comap Subtype.val) :=
    mp.symm Φ.toMeasurableEquiv
  have hcompl_meas : MeasurableSet ({(0 : E3)}ᶜ : Set E3) := (measurableSet_singleton (0 : E3)).compl
  have hf_sub : Integrable (fun x : ({(0 : E3)}ᶜ : Set E3) => f x)
      ((volume : Measure E3).comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hcompl_meas).mp hf.integrableOn
  have hf_prod : Integrable (fun p : S2 × Ioi (0 : ℝ) => f ((p.2 : ℝ) • (p.1 : E3)))
      (sphereMeasure.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    have h1 := (mp_symm.integrable_comp_emb Φ.symm.toMeasurableEquiv.measurableEmbedding).mpr hf_sub
    refine h1.congr (ae_of_all _ fun p => ?_)
    simp [Φ, homeomorphUnitSphereProd_symm_apply_coe]
  have hint_r : Integrable (fun r : Ioi (0 : ℝ) => ∫ ww : S2, f ((r : ℝ) • (ww : E3)) ∂sphereMeasure)
      (Measure.volumeIoiPow 2) := by
    rw [← hdim]
    exact hf_prod.integral_prod_right
  have hint_Ioi : IntegrableOn
      (fun r : ℝ => r ^ 2 * ∫ ww : S2, f (r • (ww : E3)) ∂sphereMeasure) (Ioi 0) :=
    integrable_volumeIoiPow_two (g := fun r => ∫ ww : S2, f (r • (ww : E3)) ∂sphereMeasure) hint_r
  refine ⟨hint_Ioi, ?_⟩
  have h_compl : ∫ x : E3, f x = ∫ x in ({(0 : E3)}ᶜ : Set E3), f x := by
    have hadd := integral_add_compl (measurableSet_singleton (0 : E3)) hf
    have hzero : ∫ x in ({(0 : E3)} : Set E3), f x = 0 := by
      simp [Measure.restrict_eq_zero.mpr (measure_singleton (0 : E3))]
    linarith
  rw [h_compl, ← integral_subtype_comap hcompl_meas f]
  have h_comp : ∫ x : ({(0 : E3)}ᶜ : Set E3), f x ∂((volume : Measure E3).comap Subtype.val) =
      ∫ p : S2 × Ioi (0 : ℝ), f ((p.2 : ℝ) • (p.1 : E3))
        ∂(sphereMeasure.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    rw [← mp_symm.integral_comp Φ.symm.toMeasurableEquiv.measurableEmbedding]
    congr 1
  rw [h_comp, integral_prod_symm _ hf_prod, hdim]
  exact integral_volumeIoiPow_two (fun r => ∫ ww : S2, f (r • (ww : E3)) ∂sphereMeasure)

/-! ### Continuity of spherical averages -/

private lemma continuous_integral_sphere {F : ℝ → S2 → ℝ}
    (hF : Continuous (fun p : ℝ × S2 => F p.1 p.2)) :
    Continuous (fun rr : ℝ => ∫ ww : S2, F rr ww ∂sphereMeasure) := by
  rw [continuous_iff_continuousAt]
  intro r0
  have hK : IsCompact (Metric.closedBall r0 1 ×ˢ (univ : Set S2)) :=
    (isCompact_closedBall r0 1).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · exact Eventually.of_forall fun r =>
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds r0 zero_lt_one] with r hr
    exact ae_of_all _ fun ww => hC (r, ww) ⟨Metric.ball_subset_closedBall hr, mem_univ _⟩
  · exact ae_of_all _ fun ww => (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

/-! ### 1D du Bois-Reymond lemma via continuous tent test functions -/

private lemma intervalIntegral_zero_of_forall {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ uIcc a b, f x = 0) : ∫ x in a..b, f x = 0 :=
  intervalIntegral.integral_zero_ae (ae_of_all _ fun _ hx => h _ (uIoc_subset_uIcc hx))

private def tent (aa ep x : ℝ) : ℝ := ep⁻¹ * max (1 - |x - aa| / ep) 0

private lemma continuous_tent (aa ep : ℝ) : Continuous (tent aa ep) := by
  unfold tent
  exact continuous_const.mul
    ((continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const ep)).max
      continuous_const)

private lemma tent_nonneg {aa ep : ℝ} (hep : 0 < ep) (x : ℝ) : 0 ≤ tent aa ep x :=
  mul_nonneg (inv_nonneg.mpr hep.le) (le_max_right _ _)

private lemma tent_eq_zero_of_abs_ge {aa ep x : ℝ} (hep : 0 < ep) (h : ep ≤ |x - aa|) :
    tent aa ep x = 0 := by
  unfold tent
  have h1 : 1 ≤ |x - aa| / ep := (one_le_div hep).mpr h
  have h2 : 1 - |x - aa| / ep ≤ 0 := by linarith
  rw [max_eq_right h2, mul_zero]

private lemma integral_tent {aa ep : ℝ} (hep : 0 < ep) :
    ∫ x in (aa - ep)..(aa + ep), tent aa ep x = 1 := by
  have hcont : Continuous (tent aa ep) := continuous_tent aa ep
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (aa - ep) aa) (hcont.intervalIntegrable aa (aa + ep))]
  have hL : ∫ x in (aa - ep)..aa, tent aa ep x = 1 / 2 := by
    have hcongr : EqOn (tent aa ep) (fun x => (ep ^ 2)⁻¹ * (x - (aa - ep))) (uIcc (aa - ep) aa) := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      have habs : |x - aa| = aa - x := by rw [abs_of_nonpos (by linarith [hx.2])]; ring
      have hpos : 0 ≤ 1 - |x - aa| / ep := by
        rw [habs, sub_nonneg, div_le_one hep]; linarith [hx.1]
      unfold tent
      rw [max_eq_left hpos, habs]
      field_simp [hep.ne']
      ring
    rw [intervalIntegral.integral_congr hcongr]
    let F1 : ℝ → ℝ := fun x => (2 * ep ^ 2)⁻¹ * (x - (aa - ep)) ^ 2
    have hF1 : ∀ x ∈ uIcc (aa - ep) aa, HasDerivAt F1 ((ep ^ 2)⁻¹ * (x - (aa - ep))) x := by
      intro x _
      have hd : HasDerivAt (fun t => (t - (aa - ep)) ^ 2) (2 * (x - (aa - ep))) x := by
        have h1 : HasDerivAt (fun t => t - (aa - ep)) 1 x := (hasDerivAt_id x).sub_const _
        have h2 := h1.fun_mul h1
        convert h2 using 1
        · ext t; ring
        · ring
      convert hd.const_mul (2 * ep ^ 2)⁻¹ using 1
      field_simp [hep.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF1
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
    dsimp only [F1]
    field_simp [hep.ne']
    ring
  have hR : ∫ x in aa..(aa + ep), tent aa ep x = 1 / 2 := by
    have hcongr : EqOn (tent aa ep) (fun x => (ep ^ 2)⁻¹ * (aa + ep - x)) (uIcc aa (aa + ep)) := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      have habs : |x - aa| = x - aa := abs_of_nonneg (by linarith [hx.1])
      have hpos : 0 ≤ 1 - |x - aa| / ep := by
        rw [habs, sub_nonneg, div_le_one hep]; linarith [hx.2]
      unfold tent
      rw [max_eq_left hpos, habs]
      field_simp [hep.ne']
      ring
    rw [intervalIntegral.integral_congr hcongr]
    let F2 : ℝ → ℝ := fun x => -(2 * ep ^ 2)⁻¹ * (aa + ep - x) ^ 2
    have hF2 : ∀ x ∈ uIcc aa (aa + ep), HasDerivAt F2 ((ep ^ 2)⁻¹ * (aa + ep - x)) x := by
      intro x _
      have hd : HasDerivAt (fun t => (aa + ep - t) ^ 2) (-2 * (aa + ep - x)) x := by
        have h1 : HasDerivAt (fun t => aa + ep - t) (-1) x := (hasDerivAt_id x).const_sub _
        have h2 := h1.fun_mul h1
        convert h2 using 1
        · ext t; ring
        · ring
      convert hd.const_mul (-(2 * ep ^ 2)⁻¹) using 1
      field_simp [hep.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF2
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
    dsimp only [F2]
    field_simp [hep.ne']
    ring
  rw [hL, hR]; norm_num

private lemma tendsto_integral_tent_mul {RR aa : ℝ} {ww : ℝ → ℝ} (haa : RR < aa)
    (hw : ContinuousOn ww (Ioi RR)) :
    Tendsto (fun ep => ∫ x in (aa - ep)..(aa + ep), tent aa ep x * ww x) (𝓝[>] 0) (𝓝 (ww aa)) := by
  rw [Metric.tendsto_nhds]
  intro de hde
  have hcontAt : ContinuousAt ww aa := hw.continuousAt (isOpen_Ioi.mem_nhds haa)
  rw [Metric.continuousAt_iff] at hcontAt
  obtain ⟨et, het, hball⟩ := hcontAt (de / 2) (half_pos hde)
  let et0 := min et (aa - RR) / 2
  have het0 : 0 < et0 := by positivity
  filter_upwards [Ioo_mem_nhdsGT het0] with ep hep
  have hep_pos : 0 < ep := hep.1
  have hep_lt_et : ep < et := lt_of_lt_of_le hep.2 (by dsimp [et0]; linarith [min_le_left et (aa - RR)])
  have hep_lt_aR : ep < aa - RR :=
    lt_of_lt_of_le hep.2 (by dsimp [et0]; linarith [min_le_right et (aa - RR)])
  have hsub : uIcc (aa - ep) (aa + ep) ⊆ Ioi RR := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact lt_of_lt_of_le (by linarith) hx.1
  have hint1 : IntervalIntegrable (fun x => tent aa ep x * ww x) volume (aa - ep) (aa + ep) :=
    ((continuous_tent aa ep).continuousOn.mul (hw.mono hsub)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun x => tent aa ep x * ww aa) volume (aa - ep) (aa + ep) :=
    ((continuous_tent aa ep).mul continuous_const).intervalIntegrable _ _
  have hdiff : (∫ x in (aa - ep)..(aa + ep), tent aa ep x * ww x) - ww aa =
      ∫ x in (aa - ep)..(aa + ep), tent aa ep x * (ww x - ww aa) := by
    have hconst : ww aa = ∫ x in (aa - ep)..(aa + ep), tent aa ep x * ww aa := by
      rw [intervalIntegral.integral_mul_const, integral_tent hep_pos, one_mul]
    conv_lhs => rw [hconst]
    rw [← intervalIntegral.integral_sub hint1 hint2]
    congr 1; ext x; ring
  rw [Real.dist_eq, hdiff]
  have hle1 : |∫ x in (aa - ep)..(aa + ep), tent aa ep x * (ww x - ww aa)| ≤
      ∫ x in (aa - ep)..(aa + ep), |tent aa ep x * (ww x - ww aa)| :=
    intervalIntegral.abs_integral_le_integral_abs (by linarith)
  have hle2 : ∫ x in (aa - ep)..(aa + ep), |tent aa ep x * (ww x - ww aa)| ≤
      ∫ x in (aa - ep)..(aa + ep), tent aa ep x * (de / 2) := by
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ ?_
    · exact (((continuous_tent aa ep).continuousOn.mul
        ((hw.mono hsub).sub continuousOn_const)).abs).intervalIntegrable
    · exact ((continuous_tent aa ep).mul continuous_const).intervalIntegrable _ _
    · intro x hx
      rw [abs_mul, abs_of_nonneg (tent_nonneg hep_pos x)]
      refine mul_le_mul_of_nonneg_left ?_ (tent_nonneg hep_pos x)
      have hdist : dist x aa < et := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2]
      exact (hball hdist).le
  have hval : ∫ x in (aa - ep)..(aa + ep), tent aa ep x * (de / 2) = de / 2 := by
    rw [intervalIntegral.integral_mul_const, integral_tent hep_pos, one_mul]
  linarith

private lemma duBoisReymond_zero {RR : ℝ} {ww : ℝ → ℝ}
    (hw : ContinuousOn ww (Ioi RR))
    (hdist : ∀ th : ℝ → ℝ, ContDiff ℝ 1 th → HasCompactSupport th → (∀ r ≤ RR, th r = 0) →
      ∫ r in Ioi RR, deriv th r * ww r = 0) :
    ∀ a ∈ Ioi RR, ∀ b ∈ Ioi RR, ww a = ww b := by
  have hlt : ∀ a b, RR < a → a < b → ww a = ww b := by
    intro a b ha hab
    let ep0 : ℝ := min (a - RR) ((b - a) / 2) / 2
    have hep0 : 0 < ep0 := by positivity
    have heq_ev : ∀ᶠ ep in 𝓝[>] (0 : ℝ),
        (∫ x in (a - ep)..(a + ep), tent a ep x * ww x) =
          ∫ x in (b - ep)..(b + ep), tent b ep x * ww x := by
      filter_upwards [Ioo_mem_nhdsGT hep0] with ep hep
      have hep_pos : 0 < ep := hep.1
      have h1 : RR < a - ep := by
        have h3 : ep < min (a - RR) ((b - a) / 2) / 2 := hep.2
        linarith [min_le_left (a - RR) ((b - a) / 2)]
      have h2 : a + ep < b - ep := by
        have h3 : ep < min (a - RR) ((b - a) / 2) / 2 := hep.2
        linarith [min_le_right (a - RR) ((b - a) / 2)]
      let ff : ℝ → ℝ := fun x => tent a ep x - tent b ep x
      have hff_cont : Continuous ff := (continuous_tent a ep).sub (continuous_tent b ep)
      let th : ℝ → ℝ := fun x => ∫ t in (a - ep)..x, ff t
      have hth_deriv : ∀ x, HasDerivAt th (ff x) x := fun x =>
        intervalIntegral.integral_hasDerivAt_right (hff_cont.intervalIntegrable _ _)
          hff_cont.stronglyMeasurable.stronglyMeasurableAtFilter hff_cont.continuousAt
      have hth_cd : ContDiff ℝ 1 th :=
        contDiff_one_iff_deriv.mpr ⟨fun x => (hth_deriv x).differentiableAt, by
          have : deriv th = ff := funext fun x => (hth_deriv x).deriv
          rw [this]; exact hff_cont⟩
      have hff_zero_le : ∀ x ≤ a - ep, ff x = 0 := by
        intro x hx
        have ha0 : tent a ep x = 0 :=
          tent_eq_zero_of_abs_ge hep_pos (by rw [abs_of_nonpos (by linarith)]; linarith)
        have hb0 : tent b ep x = 0 :=
          tent_eq_zero_of_abs_ge hep_pos (by rw [abs_of_nonpos (by linarith)]; linarith)
        simp [ff, ha0, hb0]
      have hff_zero_ge : ∀ x, b + ep ≤ x → ff x = 0 := by
        intro x hx
        have ha0 : tent a ep x = 0 :=
          tent_eq_zero_of_abs_ge hep_pos (by rw [abs_of_nonneg (by linarith)]; linarith)
        have hb0 : tent b ep x = 0 :=
          tent_eq_zero_of_abs_ge hep_pos (by rw [abs_of_nonneg (by linarith)]; linarith)
        simp [ff, ha0, hb0]
      have hth_le : ∀ x ≤ a - ep, th x = 0 := by
        intro x hx
        change ∫ t in (a - ep)..x, ff t = 0
        refine intervalIntegral_zero_of_forall fun t ht => ?_
        rw [uIcc_of_ge hx] at ht
        exact hff_zero_le t ht.2
      have hta_eq : ∫ t in (a - ep)..(b + ep), tent a ep t = 1 := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((continuous_tent a ep).intervalIntegrable (a - ep) (a + ep))
          ((continuous_tent a ep).intervalIntegrable (a + ep) (b + ep))]
        have hzero : ∫ t in (a + ep)..(b + ep), tent a ep t = 0 := by
          refine intervalIntegral_zero_of_forall fun t ht => ?_
          rw [uIcc_of_le (by linarith)] at ht
          exact tent_eq_zero_of_abs_ge hep_pos (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
        rw [integral_tent hep_pos, hzero, add_zero]
      have htb_eq : ∫ t in (a - ep)..(b + ep), tent b ep t = 1 := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((continuous_tent b ep).intervalIntegrable (a - ep) (b - ep))
          ((continuous_tent b ep).intervalIntegrable (b - ep) (b + ep))]
        have hzero : ∫ t in (a - ep)..(b - ep), tent b ep t = 0 := by
          refine intervalIntegral_zero_of_forall fun t ht => ?_
          rw [uIcc_of_le (by linarith)] at ht
          exact tent_eq_zero_of_abs_ge hep_pos (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
        rw [hzero, zero_add, integral_tent hep_pos]
      have hth_ge : ∀ x, b + ep ≤ x → th x = 0 := by
        intro x hx
        change ∫ t in (a - ep)..x, ff t = 0
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hff_cont.intervalIntegrable (a - ep) (b + ep))
          (hff_cont.intervalIntegrable (b + ep) x)]
        have hfirst : ∫ t in (a - ep)..(b + ep), ff t = 0 := by
          rw [intervalIntegral.integral_sub ((continuous_tent a ep).intervalIntegrable _ _)
            ((continuous_tent b ep).intervalIntegrable _ _), hta_eq, htb_eq, sub_self]
        have hsecond : ∫ t in (b + ep)..x, ff t = 0 := by
          refine intervalIntegral_zero_of_forall fun t ht => ?_
          rw [uIcc_of_le hx] at ht
          exact hff_zero_ge t ht.1
        rw [hfirst, hsecond, add_zero]
      have hth_supp : HasCompactSupport th := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a - ep) (b := b + ep)) ?_
        intro x hx
        by_contra hnot
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with hlt' | hgt'
        · exact hx (hth_le x hlt'.le)
        · exact hx (hth_ge x hgt'.le)
      have hth_R : ∀ r ≤ RR, th r = 0 := fun r hr => hth_le r (by linarith)
      have h0 := hdist th hth_cd hth_supp hth_R
      have hderiv_eq : ∀ r, deriv th r = ff r := fun r => (hth_deriv r).deriv
      simp_rw [hderiv_eq] at h0
      have hsub_Ioc : Ioc (a - ep) (b + ep) ⊆ Ioi RR := fun x hx => lt_trans h1 hx.1
      have hdiff_zero : ∀ x ∈ Ioi RR \ Ioc (a - ep) (b + ep), ff x * ww x = 0 := by
        intro x ⟨_, hxnot⟩
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hxnot
        rcases hxnot with hle | hgt
        · rw [hff_zero_le x hle, zero_mul]
        · rw [hff_zero_ge x hgt.le, zero_mul]
      have hrestrict : ∫ r in Ioi RR, ff r * ww r = ∫ r in Ioc (a - ep) (b + ep), ff r * ww r :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub_Ioc hdiff_zero
      rw [hrestrict, ← intervalIntegral.integral_of_le (by linarith)] at h0
      have hsub_Icc : uIcc (a - ep) (b + ep) ⊆ Ioi RR := by
        intro x hx; rw [uIcc_of_le (by linarith)] at hx; exact lt_of_lt_of_le h1 hx.1
      have hw_sub : ContinuousOn ww (uIcc (a - ep) (b + ep)) := hw.mono hsub_Icc
      have ha_int : IntervalIntegrable (fun x => tent a ep x * ww x) volume (a - ep) (b + ep) :=
        ((continuous_tent a ep).continuousOn.mul hw_sub).intervalIntegrable
      have hb_int : IntervalIntegrable (fun x => tent b ep x * ww x) volume (a - ep) (b + ep) :=
        ((continuous_tent b ep).continuousOn.mul hw_sub).intervalIntegrable
      have hsplit : ∫ r in (a - ep)..(b + ep), ff r * ww r =
          (∫ r in (a - ep)..(b + ep), tent a ep r * ww r) -
            ∫ r in (a - ep)..(b + ep), tent b ep r * ww r := by
        rw [← intervalIntegral.integral_sub ha_int hb_int]
        congr 1; ext r; simp [ff]; ring
      rw [hsplit] at h0
      have ha_trim : ∫ r in (a - ep)..(b + ep), tent a ep r * ww r =
          ∫ r in (a - ep)..(a + ep), tent a ep r * ww r := by
        have hsub1 : uIcc (a - ep) (a + ep) ⊆ Ioi RR := fun x hx => by
          rw [uIcc_of_le (by linarith)] at hx; exact lt_of_lt_of_le h1 hx.1
        have hsub2 : uIcc (a + ep) (b + ep) ⊆ Ioi RR := fun x hx => by
          rw [uIcc_of_le (by linarith)] at hx; exact lt_of_lt_of_le (by linarith) hx.1
        rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (f := fun r => tent a ep r * ww r)
          (((continuous_tent a ep).continuousOn.mul (hw.mono hsub1)).intervalIntegrable)
          (((continuous_tent a ep).continuousOn.mul (hw.mono hsub2)).intervalIntegrable)]
        have hz : ∫ r in (a + ep)..(b + ep), tent a ep r * ww r = 0 := by
          refine intervalIntegral_zero_of_forall fun r hr => ?_
          rw [uIcc_of_le (by linarith)] at hr
          rw [tent_eq_zero_of_abs_ge hep_pos (by rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.1]),
            zero_mul]
        rw [hz, add_zero]
      have hb_trim : ∫ r in (a - ep)..(b + ep), tent b ep r * ww r =
          ∫ r in (b - ep)..(b + ep), tent b ep r * ww r := by
        have hsub1 : uIcc (a - ep) (b - ep) ⊆ Ioi RR := fun x hx => by
          rw [uIcc_of_le (by linarith)] at hx; exact lt_of_lt_of_le h1 hx.1
        have hsub2 : uIcc (b - ep) (b + ep) ⊆ Ioi RR := fun x hx => by
          rw [uIcc_of_le (by linarith)] at hx; exact lt_of_lt_of_le (by linarith) hx.1
        rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (f := fun r => tent b ep r * ww r)
          (((continuous_tent b ep).continuousOn.mul (hw.mono hsub1)).intervalIntegrable)
          (((continuous_tent b ep).continuousOn.mul (hw.mono hsub2)).intervalIntegrable)]
        have hz : ∫ r in (a - ep)..(b - ep), tent b ep r * ww r = 0 := by
          refine intervalIntegral_zero_of_forall fun r hr => ?_
          rw [uIcc_of_le (by linarith)] at hr
          rw [tent_eq_zero_of_abs_ge hep_pos (by rw [abs_of_nonpos (by linarith [hr.2])]; linarith [hr.2]),
            zero_mul]
        rw [hz, zero_add]
      rw [ha_trim, hb_trim] at h0
      linarith
    have hta := tendsto_integral_tent_mul ha hw
    have htb := tendsto_integral_tent_mul (lt_trans ha hab) hw
    exact tendsto_nhds_unique hta (htb.congr' (heq_ev.mono fun _ h => h.symm))
  intro a ha b hb
  rcases lt_trichotomy a b with h | rfl | h
  · exact hlt a b ha h
  · rfl
  · exact (hlt b a hb h).symm

private lemma duBoisReymond {RR : ℝ} {uu vv : ℝ → ℝ}
    (hu : ContinuousOn uu (Ioi RR)) (hv : ContinuousOn vv (Ioi RR))
    (hdist : ∀ th : ℝ → ℝ, ContDiff ℝ 1 th → HasCompactSupport th → (∀ r ≤ RR, th r = 0) →
      ∫ r in Ioi RR, (deriv th r * uu r + th r * vv r) = 0) :
    ∀ r ∈ Ioi RR, HasDerivAt uu (vv r) r := by
  intro r hr
  have hr' : RR < r := hr
  let a : ℝ := (RR + r) / 2
  have hRa : RR < a := by dsimp [a]; linarith
  have har : a < r := by dsimp [a]; linarith
  let vclip : ℝ → ℝ := fun t => vv (max t a)
  have hvclip_cont : Continuous vclip :=
    hv.comp_continuous (continuous_id.max continuous_const) (fun t => lt_of_lt_of_le hRa (le_max_right t a))
  let VV : ℝ → ℝ := fun t => ∫ s in a..t, vclip s
  have hVV_deriv : ∀ t, HasDerivAt VV (vclip t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hvclip_cont.intervalIntegrable _ _)
      hvclip_cont.stronglyMeasurable.stronglyMeasurableAtFilter hvclip_cont.continuousAt
  have hVV_cont : Continuous VV := continuous_iff_continuousAt.mpr fun t => (hVV_deriv t).continuousAt
  have hdist_sub : ∀ th : ℝ → ℝ, ContDiff ℝ 1 th → HasCompactSupport th → (∀ t ≤ a, th t = 0) →
      ∫ t in Ioi a, deriv th t * (uu t - VV t) = 0 := by
    intro th hth hths htha
    have hthR : ∀ t ≤ RR, th t = 0 := fun t ht => htha t (le_trans ht hRa.le)
    have hderiv_zero_le : ∀ t ≤ a, deriv th t = 0 := by
      intro t ht
      have hcont_d : Continuous (deriv th) := hth.continuous_deriv_one
      have hz_lt : ∀ s < a, deriv th s = 0 := by
        intro s hs
        have hev : th =ᶠ[𝓝 s] 0 := by
          filter_upwards [Iio_mem_nhds hs] with y hy
          exact htha y hy.le
        simpa using hev.deriv_eq
      rcases lt_or_eq_of_le ht with hlt | rfl
      · exact hz_lt t hlt
      · have htend : Tendsto (deriv th) (𝓝[<] a) (𝓝 (deriv th a)) :=
          hcont_d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have htend0 : Tendsto (deriv th) (𝓝[<] a) (𝓝 0) :=
          tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hz_lt s hs).symm)
        exact tendsto_nhds_unique htend htend0
    obtain ⟨M0, hM0⟩ := hths.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let M : ℝ := max (max M0 a) a + 1
    have haM : a < M := by dsimp [M]; linarith [le_max_right (max M0 a) a]
    have hth_ge : ∀ t, M ≤ t → th t = 0 := by
      intro t ht
      by_contra hne
      have hmem : t ∈ Metric.closedBall (0 : ℝ) M0 := hM0 (subset_tsupport th hne)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      have : t ≤ M0 := (le_abs_self t).trans hmem
      have : M0 < M := by
        dsimp [M]
        have := le_max_left M0 a
        have := le_max_left (max M0 a) a
        linarith
      linarith
    have hderiv_ge : ∀ t, M ≤ t → deriv th t = 0 := by
      intro t ht
      have hcont_d : Continuous (deriv th) := hth.continuous_deriv_one
      have hz_gt : ∀ s, M < s → deriv th s = 0 := by
        intro s hs
        have hev : th =ᶠ[𝓝 s] 0 := by
          filter_upwards [Ioi_mem_nhds hs] with y hy
          exact hth_ge y hy.le
        simpa using hev.deriv_eq
      rcases lt_or_eq_of_le ht with hgt | rfl
      · exact hz_gt t hgt
      · have htend : Tendsto (deriv th) (𝓝[>] M) (𝓝 (deriv th M)) :=
          hcont_d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have htend0 : Tendsto (deriv th) (𝓝[>] M) (𝓝 0) :=
          tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hz_gt s hs).symm)
        exact tendsto_nhds_unique htend htend0
    have h0 := hdist th hth hths hthR
    have h_Ioi_eq : ∫ t in Ioi RR, (deriv th t * uu t + th t * vv t) =
        ∫ t in Ioi a, (deriv th t * uu t + th t * vv t) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (Ioi_subset_Ioi hRa.le) fun t ht => ?_
      have htle : t ≤ a := not_lt.mp ht.2
      rw [hderiv_zero_le t htle, htha t htle]; ring
    rw [h_Ioi_eq] at h0
    have h_ibp : ∫ t in Ioi a, (deriv th t * VV t + th t * vclip t) = 0 := by
      have htrim : ∫ t in Ioi a, (deriv th t * VV t + th t * vclip t) =
          ∫ t in Ioc a M, (deriv th t * VV t + th t * vclip t) := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          Ioc_subset_Ioi_self fun t ht => ?_
        have htgt : M < t := by
          have := ht.2; simp only [mem_Ioc, not_and_or, not_lt, not_le] at this
          rcases this with hle | hgt
          · exact absurd ht.1 (not_lt.mpr hle)
          · exact hgt
        rw [hderiv_ge t htgt.le, hth_ge t htgt.le]; ring
      rw [htrim, ← intervalIntegral.integral_of_le haM.le]
      have hprod_deriv : ∀ t ∈ uIcc a M,
          HasDerivAt (fun s => th s * VV s) (deriv th t * VV t + th t * vclip t) t := by
        intro t _
        exact (hth.differentiable one_ne_zero t).hasDerivAt.fun_mul (hVV_deriv t)
      have hint_prod : IntervalIntegrable (fun t => deriv th t * VV t + th t * vclip t) volume a M :=
        (((hth.continuous_deriv_one).mul hVV_cont).add
          (hth.continuous.mul hvclip_cont)).intervalIntegrable a M
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv hint_prod,
        hth_ge M le_rfl, htha a le_rfl]
      ring
    have hv_eq_vclip : ∫ t in Ioi a, (deriv th t * uu t + th t * vv t) =
        ∫ t in Ioi a, (deriv th t * uu t + th t * vclip t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have : max t a = t := max_eq_left (le_of_lt ht)
      simp [vclip, this]
    rw [hv_eq_vclip] at h0
    have hint_A : IntegrableOn (fun t => deriv th t * uu t + th t * vclip t) (Ioi a) := by
      have h1 : IntegrableOn (fun t => deriv th t * uu t + th t * vclip t) (Ioc a M) := by
        have hsub : Icc a M ⊆ Ioi RR := fun t ht => lt_of_lt_of_le hRa ht.1
        have hcont : ContinuousOn (fun t => deriv th t * uu t + th t * vclip t) (Icc a M) :=
          ((hth.continuous_deriv_one).continuousOn.mul (hu.mono hsub)).add
            (hth.continuous.continuousOn.mul hvclip_cont.continuousOn)
        exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
      have hgt : M < t := by
        by_contra hnot
        exact ht.2 ⟨ht.1, not_lt.mp hnot⟩
      rw [hderiv_ge t hgt.le, hth_ge t hgt.le]; ring
    have hint_B : IntegrableOn (fun t => deriv th t * VV t + th t * vclip t) (Ioi a) := by
      have h1 : IntegrableOn (fun t => deriv th t * VV t + th t * vclip t) (Ioc a M) :=
        (((hth.continuous_deriv_one).mul hVV_cont).add
          (hth.continuous.mul hvclip_cont)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
      have hgt : M < t := by
        by_contra hnot
        exact ht.2 ⟨ht.1, not_lt.mp hnot⟩
      rw [hderiv_ge t hgt.le, hth_ge t hgt.le]; ring
    have hsub_int := integral_sub hint_A hint_B
    rw [h0, h_ibp, sub_self] at hsub_int
    have hpt : ∀ t, deriv th t * (uu t - VV t) = (deriv th t * uu t + th t * vclip t) -
        (deriv th t * VV t + th t * vclip t) := fun t => by ring
    simp_rw [hpt]
    exact hsub_int
  have hconst := duBoisReymond_zero
    ((hu.mono (Ioi_subset_Ioi hRa.le)).sub hVV_cont.continuousOn) hdist_sub
  have hev : uu =ᶠ[𝓝 r] (fun t => VV t + (uu r - VV r)) := by
    filter_upwards [isOpen_Ioi.mem_nhds har] with t ht
    have h1 : uu t - VV t = uu r - VV r := hconst t ht r har
    linarith
  have hd : HasDerivAt (fun t => VV t + (uu r - VV r)) (vv r) r := by
    have hv_eq : vclip r = vv r := by simp [vclip, max_eq_left har.le]
    rw [← hv_eq]
    simpa using (hVV_deriv r).add_const (uu r - VV r)
  exact hd.congr_of_eventuallyEq hev

/-! ### Radial test functions and their derivatives -/

private lemma hasFDerivAt_norm_sq_E3 (xx : E3) :
    HasFDerivAt (fun yy : E3 => ‖yy‖ ^ 2) (2 • InnerProductSpace.toDual ℝ E3 xx) xx := by
  have h := (hasStrictFDerivAt_norm_sq xx).hasFDerivAt
  convert h using 1
  ext v; simp

private lemma hasFDerivAt_norm_E3 {xx : E3} (hx : xx ≠ 0) :
    HasFDerivAt (fun yy : E3 => ‖yy‖) (‖xx‖⁻¹ • InnerProductSpace.toDual ℝ E3 xx) xx := by
  have hsq_pos : 0 < ‖xx‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖xx‖ ^ 2))) (‖xx‖ ^ 2) :=
    Real.hasDerivAt_sqrt hsq_pos.ne'
  have hcomp := hsqrt.comp_hasFDerivAt xx (hasFDerivAt_norm_sq_E3 xx)
  convert hcomp using 1
  · ext y; exact (Real.sqrt_sq (norm_nonneg y)).symm
  · ext v
    rw [Real.sqrt_sq (norm_nonneg xx)]
    simp only [_root_.smul_apply, smul_eq_mul, nsmul_eq_mul, InnerProductSpace.toDual_apply_apply]
    have hne : ‖xx‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    push_cast
    field_simp

private lemma deriv_eq_zero_of_eq_zero_le {th : ℝ → ℝ} {RR : ℝ}
    (hth : ContDiff ℝ 1 th) (hzero : ∀ r ≤ RR, th r = 0) {r : ℝ} (hr : r ≤ RR) :
    deriv th r = 0 := by
  have hz_lt : ∀ s < RR, deriv th s = 0 := by
    intro s hs
    have hev : th =ᶠ[𝓝 s] 0 := by
      filter_upwards [Iio_mem_nhds hs] with y hy
      exact hzero y hy.le
    simpa using hev.deriv_eq
  rcases lt_or_eq_of_le hr with hlt | heq
  · exact hz_lt r hlt
  · rw [heq]
    have htend : Tendsto (deriv th) (𝓝[<] RR) (𝓝 (deriv th RR)) :=
      (hth.continuous_deriv_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend0 : Tendsto (deriv th) (𝓝[<] RR) (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hz_lt s hs).symm)
    exact tendsto_nhds_unique htend htend0

private lemma hasFDerivAt_radialComp {th : ℝ → ℝ} {RR : ℝ} (hR : 0 < RR)
    (hth : ContDiff ℝ 1 th) (hzero : ∀ r ≤ RR, th r = 0) (xx : E3) :
    HasFDerivAt (fun yy : E3 => th ‖yy‖)
      (if xx = 0 then 0 else (deriv th ‖xx‖ / ‖xx‖) • InnerProductSpace.toDual ℝ E3 xx) xx := by
  by_cases hx : xx = 0
  · subst hx
    simp only [↓reduceIte]
    have hev : (fun yy : E3 => th ‖yy‖) =ᶠ[𝓝 (0 : E3)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E3) hR] with yy hyy
      rw [Metric.mem_ball, dist_zero_right] at hyy
      exact hzero ‖yy‖ hyy.le
    exact (hasFDerivAt_const (0 : ℝ) (0 : E3)).congr_of_eventuallyEq hev
  · simp only [hx, ↓reduceIte]
    have h1 := (hth.differentiable one_ne_zero ‖xx‖).hasDerivAt
    have hcomp := h1.comp_hasFDerivAt xx (hasFDerivAt_norm_E3 hx)
    rw [div_eq_mul_inv, ← smul_smul]
    exact hcomp

private lemma contDiff_radialComp {th : ℝ → ℝ} {RR : ℝ} (hR : 0 < RR)
    (hth : ContDiff ℝ 1 th) (hzero : ∀ r ≤ RR, th r = 0) :
    ContDiff ℝ 1 (fun yy : E3 => th ‖yy‖) := by
  let L : E3 → (E3 →L[ℝ] ℝ) := fun xx =>
    if xx = 0 then 0 else (deriv th ‖xx‖ / ‖xx‖) • InnerProductSpace.toDual ℝ E3 xx
  have hfd : ∀ xx, HasFDerivAt (fun yy : E3 => th ‖yy‖) (L xx) xx :=
    hasFDerivAt_radialComp hR hth hzero
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun xx => (hfd xx).differentiableAt, ?_⟩
  have heq : fderiv ℝ (fun yy : E3 => th ‖yy‖) = L := funext fun xx => (hfd xx).fderiv
  rw [heq, continuous_iff_continuousAt]
  intro xx
  by_cases hx : ‖xx‖ < RR
  · have hev : L =ᶠ[𝓝 xx] fun _ => 0 := by
      have hmem : xx ∈ Metric.ball (0 : E3) RR := by
        rw [Metric.mem_ball, dist_zero_right]; exact hx
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with yy hyy
      rw [Metric.mem_ball, dist_zero_right] at hyy
      dsimp only [L]
      split_ifs with h0
      · rfl
      · rw [deriv_eq_zero_of_eq_zero_le hth hzero hyy.le, zero_div, zero_smul]
    exact continuousAt_const.congr hev.symm
  · have hxne : xx ≠ 0 := by
      intro h0; subst h0; simp at hx; linarith
    have hev : L =ᶠ[𝓝 xx] fun yy => (deriv th ‖yy‖ / ‖yy‖) • InnerProductSpace.toDual ℝ E3 yy := by
      filter_upwards [isOpen_ne.mem_nhds hxne] with yy hyy
      simp [L, hyy]
    have hcont : ContinuousAt (fun yy : E3 => (deriv th ‖yy‖ / ‖yy‖) • InnerProductSpace.toDual ℝ E3 yy) xx := by
      have hc2 : ContinuousAt (fun yy : E3 => InnerProductSpace.toDual ℝ E3 yy) xx :=
        (InnerProductSpace.toDual ℝ E3).continuous.continuousAt
      have hc1 : ContinuousAt (fun yy : E3 => deriv th ‖yy‖ / ‖yy‖) xx :=
        ((hth.continuous_deriv_one).comp continuous_norm).continuousAt.div
          continuous_norm.continuousAt (norm_ne_zero_iff.mpr hxne)
      exact hc1.smul hc2
    exact hcont.congr hev.symm

private lemma const_of_hasDerivAt_zero_Ioi {RR : ℝ} {f : ℝ → ℝ}
    (hf : ∀ r ∈ Ioi RR, HasDerivAt f 0 r) :
    ∀ r1 ∈ Ioi RR, ∀ r2 ∈ Ioi RR, f r1 = f r2 := by
  have hlt : ∀ r1 r2, RR < r1 → r1 < r2 → f r1 = f r2 := by
    intro r1 r2 hr1 h12
    have hcont : ContinuousOn f (Icc r1 r2) := fun x hx =>
      (hf x (lt_of_lt_of_le hr1 hx.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Ioo r1 r2, HasDerivAt f 0 x := fun x hx =>
      hf x (lt_trans hr1 hx.1)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h12 hcont hdiff
    have hne : r2 - r1 ≠ 0 := by linarith
    have hsub0 : f r2 - f r1 = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith
  intro r1 hr1 r2 hr2
  rcases lt_trichotomy r1 r2 with h | rfl | h
  · exact hlt r1 r2 hr1 h
  · rfl
  · exact (hlt r2 r1 hr2 h).symm

/-! ### Vector calculus for products with a scalar function -/

private lemma basisVec_apply (jj ii : Fin 3) : basisVec jj ii = if ii = jj then 1 else 0 := by
  fin_cases jj <;> fin_cases ii <;> simp [basisVec]

private lemma cross_cross_right (xx yy : E3) :
    cross xx (cross yy xx) = ‖xx‖ ^ 2 • yy - ⟪yy, xx⟫ • xx := by
  ext kk
  fin_cases kk <;> simp [cross, inner_e3, norm_sq_e3] <;> ring

private lemma fderiv_comp_proj {FF : E3 → E3} {xx : E3} (hF : DifferentiableAt ℝ FF xx)
    (kk : Fin 3) (vv : E3) :
    (fderiv ℝ FF xx vv) kk = fderiv ℝ (fun yy => FF yy kk) xx vv := by
  have h1 : HasFDerivAt (fun yy => FF yy kk)
      ((EuclideanSpace.proj kk : E3 →L[ℝ] ℝ).comp (fderiv ℝ FF xx)) xx :=
    (hasFDerivAt_coord kk (FF xx)).comp xx hF.hasFDerivAt
  rw [h1.fderiv]
  simp

private lemma gradient_apply {ff : E3 → ℝ} {xx : E3} (hf : DifferentiableAt ℝ ff xx) (ii : Fin 3) :
    (∇ ff xx) ii = fderiv ℝ ff xx (basisVec ii) := by
  rw [fderiv_eq_inner_gradient hf, inner_basisVec_left]

private lemma gradient_mul {ss ff : E3 → ℝ} {xx : E3}
    (hs : DifferentiableAt ℝ ss xx) (hf : DifferentiableAt ℝ ff xx) :
    ∇ (fun yy => ss yy * ff yy) xx = ss xx • ∇ ff xx + ff xx • ∇ ss xx := by
  have hmul := hs.hasFDerivAt.fun_mul hf.hasFDerivAt
  ext ii
  rw [gradient_apply hmul.differentiableAt ii, hmul.fderiv]
  simp [gradient_apply hs ii, gradient_apply hf ii]

private lemma fderiv_smul_apply {ss : E3 → ℝ} {FF : E3 → E3} {xx : E3}
    (hs : DifferentiableAt ℝ ss xx) (hF : DifferentiableAt ℝ FF xx) (jj kk : Fin 3) :
    (fderiv ℝ (fun yy => ss yy • FF yy) xx (basisVec jj)) kk =
      ss xx * (fderiv ℝ FF xx (basisVec jj)) kk + (∇ ss xx) jj * FF xx kk := by
  have h1 := (hs.hasFDerivAt.fun_smul hF.hasFDerivAt).fderiv
  rw [h1, gradient_apply hs jj]
  simp

private lemma curl_smul {ss : E3 → ℝ} {FF : E3 → E3} {xx : E3}
    (hs : DifferentiableAt ℝ ss xx) (hF : DifferentiableAt ℝ FF xx) :
    curl (fun yy => ss yy • FF yy) xx = cross (∇ ss xx) (FF xx) + ss xx • curl FF xx := by
  ext ii
  fin_cases ii <;> simp [curl, cross, fderiv_smul_apply hs hF] <;> ring

/-! ### Homogeneous polynomials and their toroidal fields -/

private lemma differentiable_realPoly (pp : MvPolynomial (Fin 3) ℝ) : Differentiable ℝ (realPoly pp) :=
  (contDiff_realPoly pp).differentiable (by simp)

private lemma contDiff_one_realPoly (pp : MvPolynomial (Fin 3) ℝ) : ContDiff ℝ 1 (realPoly pp) :=
  (contDiff_realPoly pp).of_le (by simp)

private lemma continuous_realPoly (pp : MvPolynomial (Fin 3) ℝ) : Continuous (realPoly pp) :=
  (contDiff_realPoly pp).continuous

private lemma realPoly_smul_vec {ll : ℕ} {pp : MvPolynomial (Fin 3) ℝ} (hp : pp.IsHomogeneous ll)
    (tt : ℝ) (xx : E3) : realPoly pp (tt • xx) = tt ^ ll * realPoly pp xx := by
  simp only [realPoly, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun dd hd => ?_
  have hdeg : ∑ ii : Fin 3, dd ii = ll := by
    have h1 := hp (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
    simpa using h1
  have hprod : (∏ ii : Fin 3, (tt • xx) ii ^ dd ii) = tt ^ ll * ∏ ii : Fin 3, xx ii ^ dd ii := by
    simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

private lemma inner_gradient_self {ll : ℕ} {pp : MvPolynomial (Fin 3) ℝ} (hp : pp.IsHomogeneous ll)
    (xx : E3) : ⟪∇ (realPoly pp) xx, xx⟫ = (ll : ℝ) * realPoly pp xx := by
  have hlin : HasDerivAt (fun tt : ℝ => tt • xx) xx 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const xx
  have hd : HasFDerivAt (realPoly pp) (fderiv ℝ (realPoly pp) xx) ((1 : ℝ) • xx) := by
    rw [one_smul]; exact (differentiable_realPoly pp xx).hasFDerivAt
  have h1 : HasDerivAt (fun tt : ℝ => realPoly pp (tt • xx)) (fderiv ℝ (realPoly pp) xx xx) 1 := by
    have h3 := hd.comp_hasDerivAt 1 hlin
    exact h3
  have h2 : HasDerivAt (fun tt : ℝ => realPoly pp (tt • xx)) ((ll : ℝ) * realPoly pp xx) 1 := by
    have heq : (fun tt : ℝ => realPoly pp (tt • xx)) = fun tt : ℝ => tt ^ ll * realPoly pp xx :=
      funext fun tt => realPoly_smul_vec hp tt xx
    rw [heq]
    simpa using (hasDerivAt_pow ll (1 : ℝ)).mul_const (realPoly pp xx)
  rw [← h1.unique h2, fderiv_eq_inner_gradient (differentiable_realPoly pp xx), real_inner_comm]

private lemma gradient_comp_smul {ff : E3 → ℝ} (hf : Differentiable ℝ ff) (tt : ℝ) (xx : E3) :
    HasGradientAt (fun yy => ff (tt • yy)) (tt • ∇ ff (tt • xx)) xx := by
  have hscale : HasFDerivAt (fun yy : E3 => tt • yy) (tt • ContinuousLinearMap.id ℝ E3) xx :=
    (tt • ContinuousLinearMap.id ℝ E3).hasFDerivAt
  have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hf (tt • xx)).hasGradientAt).comp xx hscale
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h1.congr_fderiv ?_
  ext vv
  simp

private lemma gradient_realPoly_smul {ll : ℕ} {pp : MvPolynomial (Fin 3) ℝ} (hp : pp.IsHomogeneous ll)
    (tt : ℝ) (xx : E3) : tt • ∇ (realPoly pp) (tt • xx) = tt ^ ll • ∇ (realPoly pp) xx := by
  have h1 := gradient_comp_smul (differentiable_realPoly pp) tt xx
  have h2 : HasGradientAt (fun yy => realPoly pp (tt • yy)) (tt ^ ll • ∇ (realPoly pp) xx) xx := by
    have heq : (fun yy : E3 => realPoly pp (tt • yy)) = fun yy : E3 => tt ^ ll * realPoly pp yy :=
      funext fun yy => realPoly_smul_vec hp tt yy
    rw [heq, hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasGradientAt_iff_hasFDerivAt.1 (differentiable_realPoly pp xx).hasGradientAt).const_mul _
  exact h1.unique h2

private lemma continuous_gradient_realPoly (pp : MvPolynomial (Fin 3) ℝ) :
    Continuous (∇ (realPoly pp)) := continuous_gradient (contDiff_one_realPoly pp)

private lemma contDiff_toroidal (pp : MvPolynomial (Fin 3) ℝ) : ContDiff ℝ 1 (toroidal pp) := by
  have h1 : toroidal pp = fun xx =>
      (realPoly (MvPolynomial.pderiv 1 pp) xx * xx 2 - realPoly (MvPolynomial.pderiv 2 pp) xx * xx 1) • basisVec 0
      + (realPoly (MvPolynomial.pderiv 2 pp) xx * xx 0 - realPoly (MvPolynomial.pderiv 0 pp) xx * xx 2) • basisVec 1
      + (realPoly (MvPolynomial.pderiv 0 pp) xx * xx 1 - realPoly (MvPolynomial.pderiv 1 pp) xx * xx 0) • basisVec 2 := by
    funext xx
    ext kk
    fin_cases kk <;> simp [toroidal, cross, gradient_realPoly, basisVec_apply]
  rw [h1]
  have h2 : ∀ ii jj kk ll : Fin 3, ContDiff ℝ 1 (fun xx : E3 =>
      realPoly (MvPolynomial.pderiv ii pp) xx * xx jj - realPoly (MvPolynomial.pderiv kk pp) xx * xx ll) :=
    fun ii jj kk ll => ((contDiff_one_realPoly _).mul (contDiff_coord jj)).sub
      ((contDiff_one_realPoly _).mul (contDiff_coord ll))
  exact (((h2 1 2 2 1).smul contDiff_const).add ((h2 2 0 0 2).smul contDiff_const)).add
    ((h2 0 1 1 0).smul contDiff_const)

/-- Green's identity on the unit sphere: `∮ ∇_S f · ∇_S H = ℓ (ℓ+1) ∮ f H`. -/
private lemma sphere_green {ll : ℕ} {pp : MvPolynomial (Fin 3) ℝ} (hp : pp.IsHomogeneous ll)
    (hh : polyLaplacian pp = 0) {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff) :
    ∫ ww : S2, ⟪cross (∇ ff (ww : E3)) ww, toroidal pp ww⟫ ∂sphereMeasure
      = (ll : ℝ) * (ll + 1) * ∫ ww : S2, ff ww * realPoly pp ww ∂sphereMeasure := by
  have hT := contDiff_toroidal pp
  have hTc : ∀ ii : Fin 3, ContDiff ℝ 1 (fun xx => toroidal pp xx ii) := fun ii =>
    (contDiff_coord ii).comp hT
  have hTd := hT.differentiable one_ne_zero
  have hfT : ∀ ii : Fin 3, ContDiff ℝ 1 (fun xx => ff xx * toroidal pp xx ii) := fun ii => hf.mul (hTc ii)
  have hzero : ∀ ii : Fin 3, ∫ ww : S2, ⟪cross (basisVec ii) ww,
      ∇ (fun xx => ff xx * toroidal pp xx ii) (ww : E3)⟫ ∂sphereMeasure = 0 := by
    intro ii
    have h1 := integral_sphere_toroidal_gradient (MvPolynomial.X ii) (hfT ii) one_pos
    have h2 : ∀ xx : E3, toroidal (MvPolynomial.X ii) xx = cross (basisVec ii) xx := by
      intro xx
      have h3 : ∇ (realPoly (MvPolynomial.X ii)) xx = basisVec ii := by
        ext kk
        rw [gradient_realPoly, basisVec_apply]
        by_cases hk : kk = ii
        · subst hk; simp [realPoly]
        · simp [realPoly, hk, MvPolynomial.pderiv_X_of_ne (Ne.symm hk)]
      rw [toroidal, h3]
    simpa only [one_smul, h2] using h1
  have hcont : ∀ ii : Fin 3, Continuous (fun ww : S2 => ⟪cross (basisVec ii) (ww : E3),
      ∇ (fun xx => ff xx * toroidal pp xx ii) (ww : E3)⟫) := fun ii =>
    (continuous_cross continuous_const continuous_subtypeVal).inner
      ((continuous_gradient (hfT ii)).comp continuous_subtypeVal)
  have hpt : ∀ ww : S2, ∑ ii : Fin 3, ⟪cross (basisVec ii) (ww : E3),
      ∇ (fun xx => ff xx * toroidal pp xx ii) (ww : E3)⟫
      = (ll : ℝ) * (ll + 1) * (ff ww * realPoly pp ww)
        - ⟪cross (∇ ff (ww : E3)) ww, toroidal pp ww⟫ := by
    intro ww
    have h1 : ⟪(ww : E3), curl (toroidal pp) ww⟫ = (ll : ℝ) * (ll + 1) * realPoly pp ww := by
      rw [curl_toroidal hp hh, real_inner_smul_right, real_inner_comm, inner_gradient_self hp]
      ring
    have h2 : ∀ ii : Fin 3, ∇ (fun xx => ff xx * toroidal pp xx ii) (ww : E3)
        = ff ww • ∇ (fun xx => toroidal pp xx ii) (ww : E3) + toroidal pp ww ii • ∇ ff (ww : E3) :=
      fun ii => gradient_mul (hf.differentiable one_ne_zero _) ((hTc ii).differentiable one_ne_zero _)
    have h3 : ∀ ii jj : Fin 3, (∇ (fun xx => toroidal pp xx ii) (ww : E3)) jj
        = (fderiv ℝ (toroidal pp) ww (basisVec jj)) ii := by
      intro ii jj
      rw [gradient_apply ((hTc ii).differentiable one_ne_zero _), fderiv_comp_proj (hTd _)]
    simp only [inner_e3, curl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h1
    simp only [Fin.sum_univ_three, h2, inner_e3, cross, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h3,
      basisVec_apply]
    simp
    linear_combination (ff ww) * h1
  have hsum : ∫ ww : S2, ∑ ii : Fin 3, ⟪cross (basisVec ii) (ww : E3),
      ∇ (fun xx => ff xx * toroidal pp xx ii) (ww : E3)⟫ ∂sphereMeasure = 0 := by
    rw [integral_finsetSum Finset.univ fun ii _ =>
      (hcont ii).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    exact Finset.sum_eq_zero fun ii _ => hzero ii
  simp_rw [hpt] at hsum
  have hc1 : Continuous (fun ww : S2 => (ll : ℝ) * (ll + 1) * (ff ww * realPoly pp ww)) :=
    continuous_const.mul ((hf.continuous.comp continuous_subtypeVal).mul
      ((continuous_realPoly pp).comp continuous_subtypeVal))
  have hc2 : Continuous (fun ww : S2 => ⟪cross (∇ ff (ww : E3)) ww, toroidal pp ww⟫) :=
    (continuous_cross ((continuous_gradient hf).comp continuous_subtypeVal) continuous_subtypeVal).inner
      (hT.continuous.comp continuous_subtypeVal)
  rw [integral_sub (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_const_mul] at hsum
  linarith

/-! ### Recurrences and norms of the zonal harmonics -/

private lemma desc_succ (NN kk : ℕ) :
    (NN.descFactorial (kk + 1) : ℝ) = ((NN : ℝ) - kk) * (NN.descFactorial kk : ℝ) := by
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  rcases le_or_gt kk NN with hh | hh
  · rw [Nat.cast_sub hh]
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 hh]; simp

private def zonCoef (ll mm : ℕ) : ℝ :=
  (-1 : ℝ) ^ mm * (ll.descFactorial (2 * mm) : ℝ) / (4 ^ mm * (mm.factorial : ℝ) ^ 2)

private lemma zonCoef_eq_zero {ll mm : ℕ} (hh : ll < 2 * mm) : zonCoef ll mm = 0 := by
  simp [zonCoef, Nat.descFactorial_eq_zero_iff_lt.2 hh]

private lemma zonCoef_zero (ll : ℕ) : zonCoef ll 0 = 1 := by simp [zonCoef]

private lemma zonCoef_derivative (nn mm : ℕ) :
    ((nn : ℝ) + 1 - 2 * mm) * zonCoef (nn + 1) mm = ((nn : ℝ) + 1) * zonCoef nn mm := by
  have h1 := desc_succ (nn + 1) (2 * mm)
  rw [Nat.succ_descFactorial_succ] at h1
  push_cast at h1
  unfold zonCoef
  linear_combination (-((-1 : ℝ) ^ mm / (4 ^ mm * (mm.factorial : ℝ) ^ 2))) * h1

private lemma zonCoef_recurrence (nn mm : ℕ) :
    ((nn : ℝ) + 2) * zonCoef (nn + 2) (mm + 1)
      = (2 * nn + 3) * zonCoef (nn + 1) (mm + 1) - (nn + 1) * zonCoef nn mm
        - (nn + 1) * zonCoef nn (mm + 1) := by
  have h2 : ((mm : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (mm.factorial : ℝ) ≠ 0 := by positivity
  have a1 : ((nn + 2).descFactorial (2 * (mm + 1)) : ℝ)
      = ((nn : ℝ) + 2) * ((nn + 1) * (nn.descFactorial (2 * mm) : ℝ)) := by
    rw [show 2 * (mm + 1) = 2 * mm + 1 + 1 by ring, Nat.succ_descFactorial_succ,
      Nat.succ_descFactorial_succ]
    push_cast; ring
  have a2 : ((nn + 1).descFactorial (2 * (mm + 1)) : ℝ)
      = ((nn : ℝ) + 1) * ((nn - 2 * mm) * (nn.descFactorial (2 * mm) : ℝ)) := by
    rw [show 2 * (mm + 1) = 2 * mm + 1 + 1 by ring, Nat.succ_descFactorial_succ, Nat.cast_mul, desc_succ]
    push_cast; ring
  have a3 : (nn.descFactorial (2 * (mm + 1)) : ℝ)
      = ((nn : ℝ) - 2 * mm - 1) * ((nn - 2 * mm) * (nn.descFactorial (2 * mm) : ℝ)) := by
    rw [show 2 * (mm + 1) = 2 * mm + 1 + 1 by ring, desc_succ, desc_succ]
    push_cast; ring
  unfold zonCoef
  rw [a1, a2, a3, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma realPoly_zonalPoly (ll NN : ℕ) (hN : ll / 2 + 1 ≤ NN) (xx : E3) :
    realPoly (zonalPoly ll) xx = ∑ mm ∈ Finset.range NN,
      zonCoef ll mm * ((xx 0 ^ 2 + xx 1 ^ 2) ^ mm * xx 2 ^ (ll - 2 * mm)) := by
  have h1 : realPoly (zonalPoly ll) xx = ∑ mm ∈ Finset.range (ll / 2 + 1),
      zonCoef ll mm * ((xx 0 ^ 2 + xx 1 ^ 2) ^ mm * xx 2 ^ (ll - 2 * mm)) := by
    simp only [realPoly, zonalPoly, map_sum, map_mul, map_pow, map_add, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun mm hm => ?_
    have h2 : 2 * mm ≤ ll := by have := Finset.mem_range.1 hm; omega
    have h3 : ((ll - 2 * mm).factorial : ℝ) * (ll.descFactorial (2 * mm) : ℝ) = ll.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial h2
    have h4 : ((ll - 2 * mm).factorial : ℝ) ≠ 0 := by positivity
    have h5 : (mm.factorial : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc]
    congr 2
    unfold zonCoef
    rw [← h3]
    field_simp
  rw [h1]
  refine Finset.sum_subset (Finset.range_mono hN) fun mm _ hm => ?_
  rw [zonCoef_eq_zero (by have := Finset.mem_range.not.1 hm; omega), zero_mul]

/-- `(n+2) P_{n+2} = (2n+3) x₃ P_{n+1} - (n+1) |x|² P_n`. -/
private lemma zonalPoly_recurrence (nn : ℕ) (xx : E3) :
    ((nn : ℝ) + 2) * realPoly (zonalPoly (nn + 2)) xx
      = (2 * nn + 3) * (xx 2 * realPoly (zonalPoly (nn + 1)) xx)
        - (nn + 1) * (‖xx‖ ^ 2 * realPoly (zonalPoly nn) xx) := by
  have h0 := realPoly_zonalPoly (nn + 2) (nn + 1 + 1) (by omega) xx
  have h1 := realPoly_zonalPoly (nn + 1) (nn + 1 + 1) (by omega) xx
  have h2 := realPoly_zonalPoly nn (nn + 1) (by omega) xx
  have h3 := realPoly_zonalPoly nn (nn + 1 + 1) (by omega) xx
  set ss : ℝ := xx 0 ^ 2 + xx 1 ^ 2 with hss
  have hn : ‖xx‖ ^ 2 = ss + xx 2 ^ 2 := by rw [norm_sq_e3]
  have g1 : xx 2 * realPoly (zonalPoly (nn + 1)) xx = ∑ mm ∈ Finset.range (nn + 1 + 1),
      zonCoef (nn + 1) mm * (ss ^ mm * xx 2 ^ (nn + 2 - 2 * mm)) := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mm _ => ?_
    rcases le_or_gt (2 * mm) (nn + 1) with hm | hm
    · rw [show nn + 2 - 2 * mm = nn + 1 - 2 * mm + 1 by omega]; ring
    · rw [zonCoef_eq_zero hm]; ring
  have g2 : xx 2 ^ 2 * realPoly (zonalPoly nn) xx = ∑ mm ∈ Finset.range (nn + 1 + 1),
      zonCoef nn mm * (ss ^ mm * xx 2 ^ (nn + 2 - 2 * mm)) := by
    rw [h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mm _ => ?_
    rcases le_or_gt (2 * mm) nn with hm | hm
    · rw [show nn + 2 - 2 * mm = nn - 2 * mm + 2 by omega]; ring
    · rw [zonCoef_eq_zero hm]; ring
  have g3 : ss * realPoly (zonalPoly nn) xx = ∑ mm ∈ Finset.range (nn + 1),
      zonCoef nn mm * (ss ^ (mm + 1) * xx 2 ^ (nn + 2 - 2 * (mm + 1))) := by
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mm _ => ?_
    rw [show nn + 2 - 2 * (mm + 1) = nn - 2 * mm by omega]; ring
  rw [hn, g1, add_mul ss, g2, g3, h0]
  simp only [Finset.sum_range_succ' _ (nn + 1)]
  simp only [zonCoef_zero]
  have hterm : ((nn : ℝ) + 2) * ∑ mm ∈ Finset.range (nn + 1),
        zonCoef (nn + 2) (mm + 1) * (ss ^ (mm + 1) * xx 2 ^ (nn + 2 - 2 * (mm + 1)))
      = (2 * nn + 3) * ∑ mm ∈ Finset.range (nn + 1),
          zonCoef (nn + 1) (mm + 1) * (ss ^ (mm + 1) * xx 2 ^ (nn + 2 - 2 * (mm + 1)))
        - (nn + 1) * ∑ mm ∈ Finset.range (nn + 1),
          zonCoef nn mm * (ss ^ (mm + 1) * xx 2 ^ (nn + 2 - 2 * (mm + 1)))
        - (nn + 1) * ∑ mm ∈ Finset.range (nn + 1),
          zonCoef nn (mm + 1) * (ss ^ (mm + 1) * xx 2 ^ (nn + 2 - 2 * (mm + 1))) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun mm _ => ?_
    linear_combination (ss ^ (mm + 1) * xx 2 ^ (nn + 2 - 2 * (mm + 1))) * zonCoef_recurrence nn mm
  linear_combination hterm

/-- `∂₃ P_{n+1} = (n+1) P_n`. -/
private lemma gradient_zonalPoly_two (nn : ℕ) (xx : E3) :
    (∇ (realPoly (zonalPoly (nn + 1))) xx) 2 = ((nn : ℝ) + 1) * realPoly (zonalPoly nn) xx := by
  have hsum : HasDerivAt (fun tt : ℝ => ∑ mm ∈ Finset.range (nn + 1 + 1), zonCoef (nn + 1) mm
      * ((xx 0 ^ 2 + xx 1 ^ 2) ^ mm * tt ^ (nn + 1 - 2 * mm)))
      (∑ mm ∈ Finset.range (nn + 1 + 1), zonCoef (nn + 1) mm
      * ((xx 0 ^ 2 + xx 1 ^ 2) ^ mm * (((nn + 1 - 2 * mm : ℕ) : ℝ) * xx 2 ^ (nn + 1 - 2 * mm - 1)))) (xx 2) :=
    HasDerivAt.fun_sum fun mm _ => ((hasDerivAt_pow _ _).const_mul _).const_mul _
  have hline : HasDerivAt (fun tt : ℝ => xx + (tt - xx 2) • basisVec 2) (basisVec 2) (xx 2) := by
    simpa using (((hasDerivAt_id (xx 2)).sub_const (xx 2)).smul_const (basisVec 2)).const_add xx
  have hd : HasFDerivAt (realPoly (zonalPoly (nn + 1)))
      (fderiv ℝ (realPoly (zonalPoly (nn + 1))) xx) (xx + (xx 2 - xx 2) • basisVec 2) := by
    rw [sub_self, zero_smul, add_zero]
    exact (differentiable_realPoly _ xx).hasFDerivAt
  have hcomp := hd.comp_hasDerivAt (xx 2) hline
  have heq : (realPoly (zonalPoly (nn + 1)) ∘ fun tt : ℝ => xx + (tt - xx 2) • basisVec 2)
      = fun tt : ℝ => ∑ mm ∈ Finset.range (nn + 1 + 1), zonCoef (nn + 1) mm
        * ((xx 0 ^ 2 + xx 1 ^ 2) ^ mm * tt ^ (nn + 1 - 2 * mm)) := by
    funext tt
    rw [Function.comp_apply, realPoly_zonalPoly (nn + 1) (nn + 1 + 1) (by omega)]
    simp [basisVec_apply]
  rw [heq] at hcomp
  rw [gradient_apply (differentiable_realPoly _ xx), hcomp.unique hsum,
    realPoly_zonalPoly nn (nn + 1 + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun mm _ => ?_
  rcases le_or_gt (2 * mm) (nn + 1) with hm | hm
  · have h1 := zonCoef_derivative nn mm
    rw [Nat.cast_sub hm, show nn + 1 - 2 * mm - 1 = nn - 2 * mm by omega]
    push_cast
    linear_combination ((xx 0 ^ 2 + xx 1 ^ 2) ^ mm * xx 2 ^ (nn - 2 * mm)) * h1
  · rw [zonCoef_eq_zero hm, zonCoef_eq_zero (show nn < 2 * mm by omega)]; ring

/-- On the unit sphere `(2n+3) (1-μ²) P'_{n+1}(μ) = (n+1) (n+2) (P_n - P_{n+2})`. -/
private lemma zonalPoly_tangential (nn : ℕ) (ww : S2) :
    (2 * (nn : ℝ) + 3) * ⟪azimuthal (ww : E3), toroidal (zonalPoly (nn + 1)) ww⟫
      = (nn + 1) * (nn + 2) * (realPoly (zonalPoly nn) ww - realPoly (zonalPoly (nn + 2)) ww) := by
  have h1 : ‖(ww : E3)‖ = 1 := norm_eq_of_mem_sphere ww
  have h2 := norm_sq_e3 (ww : E3)
  have h3 := inner_gradient_self (zonalPoly_isHomogeneous (nn + 1)) (ww : E3)
  have h4 := gradient_zonalPoly_two nn (ww : E3)
  have h5 := zonalPoly_recurrence nn (ww : E3)
  rw [h1] at h2 h5
  have h6 : ⟪azimuthal (ww : E3), toroidal (zonalPoly (nn + 1)) ww⟫
      = (∇ (realPoly (zonalPoly (nn + 1))) (ww : E3)) 2
        - (ww : E3) 2 * ⟪∇ (realPoly (zonalPoly (nn + 1))) (ww : E3), ww⟫ := by
    simp only [toroidal, azimuthal_apply, cross, inner_e3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination (-(∇ (realPoly (zonalPoly (nn + 1))) (ww : E3)) 2) * h2
  rw [h6, h3, h4]
  push_cast
  linear_combination ((nn : ℝ) + 1) * h5

private lemma integrable_sphere {ff : S2 → ℝ} (hf : Continuous ff) : Integrable ff sphereMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_realPoly_sphere (pp : MvPolynomial (Fin 3) ℝ) :
    Continuous (fun ww : S2 => realPoly pp ww) := (continuous_realPoly pp).comp continuous_subtypeVal

private lemma realPoly_zonalPoly_zero (xx : E3) : realPoly (zonalPoly 0) xx = 1 := by
  rw [realPoly_zonalPoly 0 1 (by omega)]; simp [zonCoef_zero]

private lemma integral_zonal_of_ne {jj kk : ℕ} (hne : jj ≠ kk) :
    ∫ ww : S2, realPoly (zonalPoly jj) ww * realPoly (zonalPoly kk) ww ∂sphereMeasure = 0 :=
  integral_sphere_mul_of_ne hne (zonalPoly_isHomogeneous jj) (zonalPoly_isHomogeneous kk)
    (polyLaplacian_zonalPoly jj) (polyLaplacian_zonalPoly kk)

/-- The norms `∮ P_k² = 4π/(2k+1)`. -/
private lemma integral_zonal_sq (kk : ℕ) :
    ∫ ww : S2, realPoly (zonalPoly kk) ww * realPoly (zonalPoly kk) ww ∂sphereMeasure
      = 4 * Real.pi / (2 * kk + 1) := by
  have key : ∀ nn : ℕ, (2 * (nn : ℝ) + 1)
      * ∫ ww : S2, realPoly (zonalPoly nn) ww * realPoly (zonalPoly nn) ww ∂sphereMeasure = 4 * Real.pi := by
    intro nn
    induction nn with
    | zero =>
      simp only [realPoly_zonalPoly_zero]
      rw [integral_const, sphereMeasure_real_univ]
      simp
    | succ nn ih =>
      let Mz : ℝ := ∫ ww : S2, (ww : E3) 2 * realPoly (zonalPoly nn) ww * realPoly (zonalPoly (nn + 1)) ww
        ∂sphereMeasure
      have hc : ∀ ii jj : ℕ, Integrable (fun ww : S2 => realPoly (zonalPoly ii) ww * realPoly (zonalPoly jj) ww)
          sphereMeasure := fun ii jj =>
        integrable_sphere ((continuous_realPoly_sphere _).mul (continuous_realPoly_sphere _))
      have hu : ∀ ww : S2, ‖(ww : E3)‖ ^ 2 = 1 := fun ww => by rw [norm_eq_of_mem_sphere ww, one_pow]
      have h1 : (2 * (nn : ℝ) + 3) * Mz
          = (nn + 1) * ∫ ww : S2, realPoly (zonalPoly nn) ww * realPoly (zonalPoly nn) ww ∂sphereMeasure := by
        have hpt : ∀ ww : S2, (2 * (nn : ℝ) + 3)
              * ((ww : E3) 2 * realPoly (zonalPoly nn) ww * realPoly (zonalPoly (nn + 1)) ww)
            = (nn + 2) * (realPoly (zonalPoly (nn + 2)) ww * realPoly (zonalPoly nn) ww)
              + (nn + 1) * (realPoly (zonalPoly nn) ww * realPoly (zonalPoly nn) ww) := by
          intro ww
          have h2 := zonalPoly_recurrence nn (ww : E3)
          rw [hu ww] at h2
          linear_combination (-realPoly (zonalPoly nn) ww) * h2
        rw [← integral_const_mul]
        simp_rw [hpt]
        rw [integral_add ((hc _ _).const_mul _) ((hc _ _).const_mul _), integral_const_mul,
          integral_const_mul, integral_zonal_of_ne (by omega), mul_zero, zero_add]
      have h3 : (2 * (nn : ℝ) + 1) * Mz = (nn + 1)
          * ∫ ww : S2, realPoly (zonalPoly (nn + 1)) ww * realPoly (zonalPoly (nn + 1)) ww ∂sphereMeasure := by
        rcases nn with _ | nn
        · have hpt : ∀ ww : S2, realPoly (zonalPoly (0 + 1)) (ww : E3) = (ww : E3) 2 := by
            intro ww
            rw [realPoly_zonalPoly (0 + 1) 1 (by omega)]; simp [zonCoef_zero]
          simp only [Mz, realPoly_zonalPoly_zero, hpt]
          simp
        · have hpt : ∀ ww : S2, (2 * ((nn + 1 : ℕ) : ℝ) + 1)
                * ((ww : E3) 2 * realPoly (zonalPoly (nn + 1)) ww * realPoly (zonalPoly (nn + 1 + 1)) ww)
              = (((nn + 1 : ℕ) : ℝ) + 1)
                  * (realPoly (zonalPoly (nn + 1 + 1)) ww * realPoly (zonalPoly (nn + 1 + 1)) ww)
                + (nn + 1) * (realPoly (zonalPoly nn) ww * realPoly (zonalPoly (nn + 1 + 1)) ww) := by
            intro ww
            have h2 := zonalPoly_recurrence nn (ww : E3)
            rw [hu ww] at h2
            push_cast
            linear_combination (-realPoly (zonalPoly (nn + 1 + 1)) ww) * h2
          dsimp only [Mz]
          rw [← integral_const_mul]
          simp_rw [hpt]
          rw [integral_add ((hc _ _).const_mul _) ((hc _ _).const_mul _), integral_const_mul,
            integral_const_mul, integral_zonal_of_ne (show nn ≠ nn + 1 + 1 by omega), mul_zero, add_zero]
      have hn : ((nn : ℝ) + 1) ≠ 0 := by positivity
      refine mul_left_cancel₀ hn ?_
      push_cast
      linear_combination (-(2 * (nn : ℝ) + 3)) * h3 + (2 * (nn : ℝ) + 1) * h1 + ((nn : ℝ) + 1) * ih
  rw [eq_div_iff (by positivity), ← key kk]
  ring

private lemma hasDerivAt_inv_pow (nn : ℕ) {rr : ℝ} (hr : rr ≠ 0) :
    HasDerivAt (fun tt : ℝ => (tt ^ nn)⁻¹) (-(nn : ℝ) * (rr ^ (nn + 1))⁻¹) rr := by
  have h1 := (hasDerivAt_pow nn rr).fun_inv (pow_ne_zero nn hr)
  refine h1.congr_deriv ?_
  rcases nn with _ | nn
  · simp
  · rw [Nat.add_sub_cancel]
    field_simp
    ring

private lemma hasGradientAt_radialComp {th : ℝ → ℝ} {RR : ℝ} (hR : 0 < RR)
    (hth : ContDiff ℝ 1 th) (hzero : ∀ rr ≤ RR, th rr = 0) (xx : E3) :
    HasGradientAt (fun yy : E3 => th ‖yy‖) ((deriv th ‖xx‖ / ‖xx‖) • xx) xx := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  have h1 := hasFDerivAt_radialComp hR hth hzero xx
  by_cases hx : xx = 0
  · subst hx
    simpa using h1
  · simpa [hx] using h1

/-! ### Spherical moments of the field and the equations of Gauss and Ampère -/

private def sphB (BB : E3 → E3) (pp : MvPolynomial (Fin 3) ℝ) (rr : ℝ) : ℝ :=
  ∫ ww : S2, ⟪BB (rr • (ww : E3)), (ww : E3)⟫ * realPoly pp ww ∂sphereMeasure

private def sphG (BB : E3 → E3) (pp : MvPolynomial (Fin 3) ℝ) (rr : ℝ) : ℝ :=
  ∫ ww : S2, ⟪BB (rr • (ww : E3)), ∇ (realPoly pp) (ww : E3)⟫ ∂sphereMeasure

private lemma continuous_sphB {BB : E3 → E3} (hB : Continuous BB) (pp : MvPolynomial (Fin 3) ℝ) :
    Continuous (sphB BB pp) := by
  refine continuous_integral_sphere ?_
  have h2 : Continuous (fun qq : ℝ × S2 => (qq.2 : E3)) := continuous_subtypeVal.comp continuous_snd
  exact ((hB.comp (continuous_fst.smul h2)).inner h2).mul ((continuous_realPoly pp).comp h2)

private lemma continuous_sphG {BB : E3 → E3} (hB : Continuous BB) (pp : MvPolynomial (Fin 3) ℝ) :
    Continuous (sphG BB pp) := by
  refine continuous_integral_sphere ?_
  have h2 : Continuous (fun qq : ℝ × S2 => (qq.2 : E3)) := continuous_subtypeVal.comp continuous_snd
  exact (hB.comp (continuous_fst.smul h2)).inner ((continuous_gradient_realPoly pp).comp h2)

private lemma radial_integral_zero {RR : ℝ} (hR : 0 < RR) {ff : E3 → ℝ} (hf : Continuous ff) {MM : ℝ}
    (hM : ∀ xx, MM < ‖xx‖ → ff xx = 0) (hz : ∀ xx, ‖xx‖ ≤ RR → ff xx = 0) (h0 : ∫ xx, ff xx = 0) :
    ∫ rr in Ioi RR, rr ^ 2 * ∫ ww : S2, ff (rr • (ww : E3)) ∂sphereMeasure = 0 := by
  have hs : HasCompactSupport ff := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) MM) ?_
    intro xx hxx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact hxx (hM xx (not_le.mp hgt))
  have hpol := (integral_polar_eq (hf.integrable_of_hasCompactSupport hs)).2
  rw [h0] at hpol
  rw [hpol]
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi hR.le) ?_
  intro rr hr
  have h1 : ∀ ww : S2, ff (rr • (ww : E3)) = 0 := fun ww => by
    refine hz _ ?_
    rw [norm_smul, Real.norm_of_nonneg (mem_Ioi.1 hr.1).le, norm_eq_of_mem_sphere ww, mul_one]
    exact not_lt.1 hr.2
  simp [h1]

private lemma test_support {th : ℝ → ℝ} (hths : HasCompactSupport th) :
    ∃ MM : ℝ, ∀ rr, MM < rr → th rr = 0 ∧ deriv th rr = 0 := by
  obtain ⟨M0, hM0⟩ := hths.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have h1 : ∀ rr, M0 < rr → th rr = 0 := by
    intro rr hr
    by_contra hne
    have hmem := hM0 (subset_tsupport th hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith [le_abs_self rr]
  refine ⟨M0, fun rr hr => ⟨h1 rr hr, ?_⟩⟩
  have hev : th =ᶠ[𝓝 rr] 0 := by
    filter_upwards [Ioi_mem_nhds hr] with yy hy using h1 yy hy
  simpa using hev.deriv_eq

private lemma norm_smul_sphere {rr : ℝ} (hr : 0 < rr) (ww : S2) : ‖rr • (ww : E3)‖ = rr := by
  rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere ww, mul_one]

/-- Gauss's law tested with `θ(|x|) H(x)`. -/
private lemma gauss_identity {mu0 RR : ℝ} (hR : 0 < RR) {Om : Set E3} {JJ BB : E3 → E3}
    (hB : Continuous BB) (hF : IsFieldOf mu0 Om JJ BB) {ll : ℕ} {pp : MvPolynomial (Fin 3) ℝ}
    (hp : pp.IsHomogeneous ll) {th : ℝ → ℝ} (hth : ContDiff ℝ 1 th) (hths : HasCompactSupport th)
    (hthz : ∀ rr ≤ RR, th rr = 0) :
    ∫ rr in Ioi RR, (deriv th rr * (rr ^ (ll + 2) * sphB BB pp rr)
      + th rr * (rr ^ (ll + 1) * sphG BB pp rr)) = 0 := by
  let ph : E3 → ℝ := fun xx => th ‖xx‖ * realPoly pp xx
  have hrc := contDiff_radialComp hR hth hthz
  have hph : ContDiff ℝ 1 ph := hrc.mul (contDiff_one_realPoly pp)
  obtain ⟨MM, hMM⟩ := test_support hths
  have hphs : HasCompactSupport ph := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) MM) ?_
    intro xx hxx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact hxx (by simp [ph, (hMM ‖xx‖ (not_le.mp hgt)).1])
  have hgrad : ∀ xx : E3, ∇ ph xx = th ‖xx‖ • ∇ (realPoly pp) xx
      + realPoly pp xx • ((deriv th ‖xx‖ / ‖xx‖) • xx) := by
    intro xx
    have h1 := gradient_mul (hrc.differentiable one_ne_zero xx) (differentiable_realPoly pp xx)
    rw [(hasGradientAt_radialComp hR hth hthz xx).gradient] at h1
    exact h1
  have key := radial_integral_zero hR (ff := fun xx => ⟪BB xx, ∇ ph xx⟫)
    (hB.inner (continuous_gradient hph)) (MM := MM)
    (fun xx hx => by simp [hgrad, (hMM ‖xx‖ hx).1, (hMM ‖xx‖ hx).2])
    (fun xx hx => by simp [hgrad, hthz _ hx, deriv_eq_zero_of_eq_zero_le hth hthz hx])
    (hF.gauss ph hph hphs)
  rw [← key]
  refine setIntegral_congr_fun measurableSet_Ioi fun rr hr => ?_
  have hr0 : 0 < rr := hR.trans hr
  have hpt : ∀ ww : S2, rr ^ 2 * ⟪BB (rr • (ww : E3)), ∇ ph (rr • (ww : E3))⟫
      = (deriv th rr * rr ^ (ll + 2)) * (⟪BB (rr • (ww : E3)), (ww : E3)⟫ * realPoly pp ww)
        + (th rr * rr ^ (ll + 1)) * ⟪BB (rr • (ww : E3)), ∇ (realPoly pp) (ww : E3)⟫ := by
    intro ww
    have h1 := congrArg (fun vv => ⟪BB (rr • (ww : E3)), vv⟫) (gradient_realPoly_smul hp rr (ww : E3))
    simp only [real_inner_smul_right] at h1
    rw [hgrad, norm_smul_sphere hr0, realPoly_smul_vec hp, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    have h2 : rr ^ 2 * (deriv th rr / rr) = rr * deriv th rr := by field_simp
    linear_combination (th rr * rr) * h1
      + (rr ^ ll * realPoly pp ww * rr * ⟪BB (rr • (ww : E3)), (ww : E3)⟫) * h2
  have hBc : Continuous (fun ww : S2 => BB (rr • (ww : E3))) := hB.comp (continuous_smul_sphere _)
  have i1 : Integrable (fun ww : S2 => ⟪BB (rr • (ww : E3)), (ww : E3)⟫ * realPoly pp ww) sphereMeasure :=
    integrable_sphere ((hBc.inner continuous_subtypeVal).mul (continuous_realPoly_sphere pp))
  have i2 : Integrable (fun ww : S2 => ⟪BB (rr • (ww : E3)), ∇ (realPoly pp) (ww : E3)⟫) sphereMeasure :=
    integrable_sphere (hBc.inner ((continuous_gradient_realPoly pp).comp continuous_subtypeVal))
  change _ = rr ^ 2 * ∫ ww : S2, ⟪BB (rr • (ww : E3)), ∇ ph (rr • (ww : E3))⟫ ∂sphereMeasure
  rw [← integral_const_mul]
  simp_rw [hpt]
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  unfold sphB sphG
  ring

private lemma continuous_curl {FF : E3 → E3} (hF : ContDiff ℝ 1 FF) : Continuous (curl FF) := by
  have h1 : ∀ jj ii : Fin 3, Continuous (fun xx : E3 => (fderiv ℝ FF xx (basisVec jj)) ii) := fun jj ii =>
    (continuous_coord ii).comp ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  exact continuous_vec3 ((h1 1 2).sub (h1 2 1)) ((h1 2 0).sub (h1 0 2)) ((h1 0 1).sub (h1 1 0))

/-- Ampère's law tested with `θ(|x|) ∇H × x`. -/
private lemma ampere_identity {mu0 RR : ℝ} (hR : 0 < RR) {Om : Set E3} (hO : MeasurableSet Om)
    (hsub : Om ⊆ Metric.closedBall 0 RR) {JJ BB : E3 → E3} (hB : Continuous BB)
    (hF : IsFieldOf mu0 Om JJ BB) {ll : ℕ} {pp : MvPolynomial (Fin 3) ℝ} (hp : pp.IsHomogeneous ll)
    (hh : polyLaplacian pp = 0) {th : ℝ → ℝ} (hth : ContDiff ℝ 1 th) (hths : HasCompactSupport th)
    (hthz : ∀ rr ≤ RR, th rr = 0) :
    ∫ rr in Ioi RR, (deriv th rr * (rr ^ (ll + 2) * (sphG BB pp rr - ll * sphB BB pp rr))
      + th rr * (((ll : ℝ) + 1) * rr ^ (ll + 1) * sphG BB pp rr)) = 0 := by
  let Ph : E3 → E3 := fun xx => th ‖xx‖ • toroidal pp xx
  have hrc := contDiff_radialComp hR hth hthz
  have hPh : ContDiff ℝ 1 Ph := hrc.smul (contDiff_toroidal pp)
  obtain ⟨MM, hMM⟩ := test_support hths
  have hPhs : HasCompactSupport Ph := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) MM) ?_
    intro xx hxx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact hxx (by simp [Ph, (hMM ‖xx‖ (not_le.mp hgt)).1])
  have hcurl : ∀ xx : E3, curl Ph xx = (deriv th ‖xx‖ / ‖xx‖) • (‖xx‖ ^ 2 • ∇ (realPoly pp) xx
      - ((ll : ℝ) * realPoly pp xx) • xx) + th ‖xx‖ • (((ll : ℝ) + 1) • ∇ (realPoly pp) xx) := by
    intro xx
    have h1 := curl_smul (hrc.differentiable one_ne_zero xx)
      ((contDiff_toroidal pp).differentiable one_ne_zero xx)
    rw [(hasGradientAt_radialComp hR hth hthz xx).gradient, curl_toroidal hp hh, cross_smul_left,
      toroidal, cross_cross_right, inner_gradient_self hp] at h1
    exact h1
  have hrhs : ∫ xx in Om, ⟪JJ xx, Ph xx⟫ = 0 := by
    have hzero : ∀ xx ∈ Om, ⟪JJ xx, Ph xx⟫ = 0 := by
      intro xx hxx
      have hle : ‖xx‖ ≤ RR := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hsub hxx
      simp [Ph, hthz ‖xx‖ hle]
    rw [setIntegral_congr_fun hO hzero, setIntegral_const, smul_zero]
  have hamp := hF.ampere Ph hPh hPhs
  rw [hrhs, mul_zero] at hamp
  have key := radial_integral_zero hR (ff := fun xx => ⟪BB xx, curl Ph xx⟫)
    (hB.inner (continuous_curl hPh)) (MM := MM)
    (fun xx hx => by simp [hcurl, (hMM ‖xx‖ hx).1, (hMM ‖xx‖ hx).2])
    (fun xx hx => by simp [hcurl, hthz _ hx, deriv_eq_zero_of_eq_zero_le hth hthz hx]) hamp
  rw [← key]
  refine setIntegral_congr_fun measurableSet_Ioi fun rr hr => ?_
  have hr0 : 0 < rr := hR.trans hr
  have hpt : ∀ ww : S2, rr ^ 2 * ⟪BB (rr • (ww : E3)), curl Ph (rr • (ww : E3))⟫
      = (deriv th rr * rr ^ (ll + 2) + th rr * (((ll : ℝ) + 1) * rr ^ (ll + 1)))
          * ⟪BB (rr • (ww : E3)), ∇ (realPoly pp) (ww : E3)⟫
        - (deriv th rr * rr ^ (ll + 2) * ll) * (⟪BB (rr • (ww : E3)), (ww : E3)⟫ * realPoly pp ww) := by
    intro ww
    have h1 := congrArg (fun vv => ⟪BB (rr • (ww : E3)), vv⟫) (gradient_realPoly_smul hp rr (ww : E3))
    simp only [real_inner_smul_right] at h1
    rw [hcurl, norm_smul_sphere hr0, realPoly_smul_vec hp]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
    have h2 : rr ^ 2 * (deriv th rr / rr) = rr * deriv th rr := by field_simp
    linear_combination (deriv th rr * rr ^ 2 + th rr * (ll + 1) * rr) * h1
      + (rr ^ 2 * ⟪BB (rr • (ww : E3)), ∇ (realPoly pp) (rr • (ww : E3))⟫
        - ll * (rr ^ ll * realPoly pp ww) * (rr * ⟪BB (rr • (ww : E3)), (ww : E3)⟫)) * h2
  have hBc : Continuous (fun ww : S2 => BB (rr • (ww : E3))) := hB.comp (continuous_smul_sphere _)
  have i1 : Integrable (fun ww : S2 => ⟪BB (rr • (ww : E3)), (ww : E3)⟫ * realPoly pp ww) sphereMeasure :=
    integrable_sphere ((hBc.inner continuous_subtypeVal).mul (continuous_realPoly_sphere pp))
  have i2 : Integrable (fun ww : S2 => ⟪BB (rr • (ww : E3)), ∇ (realPoly pp) (ww : E3)⟫) sphereMeasure :=
    integrable_sphere (hBc.inner ((continuous_gradient_realPoly pp).comp continuous_subtypeVal))
  change _ = rr ^ 2 * ∫ ww : S2, ⟪BB (rr • (ww : E3)), curl Ph (rr • (ww : E3))⟫ ∂sphereMeasure
  rw [← integral_const_mul]
  simp_rw [hpt]
  rw [integral_sub (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul]
  unfold sphB sphG
  ring

/-- Differentiation of a spherical moment with respect to the radius. -/
private lemma hasDerivAt_sphere_moment {ff : E3 → ℝ} {GG : E3 → E3} (hG : Continuous GG) {rr ep : ℝ}
    (hep : 0 < ep) (hgrad : ∀ tt ∈ Metric.ball rr ep, ∀ ww : S2,
      HasGradientAt ff (GG (tt • (ww : E3))) (tt • (ww : E3))) {hh : S2 → ℝ} (hhc : Continuous hh) :
    HasDerivAt (fun tt => ∫ ww : S2, ff (tt • (ww : E3)) * hh ww ∂sphereMeasure)
      (∫ ww : S2, ⟪GG (rr • (ww : E3)), (ww : E3)⟫ * hh ww ∂sphereMeasure) rr := by
  let F' : ℝ → S2 → ℝ := fun tt ww => ⟪GG (tt • (ww : E3)), (ww : E3)⟫ * hh ww
  have hF' : Continuous (fun qq : ℝ × S2 => F' qq.1 qq.2) := by
    have h2 : Continuous (fun qq : ℝ × S2 => (qq.2 : E3)) := continuous_subtypeVal.comp continuous_snd
    exact ((hG.comp (continuous_fst.smul h2)).inner h2).mul (hhc.comp continuous_snd)
  have hK : IsCompact (Metric.closedBall rr ep ×ˢ (univ : Set S2)) :=
    (isCompact_closedBall rr ep).prod isCompact_univ
  obtain ⟨CC, hC⟩ := hK.exists_bound_of_continuousOn hF'.continuousOn
  have hFc : ∀ tt ∈ Metric.ball rr ep, Continuous (fun ww : S2 => ff (tt • (ww : E3)) * hh ww) := by
    intro tt ht
    refine Continuous.mul ?_ hhc
    rw [continuous_iff_continuousAt]
    intro ww
    exact ContinuousAt.comp (f := fun ww : S2 => tt • (ww : E3))
      (hasGradientAt_iff_hasFDerivAt.1 (hgrad tt ht ww)).continuousAt (continuous_smul_sphere tt).continuousAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F') (Metric.ball_mem_nhds rr hep) ?_ ?_ ?_
    ?_ (integrable_const CC) ?_).2
  · filter_upwards [Metric.ball_mem_nhds rr hep] with tt ht
    exact (hFc tt ht).aestronglyMeasurable
  · exact integrable_sphere (hFc rr (Metric.mem_ball_self hep))
  · exact (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ fun ww tt ht => hC (tt, ww) ⟨Metric.ball_subset_closedBall ht, mem_univ _⟩
  · refine ae_of_all _ fun ww tt ht => ?_
    have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hgrad tt ht ww)).comp_hasDerivAt tt
      ((hasDerivAt_id tt).smul_const (ww : E3))
    simpa [F'] using h1.mul_const (hh ww)

private lemma sphB_of_gaussCoefficient {Om : Set E3} {BB : E3 → E3} {aa gg : ℝ} {ll : ℕ}
    {pp : MvPolynomial (Fin 3) ℝ} (hB : Continuous BB) (hg : HasGaussCoefficient Om BB aa ll pp gg) :
    ∃ R0 : ℝ, 0 < R0 ∧ ∀ rr, R0 < rr →
      rr ^ (ll + 2) * sphB BB pp rr = 4 * Real.pi * (((ll : ℝ) + 1) / (2 * ll + 1) * aa ^ (ll + 2) * gg) := by
  rcases hg with ⟨Ps, R0, hR0, _, hPs, hPsg, hPsi⟩
  refine ⟨R0, hR0, fun rr hr => ?_⟩
  have hr0 : 0 < rr := hR0.trans hr
  have hopen : IsOpen {xx : E3 | R0 < ‖xx‖} := isOpen_lt continuous_const continuous_norm
  have hgrad : ∀ tt ∈ Metric.ball rr (rr - R0), ∀ ww : S2,
      HasGradientAt Ps ((fun xx => -BB xx) (tt • (ww : E3))) (tt • (ww : E3)) := by
    intro tt ht ww
    have ht1 : R0 < tt := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; linarith [ht.1]
    have hmem : tt • (ww : E3) ∈ {xx : E3 | R0 < ‖xx‖} := by
      change R0 < ‖tt • (ww : E3)‖
      rwa [norm_smul_sphere (hR0.trans ht1)]
    have h1 := ((hPs.differentiableOn one_ne_zero _ hmem).differentiableAt (hopen.mem_nhds hmem)).hasGradientAt
    have h2 := hPsg _ hmem
    simp only [h2, neg_neg]
    exact h1
  have hd := hasDerivAt_sphere_moment (GG := fun xx => -BB xx) hB.neg (sub_pos.2 hr) hgrad
    (continuous_realPoly_sphere pp)
  have hd2 : HasDerivAt (fun tt => ∫ ww : S2, Ps (tt • (ww : E3)) * realPoly pp ww ∂sphereMeasure)
      (4 * Real.pi / (2 * ll + 1) * aa ^ (ll + 2) * gg * (-((ll + 1 : ℕ) : ℝ) * (rr ^ (ll + 1 + 1))⁻¹)) rr := by
    refine ((hasDerivAt_inv_pow (ll + 1) hr0.ne').const_mul
      (4 * Real.pi / (2 * ll + 1) * aa ^ (ll + 2) * gg)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hr] with tt ht
    rw [hPsi tt ht, div_pow]
    ring
  have h3 := hd.unique hd2
  have h4 : (∫ ww : S2, ⟪-BB (rr • (ww : E3)), (ww : E3)⟫ * realPoly pp ww ∂sphereMeasure)
      = -sphB BB pp rr := by
    simp only [inner_neg_left, neg_mul]
    exact integral_neg _
  rw [h4] at h3
  have h5 : sphB BB pp rr = 4 * Real.pi / (2 * ll + 1) * aa ^ (ll + 2) * gg
      * (((ll + 1 : ℕ) : ℝ) * (rr ^ (ll + 1 + 1))⁻¹) := by linarith
  have h6 : rr ^ (ll + 2) * (rr ^ (ll + 1 + 1))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hr0.ne')
  rw [h5]
  push_cast
  linear_combination (4 * Real.pi / (2 * ll + 1) * aa ^ (ll + 2) * gg * (ll + 1)) * h6

/-- Outside the current the field has the moments of a pure multipole. -/
private lemma exterior_moments {mu0 aa RR gg : ℝ} (hR : 0 < RR) {Om : Set E3} (hO : MeasurableSet Om)
    (hsub : Om ⊆ Metric.closedBall 0 RR) {JJ BB : E3 → E3} (hB : Continuous BB)
    (hF : IsFieldOf mu0 Om JJ BB) {ll : ℕ} {pp : MvPolynomial (Fin 3) ℝ} (hp : pp.IsHomogeneous ll)
    (hh : polyLaplacian pp = 0) (hg : HasGaussCoefficient Om BB aa ll pp gg) :
    ∀ rr, RR < rr → sphG BB pp rr = 0 ∧
      rr ^ (ll + 2) * sphB BB pp rr = 4 * Real.pi * (((ll : ℝ) + 1) / (2 * ll + 1) * aa ^ (ll + 2) * gg) := by
  have cB := continuous_sphB hB pp
  have cG := continuous_sphG hB pp
  have hdB : ∀ rr ∈ Ioi RR, HasDerivAt (fun tt => tt ^ (ll + 2) * sphB BB pp tt)
      (rr ^ (ll + 1) * sphG BB pp rr) rr :=
    duBoisReymond ((continuous_pow _).mul cB).continuousOn ((continuous_pow _).mul cG).continuousOn
      (fun th hth hths hthz => gauss_identity hR hB hF hp hth hths hthz)
  have hdA : ∀ rr ∈ Ioi RR, HasDerivAt (fun tt => tt ^ (ll + 2) * (sphG BB pp tt - ll * sphB BB pp tt))
      (((ll : ℝ) + 1) * rr ^ (ll + 1) * sphG BB pp rr) rr :=
    duBoisReymond ((continuous_pow _).mul (cG.sub (continuous_const.mul cB))).continuousOn
      ((continuous_const.mul (continuous_pow _)).mul cG).continuousOn
      (fun th hth hths hthz => ampere_identity hR hO hsub hB hF hp hh hth hths hthz)
  have hdG : ∀ rr ∈ Ioi RR, HasDerivAt (fun tt => tt ^ (ll + 2) * sphG BB pp tt)
      ((2 * (ll : ℝ) + 1) * rr ^ (ll + 1) * sphG BB pp rr) rr := by
    intro rr hr
    refine (((hdA rr hr).fun_add ((hdB rr hr).const_mul (ll : ℝ))).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun tt => ?_)
    ring
  have hdQ : ∀ rr ∈ Ioi RR, HasDerivAt
      (fun tt => tt ^ (ll + 2) * sphG BB pp tt * (tt ^ (2 * ll + 1))⁻¹) 0 rr := by
    intro rr hr
    have hr0 : rr ≠ 0 := (hR.trans hr).ne'
    refine ((hdG rr hr).fun_mul (hasDerivAt_inv_pow (2 * ll + 1) hr0)).congr_deriv ?_
    push_cast
    field_simp
    ring
  have hQ := const_of_hasDerivAt_zero_Ioi hdQ
  obtain ⟨R0, hR0, hext⟩ := sphB_of_gaussCoefficient hB hg
  have hr1R : RR < max RR R0 + 1 := by linarith [le_max_left RR R0]
  have hr1R0 : R0 < max RR R0 + 1 := by linarith [le_max_right RR R0]
  set r1 : ℝ := max RR R0 + 1 with hr1
  have hr1p : 0 < r1 := hR.trans hr1R
  have hG1 : sphG BB pp r1 = 0 := by
    have hd0 : HasDerivAt (fun tt => tt ^ (ll + 2) * sphB BB pp tt) 0 r1 := by
      refine (hasDerivAt_const r1 (4 * Real.pi * (((ll : ℝ) + 1) / (2 * ll + 1) * aa ^ (ll + 2) * gg))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hr1R0] with tt ht using hext tt ht
    exact (mul_eq_zero.mp ((hdB r1 hr1R).unique hd0)).resolve_left (pow_ne_zero _ hr1p.ne')
  have hG : ∀ rr ∈ Ioi RR, sphG BB pp rr = 0 := by
    intro rr hr
    have hr0 : rr ≠ 0 := (hR.trans hr).ne'
    have h1 := hQ rr hr r1 hr1R
    simp only [hG1, mul_zero, zero_mul] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hr0)
    · exact absurd h2 (inv_ne_zero (pow_ne_zero _ hr0))
  have hBc := const_of_hasDerivAt_zero_Ioi (f := fun tt => tt ^ (ll + 2) * sphB BB pp tt) (RR := RR)
    fun rr hr => by simpa [hG rr hr] using hdB rr hr
  exact fun rr hr => ⟨hG rr hr, (hBc rr hr r1 hr1R).trans (hext r1 hr1R0)⟩

/-- The total flux through every sphere vanishes. -/
private lemma total_flux_zero {mu0 : ℝ} {Om : Set E3} {JJ BB : E3 → E3} (hB : Continuous BB)
    (hF : IsFieldOf mu0 Om JJ BB) {rr : ℝ} (hr : 0 < rr) : sphB BB (zonalPoly 0) rr = 0 := by
  have hone : realPoly (zonalPoly 0) = fun _ => 1 := funext realPoly_zonalPoly_zero
  have hG : ∀ tt, sphG BB (zonalPoly 0) tt = 0 := by
    intro tt
    have h1 : ∀ xx : E3, ∇ (realPoly (zonalPoly 0)) xx = 0 := fun xx => by
      rw [hone]; exact (hasGradientAt_const xx (1 : ℝ)).gradient
    simp [sphG, h1]
  have hconst : ∀ tt ∈ Ioc 0 rr, tt ^ 2 * sphB BB (zonalPoly 0) tt = rr ^ 2 * sphB BB (zonalPoly 0) rr := by
    intro tt ht
    have hR : 0 < tt / 2 := by linarith [ht.1]
    have hd : ∀ ss ∈ Ioi (tt / 2), HasDerivAt (fun ss => ss ^ (0 + 2) * sphB BB (zonalPoly 0) ss)
        (ss ^ (0 + 1) * sphG BB (zonalPoly 0) ss) ss :=
      duBoisReymond ((continuous_pow _).mul (continuous_sphB hB _)).continuousOn
        ((continuous_pow _).mul (continuous_sphG hB _)).continuousOn
        (fun th hth hths hthz => gauss_identity hR hB hF (zonalPoly_isHomogeneous 0) hth hths hthz)
    exact const_of_hasDerivAt_zero_Ioi (f := fun ss => ss ^ (0 + 2) * sphB BB (zonalPoly 0) ss)
      (fun ss hs => by simpa [hG] using hd ss hs) tt (by simp only [mem_Ioi]; linarith [ht.1]) rr
      (by simp only [mem_Ioi]; linarith [ht.1, ht.2])
  have hc : Continuous (fun tt => tt ^ 2 * sphB BB (zonalPoly 0) tt) :=
    (continuous_pow 2).mul (continuous_sphB hB _)
  have h1 : Tendsto (fun tt => tt ^ 2 * sphB BB (zonalPoly 0) tt) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h2
  have h3 : Tendsto (fun tt => tt ^ 2 * sphB BB (zonalPoly 0) tt) (𝓝[>] 0)
      (𝓝 (rr ^ 2 * sphB BB (zonalPoly 0) rr)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hr] with tt ht using (hconst tt ht).symm
  exact (mul_eq_zero.1 (tendsto_nhds_unique h3 h1)).resolve_left (pow_ne_zero 2 hr.ne')

/-! ### Averaging over the azimuth and the moments of the flux function -/

private lemma integral_axMeanField_inner {BB : E3 → E3} (hB : Continuous BB) (rr : ℝ) {VV : S2 → E3}
    (hVc : Continuous VV) (hVr : ∀ (tt : ℝ) (ww : S2), VV (rotS tt ww) = rotZ tt (VV ww)) :
    ∫ ww : S2, ⟪axMeanField BB (rr • (ww : E3)), VV ww⟫ ∂sphereMeasure
      = ∫ ww : S2, ⟪BB (rr • (ww : E3)), VV ww⟫ ∂sphereMeasure := by
  have h_inner : ∀ ww : S2, ⟪axMeanField BB (rr • (ww : E3)), VV ww⟫ =
      (2 * Real.pi)⁻¹ * ∫ tt in Ioc (0 : ℝ) (2 * Real.pi),
        ⟪BB (rr • (rotS tt ww : E3)), VV (rotS tt ww)⟫ := by
    intro ww
    unfold axMeanField
    rw [real_inner_smul_left]
    congr 1
    let g : ℝ → E3 := fun tt => rotZ (-tt) (BB (rotZ tt (rr • (ww : E3))))
    have hg_cont : Continuous g := by
      have h1 : Continuous (fun tt : ℝ => rotZ tt (rr • (ww : E3))) :=
        continuous_rotZ_uncurry.comp (continuous_id.prodMk continuous_const)
      exact continuous_rotZ_uncurry.comp (continuous_id.neg.prodMk (hB.comp h1))
    have hcomm := (InnerProductSpace.toDual ℝ E3 (VV ww)).intervalIntegral_comp_comm
      (hg_cont.intervalIntegrable (μ := volume) (0 : ℝ) (2 * Real.pi))
    rw [real_inner_comm]
    change (InnerProductSpace.toDual ℝ E3 (VV ww)) (∫ tt in (0 : ℝ)..2 * Real.pi, g tt) = _
    refine hcomm.symm.trans ?_
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine setIntegral_congr_fun measurableSet_Ioc fun tt _ => ?_
    change ⟪VV ww, rotZ (-tt) (BB (rotZ tt (rr • (ww : E3))))⟫ = _
    rw [real_inner_comm, inner_rotZ_neg_left, ← hVr tt ww, rotZ_smul]
    rfl
  refine (integral_congr_ae (ae_of_all _ h_inner)).trans ?_
  rw [integral_const_mul]
  let F : S2 → ℝ → ℝ := fun ww tt => ⟪BB (rr • (rotS tt ww : E3)), VV (rotS tt ww)⟫
  let μt : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (2 * Real.pi))
  haveI : IsFiniteMeasure μt := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hF_cont : Continuous (fun p : S2 × ℝ => F p.1 p.2) := by
    have hrot : Continuous (fun p : S2 × ℝ => rotS p.2 p.1) :=
      continuous_rotS_uncurry.comp (continuous_snd.prodMk continuous_fst)
    exact (hB.comp ((continuous_subtypeVal.comp hrot).const_smul rr)).inner (hVc.comp hrot)
  have hG_cont : Continuous (fun ww : S2 => ⟪BB (rr • (ww : E3)), VV ww⟫) :=
    (hB.comp (continuous_smul_sphere _)).inner hVc
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG_cont.continuousOn
  have hF_int : Integrable (Function.uncurry F) (sphereMeasure.prod μt) := by
    refine (integrable_const C).mono' hF_cont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    exact hC (rotS p.2 p.1) (mem_univ _)
  have hswap := integral_integral_swap hF_int
  change (2 * Real.pi)⁻¹ * ∫ ww : S2, ∫ tt, F ww tt ∂μt ∂sphereMeasure = _
  rw [hswap]
  have hrot_inv : ∀ tt : ℝ, ∫ ww : S2, F ww tt ∂sphereMeasure =
      ∫ ww : S2, ⟪BB (rr • (ww : E3)), VV ww⟫ ∂sphereMeasure := fun tt =>
    (measurePreserving_rotS tt).integral_comp (rotSHomeo tt).toMeasurableEquiv.measurableEmbedding
      (fun ww : S2 => ⟪BB (rr • (ww : E3)), VV ww⟫)
  simp_rw [hrot_inv]
  change (2 * Real.pi)⁻¹ * ∫ _ in Ioc (0 : ℝ) (2 * Real.pi),
      (∫ ww : S2, ⟪BB (rr • (ww : E3)), VV ww⟫ ∂sphereMeasure) = _
  rw [setIntegral_const, smul_eq_mul]
  have hvol : volume.real (Ioc (0 : ℝ) (2 * Real.pi)) = 2 * Real.pi := by
    simp [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal, Real.pi_pos.le]
  rw [hvol, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_mul]

/-- The `k`-th moment of a function on the sphere of radius `r`. -/
private def momS (ff : E3 → ℝ) (kk : ℕ) (rr : ℝ) : ℝ :=
  ∫ ww : S2, ff (rr • (ww : E3)) * realPoly (zonalPoly kk) ww ∂sphereMeasure

/-- The `k`-th moment of the radial derivative on the sphere of radius `r`. -/
private def momD (ff : E3 → ℝ) (kk : ℕ) (rr : ℝ) : ℝ :=
  ∫ ww : S2, ⟪∇ ff (rr • (ww : E3)), (ww : E3)⟫ * realPoly (zonalPoly kk) ww ∂sphereMeasure

private lemma hasDerivAt_momS {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff) (kk : ℕ) (rr : ℝ) :
    HasDerivAt (momS ff kk) (momD ff kk rr) rr :=
  hasDerivAt_sphere_moment (continuous_gradient hf) one_pos
    (fun _ _ _ => (hf.differentiable one_ne_zero _).hasGradientAt) (continuous_realPoly_sphere _)

private lemma continuous_momS {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff) (kk : ℕ) : Continuous (momS ff kk) :=
  continuous_iff_continuousAt.2 fun rr => (hasDerivAt_momS hf kk rr).continuousAt

private lemma continuous_momD {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff) (kk : ℕ) : Continuous (momD ff kk) :=
  continuous_sphB (continuous_gradient hf) (zonalPoly kk)

/-- Green's identity on the sphere of radius `r`. -/
private lemma green_radius {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff) (kk : ℕ) (rr : ℝ) :
    rr * ∫ ww : S2, ⟪cross (∇ ff (rr • (ww : E3))) ww, toroidal (zonalPoly kk) ww⟫ ∂sphereMeasure
      = (kk : ℝ) * (kk + 1) * momS ff kk rr := by
  have hc : ContDiff ℝ 1 (fun yy : E3 => ff (rr • yy)) := hf.comp (contDiff_const_smul rr)
  have h1 := sphere_green (zonalPoly_isHomogeneous kk) (polyLaplacian_zonalPoly kk) hc
  have h2 : ∀ xx : E3, ∇ (fun yy : E3 => ff (rr • yy)) xx = rr • ∇ ff (rr • xx) := fun xx =>
    (gradient_comp_smul (hf.differentiable one_ne_zero) rr xx).gradient
  simp only [h2, cross_smul_left, real_inner_smul_left] at h1
  rw [integral_const_mul] at h1
  exact h1

private lemma integrable_sphere_mul {ff hh : S2 → ℝ} (hf : Continuous ff) (hh1 : Continuous hh) :
    Integrable (fun ww => ff ww * hh ww) sphereMeasure := integrable_sphere (hf.mul hh1)

/-! ### Bessel's inequality on the sphere -/

private lemma sphere_bessel {TT : ℕ → S2 → E3} (hT : ∀ kk, Continuous (TT kk)) {EE : ℕ → ℝ}
    (h2 : ∀ kk, ∫ ww, ⟪TT kk ww, TT kk ww⟫ ∂sphereMeasure = EE kk)
    (h3 : ∀ jj kk, jj ≠ kk → ∫ ww, ⟪TT jj ww, TT kk ww⟫ ∂sphereMeasure = 0) (ss : Finset ℕ) :
    ∀ FF : S2 → E3, Continuous FF → (∀ kk ∈ ss, ∫ ww, ⟪FF ww, TT kk ww⟫ ∂sphereMeasure = EE kk) →
      ∑ kk ∈ ss, EE kk ≤ ∫ ww, ‖FF ww‖ ^ 2 ∂sphereMeasure := by
  induction ss using Finset.induction_on with
  | empty =>
    intro FF _ _
    rw [Finset.sum_empty]
    exact integral_nonneg fun ww => sq_nonneg _
  | insert aa ss ha ih =>
    intro FF hF h1
    have i1 : ∀ kk, Integrable (fun ww => ⟪FF ww, TT kk ww⟫) sphereMeasure := fun kk =>
      integrable_sphere (hF.inner (hT kk))
    have i2 : ∀ jj kk, Integrable (fun ww => ⟪TT jj ww, TT kk ww⟫) sphereMeasure := fun jj kk =>
      integrable_sphere ((hT jj).inner (hT kk))
    have i3 : Integrable (fun ww => ‖FF ww‖ ^ 2) sphereMeasure := integrable_sphere (hF.norm.pow 2)
    have h4 := ih (fun ww => FF ww - TT aa ww) (hF.sub (hT aa)) fun kk hk => by
      simp only [inner_sub_left]
      rw [integral_sub (i1 kk) (i2 aa kk), h1 kk (Finset.mem_insert_of_mem hk),
        h3 aa kk (fun hh => ha (hh ▸ hk)), sub_zero]
    have h5 : ∀ ww, ‖FF ww - TT aa ww‖ ^ 2 = ‖FF ww‖ ^ 2 - 2 * ⟪FF ww, TT aa ww⟫ + ⟪TT aa ww, TT aa ww⟫ :=
      fun ww => by rw [norm_sub_sq_real, real_inner_self_eq_norm_sq]
    have i4 : Integrable (fun ww => ‖FF ww‖ ^ 2 - 2 * ⟪FF ww, TT aa ww⟫) sphereMeasure :=
      i3.sub ((i1 aa).const_mul 2)
    simp_rw [h5] at h4
    rw [integral_add i4 (i2 aa aa), integral_sub i3 ((i1 aa).const_mul 2), integral_const_mul,
      h1 aa (Finset.mem_insert_self _ _), h2 aa] at h4
    rw [Finset.sum_insert ha]
    linarith

private lemma inner_cross_cross (aa bb ww : E3) :
    ⟪cross aa ww, cross bb ww⟫ = ⟪aa, bb⟫ * ‖ww‖ ^ 2 - ⟪aa, ww⟫ * ⟪bb, ww⟫ := by
  simp only [inner_e3, norm_sq_e3, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The energy density of the `k`-th mode on the sphere of radius `r`, times `r²`. -/
private def modeDensity (ff : E3 → ℝ) (kk : ℕ) (rr : ℝ) : ℝ :=
  (2 * (kk : ℝ) + 1) / (4 * Real.pi)
    * (rr ^ 2 * momD ff kk rr ^ 2 + (kk : ℝ) * (kk + 1) * momS ff kk rr ^ 2)

private lemma modeDensity_nonneg (ff : E3 → ℝ) (kk : ℕ) (rr : ℝ) : 0 ≤ modeDensity ff kk rr := by
  unfold modeDensity; positivity

private lemma sum_modeDensity_le {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff) {rr : ℝ} (hr : 0 < rr)
    (ss : Finset ℕ) :
    ∑ kk ∈ ss, modeDensity ff kk rr
      ≤ rr ^ 2 * ∫ ww : S2, ‖∇ ff (rr • (ww : E3))‖ ^ 2 ∂sphereMeasure := by
  let al : ℕ → ℝ := fun kk => (2 * (kk : ℝ) + 1) / (4 * Real.pi) * momD ff kk rr
  let be : ℕ → ℝ := fun kk => (2 * (kk : ℝ) + 1) / (4 * Real.pi) * (momS ff kk rr / rr)
  let TT : ℕ → S2 → E3 := fun kk ww => (al kk * realPoly (zonalPoly kk) ww) • (ww : E3)
    + be kk • (∇ (realPoly (zonalPoly kk)) (ww : E3) - ((kk : ℝ) * realPoly (zonalPoly kk) ww) • (ww : E3))
  have hw : ∀ ww : S2, ⟪(ww : E3), (ww : E3)⟫ = 1 := fun ww => by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ww, one_pow]
  have hP : ∀ kk, Continuous (fun ww : S2 => realPoly (zonalPoly kk) ww) := fun kk =>
    continuous_realPoly_sphere _
  have hT : ∀ kk, Continuous (TT kk) := fun kk =>
    ((continuous_const.mul (hP kk)).smul continuous_subtypeVal).add
      ((((continuous_gradient_realPoly _).comp continuous_subtypeVal).sub
        ((continuous_const.mul (hP kk)).smul continuous_subtypeVal)).const_smul (be kk))
  have hTT : ∀ jj kk ww, ⟪TT jj ww, TT kk ww⟫
      = al jj * al kk * (realPoly (zonalPoly jj) ww * realPoly (zonalPoly kk) ww)
        + be jj * be kk * ⟪cross (∇ (realPoly (zonalPoly jj)) (ww : E3)) ww,
            cross (∇ (realPoly (zonalPoly kk)) (ww : E3)) ww⟫ := by
    intro jj kk ww
    have e1 := inner_gradient_self (zonalPoly_isHomogeneous jj) (ww : E3)
    have e2 := inner_gradient_self (zonalPoly_isHomogeneous kk) (ww : E3)
    rw [inner_cross_cross, norm_eq_of_mem_sphere ww, e1, e2]
    simp only [TT, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hw, e1, real_inner_comm (∇ (realPoly (zonalPoly kk)) (ww : E3)) (ww : E3), e2]
    ring
  have hFT : ∀ kk (ww : S2), ⟪∇ ff (rr • (ww : E3)), TT kk ww⟫
      = al kk * (⟪∇ ff (rr • (ww : E3)), (ww : E3)⟫ * realPoly (zonalPoly kk) ww)
        + be kk * ⟪cross (∇ ff (rr • (ww : E3))) ww, toroidal (zonalPoly kk) ww⟫ := by
    intro kk ww
    have e2 := inner_gradient_self (zonalPoly_isHomogeneous kk) (ww : E3)
    rw [toroidal, inner_cross_cross, norm_eq_of_mem_sphere ww, e2]
    simp only [TT, inner_add_right, inner_sub_right, real_inner_smul_right]
    ring
  have hG : Continuous (fun ww : S2 => ∇ ff (rr • (ww : E3))) :=
    (continuous_gradient hf).comp (continuous_smul_sphere rr)
  have hX : ∀ kk, Continuous (fun ww : S2 => cross (∇ (realPoly (zonalPoly kk)) (ww : E3)) ww) := fun kk =>
    continuous_cross ((continuous_gradient_realPoly _).comp continuous_subtypeVal) continuous_subtypeVal
  have h2 : ∀ jj kk, ∫ ww, ⟪TT jj ww, TT kk ww⟫ ∂sphereMeasure
      = al jj * al kk * ∫ ww : S2, realPoly (zonalPoly jj) ww * realPoly (zonalPoly kk) ww ∂sphereMeasure
        + be jj * be kk * ∫ ww : S2, ⟪cross (∇ (realPoly (zonalPoly jj)) (ww : E3)) ww,
            cross (∇ (realPoly (zonalPoly kk)) (ww : E3)) ww⟫ ∂sphereMeasure := by
    intro jj kk
    simp_rw [hTT]
    rw [integral_add ((integrable_sphere_mul (hP jj) (hP kk)).const_mul _)
      ((integrable_sphere ((hX jj).inner (hX kk))).const_mul _), integral_const_mul, integral_const_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have key := sphere_bessel (TT := TT) hT (EE := fun kk => (rr ^ 2)⁻¹ * modeDensity ff kk rr) ?_ ?_ ss
    (fun ww => ∇ ff (rr • (ww : E3))) hG ?_
  · rw [← Finset.mul_sum, inv_mul_le_iff₀ (by positivity)] at key
    exact key
  · intro kk
    have hk : (2 * (kk : ℝ) + 1) ≠ 0 := by positivity
    rw [h2, integral_sphere_toroidal (zonalPoly_isHomogeneous kk) (zonalPoly_isHomogeneous kk)
      (polyLaplacian_zonalPoly kk) (polyLaplacian_zonalPoly kk), integral_zonal_sq]
    simp only [al, be, modeDensity]
    field_simp
  · intro jj kk hjk
    rw [h2, integral_zonal_of_ne hjk, integral_sphere_toroidal_of_ne hjk (zonalPoly_isHomogeneous jj)
      (zonalPoly_isHomogeneous kk) (polyLaplacian_zonalPoly jj) (polyLaplacian_zonalPoly kk)]
    ring
  · intro kk _
    have hgr := green_radius hf kk rr
    have hY : Continuous (fun ww : S2 =>
        ⟪cross (∇ ff (rr • (ww : E3))) ww, toroidal (zonalPoly kk) ww⟫) :=
      (continuous_cross hG continuous_subtypeVal).inner (hX kk)
    simp_rw [hFT]
    rw [integral_add ((integrable_sphere_mul (hG.inner continuous_subtypeVal) (hP kk)).const_mul _)
      ((integrable_sphere hY).const_mul _),
      integral_const_mul, integral_const_mul]
    change al kk * momD ff kk rr + be kk * _ = _
    have h5 : ∫ ww : S2, ⟪cross (∇ ff (rr • (ww : E3))) ww, toroidal (zonalPoly kk) ww⟫ ∂sphereMeasure
        = (kk : ℝ) * (kk + 1) * momS ff kk rr / rr := by
      rw [eq_div_iff hr.ne', ← hgr]; ring
    rw [h5]
    simp only [al, be, modeDensity]
    field_simp

/-! ### The moments of the flux function outside the current -/

private lemma cross_cross_left (aa bb cc : E3) :
    cross (cross aa bb) cc = ⟪aa, cc⟫ • bb - ⟪bb, cc⟫ • aa := by
  ext kk
  fin_cases kk <;> simp [cross, inner_e3] <;> ring

private lemma inner_azimuthal_self (xx : E3) : ⟪azimuthal xx, xx⟫ = 0 := by
  rw [azimuthal_apply, inner_e3]
  simp
  ring

private lemma contDiff_poloidalFlux {BB : E3 → E3} (hB : Continuous BB)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪BB xx, ∇ ph xx⟫ = 0) :
    ContDiff ℝ 1 (poloidalFlux BB) := by
  have h1 := fun xx => hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_poloidalFlux hB hg xx)
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun xx => (h1 xx).differentiableAt, ?_⟩
  rw [funext fun xx => (h1 xx).fderiv]
  exact (InnerProductSpace.toDual ℝ E3).continuous.comp
    (continuous_cross continuous_azimuthal (continuous_axMeanField hB))

/-- `(2n+3) ∮ ψ P_{n+1} = -r² ∮ B_r (P_n - P_{n+2})`. -/
private lemma momS_poloidalFlux {BB : E3 → E3} (hB : Continuous BB)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪BB xx, ∇ ph xx⟫ = 0)
    (nn : ℕ) (rr : ℝ) :
    (2 * (nn : ℝ) + 3) * momS (poloidalFlux BB) (nn + 1) rr
      = -(rr ^ 2 * (sphB BB (zonalPoly nn) rr - sphB BB (zonalPoly (nn + 2)) rr)) := by
  have h1 := green_radius (contDiff_poloidalFlux hB hg) (nn + 1) rr
  let VV : S2 → E3 := fun ww =>
    (realPoly (zonalPoly nn) ww - realPoly (zonalPoly (nn + 2)) ww) • (ww : E3)
  have hVc : Continuous VV :=
    ((continuous_realPoly_sphere _).sub (continuous_realPoly_sphere _)).smul continuous_subtypeVal
  have hVr : ∀ (tt : ℝ) (ww : S2), VV (rotS tt ww) = rotZ tt (VV ww) := by
    intro tt ww
    change (realPoly (zonalPoly nn) (rotZ tt ww) - realPoly (zonalPoly (nn + 2)) (rotZ tt ww))
      • rotZ tt (ww : E3) = _
    rw [zonalPoly_rotZ, zonalPoly_rotZ, rotZ_smul]
  have h2 : ∀ ww : S2, (2 * (nn : ℝ) + 3)
        * ⟪cross (∇ (poloidalFlux BB) (rr • (ww : E3))) ww, toroidal (zonalPoly (nn + 1)) ww⟫
      = -(rr * ((nn + 1) * (nn + 2))) * ⟪axMeanField BB (rr • (ww : E3)), VV ww⟫ := by
    intro ww
    have h3 := zonalPoly_tangential nn ww
    rw [(hasGradientAt_poloidalFlux hB hg _).gradient, cross_cross_left, azimuthal_smul]
    simp only [VV, inner_sub_left, real_inner_smul_left, real_inner_smul_right, inner_azimuthal_self]
    linear_combination (-(⟪axMeanField BB (rr • (ww : E3)), (ww : E3)⟫ * rr)) * h3
  have h4 : ∫ ww : S2, ⟪BB (rr • (ww : E3)), VV ww⟫ ∂sphereMeasure
      = sphB BB (zonalPoly nn) rr - sphB BB (zonalPoly (nn + 2)) rr := by
    have hBc : Continuous (fun ww : S2 => ⟪BB (rr • (ww : E3)), (ww : E3)⟫) :=
      (hB.comp (continuous_smul_sphere _)).inner continuous_subtypeVal
    unfold sphB
    rw [← integral_sub (integrable_sphere_mul hBc (continuous_realPoly_sphere _))
      (integrable_sphere_mul hBc (continuous_realPoly_sphere _))]
    refine integral_congr_ae (ae_of_all _ fun ww => ?_)
    simp only [VV, real_inner_smul_right]
    ring
  have h5 : (2 * (nn : ℝ) + 3) * ∫ ww : S2, ⟪cross (∇ (poloidalFlux BB) (rr • (ww : E3))) ww,
        toroidal (zonalPoly (nn + 1)) ww⟫ ∂sphereMeasure
      = -(rr * ((nn + 1) * (nn + 2))) * (sphB BB (zonalPoly nn) rr - sphB BB (zonalPoly (nn + 2)) rr) := by
    rw [← integral_const_mul]
    simp_rw [h2]
    rw [integral_const_mul, integral_axMeanField_inner hB rr hVc hVr, h4]
  have hn : ((nn : ℝ) + 1) * (nn + 2) ≠ 0 := by positivity
  refine mul_left_cancel₀ hn ?_
  push_cast at h1
  linear_combination (-(2 * (nn : ℝ) + 3)) * h1 + rr * h5

private lemma realPoly_zonalPoly_one (xx : E3) : realPoly (zonalPoly 1) xx = xx 2 := by
  rw [realPoly_zonalPoly 1 1 (by omega)]; simp [zonCoef_zero]

/-- `∮ ∂_r ψ = r (∮ B_z - ∮ B_r cos θ)`. -/
private lemma momD_poloidalFlux_zero {BB : E3 → E3} (hB : Continuous BB)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪BB xx, ∇ ph xx⟫ = 0) (rr : ℝ) :
    momD (poloidalFlux BB) 0 rr = rr * (sphG BB (zonalPoly 1) rr - sphB BB (zonalPoly 1) rr) := by
  let VV : S2 → E3 := fun ww => basisVec 2 - (ww : E3) 2 • (ww : E3)
  have hVc : Continuous VV :=
    continuous_const.sub (((continuous_coord 2).comp continuous_subtypeVal).smul continuous_subtypeVal)
  have hVr : ∀ (tt : ℝ) (ww : S2), VV (rotS tt ww) = rotZ tt (VV ww) := by
    intro tt ww
    change basisVec 2 - (rotZ tt (ww : E3)) 2 • rotZ tt (ww : E3) = rotZEquiv tt (VV ww)
    rw [map_sub, map_smul]
    simp [VV, rotZEquiv, rotZ_basisVec_two, rotZ_apply_two]
  have hgr : ∀ xx : E3, ∇ (realPoly (zonalPoly 1)) xx = basisVec 2 := by
    intro xx
    have h1 : realPoly (zonalPoly 1) = realPoly (MvPolynomial.X 2) := by
      funext yy; rw [realPoly_zonalPoly_one]; simp [realPoly]
    ext kk
    rw [h1, gradient_realPoly, basisVec_apply]
    by_cases hk : kk = 2
    · subst hk; simp [realPoly]
    · simp [realPoly, hk, MvPolynomial.pderiv_X_of_ne (Ne.symm hk)]
  have h2 : ∀ ww : S2, ⟪∇ (poloidalFlux BB) (rr • (ww : E3)), (ww : E3)⟫ * realPoly (zonalPoly 0) ww
      = rr * ⟪axMeanField BB (rr • (ww : E3)), VV ww⟫ := by
    intro ww
    rw [realPoly_zonalPoly_zero, mul_one, (hasGradientAt_poloidalFlux hB hg _).gradient, inner_cross_left,
      azimuthal_smul, cross_smul_right, real_inner_smul_right, cross_self_azimuthal,
      norm_eq_of_mem_sphere ww, one_pow, one_smul]
  unfold momD
  simp_rw [h2]
  rw [integral_const_mul, integral_axMeanField_inner hB rr hVc hVr]
  congr 1
  have hBc : Continuous (fun ww : S2 => BB (rr • (ww : E3))) := hB.comp (continuous_smul_sphere _)
  unfold sphB sphG
  simp_rw [hgr]
  rw [← integral_sub (integrable_sphere (hBc.inner continuous_const))
    (integrable_sphere_mul (hBc.inner continuous_subtypeVal) (continuous_realPoly_sphere _))]
  refine integral_congr_ae (ae_of_all _ fun ww => ?_)
  simp only [VV, inner_sub_right, real_inner_smul_right, realPoly_zonalPoly_one]
  ring

/-! ### The energy of a mode in closed form -/

private lemma integral_Ioi_inv_pow {RR : ℝ} (hR : 0 < RR) (nn : ℕ) :
    IntegrableOn (fun rr : ℝ => (rr ^ (nn + 2))⁻¹) (Ioi RR) ∧
    ∫ rr in Ioi RR, (rr ^ (nn + 2))⁻¹ = ((nn : ℝ) + 1)⁻¹ * (RR ^ (nn + 1))⁻¹ := by
  have hlt : (-((nn : ℝ) + 2)) < -1 := by have : (0 : ℝ) ≤ nn := Nat.cast_nonneg nn; linarith
  have hcongr : ∀ rr ∈ Ioi RR, rr ^ (-((nn : ℝ) + 2)) = (rr ^ (nn + 2))⁻¹ := by
    intro rr hr
    rw [Real.rpow_neg (hR.trans hr).le, show ((nn : ℝ) + 2) = ((nn + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  refine ⟨(integrableOn_Ioi_rpow_of_lt hlt hR).congr_fun hcongr measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, integral_Ioi_rpow_of_lt hlt hR,
    show -((nn : ℝ) + 2) + 1 = -((nn + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hR.le,
    Real.rpow_natCast]
  push_cast
  rw [neg_div_neg_eq]
  field_simp

/-- The coefficient of `r^{-(k-1)}` in the `k`-th mode. -/
private def innerCoef (aa : ℝ) (gg : ℕ → ℝ) (kk : ℕ) : ℝ :=
  if kk ≤ 1 then 0 else fluxCoefficient aa gg (kk - 1)

private lemma fluxMode_eq (aa : ℝ) (gg : ℕ → ℝ) (kk : ℕ) (rr : ℝ) :
    fluxMode aa gg kk rr
      = fluxCoefficient aa gg (kk + 1) * (rr ^ (kk + 1))⁻¹ - innerCoef aa gg kk * (rr ^ (kk - 1))⁻¹ := by
  unfold fluxMode innerCoef
  split_ifs <;> simp [div_eq_mul_inv]

private lemma hasDerivAt_fluxMode (aa : ℝ) (gg : ℕ → ℝ) (kk : ℕ) {rr : ℝ} (hr : rr ≠ 0) :
    HasDerivAt (fluxMode aa gg kk)
      (-((kk : ℝ) + 1) * fluxCoefficient aa gg (kk + 1) * (rr ^ (kk + 2))⁻¹
        + ((kk : ℝ) - 1) * innerCoef aa gg kk * (rr ^ kk)⁻¹) rr := by
  have h1 := ((hasDerivAt_inv_pow (kk + 1) hr).const_mul (fluxCoefficient aa gg (kk + 1))).fun_sub
    ((hasDerivAt_inv_pow (kk - 1) hr).const_mul (innerCoef aa gg kk))
  rw [funext (fluxMode_eq aa gg kk)]
  refine h1.congr_deriv ?_
  rcases kk with _ | kk
  · simp [innerCoef]
  · rw [Nat.add_sub_cancel]
    push_cast
    ring

/-- The energy of the mode `0`. -/
private lemma modeEnergy_zero {aa RR : ℝ} (hR : 0 < RR) (gg : ℕ → ℝ) :
    modeEnergy aa RR gg 0 = 4 * Real.pi * (fluxCoefficient aa gg 1 ^ 2 * (RR ^ 1)⁻¹) := by
  have h1 : ∀ rr ∈ Ioi RR, rr ^ 2 * deriv (fluxMode aa gg 0) rr ^ 2
      + ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + 1) * fluxMode aa gg 0 rr ^ 2
      = fluxCoefficient aa gg 1 ^ 2 * (rr ^ (0 + 2))⁻¹ := by
    intro rr hr
    have hr0 : rr ≠ 0 := (hR.trans hr).ne'
    rw [(hasDerivAt_fluxMode aa gg 0 hr0).deriv]
    simp [innerCoef]
    field_simp
  unfold modeEnergy
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul, (integral_Ioi_inv_pow hR 0).2]
  simp

/-- The energy of the mode `1`. -/
private lemma modeEnergy_one {aa RR : ℝ} (hR : 0 < RR) (gg : ℕ → ℝ) :
    modeEnergy aa RR gg 1 = 4 * Real.pi * (fluxCoefficient aa gg 2 ^ 2 * (RR ^ 3)⁻¹) := by
  have h1 : ∀ rr ∈ Ioi RR, rr ^ 2 * deriv (fluxMode aa gg 1) rr ^ 2
      + ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * fluxMode aa gg 1 rr ^ 2
      = 6 * fluxCoefficient aa gg 2 ^ 2 * (rr ^ (2 + 2))⁻¹ := by
    intro rr hr
    have hr0 : rr ≠ 0 := (hR.trans hr).ne'
    rw [(hasDerivAt_fluxMode aa gg 1 hr0).deriv, fluxMode_eq]
    simp [innerCoef]
    field_simp
    ring
  unfold modeEnergy
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul, (integral_Ioi_inv_pow hR 2).2,
    fluxMode_eq]
  simp [innerCoef]
  field_simp
  ring

/-- The energy of the mode `k = n + 2`. -/
private lemma modeEnergy_add_two {aa RR : ℝ} (hR : 0 < RR) (gg : ℕ → ℝ) (nn : ℕ) :
    modeEnergy aa RR gg (nn + 2) = 4 * Real.pi *
      (fluxCoefficient aa gg (nn + 3) ^ 2 * (RR ^ (2 * nn + 5))⁻¹
        - 2 * fluxCoefficient aa gg (nn + 3) * fluxCoefficient aa gg (nn + 1) * (RR ^ (2 * nn + 3))⁻¹
        + (2 * nn + 3) ^ 2 / ((2 * nn + 5) * (2 * nn + 1)) * fluxCoefficient aa gg (nn + 1) ^ 2
          * (RR ^ (2 * nn + 1))⁻¹) := by
  have hic : innerCoef aa gg (nn + 2) = fluxCoefficient aa gg (nn + 1) := by simp [innerCoef]
  have hf : ∀ rr : ℝ, fluxMode aa gg (nn + 2) rr = fluxCoefficient aa gg (nn + 3) * (rr ^ (nn + 3))⁻¹
      - fluxCoefficient aa gg (nn + 1) * (rr ^ (nn + 1))⁻¹ := fun rr => by rw [fluxMode_eq, hic]; rfl
  set cp := fluxCoefficient aa gg (nn + 3) with hcp
  set cq := fluxCoefficient aa gg (nn + 1) with hcq
  have h1 : ∀ rr ∈ Ioi RR, rr ^ 2 * deriv (fluxMode aa gg (nn + 2)) rr ^ 2
      + ((nn + 2 : ℕ) : ℝ) * (((nn + 2 : ℕ) : ℝ) + 1) * fluxMode aa gg (nn + 2) rr ^ 2
      = cp ^ 2 * ((nn + 3) ^ 2 + (nn + 2) * (nn + 3)) * (rr ^ ((2 * nn + 4) + 2))⁻¹
        - 2 * cp * cq * ((nn + 3) * (nn + 1) + (nn + 2) * (nn + 3)) * (rr ^ ((2 * nn + 2) + 2))⁻¹
        + cq ^ 2 * ((nn + 1) ^ 2 + (nn + 2) * (nn + 3)) * (rr ^ ((2 * nn) + 2))⁻¹ := by
    intro rr hr
    have hr0 : rr ≠ 0 := (hR.trans hr).ne'
    have e1 : (rr ^ (nn + 2 + 2))⁻¹ = rr⁻¹ ^ nn * rr⁻¹ ^ 4 := by rw [← inv_pow, ← pow_add]
    have e2 : (rr ^ (nn + 2))⁻¹ = rr⁻¹ ^ nn * rr⁻¹ ^ 2 := by rw [← inv_pow, ← pow_add]
    have e3 : (rr ^ (nn + 3))⁻¹ = rr⁻¹ ^ nn * rr⁻¹ ^ 3 := by rw [← inv_pow, ← pow_add]
    have e4 : (rr ^ (nn + 1))⁻¹ = rr⁻¹ ^ nn * rr⁻¹ := by rw [← inv_pow, ← pow_succ]
    have e5 : (rr ^ ((2 * nn + 4) + 2))⁻¹ = (rr⁻¹ ^ nn) ^ 2 * rr⁻¹ ^ 6 := by
      rw [← inv_pow, ← pow_mul, ← pow_add]; congr 1; ring
    have e6 : (rr ^ ((2 * nn + 2) + 2))⁻¹ = (rr⁻¹ ^ nn) ^ 2 * rr⁻¹ ^ 4 := by
      rw [← inv_pow, ← pow_mul, ← pow_add]; congr 1; ring
    have e7 : (rr ^ ((2 * nn) + 2))⁻¹ = (rr⁻¹ ^ nn) ^ 2 * rr⁻¹ ^ 2 := by
      rw [← inv_pow, ← pow_mul, ← pow_add]; congr 1; ring
    have e8 : rr ^ 2 * rr⁻¹ ^ 2 = 1 := by field_simp
    rw [(hasDerivAt_fluxMode aa gg (nn + 2) hr0).deriv, hf, hic, e1, e2, e3, e4, e5, e6, e7]
    push_cast
    generalize rr⁻¹ ^ nn = uu at *
    generalize rr⁻¹ = vv at *
    linear_combination (uu ^ 2 * vv ^ 2 * (cp * vv ^ 2 * (nn + 3) - cq * (nn + 1)) ^ 2) * e8
  have i1 := integral_Ioi_inv_pow hR (2 * nn + 4)
  have i2 := integral_Ioi_inv_pow hR (2 * nn + 2)
  have i3 := integral_Ioi_inv_pow hR (2 * nn)
  have i12 : IntegrableOn (fun rr : ℝ =>
      cp ^ 2 * ((nn + 3) ^ 2 + (nn + 2) * (nn + 3)) * (rr ^ ((2 * nn + 4) + 2))⁻¹
        - 2 * cp * cq * ((nn + 3) * (nn + 1) + (nn + 2) * (nn + 3)) * (rr ^ ((2 * nn + 2) + 2))⁻¹) (Ioi RR) :=
    (i1.1.const_mul _).sub (i2.1.const_mul _)
  unfold modeEnergy
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_add i12 (i3.1.const_mul _),
    integral_sub (i1.1.const_mul _) (i2.1.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, i1.2, i2.2, i3.2, hf]
  have e3 : (RR ^ (nn + 3))⁻¹ = RR⁻¹ ^ nn * RR⁻¹ ^ 3 := by rw [← inv_pow, ← pow_add]
  have e4 : (RR ^ (nn + 1))⁻¹ = RR⁻¹ ^ nn * RR⁻¹ := by rw [← inv_pow, ← pow_succ]
  have e5 : (RR ^ (2 * nn + 5))⁻¹ = (RR⁻¹ ^ nn) ^ 2 * RR⁻¹ ^ 5 := by
    rw [← inv_pow, ← pow_mul, ← pow_add]; congr 1; ring
  have e6 : (RR ^ (2 * nn + 3))⁻¹ = (RR⁻¹ ^ nn) ^ 2 * RR⁻¹ ^ 3 := by
    rw [← inv_pow, ← pow_mul, ← pow_add]; congr 1; ring
  have e7 : (RR ^ (2 * nn + 1))⁻¹ = (RR⁻¹ ^ nn) ^ 2 * RR⁻¹ ^ 1 := by
    rw [← inv_pow, ← pow_mul, ← pow_add]; congr 1; ring
  have e8 : RR * RR⁻¹ = 1 := mul_inv_cancel₀ hR.ne'
  rw [show 2 * nn + 4 + 1 = 2 * nn + 5 by ring, show 2 * nn + 2 + 1 = 2 * nn + 3 by ring, e3, e4, e5, e6, e7]
  push_cast
  generalize RR⁻¹ ^ nn = uu at *
  generalize RR⁻¹ = vv at *
  have hn : (0 : ℝ) ≤ nn := Nat.cast_nonneg nn
  have d1 : (2 * (nn : ℝ) + 5) ≠ 0 := by positivity
  have d2 : (2 * (nn : ℝ) + 3) ≠ 0 := by positivity
  have d3 : (2 * (nn : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((nn : ℝ) + 2) * RR * (cp * (uu * vv ^ 3) - cq * (uu * vv)) ^ 2
      = (nn + 2) * uu ^ 2 * vv * (cp * vv ^ 2 - cq) ^ 2 := by
    linear_combination ((nn : ℝ) + 2) * uu ^ 2 * vv * (cp * vv ^ 2 - cq) ^ 2 * e8
  rw [h2]
  field_simp
  ring

/-! ### The exterior modes and the radial integration -/

private lemma flux_moments_exterior {mu0 aa RR : ℝ} (hR : 0 < RR) {Om : Set E3} (hO : MeasurableSet Om)
    (hsub : Om ⊆ Metric.closedBall 0 RR) {JJ BB : E3 → E3} (hB : Continuous BB)
    (hF : IsFieldOf mu0 Om JJ BB) {gg : ℕ → ℝ} {KK : ℕ}
    (hg : ∀ ll, 1 ≤ ll → ll ≤ KK + 1 → HasGaussCoefficient Om BB aa ll (zonalPoly ll) (gg ll))
    {kk : ℕ} (hk : kk ≤ KK) :
    (1 ≤ kk → ∀ rr ∈ Ioi RR, momS (poloidalFlux BB) kk rr
      = 4 * Real.pi / (2 * kk + 1) * fluxMode aa gg kk rr) ∧
    ∀ rr ∈ Ioi RR, momD (poloidalFlux BB) kk rr
      = 4 * Real.pi / (2 * kk + 1) * deriv (fluxMode aa gg kk) rr := by
  have hpsi := contDiff_poloidalFlux hB hF.gauss
  have hext : ∀ ll, 1 ≤ ll → ll ≤ KK + 1 → ∀ rr ∈ Ioi RR, sphG BB (zonalPoly ll) rr = 0 ∧
      sphB BB (zonalPoly ll) rr = 4 * Real.pi * fluxCoefficient aa gg ll * (rr ^ (ll + 2))⁻¹ := by
    intro ll h1 h2 rr hr
    have h3 := exterior_moments hR hO hsub hB hF (zonalPoly_isHomogeneous ll) (polyLaplacian_zonalPoly ll)
      (hg ll h1 h2) rr hr
    refine ⟨h3.1, ?_⟩
    have h4 : rr ^ (ll + 2) ≠ 0 := pow_ne_zero _ (hR.trans hr).ne'
    rw [eq_mul_inv_iff_mul_eq₀ h4, mul_comm, h3.2]
    rfl
  rcases kk with _ | nn
  · refine ⟨fun h0 => absurd h0 (by omega), fun rr hr => ?_⟩
    have hr0 : rr ≠ 0 := (hR.trans hr).ne'
    obtain ⟨h1, h2⟩ := hext 1 le_rfl (by omega) rr hr
    rw [momD_poloidalFlux_zero hB hF.gauss, h1, h2, (hasDerivAt_fluxMode aa gg 0 hr0).deriv]
    simp [innerCoef]
    field_simp
  · have hS : ∀ rr ∈ Ioi RR, momS (poloidalFlux BB) (nn + 1) rr
        = 4 * Real.pi / (2 * ((nn + 1 : ℕ) : ℝ) + 1) * fluxMode aa gg (nn + 1) rr := by
      intro rr hr
      have hr0 : rr ≠ 0 := (hR.trans hr).ne'
      have h1 := momS_poloidalFlux hB hF.gauss nn rr
      have h2 := (hext (nn + 2) (by omega) (by omega) rr hr).2
      have h3 : sphB BB (zonalPoly nn) rr
          = 4 * Real.pi * innerCoef aa gg (nn + 1) * (rr ^ (nn + 2))⁻¹ := by
        rcases nn with _ | nn
        · rw [total_flux_zero hB hF (hR.trans hr)]; simp [innerCoef]
        · rw [(hext (nn + 1) (by omega) (by omega) rr hr).2]; simp [innerCoef]
      rw [h2, h3] at h1
      rw [fluxMode_eq, Nat.add_sub_cancel]
      push_cast
      have hn : (2 * (nn : ℝ) + 3) ≠ 0 := by positivity
      refine mul_left_cancel₀ hn ?_
      rw [h1, show 2 * ((nn : ℝ) + 1) + 1 = 2 * nn + 3 by ring]
      field_simp
      ring
    refine ⟨fun _ => hS, fun rr hr => ?_⟩
    have hr0 : rr ≠ 0 := (hR.trans hr).ne'
    have h1 := hasDerivAt_fluxMode aa gg (nn + 1) hr0
    have h2 : HasDerivAt (momS (poloidalFlux BB) (nn + 1)) (4 * Real.pi / (2 * ((nn + 1 : ℕ) : ℝ) + 1)
        * deriv (fluxMode aa gg (nn + 1)) rr) rr := by
      rw [h1.deriv]
      refine (h1.const_mul _).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hr] with tt ht using hS tt ht
    exact (hasDerivAt_momS hpsi (nn + 1) rr).unique h2

private lemma continuous_modeDensity {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff) (kk : ℕ) :
    Continuous (modeDensity ff kk) :=
  continuous_const.mul (((continuous_pow 2).mul ((continuous_momD hf kk).pow 2)).add
    (continuous_const.mul ((continuous_momS hf kk).pow 2)))

/-- Inside the ball the energy of a mode is at least that of its harmonic extension. -/
private lemma interior_energy {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff) (kk : ℕ) {RR : ℝ} (hR : 0 < RR) :
    (2 * (kk : ℝ) + 1) / (4 * Real.pi) * (kk * RR * momS ff kk RR ^ 2)
      ≤ ∫ rr in Ioc 0 RR, modeDensity ff kk rr := by
  have hS := continuous_momS hf kk
  have hD := continuous_momD hf kk
  have hder : ∀ rr ∈ uIcc 0 RR, HasDerivAt (fun tt => (2 * (kk : ℝ) + 1) / (4 * Real.pi) * (kk * (tt * momS ff kk tt ^ 2)))
      ((2 * (kk : ℝ) + 1) / (4 * Real.pi)
        * (kk * (momS ff kk rr ^ 2 + rr * (2 * momS ff kk rr * momD ff kk rr)))) rr := by
    intro rr _
    have h1 := (hasDerivAt_id rr).fun_mul ((hasDerivAt_momS hf kk rr).fun_pow 2)
    refine ((h1.const_mul (kk : ℝ)).const_mul _).congr_deriv ?_
    simp
  have hcont : Continuous (fun rr => (2 * (kk : ℝ) + 1) / (4 * Real.pi)
      * (kk * (momS ff kk rr ^ 2 + rr * (2 * momS ff kk rr * momD ff kk rr)))) := by fun_prop
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 RR)
  rw [← intervalIntegral.integral_of_le hR.le]
  calc (2 * (kk : ℝ) + 1) / (4 * Real.pi) * (kk * RR * momS ff kk RR ^ 2)
      = ∫ rr in (0 : ℝ)..RR, (2 * (kk : ℝ) + 1) / (4 * Real.pi)
          * (kk * (momS ff kk rr ^ 2 + rr * (2 * momS ff kk rr * momD ff kk rr))) := by rw [h2]; ring
    _ ≤ ∫ rr in (0 : ℝ)..RR, modeDensity ff kk rr := by
      refine intervalIntegral.integral_mono_on hR.le (hcont.intervalIntegrable 0 RR)
        ((continuous_modeDensity hf kk).intervalIntegrable 0 RR) fun rr _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [sq_nonneg (rr * momD ff kk rr - kk * momS ff kk rr)]

private lemma integrableOn_modeDensity {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff)
    (hi : Integrable (fun xx => ‖∇ ff xx‖ ^ 2)) (kk : ℕ) :
    IntegrableOn (modeDensity ff kk) (Ioi 0) := by
  refine (integral_polar_eq hi).1.mono' (continuous_modeDensity hf kk).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with rr hr
  rw [Real.norm_of_nonneg (modeDensity_nonneg ff kk rr)]
  simpa using sum_modeDensity_le hf (mem_Ioi.1 hr) {kk}

private lemma modeEnergy_le {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff)
    (hi : Integrable (fun xx => ‖∇ ff xx‖ ^ 2)) {aa RR : ℝ} (hR : 0 < RR) {gg : ℕ → ℝ} {kk : ℕ}
    (hS : 1 ≤ kk → ∀ rr ∈ Ioi RR, momS ff kk rr = 4 * Real.pi / (2 * kk + 1) * fluxMode aa gg kk rr)
    (hD : ∀ rr ∈ Ioi RR, momD ff kk rr = 4 * Real.pi / (2 * kk + 1) * deriv (fluxMode aa gg kk) rr) :
    modeEnergy aa RR gg kk ≤ ∫ rr in Ioi (0 : ℝ), modeDensity ff kk rr := by
  have hint := integrableOn_modeDensity hf hi kk
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hk : (2 * (kk : ℝ) + 1) ≠ 0 := by positivity
  have hSR : (kk : ℝ) * momS ff kk RR = kk * (4 * Real.pi / (2 * kk + 1) * fluxMode aa gg kk RR) := by
    rcases Nat.eq_zero_or_pos kk with h0 | h0
    · simp [h0]
    · congr 1
      have h1 : Tendsto (momS ff kk) (𝓝[>] RR) (𝓝 (momS ff kk RR)) :=
        ((continuous_momS hf kk).tendsto RR).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun rr => 4 * Real.pi / (2 * (kk : ℝ) + 1) * fluxMode aa gg kk rr) (𝓝[>] RR)
          (𝓝 (4 * Real.pi / (2 * kk + 1) * fluxMode aa gg kk RR)) :=
        ((hasDerivAt_fluxMode aa gg kk hR.ne').continuousAt.tendsto.const_mul _).mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique h1 (h2.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with rr hr using (hS h0 rr hr).symm
  have hout : ∀ rr ∈ Ioi RR, modeDensity ff kk rr = 4 * Real.pi / (2 * kk + 1)
      * (rr ^ 2 * deriv (fluxMode aa gg kk) rr ^ 2 + kk * (kk + 1) * fluxMode aa gg kk rr ^ 2) := by
    intro rr hr
    unfold modeDensity
    rw [hD rr hr]
    rcases Nat.eq_zero_or_pos kk with h0 | h0
    · subst h0
      simp
      field_simp
    · rw [hS h0 rr hr]
      field_simp
  rw [← Ioc_union_Ioi_eq_Ioi hR.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hR.le)),
    setIntegral_congr_fun measurableSet_Ioi hout, integral_const_mul]
  unfold modeEnergy
  rw [mul_add]
  refine add_le_add (le_trans (le_of_eq ?_) (interior_energy hf kk hR)) le_rfl
  have h3 : (kk : ℝ) * RR * momS ff kk RR ^ 2
      = RR * (kk * (4 * Real.pi / (2 * kk + 1) * fluxMode aa gg kk RR)) * momS ff kk RR := by
    rw [← hSR]; ring
  have h4 : (kk : ℝ) * RR * momS ff kk RR ^ 2
      = kk * RR * (4 * Real.pi / (2 * kk + 1) * fluxMode aa gg kk RR) ^ 2 := by
    rw [h3]
    linear_combination (RR * (4 * Real.pi / (2 * kk + 1) * fluxMode aa gg kk RR)) * hSR
  rw [h4]
  field_simp

/-- The Dirichlet energy of the flux function is at least the energy of its modes `0, …, K`. -/
theorem multipole_floor {mu0 aa RR : ℝ} (ha : 0 < aa) (hR : 0 < RR) {Om : Set E3} (hO : MeasurableSet Om)
    (hsub : Om ⊆ Metric.closedBall 0 RR) {JJ BB : E3 → E3} (hJ : IntegrableOn JJ Om) (hB : Continuous BB)
    (hF : IsFieldOf mu0 Om JJ BB) {gg : ℕ → ℝ} {KK : ℕ}
    (hg : ∀ ll, 1 ≤ ll → ll ≤ KK + 1 → HasGaussCoefficient Om BB aa ll (zonalPoly ll) (gg ll))
    (hi : Integrable (fun xx => ‖∇ (poloidalFlux BB) xx‖ ^ 2)) :
    ∑ kk ∈ Finset.range (KK + 1), modeEnergy aa RR gg kk ≤ ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2 := by
  have _ := ha
  have _ := hJ
  have hpsi := contDiff_poloidalFlux hB hF.gauss
  have hpol := integral_polar_eq hi
  have hint := fun kk : ℕ => integrableOn_modeDensity hpsi hi kk
  calc ∑ kk ∈ Finset.range (KK + 1), modeEnergy aa RR gg kk
      ≤ ∑ kk ∈ Finset.range (KK + 1), ∫ rr in Ioi (0 : ℝ), modeDensity (poloidalFlux BB) kk rr := by
        refine Finset.sum_le_sum fun kk hk => ?_
        have h1 := flux_moments_exterior hR hO hsub hB hF hg (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
        exact modeEnergy_le hpsi hi hR h1.1 h1.2
    _ = ∫ rr in Ioi (0 : ℝ), ∑ kk ∈ Finset.range (KK + 1), modeDensity (poloidalFlux BB) kk rr :=
        (integral_finsetSum _ fun kk _ => hint kk).symm
    _ ≤ ∫ rr in Ioi (0 : ℝ), rr ^ 2 * ∫ ww : S2, ‖∇ (poloidalFlux BB) (rr • (ww : E3))‖ ^ 2 ∂sphereMeasure :=
        setIntegral_mono_on (integrable_finsetSum _ fun kk _ => hint kk) hpol.1 measurableSet_Ioi
          fun rr hr => sum_modeDensity_le hpsi hr _
    _ = ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2 := hpol.2.symm

private lemma sum_Icc_one (ff : ℕ → ℝ) (NN : ℕ) :
    ∑ ll ∈ Finset.Icc 1 NN, ff ll = ∑ ii ∈ Finset.range NN, ff (ii + 1) := by
  induction NN with
  | zero => simp
  | succ nn ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- The diagonal part of the energy for the degree `n + 1`. -/
private def diagTerm (aa RR : ℝ) (gg : ℕ → ℝ) (nn : ℕ) : ℝ :=
  4 * Real.pi * ((1 + (2 * (nn : ℝ) + 3) ^ 2 / ((2 * nn + 5) * (2 * nn + 1)))
    * fluxCoefficient aa gg (nn + 1) ^ 2 * (RR ^ (2 * nn + 1))⁻¹)

/-- The coupling of the degrees `n + 1` and `n + 3`. -/
private def offTerm (aa RR : ℝ) (gg : ℕ → ℝ) (nn : ℕ) : ℝ :=
  4 * Real.pi * (fluxCoefficient aa gg (nn + 3) * fluxCoefficient aa gg (nn + 1) * (RR ^ (2 * nn + 3))⁻¹)

private lemma zonalForm_term (aa RR : ℝ) (gg : ℕ → ℝ) (ii jj : ℕ) :
    gg (ii + 1) * zonalForm aa RR (ii + 1) (jj + 1) * gg (jj + 1)
      = (if ii = jj then diagTerm aa RR gg ii else 0)
        + (if jj = ii + 2 then -offTerm aa RR gg ii else 0)
        + (if ii = jj + 2 then -offTerm aa RR gg jj else 0) := by
  have hoff : ∀ nn : ℕ, gg (nn + 1) * (-(4 * Real.pi * ((((nn + 1 : ℕ) : ℝ) + 1) * (((nn + 1 : ℕ) : ℝ) + 3)
      / ((2 * ((nn + 1 : ℕ) : ℝ) + 1) * (2 * ((nn + 1 : ℕ) : ℝ) + 5)))
      * (aa ^ (2 * (nn + 1) + 6) / RR ^ (2 * (nn + 1) + 1)))) * gg (nn + 3) = -offTerm aa RR gg nn := by
    intro nn
    unfold offTerm fluxCoefficient
    rw [show 2 * (nn + 1) + 6 = (nn + 3 + 2) + (nn + 1 + 2) by ring, pow_add,
      show 2 * (nn + 1) + 1 = 2 * nn + 3 by ring]
    push_cast
    rw [show 2 * ((nn : ℝ) + 1) + 5 = 2 * (nn + 3) + 1 by ring, show (nn : ℝ) + 1 + 3 = nn + 3 + 1 by ring]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  unfold zonalForm
  by_cases h1 : ii = jj
  · subst h1
    simp only [if_true, show ¬ (ii = ii + 2) by omega, if_false, add_zero]
    unfold diagTerm fluxCoefficient
    rw [show 2 * (ii + 1) + 4 = 2 * (ii + 1 + 2) by ring, show 2 * (ii + 1) - 1 = 2 * ii + 1 by omega,
      pow_mul']
    push_cast
    rw [show 2 * ((ii : ℝ) + 1) + 3 = 2 * ii + 5 by ring, show 2 * ((ii : ℝ) + 1) - 1 = 2 * ii + 1 by ring]
    have d1 : (2 * (ii : ℝ) + 5) ≠ 0 := by positivity
    have d3 : (2 * (ii : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (1 + (2 * (ii : ℝ) + 3) ^ 2 / ((2 * ii + 5) * (2 * ii + 1)))
        = (8 * ((ii : ℝ) + 1) ^ 2 + 8 * (ii + 1) - 2) / ((2 * ii + 5) * (2 * ii + 1)) := by
      field_simp
      ring
    rw [h2]
    simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]
    ring
  · by_cases h2 : jj = ii + 2
    · subst h2
      rw [if_neg (by omega), if_pos (by omega), if_neg h1, if_pos rfl, if_neg (by omega), zero_add, add_zero]
      exact hoff ii
    · by_cases h3 : ii = jj + 2
      · subst h3
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg h1, if_neg h2, if_pos rfl,
          zero_add, zero_add, ← hoff jj]
        ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2, if_neg h3]
        ring

private lemma sum_modeEnergy_range {aa RR : ℝ} (hR : 0 < RR) (gg : ℕ → ℝ) (NN : ℕ) :
    ∑ kk ∈ Finset.range (NN + 2), modeEnergy aa RR gg kk
      = ∑ nn ∈ Finset.range NN, (diagTerm aa RR gg nn - 2 * offTerm aa RR gg nn)
        + 4 * Real.pi * (fluxCoefficient aa gg (NN + 1) ^ 2 * (RR ^ (2 * NN + 1))⁻¹)
        + 4 * Real.pi * (fluxCoefficient aa gg (NN + 2) ^ 2 * (RR ^ (2 * NN + 3))⁻¹) := by
  induction NN with
  | zero => simp [Finset.sum_range_succ, modeEnergy_zero hR, modeEnergy_one hR]
  | succ nn ih =>
    rw [show nn + 1 + 2 = (nn + 2) + 1 by ring, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      modeEnergy_add_two hR]
    unfold diagTerm offTerm
    rw [show 2 * (nn + 1) + 1 = 2 * nn + 3 by ring, show 2 * (nn + 1) + 3 = 2 * nn + 5 by ring,
      show nn + 1 + 1 = nn + 2 by ring, show nn + 1 + 2 = nn + 3 by ring]
    ring

/-- For a finite zonal spectrum `g_1, …, g_N` the mode energies add up to `gᵀ Q_tot g`. -/
theorem sum_modeEnergy {aa RR : ℝ} (ha : 0 < aa) (hR : 0 < RR) {gg : ℕ → ℝ} {NN : ℕ}
    (hN : ∀ ll, NN < ll → gg ll = 0) :
    ∑ kk ∈ Finset.range (NN + 2), modeEnergy aa RR gg kk
      = ∑ l1 ∈ Finset.Icc 1 NN, ∑ l2 ∈ Finset.Icc 1 NN, gg l1 * zonalForm aa RR l1 l2 * gg l2 := by
  have _ := ha
  have hc : ∀ ll, NN < ll → fluxCoefficient aa gg ll = 0 := fun ll hl => by
    rw [fluxCoefficient, hN ll hl, mul_zero]
  have hoff : ∀ ii, NN ≤ ii + 2 → offTerm aa RR gg ii = 0 := fun ii hi => by
    rw [offTerm, hc (ii + 3) (by omega)]; ring
  rw [sum_modeEnergy_range hR, hc (NN + 1) (by omega), hc (NN + 2) (by omega), sum_Icc_one]
  simp_rw [sum_Icc_one, zonalForm_term, Finset.sum_add_distrib]
  have s1 : ∑ ii ∈ Finset.range NN, ∑ jj ∈ Finset.range NN, (if ii = jj then diagTerm aa RR gg ii else 0)
      = ∑ ii ∈ Finset.range NN, diagTerm aa RR gg ii := by
    refine Finset.sum_congr rfl fun ii hi => ?_
    rw [Finset.sum_ite_eq, if_pos hi]
  have s2 : ∑ ii ∈ Finset.range NN, ∑ jj ∈ Finset.range NN,
      (if jj = ii + 2 then -offTerm aa RR gg ii else 0) = ∑ ii ∈ Finset.range NN, -offTerm aa RR gg ii := by
    refine Finset.sum_congr rfl fun ii _ => ?_
    rw [Finset.sum_ite_eq']
    split_ifs with hh
    · rfl
    · rw [hoff ii (by simpa using hh), neg_zero]
  have s3 : ∑ ii ∈ Finset.range NN, ∑ jj ∈ Finset.range NN,
      (if ii = jj + 2 then -offTerm aa RR gg jj else 0) = ∑ ii ∈ Finset.range NN, -offTerm aa RR gg ii := by
    rw [Finset.sum_comm]
    exact s2
  rw [s1, s2, s3, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib]
  ring

/-- **Theorem 1, pure dipole.** If the external zonal coefficients of degrees 2 and 3 vanish, then
`∫_{ℝ³} |∇ψ|² ≥ (224π/45) a⁶ g²/R`. -/
theorem pure_dipole_floor {mu0 aa RR gg : ℝ} (ha : 0 < aa) (hR : 0 < RR) {Om : Set E3}
    (hO : MeasurableSet Om) (hsub : Om ⊆ Metric.closedBall 0 RR) {JJ BB : E3 → E3}
    (hJ : IntegrableOn JJ Om) (hB : Continuous BB) (hF : IsFieldOf mu0 Om JJ BB)
    (h1 : HasGaussCoefficient Om BB aa 1 (zonalPoly 1) gg)
    (h2 : HasGaussCoefficient Om BB aa 2 (zonalPoly 2) 0)
    (h3 : HasGaussCoefficient Om BB aa 3 (zonalPoly 3) 0)
    (hi : Integrable (fun xx => ‖∇ (poloidalFlux BB) xx‖ ^ 2)) :
    224 * Real.pi / 45 * (aa ^ 6 * gg ^ 2 / RR) ≤ ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2 := by
  let g1 : ℕ → ℝ := fun ll => if ll = 1 then gg else 0
  have hg : ∀ ll, 1 ≤ ll → ll ≤ 2 + 1 → HasGaussCoefficient Om BB aa ll (zonalPoly ll) (g1 ll) := by
    intro ll hl1 hl2
    interval_cases ll
    · simpa [g1] using h1
    · simpa [g1] using h2
    · simpa [g1] using h3
  refine le_trans (le_of_eq ?_) (multipole_floor ha hR hO hsub hJ hB hF hg hi)
  have h4 := sum_modeEnergy ha hR (gg := g1) (NN := 1) (fun ll hl => by simp [g1]; omega)
  rw [show 2 + 1 = 1 + 2 by norm_num, h4]
  simp only [Finset.Icc_self, Finset.sum_singleton, zonalForm, if_true, g1]
  norm_num
  field_simp
  ring

end DynamoLaws
