-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.FluxGradient
public import DynamoLaws.Sphere.Rotation

/-!
# The dipole floor for the Dirichlet energy of the flux function
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient ENNReal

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
  simp only [inner_e3, cross, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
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

private def azimuthalCLM : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := azimuthal
      map_add' := fun x y => by ext k; fin_cases k <;> simp [azimuthal_apply] <;> ring
      map_smul' := fun c x => by ext k; fin_cases k <;> simp [azimuthal_apply] }

private lemma azimuthalCLM_apply (xx : E3) : azimuthalCLM xx = azimuthal xx := rfl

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

private def sphZ (BB : E3 → E3) (rr : ℝ) : ℝ :=
  ∫ ww : S2, BB (rr • (ww : E3)) 2 ∂sphereMeasure

private def sphW (BB : E3 → E3) (rr : ℝ) : ℝ :=
  ∫ ww : S2, ⟪BB (rr • (ww : E3)), (ww : E3)⟫ * (ww : E3) 2 ∂sphereMeasure

private def sphA (BB : E3 → E3) (rr : ℝ) : ℝ := sphZ BB rr - sphW BB rr

private lemma continuous_sphZ {BB : E3 → E3} (hB : Continuous BB) : Continuous (sphZ BB) := by
  refine continuous_integral_sphere ?_
  exact (continuous_coord 2).comp
    (hB.comp (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)))

private lemma continuous_sphW {BB : E3 → E3} (hB : Continuous BB) : Continuous (sphW BB) := by
  refine continuous_integral_sphere ?_
  have h1 : Continuous (fun p : ℝ × S2 => BB (p.1 • (p.2 : E3))) :=
    hB.comp (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))
  have h2 : Continuous (fun p : ℝ × S2 => (p.2 : E3)) :=
    continuous_subtypeVal.comp continuous_snd
  exact (h1.inner h2).mul ((continuous_coord 2).comp h2)

private lemma continuous_sphA {BB : E3 → E3} (hB : Continuous BB) : Continuous (sphA BB) :=
  (continuous_sphZ hB).sub (continuous_sphW hB)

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

private lemma hasCompactSupport_radialComp {th : ℝ → ℝ} (hths : HasCompactSupport th) :
    ∃ M : ℝ, 0 < M ∧ ∀ xx : E3, M < ‖xx‖ → th ‖xx‖ = 0 := by
  obtain ⟨M0, hM0⟩ := hths.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max M0 0 + 1, by positivity, fun xx hxx => ?_⟩
  by_contra hne
  have hmem : ‖xx‖ ∈ Metric.closedBall (0 : ℝ) M0 := hM0 (subset_tsupport th hne)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg xx)] at hmem
  have : M0 < ‖xx‖ := lt_of_le_of_lt (by linarith [le_max_left M0 0]) hxx
  linarith

/-! ### Step 1: Radial distributional identities from Gauss's and Ampère's laws -/

private lemma gauss_radial_identity {mu0 RR : ℝ} (hR : 0 < RR) {Om : Set E3}
    {JJ BB : E3 → E3} (hB : Continuous BB) (hF : IsFieldOf mu0 Om JJ BB)
    {th : ℝ → ℝ} (hth : ContDiff ℝ 1 th) (hths : HasCompactSupport th)
    (hthz : ∀ r ≤ RR, th r = 0) :
    ∫ r in Ioi RR, (deriv th r * (r ^ 3 * sphW BB r) + th r * (r ^ 2 * sphZ BB r)) = 0 := by
  let ph : E3 → ℝ := fun xx => th ‖xx‖ * xx 2
  have hrc := contDiff_radialComp hR hth hthz
  have hph_cd : ContDiff ℝ 1 ph := hrc.mul (contDiff_coord 2)
  obtain ⟨M, hMpos, hMzero⟩ := hasCompactSupport_radialComp hths
  have hph_supp : HasCompactSupport ph := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) M) ?_
    intro xx hxx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact hxx (by simp [ph, hMzero xx (not_le.mp hgt)])
  have hgrad_ne : ∀ xx : E3, xx ≠ 0 →
      ∇ ph xx = th ‖xx‖ • basisVec 2 + (deriv th ‖xx‖ / ‖xx‖ * xx 2) • xx := by
    intro xx hx
    have h1 := hasFDerivAt_radialComp hR hth hthz xx
    simp only [hx, ↓reduceIte] at h1
    have h2 := hasFDerivAt_coord 2 xx
    have hmul := h1.fun_mul h2
    have hdual : HasFDerivAt ph
        (InnerProductSpace.toDual ℝ E3
          (th ‖xx‖ • basisVec 2 + (deriv th ‖xx‖ / ‖xx‖ * xx 2) • xx)) xx := by
      convert hmul using 1
      ext v
      have hproj : (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) v = v 2 := by simp
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, hproj,
        inner_add_left, real_inner_smul_left, inner_basisVec_left]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hdual).gradient
  have hgauss := hF.gauss ph hph_cd hph_supp
  let f : E3 → ℝ := fun xx => ⟪BB xx, ∇ ph xx⟫
  have hf_cont : Continuous f := hB.inner (continuous_gradient hph_cd)
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) M) ?_
    intro xx hxx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    have hopen : IsOpen {yy : E3 | M < ‖yy‖} := isOpen_lt continuous_const continuous_norm
    have hev : ph =ᶠ[𝓝 xx] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds (not_le.mp hgt)] with yy hyy
      simp [ph, hMzero yy hyy]
    have hgr0 : ∇ ph xx = 0 :=
      ((hasGradientAt_const xx (0 : ℝ)).congr_of_eventuallyEq hev).gradient
    refine hxx ?_
    change ⟪BB xx, ∇ ph xx⟫ = 0
    rw [hgr0, inner_zero_right]
  have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hpol := (integral_polar_eq hf_int).2
  rw [hgauss] at hpol
  have hzero_le : ∀ r ∈ Ioi (0 : ℝ) \ Ioi RR,
      r ^ 2 * ∫ ww : S2, f (r • (ww : E3)) ∂sphereMeasure = 0 := by
    intro r ⟨hr0, hrle⟩
    have hrR : r ≤ RR := not_lt.mp hrle
    have hinner0 : ∀ ww : S2, f (r • (ww : E3)) = 0 := by
      intro ww
      have hne : r • (ww : E3) ≠ 0 := by
        rw [smul_ne_zero_iff]
        exact ⟨hr0.ne', by intro h0; have := norm_eq_of_mem_sphere ww; simp [h0] at this⟩
      have hnorm : ‖r • (ww : E3)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere ww, mul_one]
      have hgr : ∇ ph (r • (ww : E3)) = 0 := by
        rw [hgrad_ne _ hne, hnorm, hthz r hrR, deriv_eq_zero_of_eq_zero_le hth hthz hrR]
        simp
      change ⟪BB (r • (ww : E3)), ∇ ph (r • (ww : E3))⟫ = 0
      rw [hgr, inner_zero_right]
    simp [hinner0]
  have htrim := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := (volume : Measure ℝ))
    measurableSet_Ioi (Ioi_subset_Ioi hR.le) hzero_le
  rw [htrim] at hpol
  symm
  rw [hpol]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := lt_trans hR hr
  have heval : ∀ ww : S2, f (r • (ww : E3)) =
      th r * BB (r • (ww : E3)) 2 + (r * deriv th r) * (⟪BB (r • (ww : E3)), (ww : E3)⟫ * (ww : E3) 2) := by
    intro ww
    have hne : r • (ww : E3) ≠ 0 := by
      rw [smul_ne_zero_iff]
      exact ⟨hr0.ne', by intro h0; have := norm_eq_of_mem_sphere ww; simp [h0] at this⟩
    have hnorm : ‖r • (ww : E3)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere ww, mul_one]
    dsimp only [f]
    rw [hgrad_ne _ hne, hnorm, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_basisVec_right, real_inner_smul_right]
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [hr0.ne']
  have h1 : Continuous (fun ww : S2 => th r * BB (r • (ww : E3)) 2) :=
    continuous_const.mul ((continuous_coord 2).comp (hB.comp (continuous_smul_sphere _)))
  have h2 : Continuous (fun ww : S2 => (r * deriv th r) * (⟪BB (r • (ww : E3)), (ww : E3)⟫ * (ww : E3) 2)) :=
    continuous_const.mul
      (((hB.comp (continuous_smul_sphere _)).inner continuous_subtypeVal).mul
        ((continuous_coord 2).comp continuous_subtypeVal))
  simp_rw [heval]
  rw [integral_add (h1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_const_mul, integral_const_mul]
  change r ^ 2 * (th r * sphZ BB r + r * deriv th r * sphW BB r) = _
  ring

private lemma ampere_radial_identity {mu0 RR : ℝ} (hR : 0 < RR) {Om : Set E3}
    (hO : MeasurableSet Om) (hsub : Om ⊆ Metric.closedBall 0 RR)
    {JJ BB : E3 → E3} (hB : Continuous BB) (hF : IsFieldOf mu0 Om JJ BB)
    {th : ℝ → ℝ} (hth : ContDiff ℝ 1 th) (hths : HasCompactSupport th)
    (hthz : ∀ r ≤ RR, th r = 0) :
    ∫ r in Ioi RR, (deriv th r * (r ^ 3 * sphA BB r) + th r * (2 * r ^ 2 * sphZ BB r)) = 0 := by
  let Ph : E3 → E3 := fun xx => th ‖xx‖ • azimuthal xx
  have hrc := contDiff_radialComp hR hth hthz
  have hPh_cd : ContDiff ℝ 1 Ph := hrc.smul azimuthalCLM.contDiff
  obtain ⟨M, hMpos, hMzero⟩ := hasCompactSupport_radialComp hths
  have hPh_supp : HasCompactSupport Ph := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) M) ?_
    intro xx hxx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact hxx (by simp [Ph, hMzero xx (not_le.mp hgt)])
  have hcurl_ne : ∀ xx : E3, xx ≠ 0 →
      curl Ph xx = (deriv th ‖xx‖ / ‖xx‖) • cross xx (azimuthal xx) + (2 * th ‖xx‖) • basisVec 2 := by
    intro xx hx
    have h1 := hasFDerivAt_radialComp hR hth hthz xx
    simp only [hx, ↓reduceIte] at h1
    have h2 : HasFDerivAt azimuthal azimuthalCLM xx := azimuthalCLM.hasFDerivAt
    have hsmul : HasFDerivAt Ph
        (th ‖xx‖ • azimuthalCLM +
          ((deriv th ‖xx‖ / ‖xx‖) • InnerProductSpace.toDual ℝ E3 xx).smulRight (azimuthal xx)) xx :=
      h1.smul h2
    have hfd_apply : ∀ j : Fin 3, fderiv ℝ Ph xx (basisVec j) =
        th ‖xx‖ • azimuthal (basisVec j) + ((deriv th ‖xx‖ / ‖xx‖) * xx j) • azimuthal xx := by
      intro j
      rw [hsmul.fderiv]
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, azimuthalCLM_apply,
        InnerProductSpace.toDual_apply_apply, inner_basisVec_right, smul_eq_mul]
    ext k
    simp only [curl, hfd_apply]
    fin_cases k <;> simp [azimuthal_apply, cross, basisVec] <;> ring
  have hrhs : ∫ xx in Om, ⟪JJ xx, Ph xx⟫ = 0 := by
    have hzero : ∀ xx ∈ Om, ⟪JJ xx, Ph xx⟫ = 0 := by
      intro xx hxx
      have hle : ‖xx‖ ≤ RR := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hsub hxx
      simp [Ph, hthz ‖xx‖ hle]
    rw [setIntegral_congr_fun hO hzero, setIntegral_const, smul_zero]
  have hamp := hF.ampere Ph hPh_cd hPh_supp
  rw [hrhs, mul_zero] at hamp
  have hcurl_cont : Continuous (curl Ph) := by
    have hfd_cont : Continuous (fderiv ℝ Ph) := hPh_cd.continuous_fderiv one_ne_zero
    have hpart : ∀ (j i : Fin 3), Continuous (fun xx : E3 => (fderiv ℝ Ph xx (basisVec j)) i) := fun j i =>
      (continuous_coord i).comp (hfd_cont.clm_apply continuous_const)
    unfold curl
    exact continuous_vec3
      ((hpart 1 2).sub (hpart 2 1))
      ((hpart 2 0).sub (hpart 0 2))
      ((hpart 0 1).sub (hpart 1 0))
  let f : E3 → ℝ := fun xx => ⟪BB xx, curl Ph xx⟫
  have hf_cont : Continuous f := hB.inner hcurl_cont
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) M) ?_
    intro xx hxx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    have hopen : IsOpen {yy : E3 | M < ‖yy‖} := isOpen_lt continuous_const continuous_norm
    have hev : Ph =ᶠ[𝓝 xx] fun _ => (0 : E3) := by
      filter_upwards [hopen.mem_nhds (not_le.mp hgt)] with yy hyy
      simp [Ph, hMzero yy hyy]
    have hfd0 : fderiv ℝ Ph xx = 0 :=
      ((hasFDerivAt_const (0 : E3) xx).congr_of_eventuallyEq hev).fderiv
    have hcurl0 : curl Ph xx = 0 := by ext k; fin_cases k <;> simp [curl, hfd0]
    exact hxx (by simp [f, hcurl0])
  have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hpol := (integral_polar_eq hf_int).2
  rw [hamp] at hpol
  have hzero_le : ∀ r ∈ Ioi (0 : ℝ) \ Ioi RR,
      r ^ 2 * ∫ ww : S2, f (r • (ww : E3)) ∂sphereMeasure = 0 := by
    intro r ⟨hr0, hrle⟩
    have hrR : r ≤ RR := not_lt.mp hrle
    have hinner0 : ∀ ww : S2, f (r • (ww : E3)) = 0 := by
      intro ww
      have hne : r • (ww : E3) ≠ 0 := by
        rw [smul_ne_zero_iff]
        exact ⟨hr0.ne', by intro h0; have := norm_eq_of_mem_sphere ww; simp [h0] at this⟩
      have hnorm : ‖r • (ww : E3)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere ww, mul_one]
      have hc0 : curl Ph (r • (ww : E3)) = 0 := by
        rw [hcurl_ne _ hne, hnorm, hthz r hrR, deriv_eq_zero_of_eq_zero_le hth hthz hrR]
        simp
      simp [f, hc0]
    simp [hinner0]
  have htrim := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := (volume : Measure ℝ))
    measurableSet_Ioi (Ioi_subset_Ioi hR.le) hzero_le
  rw [htrim] at hpol
  symm
  rw [hpol]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := lt_trans hR hr
  have heval : ∀ ww : S2, f (r • (ww : E3)) =
      (r * deriv th r) * (BB (r • (ww : E3)) 2 - ⟪BB (r • (ww : E3)), (ww : E3)⟫ * (ww : E3) 2) +
        (2 * th r) * BB (r • (ww : E3)) 2 := by
    intro ww
    have hne : r • (ww : E3) ≠ 0 := by
      rw [smul_ne_zero_iff]
      exact ⟨hr0.ne', by intro h0; have := norm_eq_of_mem_sphere ww; simp [h0] at this⟩
    have hnorm : ‖r • (ww : E3)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere ww, mul_one]
    have hcross : cross (r • (ww : E3)) (azimuthal (r • (ww : E3))) =
        r ^ 2 • (basisVec 2 - (ww : E3) 2 • (ww : E3)) := by
      rw [cross_self_azimuthal, hnorm]
      ext k; fin_cases k <;> simp [basisVec] <;> ring
    dsimp only [f]
    rw [hcurl_ne _ hne, hnorm, hcross, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, inner_sub_right, inner_basisVec_right,
      real_inner_smul_right]
    field_simp [hr0.ne']
  have hB_cont : Continuous (fun ww : S2 => BB (r • (ww : E3))) :=
    hB.comp (continuous_smul_sphere _)
  have hZ_cont : Continuous (fun ww : S2 => BB (r • (ww : E3)) 2) :=
    (continuous_coord 2).comp hB_cont
  have hW_cont : Continuous (fun ww : S2 => ⟪BB (r • (ww : E3)), (ww : E3)⟫ * (ww : E3) 2) :=
    (hB_cont.inner continuous_subtypeVal).mul ((continuous_coord 2).comp continuous_subtypeVal)
  have h1_int : Integrable (fun ww : S2 =>
      (r * deriv th r) * (BB (r • (ww : E3)) 2 - ⟪BB (r • (ww : E3)), (ww : E3)⟫ * (ww : E3) 2))
      sphereMeasure :=
    (continuous_const.mul (hZ_cont.sub hW_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2_int : Integrable (fun ww : S2 => (2 * th r) * BB (r • (ww : E3)) 2) sphereMeasure :=
    (continuous_const.mul hZ_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [heval]
  rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul,
    integral_sub (hZ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hW_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  change r ^ 2 * (r * deriv th r * (sphZ BB r - sphW BB r) + 2 * th r * sphZ BB r) = _
  dsimp only [sphA]
  ring

/-! ### Steps 2 and 3: Solving the radial ODEs and matching the external dipole -/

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

private lemma sphW_of_gaussCoeff {Om : Set E3} {BB : E3 → E3} {aa gg : ℝ}
    (hB : Continuous BB) (hg : HasGaussCoefficient Om BB aa 1 (MvPolynomial.X 2) gg) :
    ∃ R0 : ℝ, 0 < R0 ∧ ∀ r, R0 < r → r ^ 3 * sphW BB r = 8 * Real.pi / 3 * aa ^ 3 * gg := by
  rcases hg with ⟨Ps, R0, hR0, _, hPs_diff, hPs_grad, hPs_int⟩
  refine ⟨R0, hR0, fun r hr => ?_⟩
  let ep : ℝ := (r - R0) / 2
  have hep : 0 < ep := by dsimp [ep]; linarith
  have hopen : IsOpen {xx : E3 | R0 < ‖xx‖} := isOpen_lt continuous_const continuous_norm
  have hball_gt : ∀ t ∈ Metric.closedBall r ep, R0 < t := by
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    dsimp [ep] at ht
    linarith
  let F : ℝ → S2 → ℝ := fun t ww => Ps (t • (ww : E3)) * (ww : E3) 2
  let F' : ℝ → S2 → ℝ := fun t ww => -(⟪BB (t • (ww : E3)), (ww : E3)⟫ * (ww : E3) 2)
  have hF'_cont : Continuous (fun p : ℝ × S2 => F' p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × S2 => BB (p.1 • (p.2 : E3))) :=
      hB.comp (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))
    have h2 : Continuous (fun p : ℝ × S2 => (p.2 : E3)) :=
      continuous_subtypeVal.comp continuous_snd
    exact ((h1.inner h2).mul ((continuous_coord 2).comp h2)).neg
  have hK : IsCompact (Metric.closedBall r ep ×ˢ (univ : Set S2)) :=
    (isCompact_closedBall r ep).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hF_cont_at : ∀ t ∈ Metric.ball r ep, Continuous (F t) := by
    intro t ht
    have htR0 : R0 < t := hball_gt t (Metric.ball_subset_closedBall ht)
    have h1 : Continuous (fun ww : S2 => Ps (t • (ww : E3))) := by
      refine hPs_diff.continuousOn.comp_continuous (continuous_smul_sphere _) ?_
      intro ww
      change R0 < ‖t • (ww : E3)‖
      rw [norm_smul, Real.norm_of_nonneg (lt_trans hR0 htR0).le, norm_eq_of_mem_sphere ww, mul_one]
      exact htR0
    exact h1.mul ((continuous_coord 2).comp continuous_subtypeVal)
  have hderiv_int : HasDerivAt (fun t => ∫ ww : S2, F t ww ∂sphereMeasure)
      (∫ ww : S2, F' r ww ∂sphereMeasure) r := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds r hep) ?_ ?_ ?_
      ?_ (integrable_const C) ?_).2
    · filter_upwards [Metric.ball_mem_nhds r hep] with t ht
      exact (hF_cont_at t ht).aestronglyMeasurable
    · exact (hF_cont_at r (Metric.mem_ball_self hep)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact ae_of_all _ fun ww t ht => hC (t, ww) ⟨Metric.ball_subset_closedBall ht, mem_univ _⟩
    · refine ae_of_all _ fun ww t ht => ?_
      have htR0 : R0 < t := hball_gt t (Metric.ball_subset_closedBall ht)
      have hmem : t • (ww : E3) ∈ {xx : E3 | R0 < ‖xx‖} := by
        change R0 < ‖t • (ww : E3)‖
        rw [norm_smul, Real.norm_of_nonneg (lt_trans hR0 htR0).le, norm_eq_of_mem_sphere ww, mul_one]
        exact htR0
      have hdiffAt : DifferentiableAt ℝ Ps (t • (ww : E3)) :=
        (hPs_diff.differentiableOn one_ne_zero _ hmem).differentiableAt (hopen.mem_nhds hmem)
      have hcomp : HasDerivAt (fun s => Ps (s • (ww : E3)))
          (fderiv ℝ Ps (t • (ww : E3)) (ww : E3)) t := by
        have h := hdiffAt.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const (ww : E3))
        rw [one_smul] at h
        exact h
      have hval : fderiv ℝ Ps (t • (ww : E3)) (ww : E3) = -⟪BB (t • (ww : E3)), (ww : E3)⟫ := by
        rw [fderiv_eq_inner_gradient hdiffAt, real_inner_comm]
        have hB_eq := hPs_grad (t • (ww : E3)) hmem
        have hgr : ∇ Ps (t • (ww : E3)) = -BB (t • (ww : E3)) := by
          rw [hB_eq, neg_neg]
        rw [hgr, inner_neg_left]
      rw [hval] at hcomp
      simpa [F, F', neg_mul] using hcomp.mul_const ((ww : E3) 2)
  have hRHS_eq : (fun t => ∫ ww : S2, F t ww ∂sphereMeasure) =ᶠ[𝓝 r]
      fun t => (4 * Real.pi / 3 * aa ^ 3 * gg) * (t ^ 2)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    have h1 := hPs_int t ht
    have hpoly : ∀ ww : S2, realPoly (MvPolynomial.X 2) (ww : E3) = (ww : E3) 2 := fun ww => by
      simp [realPoly]
    simp_rw [hpoly] at h1
    change ∫ ww : S2, Ps (t • (ww : E3)) * (ww : E3) 2 ∂sphereMeasure = _
    rw [h1]
    have h2 : (aa / t) ^ (1 + 1) = aa ^ 2 * (t ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    rw [h2]
    push_cast
    ring
  have hrpos : 0 < r := lt_trans hR0 hr
  have hderiv_rhs : HasDerivAt (fun t => (4 * Real.pi / 3 * aa ^ 3 * gg) * (t ^ 2)⁻¹)
      (-(8 * Real.pi / 3 * aa ^ 3 * gg) / r ^ 3) r := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hinv := hsq.inv (pow_ne_zero 2 hrpos.ne')
    convert hinv.const_mul (4 * Real.pi / 3 * aa ^ 3 * gg) using 1
    field_simp [hrpos.ne']
    ring
  have hderiv_lhs : HasDerivAt (fun t => (4 * Real.pi / 3 * aa ^ 3 * gg) * (t ^ 2)⁻¹)
      (-sphW BB r) r := by
    have hneg : ∫ ww : S2, F' r ww ∂sphereMeasure = -sphW BB r := by
      dsimp only [F', sphW]
      exact integral_neg _
    rw [hneg] at hderiv_int
    exact hderiv_int.congr_of_eventuallyEq hRHS_eq.symm
  have heq := hderiv_lhs.unique hderiv_rhs
  have hw_eq : sphW BB r = (8 * Real.pi / 3 * aa ^ 3 * gg) / r ^ 3 :=
    neg_inj.mp (heq.trans (neg_div _ _))
  rw [hw_eq]
  field_simp [hrpos.ne']

private lemma sphA_eq_of_dipole {mu0 aa RR gg : ℝ} (hR : 0 < RR) {Om : Set E3}
    (hO : MeasurableSet Om) (hsub : Om ⊆ Metric.closedBall 0 RR)
    {JJ BB : E3 → E3} (hB : Continuous BB) (hF : IsFieldOf mu0 Om JJ BB)
    (hg : HasGaussCoefficient Om BB aa 1 (MvPolynomial.X 2) gg) :
    ∀ r, RR < r → r * sphA BB r = -(8 * Real.pi / 3 * aa ^ 3 * gg) / r ^ 2 := by
  have hdW : ∀ r ∈ Ioi RR, HasDerivAt (fun t => t ^ 3 * sphW BB t) (r ^ 2 * sphZ BB r) r :=
    duBoisReymond
      ((continuous_pow 3).mul (continuous_sphW hB)).continuousOn
      ((continuous_pow 2).mul (continuous_sphZ hB)).continuousOn
      (fun th hth hths hthz => gauss_radial_identity hR hB hF hth hths hthz)
  have hdA : ∀ r ∈ Ioi RR, HasDerivAt (fun t => t ^ 3 * sphA BB t) (2 * r ^ 2 * sphZ BB r) r :=
    duBoisReymond
      ((continuous_pow 3).mul (continuous_sphA hB)).continuousOn
      ((continuous_const.mul (continuous_pow 2)).mul (continuous_sphZ hB)).continuousOn
      (fun th hth hths hthz => ampere_radial_identity hR hO hsub hB hF hth hths hthz)
  have hdZ_mul : ∀ r ∈ Ioi RR, HasDerivAt (fun t => t ^ 3 * sphZ BB t) (3 * r ^ 2 * sphZ BB r) r := by
    intro r hr
    have hsum := (hdA r hr).fun_add (hdW r hr)
    convert hsum using 1
    · ext t; dsimp [sphA]; ring
    · ring
  have hdZ_zero : ∀ r ∈ Ioi RR, HasDerivAt (sphZ BB) 0 r := by
    intro r hr
    have hrpos : 0 < r := lt_trans hR hr
    have hpow : HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r := by
      simpa using hasDerivAt_pow 3 r
    have hdiv := (hdZ_mul r hr).fun_div hpow (pow_ne_zero 3 hrpos.ne')
    have hzero_val : (3 * r ^ 2 * sphZ BB r * r ^ 3 - r ^ 3 * sphZ BB r * (3 * r ^ 2)) /
        (r ^ 3) ^ 2 = 0 := by ring
    rw [hzero_val] at hdiv
    have hev : sphZ BB =ᶠ[𝓝 r] fun t => t ^ 3 * sphZ BB t / t ^ 3 := by
      filter_upwards [isOpen_Ioi.mem_nhds hrpos] with t ht
      have htne : t ≠ 0 := (mem_Ioi.mp ht).ne'
      exact (mul_div_cancel_left₀ _ (pow_ne_zero 3 htne)).symm
    exact hdiv.congr_of_eventuallyEq hev
  have hZ_const := const_of_hasDerivAt_zero_Ioi hdZ_zero
  obtain ⟨R0, hR0, hW_ext⟩ := sphW_of_gaussCoeff hB hg
  let r1 : ℝ := max RR R0 + 1
  have hr1R : RR < r1 := by dsimp [r1]; linarith [le_max_left RR R0]
  have hr1R0 : R0 < r1 := by dsimp [r1]; linarith [le_max_right RR R0]
  have hr1pos : 0 < r1 := lt_trans hR hr1R
  have hZ_r1 : sphZ BB r1 = 0 := by
    have hev : (fun t => t ^ 3 * sphW BB t) =ᶠ[𝓝 r1] fun _ => 8 * Real.pi / 3 * aa ^ 3 * gg := by
      filter_upwards [isOpen_Ioi.mem_nhds hr1R0] with t ht
      exact hW_ext t ht
    have hd0 : HasDerivAt (fun t => t ^ 3 * sphW BB t) 0 r1 :=
      (hasDerivAt_const r1 (8 * Real.pi / 3 * aa ^ 3 * gg)).congr_of_eventuallyEq hev
    have heq := (hdW r1 hr1R).unique hd0
    exact (mul_eq_zero.mp heq).resolve_left (pow_ne_zero 2 hr1pos.ne')
  have hZ_all : ∀ r ∈ Ioi RR, sphZ BB r = 0 := fun r hr =>
    (hZ_const r hr r1 hr1R).trans hZ_r1
  have hdW_zero : ∀ r ∈ Ioi RR, HasDerivAt (fun t => t ^ 3 * sphW BB t) 0 r := by
    intro r hr
    simpa [hZ_all r hr] using hdW r hr
  have hW_const := const_of_hasDerivAt_zero_Ioi hdW_zero
  intro r hr
  have hrpos : 0 < r := lt_trans hR hr
  have hW_val : r ^ 3 * sphW BB r = 8 * Real.pi / 3 * aa ^ 3 * gg :=
    (hW_const r hr r1 hr1R).trans (hW_ext r1 hr1R0)
  have hA_eq : sphA BB r = -sphW BB r := by
    dsimp [sphA]; rw [hZ_all r hr, zero_sub]
  rw [hA_eq]
  have hw : sphW BB r = (8 * Real.pi / 3 * aa ^ 3 * gg) / r ^ 3 := by
    rw [← hW_val]; field_simp [hrpos.ne']
  rw [hw]
  field_simp [hrpos.ne']

/-! ### Step 4: Equivariant averaging on the sphere -/

private lemma integral_axMeanField_eq {BB : E3 → E3} (hB : Continuous BB) (rr : ℝ) :
    ∫ ww : S2, ⟪axMeanField BB (rr • (ww : E3)), basisVec 2 - (ww : E3) 2 • (ww : E3)⟫ ∂sphereMeasure =
      sphA BB rr := by
  let VV : S2 → E3 := fun ww => basisVec 2 - (ww : E3) 2 • (ww : E3)
  have hVV_cont : Continuous VV :=
    continuous_const.sub (((continuous_coord 2).comp continuous_subtypeVal).smul continuous_subtypeVal)
  have hVV_rot : ∀ tt : ℝ, ∀ ww : S2, VV (rotS tt ww) = rotZ tt (VV ww) := by
    intro tt ww
    change basisVec 2 - (rotZ tt (ww : E3)) 2 • rotZ tt (ww : E3) = rotZEquiv tt (VV ww)
    rw [map_sub, map_smul]
    simp [VV, rotZEquiv, rotZ_basisVec_two, rotZ_apply_two]
  have h_inner : ∀ ww : S2,
      ⟪axMeanField BB (rr • (ww : E3)), VV ww⟫ =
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
    rw [real_inner_comm, inner_rotZ_neg_left, ← hVV_rot tt ww, rotZ_smul]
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
    exact (hB.comp ((continuous_subtypeVal.comp hrot).const_smul rr)).inner
      (hVV_cont.comp hrot)
  have hG_cont : Continuous (fun ww : S2 => ⟪BB (rr • (ww : E3)), VV ww⟫) :=
    (hB.comp (continuous_smul_sphere _)).inner hVV_cont
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG_cont.continuousOn
  have hF_int : Integrable (Function.uncurry F) (sphereMeasure.prod μt) := by
    refine (integrable_const C).mono' hF_cont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    exact hC (rotS p.2 p.1) (mem_univ _)
  have hswap := integral_integral_swap hF_int
  change (2 * Real.pi)⁻¹ * ∫ ww : S2, ∫ tt, F ww tt ∂μt ∂sphereMeasure = sphA BB rr
  rw [hswap]
  have hrot_inv : ∀ tt : ℝ, ∫ ww : S2, F ww tt ∂sphereMeasure =
      ∫ ww : S2, ⟪BB (rr • (ww : E3)), VV ww⟫ ∂sphereMeasure := fun tt =>
    (measurePreserving_rotS tt).integral_comp (rotSHomeo tt).toMeasurableEquiv.measurableEmbedding
      (fun ww : S2 => ⟪BB (rr • (ww : E3)), VV ww⟫)
  simp_rw [hrot_inv]
  change (2 * Real.pi)⁻¹ * ∫ _ in Ioc (0 : ℝ) (2 * Real.pi),
      (∫ ww : S2, ⟪BB (rr • (ww : E3)), VV ww⟫ ∂sphereMeasure) = sphA BB rr
  rw [setIntegral_const, smul_eq_mul]
  have hvol : volume.real (Ioc (0 : ℝ) (2 * Real.pi)) = 2 * Real.pi := by
    simp [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal, Real.pi_pos.le]
  rw [hvol, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_mul]
  have hB_cont : Continuous (fun ww : S2 => BB (rr • (ww : E3))) :=
    hB.comp (continuous_smul_sphere _)
  have hZ_int : Integrable (fun ww : S2 => BB (rr • (ww : E3)) 2) sphereMeasure :=
    ((continuous_coord 2).comp hB_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hW_int : Integrable (fun ww : S2 => ⟪BB (rr • (ww : E3)), (ww : E3)⟫ * (ww : E3) 2) sphereMeasure :=
    ((hB_cont.inner continuous_subtypeVal).mul ((continuous_coord 2).comp continuous_subtypeVal)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexpand : (fun ww : S2 => ⟪BB (rr • (ww : E3)), VV ww⟫) =
      fun ww : S2 => BB (rr • (ww : E3)) 2 - ⟪BB (rr • (ww : E3)), (ww : E3)⟫ * (ww : E3) 2 := by
    ext ww
    simp only [VV, inner_sub_right, inner_basisVec_right, real_inner_smul_right]
    ring
  rw [hexpand, integral_sub hZ_int hW_int]
  rfl

/-! ### Step 5: Cauchy–Schwarz on `S²` -/

private lemma sphere_cauchy_schwarz {g : S2 → ℝ} (hg : Continuous g) :
    (∫ ww : S2, g ww ∂sphereMeasure) ^ 2 ≤
      (4 * Real.pi) * ∫ ww : S2, g ww ^ 2 ∂sphereMeasure := by
  let A : ℝ := 4 * Real.pi
  have hA : 0 < A := by dsimp [A]; positivity
  let B : ℝ := ∫ ww : S2, g ww ∂sphereMeasure
  let t : ℝ := B / A
  have hg_int : Integrable g sphereMeasure :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg2_int : Integrable (fun ww : S2 => g ww ^ 2) sphereMeasure :=
    (hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn : 0 ≤ ∫ ww : S2, (g ww - t) ^ 2 ∂sphereMeasure :=
    integral_nonneg fun ww => sq_nonneg _
  have hexp : ∫ ww : S2, (g ww - t) ^ 2 ∂sphereMeasure =
      (∫ ww : S2, g ww ^ 2 ∂sphereMeasure) - 2 * t * B + t ^ 2 * A := by
    have h1 : (fun ww : S2 => (g ww - t) ^ 2) =
        fun ww : S2 => (g ww ^ 2 - (2 * t) * g ww) + t ^ 2 := by
      ext ww; ring
    have i1 : Integrable (fun ww : S2 => g ww ^ 2 - (2 * t) * g ww) sphereMeasure :=
      hg2_int.sub (hg_int.const_mul (2 * t))
    rw [h1, integral_add i1 (integrable_const (t ^ 2)),
      integral_sub hg2_int (hg_int.const_mul (2 * t)), integral_const_mul, integral_const,
      smul_eq_mul, sphereMeasure_real_univ]
    dsimp only [A, B]
    ring
  rw [hexp] at hnn
  have hident : 2 * t * B - t ^ 2 * A = B ^ 2 / A := by
    dsimp only [t]; field_simp [hA.ne']; ring
  have hle : B ^ 2 / A ≤ ∫ ww : S2, g ww ^ 2 ∂sphereMeasure := by linarith
  exact (div_le_iff₀ hA).mp hle |>.trans_eq (mul_comm _ _)

/-- **Equation (dipole_univ).** If the current lies in the ball of radius `R` and the external
zonal dipole coefficient is `g`, then `∫_{ℝ³} |∇ψ|² ≥ (16π/9) a⁶ g²/R`, whatever the higher
multipoles are. -/
theorem dipole_floor {mu0 aa RR gg : ℝ} (ha : 0 < aa) (hR : 0 < RR) {Om : Set E3}
    (hO : MeasurableSet Om) (hsub : Om ⊆ Metric.closedBall 0 RR) {JJ BB : E3 → E3}
    (hJ : IntegrableOn JJ Om) (hB : Continuous BB) (hF : IsFieldOf mu0 Om JJ BB)
    (hg : HasGaussCoefficient Om BB aa 1 (MvPolynomial.X 2) gg)
    (hi : Integrable (fun xx => ‖∇ (poloidalFlux BB) xx‖ ^ 2)) :
    16 * Real.pi / 9 * (aa ^ 6 * gg ^ 2 / RR) ≤ ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2 := by
  have _ := ha
  have _ := hJ
  have hgrad_psi : ∀ xx : E3, ∇ (poloidalFlux BB) xx = cross (azimuthal xx) (axMeanField BB xx) :=
    fun xx => (hasGradientAt_poloidalFlux hB hF.gauss xx).gradient
  have hgrad_cont : Continuous (fun xx : E3 => ∇ (poloidalFlux BB) xx) := by
    simp_rw [hgrad_psi]
    exact continuous_cross continuous_azimuthal (continuous_axMeanField hB)
  have hA_val := sphA_eq_of_dipole hR hO hsub hB hF hg
  have hpol := integral_polar_eq hi
  have hlower_r : ∀ r, RR < r →
      (16 * Real.pi / 9 * (aa ^ 6 * gg ^ 2)) * (r ^ 2)⁻¹ ≤
        r ^ 2 * ∫ ww : S2, ‖∇ (poloidalFlux BB) (r • (ww : E3))‖ ^ 2 ∂sphereMeasure := by
    intro r hr
    have hrpos : 0 < r := lt_trans hR hr
    let n : S2 → ℝ := fun ww => ⟪∇ (poloidalFlux BB) (r • (ww : E3)), (ww : E3)⟫
    have hn_cont : Continuous n :=
      (hgrad_cont.comp (continuous_smul_sphere _)).inner continuous_subtypeVal
    have hn_int : ∫ ww : S2, n ww ∂sphereMeasure = r * sphA BB r := by
      have hpt : ∀ ww : S2, n ww =
          r * ⟪axMeanField BB (r • (ww : E3)), basisVec 2 - (ww : E3) 2 • (ww : E3)⟫ := by
        intro ww
        dsimp only [n]
        rw [hgrad_psi, inner_cross_left, azimuthal_smul, cross_smul_right, real_inner_smul_right,
          cross_self_azimuthal, norm_eq_of_mem_sphere ww, one_pow, one_smul]
      simp_rw [hpt]
      rw [integral_const_mul, integral_axMeanField_eq hB r]
    have hcs := sphere_cauchy_schwarz hn_cont
    rw [hn_int, hA_val r hr] at hcs
    have hn_sq_le : ∫ ww : S2, n ww ^ 2 ∂sphereMeasure ≤
        ∫ ww : S2, ‖∇ (poloidalFlux BB) (r • (ww : E3))‖ ^ 2 ∂sphereMeasure := by
      refine integral_mono
        ((hn_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (((hgrad_cont.comp (continuous_smul_sphere _)).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun ww => ?_
      have habs : |n ww| ≤ ‖∇ (poloidalFlux BB) (r • (ww : E3))‖ := by
        calc |⟪∇ (poloidalFlux BB) (r • (ww : E3)), (ww : E3)⟫|
            ≤ ‖∇ (poloidalFlux BB) (r • (ww : E3))‖ * ‖(ww : E3)‖ := abs_real_inner_le_norm _ _
          _ = ‖∇ (poloidalFlux BB) (r • (ww : E3))‖ := by rw [norm_eq_of_mem_sphere ww, mul_one]
      calc n ww ^ 2 = |n ww| ^ 2 := (sq_abs _).symm
        _ ≤ ‖∇ (poloidalFlux BB) (r • (ww : E3))‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
    have h1 : (-(8 * Real.pi / 3 * aa ^ 3 * gg) / r ^ 2) ^ 2 ≤
        (4 * Real.pi) * ∫ ww : S2, ‖∇ (poloidalFlux BB) (r • (ww : E3))‖ ^ 2 ∂sphereMeasure :=
      hcs.trans (mul_le_mul_of_nonneg_left hn_sq_le hpi.le)
    have h2 : (4 * Real.pi)⁻¹ * (-(8 * Real.pi / 3 * aa ^ 3 * gg) / r ^ 2) ^ 2 ≤
        ∫ ww : S2, ‖∇ (poloidalFlux BB) (r • (ww : E3))‖ ^ 2 ∂sphereMeasure := by
      rw [inv_mul_le_iff₀ hpi]
      exact h1
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
    refine le_trans ?_ h3
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi_ne, hrpos.ne']
    ring_nf
    exact le_rfl
  have hbound_M : ∀ M : ℝ, RR < M →
      16 * Real.pi / 9 * (aa ^ 6 * gg ^ 2) * (RR⁻¹ - M⁻¹) ≤
        ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2 := by
    intro M hRM
    have hsub1 : Ioc RR M ⊆ Ioi (0 : ℝ) := fun r hr => lt_trans hR hr.1
    have h_int_inv : ∫ r in Ioc RR M, (r ^ 2)⁻¹ = RR⁻¹ - M⁻¹ := by
      rw [← intervalIntegral.integral_of_le hRM.le]
      have hderiv : ∀ r ∈ uIcc RR M, HasDerivAt (fun t : ℝ => -t⁻¹) ((r ^ 2)⁻¹) r := by
        intro r hr
        rw [uIcc_of_le hRM.le] at hr
        have hrne : r ≠ 0 := (lt_of_lt_of_le hR hr.1).ne'
        have h := (hasDerivAt_inv hrne).neg
        rw [neg_neg] at h
        exact h
      have hcont : ContinuousOn (fun r : ℝ => (r ^ 2)⁻¹) (uIcc RR M) := by
        intro r hr
        rw [uIcc_of_le hRM.le] at hr
        exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (lt_of_lt_of_le hR hr.1).ne')).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      ring
    have hcont_inv : ContinuousOn (fun r : ℝ => (16 * Real.pi / 9 * (aa ^ 6 * gg ^ 2)) * (r ^ 2)⁻¹) (Icc RR M) := by
      intro r hr
      exact (continuousAt_const.mul
        ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (lt_of_lt_of_le hR hr.1).ne'))).continuousWithinAt
    have hint_lhs : IntegrableOn
        (fun r : ℝ => (16 * Real.pi / 9 * (aa ^ 6 * gg ^ 2)) * (r ^ 2)⁻¹) (Ioc RR M) :=
      hcont_inv.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_rhs : IntegrableOn
        (fun r : ℝ => r ^ 2 * ∫ ww : S2, ‖∇ (poloidalFlux BB) (r • (ww : E3))‖ ^ 2 ∂sphereMeasure) (Ioc RR M) :=
      hpol.1.mono_set hsub1
    calc 16 * Real.pi / 9 * (aa ^ 6 * gg ^ 2) * (RR⁻¹ - M⁻¹)
        = ∫ r in Ioc RR M, (16 * Real.pi / 9 * (aa ^ 6 * gg ^ 2)) * (r ^ 2)⁻¹ := by
          rw [integral_const_mul, h_int_inv]
      _ ≤ ∫ r in Ioc RR M, r ^ 2 * ∫ ww : S2, ‖∇ (poloidalFlux BB) (r • (ww : E3))‖ ^ 2 ∂sphereMeasure := by
          refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun r hr => ?_
          exact hlower_r r hr.1
      _ ≤ ∫ r in Ioi (0 : ℝ), r ^ 2 * ∫ ww : S2, ‖∇ (poloidalFlux BB) (r • (ww : E3))‖ ^ 2 ∂sphereMeasure := by
          refine setIntegral_mono_set hpol.1 ?_ hsub1.eventuallySubset
          exact ae_of_all _ fun r => mul_nonneg (sq_nonneg r) (integral_nonneg fun _ => sq_nonneg _)
      _ = ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2 := hpol.2.symm
  have htend : Tendsto (fun M : ℝ => 16 * Real.pi / 9 * (aa ^ 6 * gg ^ 2) * (RR⁻¹ - M⁻¹))
      atTop (𝓝 (16 * Real.pi / 9 * (aa ^ 6 * gg ^ 2 / RR))) := by
    have h1 : Tendsto (fun M : ℝ => RR⁻¹ - M⁻¹) atTop (𝓝 (RR⁻¹ - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    have h2 := h1.const_mul (16 * Real.pi / 9 * (aa ^ 6 * gg ^ 2))
    convert h2 using 1
    ring
  exact le_of_tendsto htend (by filter_upwards [eventually_gt_atTop RR] with M hM; exact hbound_M M hM)

end DynamoLaws
