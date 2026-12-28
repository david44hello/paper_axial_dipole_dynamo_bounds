-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Defs
public import DynamoLaws.Induction.RadialPolar

/-!
# Trial functions for the radial eigenvalue
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient ENNReal

/-! ## Basic Euclidean and scaling helpers -/

private lemma continuous_coord (ii : Fin 3) : Continuous (fun x : E3 => x ii) :=
  PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) ii

private lemma basisVec_apply (ii jj : Fin 3) :
    basisVec ii jj = if jj = ii then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

private lemma inner_basisVec (v : E3) (ii : Fin 3) : inner ℝ v (basisVec ii) = v ii := by
  rw [basisVec, EuclideanSpace.inner_single_right]
  simp

private lemma norm_sq_E3 (x : E3) : ‖x‖ ^ 2 = ∑ i : Fin 3, x i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_basisVec (ii : Fin 3) : ‖basisVec ii‖ = 1 := by
  simp [basisVec]

private lemma abs_coord_le_norm (x : E3) (ii : Fin 3) : |x ii| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x ii

private lemma measurableSet_shell (ri ro : ℝ) : MeasurableSet (shell ri ro) := by
  have h1 : MeasurableSet {xx : E3 | ‖xx‖ < ro} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have h2 : MeasurableSet {xx : E3 | ri < ‖xx‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have h3 : MeasurableSet {_xx : E3 | ri = 0} := MeasurableSet.const _
  exact h1.inter (h2.union h3)

private lemma quasiMeasurePreserving_smul_E3 {c : ℝ} (hc : 0 < c) :
    QuasiMeasurePreserving (fun x : E3 => c • x) volume volume := by
  refine ⟨(continuous_const_smul c).measurable.aemeasurable, ?_⟩
  have h := Measure.map_addHaar_smul (volume : Measure E3) hc.ne'
  change Measure.map (fun x : E3 => c • x) volume ≪ volume
  rw [show (fun x : E3 => c • x) = (c • ·) from rfl, h]
  exact Measure.smul_absolutelyContinuous

private lemma quasiMeasurePreserving_mul_real {c : ℝ} (hc : 0 < c) :
    QuasiMeasurePreserving (fun r : ℝ => c * r) volume volume := by
  refine ⟨(continuous_const_mul c).measurable.aemeasurable, ?_⟩
  have h := Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne'
  change Measure.map (fun x : ℝ => c * x) volume ≪ volume
  rw [show (fun x : ℝ => c * x) = (c • ·) from rfl, h]
  exact Measure.smul_absolutelyContinuous

private lemma integrableOn_comp_smul_E3 {E : Type*} [NormedAddCommGroup E] {g : E3 → E} {c : ℝ}
    (hc : 0 < c) {s : Set E3} (hs : MeasurableSet s) (hg : IntegrableOn g s volume) :
    IntegrableOn (fun x : E3 => g (c • x)) ((fun x : E3 => c • x) ⁻¹' s) volume := by
  have hpre : MeasurableSet ((fun x : E3 => c • x) ⁻¹' s) :=
    hs.preimage (continuous_const_smul c).measurable
  rw [← integrable_indicator_iff hpre]
  exact ((integrable_indicator_iff hs).2 hg).comp_smul hc.ne'

private lemma integral_comp_smul_E3 {c : ℝ} (hc : 0 < c) (g : E3 → ℝ) :
    ∫ x : E3, g (c • x) = c⁻¹ ^ 3 * ∫ y : E3, g y := by
  rw [Measure.integral_comp_smul, finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_pos (by positivity), inv_pow]

private lemma setIntegral_comp_smul_E3 {c : ℝ} (hc : 0 < c) {s : Set E3} (hs : MeasurableSet s)
    (g : E3 → ℝ) :
    ∫ x in (fun x : E3 => c • x) ⁻¹' s, g (c • x) = c⁻¹ ^ 3 * ∫ y in s, g y := by
  have hpre : MeasurableSet ((fun x : E3 => c • x) ⁻¹' s) :=
    hs.preimage (continuous_const_smul c).measurable
  rw [← integral_indicator hpre, ← integral_indicator hs, ← integral_comp_smul_E3 hc]
  rfl

private lemma continuous_gradient_of_contDiff {ph : E3 → ℝ} (hph : ContDiff ℝ ∞ ph) :
    Continuous (gradient ph) :=
  (InnerProductSpace.toDual ℝ E3).symm.continuous.comp (hph.continuous_fderiv (by simp))

private lemma gradient_apply (ph : E3 → ℝ) (x : E3) (ii : Fin 3) :
    gradient ph x ii = fderiv ℝ ph x (basisVec ii) := by
  rw [← inner_basisVec, gradient, InnerProductSpace.toDual_symm_apply]

private lemma gradient_comp_smul {ph : E3 → ℝ} (hph : ContDiff ℝ ∞ ph) (c : ℝ) (y : E3) :
    gradient (fun z : E3 => ph (c • z)) y = c • gradient ph (c • y) := by
  have hd := (hph.differentiable (by simp) (c • y)).hasGradientAt
  have hfd : HasFDerivAt (fun z : E3 => ph (c • z))
      ((InnerProductSpace.toDual ℝ E3 (gradient ph (c • y))).comp
        (c • ContinuousLinearMap.id ℝ E3)) y :=
    (hasGradientAt_iff_hasFDerivAt.1 hd).comp y
      ((c • ContinuousLinearMap.id ℝ E3).hasFDerivAt)
  have hL : (InnerProductSpace.toDual ℝ E3 (gradient ph (c • y))).comp
      (c • ContinuousLinearMap.id ℝ E3) =
      InnerProductSpace.toDual ℝ E3 (c • gradient ph (c • y)) := by
    ext v
    simp [real_inner_smul_left, real_inner_smul_right]
  rw [hL] at hfd
  exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient

private lemma radialTrial_comp_smul {ww : E3 → ℝ} {GG : E3 → E3} {c : ℝ} (hc : 0 < c)
    (hw : RadialTrial ww GG) :
    RadialTrial (fun x => ww (c • x)) (fun x => c • GG (c • x)) where
  locallyIntegrable := by
    intro x
    obtain ⟨s, hs, hint⟩ := hw.locallyIntegrable (c • x)
    obtain ⟨u, hus, hu_open, hxu⟩ := mem_nhds_iff.mp hs
    refine ⟨(fun z : E3 => c • z) ⁻¹' u,
      (hu_open.preimage (continuous_const_smul c)).mem_nhds hxu,
      integrableOn_comp_smul_E3 hc hu_open.measurableSet (hint.mono_set hus)⟩
  gradient_mem := by
    have hmeas : AEStronglyMeasurable (fun x : E3 => GG (c • x)) volume :=
      hw.gradient_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_smul_E3 hc)
    have h1 : MemLp (fun x : E3 => GG (c • x)) 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm hmeas]
      exact ((memLp_two_iff_integrable_sq_norm hw.gradient_mem.aestronglyMeasurable).1
        hw.gradient_mem).comp_smul hc.ne'
    exact h1.const_smul c
  weak_gradient := by
    intro ph hph hcs ii
    let ps : E3 → ℝ := fun y => ph (c⁻¹ • y)
    have hps_cd : ContDiff ℝ ∞ ps := hph.comp (contDiff_const_smul c⁻¹)
    have hps_cs : HasCompactSupport ps :=
      hcs.comp_homeomorph (Homeomorph.smulOfNeZero c⁻¹ (inv_ne_zero hc.ne'))
    have hgrad : ∀ x : E3, gradient ph x ii = c * gradient ps (c • x) ii := by
      intro x
      have h := gradient_comp_smul hph c⁻¹ (c • x)
      rw [inv_smul_smul₀ hc.ne'] at h
      have h' : gradient ps (c • x) ii = c⁻¹ * gradient ph x ii := by
        change (gradient (fun z => ph (c⁻¹ • z)) (c • x)) ii = _
        rw [h, PiLp.smul_apply, smul_eq_mul]
      rw [h', mul_inv_cancel_left₀ hc.ne']
    have hL : ∫ x, ww (c • x) * gradient ph x ii =
        c * (c⁻¹ ^ 3 * ∫ y, ww y * gradient ps y ii) := by
      rw [← integral_comp_smul_E3 hc (fun y => ww y * gradient ps y ii), ← integral_const_mul]
      congr 1; ext x; rw [hgrad x]; ring
    have hR : ∫ x, (c • GG (c • x)) ii * ph x = c * (c⁻¹ ^ 3 * ∫ y, GG y ii * ps y) := by
      rw [← integral_comp_smul_E3 hc (fun y => GG y ii * ps y), ← integral_const_mul]
      congr 1; ext x
      simp only [ps, PiLp.smul_apply, smul_eq_mul, inv_smul_smul₀ hc.ne']
      ring
    rw [hL, hR, hw.weak_gradient ps hps_cd hps_cs ii]
    ring
  zero_mean := by
    have hq := quasiMeasurePreserving_mul_real hc
    filter_upwards [ae_of_ae_map hq.aemeasurable (hq.absolutelyContinuous.ae_le hw.zero_mean)]
      with r hr hpos
    simpa [smul_smul] using hr (mul_pos hc hpos)

/-! ## Sphere symmetries and polar coordinates -/

private def sphereMap (U : E3 ≃ₗᵢ[ℝ] E3) (om : S2) : S2 :=
  ⟨U om, by rw [mem_sphere_zero_iff_norm, U.norm_map]; exact norm_eq_of_mem_sphere om⟩

private lemma continuous_sphereMap (U : E3 ≃ₗᵢ[ℝ] E3) : Continuous (sphereMap U) :=
  (U.continuous.comp continuous_subtypeVal).subtype_mk _

open scoped Pointwise in
private lemma measurePreserving_sphereMap (U : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (sphereMap U) sphereMeasure sphereMeasure := by
  refine ⟨(continuous_sphereMap U).measurable, ?_⟩
  ext s hs
  have hs' : MeasurableSet ((sphereMap U) ⁻¹' s) :=
    hs.preimage (continuous_sphereMap U).measurable
  rw [Measure.map_apply (continuous_sphereMap U).measurable hs,
    (volume : Measure E3).toSphere_apply' hs', (volume : Measure E3).toSphere_apply' hs]
  congr 1
  have hset : Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → E3) '' ((sphereMap U) ⁻¹' s)) =
      U ⁻¹' (Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → E3) '' s)) := by
    ext x
    simp only [mem_preimage, Set.mem_smul, mem_image]
    constructor
    · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨r, hr, (sphereMap U w : E3), ⟨sphereMap U w, hw, rfl⟩, (map_smul U r (w : E3)).symm⟩
    · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, hgx⟩
      have hinv : sphereMap U (sphereMap U.symm w) = w := Subtype.ext (U.apply_symm_apply _)
      refine ⟨r, hr, (sphereMap U.symm w : E3), ⟨sphereMap U.symm w, by rwa [hinv], rfl⟩, ?_⟩
      change r • U.symm (w : E3) = x
      rw [← map_smul, hgx, U.symm_apply_apply]
  rw [hset]
  exact U.measurePreserving.measure_preimage_emb
    U.toHomeomorph.toMeasurableEquiv.measurableEmbedding _

private lemma integral_sphereMap (U : E3 ≃ₗᵢ[ℝ] E3) (f : E3 → ℝ) :
    ∫ om : S2, f (U om) ∂sphereMeasure = ∫ om : S2, f om ∂sphereMeasure := by
  let e : S2 ≃ₜ S2 :=
    { toFun := sphereMap U
      invFun := sphereMap U.symm
      left_inv := fun om => Subtype.ext (U.symm_apply_apply _)
      right_inv := fun om => Subtype.ext (U.apply_symm_apply _)
      continuous_toFun := continuous_sphereMap U
      continuous_invFun := continuous_sphereMap U.symm }
  exact (measurePreserving_sphereMap U).integral_comp e.measurableEmbedding (fun om : S2 => f om)

private lemma sphereMeasure_univ_pos : 0 < (sphereMeasure (univ : Set S2)).toReal := by
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [Ne, Measure.measure_univ_eq_zero]
  exact Measure.toSphere_ne_zero _

private lemma integral_sphere_odd {f : E3 → ℝ} (hf : ∀ x, f (-x) = -f x) :
    ∫ om : S2, f om ∂sphereMeasure = 0 := by
  have h1 := integral_sphereMap (LinearIsometryEquiv.neg ℝ) f
  have h2 : ∫ om : S2, f ((LinearIsometryEquiv.neg ℝ : E3 ≃ₗᵢ[ℝ] E3) om) ∂sphereMeasure =
      -∫ om : S2, f om ∂sphereMeasure := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun om => hf om)
  linarith

private lemma integral_sphere_coord_sq (i j : Fin 3) :
    ∫ om : S2, (om : E3) i ^ 2 ∂sphereMeasure = ∫ om : S2, (om : E3) j ^ 2 ∂sphereMeasure := by
  have h := integral_sphereMap
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) (fun x : E3 => x j ^ 2)
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun om => ?_)
  simp [LinearIsometryEquiv.piLpCongrLeft_apply]

private lemma integrable_sphere_of_continuous {ff : S2 → ℝ} (hf : Continuous ff) :
    Integrable ff sphereMeasure := by
  haveI : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace ff)

private lemma integral_sphere_one_eq_three_mul :
    ∫ _om : S2, (1 : ℝ) ∂sphereMeasure = 3 * ∫ om : S2, (om : E3) 2 ^ 2 ∂sphereMeasure := by
  have hsum : ∀ om : S2, (1 : ℝ) = ∑ i : Fin 3, (om : E3) i ^ 2 := by
    intro om
    have h := norm_sq_E3 (om : E3)
    rw [norm_eq_of_mem_sphere om, one_pow] at h
    exact h
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun om : S2 => (om : E3) i ^ 2) sphereMeasure := fun i _ =>
    integrable_sphere_of_continuous (((continuous_coord i).comp continuous_subtypeVal).pow 2)
  calc ∫ _om : S2, (1 : ℝ) ∂sphereMeasure
      = ∫ om : S2, ∑ i : Fin 3, (om : E3) i ^ 2 ∂sphereMeasure := by
        congr 1; ext om; exact hsum om
    _ = ∑ i : Fin 3, ∫ om : S2, (om : E3) i ^ 2 ∂sphereMeasure :=
        integral_finsetSum Finset.univ hint
    _ = ∑ _i : Fin 3, ∫ om : S2, (om : E3) 2 ^ 2 ∂sphereMeasure :=
        Finset.sum_congr rfl fun i _ => integral_sphere_coord_sq i 2
    _ = 3 * ∫ om : S2, (om : E3) 2 ^ 2 ∂sphereMeasure := by
        simp [Finset.sum_const, Finset.card_univ]

private lemma integral_sphere_coord2_sq_pos :
    0 < ∫ om : S2, (om : E3) 2 ^ 2 ∂sphereMeasure := by
  have h1 : ∫ _om : S2, (1 : ℝ) ∂sphereMeasure = (sphereMeasure (univ : Set S2)).toReal := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real]
  linarith [integral_sphere_one_eq_three_mul, sphereMeasure_univ_pos]

private lemma norm_smul_sphere {r : ℝ} (hr : 0 ≤ r) (om : S2) : ‖r • (om : E3)‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere om, mul_one]

private lemma radial_x2_grad_norm_sq (p p' : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (om : S2) :
    ‖(if r • (om : E3) = 0 then (0 : E3) else
      p ‖r • (om : E3)‖ • basisVec 2 +
        ((r • (om : E3)) 2 * p' ‖r • (om : E3)‖ / ‖r • (om : E3)‖) • (r • (om : E3)))‖ ^ 2 =
      p r ^ 2 * (1 - (om : E3) 2 ^ 2) + (p r + r * p' r) ^ 2 * (om : E3) 2 ^ 2 := by
  have hom : ‖(om : E3)‖ = 1 := norm_eq_of_mem_sphere om
  have hnorm : ‖r • (om : E3)‖ = r := norm_smul_sphere hr.le om
  have hne : r • (om : E3) ≠ 0 := by
    intro h; have := congrArg norm h; rw [hnorm, norm_zero] at this; linarith
  rw [if_neg hne, hnorm]
  have hsimpl : ((r • (om : E3)) 2 * p' r / r) • (r • (om : E3)) =
      (r * p' r * (om : E3) 2) • (om : E3) := by
    rw [PiLp.smul_apply, smul_eq_mul, smul_smul]
    congr 1
    field_simp
  rw [hsimpl, norm_add_sq_real, norm_smul, norm_smul, norm_basisVec, hom,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm, inner_basisVec]
  simp only [Real.norm_eq_abs, mul_one, sq_abs]
  ring

private lemma integral_sphere_radial_x2_grad (p p' : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ om : S2, ‖(if r • (om : E3) = 0 then (0 : E3) else
      p ‖r • (om : E3)‖ • basisVec 2 +
        ((r • (om : E3)) 2 * p' ‖r • (om : E3)‖ / ‖r • (om : E3)‖) • (r • (om : E3)))‖ ^ 2
      ∂sphereMeasure =
      (2 * p r ^ 2 + (p r + r * p' r) ^ 2) * ∫ om : S2, (om : E3) 2 ^ 2 ∂sphereMeasure := by
  simp_rw [radial_x2_grad_norm_sq p p' hr]
  have hint_sq : Integrable (fun om : S2 => (om : E3) 2 ^ 2) sphereMeasure :=
    integrable_sphere_of_continuous (((continuous_coord 2).comp continuous_subtypeVal).pow 2)
  have hint_one : Integrable (fun _ : S2 => (1 : ℝ)) sphereMeasure := integrable_const 1
  have hint_sub : Integrable (fun om : S2 => (1 : ℝ) - (om : E3) 2 ^ 2) sphereMeasure :=
    hint_one.sub hint_sq
  rw [integral_add (hint_sub.const_mul _) (hint_sq.const_mul _),
      integral_const_mul, integral_const_mul, integral_sub hint_one hint_sq,
      integral_sphere_one_eq_three_mul]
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

private lemma integral_polar_E3 {F : E3 → ℝ} (hFint : Integrable F volume) :
    ∫ x : E3, F x =
      ∫ r in Ioi (0 : ℝ), r ^ 2 * ∫ om : S2, F (r • (om : E3)) ∂sphereMeasure := by
  have hmeas0 : MeasurableSet ({0}ᶜ : Set E3) := (measurableSet_singleton (0 : E3)).compl
  have h1 : ∫ x : E3, F x = ∫ x in ({0}ᶜ : Set E3), F x := by
    rw [restrict_compl_singleton]
  rw [h1, ← integral_subtype_comap hmeas0 F]
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E3)
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by simp [finrank_euclideanSpace_fin]
  rw [hdim] at hmp
  let e := homeomorphUnitSphereProd E3
  let G : S2 × Ioi (0 : ℝ) → ℝ := fun p => F ((p.2 : ℝ) • (p.1 : E3))
  have hGe : ∀ x : ({0}ᶜ : Set E3), G (e x) = F x.1 := fun x => by
    have hcoe : ((e x).2 : ℝ) • ((e x).1 : E3) = (x : E3) := by
      rcases h : e x with ⟨a, r⟩
      have hsym : ((e.symm (a, r) : ({0}ᶜ : Set E3)) : E3) = (x : E3) := by
        rw [← h, e.symm_apply_apply]
      rw [← hsym]
      change (r : ℝ) • (a : E3) = ((homeomorphUnitSphereProd E3).symm (a, r) : E3)
      rw [homeomorphUnitSphereProd_symm_apply_coe E3]
    dsimp [G]
    rw [hcoe]
  have h2 : ∫ x : ({0}ᶜ : Set E3), F x.1 ∂(volume.comap Subtype.val) =
      ∫ p : S2 × Ioi (0 : ℝ), G p ∂(sphereMeasure.prod (Measure.volumeIoiPow 2)) := by
    rw [← hmp.integral_comp e.measurableEmbedding G]
    congr 1; ext x; exact (hGe x).symm
  have hGint : Integrable G (sphereMeasure.prod (Measure.volumeIoiPow 2)) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    have hmp_sub : MeasurePreserving (Subtype.val : ({0}ᶜ : Set E3) → E3)
        (volume.comap Subtype.val) (volume.restrict ({0}ᶜ : Set E3)) := by
      first
      | exact measurePreserving_subtype_coe hmeas0
      | exact measurePreserving_subtype_coe hmeas0 volume
    have hsub : Integrable (fun x : ({0}ᶜ : Set E3) => F x.1) (volume.comap Subtype.val) :=
      (hmp_sub.integrable_comp_emb
        (MeasurableEmbedding.subtype_coe hmeas0)).2 hFint.integrableOn
    exact hsub.congr (Eventually.of_forall fun x => (hGe x).symm)
  rw [h2, integral_prod_symm G hGint]
  exact integral_volumeIoiPow_two (fun r => ∫ ww : S2, F (r • (ww : E3)) ∂sphereMeasure)

private lemma setIntegral_polar_shell_E3 {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {f : E3 → ℝ}
    (hf : IntegrableOn f (shell a b) volume) :
    ∫ x in shell a b, f x =
      ∫ r in Ioc a b, r ^ 2 * ∫ om : S2, f (r • (om : E3)) ∂sphereMeasure := by
  rw [integral_shell ha hab hf, intervalIntegral.integral_of_le hab.le]

private lemma integrable_of_radial_bound {f : E3 → ℝ} (hf : AEStronglyMeasurable f volume)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0) volume)
    (hbound : ∀ x : E3, x ≠ 0 → ‖f x‖ ≤ g ‖x‖ / ‖x‖ ^ 2) :
    Integrable f volume := by
  have h1 : Integrable (fun x : E3 => (fun r => g r / r ^ 2) ‖x‖) volume := by
    rw [integrable_fun_norm_addHaar (volume : Measure E3) (f := fun r => g r / r ^ 2)]
    refine hg.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr0 : r ≠ 0 := (mem_Ioi.1 hr).ne'
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    field_simp
  refine h1.mono' hf ?_
  have h0 : ∀ᵐ x : E3, x ≠ 0 := Measure.ae_ne volume 0
  filter_upwards [h0] with x hx using hbound x hx

/-! ## Functions `x₃ p(|x|)` with a piecewise differentiable profile -/

private lemma radial_profile_bound {p p' : ℝ → ℝ} (S : Finset ℝ) {M : ℝ}
    (hcont : ContinuousOn p (Ioi 0))
    (hderiv : ∀ r > 0, r ∉ (S : Set ℝ) → HasDerivAt p (p' r) r) (hmeas : Measurable p')
    (hb : ∀ r > 0, r * |p' r| ≤ M) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a * |p b - p a| ≤ M * (b - a) := by
  have hbd : ∀ r, a < r → |p' r| ≤ M / a := by
    intro r hr
    rw [le_div_iff₀ ha]
    have h1 := hb r (ha.trans hr)
    nlinarith [abs_nonneg (p' r)]
  have hint : IntervalIntegrable p' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    haveI : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
    refine Integrable.mono' (integrable_const (M / a)) hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using hbd r hr.1
  have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le p p' hab
    S.countable_toSet (hcont.mono fun r hr => lt_of_lt_of_le ha hr.1)
    (fun x hx => hderiv x (ha.trans hx.1.1) hx.2) hint
  have hle : ‖∫ x in a..b, p' x‖ ≤ M / a * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
      rw [uIoc_of_le hab] at hx
      exact hbd x hx.1
  rw [hftc, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at hle
  calc a * |p b - p a| ≤ a * (M / a * (b - a)) := mul_le_mul_of_nonneg_left hle ha.le
    _ = M * (b - a) := by field_simp

private lemma lipschitz_radial_x2 {p p' : ℝ → ℝ} (S : Finset ℝ) {M : ℝ}
    (hcont : ContinuousOn p (Ioi 0))
    (hderiv : ∀ r > 0, r ∉ (S : Set ℝ) → HasDerivAt p (p' r) r) (hmeas : Measurable p')
    (h0 : ∀ r > 0, |p r| ≤ M) (hb : ∀ r > 0, r * |p' r| ≤ M) :
    LipschitzWith (Real.toNNReal (2 * M)) (fun x : E3 => x 2 * p ‖x‖) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h0 1 one_pos)
  have key : ∀ x y : E3, ‖x‖ ≤ ‖y‖ → |x 2 * p ‖x‖ - y 2 * p ‖y‖| ≤ 2 * M * ‖x - y‖ := by
    intro x y hxy
    by_cases hx : x = 0
    · subst hx
      by_cases hy : y = 0
      · subst hy; simp
      · have h1 := h0 ‖y‖ (norm_pos_iff.2 hy)
        have h2 := abs_coord_le_norm y 2
        rw [show (0 : E3) 2 = 0 from rfl, zero_mul, zero_sub, abs_neg, abs_mul, zero_sub, norm_neg]
        have h3 : |y 2| * |p ‖y‖| ≤ ‖y‖ * M :=
          mul_le_mul h2 h1 (abs_nonneg _) (norm_nonneg _)
        nlinarith [mul_nonneg hM (norm_nonneg y)]
    · have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx
      have h1 := radial_profile_bound S hcont hderiv hmeas hb hxp hxy
      have h2 := h0 ‖y‖ (hxp.trans_le hxy)
      have h3 : |x 2 - y 2| ≤ ‖x - y‖ := abs_coord_le_norm (x - y) 2
      have h4 := abs_coord_le_norm x 2
      have h5 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le y x
      calc |x 2 * p ‖x‖ - y 2 * p ‖y‖|
          = |(x 2 - y 2) * p ‖y‖ + x 2 * (p ‖x‖ - p ‖y‖)| := by congr 1; ring
        _ ≤ |x 2 - y 2| * |p ‖y‖| + |x 2| * |p ‖x‖ - p ‖y‖| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ ‖x - y‖ * M + ‖x‖ * |p ‖y‖ - p ‖x‖| := by
            rw [abs_sub_comm (p ‖x‖)]
            exact add_le_add (mul_le_mul h3 h2 (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
        _ ≤ 2 * M * ‖x - y‖ := by nlinarith [mul_le_mul_of_nonneg_left h5 hM]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact key x y h
  · rw [abs_sub_comm, norm_sub_rev]; exact key y x h

private lemma hasLineDerivAt_radial_x2 {p p' : ℝ → ℝ} {x : E3} (hx : x ≠ 0)
    (hp : HasDerivAt p (p' ‖x‖) ‖x‖) (ii : Fin 3) :
    HasLineDerivAt ℝ (fun x : E3 => x 2 * p ‖x‖)
      ((p ‖x‖ • basisVec 2 + (x 2 * p' ‖x‖ / ‖x‖) • x) ii) x (basisVec ii) := by
  have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hnorm : ∀ t : ℝ, ‖x + t • basisVec ii‖ = √(‖x‖ ^ 2 + 2 * t * x ii + t ^ 2) := by
    intro t
    rw [← Real.sqrt_sq (norm_nonneg (x + t • basisVec ii)), norm_add_sq_real, norm_smul,
      norm_basisVec, real_inner_smul_right, inner_basisVec, Real.norm_eq_abs, mul_one, sq_abs]
    congr 1; ring
  have hq : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * t * x ii + t ^ 2) (2 * x ii) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t * x ii) (2 * x ii) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (x ii)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    simpa using (h1.const_add (‖x‖ ^ 2)).fun_add h2
  have hs : HasDerivAt (fun t : ℝ => ‖x + t • basisVec ii‖) (x ii / ‖x‖) 0 := by
    simp_rw [hnorm]
    have h3 := hq.sqrt (by simpa using hx)
    convert h3 using 1
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Real.sqrt_sq hxp.le]
    field_simp
  have hc : HasDerivAt (fun t : ℝ => (x + t • basisVec ii) 2) (basisVec ii 2) 0 := by
    have h4 : HasDerivAt (fun t : ℝ => x 2 + t * basisVec ii 2) (1 * basisVec ii 2) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _
    rw [one_mul] at h4
    exact h4
  have hx0 : x + (0 : ℝ) • basisVec ii = x := by simp
  have hpc : HasDerivAt (fun t : ℝ => p ‖x + t • basisVec ii‖) (p' ‖x‖ * (x ii / ‖x‖)) 0 := by
    have hp0 : HasDerivAt p (p' ‖x‖) ‖x + (0 : ℝ) • basisVec ii‖ := by rwa [hx0]
    exact hp0.comp (0 : ℝ) hs
  have h := hc.fun_mul hpc
  rw [hx0] at h
  change HasDerivAt (fun t : ℝ => (x + t • basisVec ii) 2 * p ‖x + t • basisVec ii‖) _ 0
  convert h using 1
  have hbb : basisVec 2 ii = basisVec ii 2 := by
    rw [basisVec_apply, basisVec_apply]; simp only [eq_comm]
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hbb]
  ring

private lemma weak_gradient_radial_x2 {p p' : ℝ → ℝ} (S : Finset ℝ) {M : ℝ}
    (hcont : ContinuousOn p (Ioi 0))
    (hderiv : ∀ r > 0, r ∉ (S : Set ℝ) → HasDerivAt p (p' r) r) (hmeas : Measurable p')
    (h0 : ∀ r > 0, |p r| ≤ M) (hb : ∀ r > 0, r * |p' r| ≤ M) :
    ∀ ph : E3 → ℝ, ContDiff ℝ ∞ ph → HasCompactSupport ph → ∀ ii,
      ∫ x, (x 2 * p ‖x‖) * gradient ph x ii =
        -∫ x, (if x = 0 then (0 : E3) else
          p ‖x‖ • basisVec 2 + (x 2 * p' ‖x‖ / ‖x‖) • x) ii * ph x := by
  intro ph hph hcs ii
  have hlip := lipschitz_radial_x2 S hcont hderiv hmeas h0 hb
  obtain ⟨D, hD⟩ := hph.lipschitzWith_of_hasCompactSupport hcs (by simp)
  have h := hlip.integral_lineDeriv_mul_eq (μ := (volume : Measure E3)) hD hcs (basisVec ii)
  have hL : ∫ x, lineDeriv ℝ (fun x : E3 => x 2 * p ‖x‖) x (basisVec ii) * ph x =
      ∫ x, (if x = 0 then (0 : E3) else
          p ‖x‖ • basisVec 2 + (x 2 * p' ‖x‖ / ‖x‖) • x) ii * ph x := by
    refine integral_congr_ae ?_
    have hS : ∀ᵐ x : E3, ∀ s ∈ (S : Set ℝ), ‖x‖ ≠ s := by
      rw [ae_ball_iff S.countable_toSet]
      intro s _
      rw [ae_iff]
      have hset : {x : E3 | ¬ ‖x‖ ≠ s} = Metric.sphere (0 : E3) s := by
        ext x; simp
      rw [hset]
      exact Measure.addHaar_sphere volume 0 s
    filter_upwards [hS, Measure.ae_ne (volume : Measure E3) 0] with x hx hx0
    rw [if_neg hx0, (hasLineDerivAt_radial_x2 hx0
      (hderiv ‖x‖ (norm_pos_iff.2 hx0) fun hmem => hx _ hmem rfl) ii).lineDeriv]
  have hR : ∫ x, lineDeriv ℝ ph x (-basisVec ii) * (x 2 * p ‖x‖) =
      -∫ x, (x 2 * p ‖x‖) * gradient ph x ii := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [((hph.differentiable (by simp)) x).lineDeriv_eq_fderiv, map_neg, gradient_apply]
    ring
  rw [hL, hR] at h
  linarith

private lemma radial_x2_grad_bound (p p' : ℝ → ℝ) {x : E3} (hx : x ≠ 0) :
    ‖(if x = 0 then (0 : E3) else
      p ‖x‖ • basisVec 2 + (x 2 * p' ‖x‖ / ‖x‖) • x)‖ ^ 2 ≤
      (2 * (‖x‖ * p ‖x‖) ^ 2 + ‖x‖ ^ 2 * (p ‖x‖ + ‖x‖ * p' ‖x‖) ^ 2) / ‖x‖ ^ 2 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let om : S2 := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_cancel₀ hr.ne']⟩
  have hxeq : ‖x‖ • (om : E3) = x := smul_inv_smul₀ hr.ne' x
  have hsq := radial_x2_grad_norm_sq p p' hr om
  rw [hxeq] at hsq
  rw [hsq]
  have hom2_le : (om : E3) 2 ^ 2 ≤ 1 := by
    have h1 : |(om : E3) 2| ≤ 1 := by
      calc |(om : E3) 2| ≤ ‖(om : E3)‖ := abs_coord_le_norm om 2
        _ = 1 := norm_eq_of_mem_sphere om
    exact (sq_le_one_iff_abs_le_one _).2 h1
  have hom2_nn : 0 ≤ (om : E3) 2 ^ 2 := sq_nonneg _
  have h1 : p ‖x‖ ^ 2 * (1 - (om : E3) 2 ^ 2) ≤ 2 * p ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (p ‖x‖)]
  have h2 : (p ‖x‖ + ‖x‖ * p' ‖x‖) ^ 2 * (om : E3) 2 ^ 2 ≤ (p ‖x‖ + ‖x‖ * p' ‖x‖) ^ 2 := by
    nlinarith [sq_nonneg (p ‖x‖ + ‖x‖ * p' ‖x‖)]
  have hr2 : 0 < ‖x‖ ^ 2 := pow_pos hr 2
  rw [le_div_iff₀ hr2]
  nlinarith
/-! ## A radial mollifier -/

private def rho (x : E3) : ℝ := Real.smoothTransition (2 - 2 * ‖x‖ ^ 2)

private lemma contDiff_rho : ContDiff ℝ ∞ rho :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

private lemma rho_nonneg (x : E3) : 0 ≤ rho x := Real.smoothTransition.nonneg _

private lemma rho_le_one (x : E3) : rho x ≤ 1 := Real.smoothTransition.le_one _

private lemma rho_zero : rho 0 = 1 :=
  Real.smoothTransition.one_of_one_le (by simp)

private lemma rho_eq_zero {x : E3} (hx : 1 ≤ ‖x‖) : rho x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

private lemma hasCompactSupport_rho : HasCompactSupport rho := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) 1) ?_
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hx (rho_eq_zero (not_le.1 h).le)

private lemma integral_rho_pos : 0 < ∫ x, rho x :=
  contDiff_rho.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hasCompactSupport_rho rho_nonneg (x := 0) (by rw [rho_zero]; exact one_ne_zero)

private def moll (n : ℕ) (x : E3) : ℝ :=
  (∫ y, rho y)⁻¹ * ((n : ℝ) + 1) ^ 3 * rho (((n : ℝ) + 1) • x)

private lemma contDiff_moll (n : ℕ) : ContDiff ℝ ∞ (moll n) :=
  contDiff_const.mul (contDiff_rho.comp (contDiff_const_smul _))

private lemma moll_nonneg (n : ℕ) (x : E3) : 0 ≤ moll n x := by
  have h := integral_rho_pos
  exact mul_nonneg (by positivity) (rho_nonneg _)

private lemma moll_le (n : ℕ) (x : E3) : moll n x ≤ (∫ y, rho y)⁻¹ * ((n : ℝ) + 1) ^ 3 := by
  have h := integral_rho_pos
  exact mul_le_of_le_one_right (by positivity) (rho_le_one _)

private lemma moll_eq_zero {n : ℕ} {x : E3} (hx : 1 / ((n : ℝ) + 1) ≤ ‖x‖) : moll n x = 0 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold moll
  rw [rho_eq_zero, mul_zero]
  rw [norm_smul, Real.norm_of_nonneg hn.le]
  rwa [div_le_iff₀' hn] at hx

private lemma moll_radial (n : ℕ) {x y : E3} (h : ‖x‖ = ‖y‖) : moll n x = moll n y := by
  simp only [moll, rho, norm_smul, h]

private lemma hasCompactSupport_moll (n : ℕ) : HasCompactSupport (moll n) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) 1) ?_
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_contra h
  refine hx (moll_eq_zero (le_trans ?_ (not_le.1 h).le))
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private lemma integral_moll (n : ℕ) : ∫ x, moll n x = 1 := by
  have h := integral_rho_pos
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold moll
  rw [integral_const_mul, integral_comp_smul_E3 hn]
  field_simp

private lemma moll_tendsto {g : E3 → ℝ} (hg : LocallyIntegrable g volume) :
    ∀ᵐ x, Tendsto (fun n => ∫ y, moll n (x - y) * g y) atTop (𝓝 (g x)) := by
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure E3)).ae_tendsto_average_norm_sub hg]
    with x h
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hr⟩
  have h1 := (h.comp (Besicovitch.tendsto_filterAt (volume : Measure E3) x)).comp hlim
  have hc := integral_rho_pos
  refine tendsto_integral_smul_of_tendsto_average_norm_sub (g := fun n y => moll n (x - y))
    ((∫ y, rho y)⁻¹ * (volume : Measure E3).real (Metric.ball 0 1)) h1 ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n => hg.integrableOn_isCompact (isCompact_closedBall _ _)
  · refine tendsto_const_nhds.congr fun n => ?_
    rw [integral_sub_left_eq_self (moll n) volume x, integral_moll]
  · refine Eventually.of_forall fun n y hy => ?_
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    by_contra hh
    exact hy (moll_eq_zero (not_le.1 hh).le)
  · refine Eventually.of_forall fun n y => ?_
    rw [abs_of_nonneg (moll_nonneg _ _),
      Measure.addHaar_real_closedBall (volume : Measure E3) x (hr n).le, finrank_euclideanSpace_fin]
    have hv : 0 < (volume : Measure E3).real (Metric.ball 0 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    refine (moll_le n _).trans (le_of_eq ?_)
    field_simp

/-! ## The mollified trial function -/

private lemma lsmul_conv_eq (k f : E3 → ℝ) :
    (fun x => ∫ y, k (x - y) * f y) =
      MeasureTheory.convolution k f (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  funext x
  rw [convolution_lsmul_swap]
  rfl

private lemma contDiff_mollify (n : ℕ) {ww : E3 → ℝ} (hw : LocallyIntegrable ww volume) :
    ContDiff ℝ ∞ (fun x => ∫ y, moll n (x - y) * ww y) := by
  rw [lsmul_conv_eq]
  exact (hasCompactSupport_moll n).contDiff_convolution_left _ (contDiff_moll n) hw

private lemma integrable_moll_smul (n : ℕ) (x : E3) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E3 → E} (hf : LocallyIntegrable f volume) :
    Integrable (fun y => moll n (x - y) • f y) volume :=
  hf.integrable_smul_left_of_hasCompactSupport
    ((contDiff_moll n).continuous.comp (continuous_const.sub continuous_id))
    ((hasCompactSupport_moll n).comp_homeomorph (Homeomorph.subLeft x))

private lemma gradient_mollify (n : ℕ) {ww : E3 → ℝ} {GG : E3 → E3} (hw : RadialTrial ww GG)
    (x : E3) :
    gradient (fun x => ∫ y, moll n (x - y) * ww y) x = ∫ y, moll n (x - y) • GG y := by
  have hGl : LocallyIntegrable GG volume := hw.gradient_mem.locallyIntegrable one_le_two
  have hk1 : ContDiff ℝ 1 (moll n) := (contDiff_moll n).of_le (by simp)
  ext ii
  have hcomp : (∫ y, moll n (x - y) • GG y) ii = ∫ y, moll n (x - y) * GG y ii :=
    ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) ii : E3 →L[ℝ] ℝ).integral_comp_comm
      (integrable_moll_smul n x hGl)).symm
  have hfd := (hasCompactSupport_moll n).hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hk1 hw.locallyIntegrable x
  have hex := ((hasCompactSupport_moll n).fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL E3)
    (hk1.continuous_fderiv one_ne_zero) hw.locallyIntegrable x
  have h1 : gradient (fun x => ∫ y, moll n (x - y) * ww y) x ii =
      ∫ t, fderiv ℝ (moll n) t (basisVec ii) * ww (x - t) := by
    rw [gradient_apply, lsmul_conv_eq, hfd.fderiv, convolution_def,
      ContinuousLinearMap.integral_apply hex.integrable]
    rfl
  have h2 : ∫ t, fderiv ℝ (moll n) t (basisVec ii) * ww (x - t) =
      ∫ y, fderiv ℝ (moll n) (x - y) (basisVec ii) * ww y := by
    rw [← integral_sub_left_eq_self
      (fun t => fderiv ℝ (moll n) t (basisVec ii) * ww (x - t)) volume x]
    simp only [sub_sub_cancel]
  let ps : E3 → ℝ := fun y => moll n (x - y)
  have hps : ContDiff ℝ ∞ ps := (contDiff_moll n).comp (contDiff_const.sub contDiff_id)
  have hpc : HasCompactSupport ps :=
    (hasCompactSupport_moll n).comp_homeomorph (Homeomorph.subLeft x)
  have hgr : ∀ y, gradient ps y ii = -fderiv ℝ (moll n) (x - y) (basisVec ii) := by
    intro y
    have h3 : HasFDerivAt ps ((fderiv ℝ (moll n) (x - y)).comp
        (-ContinuousLinearMap.id ℝ E3)) y :=
      ((hk1.differentiable one_ne_zero (x - y)).hasFDerivAt).comp y
        ((hasFDerivAt_id y).const_sub x)
    rw [gradient_apply, h3.fderiv]
    simp
  have h4 := hw.weak_gradient ps hps hpc ii
  have h5 : ∫ y, ww y * gradient ps y ii =
      -∫ y, fderiv ℝ (moll n) (x - y) (basisVec ii) * ww y := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hgr]
    ring
  have h6 : ∫ y, GG y ii * ps y = ∫ y, moll n (x - y) * GG y ii :=
    integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  rw [hcomp, h1, h2, ← h6]
  linarith

private lemma norm_gradient_mollify_sq_le (n : ℕ) {ww : E3 → ℝ} {GG : E3 → E3}
    (hw : RadialTrial ww GG) (x : E3) :
    ‖gradient (fun x => ∫ y, moll n (x - y) * ww y) x‖ ^ 2 ≤
      ∫ y, moll n (x - y) * ‖GG y‖ ^ 2 := by
  have hGl : LocallyIntegrable GG volume := hw.gradient_mem.locallyIntegrable one_le_two
  have hG2 : Integrable (fun y => ‖GG y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hw.gradient_mem.aestronglyMeasurable).1 hw.gradient_mem
  rw [gradient_mollify n hw x]
  set v : E3 := ∫ y, moll n (x - y) • GG y with hv
  have hint := integrable_moll_smul n x hGl
  have hi2 : Integrable (fun y => moll n (x - y) * ‖GG y‖ ^ 2) volume :=
    integrable_moll_smul n x hG2.locallyIntegrable
  have hi1 : Integrable (fun y => moll n (x - y)) volume :=
    ((contDiff_moll n).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_moll n)).comp_sub_left x
  have h1 : ‖v‖ ^ 2 = ∫ y, inner ℝ v (moll n (x - y) • GG y) := by
    rw [integral_inner hint v, ← hv, real_inner_self_eq_norm_sq]
  have h2 : ∫ y, inner ℝ v (moll n (x - y) • GG y) ≤
      ∫ y, (‖v‖ ^ 2 / 2 * moll n (x - y) + 1 / 2 * (moll n (x - y) * ‖GG y‖ ^ 2)) := by
    refine integral_mono (hint.const_inner v)
      ((hi1.const_mul _).add (hi2.const_mul _)) fun y => ?_
    simp only [real_inner_smul_right]
    have h3 := real_inner_le_norm v (GG y)
    have h4 := moll_nonneg n (x - y)
    have h5 : inner ℝ v (GG y) ≤ ‖v‖ ^ 2 / 2 + 1 / 2 * ‖GG y‖ ^ 2 := by
      nlinarith [sq_nonneg (‖v‖ - ‖GG y‖)]
    calc moll n (x - y) * inner ℝ v (GG y)
        ≤ moll n (x - y) * (‖v‖ ^ 2 / 2 + 1 / 2 * ‖GG y‖ ^ 2) := mul_le_mul_of_nonneg_left h5 h4
      _ = _ := by ring
  rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    integral_sub_left_eq_self (moll n) volume x, integral_moll] at h2
  linarith

private lemma integral_gradient_mollify_le (n : ℕ) {ww : E3 → ℝ} {GG : E3 → E3}
    (hw : RadialTrial ww GG) :
    Integrable (fun x => ‖gradient (fun x => ∫ y, moll n (x - y) * ww y) x‖ ^ 2) volume ∧
    ∫ x, ‖gradient (fun x => ∫ y, moll n (x - y) * ww y) x‖ ^ 2 ≤ ∫ x, ‖GG x‖ ^ 2 := by
  have hG2 : Integrable (fun y => ‖GG y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hw.gradient_mem.aestronglyMeasurable).1 hw.gradient_mem
  have hk : Integrable (moll n) volume :=
    (contDiff_moll n).continuous.integrable_of_hasCompactSupport (hasCompactSupport_moll n)
  have h1 : Integrable (fun x => ∫ y, moll n (x - y) * ‖GG y‖ ^ 2) volume := by
    rw [lsmul_conv_eq (moll n) (fun y => ‖GG y‖ ^ 2)]
    exact hk.integrable_convolution _ hG2
  have h2 : ∫ x, ∫ y, moll n (x - y) * ‖GG y‖ ^ 2 = ∫ x, ‖GG x‖ ^ 2 := by
    rw [lsmul_conv_eq (moll n) (fun y => ‖GG y‖ ^ 2), integral_convolution _ hk hG2,
      integral_moll]
    simp
  have hc := continuous_gradient_of_contDiff (contDiff_mollify n hw.locallyIntegrable)
  have h3 : Integrable (fun x => ‖gradient (fun x => ∫ y, moll n (x - y) * ww y) x‖ ^ 2)
      volume := by
    refine h1.mono' (hc.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_gradient_mollify_sq_le n hw x
  exact ⟨h3, (integral_mono h3 h1 fun x => norm_gradient_mollify_sq_le n hw x).trans h2.le⟩

private lemma sphere_moll_radial (n : ℕ) (r : ℝ) {y z : E3} (h : ‖y‖ = ‖z‖) :
    ∫ om : S2, moll n (r • (om : E3) - y) ∂sphereMeasure =
      ∫ om : S2, moll n (r • (om : E3) - z) ∂sphereMeasure := by
  let U : E3 ≃ₗᵢ[ℝ] E3 := (Submodule.span ℝ {y - z})ᗮ.reflection
  have hU : U y = z := Submodule.reflection_sub h
  rw [← integral_sphereMap U (fun x => moll n (r • x - z))]
  refine integral_congr_ae (Eventually.of_forall fun om => ?_)
  refine moll_radial n ?_
  rw [← hU, ← map_smul, ← map_sub, U.norm_map]

private lemma mollify_zero_mean (n : ℕ) {ww : E3 → ℝ} {GG : E3 → E3} (hw : RadialTrial ww GG)
    {r : ℝ} (hr : 0 < r) :
    ∫ om : S2, (∫ y, moll n (r • (om : E3) - y) * ww y) ∂sphereMeasure = 0 := by
  have hprod : Integrable (Function.uncurry fun (om : S2) (y : E3) =>
      moll n (r • (om : E3) - y) * ww y) (sphereMeasure.prod volume) := by
    let B : Set E3 := Metric.closedBall 0 (r + 1)
    have hu : Integrable (B.indicator ww) volume :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
        (hw.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _))
    have hu2 : Integrable (fun p : S2 × E3 => B.indicator ww p.2) (sphereMeasure.prod volume) :=
      hu.comp_snd sphereMeasure
    have hkc : Continuous (fun p : S2 × E3 => moll n (r • (p.1 : E3) - p.2)) :=
      (contDiff_moll n).continuous.comp (by fun_prop : Continuous fun p : S2 × E3 =>
        r • (p.1 : E3) - p.2)
    have h1 : Integrable (fun p : S2 × E3 =>
        moll n (r • (p.1 : E3) - p.2) * B.indicator ww p.2) (sphereMeasure.prod volume) := by
      refine hu2.bdd_mul (c := (∫ y, rho y)⁻¹ * ((n : ℝ) + 1) ^ 3) hkc.aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (moll_nonneg _ _)]
      exact moll_le _ _
    refine h1.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]
    by_cases hp : p.2 ∈ B
    · rw [indicator_of_mem hp]
    · have hp' : r + 1 < ‖p.2‖ := by
        rw [mem_closedBall_zero_iff] at hp
        exact not_le.1 hp
      have hz : moll n (r • (p.1 : E3) - p.2) = 0 := by
        refine moll_eq_zero ?_
        have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have h3 := norm_sub_norm_le p.2 (r • (p.1 : E3))
        rw [norm_smul_sphere hr.le, norm_sub_rev] at h3
        linarith
      rw [hz, zero_mul, zero_mul]
  let K : E3 → ℝ := fun y => ∫ om : S2, moll n (r • (om : E3) - y) ∂sphereMeasure
  have hswap : ∫ om : S2, (∫ y, moll n (r • (om : E3) - y) * ww y) ∂sphereMeasure =
      ∫ y, K y * ww y := by
    rw [integral_integral_swap hprod]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact integral_mul_const _ _
  have hKint : Integrable (fun y => K y * ww y) volume := by
    refine hprod.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
    change ∫ om : S2, moll n (r • (om : E3) - y) * ww y ∂sphereMeasure = K y * ww y
    exact integral_mul_const _ _
  let om0 : S2 := ⟨basisVec 2, by rw [mem_sphere_zero_iff_norm, norm_basisVec]⟩
  rw [hswap, integral_polar_E3 hKint]
  rw [setIntegral_congr_ae (g := fun _ => (0 : ℝ)) measurableSet_Ioi, integral_zero]
  filter_upwards [hw.zero_mean] with s hs hs0
  have hK : ∀ om : S2, K (s • (om : E3)) = K (s • (om0 : E3)) := fun om =>
    sphere_moll_radial n r (by
      rw [norm_smul_sphere (mem_Ioi.1 hs0).le, norm_smul_sphere (mem_Ioi.1 hs0).le])
  simp_rw [hK]
  rw [integral_const_mul, hs hs0, mul_zero, mul_zero]

/-! ## Helpers for `radialTrial_smooth_bound` -/

private lemma radialTrial_smooth_bound_cc_nonneg {mm cc : ℝ} {SS : Set E3} (hm : 0 ≤ mm)
    (hsm : ∀ WW : E3 → ℝ, ContDiff ℝ ∞ WW → Integrable (fun xx => ‖∇ WW xx‖ ^ 2) →
      (∀ rr : ℝ, 0 < rr → ∫ om : S2, WW (rr • (om : E3)) ∂sphereMeasure = 0) →
      mm * ∫ xx in SS, WW xx ^ 2 ≤ cc * ∫ xx, ‖∇ WW xx‖ ^ 2) :
    0 ≤ cc := by
  let W : E3 → ℝ := fun x => x 2 * rho x
  let L : E3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2
  have hW : ContDiff ℝ ∞ W := L.contDiff.mul contDiff_rho
  have hWc : HasCompactSupport W := hasCompactSupport_rho.mul_left
  have hgc : Continuous (fun x => ‖∇ W x‖ ^ 2) := (continuous_gradient_of_contDiff hW).norm.pow 2
  have hgs : HasCompactSupport (fun x => ‖∇ W x‖ ^ 2) := by
    refine (hWc.fderiv ℝ).mono fun x hx hx0 => hx ?_
    simp [gradient, hx0]
  have hodd : ∀ rr : ℝ, 0 < rr → ∫ om : S2, W (rr • (om : E3)) ∂sphereMeasure = 0 := by
    intro rr _
    refine integral_sphere_odd (f := fun x => W (rr • x)) fun x => ?_
    simp [W, rho, smul_neg, norm_neg]
  have h0 : ∇ W 0 ≠ 0 := by
    intro h
    have h1 : ∇ W 0 2 = 1 := by
      have h2 : HasFDerivAt W ((0 : E3) 2 • fderiv ℝ rho 0 + rho 0 • L) 0 :=
        L.hasFDerivAt.mul (contDiff_rho.differentiable (by simp) 0).hasFDerivAt
      rw [gradient_apply, h2.fderiv, rho_zero]
      simp [L, basisVec]
    rw [h] at h1
    simp at h1
  have hpos : 0 < ∫ x, ‖∇ W x‖ ^ 2 :=
    hgc.integral_pos_of_hasCompactSupport_nonneg_nonzero hgs (fun x => sq_nonneg _) (x := 0)
      (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))
  have h := hsm W hW (hgc.integrable_of_hasCompactSupport hgs) hodd
  have h2 : 0 ≤ mm * ∫ xx in SS, W xx ^ 2 := mul_nonneg hm (integral_nonneg fun _ => sq_nonneg _)
  by_contra hcc
  nlinarith [not_le.1 hcc]

private lemma smooth_bound_scaled {W : E3 → ℝ} (hW : ContDiff ℝ ∞ W)
    (hi : Integrable (fun xx => ‖∇ W xx‖ ^ 2))
    (h0 : ∀ rr : ℝ, 0 < rr → ∫ om : S2, W (rr • (om : E3)) ∂sphereMeasure = 0)
    {R : ℝ} (hR : 0 < R) :
    ∫ x in shell 0 R, W x ^ 2 ≤ R ^ 2 / Real.pi ^ 2 * ∫ x, ‖∇ W x‖ ^ 2 := by
  have hV : ContDiff ℝ ∞ (fun x => W (R • x)) := hW.comp (contDiff_const_smul R)
  have hgr : ∀ x, ‖∇ (fun x => W (R • x)) x‖ ^ 2 = R ^ 2 * ‖∇ W (R • x)‖ ^ 2 := fun x => by
    rw [gradient_comp_smul hW, norm_smul, Real.norm_of_nonneg hR.le, mul_pow]
  have h1 := radial_smooth_bound_ball hV (by
      simp_rw [hgr]
      exact (hi.comp_smul hR.ne').const_mul _) (fun rr hrr => by
      simpa [smul_smul] using h0 (R * rr) (mul_pos hR hrr))
  have hsh : shell 0 1 = (fun x : E3 => R • x) ⁻¹' shell 0 R := by
    ext x
    simp only [shell, mem_preimage, mem_setOf_eq, norm_smul, Real.norm_of_nonneg hR.le, or_true,
      and_true]
    constructor <;> intro h <;> nlinarith
  simp_rw [hgr] at h1
  rw [hsh, setIntegral_comp_smul_E3 hR (measurableSet_shell 0 R) (fun y => W y ^ 2),
    integral_const_mul, integral_comp_smul_E3 hR (fun y => ‖∇ W y‖ ^ 2)] at h1
  have hc : 0 < R⁻¹ ^ 3 := by positivity
  have h2 : Real.pi ^ 2 * ∫ x in shell 0 R, W x ^ 2 ≤ R ^ 2 * ∫ x, ‖∇ W x‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hc
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- Mollification: a lower bound that holds for smooth trial functions holds for all trial functions. -/
theorem radialTrial_smooth_bound {mm cc : ℝ} {SS : Set E3} (hS : MeasurableSet SS)
    (hb : Bornology.IsBounded SS) (hm : 0 ≤ mm)
    (hsm : ∀ WW : E3 → ℝ, ContDiff ℝ ∞ WW → Integrable (fun xx => ‖∇ WW xx‖ ^ 2) →
      (∀ rr : ℝ, 0 < rr → ∫ om : S2, WW (rr • (om : E3)) ∂sphereMeasure = 0) →
      mm * ∫ xx in SS, WW xx ^ 2 ≤ cc * ∫ xx, ‖∇ WW xx‖ ^ 2)
    {ww : E3 → ℝ} {GG : E3 → E3} (hw : RadialTrial ww GG) :
    IntegrableOn (fun xx => ww xx ^ 2) SS ∧
      mm * ∫ xx in SS, ww xx ^ 2 ≤ cc * ∫ xx, ‖GG xx‖ ^ 2 := by
  have hcc : 0 ≤ cc := radialTrial_smooth_bound_cc_nonneg hm hsm
  let Wn : ℕ → E3 → ℝ := fun n x => ∫ y, moll n (x - y) * ww y
  have hWn_cd : ∀ n, ContDiff ℝ ∞ (Wn n) := fun n => contDiff_mollify n hw.locallyIntegrable
  have hWn_gi : ∀ n, Integrable (fun x => ‖∇ (Wn n) x‖ ^ 2) := fun n =>
    (integral_gradient_mollify_le n hw).1
  have hWn_gle : ∀ n, ∫ x, ‖∇ (Wn n) x‖ ^ 2 ≤ ∫ x, ‖GG x‖ ^ 2 := fun n =>
    (integral_gradient_mollify_le n hw).2
  have hWn_zm : ∀ n (r : ℝ), 0 < r → ∫ om : S2, Wn n (r • (om : E3)) ∂sphereMeasure = 0 :=
    fun n r hr => mollify_zero_mean n hw hr
  have hWn_ae : ∀ᵐ x, Tendsto (fun n => Wn n x) atTop (𝓝 (ww x)) :=
    moll_tendsto hw.locallyIntegrable
  obtain ⟨R, hR, hSR⟩ := hb.subset_ball_lt 0 0
  have hSQ : SS ⊆ shell 0 R := fun x hx => ⟨mem_ball_zero_iff.1 (hSR hx), Or.inr rfl⟩
  have hQc : shell 0 R ⊆ Metric.closedBall (0 : E3) R := fun x hx =>
    mem_closedBall_zero_iff.2 hx.1.le
  have hWn_intQ : ∀ n, IntegrableOn (fun x => Wn n x ^ 2) (shell 0 R) volume := fun n =>
    (((hWn_cd n).continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E3) R)).mono_set hQc
  have hWn_intS : ∀ n, IntegrableOn (fun x => Wn n x ^ 2) SS volume := fun n =>
    (hWn_intQ n).mono_set hSQ
  have hG_nn : 0 ≤ ∫ x, ‖GG x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hWn_bddS : ∀ n, ∫ x in SS, Wn n x ^ 2 ≤ R ^ 2 / Real.pi ^ 2 * ∫ x, ‖GG x‖ ^ 2 := fun n =>
    calc ∫ x in SS, Wn n x ^ 2
        ≤ ∫ x in shell 0 R, Wn n x ^ 2 :=
          setIntegral_mono_set (hWn_intQ n) (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall hSQ)
      _ ≤ R ^ 2 / Real.pi ^ 2 * ∫ x, ‖∇ (Wn n) x‖ ^ 2 :=
          smooth_bound_scaled (hWn_cd n) (hWn_gi n) (hWn_zm n) hR
      _ ≤ _ := mul_le_mul_of_nonneg_left (hWn_gle n) (by positivity)
  have hFatou : ∀ C : ℝ, (∀ n, ∫ x in SS, Wn n x ^ 2 ≤ C) →
      ∫⁻ x in SS, ENNReal.ofReal (ww x ^ 2) ≤ ENNReal.ofReal C := by
    intro C hC
    have hlim_ae : ∀ᵐ x ∂(volume.restrict SS),
        ENNReal.ofReal (ww x ^ 2) = liminf (fun n => ENNReal.ofReal (Wn n x ^ 2)) atTop := by
      filter_upwards [ae_restrict_of_ae hWn_ae] with x hx
      have ht : Tendsto (fun n => ENNReal.ofReal (Wn n x ^ 2)) atTop
          (𝓝 (ENNReal.ofReal (ww x ^ 2))) :=
        (ENNReal.continuous_ofReal.tendsto (ww x ^ 2)).comp (hx.pow 2)
      exact ht.liminf_eq.symm
    calc ∫⁻ x in SS, ENNReal.ofReal (ww x ^ 2)
        = ∫⁻ x in SS, liminf (fun n => ENNReal.ofReal (Wn n x ^ 2)) atTop :=
          lintegral_congr_ae hlim_ae
      _ ≤ liminf (fun n => ∫⁻ x in SS, ENNReal.ofReal (Wn n x ^ 2)) atTop :=
          lintegral_liminf_le fun n =>
            ENNReal.measurable_ofReal.comp ((hWn_cd n).continuous.pow 2).measurable
      _ = liminf (fun n => ENNReal.ofReal (∫ x in SS, Wn n x ^ 2)) atTop := by
          congr 1; ext n
          exact (ofReal_integral_eq_lintegral_ofReal (hWn_intS n)
            (Eventually.of_forall fun _ => sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal C := Filter.liminf_le_of_frequently_le
          (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (hC n)).frequently
  have hw2_int : IntegrableOn (fun x => ww x ^ 2) SS volume := by
    refine ⟨(hw.locallyIntegrable.aestronglyMeasurable.pow 2).restrict, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact (hFatou _ hWn_bddS).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hw2_int, ?_⟩
  rcases hm.eq_or_lt with rfl | hm_pos
  · simp only [zero_mul]
    exact mul_nonneg hcc hG_nn
  · have h1 := hFatou ((cc * ∫ x, ‖GG x‖ ^ 2) / mm) fun n => by
      rw [le_div_iff₀ hm_pos, mul_comm]
      exact (hsm (Wn n) (hWn_cd n) (hWn_gi n) (hWn_zm n)).trans
        (mul_le_mul_of_nonneg_left (hWn_gle n) hcc)
    rw [← ofReal_integral_eq_lintegral_ofReal hw2_int
      (Eventually.of_forall fun _ => sq_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg hcc hG_nn) hm_pos.le),
      le_div_iff₀ hm_pos] at h1
    linarith

/-! ## Helpers for `exists_radialTrial_ball` -/

private def ballQ (r : ℝ) : ℝ :=
  if r ≤ 1 then
    Real.sin (Real.pi * r) / (Real.pi ^ 2 * r ^ 2) - Real.cos (Real.pi * r) / (Real.pi * r)
  else (Real.pi * r ^ 2)⁻¹

private def ballQ' (r : ℝ) : ℝ :=
  if r ≤ 1 then
    2 * Real.cos (Real.pi * r) / (Real.pi * r ^ 2) +
      (r⁻¹ - 2 / (Real.pi ^ 2 * r ^ 3)) * Real.sin (Real.pi * r)
  else -2 / (Real.pi * r ^ 3)

private def ballP (r : ℝ) : ℝ := ballQ r / r

private def ballP' (r : ℝ) : ℝ := (r * ballQ' r - ballQ r) / r ^ 2

private lemma ballQ_eq_integral {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ballQ r = ∫ t in (0 : ℝ)..1, t * Real.sin (Real.pi * r * t) := by
  let F : ℝ → ℝ := fun t =>
    Real.sin (Real.pi * r * t) / (Real.pi ^ 2 * r ^ 2) -
      t * Real.cos (Real.pi * r * t) / (Real.pi * r)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (t * Real.sin (Real.pi * r * t)) t := by
    intro t _
    have harg : HasDerivAt (fun s => Real.pi * r * s) (Real.pi * r) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi * r)
    have h1 : HasDerivAt (fun s => Real.sin (Real.pi * r * s) / (Real.pi ^ 2 * r ^ 2))
        (Real.cos (Real.pi * r * t) * (Real.pi * r) / (Real.pi ^ 2 * r ^ 2)) t :=
      (harg.sin).div_const (Real.pi ^ 2 * r ^ 2)
    have h2 : HasDerivAt (fun s => s * Real.cos (Real.pi * r * s) / (Real.pi * r))
        ((1 * Real.cos (Real.pi * r * t) +
          t * (-Real.sin (Real.pi * r * t) * (Real.pi * r))) / (Real.pi * r)) t :=
      ((hasDerivAt_id t).mul harg.cos).div_const (Real.pi * r)
    convert h1.sub h2 using 1
    field_simp [Real.pi_ne_zero, hr.ne']
    ring
  have hint : IntervalIntegrable (fun t => t * Real.sin (Real.pi * r * t)) volume 0 1 :=
    (continuous_id.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hderiv t (by
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht)) hint
  rw [hftc]
  simp only [F, ballQ, if_pos hr1, mul_one, mul_zero, Real.sin_zero, zero_div, zero_mul, sub_zero,
    one_mul]

private lemma abs_ballQ_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    |ballQ r| ≤ Real.pi / 3 * r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [ballQ_eq_integral hr hr1]
  calc |∫ t in (0 : ℝ)..1, t * Real.sin (Real.pi * r * t)|
      ≤ ∫ t in (0 : ℝ)..1, |t * Real.sin (Real.pi * r * t)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ t in (0 : ℝ)..1, Real.pi * r * t ^ 2 := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · exact (continuous_id.mul (Real.continuous_sin.comp
            (continuous_const.mul continuous_id))).abs.intervalIntegrable 0 1
        · exact (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
        · intro t ht
          rw [abs_mul, abs_of_nonneg ht.1]
          have hsin : |Real.sin (Real.pi * r * t)| ≤ Real.pi * r * t := by
            calc |Real.sin (Real.pi * r * t)|
                ≤ |Real.pi * r * t| := Real.abs_sin_le_abs
              _ = Real.pi * r * t := abs_of_nonneg (mul_nonneg (by positivity) ht.1)
          nlinarith [ht.1]
    _ = Real.pi / 3 * r := by
        rw [intervalIntegral.integral_const_mul]
        have hsq : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by
          rw [integral_pow]; norm_num
        rw [hsq]; ring

private lemma ballQ'_eq_integral {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ballQ' r = ∫ t in (0 : ℝ)..1, Real.pi * t ^ 2 * Real.cos (Real.pi * r * t) := by
  let G : ℝ → ℝ := fun t =>
    (t ^ 2 / r - 2 / (Real.pi ^ 2 * r ^ 3)) * Real.sin (Real.pi * r * t) +
      2 * t / (Real.pi * r ^ 2) * Real.cos (Real.pi * r * t)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (Real.pi * t ^ 2 * Real.cos (Real.pi * r * t)) t := by
    intro t _
    have harg : HasDerivAt (fun s => Real.pi * r * s) (Real.pi * r) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi * r)
    have h1a : HasDerivAt (fun s => s ^ 2 / r - 2 / (Real.pi ^ 2 * r ^ 3)) (2 * t / r) t := by
      simpa using (((hasDerivAt_pow 2 t).div_const r).sub_const (2 / (Real.pi ^ 2 * r ^ 3)))
    have h1 := h1a.mul harg.sin
    have h2a : HasDerivAt (fun s => 2 * s / (Real.pi * r ^ 2)) (2 / (Real.pi * r ^ 2)) t := by
      simpa using (((hasDerivAt_id t).const_mul 2).div_const (Real.pi * r ^ 2))
    have h2 := h2a.mul harg.cos
    convert h1.add h2 using 1
    field_simp [Real.pi_ne_zero, hr.ne']
    ring
  have hint : IntervalIntegrable (fun t => Real.pi * t ^ 2 * Real.cos (Real.pi * r * t)) volume 0 1 :=
    ((continuous_const.mul (continuous_id.pow 2)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hderiv t (by
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht)) hint
  rw [hftc]
  simp only [G, ballQ', if_pos hr1, mul_one, mul_zero, Real.sin_zero, one_pow, zero_div, zero_mul,
    add_zero, sub_zero, one_div]
  ring

private lemma abs_ballQ'_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    |ballQ' r| ≤ Real.pi / 3 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [ballQ'_eq_integral hr hr1]
  calc |∫ t in (0 : ℝ)..1, Real.pi * t ^ 2 * Real.cos (Real.pi * r * t)|
      ≤ ∫ t in (0 : ℝ)..1, |Real.pi * t ^ 2 * Real.cos (Real.pi * r * t)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ t in (0 : ℝ)..1, Real.pi * t ^ 2 := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · exact ((continuous_const.mul (continuous_id.pow 2)).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))).abs.intervalIntegrable 0 1
        · exact (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
        · intro t ht
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    _ = Real.pi / 3 := by
        rw [intervalIntegral.integral_const_mul]
        have hsq : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by
          rw [integral_pow]; norm_num
        rw [hsq]; ring

private lemma continuousAt_if_le {f₁ f₂ : ℝ → ℝ} {c : ℝ}
    (h₁ : ContinuousAt f₁ c) (h₂ : ContinuousAt f₂ c) (heq : f₁ c = f₂ c) :
    ContinuousAt (fun r => if r ≤ c then f₁ r else f₂ r) c := by
  rw [Metric.continuousAt_iff] at h₁ h₂ ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, H₁⟩ := h₁ ε hε
  obtain ⟨δ₂, hδ₂, H₂⟩ := h₂ ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr => ?_⟩
  simp only [le_refl, ↓reduceIte]
  split_ifs with hrc
  · exact H₁ (lt_of_lt_of_le hr (min_le_left _ _))
  · rw [heq]; exact H₂ (lt_of_lt_of_le hr (min_le_right _ _))

private lemma continuousOn_ballQ : ContinuousOn ballQ (Ioi 0) := by
  let f₁ : ℝ → ℝ := fun r =>
    Real.sin (Real.pi * r) / (Real.pi ^ 2 * r ^ 2) - Real.cos (Real.pi * r) / (Real.pi * r)
  let f₂ : ℝ → ℝ := fun r => (Real.pi * r ^ 2)⁻¹
  have hf₁ : ∀ r > 0, ContinuousAt f₁ r := fun r hr => by
    have h1 : ContinuousAt (fun s => Real.sin (Real.pi * s) / (Real.pi ^ 2 * s ^ 2)) r :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.div
        ((continuous_const.mul (continuous_id.pow 2)).continuousAt)
        (mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (pow_ne_zero 2 hr.ne'))
    have h2 : ContinuousAt (fun s => Real.cos (Real.pi * s) / (Real.pi * s)) r :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.div
        ((continuous_const.mul continuous_id).continuousAt)
        (mul_ne_zero Real.pi_ne_zero hr.ne')
    exact h1.sub h2
  have hf₂ : ∀ r > 0, ContinuousAt f₂ r := fun r hr =>
    ((continuous_const.mul (continuous_id.pow 2)).continuousAt).inv₀
      (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hr.ne'))
  intro r hr
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · exact ((hf₁ r hr).congr (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s hs => by
      simp [ballQ, f₁, le_of_lt hs])).continuousWithinAt
  · have heq : f₁ 1 = f₂ 1 := by
      simp only [f₁, f₂, mul_one, Real.sin_pi, Real.cos_pi]
      ring
    exact (continuousAt_if_le (hf₁ 1 zero_lt_one) (hf₂ 1 zero_lt_one) heq).continuousWithinAt
  · exact ((hf₂ r hr).congr (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s hs => by
      simp [ballQ, f₂, not_le.mpr hs])).continuousWithinAt

private lemma hasDerivAt_ballQ {r : ℝ} (hr : 0 < r) (hne : r ≠ 1) :
    HasDerivAt ballQ (ballQ' r) r := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let f₁ : ℝ → ℝ := fun s =>
      Real.sin (Real.pi * s) / (Real.pi ^ 2 * s ^ 2) - Real.cos (Real.pi * s) / (Real.pi * s)
    have harg : HasDerivAt (fun s => Real.pi * s) Real.pi r := by
      simpa using (hasDerivAt_id r).const_mul Real.pi
    have h1 : HasDerivAt (fun s => Real.sin (Real.pi * s) / (Real.pi ^ 2 * s ^ 2))
        ((Real.cos (Real.pi * r) * Real.pi * (Real.pi ^ 2 * r ^ 2) -
          Real.sin (Real.pi * r) * (Real.pi ^ 2 * (2 * r))) / (Real.pi ^ 2 * r ^ 2) ^ 2) r := by
      have hd : HasDerivAt (fun s => Real.pi ^ 2 * s ^ 2) (Real.pi ^ 2 * (2 * r)) r := by
        simpa using (hasDerivAt_pow 2 r).const_mul (Real.pi ^ 2)
      exact harg.sin.div hd (mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (pow_ne_zero 2 hr.ne'))
    have h2 : HasDerivAt (fun s => Real.cos (Real.pi * s) / (Real.pi * s))
        ((-Real.sin (Real.pi * r) * Real.pi * (Real.pi * r) -
          Real.cos (Real.pi * r) * Real.pi) / (Real.pi * r) ^ 2) r :=
      harg.cos.div harg (mul_ne_zero Real.pi_ne_zero hr.ne')
    have hf₁ : HasDerivAt f₁ (ballQ' r) r := by
      convert h1.sub h2 using 1
      simp only [ballQ', if_pos hlt.le]
      field_simp [Real.pi_ne_zero, hr.ne']
      ring
    exact hf₁.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s hs => by
      simp [ballQ, f₁, le_of_lt hs])
  · let f₂ : ℝ → ℝ := fun s => (Real.pi * s ^ 2)⁻¹
    have hd : HasDerivAt (fun s => Real.pi * s ^ 2) (Real.pi * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul Real.pi
    have hf₂ : HasDerivAt f₂ (ballQ' r) r := by
      convert hd.inv (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hr.ne')) using 1
      simp only [ballQ', if_neg (not_le.mpr hgt)]
      field_simp
    exact hf₂.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s hs => by
      simp [ballQ, f₂, not_le.mpr hs])

private lemma ball_ode_antideriv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun s => s ^ 2 * ballQ s * ballQ' s)
      (2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2 - Real.pi ^ 2 * r ^ 2 * ballQ r ^ 2) r := by
  let h₁ : ℝ → ℝ := fun s =>
    2 * Real.cos (Real.pi * s) / Real.pi +
      (s - 2 / (Real.pi ^ 2 * s)) * Real.sin (Real.pi * s)
  have heq : ∀ᶠ s in 𝓝 r, s ^ 2 * ballQ s * ballQ' s = ballQ s * h₁ s := by
    filter_upwards [(isOpen_Ioo.mem_nhds ⟨hr0, hr1⟩)] with s hs
    have hs0 : s ≠ 0 := hs.1.ne'
    simp only [ballQ', if_pos hs.2.le, h₁]
    field_simp
  have harg : HasDerivAt (fun s => Real.pi * s) Real.pi r := by
    simpa using (hasDerivAt_id r).const_mul Real.pi
  have hh₁a : HasDerivAt (fun s => 2 * Real.cos (Real.pi * s) / Real.pi)
      (2 * (-Real.sin (Real.pi * r) * Real.pi) / Real.pi) r :=
    ((harg.cos).const_mul 2).div_const Real.pi
  have hh₁b1 : HasDerivAt (fun s => s - 2 / (Real.pi ^ 2 * s))
      (1 - (-2 * Real.pi ^ 2 / (Real.pi ^ 2 * r) ^ 2)) r := by
    have hd : HasDerivAt (fun s => Real.pi ^ 2 * s) (Real.pi ^ 2) r := by
      simpa using (hasDerivAt_id r).const_mul (Real.pi ^ 2)
    have hinv : HasDerivAt (fun s => 2 / (Real.pi ^ 2 * s))
        ((0 * (Real.pi ^ 2 * r) - 2 * Real.pi ^ 2) / (Real.pi ^ 2 * r) ^ 2) r :=
      (hasDerivAt_const r (2 : ℝ)).fun_div hd (mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) hr0.ne')
    exact ((hasDerivAt_id' r).fun_sub hinv).congr_deriv (by ring)
  have hh₁ : HasDerivAt h₁ (2 * ballQ r - Real.pi ^ 2 * r ^ 2 * ballQ r) r := by
    convert hh₁a.add (hh₁b1.mul harg.sin) using 1
    simp only [ballQ, if_pos hr1.le]
    field_simp [Real.pi_ne_zero, hr0.ne']
    ring
  have hQ := hasDerivAt_ballQ hr0 (ne_of_lt hr1)
  have hprod := hQ.mul hh₁
  have hr2q' : h₁ r = r ^ 2 * ballQ' r := by
    simp only [h₁, ballQ', if_pos hr1.le]
    field_simp
  have hprod' : HasDerivAt (fun s => ballQ s * h₁ s)
      (2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2 - Real.pi ^ 2 * r ^ 2 * ballQ r ^ 2) r := by
    convert hprod using 1
    rw [hr2q']; ring
  exact hprod'.congr_of_eventuallyEq heq

private lemma ball_integral_Ioc_sub :
    ∫ r in Ioc (0 : ℝ) 1,
      (2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2 - Real.pi ^ 2 * r ^ 2 * ballQ r ^ 2) =
      -2 / Real.pi ^ 2 := by
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  let F : ℝ → ℝ := fun r => r ^ 2 * ballQ r * ballQ' r
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hpi : 0 < Real.pi := Real.pi_pos
      refine ⟨min 1 (ε / (Real.pi / 3) ^ 2), lt_min zero_lt_one (by positivity), fun s hs hsd => ?_⟩
      simp only [F, zero_pow (by norm_num : 2 ≠ 0), zero_mul, dist_zero_right, Real.norm_eq_abs] at hsd ⊢
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simpa using hε
      · have hs1 : s ≤ 1 := hs.2
        have h1 := abs_ballQ_le hs0 hs1
        have h2 := abs_ballQ'_le hs0 hs1
        have hs_lt : s < ε / (Real.pi / 3) ^ 2 := by
          have := lt_of_lt_of_le hsd (min_le_right _ _)
          rwa [abs_of_pos hs0] at this
        have habs : |s ^ 2 * ballQ s * ballQ' s| ≤ (Real.pi / 3) ^ 2 * s := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
          have hs2 : s ^ 2 ≤ 1 := by nlinarith
          calc s ^ 2 * |ballQ s| * |ballQ' s| ≤ 1 * (Real.pi / 3 * s) * (Real.pi / 3) := by gcongr
            _ = (Real.pi / 3) ^ 2 * s := by ring
        have hlt : (Real.pi / 3) ^ 2 * s < ε := by
          have hpos : 0 < (Real.pi / 3) ^ 2 := by positivity
          exact (lt_div_iff₀' hpos).mp hs_lt
        exact lt_of_le_of_lt habs hlt
    · have hsub : Ioc (0 : ℝ) 1 ∈ 𝓝[Icc (0 : ℝ) 1] r :=
        mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hr0, fun s hs => ⟨hs.1, hs.2.2⟩⟩
      let g : ℝ → ℝ := fun s => s ^ 2 *
        (Real.sin (Real.pi * s) / (Real.pi ^ 2 * s ^ 2) - Real.cos (Real.pi * s) / (Real.pi * s)) *
        (2 * Real.cos (Real.pi * s) / (Real.pi * s ^ 2) +
          (s⁻¹ - 2 / (Real.pi ^ 2 * s ^ 3)) * Real.sin (Real.pi * s))
      have hg : ContinuousAt g r := by
        have hs1 : ContinuousAt (fun s => Real.sin (Real.pi * s)) r :=
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
        have hc1 : ContinuousAt (fun s => Real.cos (Real.pi * s)) r :=
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt
        exact (((continuous_id.pow 2).continuousAt.mul
          ((hs1.div ((continuous_const.mul (continuous_id.pow 2)).continuousAt)
              (mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (pow_ne_zero 2 hr0.ne'))).sub
           (hc1.div ((continuous_const.mul continuous_id).continuousAt)
              (mul_ne_zero Real.pi_ne_zero hr0.ne')))).mul
          (((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousAt.div
              ((continuous_const.mul (continuous_id.pow 2)).continuousAt)
              (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hr0.ne'))).add
           ((((continuousAt_id.inv₀ hr0.ne').sub
              (continuousAt_const.div ((continuous_const.mul (continuous_id.pow 3)).continuousAt)
                (mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (pow_ne_zero 3 hr0.ne')))).mul hs1))))
      exact hg.continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem hsub fun s hs => by simp [F, g, ballQ, ballQ', hs.2])
        (by simp [F, g, ballQ, ballQ', hr.2])
  have hint_Ioc : IntegrableOn
      (fun r => 2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2 - Real.pi ^ 2 * r ^ 2 * ballQ r ^ 2)
      (Ioc 0 1) volume := by
    have hmQ : Measurable ballQ :=
      Measurable.ite measurableSet_Iic
        (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.div
          (measurable_const.mul (measurable_id.pow_const 2))).sub
         ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable.div
          (measurable_const.mul measurable_id)))
        ((measurable_const.mul (measurable_id.pow_const 2)).inv)
    have hmQ' : Measurable ballQ' :=
      Measurable.ite measurableSet_Iic
        ((((measurable_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable).div
            (measurable_const.mul (measurable_id.pow_const 2)))).add
          ((measurable_id.inv.sub
            (measurable_const.div (measurable_const.mul (measurable_id.pow_const 3)))).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable))
        (measurable_const.div (measurable_const.mul (measurable_id.pow_const 3)))
    have hmeas : AEStronglyMeasurable
        (fun r => 2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2 - Real.pi ^ 2 * r ^ 2 * ballQ r ^ 2)
        (volume.restrict (Ioc 0 1)) :=
      ((((measurable_const.mul (hmQ.pow_const 2)).add
        ((measurable_id.pow_const 2).mul (hmQ'.pow_const 2))).sub
        ((measurable_const.mul (measurable_id.pow_const 2)).mul (hmQ.pow_const 2))).aestronglyMeasurable).restrict
    refine Integrable.mono'
      (integrable_const ((3 + Real.pi ^ 2) * (Real.pi / 3) ^ 2)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs]
    have hQ := abs_ballQ_le hr.1 hr.2
    have hQ' := abs_ballQ'_le hr.1 hr.2
    have hQ_sq : ballQ r ^ 2 ≤ (Real.pi / 3) ^ 2 := by
      have : |ballQ r| ≤ Real.pi / 3 := hQ.trans (by nlinarith [Real.pi_pos, hr.2])
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hQ'_sq : ballQ' r ^ 2 ≤ (Real.pi / 3) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hQ' 2
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    have h1 : 0 ≤ 2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2 := by positivity
    have h2 : 0 ≤ Real.pi ^ 2 * r ^ 2 * ballQ r ^ 2 := by positivity
    have h3 : 2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2 ≤ 3 * (Real.pi / 3) ^ 2 := by
      nlinarith [sq_nonneg (ballQ' r)]
    have h4 : Real.pi ^ 2 * r ^ 2 * ballQ r ^ 2 ≤ Real.pi ^ 2 * (Real.pi / 3) ^ 2 := by
      have : r ^ 2 * ballQ r ^ 2 ≤ (Real.pi / 3) ^ 2 := by nlinarith [sq_nonneg (ballQ r)]
      nlinarith [sq_nonneg Real.pi]
    rw [abs_le]
    constructor <;> linarith
  have hint_ii : IntervalIntegrable
      (fun r => 2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2 - Real.pi ^ 2 * r ^ 2 * ballQ r ^ 2)
      volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hint_Ioc
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hF_cont (fun r hr => ball_ode_antideriv hr.1 hr.2) hint_ii]
  simp only [F, ballQ, ballQ', le_refl, ↓reduceIte, mul_one, one_pow, inv_one, Real.sin_pi,
    Real.cos_pi, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero, zero_div]
  field_simp [Real.pi_ne_zero]
  ring

private lemma ball_integral_Ioi_one :
    IntegrableOn (fun r : ℝ => 2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2) (Ioi 1) volume ∧
      ∫ r in Ioi (1 : ℝ), (2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2) = 2 / Real.pi ^ 2 := by
  have heq : EqOn (fun r : ℝ => (6 / Real.pi ^ 2) * r ^ (-4 : ℝ))
      (fun r : ℝ => 2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2) (Ioi 1) := by
    intro r hr
    have hr0 : 0 < r := zero_lt_one.trans hr
    simp only [ballQ, ballQ', if_neg (not_le.mpr hr)]
    have hrpow : r ^ (-4 : ℝ) = (r ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast]
    rw [hrpow]
    field_simp [Real.pi_ne_zero, hr0.ne']
    ring
  have hrpow_int : IntegrableOn (fun r : ℝ => (6 / Real.pi ^ 2) * r ^ (-4 : ℝ)) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) zero_lt_one).const_mul _
  refine ⟨hrpow_int.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) zero_lt_one]
  norm_num
  ring

/-- The first eigenfunction of the ball: a trial function with quotient `π²`. -/
theorem exists_radialTrial_ball : ∃ ww GG, RadialTrial ww GG ∧
    IntegrableOn (fun xx => ww xx ^ 2) (shell 0 1) ∧ 0 < ∫ xx in shell 0 1, ww xx ^ 2 ∧
    ∫ xx, ‖GG xx‖ ^ 2 = Real.pi ^ 2 * ∫ xx in shell 0 1, ww xx ^ 2 := by
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  let ww : E3 → ℝ := fun x => x 2 * ballP ‖x‖
  let GG : E3 → E3 := fun x => if x = 0 then 0 else
    ballP ‖x‖ • basisVec 2 + (x 2 * ballP' ‖x‖ / ‖x‖) • x
  have hmQ : Measurable ballQ :=
    Measurable.ite measurableSet_Iic
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.div
        (measurable_const.mul (measurable_id.pow_const 2))).sub
       ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable.div
        (measurable_const.mul measurable_id)))
      ((measurable_const.mul (measurable_id.pow_const 2)).inv)
  have hmQ' : Measurable ballQ' :=
    Measurable.ite measurableSet_Iic
      ((((measurable_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable).div
          (measurable_const.mul (measurable_id.pow_const 2)))).add
        ((measurable_id.inv.sub
          (measurable_const.div (measurable_const.mul (measurable_id.pow_const 3)))).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable))
      (measurable_const.div (measurable_const.mul (measurable_id.pow_const 3)))
  have hmP : Measurable ballP := hmQ.div measurable_id
  have hmP' : Measurable ballP' :=
    ((measurable_id.mul hmQ').sub hmQ).div (measurable_id.pow_const 2)
  have hmG : Measurable GG :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (((hmP.comp measurable_norm).smul measurable_const).add
        ((((((continuous_coord 2).measurable.mul
          (hmP'.comp measurable_norm)).div measurable_norm)).smul measurable_id)))
  have hQ_int_Ioc : IntegrableOn (fun r : ℝ => r ^ 2 * ballQ r ^ 2) (Ioc 0 1) volume := by
    refine Integrable.mono' (integrable_const ((Real.pi / 3) ^ 2))
      (((measurable_id.pow_const 2).mul (hmQ.pow_const 2)).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hQ := abs_ballQ_le hr.1 hr.2
    have hQ_sq : ballQ r ^ 2 ≤ (Real.pi / 3) ^ 2 := by
      have : |ballQ r| ≤ Real.pi / 3 := hQ.trans (by nlinarith [Real.pi_pos, hr.2])
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    nlinarith [sq_nonneg (ballQ r)]
  have hE_int_Ioc : IntegrableOn (fun r : ℝ => 2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2)
      (Ioc 0 1) volume := by
    refine Integrable.mono' (integrable_const (3 * (Real.pi / 3) ^ 2))
      ((((measurable_const.mul (hmQ.pow_const 2)).add
        ((measurable_id.pow_const 2).mul (hmQ'.pow_const 2))).aestronglyMeasurable).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hQ := abs_ballQ_le hr.1 hr.2
    have hQ' := abs_ballQ'_le hr.1 hr.2
    have hQ_sq : ballQ r ^ 2 ≤ (Real.pi / 3) ^ 2 := by
      have : |ballQ r| ≤ Real.pi / 3 := hQ.trans (by nlinarith [Real.pi_pos, hr.2])
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hQ'_sq : ballQ' r ^ 2 ≤ (Real.pi / 3) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hQ' 2
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    nlinarith [sq_nonneg (ballQ' r)]
  have hIoi_eq : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext r; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
    · intro h; by_cases h1 : r ≤ 1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr (not_le.mp h1)]
    · rintro (⟨h, _⟩ | h) <;> linarith
  have hE_int_Ioi : IntegrableOn (fun r : ℝ => 2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2)
      (Ioi 0) volume := by
    rw [hIoi_eq]
    exact hE_int_Ioc.union ball_integral_Ioi_one.1
  have hG_sq_int : Integrable (fun x : E3 => ‖GG x‖ ^ 2) volume := by
    refine integrable_of_radial_bound (hmG.norm.pow_const 2).aestronglyMeasurable hE_int_Ioi ?_
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := radial_x2_grad_bound ballP ballP' hx
    have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hrp : ‖x‖ * ballP ‖x‖ = ballQ ‖x‖ := by simp [ballP, mul_div_cancel₀ _ hne]
    have hrp' : ballP ‖x‖ + ‖x‖ * ballP' ‖x‖ = ballQ' ‖x‖ := by
      simp only [ballP, ballP']; field_simp [hne]; ring
    rwa [hrp, hrp'] at h1
  have hG_mem : MemLp GG 2 volume :=
    (memLp_two_iff_integrable_sq_norm hmG.aestronglyMeasurable).mpr hG_sq_int
  have hw_cont : Continuous ww := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hpi : 0 < Real.pi := Real.pi_pos
      refine ⟨min 1 (ε / (Real.pi / 3)), lt_min zero_lt_one (by positivity), fun y hy => ?_⟩
      simp only [ww, dist_zero_right, Real.norm_eq_abs, PiLp.zero_apply, zero_mul] at hy ⊢
      by_cases hy0 : y = 0
      · subst hy0; simpa using hε
      · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hy1 : ‖y‖ ≤ 1 := (lt_of_lt_of_le hy (min_le_left _ _)).le
        have hlt : ‖y‖ < ε / (Real.pi / 3) := lt_of_lt_of_le hy (min_le_right _ _)
        have hP : |ballP ‖y‖| ≤ Real.pi / 3 := by
          simp only [ballP, abs_div, abs_of_pos hyn]
          exact (div_le_iff₀ hyn).mpr (abs_ballQ_le hyn hy1)
        calc |y 2 * ballP ‖y‖| = |y 2| * |ballP ‖y‖| := abs_mul _ _
          _ ≤ ‖y‖ * (Real.pi / 3) :=
              mul_le_mul (abs_coord_le_norm y 2) hP (abs_nonneg _) (norm_nonneg y)
          _ < ε := by rwa [lt_div_iff₀ (by positivity)] at hlt
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hP_cont : ContinuousAt ballP ‖x‖ :=
        ((continuousOn_ballQ.continuousAt (isOpen_Ioi.mem_nhds hxn)).div
          continuousAt_id hxn.ne')
      exact (continuous_coord 2).continuousAt.mul
        (hP_cont.comp continuous_norm.continuousAt)
  have hP_cont : ContinuousOn ballP (Ioi 0) :=
    continuousOn_ballQ.div continuousOn_id (fun r hr => ne_of_gt hr)
  have hP_deriv : ∀ r > 0, r ∉ (({1} : Finset ℝ) : Set ℝ) → HasDerivAt ballP (ballP' r) r := by
    intro r hr hne
    have hne1 : r ≠ 1 := by simpa using hne
    have h := (hasDerivAt_ballQ hr hne1).fun_div (hasDerivAt_id' r) hr.ne'
    have he : (ballQ' r * r - ballQ r * 1) / r ^ 2 = ballP' r := by unfold ballP'; ring
    rw [he] at h
    exact h
  have hpi := Real.pi_gt_three
  have hP_bdd : ∀ r > 0, |ballP r| ≤ 2 * Real.pi := by
    intro r hr
    rw [ballP, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    by_cases h1 : r ≤ 1
    · exact (abs_ballQ_le hr h1).trans (by nlinarith)
    · have h2 : 1 < r := not_le.1 h1
      rw [ballQ, if_neg h1, abs_of_pos (by positivity)]
      have h3 : (Real.pi * r ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      nlinarith
  have hP'_bdd : ∀ r > 0, r * |ballP' r| ≤ 2 * Real.pi := by
    intro r hr
    have h0 : r * |ballP' r| = |ballQ' r - ballP r| := by
      rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr]
      congr 1
      simp only [ballP, ballP']
      field_simp
    rw [h0]
    have hq' : |ballQ' r| ≤ 1 / 3 * Real.pi := by
      by_cases h1 : r ≤ 1
      · exact (abs_ballQ'_le hr h1).trans (by linarith)
      · have h2 : 1 < r := not_le.1 h1
        rw [ballQ', if_neg h1, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
        have h3 : 1 ≤ r ^ 3 := one_le_pow₀ h2.le
        nlinarith [mul_pos Real.pi_pos Real.pi_pos]
    have hp : |ballP r| ≤ 1 / 3 * Real.pi := by
      rw [ballP, abs_div, abs_of_pos hr, div_le_iff₀ hr]
      by_cases h1 : r ≤ 1
      · exact (abs_ballQ_le hr h1).trans (by linarith)
      · have h2 : 1 < r := not_le.1 h1
        rw [ballQ, if_neg h1, abs_of_pos (by positivity)]
        have h3 : (Real.pi * r ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        nlinarith
    calc |ballQ' r - ballP r| ≤ |ballQ' r| + |ballP r| := abs_sub _ _
      _ ≤ 2 * Real.pi := by linarith
  have hw_trial : RadialTrial ww GG :=
    { locallyIntegrable := hw_cont.locallyIntegrable
      gradient_mem := hG_mem
      weak_gradient := weak_gradient_radial_x2 {1} hP_cont hP_deriv hmP' hP_bdd hP'_bdd
      zero_mean := Eventually.of_forall fun r hr => by
        refine integral_sphere_odd (f := fun x => ww (r • x)) fun x => ?_
        simp [ww, smul_neg, norm_neg] }
  have hw2_int : IntegrableOn (fun x => ww x ^ 2) (shell 0 1) volume :=
    ((hw_cont.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E3) 1)).mono_set fun x hx =>
      mem_closedBall_zero_iff.mpr hx.1.le
  let c2 : ℝ := ∫ om : S2, (om : E3) 2 ^ 2 ∂sphereMeasure
  have hw2_eq : ∫ x in shell 0 1, ww x ^ 2 = (∫ r in Ioc (0 : ℝ) 1, r ^ 2 * ballQ r ^ 2) * c2 := by
    rw [setIntegral_polar_shell_E3 le_rfl zero_lt_one hw2_int]
    have hcongr : EqOn
        (fun r => r ^ 2 * ∫ om : S2, ww (r • (om : E3)) ^ 2 ∂sphereMeasure)
        (fun r => (r ^ 2 * ballQ r ^ 2) * c2) (Ioc 0 1) := by
      intro r hr
      have hsph : ∀ om : S2, ww (r • (om : E3)) ^ 2 = ballQ r ^ 2 * (om : E3) 2 ^ 2 := by
        intro om
        have hnorm : ‖r • (om : E3)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.1.le, norm_eq_of_mem_sphere om, mul_one]
        simp only [ww, hnorm, PiLp.smul_apply, smul_eq_mul, ballP]
        field_simp [hr.1.ne']
      simp_rw [hsph, integral_const_mul]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_mul_const]
  have hQ_pos : 0 < ∫ r in Ioc (0 : ℝ) 1, r ^ 2 * ballQ r ^ 2 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hf_cont : ContinuousOn (fun r : ℝ => r ^ 2 * ballQ r ^ 2) (Icc 0 1) := by
      intro r hr
      rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have hpi : 0 < Real.pi := Real.pi_pos
        refine ⟨min 1 (ε / (Real.pi / 3) ^ 2), lt_min zero_lt_one (by positivity), fun s hs hsd => ?_⟩
        simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, dist_zero_right, Real.norm_eq_abs] at hsd ⊢
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · simpa using hε
        · have hQ := abs_ballQ_le hs0 hs.2
          have hs_lt : s < ε / (Real.pi / 3) ^ 2 := by
            have := lt_of_lt_of_le hsd (min_le_right _ _)
            rwa [abs_of_pos hs0] at this
          have h1 : |s ^ 2 * ballQ s ^ 2| ≤ (Real.pi / 3) ^ 2 * s := by
            rw [abs_of_nonneg (by positivity)]
            have hQsq : ballQ s ^ 2 ≤ (Real.pi / 3) ^ 2 * s ^ 2 := by
              calc ballQ s ^ 2 = |ballQ s| ^ 2 := (sq_abs _).symm
                _ ≤ (Real.pi / 3 * s) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hQ 2
                _ = (Real.pi / 3) ^ 2 * s ^ 2 := by ring
            have hs4 : s ^ 4 ≤ s := pow_le_of_le_one hs0.le hs.2 (by norm_num)
            nlinarith [sq_nonneg (Real.pi / 3)]
          have h2 : (Real.pi / 3) ^ 2 * s < ε :=
            (lt_div_iff₀' (by positivity : 0 < (Real.pi / 3) ^ 2)).mp hs_lt
          exact lt_of_le_of_lt h1 h2
      · exact ((continuous_id.pow 2).continuousAt.mul
          ((continuousOn_ballQ.continuousAt (isOpen_Ioi.mem_nhds hr0)).pow 2)).continuousWithinAt
    apply intervalIntegral.integral_pos zero_lt_one hf_cont (fun r _ => by positivity)
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hval : ballQ (1 / 2) = 4 / Real.pi ^ 2 := by
      simp only [ballQ, show (1 / 2 : ℝ) ≤ 1 by norm_num, ↓reduceIte,
        show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two,
        zero_div, sub_zero]
      field_simp [Real.pi_ne_zero]
      ring
    rw [hval]
    positivity [Real.pi_pos]
  have hG_eq : ∫ x, ‖GG x‖ ^ 2 =
      (∫ r in Ioi (0 : ℝ), (2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2)) * c2 := by
    rw [integral_polar_E3 hG_sq_int]
    have hcongr : EqOn
        (fun r => r ^ 2 * ∫ om : S2, ‖GG (r • (om : E3))‖ ^ 2 ∂sphereMeasure)
        (fun r => (2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2) * c2) (Ioi 0) := by
      intro r hr
      have h : ∫ om : S2, ‖GG (r • (om : E3))‖ ^ 2 ∂sphereMeasure = _ :=
        integral_sphere_radial_x2_grad ballP ballP' hr
      simp only [h]
      have hrp : r * ballP r = ballQ r := by simp [ballP, mul_div_cancel₀ _ hr.ne']
      have hrp' : ballP r + r * ballP' r = ballQ' r := by
        simp only [ballP, ballP']; field_simp [hr.ne']; ring
      rw [hrp']
      have : r ^ 2 * (2 * ballP r ^ 2 + ballQ' r ^ 2) = 2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2 := by
        calc r ^ 2 * (2 * ballP r ^ 2 + ballQ' r ^ 2)
            = 2 * (r * ballP r) ^ 2 + r ^ 2 * ballQ' r ^ 2 := by ring
          _ = 2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2 := by rw [hrp]
      rw [← mul_assoc, this]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const]
  have hE_total : ∫ r in Ioi (0 : ℝ), (2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2) =
      Real.pi ^ 2 * ∫ r in Ioc (0 : ℝ) 1, r ^ 2 * ballQ r ^ 2 := by
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
      Set.disjoint_left.mpr fun r h1 h2 => by linarith [h1.2, mem_Ioi.mp h2]
    rw [hIoi_eq, setIntegral_union hdisj measurableSet_Ioi hE_int_Ioc ball_integral_Ioi_one.1,
        ball_integral_Ioi_one.2]
    have hsub := ball_integral_Ioc_sub
    have hsplit : ∫ r in Ioc (0 : ℝ) 1,
        (2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2 - Real.pi ^ 2 * r ^ 2 * ballQ r ^ 2) =
        (∫ r in Ioc (0 : ℝ) 1, (2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2)) -
          Real.pi ^ 2 * ∫ r in Ioc (0 : ℝ) 1, r ^ 2 * ballQ r ^ 2 := by
      have hrew : (fun r => 2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2 -
          Real.pi ^ 2 * r ^ 2 * ballQ r ^ 2) =
          fun r => (2 * ballQ r ^ 2 + r ^ 2 * ballQ' r ^ 2) -
            Real.pi ^ 2 * (r ^ 2 * ballQ r ^ 2) := by ext r; ring
      rw [hrew, integral_sub hE_int_Ioc (hQ_int_Ioc.const_mul _), integral_const_mul]
    have hneg : -2 / Real.pi ^ 2 = -(2 / Real.pi ^ 2) := neg_div _ _
    rw [hsplit, hneg] at hsub
    linarith
  refine ⟨ww, GG, hw_trial, hw2_int, ?_, ?_⟩
  · rw [hw2_eq]; exact mul_pos hQ_pos integral_sphere_coord2_sq_pos
  · rw [hG_eq, hw2_eq, hE_total]; ring

/-! ## Helpers for `exists_radialTrial_shell` -/

private def shellP (ch r : ℝ) : ℝ :=
  if r ≤ ch then ch⁻¹ ^ 2 else if r ≤ 1 then r⁻¹ ^ 2 else r⁻¹ ^ 3

private def shellP' (ch r : ℝ) : ℝ :=
  if r < ch then 0 else if r < 1 then -2 * r⁻¹ ^ 3 else -3 * r⁻¹ ^ 4

private lemma shellP_eq_min {ch r : ℝ} (h0 : 0 < ch) (h1 : ch < 1) (hr : 0 < r) :
    shellP ch r = min (ch⁻¹ ^ 2) (min (r⁻¹ ^ 2) (r⁻¹ ^ 3)) := by
  unfold shellP
  split_ifs with hrc hr1
  · have hri : ch⁻¹ ≤ r⁻¹ := inv_anti₀ hr hrc
    have h1r : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr (hrc.trans h1.le)
    have hsq : ch⁻¹ ^ 2 ≤ r⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr h0.le) hri 2
    have hcu : r⁻¹ ^ 2 ≤ r⁻¹ ^ 3 := by nlinarith [sq_nonneg r⁻¹]
    rw [min_eq_left hcu, min_eq_left hsq]
  · have hrc' : ch < r := not_le.mp hrc
    have hri : r⁻¹ ≤ ch⁻¹ := inv_anti₀ h0 hrc'.le
    have h1r : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr1
    have hsq : r⁻¹ ^ 2 ≤ ch⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hri 2
    have hcu : r⁻¹ ^ 2 ≤ r⁻¹ ^ 3 := by nlinarith [sq_nonneg r⁻¹]
    rw [min_eq_left hcu, min_eq_right hsq]
  · have hr1' : 1 < r := not_le.mp hr1
    have hr1i : r⁻¹ ≤ 1 := (inv_le_one_iff₀.mpr (Or.inr hr1'.le))
    have hcu : r⁻¹ ^ 3 ≤ r⁻¹ ^ 2 := by nlinarith [sq_nonneg r⁻¹, inv_nonneg.mpr hr.le]
    have hri : r⁻¹ ≤ ch⁻¹ := inv_anti₀ h0 (h1.trans hr1').le
    have hsq : r⁻¹ ^ 3 ≤ ch⁻¹ ^ 2 := hcu.trans (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hri 2)
    rw [min_eq_right hcu, min_eq_right hsq]

private lemma continuousOn_shellP {ch : ℝ} (h0 : 0 < ch) (h1 : ch < 1) :
    ContinuousOn (shellP ch) (Ioi 0) := by
  have hinv : ContinuousOn (fun r : ℝ => r⁻¹) (Ioi 0) :=
    continuousOn_inv₀.mono fun r hr => (mem_Ioi.1 hr).ne'
  have hcont : ContinuousOn (fun r : ℝ => min (ch⁻¹ ^ 2) (min (r⁻¹ ^ 2) (r⁻¹ ^ 3))) (Ioi 0) :=
    continuous_min.comp_continuousOn (continuousOn_const.prodMk
      (continuous_min.comp_continuousOn ((hinv.pow 2).prodMk (hinv.pow 3))))
  exact hcont.congr fun r hr => shellP_eq_min h0 h1 hr

private lemma hasDerivAt_shellP {ch r : ℝ} (h0 : 0 < ch) (h1 : ch < 1) (hr : 0 < r)
    (hne : r ∉ (({ch, 1} : Finset ℝ) : Set ℝ)) :
    HasDerivAt (shellP ch) (shellP' ch r) r := by
  have hnech : r ≠ ch := fun h => hne (by simp [h])
  have hne1 : r ≠ 1 := fun h => hne (by simp [h])
  rcases lt_or_gt_of_ne hnech with hlt | hgt
  · have hev : ∀ᶠ s in 𝓝 r, shellP ch s = ch⁻¹ ^ 2 :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s hs => by
        simp [shellP, le_of_lt hs]
    simpa [shellP', hlt] using (hasDerivAt_const r (ch⁻¹ ^ 2)).congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · have hev : ∀ᶠ s in 𝓝 r, shellP ch s = (s ^ 2)⁻¹ :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hgt, hlt1⟩) fun s hs => by
          simp [shellP, not_le.mpr hs.1, hs.2.le, inv_pow]
      have hd : HasDerivAt (fun s => (s ^ 2)⁻¹) (-2 * r⁻¹ ^ 3) r := by
        convert (hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne') using 1
        field_simp [hr.ne']; ring
      simpa [shellP', not_lt.mpr hgt.le, hlt1] using hd.congr_of_eventuallyEq hev
    · have hev : ∀ᶠ s in 𝓝 r, shellP ch s = (s ^ 3)⁻¹ :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt1) fun s hs => by
          simp [shellP, not_le.mpr (h1.trans hs), not_le.mpr hs, inv_pow]
      have hd : HasDerivAt (fun s => (s ^ 3)⁻¹) (-3 * r⁻¹ ^ 4) r := by
        convert (hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr.ne') using 1
        field_simp [hr.ne']; ring
      simpa [shellP', not_lt.mpr (h1.trans hgt1).le, not_lt.mpr hgt1.le] using
        hd.congr_of_eventuallyEq hev

/-- The trial function `x₃/r²` in the shell, continued harmonically: quotient at most
`3/(1-χ) + 4/χ`. -/
theorem exists_radialTrial_shell {ch : ℝ} (h0 : 0 < ch) (h1 : ch < 1) : ∃ ww GG, RadialTrial ww GG ∧
    IntegrableOn (fun xx => ww xx ^ 2) (shell ch 1) ∧ 0 < ∫ xx in shell ch 1, ww xx ^ 2 ∧
    ∫ xx, ‖GG xx‖ ^ 2 ≤ (3 / (1 - ch) + 4 / ch) * ∫ xx in shell ch 1, ww xx ^ 2 := by
  let ww : E3 → ℝ := fun x => x 2 * shellP ch ‖x‖
  let GG : E3 → E3 := fun x => if x = 0 then 0 else
    shellP ch ‖x‖ • basisVec 2 + (x 2 * shellP' ch ‖x‖ / ‖x‖) • x
  have hmP : Measurable (shellP ch) :=
    Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic (measurable_id.inv.pow_const 2)
        (measurable_id.inv.pow_const 3))
  have hmP' : Measurable (shellP' ch) :=
    Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio
        (measurable_const.mul (measurable_id.inv.pow_const 3))
        (measurable_const.mul (measurable_id.inv.pow_const 4)))
  have hmG : Measurable GG :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (((hmP.comp measurable_norm).smul measurable_const).add
        ((((((continuous_coord 2).measurable.mul
          (hmP'.comp measurable_norm)).div measurable_norm)).smul measurable_id)))
  let gE : ℝ → ℝ := fun r =>
    2 * (r * shellP ch r) ^ 2 + r ^ 2 * (shellP ch r + r * shellP' ch r) ^ 2
  have hgE_Ioc1 : EqOn (fun r => 3 * r ^ 2 / ch ^ 4) gE (Ioo 0 ch) := by
    intro r hr
    simp only [gE, shellP, shellP', if_pos hr.2.le, if_pos hr.2]
    field_simp [h0.ne']; ring
  have hgE_Ioc2 : EqOn (fun r => 3 * r⁻¹ ^ 2) gE (Ioo ch 1) := by
    intro r hr
    have hr0 : 0 < r := h0.trans hr.1
    simp only [gE, shellP, shellP', if_neg (not_le.mpr hr.1), if_pos hr.2.le,
      if_neg (not_lt.mpr hr.1.le), if_pos hr.2]
    field_simp [hr0.ne']; ring
  have hgE_Ioi : EqOn (fun r => 6 * r ^ (-4 : ℝ)) gE (Ioi 1) := by
    intro r hr
    have hr0 : 0 < r := zero_lt_one.trans hr
    simp only [gE, shellP, shellP', if_neg (not_le.mpr (h1.trans hr)), if_neg (not_le.mpr hr),
      if_neg (not_lt.mpr (h1.trans hr).le), if_neg (not_lt.mpr hr.le)]
    have hrpow : r ^ (-4 : ℝ) = (r ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast]
    rw [hrpow]
    field_simp [hr0.ne']; ring
  have hInt1 : IntegrableOn gE (Ioo 0 ch) volume ∧ ∫ r in Ioo 0 ch, gE r = ch⁻¹ := by
    have hf : IntegrableOn (fun r : ℝ => 3 * r ^ 2 / ch ^ 4) (Ioo 0 ch) volume :=
      ((by fun_prop : Continuous fun r : ℝ => 3 * r ^ 2 / ch ^ 4).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    refine ⟨hf.congr_fun hgE_Ioc1 measurableSet_Ioo, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioo hgE_Ioc1, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le h0.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => r ^ 3 / ch ^ 4) (f' := fun r => 3 * r ^ 2 / ch ^ 4)
      (fun r _ => by simpa using (hasDerivAt_pow 3 r).div_const (ch ^ 4))
      ((by fun_prop : Continuous fun r : ℝ => 3 * r ^ 2 / ch ^ 4).intervalIntegrable 0 ch)
    rw [hftc]
    simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero]
    field_simp [h0.ne']
  have hInt2 : IntegrableOn gE (Ioo ch 1) volume ∧ ∫ r in Ioo ch 1, gE r = 3 * ch⁻¹ - 3 := by
    have hcont : ContinuousOn (fun r : ℝ => 3 * r⁻¹ ^ 2) (Icc ch 1) :=
      continuousOn_const.mul (ContinuousOn.pow (f := fun r : ℝ => r⁻¹) (continuousOn_inv₀.mono
        fun r (hr : r ∈ Icc ch 1) => (lt_of_lt_of_le h0 hr.1).ne') 2)
    have hf : IntegrableOn (fun r : ℝ => 3 * r⁻¹ ^ 2) (Ioo ch 1) volume :=
      (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    refine ⟨hf.congr_fun hgE_Ioc2 measurableSet_Ioo, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioo hgE_Ioc2, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le h1.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => -3 * r⁻¹) (f' := fun r => 3 * r⁻¹ ^ 2)
      (fun r hr => by
        rw [Set.uIcc_of_le h1.le] at hr
        have hr0 : 0 < r := lt_of_lt_of_le h0 hr.1
        convert (hasDerivAt_inv hr0.ne').const_mul (-3) using 1
        ring)
      (hcont.intervalIntegrable_of_Icc h1.le)
    rw [hftc]; simp; ring
  have hInt3 : IntegrableOn gE (Ioi 1) volume ∧ ∫ r in Ioi (1 : ℝ), gE r = 2 := by
    have hf : IntegrableOn (fun r : ℝ => 6 * r ^ (-4 : ℝ)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) zero_lt_one).const_mul 6
    refine ⟨hf.congr_fun hgE_Ioi measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi hgE_Ioi, integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) zero_lt_one]
    norm_num
  have hIoi_ae : (Ioo (0 : ℝ) ch ∪ Ioo ch 1 ∪ Ioi 1 : Set ℝ) =ᵐ[volume] Ioi 0 := by
    have hdiff : Ioi (0 : ℝ) \ (Ioo 0 ch ∪ Ioo ch 1 ∪ Ioi 1) ⊆ ({ch, 1} : Set ℝ) := by
      intro r ⟨hr0, hrn⟩
      simp only [mem_union, mem_Ioo, mem_Ioi, not_or] at hrn
      simp only [mem_insert_iff, mem_singleton_iff]
      by_cases hrc : r = ch
      · exact Or.inl hrc
      · by_cases hr1 : r = 1
        · exact Or.inr hr1
        · exfalso
          rcases lt_or_gt_of_ne hrc with hlt | hgt
          · exact hrn.1.1 ⟨hr0, hlt⟩
          · rcases lt_or_gt_of_ne hr1 with hlt1 | hgt1
            · exact hrn.1.2 ⟨hgt, hlt1⟩
            · exact hrn.2 hgt1
    have hsub : (Ioo (0 : ℝ) ch ∪ Ioo ch 1 ∪ Ioi 1 : Set ℝ) ⊆ Ioi 0 := by
      rintro r ((⟨h, _⟩ | ⟨h, _⟩) | h) <;> [exact h; exact h0.trans h; exact zero_lt_one.trans h]
    exact ae_eq_set.mpr ⟨by rw [Set.diff_eq_empty.mpr hsub, measure_empty],
      measure_mono_null hdiff ((Set.toFinite _).measure_zero volume)⟩
  have hgE_int_Ioi : IntegrableOn gE (Ioi 0) volume := by
    rw [← integrableOn_congr_set_ae hIoi_ae]
    exact (hInt1.1.union hInt2.1).union hInt3.1
  have hgE_integral : ∫ r in Ioi (0 : ℝ), gE r = 4 / ch - 1 := by
    rw [← setIntegral_congr_set hIoi_ae]
    have hd1 : Disjoint (Ioo (0 : ℝ) ch) (Ioo ch 1) :=
      Set.disjoint_left.mpr fun r ha hb => by linarith [ha.2, hb.1]
    have hd2 : Disjoint (Ioo (0 : ℝ) ch ∪ Ioo ch 1) (Ioi 1) :=
      Set.disjoint_left.mpr fun r ha hb => by
        rcases ha with ha | ha <;> linarith [ha.2, mem_Ioi.mp hb, h1]
    rw [setIntegral_union hd2 measurableSet_Ioi (hInt1.1.union hInt2.1) hInt3.1,
        setIntegral_union hd1 measurableSet_Ioo hInt1.1 hInt2.1,
        hInt1.2, hInt2.2, hInt3.2]
    field_simp [h0.ne']; ring
  have hG_sq_int : Integrable (fun x : E3 => ‖GG x‖ ^ 2) volume := by
    refine integrable_of_radial_bound (hmG.norm.pow_const 2).aestronglyMeasurable hgE_int_Ioi ?_
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact radial_x2_grad_bound (shellP ch) (shellP' ch) hx
  have hG_mem : MemLp GG 2 volume :=
    (memLp_two_iff_integrable_sq_norm hmG.aestronglyMeasurable).mpr hG_sq_int
  have hw_cont : Continuous ww := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have hev : ww =ᶠ[𝓝 (0 : E3)] fun y => y 2 * ch⁻¹ ^ 2 :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self h0)) fun y hy => by
          simp [ww, shellP, (mem_ball_zero_iff.mp hy).le]
      exact (((continuous_coord 2).continuousAt.mul
        continuousAt_const)).congr hev.symm
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      exact (continuous_coord 2).continuousAt.mul
        (((continuousOn_shellP h0 h1).continuousAt (isOpen_Ioi.mem_nhds hxn)).comp
          continuous_norm.continuousAt)
  have hchi : 1 < ch⁻¹ := (one_lt_inv₀ h0).2 h1
  have hP_bdd : ∀ r > 0, |shellP ch r| ≤ 3 * ch⁻¹ ^ 2 := by
    intro r hr
    have hr' : 0 < r⁻¹ := inv_pos.2 hr
    rw [shellP_eq_min h0 h1 hr, abs_of_nonneg (by positivity)]
    exact (min_le_left _ _).trans (by nlinarith [sq_nonneg ch⁻¹])
  have hP'_bdd : ∀ r > 0, r * |shellP' ch r| ≤ 3 * ch⁻¹ ^ 2 := by
    intro r hr
    have hr' : 0 < r⁻¹ := inv_pos.2 hr
    have hone : (1 : ℝ) ≤ ch⁻¹ ^ 2 := by nlinarith
    unfold shellP'
    split_ifs with hrc hr1
    · rw [abs_zero, mul_zero]; positivity
    · have hri : r⁻¹ ≤ ch⁻¹ := inv_anti₀ h0 (not_lt.mp hrc)
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity)]
      have h2 : r⁻¹ ^ 2 ≤ ch⁻¹ ^ 2 := pow_le_pow_left₀ hr'.le hri 2
      calc r * (2 * r⁻¹ ^ 3) = 2 * r⁻¹ ^ 2 := by field_simp
        _ ≤ 3 * ch⁻¹ ^ 2 := by nlinarith
    · have hri : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (not_lt.mp hr1)
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by positivity)]
      have h3 : r⁻¹ ^ 3 ≤ 1 := pow_le_one₀ hr'.le hri
      calc r * (3 * r⁻¹ ^ 4) = 3 * r⁻¹ ^ 3 := by field_simp
        _ ≤ 3 * ch⁻¹ ^ 2 := by nlinarith
  have hw_trial : RadialTrial ww GG :=
    { locallyIntegrable := hw_cont.locallyIntegrable
      gradient_mem := hG_mem
      weak_gradient := weak_gradient_radial_x2 {ch, 1} (continuousOn_shellP h0 h1)
        (fun r hr hne => hasDerivAt_shellP h0 h1 hr hne) hmP' hP_bdd hP'_bdd
      zero_mean := Eventually.of_forall fun r _ => by
        refine integral_sphere_odd (f := fun x => ww (r • x)) fun x => ?_
        simp [ww, smul_neg, norm_neg] }
  have hw2_int : IntegrableOn (fun x => ww x ^ 2) (shell ch 1) volume :=
    ((hw_cont.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E3) 1)).mono_set fun x hx =>
      mem_closedBall_zero_iff.mpr hx.1.le
  let c2 : ℝ := ∫ om : S2, (om : E3) 2 ^ 2 ∂sphereMeasure
  have hw2_eq : ∫ x in shell ch 1, ww x ^ 2 = (1 - ch) * c2 := by
    rw [setIntegral_polar_shell_E3 h0.le h1 hw2_int]
    have hcongr : EqOn
        (fun r => r ^ 2 * ∫ om : S2, ww (r • (om : E3)) ^ 2 ∂sphereMeasure)
        (fun _ => c2) (Ioc ch 1) := by
      intro r hr
      have hr0 : 0 < r := h0.trans hr.1
      have hsph : ∀ om : S2, ww (r • (om : E3)) ^ 2 = r⁻¹ ^ 2 * (om : E3) 2 ^ 2 := by
        intro om
        have hnorm : ‖r • (om : E3)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere om, mul_one]
        simp only [ww, hnorm, PiLp.smul_apply, smul_eq_mul, shellP,
          if_neg (not_le.mpr hr.1), if_pos hr.2]
        field_simp [hr0.ne']
      simp_rw [hsph, integral_const_mul]
      rw [← mul_assoc, show r ^ 2 * r⁻¹ ^ 2 = 1 by field_simp, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr h1.le)]
  have hG_eq : ∫ x, ‖GG x‖ ^ 2 = (4 / ch - 1) * c2 := by
    rw [integral_polar_E3 hG_sq_int]
    have hcongr : EqOn
        (fun r => r ^ 2 * ∫ om : S2, ‖GG (r • (om : E3))‖ ^ 2 ∂sphereMeasure)
        (fun r => gE r * c2) (Ioi 0) := by
      intro r hr
      have h : ∫ om : S2, ‖GG (r • (om : E3))‖ ^ 2 ∂sphereMeasure = _ :=
        integral_sphere_radial_x2_grad (shellP ch) (shellP' ch) hr
      simp only [h, gE, c2]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const, hgE_integral]
  refine ⟨ww, GG, hw_trial, hw2_int, ?_, ?_⟩
  · rw [hw2_eq]; exact mul_pos (sub_pos.mpr h1) integral_sphere_coord2_sq_pos
  · rw [hG_eq, hw2_eq]
    have hident : (3 / (1 - ch) + 4 / ch) * (1 - ch) = 4 / ch - 1 := by
      have h1ne : 1 - ch ≠ 0 := (sub_pos.mpr h1).ne'
      field_simp [h0.ne', h1ne]
      ring
    rw [← mul_assoc, hident]

/-- Scaling. -/
theorem radialEigenvalue_scale {ri ro : ℝ} (hi : 0 ≤ ri) (ho : 0 < ro) :
    radialEigenvalue ri ro = radialEigenvalue (ri / ro) 1 := by
  unfold radialEigenvalue
  congr 1
  ext qq
  have hshell1 : shell (ri / ro) 1 = (fun x : E3 => ro • x) ⁻¹' shell ri ro := by
    ext x
    simp only [shell, Set.mem_preimage, Set.mem_setOf_eq, norm_smul,
      Real.norm_of_nonneg ho.le, div_eq_zero_iff, ho.ne', or_false]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨by nlinarith, Or.inl ((div_lt_iff₀ ho).mp h2 |> fun h => by linarith)⟩
      · exact ⟨by nlinarith, Or.inr h2⟩
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨by nlinarith, Or.inl ((div_lt_iff₀ ho).mpr (by linarith))⟩
      · exact ⟨by nlinarith, Or.inr h2⟩
  have hshell2 : shell ri ro = (fun x : E3 => ro⁻¹ • x) ⁻¹' shell (ri / ro) 1 := by
    ext x
    simp only [hshell1, Set.mem_preimage, smul_inv_smul₀ ho.ne']
  constructor
  · rintro ⟨ww, GG, hw, hint, hpos, rfl⟩
    refine ⟨fun x => ww (ro • x), fun x => ro • GG (ro • x),
      radialTrial_comp_smul ho hw, ?_, ?_, ?_⟩
    · rw [hshell1]
      exact integrableOn_comp_smul_E3 ho (measurableSet_shell ri ro) hint
    · have hint_eq : ∫ x in shell (ri / ro) 1, ww (ro • x) ^ 2 =
          ro⁻¹ ^ 3 * ∫ y in shell ri ro, ww y ^ 2 := by
        rw [hshell1]
        exact setIntegral_comp_smul_E3 ho (measurableSet_shell ri ro) (fun y => ww y ^ 2)
      rw [hint_eq]
      exact mul_pos (pow_pos (inv_pos.mpr ho) 3) hpos
    · have hint_eq : ∫ x in shell (ri / ro) 1, ww (ro • x) ^ 2 =
          ro⁻¹ ^ 3 * ∫ y in shell ri ro, ww y ^ 2 := by
        rw [hshell1]
        exact setIntegral_comp_smul_E3 ho (measurableSet_shell ri ro) (fun y => ww y ^ 2)
      have hG_eq : ∫ x, ‖ro • GG (ro • x)‖ ^ 2 = ro ^ 2 * (ro⁻¹ ^ 3 * ∫ y, ‖GG y‖ ^ 2) := by
        calc ∫ x, ‖ro • GG (ro • x)‖ ^ 2
            = ∫ x, ro ^ 2 * ‖GG (ro • x)‖ ^ 2 := by
              congr 1; ext x; rw [norm_smul, Real.norm_of_nonneg ho.le, mul_pow]
          _ = ro ^ 2 * ∫ x, ‖GG (ro • x)‖ ^ 2 := integral_const_mul _ _
          _ = ro ^ 2 * (ro⁻¹ ^ 3 * ∫ y, ‖GG y‖ ^ 2) := by
              rw [integral_comp_smul_E3 ho (fun y => ‖GG y‖ ^ 2)]
      rw [hint_eq, hG_eq]
      field_simp [ho.ne']
  · rintro ⟨ww, GG, hw, hint, hpos, rfl⟩
    have ho' : 0 < ro⁻¹ := inv_pos.mpr ho
    refine ⟨fun x => ww (ro⁻¹ • x), fun x => ro⁻¹ • GG (ro⁻¹ • x),
      radialTrial_comp_smul ho' hw, ?_, ?_, ?_⟩
    · rw [hshell2]
      exact integrableOn_comp_smul_E3 ho' (measurableSet_shell (ri / ro) 1) hint
    · have hint_eq : ∫ x in shell ri ro, ww (ro⁻¹ • x) ^ 2 =
          ro ^ 3 * ∫ y in shell (ri / ro) 1, ww y ^ 2 := by
        rw [hshell2]
        rw [setIntegral_comp_smul_E3 ho' (measurableSet_shell (ri / ro) 1) (fun y => ww y ^ 2),
          inv_inv]
      rw [hint_eq]
      exact mul_pos (pow_pos ho 3) hpos
    · have hint_eq : ∫ x in shell ri ro, ww (ro⁻¹ • x) ^ 2 =
          ro ^ 3 * ∫ y in shell (ri / ro) 1, ww y ^ 2 := by
        rw [hshell2]
        rw [setIntegral_comp_smul_E3 ho' (measurableSet_shell (ri / ro) 1) (fun y => ww y ^ 2),
          inv_inv]
      have hG_eq : ∫ x, ‖ro⁻¹ • GG (ro⁻¹ • x)‖ ^ 2 = ro⁻¹ ^ 2 * (ro ^ 3 * ∫ y, ‖GG y‖ ^ 2) := by
        calc ∫ x, ‖ro⁻¹ • GG (ro⁻¹ • x)‖ ^ 2
            = ∫ x, ro⁻¹ ^ 2 * ‖GG (ro⁻¹ • x)‖ ^ 2 := by
              congr 1; ext x; rw [norm_smul, Real.norm_of_nonneg ho'.le, mul_pow]
          _ = ro⁻¹ ^ 2 * ∫ x, ‖GG (ro⁻¹ • x)‖ ^ 2 := integral_const_mul _ _
          _ = ro⁻¹ ^ 2 * (ro ^ 3 * ∫ y, ‖GG y‖ ^ 2) := by
              rw [integral_comp_smul_E3 ho' (fun y => ‖GG y‖ ^ 2), inv_inv]
      rw [hint_eq, hG_eq]
      field_simp [ho.ne']

end DynamoLaws
