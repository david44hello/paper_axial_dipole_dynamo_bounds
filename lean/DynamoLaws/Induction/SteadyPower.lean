-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.Theorem1b
public import DynamoLaws.Gubbins.Law3D
public import DynamoLaws.Gubbins.SphereIntegral

/-!
# Theorem 1(b): total power of a steady dynamo above the static zonal minimum
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal

/-! ### Rotations about the axis -/

private lemma E3_ext {xx yy : E3} (h0 : xx 0 = yy 0) (h1 : xx 1 = yy 1) (h2 : xx 2 = yy 2) :
    xx = yy := by
  ext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨_ + 3, h⟩ => omega

private lemma rotZ_apply_0 (tt : ℝ) (xx : E3) :
    rotZ tt xx 0 = Real.cos tt * xx 0 - Real.sin tt * xx 1 := rfl

private lemma rotZ_apply_1 (tt : ℝ) (xx : E3) :
    rotZ tt xx 1 = Real.sin tt * xx 0 + Real.cos tt * xx 1 := rfl

private lemma rotZ_apply_2 (tt : ℝ) (xx : E3) :
    rotZ tt xx 2 = xx 2 := rfl

private lemma cross_apply_0 (aa bb : E3) :
    cross aa bb 0 = aa 1 * bb 2 - aa 2 * bb 1 := rfl

private lemma cross_apply_1 (aa bb : E3) :
    cross aa bb 1 = aa 2 * bb 0 - aa 0 * bb 2 := rfl

private lemma cross_apply_2 (aa bb : E3) :
    cross aa bb 2 = aa 0 * bb 1 - aa 1 * bb 0 := rfl

private lemma basisVec_apply (i j : Fin 3) :
    basisVec i j = if j = i then 1 else 0 := by
  simp [basisVec]

private lemma E3_inner (xx yy : E3) :
    ⟪xx, yy⟫ = xx 0 * yy 0 + xx 1 * yy 1 + xx 2 * yy 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma E3_decomp (xx : E3) :
    xx = xx 0 • basisVec 0 + xx 1 • basisVec 1 + xx 2 • basisVec 2 := by
  apply E3_ext <;> simp [basisVec_apply]

private lemma E3_coord_eq_inner (i : Fin 3) (xx : E3) :
    xx i = ⟪xx, basisVec i⟫ := by
  rw [E3_inner]
  fin_cases i <;> simp [basisVec_apply]

private lemma continuous_E3_coord (i : Fin 3) : Continuous (fun xx : E3 => xx i) := by
  have h : (fun xx : E3 => xx i) = fun xx => ⟪xx, basisVec i⟫ := funext (E3_coord_eq_inner i)
  rw [h]
  exact continuous_id.inner continuous_const

private lemma continuous_rotZ : Continuous (fun p : ℝ × E3 => rotZ p.1 p.2) := by
  have h : (fun p : ℝ × E3 => rotZ p.1 p.2) =
      fun p => (Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1) • basisVec 0 +
        (Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1) • basisVec 1 +
        p.2 2 • basisVec 2 := by
    funext p
    rw [E3_decomp (rotZ p.1 p.2), rotZ_apply_0, rotZ_apply_1, rotZ_apply_2]
  rw [h]
  have hc0 : Continuous (fun p : ℝ × E3 => p.2 0) := (continuous_E3_coord 0).comp continuous_snd
  have hc1 : Continuous (fun p : ℝ × E3 => p.2 1) := (continuous_E3_coord 1).comp continuous_snd
  have hc2 : Continuous (fun p : ℝ × E3 => p.2 2) := (continuous_E3_coord 2).comp continuous_snd
  have hcos : Continuous (fun p : ℝ × E3 => Real.cos p.1) := Real.continuous_cos.comp continuous_fst
  have hsin : Continuous (fun p : ℝ × E3 => Real.sin p.1) := Real.continuous_sin.comp continuous_fst
  exact ((((hcos.mul hc0).sub (hsin.mul hc1)).smul continuous_const).add
    (((hsin.mul hc0).add (hcos.mul hc1)).smul continuous_const)).add
    (hc2.smul continuous_const)

private lemma rotZ_add (tt : ℝ) (xx yy : E3) :
    rotZ tt (xx + yy) = rotZ tt xx + rotZ tt yy := by
  apply E3_ext
  · simp [rotZ_apply_0]; ring
  · simp [rotZ_apply_1]; ring
  · simp [rotZ_apply_2]

private lemma rotZ_smul (tt cc : ℝ) (xx : E3) :
    rotZ tt (cc • xx) = cc • rotZ tt xx := by
  apply E3_ext
  · simp [rotZ_apply_0]; ring
  · simp [rotZ_apply_1]; ring
  · simp [rotZ_apply_2]

private lemma rotZ_sub (tt : ℝ) (xx yy : E3) :
    rotZ tt (xx - yy) = rotZ tt xx - rotZ tt yy := by
  apply E3_ext
  · simp [rotZ_apply_0]; ring
  · simp [rotZ_apply_1]; ring
  · simp [rotZ_apply_2]

private lemma rotZ_zero_vec (tt : ℝ) : rotZ tt 0 = 0 := by
  apply E3_ext <;> simp [rotZ_apply_0, rotZ_apply_1, rotZ_apply_2]

private lemma rotZ_zero (xx : E3) : rotZ 0 xx = xx := by
  apply E3_ext <;> simp [rotZ_apply_0, rotZ_apply_1, rotZ_apply_2]

private lemma rotZ_add_angle (tt ss : ℝ) (xx : E3) :
    rotZ (tt + ss) xx = rotZ tt (rotZ ss xx) := by
  apply E3_ext
  · simp only [rotZ_apply_0, rotZ_apply_1, Real.cos_add, Real.sin_add]; ring
  · simp only [rotZ_apply_0, rotZ_apply_1, Real.cos_add, Real.sin_add]; ring
  · simp only [rotZ_apply_2]

private lemma rotZ_neg_rotZ (tt : ℝ) (xx : E3) : rotZ (-tt) (rotZ tt xx) = xx := by
  rw [← rotZ_add_angle, neg_add_cancel, rotZ_zero]

private lemma rotZ_rotZ_neg (tt : ℝ) (xx : E3) : rotZ tt (rotZ (-tt) xx) = xx := by
  rw [← rotZ_add_angle, add_neg_cancel, rotZ_zero]

private lemma inner_rotZ (tt : ℝ) (xx yy : E3) :
    ⟪rotZ tt xx, rotZ tt yy⟫ = ⟪xx, yy⟫ := by
  rw [E3_inner, E3_inner, rotZ_apply_0, rotZ_apply_1, rotZ_apply_2,
      rotZ_apply_0, rotZ_apply_1, rotZ_apply_2]
  linear_combination (xx 0 * yy 0 + xx 1 * yy 1) * Real.cos_sq_add_sin_sq tt

private lemma inner_rotZ_neg_left (tt : ℝ) (xx yy : E3) :
    ⟪rotZ (-tt) xx, yy⟫ = ⟪xx, rotZ tt yy⟫ := by
  rw [← inner_rotZ tt (rotZ (-tt) xx) yy, rotZ_rotZ_neg]

private lemma rotZ_cross (tt : ℝ) (aa bb : E3) :
    rotZ tt (cross aa bb) = cross (rotZ tt aa) (rotZ tt bb) := by
  apply E3_ext
  · simp only [rotZ_apply_0, rotZ_apply_1, rotZ_apply_2, cross_apply_0, cross_apply_1]; ring
  · simp only [rotZ_apply_0, rotZ_apply_1, rotZ_apply_2, cross_apply_0, cross_apply_1]; ring
  · simp only [rotZ_apply_0, rotZ_apply_1, rotZ_apply_2, cross_apply_2]
    linear_combination (aa 0 * bb 1 - aa 1 * bb 0) * (Real.cos_sq_add_sin_sq tt).symm

private def rotZLM (tt : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun := rotZ tt
  map_add' := rotZ_add tt
  map_smul' := rotZ_smul tt

@[simp] private lemma rotZLM_apply (tt : ℝ) (xx : E3) : rotZLM tt xx = rotZ tt xx := rfl

private def rotZLI (tt : ℝ) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := rotZ tt
  invFun := rotZ (-tt)
  left_inv := rotZ_neg_rotZ tt
  right_inv := rotZ_rotZ_neg tt
  map_add' := rotZ_add tt
  map_smul' := rotZ_smul tt
  norm_map' := norm_rotZ tt

@[simp] private lemma rotZLI_apply (tt : ℝ) (xx : E3) : rotZLI tt xx = rotZ tt xx := rfl

private def rotZCLM (tt : ℝ) : E3 →L[ℝ] E3 := (rotZLI tt).toContinuousLinearMap

@[simp] private lemma rotZCLM_apply (tt : ℝ) (xx : E3) : rotZCLM tt xx = rotZ tt xx := rfl

private lemma continuous_rotZ_right (tt : ℝ) : Continuous (rotZ tt) := (rotZLI tt).continuous

private lemma measurable_rotZ (tt : ℝ) : Measurable (rotZ tt) := (continuous_rotZ_right tt).measurable

private lemma det_rotZLM (tt : ℝ) : LinearMap.det (rotZLM tt) = 1 := by
  let e : E3 ≃ₗ[ℝ] (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv
  let b := (Pi.basisFun ℝ (Fin 3)).map e.symm
  have he : ∀ (x : E3) (i : Fin 3), e x i = x i := fun _ _ => rfl
  have hes : ∀ (v : Fin 3 → ℝ) (i : Fin 3), e.symm v i = v i := fun _ _ => rfl
  have hrepr : ∀ (x : E3) (i : Fin 3), b.repr x i = x i := fun x i => by
    simp [b, he]
  have happly : ∀ (j i : Fin 3), b j i = if i = j then 1 else 0 := fun j i => by
    simp [b, hes, Pi.single_apply]
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, hrepr, rotZLM_apply,
    rotZ_apply_0, rotZ_apply_1, rotZ_apply_2, happly]
  simp
  linear_combination Real.cos_sq_add_sin_sq tt

private lemma measurePreserving_rotZ (tt : ℝ) : MeasurePreserving (rotZ tt) volume volume := by
  refine ⟨(measurable_rotZ tt), ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_rotZ tt) hs]
  have hpre : rotZ tt ⁻¹' s = (rotZLM (-tt)) '' s := by
    ext x
    constructor
    · intro hx
      exact ⟨rotZ tt x, hx, rotZ_neg_rotZ tt x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [rotZLM_apply, rotZ_rotZ_neg] using hy
  rw [hpre, Measure.addHaar_image_linearMap, det_rotZLM]
  simp

private lemma measurePreserving_rotZ_restrict {Om : Set E3} (hO : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) (tt : ℝ) :
    MeasurePreserving (rotZ tt) (volume.restrict Om) (volume.restrict Om) := by
  have hpre : rotZ tt ⁻¹' Om = Om := by ext x; exact hax tt x
  refine ⟨(measurable_rotZ tt), ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_rotZ tt) hs,
      Measure.restrict_apply hs,
      Measure.restrict_apply ((measurable_rotZ tt) hs)]
  have h1 : rotZ tt ⁻¹' s ∩ Om = rotZ tt ⁻¹' (s ∩ Om) := by
    rw [preimage_inter, hpre]
  rw [h1, ← Measure.map_apply (measurable_rotZ tt) (hs.inter hO),
      (measurePreserving_rotZ tt).map_eq]

private lemma integral_rotZ (tt : ℝ) (f : E3 → ℝ) :
    ∫ xx, f (rotZ tt xx) = ∫ xx, f xx :=
  (measurePreserving_rotZ tt).integral_comp (rotZLI tt).toHomeomorph.measurableEmbedding f

private lemma integral_rotZ_restrict {Om : Set E3} (hO : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) (tt : ℝ) (f : E3 → ℝ) :
    ∫ xx in Om, f (rotZ tt xx) = ∫ xx in Om, f xx :=
  (measurePreserving_rotZ_restrict hO hax tt).integral_comp
    (rotZLI tt).toHomeomorph.measurableEmbedding f

private def rotZProd : ℝ × E3 ≃ₜ ℝ × E3 where
  toFun p := (p.1, rotZ p.1 p.2)
  invFun p := (p.1, rotZ (-p.1) p.2)
  left_inv p := Prod.ext rfl (rotZ_neg_rotZ p.1 p.2)
  right_inv p := Prod.ext rfl (rotZ_rotZ_neg p.1 p.2)
  continuous_toFun := continuous_fst.prodMk continuous_rotZ
  continuous_invFun := continuous_fst.prodMk
    (continuous_rotZ.comp (continuous_fst.neg.prodMk continuous_snd))

private lemma measurePreserving_rotZProd {ν : Measure E3} [SFinite ν]
    (hν : ∀ tt : ℝ, MeasurePreserving (rotZ tt) ν ν) (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving rotZProd (μ.prod ν) (μ.prod ν) := by
  refine ⟨rotZProd.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply rotZProd.continuous.measurable hs,
      Measure.prod_apply (rotZProd.continuous.measurable hs),
      Measure.prod_apply hs]
  congr 1
  funext tt
  have hsec : MeasurableSet (Prod.mk tt ⁻¹' s) :=
    hs.preimage (measurable_const.prodMk measurable_id)
  have hpre : Prod.mk tt ⁻¹' (rotZProd ⁻¹' s) = rotZ tt ⁻¹' (Prod.mk tt ⁻¹' s) := rfl
  rw [hpre, ← Measure.map_apply (measurable_rotZ tt) hsec, (hν tt).map_eq]

private lemma inner_integral_left {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → E3}
    (hf : Integrable f μ) (c : E3) :
    ⟪∫ x, f x ∂μ, c⟫ = ∫ x, ⟪f x, c⟫ ∂μ := by
  have h := (InnerProductSpace.toDual ℝ E3 c).integral_comp_comm hf
  simp only [InnerProductSpace.toDual_apply_apply] at h
  have h2 : ∫ x, ⟪f x, c⟫ ∂μ = ∫ x, ⟪c, f x⟫ ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)
  rw [real_inner_comm, h2]
  linarith

private lemma gradient_comp_rotZ {ph : E3 → ℝ} (hph : ContDiff ℝ 1 ph) (tt : ℝ) (xx : E3) :
    gradient (fun yy => ph (rotZ (-tt) yy)) xx = rotZ tt (gradient ph (rotZ (-tt) xx)) := by
  have hd : HasFDerivAt ph ((InnerProductSpace.toDual ℝ E3) (gradient ph (rotZ (-tt) xx)))
      (rotZ (-tt) xx) :=
    hasGradientAt_iff_hasFDerivAt.1 (hph.differentiable one_ne_zero (rotZ (-tt) xx)).hasGradientAt
  have hcomp : HasFDerivAt (fun yy => ph (rotZ (-tt) yy))
      (((InnerProductSpace.toDual ℝ E3) (gradient ph (rotZ (-tt) xx))).comp (rotZCLM (-tt))) xx :=
    hd.comp xx (rotZCLM (-tt)).hasFDerivAt
  have hL : ((InnerProductSpace.toDual ℝ E3) (gradient ph (rotZ (-tt) xx))).comp (rotZCLM (-tt)) =
      (InnerProductSpace.toDual ℝ E3) (rotZ tt (gradient ph (rotZ (-tt) xx))) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, rotZCLM_apply]
    rw [← inner_rotZ tt (gradient ph (rotZ (-tt) xx)) (rotZ (-tt) v), rotZ_rotZ_neg]
  rw [hL] at hcomp
  exact (hasGradientAt_iff_hasFDerivAt.2 hcomp).gradient

private lemma aestronglyMeasurable_rotZProd {Om : Set E3} (hO : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {FF : E3 → E3}
    (hF : AEStronglyMeasurable FF (volume.restrict Om)) :
    ∃ G1 : ℝ × E3 → E3, StronglyMeasurable G1 ∧
      (fun p : ℝ × E3 => rotZ (-p.1) (FF (rotZ p.1 p.2)))
        =ᵐ[(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.restrict Om)] G1 := by
  obtain ⟨F1, hF1_sm, hF_ae⟩ := hF
  have hG1_sm : StronglyMeasurable (fun p : ℝ × E3 => rotZ (-p.1) (F1 (rotZ p.1 p.2))) :=
    (continuous_rotZ.measurable.comp (measurable_fst.neg.prodMk
      (hF1_sm.measurable.comp continuous_rotZ.measurable))).stronglyMeasurable
  have hΦ := measurePreserving_rotZProd (measurePreserving_rotZ_restrict hO hax)
    (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))
  have hF_snd : ∀ᵐ p ∂((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.restrict Om)),
      FF p.2 = F1 p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hF_ae
  have hF_rot : ∀ᵐ p ∂((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.restrict Om)),
      FF (rotZ p.1 p.2) = F1 (rotZ p.1 p.2) :=
    hΦ.quasiMeasurePreserving.ae hF_snd
  refine ⟨_, hG1_sm, ?_⟩
  filter_upwards [hF_rot] with p hp
  exact congrArg (rotZ (-p.1)) hp

private lemma integral_axMeanField_inner_bounded {Om : Set E3} (hO : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om)
    (hb : Bornology.IsBounded Om) {JJ Ph : E3 → E3} (hJ : IntegrableOn JJ Om) (hPh : Continuous Ph) :
    ∫ xx in Om, ⟪axMeanField JJ xx, Ph xx⟫ =
      (2 * Real.pi)⁻¹ * ∫ tt in Ioc (0 : ℝ) (2 * Real.pi),
        ∫ xx in Om, ⟪JJ xx, rotZ tt (Ph (rotZ (-tt) xx))⟫ := by
  let μ_t : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let μ_x : Measure E3 := volume.restrict Om
  have : IsFiniteMeasure μ_t :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let G : ℝ × E3 → E3 := fun p => rotZ (-p.1) (JJ (rotZ p.1 p.2))
  obtain ⟨G1, hG1_sm, hG_ae⟩ := aestronglyMeasurable_rotZProd hO hax hJ.aestronglyMeasurable
  have hG_aesm : AEStronglyMeasurable G (μ_t.prod μ_x) :=
    hG1_sm.aestronglyMeasurable.congr hG_ae.symm
  have hΦ : MeasurePreserving rotZProd (μ_t.prod μ_x) (μ_t.prod μ_x) :=
    measurePreserving_rotZProd (measurePreserving_rotZ_restrict hO hax) μ_t
  have hJnorm : Integrable (fun p : ℝ × E3 => ‖JJ p.2‖) (μ_t.prod μ_x) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hJ.norm
  have hJrot : Integrable (fun p : ℝ × E3 => ‖JJ (rotZ p.1 p.2)‖) (μ_t.prod μ_x) :=
    (hΦ.integrable_comp_emb rotZProd.measurableEmbedding).2 hJnorm
  have hG_int : Integrable G (μ_t.prod μ_x) :=
    hJrot.mono' hG_aesm (Eventually.of_forall fun p => by simp only [G, norm_rotZ, le_rfl])
  have hslice_int : ∀ᵐ xx ∂μ_x, Integrable (fun tt => rotZ (-tt) (JJ (rotZ tt xx))) μ_t :=
    hG_int.swap.prod_right_ae
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hPh.continuousOn
  have hM' : ∀ᵐ p ∂(μ_t.prod μ_x), ‖Ph p.2‖ ≤ M :=
    Measure.quasiMeasurePreserving_snd.ae (by
      filter_upwards [ae_restrict_mem hO] with xx hx using hM xx (subset_closure hx))
  let H : ℝ × E3 → ℝ := fun p => ⟪G p, Ph p.2⟫
  have hH_aesm : AEStronglyMeasurable H (μ_t.prod μ_x) :=
    continuous_inner.comp_aestronglyMeasurable
      (hG_aesm.prodMk (hPh.comp continuous_snd).aestronglyMeasurable)
  have hH_int : Integrable H (μ_t.prod μ_x) := by
    refine (hG_int.norm.const_mul M).mono' hH_aesm ?_
    filter_upwards [hM'] with p hp
    calc ‖H p‖
        ≤ ‖G p‖ * ‖Ph p.2‖ := norm_inner_le_norm (G p) (Ph p.2)
      _ ≤ ‖G p‖ * M := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = M * ‖G p‖ := mul_comm _ _
  have hpt_ae : (fun xx => ⟪axMeanField JJ xx, Ph xx⟫) =ᵐ[μ_x]
      fun xx => (2 * Real.pi)⁻¹ * ∫ tt, H (tt, xx) ∂μ_t := by
    filter_upwards [hslice_int] with xx hxx
    simp only [axMeanField, intervalIntegral.integral_of_le hpi, real_inner_smul_left]
    rw [inner_integral_left hxx (Ph xx)]
  rw [integral_congr_ae hpt_ae, integral_const_mul, ← integral_integral_swap hH_int]
  congr 1
  congr 1
  funext tt
  have hsub : (fun xx : E3 => H (tt, xx)) =
      fun xx => ⟪JJ (rotZ tt xx), rotZ tt (Ph (rotZ (-tt) (rotZ tt xx)))⟫ := by
    funext xx
    simp only [H, G, inner_rotZ_neg_left, rotZ_neg_rotZ]
  rw [hsub]
  exact integral_rotZ_restrict hO hax tt (fun yy => ⟪JJ yy, rotZ tt (Ph (rotZ (-tt) yy))⟫)


/-! ### The averaging formula on a bounded axisymmetric set -/

private lemma integral_axMean_eq_of_invariant {Om : Set E3} (hO : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) (hb : Bornology.IsBounded Om) {JJ Ph : E3 → E3}
    (hJ : IntegrableOn JJ Om) (hPh : Continuous Ph) (hinv : ∀ tt xx, rotZ tt (Ph (rotZ (-tt) xx)) = Ph xx) :
    ∫ xx in Om, ⟪axMeanField JJ xx, Ph xx⟫ = ∫ xx in Om, ⟪JJ xx, Ph xx⟫ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [integral_axMeanField_inner_bounded hO hax hb hJ hPh]
  simp_rw [hinv]
  rw [← intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul]

private lemma toroidal_equivariant {pp : MvPolynomial (Fin 3) ℝ}
    (hz : ∀ tt : ℝ, ∀ xx, realPoly pp (rotZ tt xx) = realPoly pp xx) (tt : ℝ) (xx : E3) :
    rotZ tt (toroidal pp (rotZ (-tt) xx)) = toroidal pp xx := by
  have h1 := gradient_comp_rotZ ((contDiff_realPoly pp).of_le (by exact_mod_cast le_top)) tt xx
  have h2 : (fun yy => realPoly pp (rotZ (-tt) yy)) = realPoly pp := funext fun yy => hz (-tt) yy
  rw [h2] at h1
  unfold toroidal
  rw [rotZ_cross, ← h1, rotZ_rotZ_neg]

/-! ### Slices of square integrable functions along the circles -/

private lemma slice_integrable {DD : Set E3} (hD : MeasurableSet DD)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ DD ↔ xx ∈ DD) {ff : E3 → ℝ} (hf : MemLp ff 2 (volume.restrict DD)) :
    ∀ᵐ xx ∂(volume : Measure E3).restrict DD,
      IntervalIntegrable (fun tt => ff (rotZ tt xx)) volume 0 (2 * Real.pi) := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let mt : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let mx : Measure E3 := volume.restrict DD
  have hfin : IsFiniteMeasure mt :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hP : MeasurePreserving rotZProd (mt.prod mx) (mt.prod mx) :=
    measurePreserving_rotZProd (measurePreserving_rotZ_restrict hD hax) mt
  have h1 : MemLp (fun pp : ℝ × E3 => ff (rotZ pp.1 pp.2)) 2 (mt.prod mx) :=
    (hf.comp_snd mt).comp_measurePreserving hP
  have h2 : ∀ᵐ xx ∂mx, Integrable (fun tt => ff (rotZ tt xx) ^ 2) mt :=
    h1.integrable_sq.swap.prod_right_ae
  have h3 : ∀ᵐ xx ∂mx, AEStronglyMeasurable (fun tt => ff (rotZ tt xx)) mt :=
    h1.aestronglyMeasurable.prod_swap.prodMk_left
  filter_upwards [h2, h3] with xx a1 a2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
  exact ((memLp_two_iff_integrable_sq a2).2 a1).integrable (by norm_num)

/-! ### The equivariant frame -/

/-- The frame `e_s, e_φ, e_z`, with the value zero for the first two on the axis. -/
private def fr (bb : Fin 3) (xx : E3) : E3 :=
  match bb with
  | 0 => (axisDistance xx)⁻¹ • (xx 0 • basisVec 0 + xx 1 • basisVec 1)
  | 1 => (axisDistance xx)⁻¹ • (-xx 1 • basisVec 0 + xx 0 • basisVec 1)
  | 2 => basisVec 2

private lemma axisDistance_rotZ (tt : ℝ) (xx : E3) : axisDistance (rotZ tt xx) = axisDistance xx := by
  unfold axisDistance
  congr 1
  rw [rotZ_apply_0, rotZ_apply_1]
  linear_combination (xx 0 ^ 2 + xx 1 ^ 2) * Real.cos_sq_add_sin_sq tt

private lemma fr_rotZ (bb : Fin 3) (tt : ℝ) (xx : E3) : fr bb (rotZ tt xx) = rotZ tt (fr bb xx) := by
  fin_cases bb
  · simp only [fr, axisDistance_rotZ, rotZ_smul]
    congr 1
    apply E3_ext <;> simp [rotZ_apply_0, rotZ_apply_1, rotZ_apply_2, basisVec_apply]
  · simp only [fr, axisDistance_rotZ, rotZ_smul]
    congr 1
    apply E3_ext <;> simp [rotZ_apply_0, rotZ_apply_1, rotZ_apply_2, basisVec_apply] <;> ring
  · simp only [fr]
    apply E3_ext <;> simp [rotZ_apply_0, rotZ_apply_1, rotZ_apply_2, basisVec_apply]

private lemma measurable_axisInv : Measurable fun xx : E3 => (axisDistance xx)⁻¹ :=
  continuous_axisDistance.measurable.inv

private lemma measurable_fr (bb : Fin 3) : Measurable (fr bb) := by
  have hc0 := continuous_E3_coord 0
  have hc1 := continuous_E3_coord 1
  fin_cases bb
  · exact measurable_axisInv.smul
      ((hc0.smul continuous_const).add (hc1.smul continuous_const)).measurable
  · exact measurable_axisInv.smul
      ((hc1.neg.smul continuous_const).add (hc0.smul continuous_const)).measurable
  · exact measurable_const

private lemma fr_coords (xx : E3) :
    (fr 0 xx 0 = (axisDistance xx)⁻¹ * xx 0 ∧ fr 0 xx 1 = (axisDistance xx)⁻¹ * xx 1 ∧ fr 0 xx 2 = 0) ∧
    (fr 1 xx 0 = -((axisDistance xx)⁻¹ * xx 1) ∧ fr 1 xx 1 = (axisDistance xx)⁻¹ * xx 0 ∧ fr 1 xx 2 = 0) ∧
    (fr 2 xx 0 = 0 ∧ fr 2 xx 1 = 0 ∧ fr 2 xx 2 = 1) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp [fr, basisVec_apply]

private lemma axisInv_sq_le (xx : E3) : (axisDistance xx)⁻¹ ^ 2 * (xx 0 ^ 2 + xx 1 ^ 2) ≤ 1 := by
  rw [← axisDistance_sq, inv_pow]
  exact inv_mul_le_one

private lemma abs_fr_le (bb ii : Fin 3) (xx : E3) : |fr bb xx ii| ≤ 1 := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9⟩ := fr_coords xx
  have h := axisInv_sq_le xx
  have h1 : |(axisDistance xx)⁻¹ * xx 0| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg ((axisDistance xx)⁻¹ * xx 1)]
  have h2 : |(axisDistance xx)⁻¹ * xx 1| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg ((axisDistance xx)⁻¹ * xx 0)]
  have h1' : |axisDistance xx|⁻¹ * |xx 0| ≤ 1 := by rwa [abs_mul, abs_inv] at h1
  have h2' : |axisDistance xx|⁻¹ * |xx 1| ≤ 1 := by rwa [abs_mul, abs_inv] at h2
  fin_cases bb <;> fin_cases ii <;> simp [a1, a2, a3, a4, a5, a6, a7, a8, a9] <;>
    first | exact h1' | exact h2'

private lemma ae_axisDistance_ne_zero : ∀ᵐ xx : E3, axisDistance xx ≠ 0 := by
  let SS : Submodule ℝ E3 :=
    { carrier := {xx : E3 | xx 0 = 0 ∧ xx 1 = 0}
      add_mem' := fun {a b} ha hb => by simp [ha.1, ha.2, hb.1, hb.2]
      zero_mem' := by simp
      smul_mem' := fun c {a} ha => by simp [ha.1, ha.2] }
  have hne : SS ≠ ⊤ := by
    intro htop
    have hmem : basisVec 0 ∈ SS := by rw [htop]; trivial
    have h0 : basisVec 0 0 = 0 := hmem.1
    simp [basisVec_apply] at h0
  have hvol : (volume : Measure E3) (SS : Set E3) = 0 := Measure.addHaar_submodule volume SS hne
  rw [ae_iff]
  refine measure_mono_null ?_ hvol
  intro xx hx
  simp only [mem_ofPred_eq, not_not] at hx
  have h1 := axisDistance_sq xx
  rw [hx] at h1
  exact ⟨by nlinarith [sq_nonneg (xx 0), sq_nonneg (xx 1)], by nlinarith [sq_nonneg (xx 0), sq_nonneg (xx 1)]⟩

/-! ### The strain tensor applied to the frame -/

/-- The strain tensor applied to the vector `e_b` of the frame. -/
private def strainVec (GG : GradField) (bb : Fin 3) (xx : E3) : E3 :=
  ∑ ii, (∑ jj, (GG xx ii jj + GG xx jj ii) / 2 * fr bb xx jj) • basisVec ii

private lemma strainVec_apply (GG : GradField) (bb : Fin 3) (xx : E3) (ii : Fin 3) :
    strainVec GG bb xx ii = ∑ jj, (GG xx ii jj + GG xx jj ii) / 2 * fr bb xx jj := by
  unfold strainVec
  fin_cases ii <;> simp [Fin.sum_univ_three, basisVec_apply]

private lemma strainNorm_eq (GG : GradField) {xx : E3} (hx : axisDistance xx ≠ 0) :
    strainNorm GG xx = Real.sqrt (∑ bb, ‖strainVec GG bb xx‖ ^ 2) := by
  unfold strainNorm
  congr 1
  have hn : ∀ vv : E3, ‖vv‖ ^ 2 = vv 0 ^ 2 + vv 1 ^ 2 + vv 2 ^ 2 := fun vv => by
    rw [← real_inner_self_eq_norm_sq, E3_inner]; ring
  have h1 : (axisDistance xx)⁻¹ ^ 2 * (xx 0 ^ 2 + xx 1 ^ 2) = 1 := by
    rw [← axisDistance_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hx)]
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9⟩ := fr_coords xx
  have key : ∀ t0 t1 t2 : ℝ, t0 ^ 2 + t1 ^ 2 + t2 ^ 2
      = (t0 * ((axisDistance xx)⁻¹ * xx 0) + t1 * ((axisDistance xx)⁻¹ * xx 1) + t2 * 0) ^ 2
        + (t0 * -((axisDistance xx)⁻¹ * xx 1) + t1 * ((axisDistance xx)⁻¹ * xx 0) + t2 * 0) ^ 2
        + (t0 * 0 + t1 * 0 + t2 * 1) ^ 2 := by
    intro t0 t1 t2
    linear_combination (-(t0 ^ 2 + t1 ^ 2)) * h1
  simp only [Fin.sum_univ_three, hn, strainVec_apply, a1, a2, a3, a4, a5, a6, a7, a8, a9]
  linear_combination key ((GG xx 0 0 + GG xx 0 0) / 2) ((GG xx 0 1 + GG xx 1 0) / 2) ((GG xx 0 2 + GG xx 2 0) / 2)
    + key ((GG xx 1 0 + GG xx 0 1) / 2) ((GG xx 1 1 + GG xx 1 1) / 2) ((GG xx 1 2 + GG xx 2 1) / 2)
    + key ((GG xx 2 0 + GG xx 0 2) / 2) ((GG xx 2 1 + GG xx 1 2) / 2) ((GG xx 2 2 + GG xx 2 2) / 2)

private lemma memLp_strainVec {DD : Set E3} {GG : GradField}
    (hG : ∀ ii jj, MemLp (fun xx => GG xx ii jj) 2 (volume.restrict DD)) (bb : Fin 3) :
    MemLp (strainVec GG bb) 2 (volume.restrict DD) := by
  unfold strainVec
  refine memLp_finsetSum _ fun ii _ => ?_
  have h1 : MemLp (fun xx => ∑ jj, (GG xx ii jj + GG xx jj ii) / 2 * fr bb xx jj) 2 (volume.restrict DD) := by
    refine memLp_finsetSum _ fun jj _ => ?_
    have h2 : MemLp (fun xx => (GG xx ii jj + GG xx jj ii) / 2) 2 (volume.restrict DD) := by
      have := ((hG ii jj).add (hG jj ii)).const_mul (2⁻¹ : ℝ)
      refine this.ae_eq (.of_forall fun xx => ?_)
      change (2⁻¹ : ℝ) * (GG xx ii jj + GG xx jj ii) = _
      ring
    have h3 : Measurable fun xx => fr bb xx jj := (continuous_E3_coord jj).measurable.comp (measurable_fr bb)
    refine h2.mono (h2.aestronglyMeasurable.mul h3.aestronglyMeasurable) (.of_forall fun xx => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_fr_le bb jj xx)
  have h4 : MemLp (fun xx => ‖∑ jj, (GG xx ii jj + GG xx jj ii) / 2 * fr bb xx jj‖ * ‖basisVec ii‖) 2
      (volume.restrict DD) := h1.norm.mul_const _
  refine h4.mono (h1.aestronglyMeasurable.smul aestronglyMeasurable_const) (.of_forall fun xx => ?_)
  rw [norm_smul, norm_mul, norm_norm, norm_norm]

/-- The average of `S e_b` is the averaged strain applied to `e_b`. -/
private lemma axMeanField_strainVec {GG : GradField} {xx : E3}
    (hi : ∀ aa cc, IntervalIntegrable (fun tt => GG (rotZ tt xx) aa cc) volume 0 (2 * Real.pi)) (bb : Fin 3) :
    axMeanField (strainVec GG bb) xx = strainVec (axMeanTensor GG) bb xx := by
  let QQ : Fin 3 → Fin 3 → ℝ → ℝ := fun ii jj tt =>
    ∑ aa, ∑ cc, rotZ tt (basisVec ii) aa * rotZ tt (basisVec jj) cc * GG (rotZ tt xx) aa cc
  have hc : ∀ ii aa, Continuous fun tt : ℝ => rotZ tt (basisVec ii) aa := fun ii aa =>
    (continuous_E3_coord aa).comp (continuous_rotZ.comp (continuous_id.prodMk continuous_const))
  have hQ : ∀ ii jj, IntervalIntegrable (QQ ii jj) volume 0 (2 * Real.pi) := by
    intro ii jj
    have h1 : ∀ aa cc, IntervalIntegrable (fun tt => rotZ tt (basisVec ii) aa * rotZ tt (basisVec jj) cc
        * GG (rotZ tt xx) aa cc) volume 0 (2 * Real.pi) := fun aa cc =>
      (hi aa cc).continuousOn_mul ((hc ii aa).mul (hc jj cc)).continuousOn
    simp only [QQ, Fin.sum_univ_three]
    exact (((h1 0 0).add (h1 0 1)).add (h1 0 2)).add (((h1 1 0).add (h1 1 1)).add (h1 1 2)) |>.add
      (((h1 2 0).add (h1 2 1)).add (h1 2 2))
  have hq : ∀ ii, IntervalIntegrable (fun tt => ∑ jj, (QQ ii jj tt + QQ jj ii tt) / 2 * fr bb xx jj) volume
      0 (2 * Real.pi) := by
    intro ii
    have h1 : ∀ jj, IntervalIntegrable (fun tt => (QQ ii jj tt + QQ jj ii tt) / 2 * fr bb xx jj) volume
        0 (2 * Real.pi) := fun jj => (((hQ ii jj).add (hQ jj ii)).div_const 2).mul_const _
    simp only [Fin.sum_univ_three]
    exact ((h1 0).add (h1 1)).add (h1 2)
  have hpt : ∀ tt : ℝ, rotZ (-tt) (strainVec GG bb (rotZ tt xx))
      = ∑ ii, (∑ jj, (QQ ii jj tt + QQ jj ii tt) / 2 * fr bb xx jj) • basisVec ii := by
    intro tt
    have h0 : ∀ ii, rotZ (-tt) (strainVec GG bb (rotZ tt xx)) ii
        = ∑ jj, (QQ ii jj tt + QQ jj ii tt) / 2 * fr bb xx jj := by
      intro ii
      rw [E3_coord_eq_inner ii, inner_rotZ_neg_left, E3_inner, strainVec_apply, strainVec_apply,
        strainVec_apply, fr_rotZ]
      have h2 : ∀ kk, rotZ tt (fr bb xx) kk = fr bb xx 0 * rotZ tt (basisVec 0) kk
          + fr bb xx 1 * rotZ tt (basisVec 1) kk + fr bb xx 2 * rotZ tt (basisVec 2) kk := by
        intro kk
        conv_lhs => rw [E3_decomp (fr bb xx)]
        rw [rotZ_add, rotZ_add, rotZ_smul, rotZ_smul, rotZ_smul]
        simp
      simp only [QQ, Fin.sum_univ_three, h2]
      ring
    ext ii
    rw [h0 ii]
    fin_cases ii <;> simp [Fin.sum_univ_three, basisVec_apply]
  have hint : ∀ ii, ∫ tt in (0 : ℝ)..2 * Real.pi, (∑ jj, (QQ ii jj tt + QQ jj ii tt) / 2 * fr bb xx jj)
      = ∑ jj, ((∫ tt in (0 : ℝ)..2 * Real.pi, QQ ii jj tt) + ∫ tt in (0 : ℝ)..2 * Real.pi, QQ jj ii tt) / 2
        * fr bb xx jj := by
    intro ii
    rw [intervalIntegral.integral_finsetSum fun jj _ =>
      (((hQ ii jj).add (hQ jj ii)).div_const 2).mul_const _]
    refine Finset.sum_congr rfl fun jj _ => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
      intervalIntegral.integral_add (hQ ii jj) (hQ jj ii)]
  have hqv : ∀ ii, IntervalIntegrable (fun tt => (∑ jj, (QQ ii jj tt + QQ jj ii tt) / 2 * fr bb xx jj)
      • basisVec ii) volume 0 (2 * Real.pi) := fun ii =>
    ⟨Integrable.smul_const (hq ii).1 (basisVec ii), Integrable.smul_const (hq ii).2 (basisVec ii)⟩
  unfold axMeanField
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum fun ii _ => hqv ii]
  simp_rw [intervalIntegral.integral_smul_const, hint]
  unfold strainVec axMeanTensor
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ii _ => ?_
  rw [smul_smul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun jj _ => ?_
  simp only [QQ]
  ring

private lemma strainVec_sub (GG HH : GradField) (bb : Fin 3) (xx : E3) :
    strainVec (fun yy ii jj => GG yy ii jj - HH yy ii jj) bb xx = strainVec GG bb xx - strainVec HH bb xx := by
  unfold strainVec
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ii _ => ?_
  rw [← sub_smul, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun jj _ => ?_
  ring

/-- The norm of a function given by three square integrable vector fields. -/
private lemma eLpNorm_sq_of_frame {DD : Set E3} {ff : E3 → ℝ} {WW : Fin 3 → E3 → E3}
    (hW : ∀ bb, MemLp (WW bb) 2 (volume.restrict DD))
    (hf : ff =ᵐ[volume.restrict DD] fun xx => Real.sqrt (∑ bb, ‖WW bb xx‖ ^ 2)) :
    eLpNorm ff 2 (volume.restrict DD) ^ 2 = ENNReal.ofReal (∑ bb, ∫ xx in DD, ‖WW bb xx‖ ^ 2) := by
  have hsq : ∀ bb, Integrable (fun xx => ‖WW bb xx‖ ^ 2) (volume.restrict DD) := fun bb =>
    (memLp_two_iff_integrable_sq_norm (hW bb).aestronglyMeasurable).1 (hW bb)
  have hs : Integrable (fun xx => ∑ bb, ‖WW bb xx‖ ^ 2) (volume.restrict DD) :=
    integrable_finsetSum _ fun bb _ => hsq bb
  have h0 : ∀ xx, 0 ≤ ∑ bb, ‖WW bb xx‖ ^ 2 := fun xx => Finset.sum_nonneg fun bb _ => by positivity
  have hm : AEStronglyMeasurable (fun xx => Real.sqrt (∑ bb, ‖WW bb xx‖ ^ 2)) (volume.restrict DD) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hs.aestronglyMeasurable
  have hL : MemLp (fun xx => Real.sqrt (∑ bb, ‖WW bb xx‖ ^ 2)) 2 (volume.restrict DD) := by
    rw [memLp_two_iff_integrable_sq hm]
    exact hs.congr (.of_forall fun xx => (Real.sq_sqrt (h0 xx)).symm)
  rw [eLpNorm_congr_ae hf, eLpNorm_two_sq hL, ← integral_finsetSum _ fun bb _ => hsq bb]
  congr 2
  ext xx
  rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (h0 xx)]

/-- `Φ_ν' ≤ Φ_ν`: the strain rates of `ū` and `u'` are orthogonal. -/
theorem viscous_nonaxisymmetric_le {rho nu : ℝ} (hrn : 0 ≤ 2 * rho * nu) {DD : Set E3}
    (hD : MeasurableSet DD) (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ DD ↔ xx ∈ DD) {GG : GradField}
    (hG : ∀ ii jj, MemLp (fun xx => GG xx ii jj) 2 (volume.restrict DD)) :
    viscous rho nu DD (nonaxisymmetricTensor GG) ≤ viscous rho nu DD GG := by
  have hV := memLp_strainVec hG
  have horth := fun bb => integral_axMean_orthogonal hD hax (hV bb) (hV bb)
    (rho := fun _ => 1) measurable_const (fun _ _ => rfl) (CC := 1) (by simp)
  have hsl : ∀ᵐ xx ∂(volume : Measure E3).restrict DD, ∀ aa cc,
      IntervalIntegrable (fun tt => GG (rotZ tt xx) aa cc) volume 0 (2 * Real.pi) := by
    rw [ae_all_iff]; intro aa
    rw [ae_all_iff]; intro cc
    exact slice_integrable hD hax (hG aa cc)
  have h1 : strainNorm GG =ᵐ[volume.restrict DD] fun xx => Real.sqrt (∑ bb, ‖strainVec GG bb xx‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae ae_axisDistance_ne_zero] with xx hx using strainNorm_eq GG hx
  have h2 : strainNorm (nonaxisymmetricTensor GG) =ᵐ[volume.restrict DD] fun xx =>
      Real.sqrt (∑ bb, ‖strainVec GG bb xx - axMeanField (strainVec GG bb) xx‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae ae_axisDistance_ne_zero, hsl] with xx hx hs
    rw [strainNorm_eq _ hx]
    congr 1
    refine Finset.sum_congr rfl fun bb _ => ?_
    rw [axMeanField_strainVec hs, ← strainVec_sub]
    rfl
  unfold viscous
  rw [eLpNorm_sq_of_frame hV h1, eLpNorm_sq_of_frame (fun bb => (horth bb).2.1) h2]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun bb _ => ?_)) _
  have h3 := (horth bb).2.2
  simp only [one_mul, real_inner_self_eq_norm_sq] at h3
  have h4 : 0 ≤ ∫ xx in DD, ‖axMeanField (strainVec GG bb) xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  linarith

/-- The averaged current satisfies the same zonal constraints, and the Ohmic dissipations of `J̄` and
`J'` add up. -/
theorem zonal_ohmic_split {ι : Type*} {mu0 aa s0 : ℝ} (hs : 0 < s0) {Om : Set E3} (hO : IsOpen Om)
    (hb : Bornology.IsBounded Om) (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om)
    (SS : MultipoleFamily ι)
    (hz : ∀ al, ∀ tt : ℝ, ∀ xx, realPoly (SS.poly al) (rotZ tt xx) = realPoly (SS.poly al) xx)
    (gg : ι → ℝ) {JJ : L2V Om} (hJ : JJ ∈ admissible mu0 aa Om SS gg) :
    (⨅ KK ∈ admissible mu0 aa Om SS gg, ohmic Om (fun _ => s0) KK)
        + ohmic Om (fun _ => s0) (nonaxisymmetric JJ) ≤ ohmic Om (fun _ => s0) JJ := by
  have hOm := hO.measurableSet
  have hJL : MemLp JJ 2 (volume.restrict Om) := Lp.memLp JJ
  have hJi : IntegrableOn JJ Om := integrableOn_of_memLp_two hb hJL
  obtain ⟨hM, hN, horth⟩ := integral_axMean_orthogonal hOm hax hJL hJL
    (rho := fun _ => 1) measurable_const (fun _ _ => rfl) (CC := 1) (by simp)
  simp only [one_mul, real_inner_self_eq_norm_sq] at horth
  obtain ⟨hJs, hJm⟩ := hJ
  have hKK : hM.toLp _ ∈ admissible mu0 aa Om SS gg := by
    constructor
    · rw [mem_solenoidal_iff hb]
      intro ph hph
      have e1 : ∫ xx in Om, ⟪(hM.toLp _ : L2V Om) xx, ∇ ph xx⟫
          = ∫ xx in Om, ⟪axMeanField JJ xx, ∇ ph xx⟫ := by
        apply integral_congr_ae
        filter_upwards [hM.coeFn_toLp] with xx hx
        rw [hx]
      rw [e1, integral_axMeanField_inner_bounded hOm hax hb hJi (continuous_gradient hph)]
      have e2 : ∀ tt : ℝ, ∫ xx in Om, ⟪JJ xx, rotZ tt (∇ ph (rotZ (-tt) xx))⟫ = 0 := by
        intro tt
        have hpt : ContDiff ℝ 1 (fun yy => ph (rotZ (-tt) yy)) := hph.comp (rotZCLM (-tt)).contDiff
        have e3 := (mem_solenoidal_iff hb JJ).1 hJs _ hpt
        simp_rw [gradient_comp_rotZ hph tt] at e3
        exact e3
      simp_rw [e2, integral_zero, mul_zero]
    · intro al
      rw [← hJm al, ← integral_axMean_eq_of_invariant hOm hax hb hJi (continuous_toroidal (SS.poly al))
        (toroidal_equivariant (hz al))]
      apply integral_congr_ae
      filter_upwards [hM.coeFn_toLp] with xx hx
      rw [hx]
  have h1 : ohmic Om (fun _ => s0) (hM.toLp _ : L2V Om) = ohmic Om (fun _ => s0) (axMeanField JJ) := by
    unfold ohmic
    apply lintegral_congr_ae
    filter_upwards [hM.coeFn_toLp] with xx hx
    rw [hx]
  have hN' : MemLp (nonaxisymmetric JJ) 2 (volume.restrict Om) := hN
  have h2 : ohmic Om (fun _ => s0) JJ
      = ohmic Om (fun _ => s0) (axMeanField JJ) + ohmic Om (fun _ => s0) (nonaxisymmetric JJ) := by
    have p1 : 0 ≤ ∫ xx in Om, ‖axMeanField JJ xx‖ ^ 2 := integral_nonneg fun xx => by positivity
    have p2 : 0 ≤ ∫ xx in Om, ‖nonaxisymmetric JJ xx‖ ^ 2 := integral_nonneg fun xx => by positivity
    have hs' : 0 ≤ s0⁻¹ := (inv_pos.2 hs).le
    rw [ohmic_const hs hJL, ohmic_const hs hM, ohmic_const hs hN',
      ← ENNReal.ofReal_add (mul_nonneg hs' p1) (mul_nonneg hs' p2), ← mul_add, horth]
    rfl
  rw [h2, ← h1]
  exact add_le_add_left (iInf₂_le _ hKK) _

private lemma isTimeAverage_const (cc : ℝ≥0∞) : HasTimeAverage (fun kk : ℕ => (kk : ℝ)) (fun _ => cc) cc := by
  unfold HasTimeAverage
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with kk hk
  have hk' : (0 : ℝ) < kk := by exact_mod_cast hk
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm cc, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hk').ne' ENNReal.ofReal_ne_top, one_mul]

private lemma poloidalFlux_zero : poloidalFlux 0 = 0 := by
  funext xx
  simp [poloidalFlux, axMean]

private lemma amgm_ennreal {K0 A0 : ℝ} (hK : 0 ≤ K0) (hA : 0 ≤ A0) {PP QQ : ℝ≥0∞}
    (h : ENNReal.ofReal K0 * ENNReal.ofReal A0 ≤ PP * QQ) :
    ENNReal.ofReal (2 * Real.sqrt K0 * Real.sqrt A0) ≤ QQ + PP := by
  by_cases hP : PP = ∞
  · simp [hP]
  by_cases hQ : QQ = ∞
  · simp [hQ]
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hP hQ) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, ENNReal.toReal_ofReal hA] at h1
  apply ENNReal.ofReal_le_of_le_toReal
  rw [ENNReal.toReal_add hQ hP]
  have p1 : 0 ≤ PP.toReal := ENNReal.toReal_nonneg
  have p2 : 0 ≤ QQ.toReal := ENNReal.toReal_nonneg
  have h2 : (2 * Real.sqrt K0 * Real.sqrt A0) ^ 2 ≤ (QQ.toReal + PP.toReal) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hA]
    nlinarith [sq_nonneg (PP.toReal - QQ.toReal)]
  exact le_of_sq_le_sq h2 (by positivity)

private lemma productCoefficient_nonneg {mu0 eta rho nu CC : ℝ} (hm0 : 0 < mu0) (he : 0 < eta)
    (hrho : 0 < rho) (hnu : 0 < nu) (Om Omd : Set E3) : 0 ≤ productCoefficient mu0 eta rho nu CC Om Omd := by
  have := decayEigenvalue_nonneg Om
  unfold productCoefficient
  positivity

/-- **Theorem 1(b), equation (cowling_amgm).** A steady dynamo that matches the zonal multipoles `g` obeys
`Φ_Ω + Φ_ν ≥ Φ_min[g; (μ₀η)⁻¹, Ω] + 2 √K₁ ‖∇ψ‖_{L²}`, with `K₁` the coefficient of (cowling_prodPhi). -/
theorem theorem_1b_steady_power {ι : Type*} {mu0 eta aa rho nu C1 : ℝ} (hTa : TalentiInequality)
    (hm0 : 0 < mu0) (he : 0 < eta) (hrho : 0 < rho) (hnu : 0 < nu) (hC1 : 0 ≤ C1) {Om Omfl Omd : Set E3}
    (hO : IsOpen Om) (hb : Bornology.IsBounded Om) (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om)
    (hfl : Omfl ⊆ Om) (hdf : Omd ⊆ Omfl) (hflm : MeasurableSet Omfl) (hdm : MeasurableSet Omd)
    (hflax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Omfl ↔ xx ∈ Omfl)
    (hdax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Omd ↔ xx ∈ Omd) {uu BB EE : E3 → E3} {JJ : L2V Om}
    (hS : InductionAt mu0 Om Omfl (fun _ => eta) uu BB 0 EE JJ)
    (hsupp : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, xx ∉ Omd → nonaxisymmetric uu xx = 0)
    {GG : GradField} (hG : ∀ ii jj, MemLp (fun xx => GG xx ii jj) 2 (volume.restrict Omfl))
    (hKS : eLpNorm (nonaxisymmetric uu) 6 (volume.restrict Omd)
      ≤ ENNReal.ofReal C1 * eLpNorm (strainNorm (nonaxisymmetricTensor GG)) 2 (volume.restrict Omd))
    (SS : MultipoleFamily ι)
    (hz : ∀ al, ∀ tt : ℝ, ∀ xx, realPoly (SS.poly al) (rotZ tt xx) = realPoly (SS.poly al) xx)
    (gg : ι → ℝ) (hJ : JJ ∈ admissible mu0 aa Om SS gg) :
    (⨅ KK ∈ admissible mu0 aa Om SS gg, ohmic Om (fun _ => (mu0 * eta)⁻¹) KK)
        + ENNReal.ofReal (2 * Real.sqrt (productCoefficient mu0 eta rho nu C1 Om Omd)
          * Real.sqrt (∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2))
      ≤ ohmic Om (fun _ => (mu0 * eta)⁻¹) JJ + viscous rho nu Omfl GG := by
  have hpsi : Continuous (poloidalFlux BB) := (contDiff_poloidalFlux hS.field_cont hS.field.gauss).continuous
  have hpsiL : MemLp (poloidalFlux BB) 2 (volume.restrict Om) := by
    have hfin : IsFiniteMeasure ((volume : Measure E3).restrict Om) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
    obtain ⟨CC, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hpsi.continuousOn
    refine MemLp.of_bound hpsi.aestronglyMeasurable CC ?_
    filter_upwards [ae_restrict_mem hO.measurableSet] with xx hx using hC xx (subset_closure hx)
  have hD : CowlingDynamo mu0 eta Om Omfl Omd (fun _ => uu) (fun _ => BB) (fun _ => 0) (fun _ => EE)
      (fun _ => JJ) := {
    mu0_pos := hm0
    eta_pos := he
    isOpen := hO
    bounded := hb
    axisymmetric := hax
    fluid_subset := hfl
    support_subset := hdf.trans hfl
    support_meas := hdm
    support_axisymmetric := hdax
    at_time := .of_forall fun _ _ => hS
    support := .of_forall fun _ _ => hsupp
    path := by
      refine ⟨fun _ => hpsiL.toLp _, fun _ => 0, fun _ _ => hpsiL.coeFn_toLp, .of_forall fun _ _ => ?_,
        fun TT _ => ⟨intervalIntegrable_const, by simp⟩⟩
      rw [poloidalFlux_zero]
      exact Lp.coeFn_zero ℝ 2 _ }
  have hprod := theorem_1b_product hTa hD (CC := ∫ xx in Om, poloidalFlux BB xx ^ 2) (fun _ _ => le_rfl)
    hrho hnu hC1 (GG := fun _ => nonaxisymmetricTensor GG) (.of_forall fun _ _ => hKS)
    tendsto_natCast_atTop_atTop (isTimeAverage_const _) (isTimeAverage_const _)
  have hag := amgm_ennreal (productCoefficient_nonneg hm0 he hrho hnu Om Omd)
    (integral_nonneg fun xx => by positivity) hprod
  have hsplit := zonal_ohmic_split (inv_pos.2 (mul_pos hm0 he)) hO hb hax SS hz gg hJ
  have hvis : viscous rho nu Omd (nonaxisymmetricTensor GG) ≤ viscous rho nu Omfl GG := by
    refine le_trans ?_ (viscous_nonaxisymmetric_le (by positivity) hflm hflax hG)
    unfold viscous
    gcongr
  calc _ ≤ (⨅ KK ∈ admissible mu0 aa Om SS gg, ohmic Om (fun _ => (mu0 * eta)⁻¹) KK)
        + (ohmic Om (fun _ => (mu0 * eta)⁻¹) (nonaxisymmetric JJ)
          + viscous rho nu Omd (nonaxisymmetricTensor GG)) := add_le_add_right hag _
    _ = ((⨅ KK ∈ admissible mu0 aa Om SS gg, ohmic Om (fun _ => (mu0 * eta)⁻¹) KK)
        + ohmic Om (fun _ => (mu0 * eta)⁻¹) (nonaxisymmetric JJ))
          + viscous rho nu Omd (nonaxisymmetricTensor GG) := (add_assoc _ _ _).symm
    _ ≤ _ := add_le_add hsplit hvis

end DynamoLaws
