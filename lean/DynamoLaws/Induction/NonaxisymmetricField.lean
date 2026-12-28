-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.FluxGradient

/-!
# The azimuthal average of a field and of its current
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal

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

private lemma curl_apply_0 (FF : E3 → E3) (xx : E3) :
    curl FF xx 0 = (fderiv ℝ FF xx (basisVec 1)) 2 - (fderiv ℝ FF xx (basisVec 2)) 1 := rfl

private lemma curl_apply_1 (FF : E3 → E3) (xx : E3) :
    curl FF xx 1 = (fderiv ℝ FF xx (basisVec 2)) 0 - (fderiv ℝ FF xx (basisVec 0)) 2 := rfl

private lemma curl_apply_2 (FF : E3 → E3) (xx : E3) :
    curl FF xx 2 = (fderiv ℝ FF xx (basisVec 0)) 1 - (fderiv ℝ FF xx (basisVec 1)) 0 := rfl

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

private def curlL (L : E3 →L[ℝ] E3) : E3 :=
  !₂[(L (basisVec 1)) 2 - (L (basisVec 2)) 1,
    (L (basisVec 2)) 0 - (L (basisVec 0)) 2,
    (L (basisVec 0)) 1 - (L (basisVec 1)) 0]

private lemma curlL_apply_0 (L : E3 →L[ℝ] E3) :
    curlL L 0 = (L (basisVec 1)) 2 - (L (basisVec 2)) 1 := rfl

private lemma curlL_apply_1 (L : E3 →L[ℝ] E3) :
    curlL L 1 = (L (basisVec 2)) 0 - (L (basisVec 0)) 2 := rfl

private lemma curlL_apply_2 (L : E3 →L[ℝ] E3) :
    curlL L 2 = (L (basisVec 0)) 1 - (L (basisVec 1)) 0 := rfl

private lemma inner_curlL_cross (L : E3 →L[ℝ] E3) (a b : E3) :
    ⟪curlL L, cross a b⟫ = ⟪L a, b⟫ - ⟪L b, a⟫ := by
  have hLa : L a = a 0 • L (basisVec 0) + a 1 • L (basisVec 1) + a 2 • L (basisVec 2) := by
    conv_lhs => rw [E3_decomp a]
    simp only [map_add, map_smul]
  have hLb : L b = b 0 • L (basisVec 0) + b 1 • L (basisVec 1) + b 2 • L (basisVec 2) := by
    conv_lhs => rw [E3_decomp b]
    simp only [map_add, map_smul]
  rw [hLa, hLb, E3_inner, E3_inner, E3_inner]
  simp [curlL_apply_0, curlL_apply_1, curlL_apply_2,
    cross_apply_0, cross_apply_1, cross_apply_2]
  ring

private lemma curl_comp_rotZ {Ph : E3 → E3} (hPh : ContDiff ℝ 1 Ph) (tt : ℝ) (xx : E3) :
    curl (fun yy => rotZ tt (Ph (rotZ (-tt) yy))) xx = rotZ tt (curl Ph (rotZ (-tt) xx)) := by
  have hd : HasFDerivAt Ph (fderiv ℝ Ph (rotZ (-tt) xx)) (rotZ (-tt) xx) :=
    (hPh.differentiable one_ne_zero (rotZ (-tt) xx)).hasFDerivAt
  have hcomp : HasFDerivAt (fun yy => rotZ tt (Ph (rotZ (-tt) yy)))
      (((rotZCLM tt).comp (fderiv ℝ Ph (rotZ (-tt) xx))).comp (rotZCLM (-tt))) xx :=
    ((rotZCLM tt).hasFDerivAt.comp (rotZ (-tt) xx) hd).comp xx (rotZCLM (-tt)).hasFDerivAt
  have hfd : fderiv ℝ (fun yy => rotZ tt (Ph (rotZ (-tt) yy))) xx =
      ((rotZCLM tt).comp (fderiv ℝ Ph (rotZ (-tt) xx))).comp (rotZCLM (-tt)) :=
    hcomp.fderiv
  change curlL (fderiv ℝ (fun yy => rotZ tt (Ph (rotZ (-tt) yy))) xx) =
    rotZ tt (curlL (fderiv ℝ Ph (rotZ (-tt) xx)))
  rw [hfd]
  set L := fderiv ℝ Ph (rotZ (-tt) xx)
  have hkey : ∀ a b : E3,
      ⟪curlL (((rotZCLM tt).comp L).comp (rotZCLM (-tt))), cross a b⟫ =
        ⟪rotZ tt (curlL L), cross a b⟫ := fun a b => by
    rw [inner_curlL_cross]
    simp only [ContinuousLinearMap.comp_apply, rotZCLM_apply]
    rw [← inner_rotZ (-tt) (rotZ tt (L (rotZ (-tt) a))) b, rotZ_neg_rotZ,
        ← inner_rotZ (-tt) (rotZ tt (L (rotZ (-tt) b))) a, rotZ_neg_rotZ,
        ← inner_curlL_cross, ← rotZ_cross, ← inner_rotZ tt (curlL L), rotZ_rotZ_neg]
  have hc0 : cross (basisVec 1) (basisVec 2) = basisVec 0 := by
    apply E3_ext <;> simp [cross_apply_0, cross_apply_1, cross_apply_2, basisVec_apply]
  have hc1 : cross (basisVec 2) (basisVec 0) = basisVec 1 := by
    apply E3_ext <;> simp [cross_apply_0, cross_apply_1, cross_apply_2, basisVec_apply]
  have hc2 : cross (basisVec 0) (basisVec 1) = basisVec 2 := by
    apply E3_ext <;> simp [cross_apply_0, cross_apply_1, cross_apply_2, basisVec_apply]
  apply E3_ext
  · rw [E3_coord_eq_inner 0, E3_coord_eq_inner 0, ← hc0]; exact hkey (basisVec 1) (basisVec 2)
  · rw [E3_coord_eq_inner 1, E3_coord_eq_inner 1, ← hc1]; exact hkey (basisVec 2) (basisVec 0)
  · rw [E3_coord_eq_inner 2, E3_coord_eq_inner 2, ← hc2]; exact hkey (basisVec 0) (basisVec 1)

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

private lemma continuous_curl {Ph : E3 → E3} (hPh : ContDiff ℝ 1 Ph) :
    Continuous (curl Ph) := by
  have hfd : Continuous (fderiv ℝ Ph) := hPh.continuous_fderiv (by simp)
  have hc : ∀ i j : Fin 3, Continuous (fun xx => fderiv ℝ Ph xx (basisVec i) j) := fun i j =>
    (continuous_E3_coord j).comp (hfd.clm_apply continuous_const)
  have heq : curl Ph = fun xx =>
      (fderiv ℝ Ph xx (basisVec 1) 2 - fderiv ℝ Ph xx (basisVec 2) 1) • basisVec 0 +
      (fderiv ℝ Ph xx (basisVec 2) 0 - fderiv ℝ Ph xx (basisVec 0) 2) • basisVec 1 +
      (fderiv ℝ Ph xx (basisVec 0) 1 - fderiv ℝ Ph xx (basisVec 1) 0) • basisVec 2 := by
    funext xx
    rw [E3_decomp (curl Ph xx), curl_apply_0, curl_apply_1, curl_apply_2]
  rw [heq]
  exact ((((hc 1 2).sub (hc 2 1)).smul continuous_const).add
    (((hc 2 0).sub (hc 0 2)).smul continuous_const)).add
    (((hc 0 1).sub (hc 1 0)).smul continuous_const)

private lemma hasCompactSupport_curl {Ph : E3 → E3} (hPh_cs : HasCompactSupport Ph) :
    HasCompactSupport (curl Ph) := by
  refine HasCompactSupport.of_support_subset_isCompact hPh_cs ?_
  intro xx hxx
  by_contra hnot
  have hev : Ph =ᶠ[𝓝 xx] fun _ => (0 : E3) :=
    Filter.mem_of_superset ((isClosed_tsupport Ph).isOpen_compl.mem_nhds hnot) fun yy hyy => by
      by_contra hne
      exact hyy (subset_tsupport Ph hne)
  have hfd : fderiv ℝ Ph xx = 0 :=
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : E3) xx).congr_of_eventuallyEq hev).fderiv
  apply hxx
  apply E3_ext <;> simp [curl_apply_0, curl_apply_1, curl_apply_2, hfd]

private lemma hasCompactSupport_gradient {ph : E3 → ℝ} (hph_cs : HasCompactSupport ph) :
    HasCompactSupport (gradient ph) := by
  refine HasCompactSupport.of_support_subset_isCompact hph_cs ?_
  intro xx hxx
  by_contra hnot
  have hev : ph =ᶠ[𝓝 xx] fun _ => (0 : ℝ) :=
    Filter.mem_of_superset ((isClosed_tsupport ph).isOpen_compl.mem_nhds hnot) fun yy hyy => by
      by_contra hne
      exact hyy (subset_tsupport ph hne)
  have hfd : HasFDerivAt ph (0 : E3 →L[ℝ] ℝ) xx :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) xx).congr_of_eventuallyEq hev
  have hgr : HasGradientAt ph 0 xx := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hfd
  exact hxx hgr.gradient

private lemma hasCompactSupport_comp_rotZ {E : Type*} [Zero E] {f : E3 → E}
    (hf : HasCompactSupport f) (tt : ℝ) :
    HasCompactSupport (fun xx => f (rotZ (-tt) xx)) := by
  refine HasCompactSupport.of_support_subset_isCompact (hf.image (continuous_rotZ_right tt)) ?_
  intro xx hxx
  exact ⟨rotZ (-tt) xx, subset_tsupport f hxx, rotZ_rotZ_neg tt xx⟩

private lemma hasCompactSupport_rotZ_conj {Ph : E3 → E3}
    (hPh : HasCompactSupport Ph) (tt : ℝ) :
    HasCompactSupport (fun xx => rotZ tt (Ph (rotZ (-tt) xx))) := by
  refine HasCompactSupport.of_support_subset_isCompact (hPh.image (continuous_rotZ_right tt)) ?_
  intro xx hxx
  have hne : Ph (rotZ (-tt) xx) ≠ 0 := by
    intro h0
    apply hxx
    simp [h0, rotZ_zero_vec]
  exact ⟨rotZ (-tt) xx, subset_tsupport Ph hne, rotZ_rotZ_neg tt xx⟩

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

private lemma integral_axMeanField_inner_continuous {BB Psi : E3 → E3}
    (hB : Continuous BB) (hPsi : Continuous Psi) (hPsi_cs : HasCompactSupport Psi) :
    ∫ xx, ⟪axMeanField BB xx, Psi xx⟫ =
      (2 * Real.pi)⁻¹ * ∫ tt in Ioc (0 : ℝ) (2 * Real.pi),
        ∫ xx, ⟪BB xx, rotZ tt (Psi (rotZ (-tt) xx))⟫ := by
  let μ_t : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let H : ℝ × E3 → ℝ := fun p => ⟪rotZ (-p.1) (BB (rotZ p.1 p.2)), Psi p.2⟫
  have hH_cont : Continuous H :=
    (continuous_rotZ.comp (continuous_fst.neg.prodMk (hB.comp continuous_rotZ))).inner
      (hPsi.comp continuous_snd)
  have hH_int : Integrable H (μ_t.prod (volume : Measure E3)) := by
    let S : Set (ℝ × E3) := Ioc (0 : ℝ) (2 * Real.pi) ×ˢ tsupport Psi
    let K : Set (ℝ × E3) := Icc (0 : ℝ) (2 * Real.pi) ×ˢ tsupport Psi
    let T : Set (ℝ × E3) := Ioc (0 : ℝ) (2 * Real.pi) ×ˢ (univ : Set E3)
    have hS_meas : MeasurableSet S := measurableSet_Ioc.prod (isClosed_tsupport Psi).measurableSet
    have hT_meas : MeasurableSet T := measurableSet_Ioc.prod MeasurableSet.univ
    have hK : IsCompact K := isCompact_Icc.prod hPsi_cs
    have hH_S : IntegrableOn H S volume :=
      (hH_cont.continuousOn.integrableOn_compact hK).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
    have hInd : Integrable (S.indicator H) ((volume : Measure (ℝ × E3)).restrict T) :=
      ((integrable_indicator_iff hS_meas).2 hH_S).restrict
    have hHT : Integrable H ((volume : Measure (ℝ × E3)).restrict T) := by
      refine hInd.congr (ae_restrict_of_forall_mem hT_meas fun p hp => ?_)
      simp only [Set.indicator]
      split_ifs with hmem
      · rfl
      · have hp2 : p.2 ∉ tsupport Psi := fun h => hmem ⟨hp.1, h⟩
        have hzero : Psi p.2 = 0 := by
          by_contra hne
          exact hp2 (subset_tsupport Psi hne)
        simp [H, hzero]
    have hprod_eq : (volume : Measure (ℝ × E3)).restrict T = μ_t.prod (volume : Measure E3) := by
      change ((volume : Measure ℝ).prod (volume : Measure E3)).restrict
        (Ioc (0 : ℝ) (2 * Real.pi) ×ˢ (univ : Set E3)) =
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume : Measure E3)
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rwa [hprod_eq] at hHT
  have hpt : ∀ xx : E3, ⟪axMeanField BB xx, Psi xx⟫ =
      (2 * Real.pi)⁻¹ * ∫ tt, H (tt, xx) ∂μ_t := fun xx => by
    have hslice_cont : Continuous (fun tt : ℝ => rotZ (-tt) (BB (rotZ tt xx))) :=
      continuous_rotZ.comp
        (continuous_id.neg.prodMk
          (hB.comp (continuous_rotZ.comp (continuous_id.prodMk continuous_const))))
    have hslice_int : Integrable (fun tt : ℝ => rotZ (-tt) (BB (rotZ tt xx))) μ_t :=
      (hslice_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    simp only [axMeanField, intervalIntegral.integral_of_le hpi, real_inner_smul_left]
    rw [inner_integral_left hslice_int (Psi xx)]
  simp_rw [hpt]
  rw [integral_const_mul, ← integral_integral_swap hH_int]
  congr 1
  congr 1
  funext tt
  have hsub : (fun xx : E3 => H (tt, xx)) =
      fun xx => ⟪BB (rotZ tt xx), rotZ tt (Psi (rotZ (-tt) (rotZ tt xx)))⟫ := by
    funext xx
    simp only [H, inner_rotZ_neg_left, rotZ_neg_rotZ]
  rw [hsub]
  exact integral_rotZ tt (fun yy => ⟪BB yy, rotZ tt (Psi (rotZ (-tt) yy))⟫)

private lemma integral_axMeanField_inner_integrableOn {Om : Set E3} (hO : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {JJ Ph : E3 → E3}
    (hJ : IntegrableOn JJ Om) (hPh : Continuous Ph) (hPh_cs : HasCompactSupport Ph) :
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
  obtain ⟨C, hC⟩ := hPh_cs.exists_bound_of_continuousOn hPh.continuousOn
  let M : ℝ := max C 0
  have hM : ∀ xx : E3, ‖Ph xx‖ ≤ M := fun xx => by
    by_cases hx : xx ∈ tsupport Ph
    · exact le_trans (hC xx hx) (le_max_left C 0)
    · have h0 : Ph xx = 0 := by
        by_contra hne
        exact hx (subset_tsupport Ph hne)
      rw [h0, norm_zero]
      exact le_max_right C 0
  let H : ℝ × E3 → ℝ := fun p => ⟪G p, Ph p.2⟫
  have hH_aesm : AEStronglyMeasurable H (μ_t.prod μ_x) :=
    continuous_inner.comp_aestronglyMeasurable
      (hG_aesm.prodMk (hPh.comp continuous_snd).aestronglyMeasurable)
  have hH_int : Integrable H (μ_t.prod μ_x) := by
    refine (hG_int.norm.const_mul M).mono' hH_aesm (Eventually.of_forall fun p => ?_)
    calc ‖H p‖
        ≤ ‖G p‖ * ‖Ph p.2‖ := norm_inner_le_norm (G p) (Ph p.2)
      _ ≤ ‖G p‖ * M := mul_le_mul_of_nonneg_left (hM p.2) (norm_nonneg _)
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

private lemma memLp_axMeanField {Om : Set E3} (hO : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {FF : E3 → E3}
    (hF : MemLp FF 2 (volume.restrict Om)) :
    MemLp (axMeanField FF) 2 (volume.restrict Om) ∧
    ∀ᵐ xx ∂volume.restrict Om,
      Integrable (fun tt => rotZ (-tt) (FF (rotZ tt xx)))
        (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
  let μ_t : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let μ_x : Measure E3 := volume.restrict Om
  have : IsFiniteMeasure μ_t :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_le : (0 : ℝ) ≤ 2 * Real.pi := hpi_pos.le
  obtain ⟨G1, hG1_sm, hG_ae⟩ := aestronglyMeasurable_rotZProd hO hax hF.aestronglyMeasurable
  have hG_ae_swap :
      (fun p : E3 × ℝ => rotZ (-p.2) (FF (rotZ p.2 p.1))) =ᵐ[μ_x.prod μ_t]
        (fun p : E3 × ℝ => G1 (p.2, p.1)) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hG_ae
  have hG_ae_slice : ∀ᵐ xx ∂μ_x, ∀ᵐ tt ∂μ_t,
      rotZ (-tt) (FF (rotZ tt xx)) = G1 (tt, xx) :=
    Measure.ae_ae_of_ae_prod hG_ae_swap
  have hFbar_ae : axMeanField FF =ᵐ[μ_x]
      fun xx => (2 * Real.pi)⁻¹ • ∫ tt, G1 (tt, xx) ∂μ_t := by
    filter_upwards [hG_ae_slice] with xx hxx
    simp only [axMeanField, intervalIntegral.integral_of_le hpi_le]
    congr 1
    exact integral_congr_ae hxx
  have hG1_int_sm : StronglyMeasurable (fun xx : E3 => ∫ tt, G1 (tt, xx) ∂μ_t) :=
    hG1_sm.integral_prod_left'
  have hFbar_aesm : AEStronglyMeasurable (axMeanField FF) μ_x :=
    ((continuous_const_smul (2 * Real.pi)⁻¹).comp_stronglyMeasurable
      hG1_int_sm).aestronglyMeasurable.congr hFbar_ae.symm
  have hF_sq : Integrable (fun xx => ‖FF xx‖ ^ 2) μ_x :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hΦ : MeasurePreserving rotZProd (μ_t.prod μ_x) (μ_t.prod μ_x) :=
    measurePreserving_rotZProd (measurePreserving_rotZ_restrict hO hax) μ_t
  have hS0 : Integrable (fun p : ℝ × E3 => ‖FF p.2‖ ^ 2) (μ_t.prod μ_x) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hF_sq
  have hS_int : Integrable (fun p : ℝ × E3 => ‖FF (rotZ p.1 p.2)‖ ^ 2) (μ_t.prod μ_x) :=
    (hΦ.integrable_comp_emb rotZProd.measurableEmbedding).2 hS0
  have hS_slice : ∀ᵐ xx ∂μ_x, Integrable (fun tt => ‖FF (rotZ tt xx)‖ ^ 2) μ_t :=
    hS_int.swap.prod_right_ae
  have hslice_int : ∀ᵐ xx ∂μ_x, Integrable (fun tt => rotZ (-tt) (FF (rotZ tt xx))) μ_t := by
    filter_upwards [hG_ae_slice, hS_slice] with xx hxx_ae hxx_sq
    have hsm : StronglyMeasurable (fun tt : ℝ => G1 (tt, xx)) :=
      hG1_sm.comp_measurable (measurable_id.prodMk measurable_const)
    have haesm : AEStronglyMeasurable (fun tt => rotZ (-tt) (FF (rotZ tt xx))) μ_t :=
      hsm.aestronglyMeasurable.congr (Filter.EventuallyEq.symm hxx_ae)
    refine ((integrable_const (1 : ℝ)).fun_add hxx_sq).mono' haesm (Eventually.of_forall fun tt => ?_)
    rw [norm_rotZ]
    nlinarith [sq_nonneg (‖FF (rotZ tt xx)‖ - 1)]
  have hbound : ∀ᵐ xx ∂μ_x,
      ‖‖axMeanField FF xx‖ ^ 2‖ ≤ (2 * Real.pi)⁻¹ * ∫ tt, ‖FF (rotZ tt xx)‖ ^ 2 ∂μ_t := by
    filter_upwards [hslice_int, hS_slice] with xx hxx_int hxx_sq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    let f : ℝ → ℝ := fun tt => ‖FF (rotZ tt xx)‖
    have hf_int : Integrable f μ_t := by
      simpa only [f, norm_rotZ] using hxx_int.norm
    let c : ℝ := (2 * Real.pi)⁻¹ * ∫ tt, f tt ∂μ_t
    have hnorm_le : ‖axMeanField FF xx‖ ≤ c := by
      simp only [axMeanField, intervalIntegral.integral_of_le hpi_le, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpi_pos)]
      dsimp only [c]
      gcongr
      calc ‖∫ tt, rotZ (-tt) (FF (rotZ tt xx)) ∂μ_t‖
          ≤ ∫ tt, ‖rotZ (-tt) (FF (rotZ tt xx))‖ ∂μ_t := norm_integral_le_integral_norm _
        _ = ∫ tt, f tt ∂μ_t := by congr 1; funext tt; exact norm_rotZ (-tt) _
    have hquad : 0 ≤ ∫ tt, (f tt ^ 2 - (2 * c) * f tt + c ^ 2) ∂μ_t :=
      integral_nonneg fun tt => by
        simp only [Pi.zero_apply]
        nlinarith [sq_nonneg (f tt - c)]
    have hconst_int : ∫ _ : ℝ, (c ^ 2) ∂μ_t = (2 * Real.pi) * c ^ 2 := by
      rw [← intervalIntegral.integral_of_le hpi_le, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
    have hdiff : Integrable (fun tt => f tt ^ 2 - (2 * c) * f tt) μ_t :=
      hxx_sq.sub (hf_int.const_mul (2 * c))
    rw [integral_add hdiff (integrable_const _),
        integral_sub hxx_sq (hf_int.const_mul (2 * c)), integral_const_mul, hconst_int] at hquad
    have hmul : (2 * Real.pi) * c = ∫ tt, f tt ∂μ_t := by
      dsimp only [c]
      rw [← mul_assoc, mul_inv_cancel₀ hpi_pos.ne', one_mul]
    have h1 : (2 * Real.pi) * c ^ 2 ≤ ∫ tt, f tt ^ 2 ∂μ_t := by
      have hq : 0 ≤ (∫ tt, f tt ^ 2 ∂μ_t) - (2 * c) * (∫ tt, f tt ∂μ_t) + (2 * Real.pi) * c ^ 2 :=
        hquad
      rw [← hmul] at hq
      linarith [hq, (by ring : (2 * c) * ((2 * Real.pi) * c) = 2 * ((2 * Real.pi) * c ^ 2))]
    have h2 : c ^ 2 ≤ (2 * Real.pi)⁻¹ * ∫ tt, f tt ^ 2 ∂μ_t := by
      have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hpi_le)
      rwa [← mul_assoc, inv_mul_cancel₀ hpi_pos.ne', one_mul] at h3
    nlinarith [norm_nonneg (axMeanField FF xx)]
  have hdom : Integrable (fun xx => (2 * Real.pi)⁻¹ * ∫ tt, ‖FF (rotZ tt xx)‖ ^ 2 ∂μ_t) μ_x :=
    hS_int.integral_prod_right.const_mul (2 * Real.pi)⁻¹
  have hFbar_sq_aesm : AEStronglyMeasurable (fun xx => ‖axMeanField FF xx‖ ^ 2) μ_x :=
    (continuous_pow 2).comp_aestronglyMeasurable hFbar_aesm.norm
  have hFbar_sq_int : Integrable (fun xx => ‖axMeanField FF xx‖ ^ 2) μ_x :=
    hdom.mono' hFbar_sq_aesm hbound
  exact ⟨(memLp_two_iff_integrable_sq_norm hFbar_aesm).2 hFbar_sq_int, hslice_int⟩

private lemma integrable_rho_inner {Om : Set E3} {UU VV : E3 → E3}
    (hU : MemLp UU 2 (volume.restrict Om)) (hV : MemLp VV 2 (volume.restrict Om))
    {rho : E3 → ℝ} (hr : Measurable rho) {CC : ℝ} (hC : ∀ xx, |rho xx| ≤ CC) :
    Integrable (fun xx => rho xx * ⟪UU xx, VV xx⟫) (volume.restrict Om) := by
  let μ_x : Measure E3 := volume.restrict Om
  have hU_sq : Integrable (fun xx => ‖UU xx‖ ^ 2) μ_x :=
    (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).1 hU
  have hV_sq : Integrable (fun xx => ‖VV xx‖ ^ 2) μ_x :=
    (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).1 hV
  have hInner_aesm : AEStronglyMeasurable (fun xx => ⟪UU xx, VV xx⟫) μ_x :=
    continuous_inner.comp_aestronglyMeasurable
      (hU.aestronglyMeasurable.prodMk hV.aestronglyMeasurable)
  have hInner_int : Integrable (fun xx => ⟪UU xx, VV xx⟫) μ_x := by
    refine ((hU_sq.fun_add hV_sq).div_const 2).mono' hInner_aesm (Eventually.of_forall fun xx => ?_)
    have h1 : ‖⟪UU xx, VV xx⟫‖ ≤ ‖UU xx‖ * ‖VV xx‖ := norm_inner_le_norm (UU xx) (VV xx)
    nlinarith [sq_nonneg (‖UU xx‖ - ‖VV xx‖)]
  have hProd_aesm : AEStronglyMeasurable (fun xx => rho xx * ⟪UU xx, VV xx⟫) μ_x :=
    continuous_mul.comp_aestronglyMeasurable
      (hr.aestronglyMeasurable.prodMk hInner_aesm)
  refine (hInner_int.norm.const_mul CC).mono' hProd_aesm (Eventually.of_forall fun xx => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC xx) (norm_nonneg _)

private lemma integral_rho_inner_eq_axMean {Om : Set E3} (hO : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {HH VV : E3 → E3}
    (hH : MemLp HH 2 (volume.restrict Om)) (hV : MemLp VV 2 (volume.restrict Om))
    (hVax : ∀ tt : ℝ, ∀ xx, VV (rotZ tt xx) = rotZ tt (VV xx)) {rho : E3 → ℝ}
    (hr : Measurable rho) (hrax : ∀ tt : ℝ, ∀ xx, rho (rotZ tt xx) = rho xx) {CC : ℝ}
    (hC : ∀ xx, |rho xx| ≤ CC) :
    ∫ xx in Om, rho xx * ⟪HH xx, VV xx⟫ =
      ∫ xx in Om, rho xx * ⟪axMeanField HH xx, VV xx⟫ := by
  let μ_t : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let μ_x : Measure E3 := volume.restrict Om
  have : IsFiniteMeasure μ_t :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_le : (0 : ℝ) ≤ 2 * Real.pi := hpi_pos.le
  have hf : Integrable (fun xx => rho xx * ⟪HH xx, VV xx⟫) μ_x :=
    integrable_rho_inner hH hV hr hC
  have hΦ : MeasurePreserving rotZProd (μ_t.prod μ_x) (μ_t.prod μ_x) :=
    measurePreserving_rotZProd (measurePreserving_rotZ_restrict hO hax) μ_t
  have hK0 : Integrable (fun p : ℝ × E3 => rho p.2 * ⟪HH p.2, VV p.2⟫) (μ_t.prod μ_x) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hf
  have hK : Integrable
      (fun p : ℝ × E3 => rho (rotZ p.1 p.2) * ⟪HH (rotZ p.1 p.2), VV (rotZ p.1 p.2)⟫)
      (μ_t.prod μ_x) :=
    (hΦ.integrable_comp_emb rotZProd.measurableEmbedding).2 hK0
  have hswap := integral_integral_swap
    (f := fun tt xx => rho (rotZ tt xx) * ⟪HH (rotZ tt xx), VV (rotZ tt xx)⟫) hK
  have hlhs : ∫ tt, ∫ xx, rho (rotZ tt xx) * ⟪HH (rotZ tt xx), VV (rotZ tt xx)⟫ ∂μ_x ∂μ_t =
      (2 * Real.pi) * ∫ xx, rho xx * ⟪HH xx, VV xx⟫ ∂μ_x := by
    have hin : ∀ tt : ℝ,
        ∫ xx, rho (rotZ tt xx) * ⟪HH (rotZ tt xx), VV (rotZ tt xx)⟫ ∂μ_x =
          ∫ xx, rho xx * ⟪HH xx, VV xx⟫ ∂μ_x := fun tt =>
      integral_rotZ_restrict hO hax tt (fun yy => rho yy * ⟪HH yy, VV yy⟫)
    simp_rw [hin]
    rw [← intervalIntegral.integral_of_le hpi_le, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  have hslice : ∀ᵐ xx ∂μ_x, Integrable (fun tt => rotZ (-tt) (HH (rotZ tt xx))) μ_t :=
    (memLp_axMeanField hO hax hH).2
  have hrhs : ∫ xx, ∫ tt, rho (rotZ tt xx) * ⟪HH (rotZ tt xx), VV (rotZ tt xx)⟫ ∂μ_t ∂μ_x =
      (2 * Real.pi) * ∫ xx, rho xx * ⟪axMeanField HH xx, VV xx⟫ ∂μ_x := by
    have hpt : (fun xx => ∫ tt, rho (rotZ tt xx) * ⟪HH (rotZ tt xx), VV (rotZ tt xx)⟫ ∂μ_t) =ᵐ[μ_x]
        fun xx => (2 * Real.pi) * (rho xx * ⟪axMeanField HH xx, VV xx⟫) := by
      filter_upwards [hslice] with xx hxx
      have hrew : (fun tt => rho (rotZ tt xx) * ⟪HH (rotZ tt xx), VV (rotZ tt xx)⟫) =
          fun tt => rho xx * ⟪rotZ (-tt) (HH (rotZ tt xx)), VV xx⟫ := by
        funext tt
        rw [hrax tt xx, hVax tt xx, ← inner_rotZ_neg_left]
      rw [hrew, integral_const_mul, ← inner_integral_left hxx (VV xx)]
      simp only [axMeanField, intervalIntegral.integral_of_le hpi_le, real_inner_smul_left]
      field_simp [hpi_pos.ne']
      rfl
    rw [integral_congr_ae hpt, integral_const_mul]
  exact mul_left_cancel₀ hpi_pos.ne' (by linarith [hswap, hlhs, hrhs])

/-- The azimuthal average of the field of a current is the field of the averaged current. -/
theorem isFieldOf_axMeanField {mu0 : ℝ} {Om : Set E3} (hO : MeasurableSet Om)
    (hb : Bornology.IsBounded Om) (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {JJ BB : E3 → E3}
    (hB : Continuous BB) (hJ : IntegrableOn JJ Om) (hF : IsFieldOf mu0 Om JJ BB) :
    IsFieldOf mu0 Om (axMeanField JJ) (axMeanField BB) := by
  refine ⟨(continuous_axMeanField hB).locallyIntegrable, ?_, ?_⟩
  · intro Ph hPh hPh_cs
    rw [integral_axMeanField_inner_continuous hB (continuous_curl hPh) (hasCompactSupport_curl hPh_cs),
        integral_axMeanField_inner_integrableOn hO hax hJ hPh.continuous hPh_cs]
    have hstep : ∀ tt : ℝ,
        ∫ xx, ⟪BB xx, rotZ tt (curl Ph (rotZ (-tt) xx))⟫ =
          mu0 * ∫ xx in Om, ⟪JJ xx, rotZ tt (Ph (rotZ (-tt) xx))⟫ := fun tt => by
      have hPh_t_cd : ContDiff ℝ 1 (fun yy => rotZ tt (Ph (rotZ (-tt) yy))) :=
        (rotZCLM tt).contDiff.comp (hPh.comp (rotZCLM (-tt)).contDiff)
      have hPh_t_cs : HasCompactSupport (fun yy => rotZ tt (Ph (rotZ (-tt) yy))) :=
        hasCompactSupport_rotZ_conj hPh_cs tt
      have hcurl_eq : (fun xx => ⟪BB xx, rotZ tt (curl Ph (rotZ (-tt) xx))⟫) =
          fun xx => ⟪BB xx, curl (fun yy => rotZ tt (Ph (rotZ (-tt) yy))) xx⟫ := by
        funext xx
        rw [curl_comp_rotZ hPh tt xx]
      rw [hcurl_eq]
      exact hF.ampere _ hPh_t_cd hPh_t_cs
    simp_rw [hstep, integral_const_mul]
    ring
  · intro ph hph hph_cs
    rw [integral_axMeanField_inner_continuous hB (continuous_gradient hph)
      (hasCompactSupport_gradient hph_cs)]
    have hstep : ∀ tt : ℝ,
        ∫ xx, ⟪BB xx, rotZ tt (gradient ph (rotZ (-tt) xx))⟫ = 0 := fun tt => by
      have hph_t_cd : ContDiff ℝ 1 (fun yy => ph (rotZ (-tt) yy)) :=
        hph.comp (rotZCLM (-tt)).contDiff
      have hph_t_cs : HasCompactSupport (fun yy => ph (rotZ (-tt) yy)) :=
        hasCompactSupport_comp_rotZ hph_cs tt
      have hgrad_eq : (fun xx => ⟪BB xx, rotZ tt (gradient ph (rotZ (-tt) xx))⟫) =
          fun xx => ⟪BB xx, gradient (fun yy => ph (rotZ (-tt) yy)) xx⟫ := by
        funext xx
        rw [gradient_comp_rotZ hph tt xx]
      rw [hgrad_eq]
      exact hF.gauss _ hph_t_cd hph_t_cs
    simp_rw [hstep, integral_zero, mul_zero]

/-- The azimuthal average is an orthogonal projection in `L²(Ω)`: `F̄` and `F - F̄` lie in `L²(Ω)`,
and `∫ ρ F·G = ∫ ρ F̄·Ḡ + ∫ ρ F'·G'` for axisymmetric bounded weights. -/
theorem integral_axMean_orthogonal {Om : Set E3} (hO : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {FF GG : E3 → E3}
    (hF : MemLp FF 2 (volume.restrict Om)) (hG : MemLp GG 2 (volume.restrict Om)) {rho : E3 → ℝ}
    (hr : Measurable rho) (hrax : ∀ tt : ℝ, ∀ xx, rho (rotZ tt xx) = rho xx) {CC : ℝ}
    (hC : ∀ xx, |rho xx| ≤ CC) :
    MemLp (axMeanField FF) 2 (volume.restrict Om) ∧
    MemLp (fun xx => FF xx - axMeanField FF xx) 2 (volume.restrict Om) ∧
    ∫ xx in Om, rho xx * ⟪FF xx, GG xx⟫
      = (∫ xx in Om, rho xx * ⟪axMeanField FF xx, axMeanField GG xx⟫)
        + ∫ xx in Om, rho xx * ⟪FF xx - axMeanField FF xx, GG xx - axMeanField GG xx⟫ := by
  have hFbar : MemLp (axMeanField FF) 2 (volume.restrict Om) := (memLp_axMeanField hO hax hF).1
  have hGbar : MemLp (axMeanField GG) 2 (volume.restrict Om) := (memLp_axMeanField hO hax hG).1
  refine ⟨hFbar, hF.sub hFbar, ?_⟩
  have h1 : ∫ xx in Om, rho xx * ⟪FF xx, axMeanField GG xx⟫ =
      ∫ xx in Om, rho xx * ⟪axMeanField FF xx, axMeanField GG xx⟫ :=
    integral_rho_inner_eq_axMean hO hax hF hGbar (axMeanField_rotZ GG) hr hrax hC
  have h2 : ∫ xx in Om, rho xx * ⟪GG xx, axMeanField FF xx⟫ =
      ∫ xx in Om, rho xx * ⟪axMeanField GG xx, axMeanField FF xx⟫ :=
    integral_rho_inner_eq_axMean hO hax hG hFbar (axMeanField_rotZ FF) hr hrax hC
  have h2' : ∫ xx in Om, rho xx * ⟪axMeanField FF xx, GG xx⟫ =
      ∫ xx in Om, rho xx * ⟪axMeanField FF xx, axMeanField GG xx⟫ := by
    calc ∫ xx in Om, rho xx * ⟪axMeanField FF xx, GG xx⟫
        = ∫ xx in Om, rho xx * ⟪GG xx, axMeanField FF xx⟫ := by
          congr 1; funext xx; rw [real_inner_comm]
      _ = ∫ xx in Om, rho xx * ⟪axMeanField GG xx, axMeanField FF xx⟫ := h2
      _ = ∫ xx in Om, rho xx * ⟪axMeanField FF xx, axMeanField GG xx⟫ := by
          congr 1; funext xx; rw [real_inner_comm]
  have h11 := integrable_rho_inner hF hG hr hC
  have h12 := integrable_rho_inner hF hGbar hr hC
  have h21 := integrable_rho_inner hFbar hG hr hC
  have h22 := integrable_rho_inner hFbar hGbar hr hC
  have hexp : (fun xx => rho xx * ⟪FF xx - axMeanField FF xx, GG xx - axMeanField GG xx⟫) =
      fun xx => ((rho xx * ⟪FF xx, GG xx⟫ - rho xx * ⟪FF xx, axMeanField GG xx⟫) -
        rho xx * ⟪axMeanField FF xx, GG xx⟫) +
        rho xx * ⟪axMeanField FF xx, axMeanField GG xx⟫ := by
    funext xx
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have hd1 : Integrable (fun xx => rho xx * ⟪FF xx, GG xx⟫ - rho xx * ⟪FF xx, axMeanField GG xx⟫)
      (volume.restrict Om) := h11.sub h12
  have hd2 : Integrable (fun xx => (rho xx * ⟪FF xx, GG xx⟫ - rho xx * ⟪FF xx, axMeanField GG xx⟫) -
      rho xx * ⟪axMeanField FF xx, GG xx⟫) (volume.restrict Om) := hd1.sub h21
  rw [hexp, integral_add hd2 h22, integral_sub hd1 h21, integral_sub h11 h12, h1, h2']
  ring

/-- The average of a field without azimuthal mean vanishes: `axMeanField (F - F̄) = 0`. -/
theorem axMeanField_sub_self {BB : E3 → E3} (hB : Continuous BB) :
    axMeanField (fun xx => BB xx - axMeanField BB xx) = 0 := by
  funext xx
  change (2 * Real.pi)⁻¹ • ∫ tt in (0 : ℝ)..2 * Real.pi,
    rotZ (-tt) (BB (rotZ tt xx) - axMeanField BB (rotZ tt xx)) = 0
  have hrew : (fun tt : ℝ => rotZ (-tt) (BB (rotZ tt xx) - axMeanField BB (rotZ tt xx))) =
      fun tt => rotZ (-tt) (BB (rotZ tt xx)) - axMeanField BB xx := by
    funext tt
    rw [rotZ_sub, axMeanField_rotZ, rotZ_neg_rotZ]
  have hint : IntervalIntegrable (fun tt : ℝ => rotZ (-tt) (BB (rotZ tt xx))) volume
      0 (2 * Real.pi) :=
    (continuous_rotZ.comp (continuous_id.neg.prodMk
      (hB.comp (continuous_rotZ.comp (continuous_id.prodMk continuous_const))))).intervalIntegrable
      _ _
  rw [hrew, intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero]
  simp only [axMeanField]
  rw [smul_smul, mul_inv_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_smul, sub_self, smul_zero]

end DynamoLaws
