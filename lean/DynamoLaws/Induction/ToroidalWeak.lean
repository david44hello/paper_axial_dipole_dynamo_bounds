-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.FluxGradient
public import DynamoLaws.Induction.WeakGradient

/-!
# The weak equation of `g = B̄_φ/s` away from the axis
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient ENNReal

/-! ### Coordinates, rotations and compact supports -/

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

/-! ### The averaging principle -/

attribute [local irreducible] rotZ cross

/-- Against an equivariant field only the azimuthal average counts. -/
private lemma integral_inner_axMean {Om : Set E3} (hO : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {FF VV : E3 → E3}
    (hF : IntegrableOn FF Om) (hV : AEStronglyMeasurable VV (volume.restrict Om))
    (hVax : ∀ tt : ℝ, ∀ xx, VV (rotZ tt xx) = rotZ tt (VV xx))
    (hFV : IntegrableOn (fun xx => ‖FF xx‖ * ‖VV xx‖) Om) :
    ∫ xx in Om, ⟪FF xx, VV xx⟫ = ∫ xx in Om, ⟪axMeanField FF xx, VV xx⟫ := by
  have e1 : ∀ tt : ℝ, ∫ xx in Om, ⟪rotZ (-tt) (FF (rotZ tt xx)), VV xx⟫ = ∫ xx in Om, ⟪FF xx, VV xx⟫ := by
    intro tt
    have h1 : (fun xx => ⟪rotZ (-tt) (FF (rotZ tt xx)), VV xx⟫)
        = fun xx => (fun yy => ⟪FF yy, VV yy⟫) (rotZ tt xx) := by
      funext xx
      simp only [inner_rotZ_neg_left, hVax]
    rw [h1]
    exact integral_rotZ_restrict hO hax tt (fun yy => ⟪FF yy, VV yy⟫)
  set mt : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)) with hmt
  set mx : Measure E3 := volume.restrict Om with hmx
  have hfin : IsFiniteMeasure mt :=
    ⟨by rw [hmt, Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hPhi : MeasurePreserving (fun pp : ℝ × E3 => (pp.1, rotZ pp.1 pp.2)) (mt.prod mx) (mt.prod mx) :=
    by exact measurePreserving_rotZProd (measurePreserving_rotZ_restrict hO hax) mt
  have hemb : MeasurableEmbedding (fun pp : ℝ × E3 => (pp.1, rotZ pp.1 pp.2)) :=
    by exact rotZProd.measurableEmbedding
  have hF2 : AEStronglyMeasurable (fun pp : ℝ × E3 => FF pp.2) (mt.prod mx) :=
    hF.aestronglyMeasurable.comp_snd
  have hF3 : AEStronglyMeasurable (fun pp : ℝ × E3 => FF (rotZ pp.1 pp.2)) (mt.prod mx) :=
    hF2.comp_quasiMeasurePreserving hPhi.quasiMeasurePreserving
  have hpr : AEStronglyMeasurable (fun pp : ℝ × E3 => (-pp.1, FF (rotZ pp.1 pp.2))) (mt.prod mx) :=
    continuous_fst.neg.aestronglyMeasurable.prodMk hF3
  have hGm : AEStronglyMeasurable (fun pp : ℝ × E3 => rotZ (-pp.1) (FF (rotZ pp.1 pp.2)))
      (mt.prod mx) := continuous_rotZ.comp_aestronglyMeasurable hpr
  have hFn : Integrable (fun pp : ℝ × E3 => ‖FF pp.2‖) (mt.prod mx) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hF.norm
  have hFr : Integrable (fun pp : ℝ × E3 => ‖FF (rotZ pp.1 pp.2)‖) (mt.prod mx) :=
    (hPhi.integrable_comp_emb hemb).2 hFn
  have hGi : Integrable (fun pp : ℝ × E3 => rotZ (-pp.1) (FF (rotZ pp.1 pp.2))) (mt.prod mx) :=
    hFr.mono' hGm (.of_forall fun pp => by rw [norm_rotZ])
  have hslice : ∀ᵐ xx ∂mx, Integrable (fun tt => rotZ (-tt) (FF (rotZ tt xx))) mt :=
    hGi.swap.prod_right_ae
  have hHm : AEStronglyMeasurable
      (fun pp : ℝ × E3 => ⟪rotZ (-pp.1) (FF (rotZ pp.1 pp.2)), VV pp.2⟫) (mt.prod mx) :=
    hGm.inner hV.comp_snd
  have hFVn : Integrable (fun pp : ℝ × E3 => ‖FF pp.2‖ * ‖VV pp.2‖) (mt.prod mx) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hFV
  have hFVr : Integrable (fun pp : ℝ × E3 => ‖FF (rotZ pp.1 pp.2)‖ * ‖VV (rotZ pp.1 pp.2)‖)
      (mt.prod mx) := (hPhi.integrable_comp_emb hemb).2 hFVn
  have hHi : Integrable
      (fun pp : ℝ × E3 => ⟪rotZ (-pp.1) (FF (rotZ pp.1 pp.2)), VV pp.2⟫) (mt.prod mx) := by
    have hbd : ∀ pp : ℝ × E3, ‖⟪rotZ (-pp.1) (FF (rotZ pp.1 pp.2)), VV pp.2⟫‖
        ≤ ‖FF (rotZ pp.1 pp.2)‖ * ‖VV (rotZ pp.1 pp.2)‖ := by
      intro pp
      have h1 := norm_inner_le_norm (𝕜 := ℝ) (rotZ (-pp.1) (FF (rotZ pp.1 pp.2))) (VV pp.2)
      rw [norm_rotZ] at h1
      rw [hVax, norm_rotZ]
      exact h1
    exact hFVr.mono' hHm (Eventually.of_forall hbd)
  have hswap := integral_integral_swap
    (f := fun (tt : ℝ) (xx : E3) => ⟪rotZ (-tt) (FF (rotZ tt xx)), VV xx⟫) hHi
  have e2 : ∫ xx, (∫ tt, ⟪rotZ (-tt) (FF (rotZ tt xx)), VV xx⟫ ∂mt) ∂mx
      = (2 * Real.pi) * ∫ xx, ⟪axMeanField FF xx, VV xx⟫ ∂mx := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hslice] with xx hx
    rw [← inner_integral_left hx]
    simp only [axMeanField, intervalIntegral.integral_of_le hpi.le, real_inner_smul_left]
    rw [← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
  have e3 : ∫ tt, (∫ xx, ⟪rotZ (-tt) (FF (rotZ tt xx)), VV xx⟫ ∂mx) ∂mt
      = (2 * Real.pi) * ∫ xx, ⟪FF xx, VV xx⟫ ∂mx := by
    simp_rw [e1]
    rw [hmt, ← intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
  exact mul_left_cancel₀ hpi.ne' (by rw [← e3, ← e2]; exact hswap)

/-! ### Calculus in coordinates -/

private lemma inner_gradient_eq (ff : E3 → ℝ) (xx vv : E3) : ⟪∇ ff xx, vv⟫ = fderiv ℝ ff xx vv := by
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), gradient,
    LinearIsometryEquiv.apply_symm_apply]

private lemma gradient_coord (ff : E3 → ℝ) (xx : E3) (ii : Fin 3) :
    (∇ ff xx) ii = fderiv ℝ ff xx (basisVec ii) := by
  rw [E3_coord_eq_inner, inner_gradient_eq]

private def coordCLM (ii : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj ii

private lemma coordCLM_apply (ii : Fin 3) (xx : E3) : coordCLM ii xx = xx ii := rfl

private lemma azimuthal_0 (xx : E3) : azimuthal xx 0 = -xx 1 := by
  simp [azimuthal, cross_apply_0, basisVec_apply]

private lemma azimuthal_1 (xx : E3) : azimuthal xx 1 = xx 0 := by
  simp [azimuthal, cross_apply_1, basisVec_apply]

private lemma azimuthal_2 (xx : E3) : azimuthal xx 2 = 0 := by
  simp [azimuthal, cross_apply_2, basisVec_apply]

private lemma rotZ_basisVec2 (tt : ℝ) : rotZ tt (basisVec 2) = basisVec 2 := by
  apply E3_ext <;> simp [rotZ_apply_0, rotZ_apply_1, rotZ_apply_2, basisVec_apply]

private lemma azimuthal_rotZ (tt : ℝ) (xx : E3) : azimuthal (rotZ tt xx) = rotZ tt (azimuthal xx) := by
  rw [azimuthal, azimuthal, rotZ_cross, rotZ_basisVec2]

private def azimuthalCLM : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := azimuthal
      map_add' := fun xx yy => by
        apply E3_ext <;> simp [azimuthal_0, azimuthal_1, azimuthal_2]; ring
      map_smul' := fun cc xx => by
        apply E3_ext <;> simp [azimuthal_0, azimuthal_1, azimuthal_2] }

private lemma azimuthalCLM_apply (xx : E3) : azimuthalCLM xx = azimuthal xx := rfl

private lemma contDiff_azimuthal {nn : WithTop ℕ∞} : ContDiff ℝ nn azimuthal := azimuthalCLM.contDiff

private lemma contDiff_coord {nn : WithTop ℕ∞} {FF : E3 → E3} (hF : ContDiff ℝ nn FF) (ii : Fin 3) :
    ContDiff ℝ nn (fun xx => FF xx ii) := (coordCLM ii).contDiff.comp hF

private lemma contDiff_of_coords {nn : WithTop ℕ∞} {FF : E3 → E3}
    (h0 : ContDiff ℝ nn (fun xx => FF xx 0)) (h1 : ContDiff ℝ nn (fun xx => FF xx 1))
    (h2 : ContDiff ℝ nn (fun xx => FF xx 2)) : ContDiff ℝ nn FF := by
  have heq : FF = fun xx => FF xx 0 • basisVec 0 + FF xx 1 • basisVec 1 + FF xx 2 • basisVec 2 :=
    funext fun xx => E3_decomp (FF xx)
  rw [heq]
  exact ((h0.smul contDiff_const).add (h1.smul contDiff_const)).add (h2.smul contDiff_const)

private lemma continuous_cross {XX : Type*} [TopologicalSpace XX] {FF GG : XX → E3} (hF : Continuous FF) (hG : Continuous GG) :
    Continuous (fun xx => cross (FF xx) (GG xx)) := by
  have hc : ∀ {HH : XX → E3} (ii : Fin 3), Continuous HH → Continuous (fun xx => HH xx ii) :=
    fun ii hH => (coordCLM ii).continuous.comp hH
  have heq : (fun xx => cross (FF xx) (GG xx)) = fun xx =>
      (FF xx 1 * GG xx 2 - FF xx 2 * GG xx 1) • basisVec 0
        + (FF xx 2 * GG xx 0 - FF xx 0 * GG xx 2) • basisVec 1
        + (FF xx 0 * GG xx 1 - FF xx 1 * GG xx 0) • basisVec 2 := by
    funext xx
    rw [← cross_apply_0, ← cross_apply_1, ← cross_apply_2]
    exact E3_decomp _
  rw [heq]
  exact (((((hc 1 hF).mul (hc 2 hG)).sub ((hc 2 hF).mul (hc 1 hG))).smul continuous_const).add
    ((((hc 2 hF).mul (hc 0 hG)).sub ((hc 0 hF).mul (hc 2 hG))).smul continuous_const)).add
    ((((hc 0 hF).mul (hc 1 hG)).sub ((hc 1 hF).mul (hc 0 hG))).smul continuous_const)

private lemma norm_cross_le (aa bb : E3) : ‖cross aa bb‖ ≤ ‖aa‖ * ‖bb‖ := by
  have hn : ∀ cc : E3, ‖cc‖ ^ 2 = cc 0 ^ 2 + cc 1 ^ 2 + cc 2 ^ 2 := by
    intro cc
    rw [← real_inner_self_eq_norm_sq, E3_inner]; ring
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, hn, hn, hn, cross_apply_0, cross_apply_1, cross_apply_2]
  nlinarith [sq_nonneg (aa 0 * bb 0 + aa 1 * bb 1 + aa 2 * bb 2)]

/-- A triple product may be permuted cyclically. -/
private lemma inner_cross_cyc (aa bb cc : E3) : ⟪cross aa bb, cc⟫ = ⟪aa, cross bb cc⟫ := by
  rw [E3_inner, E3_inner, cross_apply_0, cross_apply_1, cross_apply_2, cross_apply_0,
    cross_apply_1, cross_apply_2]
  ring

private lemma hasFDerivAt_smul_azimuthal {ff : E3 → ℝ} {xx : E3} (hf : DifferentiableAt ℝ ff xx) (vv : E3) :
    fderiv ℝ (fun yy => ff yy • azimuthal yy) xx vv
      = ff xx • azimuthal vv + (fderiv ℝ ff xx vv) • azimuthal xx := by
  have h1 : HasFDerivAt (fun yy => ff yy • azimuthal yy)
      (ff xx • azimuthalCLM + (fderiv ℝ ff xx).smulRight (azimuthal xx)) xx :=
    hf.hasFDerivAt.smul (azimuthalCLM.hasFDerivAt (x := xx))
  rw [h1.fderiv]
  rfl

/-- The curl of an azimuthal field: `∇ × (f k) = ∇f × k + 2 f e_z`. -/
theorem curl_smul_azimuthal {ff : E3 → ℝ} {xx : E3} (hf : DifferentiableAt ℝ ff xx) :
    curl (fun yy => ff yy • azimuthal yy) xx
      = cross (∇ ff xx) (azimuthal xx) + (2 * ff xx) • basisVec 2 := by
  apply E3_ext
  · rw [curl_apply_0]
    simp only [hasFDerivAt_smul_azimuthal hf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      azimuthal_1, azimuthal_2, cross_apply_0, gradient_coord, basisVec_apply]
    simp
  · rw [curl_apply_1]
    simp only [hasFDerivAt_smul_azimuthal hf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      azimuthal_0, azimuthal_2, cross_apply_1, gradient_coord, basisVec_apply]
    simp
  · rw [curl_apply_2]
    simp only [hasFDerivAt_smul_azimuthal hf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      azimuthal_0, azimuthal_1, cross_apply_2, gradient_coord, basisVec_apply]
    simp
    ring

private lemma contDiff_curl {FF : E3 → E3} (hF : ContDiff ℝ ∞ FF) : ContDiff ℝ ∞ (curl FF) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ FF) := hF.fderiv_right (by simp)
  have h2 : ∀ jj ii : Fin 3, ContDiff ℝ ∞ (fun xx => (fderiv ℝ FF xx (basisVec jj)) ii) :=
    fun jj ii => contDiff_coord (h1.clm_apply contDiff_const) ii
  exact contDiff_of_coords ((h2 1 2).sub (h2 2 1)) ((h2 2 0).sub (h2 0 2)) ((h2 0 1).sub (h2 1 0))

private lemma eventually_zero {VV : Type*} [Zero VV] {FF : E3 → VV} {xx : E3} (hx : xx ∉ tsupport FF) :
    FF =ᶠ[𝓝 xx] fun _ => 0 := by
  filter_upwards [(isClosed_tsupport FF).isOpen_compl.mem_nhds hx] with yy hy
  by_contra h
  exact hy (subset_tsupport FF h)

private lemma curl_eq_zero {FF : E3 → E3} {xx : E3} (hx : xx ∉ tsupport FF) : curl FF xx = 0 := by
  have hfd : fderiv ℝ FF xx = 0 := by
    rw [(eventually_zero hx).fderiv_eq]; simp
  apply E3_ext <;> simp [curl_apply_0, curl_apply_1, curl_apply_2, hfd]

private lemma gradient_eq_zero {ff : E3 → ℝ} {xx : E3} (hx : xx ∉ tsupport ff) : ∇ ff xx = 0 := by
  have hfd : fderiv ℝ ff xx = 0 := by
    rw [(eventually_zero hx).fderiv_eq]; simp
  rw [gradient, hfd, map_zero]

private lemma hasCompactSupport_inner_right {FF VV : E3 → E3} (hV : HasCompactSupport VV) :
    HasCompactSupport (fun xx => ⟪FF xx, VV xx⟫) :=
  hV.mono fun xx hx hz => hx (by simp only [hz, inner_zero_right])

/-- `curl` is symmetric. -/
private lemma integral_curl_symm {AA VV : E3 → E3} (hA : ContDiff ℝ 1 AA) (hV : ContDiff ℝ 1 VV)
    (hVs : HasCompactSupport VV) : ∫ xx, ⟪AA xx, curl VV xx⟫ = ∫ xx, ⟪curl AA xx, VV xx⟫ := by
  have cA := hA.continuous_fderiv one_ne_zero
  have cV := hV.continuous_fderiv one_ne_zero
  have hVd : HasCompactSupport (fderiv ℝ VV) := hVs.fderiv (𝕜 := ℝ)
  have fc : ∀ {FF : E3 → E3} (_ : ContDiff ℝ 1 FF) (jj ii : Fin 3) (xx : E3),
      (∇ (fun yy => FF yy ii) xx) jj = (fderiv ℝ FF xx (basisVec jj)) ii := by
    intro FF hF jj ii xx
    rw [gradient_coord]
    have h1 : HasFDerivAt (fun yy => FF yy ii) ((coordCLM ii).comp (fderiv ℝ FF xx)) xx :=
      (coordCLM ii).hasFDerivAt.comp xx (hF.differentiable one_ne_zero xx).hasFDerivAt
    rw [h1.fderiv]; rfl
  have i1 : ∀ ii jj kk : Fin 3, Integrable fun xx => AA xx ii * (fderiv ℝ VV xx (basisVec jj)) kk := by
    intro ii jj kk
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hA.continuous |> (coordCLM ii).continuous.comp).mul
        ((coordCLM kk).continuous.comp (cV.clm_apply continuous_const))
    · exact HasCompactSupport.mul_left
        (hVd.comp_left (g := fun LL : E3 →L[ℝ] E3 => (LL (basisVec jj)) kk) rfl)
  have i2 : ∀ ii jj kk : Fin 3, Integrable fun xx => (fderiv ℝ AA xx (basisVec jj)) ii * VV xx kk := by
    intro ii jj kk
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((coordCLM ii).continuous.comp (cA.clm_apply continuous_const)).mul
        ((coordCLM kk).continuous.comp hV.continuous)
    · exact HasCompactSupport.mul_left (hVs.comp_left (g := fun vv : E3 => vv kk) rfl)
  have ibp : ∀ ii jj kk : Fin 3, ∫ xx, (AA xx ii * (fderiv ℝ VV xx (basisVec jj)) kk
      + (fderiv ℝ AA xx (basisVec jj)) ii * VV xx kk) = 0 := by
    intro ii jj kk
    rw [integral_add (i1 ii jj kk) (i2 ii jj kk)]
    have h1 := weak_gradient_of_contDiff (contDiff_coord hA ii) (contDiff_coord hV kk)
      (hVs.comp_left (g := fun vv : E3 => vv kk) rfl) jj
    simp only [fc hA, fc hV] at h1
    rw [h1]; ring
  have it : ∀ ii jj kk : Fin 3, Integrable fun xx => (AA xx ii * (fderiv ℝ VV xx (basisVec jj)) kk
      + (fderiv ℝ AA xx (basisVec jj)) ii * VV xx kk) := fun ii jj kk => (i1 ii jj kk).fun_add (i2 ii jj kk)
  have hA1 : Integrable fun xx => ⟪AA xx, curl VV xx⟫ :=
    (hA.continuous.inner (continuous_curl hV)).integrable_of_hasCompactSupport
      (hasCompactSupport_inner_right (hasCompactSupport_curl hVs))
  have hA2 : Integrable fun xx => ⟪curl AA xx, VV xx⟫ :=
    ((continuous_curl hA).inner hV.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_inner_right hVs)
  have hsum : ∫ xx, (⟪AA xx, curl VV xx⟫ - ⟪curl AA xx, VV xx⟫) = 0 := by
    have heq : (fun xx => ⟪AA xx, curl VV xx⟫ - ⟪curl AA xx, VV xx⟫) = fun xx =>
        ((((((AA xx 0 * (fderiv ℝ VV xx (basisVec 1)) 2 + (fderiv ℝ AA xx (basisVec 1)) 0 * VV xx 2)
        - (AA xx 0 * (fderiv ℝ VV xx (basisVec 2)) 1 + (fderiv ℝ AA xx (basisVec 2)) 0 * VV xx 1))
        + (AA xx 1 * (fderiv ℝ VV xx (basisVec 2)) 0 + (fderiv ℝ AA xx (basisVec 2)) 1 * VV xx 0))
        - (AA xx 1 * (fderiv ℝ VV xx (basisVec 0)) 2 + (fderiv ℝ AA xx (basisVec 0)) 1 * VV xx 2))
        + (AA xx 2 * (fderiv ℝ VV xx (basisVec 0)) 1 + (fderiv ℝ AA xx (basisVec 0)) 2 * VV xx 1))
        - (AA xx 2 * (fderiv ℝ VV xx (basisVec 1)) 0 + (fderiv ℝ AA xx (basisVec 1)) 2 * VV xx 0)) := by
      funext xx
      rw [E3_inner, E3_inner, curl_apply_0, curl_apply_1, curl_apply_2, curl_apply_0, curl_apply_1,
        curl_apply_2]
      ring
    have a1 := (it 0 1 2).sub' (it 0 2 1)
    have a2 := a1.fun_add (it 1 2 0)
    have a3 := a2.sub' (it 1 0 2)
    have a4 := a3.fun_add (it 2 0 1)
    rw [heq, integral_sub a4 (it 2 1 0), integral_add a3 (it 2 0 1), integral_sub a2 (it 1 0 2),
      integral_add a1 (it 1 2 0), integral_sub (it 0 1 2) (it 0 2 1)]
    simp only [ibp, sub_zero, add_zero]
  rw [integral_sub hA1 hA2] at hsum
  linarith

/-! ### Axisymmetric functions and equivariant fields -/

private lemma hasDerivAt_rotZ_zero (yy : E3) : HasDerivAt (fun tt : ℝ => rotZ tt yy) (azimuthal yy) 0 := by
  have hfun : (fun tt : ℝ => rotZ tt yy) =
      fun tt => (Real.cos tt * yy 0 - Real.sin tt * yy 1) • basisVec 0 +
        (Real.sin tt * yy 0 + Real.cos tt * yy 1) • basisVec 1 + yy 2 • basisVec 2 := by
    funext tt
    rw [← rotZ_apply_0, ← rotZ_apply_1, ← rotZ_apply_2 tt yy]
    exact E3_decomp _
  rw [hfun]
  have hc0 : HasDerivAt (fun tt => Real.cos tt * yy 0 - Real.sin tt * yy 1) (-yy 1) 0 := by
    simpa using ((Real.hasDerivAt_cos 0).mul_const (yy 0)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (yy 1))
  have hc1 : HasDerivAt (fun tt => Real.sin tt * yy 0 + Real.cos tt * yy 1) (yy 0) 0 := by
    simpa using ((Real.hasDerivAt_sin 0).mul_const (yy 0)).fun_add ((Real.hasDerivAt_cos 0).mul_const (yy 1))
  have hsum := ((hc0.smul_const (basisVec 0)).fun_add (hc1.smul_const (basisVec 1))).fun_add
    (hasDerivAt_const (0 : ℝ) (yy 2 • basisVec 2))
  rw [E3_decomp (azimuthal yy), azimuthal_0, azimuthal_1, azimuthal_2]
  simpa using hsum

/-- The gradient of an axisymmetric function is orthogonal to `k`. -/
private lemma inner_gradient_azimuthal {ff : E3 → ℝ} (hf : Differentiable ℝ ff)
    (hfax : ∀ tt : ℝ, ∀ xx, ff (rotZ tt xx) = ff xx) (xx : E3) : ⟪∇ ff xx, azimuthal xx⟫ = 0 := by
  rw [inner_gradient_eq]
  have h1 : HasDerivAt (fun tt : ℝ => ff (rotZ tt xx)) (fderiv ℝ ff xx (azimuthal xx)) 0 := by
    have h2 := (hf (rotZ 0 xx)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rotZ_zero xx)
    rwa [rotZ_zero] at h2
  simp only [hfax] at h1
  exact h1.unique (hasDerivAt_const 0 _)

private lemma gradient_rotZ {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff)
    (hfax : ∀ tt : ℝ, ∀ xx, ff (rotZ tt xx) = ff xx) (tt : ℝ) (xx : E3) :
    ∇ ff (rotZ tt xx) = rotZ tt (∇ ff xx) := by
  have h1 := gradient_comp_rotZ hf tt (rotZ tt xx)
  simp only [hfax, rotZ_neg_rotZ] at h1
  exact h1

private lemma curl_rotZ {FF : E3 → E3} (hF : ContDiff ℝ 1 FF)
    (hFax : ∀ tt : ℝ, ∀ xx, FF (rotZ tt xx) = rotZ tt (FF xx)) (tt : ℝ) (xx : E3) :
    curl FF (rotZ tt xx) = rotZ tt (curl FF xx) := by
  have h1 := curl_comp_rotZ hF tt (rotZ tt xx)
  simp only [hFax, rotZ_rotZ_neg, rotZ_neg_rotZ] at h1
  exact h1

/-- The curl of an equivariant field orthogonal to `k` is parallel to `k`. -/
private lemma inner_curl_cross_azimuthal {VV : E3 → E3} (hV : Differentiable ℝ VV)
    (hVax : ∀ tt : ℝ, ∀ xx, VV (rotZ tt xx) = rotZ tt (VV xx))
    (hVk : ∀ xx, ⟪VV xx, azimuthal xx⟫ = 0) (xx cc : E3) :
    ⟪curl VV xx, cross (azimuthal xx) cc⟫ = 0 := by
  change ⟪curlL (fderiv ℝ VV xx), cross (azimuthal xx) cc⟫ = 0
  rw [inner_curlL_cross]
  have h1 : fderiv ℝ VV xx (azimuthal xx) = azimuthal (VV xx) := by
    have h2 := (hV (rotZ 0 xx)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rotZ_zero xx)
    rw [rotZ_zero] at h2
    have h3 : (VV ∘ fun tt : ℝ => rotZ tt xx) = fun tt => rotZ tt (VV xx) :=
      funext fun tt => hVax tt xx
    rw [h3] at h2
    exact h2.unique (hasDerivAt_rotZ_zero (VV xx))
  have h4 : ⟪VV xx, azimuthal cc⟫ + ⟪fderiv ℝ VV xx cc, azimuthal xx⟫ = 0 := by
    have h5 := (hV xx).hasFDerivAt.inner ℝ (azimuthalCLM.hasFDerivAt (x := xx))
    have h6 : (fun yy => ⟪VV yy, azimuthalCLM yy⟫) = fun _ => (0 : ℝ) := funext hVk
    rw [h6] at h5
    have h7 := congrArg (fun LL : E3 →L[ℝ] ℝ => LL cc) (h5.unique (hasFDerivAt_const (0 : ℝ) xx))
    simpa [fderivInnerCLM_apply, azimuthalCLM_apply] using h7
  rw [h1]
  have h8 : ⟪azimuthal (VV xx), cc⟫ = -⟪VV xx, azimuthal cc⟫ := by
    rw [E3_inner, E3_inner, azimuthal_0, azimuthal_1, azimuthal_2, azimuthal_0, azimuthal_1,
      azimuthal_2]
    ring
  rw [h8]; linarith

/-! ### Smooth solenoidal approximation and transport of the angular velocity -/

open scoped Convolution in
/-- A continuous field that is weakly divergence free is a locally uniform limit of smooth
divergence-free fields. -/
private lemma exists_smooth_solenoidal {NN : E3 → E3} (hN : Continuous NN)
    (hdiv : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪NN xx, ∇ ph xx⟫ = 0)
    {KK : Set E3} (hK : IsCompact KK) {de : ℝ} (hde : 0 < de) :
    ∃ PP : E3 → E3, ContDiff ℝ ∞ PP ∧ (∀ xx ∈ KK, ‖NN xx - PP xx‖ ≤ de) ∧
      ∀ xx, ∑ ii, (fderiv ℝ PP xx (basisVec ii)) ii = 0 := by
  obtain ⟨ep, hep, hball⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt NN (fun _ _ => hN.continuousAt) (Metric.dist_mem_uniformity hde))
  let rho : ContDiffBump (0 : E3) := ⟨ep / 2, ep, by positivity, by linarith⟩
  set rr : E3 → ℝ := rho.normed volume with hrr
  have hr : ContDiff ℝ ∞ rr := rho.contDiff_normed
  have hr1 : ContDiff ℝ 1 rr := rho.contDiff_normed
  have hrs : HasCompactSupport rr := rho.hasCompactSupport_normed
  refine ⟨rr ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] NN, ?_, ?_, ?_⟩
  · exact hrs.contDiff_convolution_left _ hr hN.locallyIntegrable
  · intro xx hx
    rw [← dist_eq_norm, dist_comm]
    refine rho.dist_normed_convolution_le hN.aestronglyMeasurable fun yy hy => ?_
    have h1 : dist xx yy < ep := by rw [dist_comm]; exact hy
    have h2 : dist (NN xx) (NN yy) < de := hball h1 hx
    rw [dist_comm]; exact h2.le
  · intro xx
    have hd := hrs.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hr1
      (μ := volume) hN.locallyIntegrable xx
    rw [hd.fderiv]
    let TT : (E3 →L[ℝ] E3) →L[ℝ] ℝ :=
      ∑ ii, (coordCLM ii).comp (ContinuousLinearMap.apply ℝ E3 (basisVec ii))
    have hT : ∀ LL : E3 →L[ℝ] E3, TT LL = ∑ ii, (LL (basisVec ii)) ii := by
      intro LL
      simp [TT, coordCLM_apply]
    rw [← hT, convolution_def]
    have hex : ConvolutionExistsAt (fderiv ℝ rr) NN xx
        ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E3) volume :=
      (hrs.fderiv (𝕜 := ℝ)).convolutionExists_left _ (hr1.continuous_fderiv one_ne_zero)
        hN.locallyIntegrable xx
    have hcs : CompleteSpace (E3 →L[ℝ] E3) := FiniteDimensional.completeSpace ℝ _
    rw [← TT.integral_comp_comm hex]
    have h1 : ∀ tt : E3, TT (((ContinuousLinearMap.lsmul ℝ ℝ).precompL E3) (fderiv ℝ rr tt) (NN (xx - tt)))
        = ⟪NN (xx - tt), ∇ rr (xx - (xx - tt))⟫ := by
      intro tt
      rw [hT, sub_sub_cancel, E3_inner, Fin.sum_univ_three]
      simp only [gradient_coord, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    simp_rw [h1]
    rw [integral_sub_left_eq_self (fun yy => ⟪NN yy, ∇ rr (xx - yy)⟫) volume xx]
    have h2 : ContDiff ℝ 1 fun yy : E3 => rr (xx - yy) := hr1.comp (contDiff_const.sub contDiff_id)
    have h3 : HasCompactSupport fun yy : E3 => rr (xx - yy) :=
      hrs.comp_homeomorph (Homeomorph.subLeft xx)
    have h4 : ∀ yy, ∇ (fun yy : E3 => rr (xx - yy)) yy = -∇ rr (xx - yy) := by
      intro yy
      have h5 : HasFDerivAt (fun yy : E3 => rr (xx - yy)) (-(fderiv ℝ rr (xx - yy))) yy := by
        have h6 := (hr1.differentiable one_ne_zero (xx - yy)).hasFDerivAt.comp yy
          ((hasFDerivAt_id yy).const_sub xx)
        have h8 : (fderiv ℝ rr (xx - yy)).comp (-ContinuousLinearMap.id ℝ E3) = -fderiv ℝ rr (xx - yy) := by
          ext vv; simp
        rw [h8] at h6
        exact h6
      rw [gradient, h5.fderiv, map_neg]; rfl
    have h7 := hdiv _ h2 h3
    simp_rw [h4, inner_neg_right] at h7
    rw [integral_neg] at h7
    linarith

private lemma integrableOn_mul_cc {Om : Set E3} {ff cc : E3 → ℝ} (hf : IntegrableOn ff Om)
    (hc : Continuous cc) (hs : HasCompactSupport cc) : IntegrableOn (fun xx => ff xx * cc xx) Om := by
  obtain ⟨CC, hC⟩ := hs.exists_bound_of_continuous hc
  exact hf.mul_bdd hc.aestronglyMeasurable (.of_forall hC)

private lemma integrableOn_norm_mul_cc {Om : Set E3} {FF VV : E3 → E3} (hF : IntegrableOn FF Om)
    (hV : Continuous VV) (hs : HasCompactSupport VV) :
    IntegrableOn (fun xx => ‖FF xx‖ * ‖VV xx‖) Om :=
  integrableOn_mul_cc hF.norm hV.norm hs.norm

private lemma integrableOn_inner_cc {Om : Set E3} {FF VV : E3 → E3} (hF : IntegrableOn FF Om)
    (hV : Continuous VV) (hs : HasCompactSupport VV) :
    IntegrableOn (fun xx => ⟪FF xx, VV xx⟫) Om :=
  (integrableOn_norm_mul_cc hF hV hs).mono' (hF.aestronglyMeasurable.inner hV.aestronglyMeasurable)
    (.of_forall fun _ => norm_inner_le_norm _ _)

private lemma integral_shear_smooth {Om : Set E3} {WW : E3 → ℝ} {GW : E3 → E3} (hW : IntegrableOn WW Om)
    (hGW : IntegrableOn GW Om) (hw : HasWeakGradientOn Om WW GW) {PP : E3 → E3} (hP : ContDiff ℝ ∞ PP)
    (hPd : ∀ xx, ∑ ii, (fderiv ℝ PP xx (basisVec ii)) ii = 0) {ph : E3 → ℝ} (hp : ContDiff ℝ ∞ ph)
    (hs : HasCompactSupport ph) (hsub : tsupport ph ⊆ Om) :
    ∫ xx in Om, WW xx * ⟪PP xx, ∇ ph xx⟫ = -∫ xx in Om, ph xx * ⟪PP xx, GW xx⟫ := by
  have hte : ∀ ii : Fin 3, ContDiff ℝ ∞ (fun xx => ph xx * PP xx ii) := fun ii =>
    hp.mul (contDiff_coord hP ii)
  have hts : ∀ ii : Fin 3, HasCompactSupport (fun xx => ph xx * PP xx ii) := fun ii => hs.mul_right
  have hgr : ∀ (ii : Fin 3) (xx : E3), (∇ (fun xx => ph xx * PP xx ii) xx) ii
      = PP xx ii * (∇ ph xx) ii + ph xx * (fderiv ℝ PP xx (basisVec ii)) ii := by
    intro ii xx
    have h1 : HasFDerivAt (fun yy => PP yy ii) ((coordCLM ii).comp (fderiv ℝ PP xx)) xx :=
      (coordCLM ii).hasFDerivAt.comp xx (hP.differentiable (by simp) xx).hasFDerivAt
    have h2 := (hp.differentiable (by simp) xx).hasFDerivAt.fun_mul h1
    rw [gradient_coord, h2.fderiv, gradient_coord]
    simp [coordCLM_apply]
    ring
  have hwi := fun ii : Fin 3 => hw _ (hte ii) (hts ii)
    ((closure_mono (Function.support_mul_subset_left _ _)).trans hsub) ii
  have hcg : ∀ ii : Fin 3, Continuous fun xx => (∇ (fun xx => ph xx * PP xx ii) xx) ii := fun ii =>
    (coordCLM ii).continuous.comp (continuous_gradient ((hte ii).of_le (by simp)))
  have i1 : ∀ ii : Fin 3, IntegrableOn (fun xx => WW xx * (∇ (fun xx => ph xx * PP xx ii) xx) ii) Om :=
    fun ii => integrableOn_mul_cc hW (hcg ii)
      ((hasCompactSupport_gradient (hts ii)).comp_left (g := fun vv : E3 => vv ii) rfl)
  have i2 : ∀ ii : Fin 3, IntegrableOn (fun xx => GW xx ii * (ph xx * PP xx ii)) Om := fun ii =>
    integrableOn_mul_cc ((coordCLM ii).integrable_comp hGW) (hte ii).continuous (hts ii)
  have e1 : ∫ xx in Om, WW xx * ⟪PP xx, ∇ ph xx⟫
      = ∑ ii, ∫ xx in Om, WW xx * (∇ (fun xx => ph xx * PP xx ii) xx) ii := by
    rw [← integral_finsetSum _ fun ii _ => i1 ii]
    refine integral_congr_ae (.of_forall fun xx => ?_)
    have h3 := hPd xx
    rw [Fin.sum_univ_three] at h3
    simp only [Fin.sum_univ_three, hgr, E3_inner]
    linear_combination (-(WW xx * ph xx)) * h3
  have e2 : ∫ xx in Om, ph xx * ⟪PP xx, GW xx⟫ = ∑ ii, ∫ xx in Om, GW xx ii * (ph xx * PP xx ii) := by
    rw [← integral_finsetSum _ fun ii _ => i2 ii]
    refine integral_congr_ae (.of_forall fun xx => ?_)
    simp only [Fin.sum_univ_three, E3_inner]
    ring
  rw [e1, e2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ii _ => hwi ii

private lemma norm_azimuthal_sq (xx : E3) : ‖azimuthal xx‖ ^ 2 = xx 0 ^ 2 + xx 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, E3_inner, azimuthal_0, azimuthal_1, azimuthal_2]; ring

private lemma azimuthal_eq_zero {xx : E3} (hx : xx 0 ^ 2 + xx 1 ^ 2 = 0) : azimuthal xx = 0 := by
  rw [← norm_azimuthal_sq] at hx
  simpa using hx

/-- `B̄_P = B̄ - g k` on `Ω`. -/
private lemma meridional_eq {MM : E3 → E3} {gg : ℝ} {xx : E3}
    (h : (xx 0 ^ 2 + xx 1 ^ 2) * gg = ⟪MM xx, azimuthal xx⟫) :
    meridional MM xx = MM xx - gg • azimuthal xx := by
  unfold meridional
  rw [← h, norm_azimuthal_sq]
  by_cases hx : xx 0 ^ 2 + xx 1 ^ 2 = 0
  · rw [azimuthal_eq_zero hx, smul_zero, smul_zero]
  · rw [mul_div_cancel_left₀ _ hx]

/-- An axisymmetric azimuthal field is divergence free. -/
private lemma integral_azimuthal_gradient {gg : E3 → ℝ} (hg : ContDiff ℝ 1 gg)
    (hgax : ∀ tt : ℝ, ∀ xx, gg (rotZ tt xx) = gg xx) {ph : E3 → ℝ} (hp : ContDiff ℝ 1 ph)
    (hs : HasCompactSupport ph) : ∫ xx, ⟪gg xx • azimuthal xx, ∇ ph xx⟫ = 0 := by
  have hA : ContDiff ℝ 1 fun xx => gg xx • azimuthal xx := hg.smul contDiff_azimuthal
  have hcp := continuous_gradient hp
  have hgs := hasCompactSupport_gradient hs
  have hgd := hg.differentiable one_ne_zero
  have i1 : ∀ ii : Fin 3, Integrable fun xx => (gg xx • azimuthal xx) ii * (∇ ph xx) ii := fun ii =>
    (((coordCLM ii).continuous.comp hA.continuous).mul
      ((coordCLM ii).continuous.comp hcp)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hgs.comp_left (g := fun vv : E3 => vv ii) rfl))
  have hfc : ∀ (ii : Fin 3) (xx : E3), (∇ (fun yy => (gg yy • azimuthal yy) ii) xx) ii
      = (gg xx • azimuthal (basisVec ii) + (fderiv ℝ gg xx (basisVec ii)) • azimuthal xx) ii := by
    intro ii xx
    have h1 : HasFDerivAt (fun yy => (gg yy • azimuthal yy) ii)
        ((coordCLM ii).comp (fderiv ℝ (fun yy => gg yy • azimuthal yy) xx)) xx :=
      (coordCLM ii).hasFDerivAt.comp xx (hA.differentiable one_ne_zero xx).hasFDerivAt
    rw [gradient_coord, h1.fderiv, ContinuousLinearMap.comp_apply, hasFDerivAt_smul_azimuthal (hgd xx)]
    rfl
  have i2 : ∀ ii : Fin 3, Integrable fun xx => (∇ (fun yy => (gg yy • azimuthal yy) ii) xx) ii * ph xx :=
    fun ii => (((coordCLM ii).continuous.comp
      (continuous_gradient (contDiff_coord hA ii))).mul hp.continuous).integrable_of_hasCompactSupport
      hs.mul_left
  have hib := fun ii : Fin 3 => weak_gradient_of_contDiff (contDiff_coord hA ii) hp hs ii
  have e1 : ∫ xx, ⟪gg xx • azimuthal xx, ∇ ph xx⟫
      = ∑ ii, ∫ xx, (gg xx • azimuthal xx) ii * (∇ ph xx) ii := by
    rw [← integral_finsetSum _ fun ii _ => i1 ii]
    refine integral_congr_ae (.of_forall fun xx => ?_)
    simp only [Fin.sum_univ_three, E3_inner]
  rw [e1, Finset.sum_congr rfl fun ii _ => hib ii, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun ii _ => i2 ii]
  have h0 : ∀ xx, ∑ ii, (∇ (fun yy => (gg yy • azimuthal yy) ii) xx) ii * ph xx = 0 := by
    intro xx
    have h2 := inner_gradient_azimuthal hgd hgax xx
    rw [E3_inner, azimuthal_0, azimuthal_1, azimuthal_2, gradient_coord, gradient_coord] at h2
    rw [Fin.sum_univ_three, hfc, hfc, hfc]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, azimuthal_0,
      azimuthal_1, azimuthal_2, basisVec_apply]
    simp
    linear_combination (ph xx) * h2
  simp only [h0, integral_zero, neg_zero]

/-- The averaged field is divergence free. -/
private lemma gauss_axMeanField {BB : E3 → E3} (hB : Continuous BB)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪BB xx, ∇ ph xx⟫ = 0)
    {ph : E3 → ℝ} (hp : ContDiff ℝ 1 ph) (hs : HasCompactSupport ph) :
    ∫ xx, ⟪axMeanField BB xx, ∇ ph xx⟫ = 0 := by
  rw [integral_axMeanField_inner_continuous hB (continuous_gradient hp) (hasCompactSupport_gradient hs)]
  have hstep : ∀ tt : ℝ, ∫ xx, ⟪BB xx, rotZ tt (∇ ph (rotZ (-tt) xx))⟫ = 0 := fun tt => by
    have h1 := hg _ (hp.comp (rotZCLM (-tt)).contDiff) (hasCompactSupport_comp_rotZ hs tt)
    rw [← h1]
    refine integral_congr_ae (.of_forall fun xx => ?_)
    simp only
    rw [← gradient_comp_rotZ hp tt xx]
    rfl
  simp_rw [hstep, integral_zero, mul_zero]

private lemma isFiniteMeasure_restrict {Om : Set E3} (hb : Bornology.IsBounded Om) :
    IsFiniteMeasure ((volume : Measure E3).restrict Om) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩

private lemma integrableOn_of_memLp {VV : Type*} [NormedAddCommGroup VV] {Om : Set E3}
    (hb : Bornology.IsBounded Om) {FF : E3 → VV} (hF : MemLp FF 2 (volume.restrict Om)) :
    IntegrableOn FF Om := by
  have := isFiniteMeasure_restrict hb
  exact hF.integrable (by norm_num)

/-- Transport of the angular velocity by the solenoidal field `B̄_P`:
`∫_Ω W B̄_P·∇φ = -∫_Ω φ B̄_P·∇W`. -/
theorem integral_shear {mu0 : ℝ} {Om : Set E3} (hO : IsOpen Om) (hb : Bornology.IsBounded Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {uu BB dB EE JJ : E3 → E3} {eta : ℝ}
    (hS : InductionAt mu0 Om Om (fun _ => eta) uu BB dB EE JJ) {gg dg WW : E3 → ℝ} {GW : E3 → E3}
    {Sr : E3 → ℝ} (hD : ToroidalData Om uu BB dB gg dg WW GW Sr) {ph : E3 → ℝ} (hp : ContDiff ℝ ∞ ph)
    (hs : HasCompactSupport ph) (hsub : tsupport ph ⊆ Om) :
    ∫ xx in Om, WW xx * ⟪meridional (axMeanField BB) xx, ∇ ph xx⟫
      = -∫ xx in Om, ph xx * ⟪meridional (axMeanField BB) xx, GW xx⟫ := by
  have hWi := integrableOn_of_memLp hb hD.w_mem
  have hGi := integrableOn_of_memLp hb hD.gw_mem
  have hp1 : ContDiff ℝ 1 ph := hp.of_le (by simp)
  have hcp := continuous_gradient hp1
  have hgs := hasCompactSupport_gradient hs
  set NN : E3 → E3 := fun xx => axMeanField BB xx - gg xx • azimuthal xx with hNN
  have hMc : Continuous (axMeanField BB) := continuous_axMeanField hS.field_cont
  have hkc : Continuous fun xx => gg xx • azimuthal xx :=
    hD.g_smooth.continuous.smul (contDiff_azimuthal (nn := 0)).continuous
  have hNc : Continuous NN := hMc.sub hkc
  have hNd : ∀ te : E3 → ℝ, ContDiff ℝ 1 te → HasCompactSupport te → ∫ xx, ⟪NN xx, ∇ te xx⟫ = 0 := by
    intro te ht hts
    have hgt := continuous_gradient ht
    have hgts := hasCompactSupport_gradient hts
    have hI : ∀ {FF : E3 → E3}, Continuous FF → Integrable fun xx => ⟪FF xx, ∇ te xx⟫ := fun hF =>
      (hF.inner hgt).integrable_of_hasCompactSupport (hasCompactSupport_inner_right hgts)
    simp only [hNN, inner_sub_left]
    rw [integral_sub (hI hMc) (hI hkc), gauss_axMeanField hS.field_cont hS.field.gauss ht hts,
      integral_azimuthal_gradient hD.g_smooth hD.g_axisymmetric ht hts, sub_zero]
  have hmer : ∀ xx ∈ Om, meridional (axMeanField BB) xx = NN xx := fun xx hx =>
    meridional_eq (hD.g_field xx hx)
  have e1 : ∫ xx in Om, WW xx * ⟪meridional (axMeanField BB) xx, ∇ ph xx⟫
      = ∫ xx in Om, WW xx * ⟪NN xx, ∇ ph xx⟫ :=
    setIntegral_congr_fun hO.measurableSet fun xx hx => by simp only [hmer xx hx]
  have e2 : ∫ xx in Om, ph xx * ⟪meridional (axMeanField BB) xx, GW xx⟫
      = ∫ xx in Om, ph xx * ⟪NN xx, GW xx⟫ :=
    setIntegral_congr_fun hO.measurableSet fun xx hx => by simp only [hmer xx hx]
  rw [e1, e2]
  -- integrability of the four products
  have j1 : ∀ {FF : E3 → E3}, Continuous FF → IntegrableOn (fun xx => WW xx * ⟪FF xx, ∇ ph xx⟫) Om :=
    fun hF => integrableOn_mul_cc hWi (hF.inner hcp) (hasCompactSupport_inner_right hgs)
  have j2 : ∀ {FF : E3 → E3}, Continuous FF → IntegrableOn (fun xx => ph xx * ⟪FF xx, GW xx⟫) Om := by
    intro FF hF
    refine (integrableOn_inner_cc hGi (hp1.continuous.smul hF) hs.smul_right).congr
      (.of_forall fun xx => ?_)
    change ⟪GW xx, ph xx • FF xx⟫ = ph xx * ⟪FF xx, GW xx⟫
    rw [real_inner_smul_right, real_inner_comm]
  have k1 : IntegrableOn (fun xx => ‖WW xx‖ * ‖∇ ph xx‖) Om := integrableOn_mul_cc hWi.norm hcp.norm hgs.norm
  have k2 : IntegrableOn (fun xx => ‖GW xx‖ * ‖ph xx‖) Om :=
    integrableOn_mul_cc hGi.norm hp1.continuous.norm hs.norm
  set CC := (∫ xx in Om, ‖WW xx‖ * ‖∇ ph xx‖) + ∫ xx in Om, ‖GW xx‖ * ‖ph xx‖ with hCC
  have hC0 : 0 ≤ CC := add_nonneg (integral_nonneg fun xx => by positivity)
    (integral_nonneg fun xx => by positivity)
  have hbd : ∀ de : ℝ, 0 < de →
      |(∫ xx in Om, WW xx * ⟪NN xx, ∇ ph xx⟫) + ∫ xx in Om, ph xx * ⟪NN xx, GW xx⟫| ≤ de * CC := by
    intro de hde
    obtain ⟨PP, hP, hPN, hPd⟩ := exists_smooth_solenoidal hNc hNd hs.isCompact hde
    have h1 := integral_shear_smooth hWi hGi hD.w_gradient hP hPd hp hs hsub
    have hPc := hP.continuous
    have h2 : (∫ xx in Om, WW xx * ⟪NN xx, ∇ ph xx⟫) + ∫ xx in Om, ph xx * ⟪NN xx, GW xx⟫
        = (∫ xx in Om, WW xx * ⟪NN xx - PP xx, ∇ ph xx⟫) + ∫ xx in Om, ph xx * ⟪NN xx - PP xx, GW xx⟫ := by
      simp only [inner_sub_left, mul_sub]
      rw [integral_sub (j1 hNc) (j1 hPc), integral_sub (j2 hNc) (j2 hPc), h1]
      ring
    have h3 : |∫ xx in Om, WW xx * ⟪NN xx - PP xx, ∇ ph xx⟫| ≤ de * ∫ xx in Om, ‖WW xx‖ * ‖∇ ph xx‖ := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (k1.const_mul de) (.of_forall fun xx => ?_)
      by_cases hx : xx ∈ tsupport ph
      · rw [norm_mul]
        have h4 := (norm_inner_le_norm (𝕜 := ℝ) (NN xx - PP xx) (∇ ph xx)).trans
          (mul_le_mul_of_nonneg_right (hPN xx hx) (norm_nonneg _))
        have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (WW xx))
        linarith
      · rw [gradient_eq_zero hx]; simp
    have h6 : |∫ xx in Om, ph xx * ⟪NN xx - PP xx, GW xx⟫| ≤ de * ∫ xx in Om, ‖GW xx‖ * ‖ph xx‖ := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (k2.const_mul de) (.of_forall fun xx => ?_)
      by_cases hx : xx ∈ tsupport ph
      · rw [norm_mul]
        have h4 := (norm_inner_le_norm (𝕜 := ℝ) (NN xx - PP xx) (GW xx)).trans
          (mul_le_mul_of_nonneg_right (hPN xx hx) (norm_nonneg _))
        have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (ph xx))
        linarith
      · rw [image_eq_zero_of_notMem_tsupport hx]; simp
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    rw [hCC, mul_add]
    exact add_le_add h3 h6
  have hz : (∫ xx in Om, WW xx * ⟪NN xx, ∇ ph xx⟫) + ∫ xx in Om, ph xx * ⟪NN xx, GW xx⟫ = 0 := by
    rw [← abs_nonpos_iff]
    refine le_of_forall_pos_le_add fun ep hep => ?_
    have h1 := hbd (ep / (CC + 1)) (by positivity)
    have h2 : ep / (CC + 1) * CC ≤ ep := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  linarith

/-! ### The weak equation -/

private lemma sq_rotZ (tt : ℝ) (xx : E3) :
    rotZ tt xx 0 ^ 2 + rotZ tt xx 1 ^ 2 = xx 0 ^ 2 + xx 1 ^ 2 := by
  rw [rotZ_apply_0, rotZ_apply_1]
  linear_combination (xx 0 ^ 2 + xx 1 ^ 2) * Real.cos_sq_add_sin_sq tt

/-- `∇(s² f) = s² ∇f + 2 f x_h`. -/
private lemma gradient_sq_mul {ff ps : E3 → ℝ} (hf : Differentiable ℝ ff)
    (h : ∀ xx : E3, (xx 0 ^ 2 + xx 1 ^ 2) * ff xx = ps xx) (xx : E3) :
    (∇ ps xx) 0 = (xx 0 ^ 2 + xx 1 ^ 2) * (∇ ff xx) 0 + 2 * ff xx * xx 0 ∧
    (∇ ps xx) 1 = (xx 0 ^ 2 + xx 1 ^ 2) * (∇ ff xx) 1 + 2 * ff xx * xx 1 ∧
    (∇ ps xx) 2 = (xx 0 ^ 2 + xx 1 ^ 2) * (∇ ff xx) 2 := by
  have hps : ps = fun yy => (yy 0 * yy 0 + yy 1 * yy 1) * ff yy :=
    funext fun yy => by rw [← h yy]; ring
  have h0 : HasFDerivAt (fun yy : E3 => yy 0) (coordCLM 0) xx := (coordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun yy : E3 => yy 1) (coordCLM 1) xx := (coordCLM 1).hasFDerivAt
  have h2 := ((h0.fun_mul h0).fun_add (h1.fun_mul h1)).fun_mul (hf xx).hasFDerivAt
  have h3 : ∀ vv : E3, fderiv ℝ ps xx vv = (xx 0 ^ 2 + xx 1 ^ 2) * fderiv ℝ ff xx vv
      + 2 * ff xx * (xx 0 * vv 0 + xx 1 * vv 1) := by
    intro vv
    rw [hps, h2.fderiv]
    simp [coordCLM_apply]
    ring
  simp only [gradient_coord, h3, basisVec_apply]
  refine ⟨?_, ?_, ?_⟩ <;> simp

private lemma coords_zero {xx : E3} (hx : xx 0 ^ 2 + xx 1 ^ 2 = 0) : xx 0 = 0 ∧ xx 1 = 0 := by
  constructor <;> nlinarith [sq_nonneg (xx 0), sq_nonneg (xx 1)]

/-- `(∇g × k + 2 g e_z)·(∇f × k + 2 f e_z) = ∇g·∇ψ + 2 g x_h·∇ψ/s²` for `ψ = s² f`. -/
private lemma alg_diffusion {aa bb pp xx : E3} {ff gg : ℝ} (hb : ⟪bb, azimuthal xx⟫ = 0)
    (h0 : pp 0 = (xx 0 ^ 2 + xx 1 ^ 2) * aa 0 + 2 * ff * xx 0)
    (h1 : pp 1 = (xx 0 ^ 2 + xx 1 ^ 2) * aa 1 + 2 * ff * xx 1)
    (h2 : pp 2 = (xx 0 ^ 2 + xx 1 ^ 2) * aa 2) (hf : xx 0 ^ 2 + xx 1 ^ 2 = 0 → ff = 0) :
    ⟪cross bb (azimuthal xx) + (2 * gg) • basisVec 2, cross aa (azimuthal xx) + (2 * ff) • basisVec 2⟫
      = ⟪bb, pp⟫ + 2 * gg * (xx 0 * pp 0 + xx 1 * pp 1) / (xx 0 ^ 2 + xx 1 ^ 2) := by
  have hq : 2 * gg * (xx 0 * pp 0 + xx 1 * pp 1) / (xx 0 ^ 2 + xx 1 ^ 2)
      = 2 * gg * (xx 0 * aa 0 + xx 1 * aa 1 + 2 * ff) := by
    by_cases hx : xx 0 ^ 2 + xx 1 ^ 2 = 0
    · obtain ⟨z0, z1⟩ := coords_zero hx
      rw [hf hx, hx, z0, z1]; simp
    · rw [div_eq_iff hx, h0, h1]; ring
  rw [hq]
  rw [E3_inner, azimuthal_0, azimuthal_1, azimuthal_2] at hb
  rw [E3_inner, E3_inner, h0, h1, h2]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_0, cross_apply_1, cross_apply_2,
    azimuthal_0, azimuthal_1, azimuthal_2, basisVec_apply]
  simp
  linear_combination (aa 0 * xx 1 - aa 1 * xx 0) * hb

/-- `(ū × B̄)·(∇f × k + 2 f e_z) = g ū·∇ψ - W B̄_P·∇ψ` for `ψ = s² f`. -/
private lemma alg_induction {vv MM aa pp xx : E3} {ff gg ww : ℝ}
    (hM : (xx 0 ^ 2 + xx 1 ^ 2) * gg = ⟪MM, azimuthal xx⟫)
    (hv : (xx 0 ^ 2 + xx 1 ^ 2) * ww = ⟪vv, azimuthal xx⟫) (ha : ⟪aa, azimuthal xx⟫ = 0)
    (h0 : pp 0 = (xx 0 ^ 2 + xx 1 ^ 2) * aa 0 + 2 * ff * xx 0)
    (h1 : pp 1 = (xx 0 ^ 2 + xx 1 ^ 2) * aa 1 + 2 * ff * xx 1)
    (h2 : pp 2 = (xx 0 ^ 2 + xx 1 ^ 2) * aa 2) (hf : xx 0 ^ 2 + xx 1 ^ 2 = 0 → ff = 0) :
    ⟪cross vv MM, cross aa (azimuthal xx) + (2 * ff) • basisVec 2⟫
      = gg * ⟪vv, pp⟫ - ww * ⟪MM - gg • azimuthal xx, pp⟫ := by
  rw [E3_inner, azimuthal_0, azimuthal_1, azimuthal_2] at hM hv ha
  have hz : ff * (vv 0 * MM 1 - vv 1 * MM 0)
      = ff * (gg * (vv 0 * xx 0 + vv 1 * xx 1) - ww * (MM 0 * xx 0 + MM 1 * xx 1)) := by
    by_cases hx : xx 0 ^ 2 + xx 1 ^ 2 = 0
    · rw [hf hx]; simp
    · congr 1
      apply mul_left_cancel₀ hx
      linear_combination (-(vv 0 * xx 0 + vv 1 * xx 1)) * hM + (MM 0 * xx 0 + MM 1 * xx 1) * hv
  rw [E3_inner, E3_inner, E3_inner, h0, h1, h2]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_0, cross_apply_1,
    cross_apply_2, azimuthal_0, azimuthal_1, azimuthal_2, basisVec_apply]
  simp
  linear_combination (-(vv 0 * aa 0 + vv 1 * aa 1 + vv 2 * aa 2)) * hM
    + (MM 0 * aa 0 + MM 1 * aa 1 + MM 2 * aa 2) * hv + 2 * hz
    - (ww * gg * (xx 0 ^ 2 + xx 1 ^ 2)) * ha

/-- Only the azimuthal part of `B̄` acts on a field parallel to `k`. -/
private lemma alg_parallel {MM CC xx : E3} {gg : ℝ} (hx : xx 0 ^ 2 + xx 1 ^ 2 ≠ 0)
    (hM : (xx 0 ^ 2 + xx 1 ^ 2) * gg = ⟪MM, azimuthal xx⟫)
    (hC : ∀ cc, ⟪CC, cross (azimuthal xx) cc⟫ = 0) : ⟪MM, CC⟫ = ⟪gg • azimuthal xx, CC⟫ := by
  have h1 := hC (cross (azimuthal xx) MM)
  apply mul_left_cancel₀ hx
  rw [E3_inner] at h1 hM ⊢
  rw [E3_inner]
  simp only [PiLp.smul_apply, smul_eq_mul, cross_apply_0, cross_apply_1, cross_apply_2, azimuthal_0,
    azimuthal_1, azimuthal_2] at h1 hM ⊢
  linear_combination -h1 - (-(CC 0 * xx 1) + CC 1 * xx 0) * hM

/-- A field minus its azimuthal average has no azimuthal average. -/
private lemma axMeanField_sub_mean {BB : E3 → E3} (hB : Continuous BB) (xx : E3) :
    axMeanField (fun yy => BB yy - axMeanField BB yy) xx = 0 := by
  have hrew : (fun tt : ℝ => rotZ (-tt) (BB (rotZ tt xx) - axMeanField BB (rotZ tt xx))) =
      fun tt => rotZ (-tt) (BB (rotZ tt xx)) - axMeanField BB xx := by
    funext tt
    rw [rotZ_sub, axMeanField_rotZ, rotZ_neg_rotZ]
  have hint : IntervalIntegrable (fun tt : ℝ => rotZ (-tt) (BB (rotZ tt xx))) volume
      0 (2 * Real.pi) :=
    (continuous_rotZ.comp (continuous_id.neg.prodMk
      (hB.comp (continuous_rotZ.comp (continuous_id.prodMk continuous_const))))).intervalIntegrable _ _
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  change (2 * Real.pi)⁻¹ • ∫ tt in (0 : ℝ)..2 * Real.pi,
    rotZ (-tt) (BB (rotZ tt xx) - axMeanField BB (rotZ tt xx)) = 0
  rw [hrew, intervalIntegral.integral_sub hint intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ hpi, one_smul]
  exact sub_self _

/-- The weak equation of `g` tested with an axisymmetric function `ψ` supported away from the
axis. -/
theorem toroidal_weak {mu0 : ℝ} {Om : Set E3} (hO : IsOpen Om) (hb : Bornology.IsBounded Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {uu BB dB EE JJ : E3 → E3} {eta : ℝ}
    (hS : InductionAt mu0 Om Om (fun _ => eta) uu BB dB EE JJ) {gg dg WW : E3 → ℝ} {GW : E3 → E3}
    {Sr : E3 → ℝ} (hD : ToroidalData Om uu BB dB gg dg WW GW Sr) {ps : E3 → ℝ} (hp : ContDiff ℝ ∞ ps)
    (hs : HasCompactSupport ps) (hsub : tsupport ps ⊆ Om ∩ {xx | azimuthal xx ≠ 0})
    (hpax : ∀ tt : ℝ, ∀ xx, ps (rotZ tt xx) = ps xx) :
    ∫ xx in Om, ps xx * dg xx
      = -(eta * ∫ xx in Om, (⟪∇ gg xx, ∇ ps xx⟫
            + 2 * gg xx * (xx 0 * ∇ ps xx 0 + xx 1 * ∇ ps xx 1) / (xx 0 ^ 2 + xx 1 ^ 2)))
        + (∫ xx in Om, gg xx * ⟪uu xx, ∇ ps xx⟫)
        + ∫ xx in Om, ps xx * (⟪meridional (axMeanField BB) xx, GW xx⟫ + Sr xx) := by
  have hOm := hO.measurableSet
  have hsO : tsupport ps ⊆ Om := fun xx hx => (hsub hx).1
  have hp1 : ContDiff ℝ 1 ps := hp.of_le (by simp)
  have hs2 : ∀ xx : E3, xx 0 ^ 2 + xx 1 ^ 2 = 0 → xx ∉ tsupport ps := fun xx hx hm =>
    (hsub hm).2 (azimuthal_eq_zero hx)
  -- the function `f = ψ/s²`
  set ff : E3 → ℝ := fun xx => ps xx / (xx 0 ^ 2 + xx 1 ^ 2) with hff
  have hfs : ∀ xx : E3, (xx 0 ^ 2 + xx 1 ^ 2) * ff xx = ps xx := by
    intro xx
    by_cases hx : xx 0 ^ 2 + xx 1 ^ 2 = 0
    · rw [image_eq_zero_of_notMem_tsupport (hs2 xx hx), hx, zero_mul]
    · exact mul_div_cancel₀ _ hx
  have hf0 : ∀ xx : E3, xx 0 ^ 2 + xx 1 ^ 2 = 0 → ff xx = 0 := fun xx hx => by
    simp only [hff, hx, div_zero]
  have hf : ContDiff ℝ ∞ ff := by
    rw [contDiff_iff_contDiffAt]
    intro xx
    by_cases hx : xx ∈ tsupport ps
    · have h0 : xx 0 ^ 2 + xx 1 ^ 2 ≠ 0 := fun h => hs2 xx h hx
      exact hp.contDiffAt.div (((contDiff_coord contDiff_id 0).pow 2).add
        ((contDiff_coord contDiff_id 1).pow 2)).contDiffAt h0
    · have h1 : ff =ᶠ[𝓝 xx] fun _ => 0 := by
        filter_upwards [eventually_zero hx] with yy hy
        simp only [hff, hy, zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  have hfts : tsupport ff ⊆ tsupport ps :=
    closure_mono fun xx hx hz => hx (by simp only [hff, hz, zero_div])
  have hfcs : HasCompactSupport ff := IsCompact.of_isClosed_subset hs (isClosed_tsupport _) hfts
  have hfax : ∀ tt : ℝ, ∀ xx, ff (rotZ tt xx) = ff xx := fun tt xx => by
    simp only [hff, hpax, sq_rotZ]
  have hfd : Differentiable ℝ ff := hf.differentiable (by simp)
  -- the test field `f k` and its curl `V`
  set Ph : E3 → E3 := fun xx => ff xx • azimuthal xx with hPhd
  have hPh : ContDiff ℝ ∞ Ph := hf.smul contDiff_azimuthal
  have hPh1 : ContDiff ℝ 1 Ph := hPh.of_le (by simp)
  have hPhs : HasCompactSupport Ph := hfcs.smul_right
  have hPhax : ∀ tt : ℝ, ∀ xx, Ph (rotZ tt xx) = rotZ tt (Ph xx) := fun tt xx => by
    simp only [hPhd, hfax, azimuthal_rotZ, rotZ_smul]
  have hPhf : tsupport Ph ⊆ tsupport ff :=
    closure_mono fun xx hx hz => hx (by simp only [hPhd, hz, zero_smul])
  have hPhts : tsupport Ph ⊆ tsupport ps := hPhf.trans hfts
  set VV : E3 → E3 := curl Ph with hVd
  have hV : ContDiff ℝ ∞ VV := contDiff_curl hPh
  have hV1 : ContDiff ℝ 1 VV := hV.of_le (by simp)
  have hVc : Continuous VV := hV.continuous
  have hVs : HasCompactSupport VV := hasCompactSupport_curl hPhs
  have hVax : ∀ tt : ℝ, ∀ xx, VV (rotZ tt xx) = rotZ tt (VV xx) := curl_rotZ hPh1 hPhax
  have hVf : ∀ xx, VV xx = cross (∇ ff xx) (azimuthal xx) + (2 * ff xx) • basisVec 2 := fun xx =>
    curl_smul_azimuthal (hfd xx)
  have hVk : ∀ xx, ⟪VV xx, azimuthal xx⟫ = 0 := by
    intro xx
    rw [hVf, E3_inner]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_0, cross_apply_1, cross_apply_2,
      azimuthal_0, azimuthal_1, azimuthal_2, basisVec_apply]
    simp
    ring
  have hV0 : ∀ xx, xx ∉ tsupport ps → VV xx = 0 := fun xx hx => curl_eq_zero fun h => hx (hPhts h)
  have hVts : tsupport VV ⊆ tsupport ps := closure_minimal (fun xx hx => by
    by_contra h; exact hx (hV0 xx h)) (isClosed_tsupport _)
  have hCc : Continuous (curl VV) := continuous_curl hV1
  have hCs : HasCompactSupport (curl VV) := hasCompactSupport_curl hVs
  have hCax : ∀ tt : ℝ, ∀ xx, curl VV (rotZ tt xx) = rotZ tt (curl VV xx) := curl_rotZ hV1 hVax
  have hC0 : ∀ xx, xx ∉ tsupport ps → curl VV xx = 0 := fun xx hx => curl_eq_zero fun h => hx (hVts h)
  have hgps := gradient_sq_mul hfd hfs
  have hgfk := inner_gradient_azimuthal hfd hfax
  have hggk := inner_gradient_azimuthal (hD.g_smooth.differentiable one_ne_zero) hD.g_axisymmetric
  -- integrability on `Ω`
  have hJi := integrableOn_of_memLp hb hS.current
  have hui := integrableOn_of_memLp hb hS.velocity
  have hBc := hS.field_cont
  have hMc : Continuous (axMeanField BB) := continuous_axMeanField hBc
  have hcl : IsCompact (closure Om) := hb.isCompact_closure
  have hdi : IntegrableOn dB Om := (hS.rate_int.integrableOn_isCompact hcl).mono_set subset_closure
  have hBi : IntegrableOn BB Om := (hBc.locallyIntegrable.integrableOn_isCompact hcl).mono_set subset_closure
  have hubi : IntegrableOn (axMeanField uu) Om :=
    (integral_axMean_cross hOm hb hax (XX := fun _ => 0) continuous_const (fun _ _ => rfl) hui hBc).1
  -- Faraday's law
  have l1 : ∫ xx in Om, ps xx * dg xx = ∫ xx in Om, ⟪dB xx, Ph xx⟫ := by
    rw [integral_inner_axMean hOm hax hdi hPh.continuous.aestronglyMeasurable hPhax
      (integrableOn_norm_mul_cc hdi hPh.continuous hPhs)]
    refine integral_congr_ae ?_
    filter_upwards [hD.dg_field] with xx hx
    simp only [hPhd]
    rw [real_inner_smul_right, ← hx, ← hfs xx]
    ring
  have l2 : ∫ xx in Om, ⟪dB xx, Ph xx⟫ = -∫ xx in Om, ⟪EE xx, VV xx⟫ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hS.faraday Ph hPh1 hPhs,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · intro xx hx
      rw [hV0 xx fun h => hx (hsO h), inner_zero_right]
    · intro xx hx
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hsO (hPhts h)), inner_zero_right]
  -- Ohm's law
  have hBV : Continuous fun xx => cross (BB xx) (VV xx) := continuous_cross hBc hVc
  have hcr : ∀ aa : E3, cross aa 0 = 0 := fun aa => by
    apply E3_ext <;> simp [cross_apply_0, cross_apply_1, cross_apply_2]
  have hcs : ∀ {FF : E3 → E3}, HasCompactSupport fun xx => cross (FF xx) (VV xx) := fun {FF} =>
    hVs.mono fun xx hx hz => hx (by simp only [hz, hcr])
  have l3 : ∫ xx in Om, ⟪EE xx, VV xx⟫
      = mu0 * eta * (∫ xx in Om, ⟪JJ xx, VV xx⟫) - ∫ xx in Om, ⟪uu xx, cross (BB xx) (VV xx)⟫ := by
    rw [← integral_const_mul, ← integral_sub ((integrableOn_inner_cc hJi hVc hVs).const_mul _)
      (integrableOn_inner_cc hui hBV hcs)]
    refine integral_congr_ae ?_
    filter_upwards [hS.ohm] with xx hx
    rw [hx, inner_sub_left, real_inner_smul_left, inner_cross_cyc]
  -- the diffusive term
  have hAc : ContDiff ℝ 1 fun xx => gg xx • azimuthal xx := hD.g_smooth.smul contDiff_azimuthal
  have l4 : mu0 * ∫ xx in Om, ⟪JJ xx, VV xx⟫
      = ∫ xx in Om, (⟪∇ gg xx, ∇ ps xx⟫
            + 2 * gg xx * (xx 0 * ∇ ps xx 0 + xx 1 * ∇ ps xx 1) / (xx 0 ^ 2 + xx 1 ^ 2)) := by
    have hz : ∀ {FF : E3 → E3} (xx), xx ∉ Om → ⟪FF xx, curl VV xx⟫ = 0 := fun xx hx => by
      rw [hC0 xx fun h => hx (hsO h), inner_zero_right]
    have m1 : ∫ xx in Om, ⟪axMeanField BB xx, curl VV xx⟫
        = ∫ xx in Om, ⟪gg xx • azimuthal xx, curl VV xx⟫ := by
      refine setIntegral_congr_fun hOm fun xx hx => ?_
      by_cases h : xx 0 ^ 2 + xx 1 ^ 2 = 0
      · simp only [hC0 xx (hs2 xx h), inner_zero_right]
      · exact alg_parallel h (hD.g_field xx hx)
          (inner_curl_cross_azimuthal (hV.differentiable (by simp)) hVax hVk xx)
    rw [← hS.field.ampere VV hV1 hVs, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      integral_inner_axMean hOm hax hBi hCc.aestronglyMeasurable hCax
        (integrableOn_norm_mul_cc hBi hCc hCs), m1,
      setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_curl_symm hAc hV1 hVs,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Om)]
    · refine integral_congr_ae (.of_forall fun xx => ?_)
      simp only
      rw [curl_smul_azimuthal (hD.g_smooth.differentiable one_ne_zero xx), hVf]
      exact alg_diffusion (hggk xx) (hgps xx).1 (hgps xx).2.1 (hgps xx).2.2 (hf0 xx)
    · intro xx hx
      rw [hV0 xx fun h => hx (hsO h), inner_zero_right]
  -- the inductive term: the axisymmetric parts
  have hgpc := continuous_gradient hp1
  have hgpsc := hasCompactSupport_gradient hs
  have hMV : Continuous fun xx => cross (axMeanField BB xx) (VV xx) := continuous_cross hMc hVc
  have hgg : Continuous fun xx => gg xx • ∇ ps xx := hD.g_smooth.continuous.smul hgpc
  have hggs : HasCompactSupport fun xx => gg xx • ∇ ps xx :=
    hgpsc.mono fun xx hx hz => hx (by simp only [hz, smul_zero])
  have hWi := integrableOn_of_memLp hb hD.w_mem
  have hNc : Continuous fun xx => axMeanField BB xx - gg xx • azimuthal xx := hMc.sub hAc.continuous
  have l5 : ∫ xx in Om, ⟪uu xx, cross (axMeanField BB xx) (VV xx)⟫
      = (∫ xx in Om, gg xx * ⟪uu xx, ∇ ps xx⟫)
        + ∫ xx in Om, ps xx * ⟪meridional (axMeanField BB) xx, GW xx⟫ := by
    have m1 : ∫ xx in Om, gg xx * ⟪uu xx, ∇ ps xx⟫ = ∫ xx in Om, ⟪axMeanField uu xx, gg xx • ∇ ps xx⟫ := by
      rw [← integral_inner_axMean hOm hax hui hgg.aestronglyMeasurable
        (fun tt xx => by rw [hD.g_axisymmetric, gradient_rotZ hp1 hpax, rotZ_smul])
        (integrableOn_norm_mul_cc hui hgg hggs)]
      simp only [real_inner_smul_right]
    have m2 : IntegrableOn (fun xx => WW xx * ⟪axMeanField BB xx - gg xx • azimuthal xx, ∇ ps xx⟫) Om :=
      integrableOn_mul_cc hWi (hNc.inner hgpc) (hasCompactSupport_inner_right hgpsc)
    have m3 : ∫ xx in Om, ps xx * ⟪meridional (axMeanField BB) xx, GW xx⟫
        = -∫ xx in Om, WW xx * ⟪axMeanField BB xx - gg xx • azimuthal xx, ∇ ps xx⟫ := by
      rw [← neg_eq_iff_eq_neg, ← integral_shear hO hb hax hS hD hp hs hsO]
      exact setIntegral_congr_fun hOm fun xx hx => by simp only [meridional_eq (hD.g_field xx hx)]
    rw [integral_inner_axMean hOm hax hui hMV.aestronglyMeasurable
      (fun tt xx => by rw [axMeanField_rotZ, hVax, rotZ_cross]) (integrableOn_norm_mul_cc hui hMV hcs),
      m1, m3, ← sub_eq_add_neg, ← integral_sub (integrableOn_inner_cc hubi hgg hggs) m2]
    refine integral_congr_ae ?_
    filter_upwards [hD.w_flow, ae_restrict_mem hOm] with xx hw hx
    rw [← inner_cross_cyc, hVf, real_inner_smul_right]
    exact alg_induction (hD.g_field xx hx) hw (hgfk xx) (hgps xx).1 (hgps xx).2.1 (hgps xx).2.2 (hf0 xx)
  -- the inductive term: the nonaxisymmetric parts
  have hBpc : Continuous fun xx => BB xx - axMeanField BB xx := hBc.sub hMc
  have hBpi : IntegrableOn (fun xx => BB xx - axMeanField BB xx) Om :=
    (hBpc.locallyIntegrable.integrableOn_isCompact hcl).mono_set subset_closure
  have hBpV : Continuous fun xx => cross (BB xx - axMeanField BB xx) (VV xx) := continuous_cross hBpc hVc
  have hBp0 : ∀ xx, axMeanField (fun yy => BB yy - axMeanField BB yy) xx = 0 := fun xx =>
    axMeanField_sub_mean hBc xx
  have l6 : ∫ xx in Om, ⟪axMeanField uu xx, cross (BB xx - axMeanField BB xx) (VV xx)⟫ = 0 := by
    have hVu : AEStronglyMeasurable (fun xx => cross (VV xx) (axMeanField uu xx)) (volume.restrict Om) := by
      have h1 : Continuous fun qq : E3 × E3 => cross qq.1 qq.2 :=
        continuous_cross continuous_fst continuous_snd
      exact h1.comp_aestronglyMeasurable (hVc.aestronglyMeasurable.prodMk hubi.aestronglyMeasurable)
    obtain ⟨CV, hCV⟩ := hVs.exists_bound_of_continuous hVc
    obtain ⟨CB, hCB⟩ := hcl.exists_bound_of_continuousOn hBpc.continuousOn
    have h2 : IntegrableOn (fun xx => ‖BB xx - axMeanField BB xx‖ * ‖cross (VV xx) (axMeanField uu xx)‖) Om := by
      refine (hubi.norm.const_mul (|CB| * |CV|)).mono' (hBpc.norm.aestronglyMeasurable.mul hVu.norm) ?_
      filter_upwards [ae_restrict_mem hOm] with xx hx
      have h3 := (hCB xx (subset_closure hx)).trans (le_abs_self CB)
      have h4 : ‖cross (VV xx) (axMeanField uu xx)‖ ≤ |CV| * ‖axMeanField uu xx‖ :=
        (norm_cross_le _ _).trans (mul_le_mul_of_nonneg_right ((hCV xx).trans (le_abs_self CV)) (norm_nonneg _))
      rw [Real.norm_of_nonneg (by positivity), mul_assoc]
      exact mul_le_mul h3 h4 (norm_nonneg _) (abs_nonneg _)
    have h5 := integral_inner_axMean hOm hax hBpi hVu
      (fun tt xx => by rw [axMeanField_rotZ, hVax, rotZ_cross]) h2
    simp only [hBp0, inner_zero_left, integral_zero] at h5
    rw [← h5]
    refine integral_congr_ae (.of_forall fun xx => ?_)
    exact (real_inner_comm _ _).trans (inner_cross_cyc _ _ _)
  have l7 : ∫ xx in Om, ⟪uu xx, cross (BB xx - axMeanField BB xx) (VV xx)⟫ = ∫ xx in Om, ps xx * Sr xx := by
    have m1 : ∫ xx in Om, ⟪uu xx, cross (BB xx - axMeanField BB xx) (VV xx)⟫
        = ∫ xx in Om, ⟪uu xx - axMeanField uu xx, cross (BB xx - axMeanField BB xx) (VV xx)⟫ := by
      simp only [inner_sub_left]
      rw [integral_sub (integrableOn_inner_cc hui hBpV hcs) (integrableOn_inner_cc hubi hBpV hcs), l6,
        sub_zero]
    rw [m1]
    have m2 := hD.s_curl ff hf hfcs (hfts.trans hsub) hfax
    have m3 : ∫ xx in Om, ps xx * Sr xx = ∫ xx in Om, ff xx * (xx 0 ^ 2 + xx 1 ^ 2) * Sr xx :=
      integral_congr_ae (.of_forall fun xx => by simp only [← hfs xx]; ring)
    rw [m3, ← m2]
    refine integral_congr_ae (.of_forall fun xx => ?_)
    simp only [nonaxisymmetric]
    rw [inner_cross_cyc]
  have l8 : ∫ xx in Om, ⟪uu xx, cross (BB xx) (VV xx)⟫
      = (∫ xx in Om, ⟪uu xx, cross (axMeanField BB xx) (VV xx)⟫)
        + ∫ xx in Om, ⟪uu xx, cross (BB xx - axMeanField BB xx) (VV xx)⟫ := by
    rw [← integral_add (integrableOn_inner_cc hui hMV hcs) (integrableOn_inner_cc hui hBpV hcs)]
    refine integral_congr_ae (.of_forall fun xx => ?_)
    simp only
    rw [← inner_add_right]
    congr 1
    apply E3_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, cross_apply_0, cross_apply_1, cross_apply_2] <;>
      ring
  -- the last integral splits
  have l9 : ∫ xx in Om, ps xx * (⟪meridional (axMeanField BB) xx, GW xx⟫ + Sr xx)
      = (∫ xx in Om, ps xx * ⟪meridional (axMeanField BB) xx, GW xx⟫) + ∫ xx in Om, ps xx * Sr xx := by
    have m1 : IntegrableOn (fun xx => ps xx * ⟪meridional (axMeanField BB) xx, GW xx⟫) Om := by
      refine (integrableOn_inner_cc (integrableOn_of_memLp hb hD.gw_mem) (hp1.continuous.smul hNc)
        hs.smul_right).congr ?_
      filter_upwards [ae_restrict_mem hOm] with xx hx
      change ⟪GW xx, ps xx • (axMeanField BB xx - gg xx • azimuthal xx)⟫ = _
      rw [real_inner_smul_right, real_inner_comm, meridional_eq (hD.g_field xx hx)]
    have m2 : IntegrableOn (fun xx => ps xx * Sr xx) Om :=
      (integrableOn_mul_cc hD.s_int hp1.continuous hs).congr (.of_forall fun xx => mul_comm _ _)
    rw [← integral_add m1 m2]
    simp only [mul_add]
  rw [l1, l2, l3, l8, l5, l7, l9, ← l4]
  ring

end DynamoLaws
