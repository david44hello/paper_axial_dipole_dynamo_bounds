-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Basic

/-!
# The gradient of the poloidal flux function
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient

/-! ### Coordinate, cross-product and rotation helpers -/

private lemma vec3_apply_0 (a b c : ℝ) : (!₂[a, b, c] : E3) 0 = a := rfl
private lemma vec3_apply_1 (a b c : ℝ) : (!₂[a, b, c] : E3) 1 = b := rfl
private lemma vec3_apply_2 (a b c : ℝ) : (!₂[a, b, c] : E3) 2 = c := rfl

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

private lemma basisVec_self (i : Fin 3) : basisVec i i = 1 := by
  simp [basisVec]

private lemma basisVec_ne {i j : Fin 3} (h : i ≠ j) : basisVec i j = 0 := by
  simp [basisVec, h, h.symm]

private lemma vec3_eq_sum (a b c : ℝ) :
    (!₂[a, b, c] : E3) = a • basisVec 0 + b • basisVec 1 + c • basisVec 2 := by
  ext i
  fin_cases i
  · simp [vec3_apply_0, basisVec_self, basisVec_ne]
  · simp [vec3_apply_1, basisVec_self, basisVec_ne]
  · simp [vec3_apply_2, basisVec_self, basisVec_ne]

private lemma eq_sum_basisVec (x : E3) :
    x = x 0 • basisVec 0 + x 1 • basisVec 1 + x 2 • basisVec 2 := by
  ext i
  fin_cases i <;> simp [basisVec_self, basisVec_ne]

private lemma azimuthal_apply_0 (x : E3) : azimuthal x 0 = -x 1 := by
  simp [azimuthal, cross_apply_0, basisVec_self, basisVec_ne]

private lemma azimuthal_apply_1 (x : E3) : azimuthal x 1 = x 0 := by
  simp [azimuthal, cross_apply_1, basisVec_self, basisVec_ne]

private lemma azimuthal_apply_2 (x : E3) : azimuthal x 2 = 0 := by
  simp [azimuthal, cross_apply_2, basisVec_self, basisVec_ne]

private lemma azimuthal_eq_sum (x : E3) :
    azimuthal x = (-x 1) • basisVec 0 + x 0 • basisVec 1 := by
  ext i
  fin_cases i
  · simp [azimuthal_apply_0, basisVec_self, basisVec_ne]
  · simp [azimuthal_apply_1, basisVec_self, basisVec_ne]
  · simp [azimuthal_apply_2, basisVec_self, basisVec_ne]

private lemma real_inner_mul (r s : ℝ) : ⟪r, s⟫ = r * s := by
  have h1 : ⟪(1 : ℝ), (1 : ℝ)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]; norm_num
  have h2 : ⟪r • (1 : ℝ), s • (1 : ℝ)⟫ = r * s := by
    rw [inner_smul_left, inner_smul_right, h1]
    simp
  simpa using h2

private lemma toDual_eval (v w : E3) : InnerProductSpace.toDual ℝ E3 v w = ⟪v, w⟫ := by
  simp

private lemma inner_eq_sum (a b : E3) :
    ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [real_inner_mul]

private lemma inner_basisVec (a : E3) (i : Fin 3) : ⟪a, basisVec i⟫ = a i := by
  rw [inner_eq_sum]
  fin_cases i <;> simp [basisVec_self, basisVec_ne]

private lemma norm_sq_eq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  ring

private lemma abs_coord_le_norm (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq]
    fin_cases i
    · change (x 0) ^ 2 ≤ _; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    · change (x 1) ^ 2 ≤ _; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    · change (x 2) ^ 2 ≤ _; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg x)] at h

private lemma norm_azimuthal_le (x : E3) : ‖azimuthal x‖ ≤ ‖x‖ := by
  have hsq : ‖azimuthal x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, azimuthal_apply_0, azimuthal_apply_1, azimuthal_apply_2]
    nlinarith [sq_nonneg (x 2)]
  have h := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at h

private lemma norm_cross_le (a b : E3) : ‖cross a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hsq : ‖cross a b‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq, norm_sq_eq, norm_sq_eq,
      cross_apply_0, cross_apply_1, cross_apply_2]
    have hlag : (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
        (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 =
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) := by ring
    nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]
  have h := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b))] at h

private lemma cross_sub_right (a b c : E3) : cross a (b - c) = cross a b - cross a c := by
  ext i
  fin_cases i
  · simp [cross_apply_0]; ring
  · simp [cross_apply_1]; ring
  · simp [cross_apply_2]; ring

private def coordCLM (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma coordCLM_apply (i : Fin 3) (x : E3) : coordCLM i x = x i := rfl

private lemma clm_add_apply (L1 L2 : E3 →L[ℝ] ℝ) (v : E3) :
    (L1 + L2) v = L1 v + L2 v := by simp

private lemma clm_smul_apply (c : ℝ) (L : E3 →L[ℝ] ℝ) (v : E3) :
    (c • L) v = c • L v := by simp

private lemma integral_clm_apply {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : α → E3 →L[ℝ] E} (hf : Integrable f μ) (v : E3) :
    (∫ a, f a ∂μ) v = ∫ a, f a v ∂μ :=
  ((ContinuousLinearMap.apply ℝ E v).integral_comp_comm hf).symm

private lemma continuous_coord (i : Fin 3) : Continuous (fun x : E3 => x i) :=
  (coordCLM i).continuous

private lemma hasFDerivAt_coord (i : Fin 3) (x : E3) :
    HasFDerivAt (fun y : E3 => y i) (coordCLM i) x :=
  (coordCLM i).hasFDerivAt

private lemma continuous_vec3 {α : Type*} [TopologicalSpace α] {f0 f1 f2 : α → ℝ}
    (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) :
    Continuous (fun a => (!₂[f0 a, f1 a, f2 a] : E3)) := by
  have h : (fun a => (!₂[f0 a, f1 a, f2 a] : E3)) =
      fun a => f0 a • basisVec 0 + f1 a • basisVec 1 + f2 a • basisVec 2 := by
    funext a; exact vec3_eq_sum _ _ _
  rw [h]
  exact ((h0.smul continuous_const).add (h1.smul continuous_const)).add (h2.smul continuous_const)

private lemma continuous_cross {α : Type*} [TopologicalSpace α] {a b : α → E3}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => cross (a t) (b t)) := by
  unfold cross
  refine continuous_vec3 ?_ ?_ ?_
  · exact (((continuous_coord 1).comp ha).mul ((continuous_coord 2).comp hb)).sub
      (((continuous_coord 2).comp ha).mul ((continuous_coord 1).comp hb))
  · exact (((continuous_coord 2).comp ha).mul ((continuous_coord 0).comp hb)).sub
      (((continuous_coord 0).comp ha).mul ((continuous_coord 2).comp hb))
  · exact (((continuous_coord 0).comp ha).mul ((continuous_coord 1).comp hb)).sub
      (((continuous_coord 1).comp ha).mul ((continuous_coord 0).comp hb))

private lemma continuous_azimuthal : Continuous azimuthal :=
  continuous_cross continuous_const continuous_id

private def crossCLM (a : E3) : E3 →L[ℝ] E3 :=
  (a 1 • coordCLM 2 - a 2 • coordCLM 1).smulRight (basisVec 0) +
  (a 2 • coordCLM 0 - a 0 • coordCLM 2).smulRight (basisVec 1) +
  (a 0 • coordCLM 1 - a 1 • coordCLM 0).smulRight (basisVec 2)

private lemma crossCLM_apply (a b : E3) : crossCLM a b = cross a b := by
  rw [cross, vec3_eq_sum]
  simp [crossCLM, ContinuousLinearMap.smulRight_apply, coordCLM_apply]

/-! ### Properties of `rotZ` -/

private lemma rotZ_add (s t : ℝ) (x : E3) : rotZ s (rotZ t x) = rotZ (s + t) x := by
  ext i
  fin_cases i
  · change rotZ s (rotZ t x) 0 = rotZ (s + t) x 0
    simp only [rotZ_apply_0, rotZ_apply_1, Real.cos_add, Real.sin_add]; ring
  · change rotZ s (rotZ t x) 1 = rotZ (s + t) x 1
    simp only [rotZ_apply_0, rotZ_apply_1, Real.cos_add, Real.sin_add]; ring
  · rfl

private lemma rotZ_zero (x : E3) : rotZ 0 x = x := by
  ext i
  fin_cases i <;> simp [rotZ_apply_0, rotZ_apply_1, rotZ_apply_2]

private lemma rotZ_add_two_pi (t : ℝ) (x : E3) : rotZ (t + 2 * Real.pi) x = rotZ t x := by
  ext i
  fin_cases i <;>
    simp [rotZ_apply_0, rotZ_apply_1, rotZ_apply_2, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma rotZ_neg_add_two_pi (t : ℝ) (x : E3) :
    rotZ (-(t + 2 * Real.pi)) x = rotZ (-t) x := by
  have h := (rotZ_add_two_pi (-(t + 2 * Real.pi)) x).symm
  have heq : -(t + 2 * Real.pi) + 2 * Real.pi = -t := by ring
  rwa [heq] at h

private lemma rotZ_neg_add (t : ℝ) (x : E3) : rotZ (-t) (rotZ t x) = x := by
  rw [rotZ_add, neg_add_cancel, rotZ_zero]

private lemma rotZ_add_neg (t : ℝ) (x : E3) : rotZ t (rotZ (-t) x) = x := by
  rw [rotZ_add, add_neg_cancel, rotZ_zero]

private lemma rotZ_zero_vec (t : ℝ) : rotZ t 0 = 0 := by
  ext i
  fin_cases i <;> simp [rotZ_apply_0, rotZ_apply_1, rotZ_apply_2]

private lemma rotZ_sub (t : ℝ) (x y : E3) : rotZ t (x - y) = rotZ t x - rotZ t y := by
  ext i
  fin_cases i
  · simp [rotZ_apply_0]; ring
  · simp [rotZ_apply_1]; ring
  · simp [rotZ_apply_2]

private lemma rotZ_smul (t c : ℝ) (x : E3) : rotZ t (c • x) = c • rotZ t x := by
  ext i
  fin_cases i
  · simp [rotZ_apply_0]; ring
  · simp [rotZ_apply_1]; ring
  · simp [rotZ_apply_2]

private def rotZEquiv (tt : ℝ) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := rotZ tt
  map_add' x y := by
    ext i
    fin_cases i
    · simp [rotZ_apply_0]; ring
    · simp [rotZ_apply_1]; ring
    · simp [rotZ_apply_2]
  map_smul' c x := by
    simpa using rotZ_smul tt c x
  invFun := rotZ (-tt)
  left_inv x := rotZ_neg_add tt x
  right_inv x := rotZ_add_neg tt x
  norm_map' x := norm_rotZ tt x

private lemma rotZEquiv_apply (tt : ℝ) (x : E3) : rotZEquiv tt x = rotZ tt x := rfl

private lemma continuous_rotZ_uncurry : Continuous (fun p : ℝ × E3 => rotZ p.1 p.2) := by
  unfold rotZ
  refine continuous_vec3 ?_ ?_ ?_
  · exact ((Real.continuous_cos.comp continuous_fst).mul
      ((continuous_coord 0).comp continuous_snd)).sub
      ((Real.continuous_sin.comp continuous_fst).mul
      ((continuous_coord 1).comp continuous_snd))
  · exact ((Real.continuous_sin.comp continuous_fst).mul
      ((continuous_coord 0).comp continuous_snd)).add
      ((Real.continuous_cos.comp continuous_fst).mul
      ((continuous_coord 1).comp continuous_snd))
  · exact (continuous_coord 2).comp continuous_snd

private lemma rotZ_cross (t : ℝ) (a b : E3) :
    cross (rotZ t a) (rotZ t b) = rotZ t (cross a b) := by
  ext i
  fin_cases i
  · change cross (rotZ t a) (rotZ t b) 0 = rotZ t (cross a b) 0
    simp only [cross_apply_0, cross_apply_1, cross_apply_2,
      rotZ_apply_0, rotZ_apply_1, rotZ_apply_2]; ring
  · change cross (rotZ t a) (rotZ t b) 1 = rotZ t (cross a b) 1
    simp only [cross_apply_0, cross_apply_1, cross_apply_2,
      rotZ_apply_0, rotZ_apply_1, rotZ_apply_2]; ring
  · change cross (rotZ t a) (rotZ t b) 2 = rotZ t (cross a b) 2
    simp only [cross_apply_0, cross_apply_1, cross_apply_2,
      rotZ_apply_0, rotZ_apply_1, rotZ_apply_2]
    have hsc := Real.sin_sq_add_cos_sq t
    calc (Real.cos t * a 0 - Real.sin t * a 1) * (Real.sin t * b 0 + Real.cos t * b 1) -
          (Real.sin t * a 0 + Real.cos t * a 1) * (Real.cos t * b 0 - Real.sin t * b 1)
        = (Real.sin t ^ 2 + Real.cos t ^ 2) * (a 0 * b 1 - a 1 * b 0) := by ring
      _ = a 0 * b 1 - a 1 * b 0 := by rw [hsc, one_mul]

private lemma inner_rotZ (t : ℝ) (a b : E3) : ⟪rotZ t a, rotZ t b⟫ = ⟪a, b⟫ := by
  simp only [inner_eq_sum, rotZ_apply_0, rotZ_apply_1, rotZ_apply_2]
  have hsc := Real.sin_sq_add_cos_sq t
  calc (Real.cos t * a 0 - Real.sin t * a 1) * (Real.cos t * b 0 - Real.sin t * b 1) +
        (Real.sin t * a 0 + Real.cos t * a 1) * (Real.sin t * b 0 + Real.cos t * b 1) +
        a 2 * b 2
      = (Real.sin t ^ 2 + Real.cos t ^ 2) * (a 0 * b 0 + a 1 * b 1) + a 2 * b 2 := by ring
    _ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by rw [hsc, one_mul]

private lemma rotZ_basisVec_2 (t : ℝ) : rotZ t (basisVec 2) = basisVec 2 := by
  ext i
  fin_cases i <;> simp [rotZ_apply_0, rotZ_apply_1, rotZ_apply_2, basisVec_self, basisVec_ne]

private lemma azimuthal_rotZ (t : ℝ) (x : E3) : azimuthal (rotZ t x) = rotZ t (azimuthal x) := by
  unfold azimuthal
  conv_lhs => rw [← rotZ_basisVec_2 t]
  exact rotZ_cross t (basisVec 2) x

private def e3EquivFun : E3 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x i := x i
  invFun f := !₂[f 0, f 1, f 2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl

private lemma det_rotZEquiv (tt : ℝ) :
    LinearMap.det (rotZEquiv tt).toLinearEquiv.toLinearMap = 1 := by
  let b : Module.Basis (Fin 3) ℝ E3 := Module.Basis.ofEquivFun e3EquivFun
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have hbj : ∀ j : Fin 3, b j = basisVec j := by
    intro j
    ext i
    have h1 : b.repr (b j) i = (Finsupp.single j (1 : ℝ)) i := by
      rw [Module.Basis.repr_self]
    have h2 : b.repr (b j) i = (b j) i := Module.Basis.ofEquivFun_repr_apply e3EquivFun (b j) i
    rw [← h2, h1]
    fin_cases j <;> fin_cases i <;> simp [Finsupp.single_apply, basisVec_self, basisVec_ne]
  have hM : ∀ i j : Fin 3,
      LinearMap.toMatrix b b (rotZEquiv tt).toLinearEquiv.toLinearMap i j =
      rotZ tt (basisVec j) i := by
    intro i j
    rw [LinearMap.toMatrix_apply, hbj j, Module.Basis.ofEquivFun_repr_apply]
    rfl
  simp only [hM, rotZ_apply_0, rotZ_apply_1, rotZ_apply_2, basisVec_self,
    basisVec_ne (by decide : (0 : Fin 3) ≠ 1), basisVec_ne (by decide : (0 : Fin 3) ≠ 2),
    basisVec_ne (by decide : (1 : Fin 3) ≠ 0), basisVec_ne (by decide : (1 : Fin 3) ≠ 2),
    basisVec_ne (by decide : (2 : Fin 3) ≠ 0), basisVec_ne (by decide : (2 : Fin 3) ≠ 1)]
  have hsc := Real.sin_sq_add_cos_sq tt
  nlinarith

private lemma measurePreserving_rotZ (tt : ℝ) :
    MeasurePreserving (rotZ tt) volume volume := by
  have hmeas : Measurable (rotZ tt) := (rotZEquiv tt).continuous.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  have hpre : rotZ tt ⁻¹' s = (rotZEquiv (-tt)).toLinearEquiv.toLinearMap '' s := by
    ext x
    constructor
    · intro hx
      exact ⟨rotZ tt x, hx, rotZ_neg_add tt x⟩
    · rintro ⟨y, hy, rfl⟩
      change rotZ tt (rotZ (-tt) y) ∈ s
      rwa [rotZ_add_neg tt y]
  rw [hpre, Measure.addHaar_image_linearMap, det_rotZEquiv (-tt)]
  simp

private lemma measurePreserving_rotZ_restrict {Om : Set E3} (hO : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) (tt : ℝ) :
    MeasurePreserving (rotZ tt) (volume.restrict Om) (volume.restrict Om) := by
  have hmeas : Measurable (rotZ tt) := (rotZEquiv tt).continuous.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  have hset : rotZ tt ⁻¹' s ∩ Om = rotZ tt ⁻¹' (s ∩ Om) := by
    ext x; simp [hax tt x]
  rw [hset]
  exact (measurePreserving_rotZ tt).measure_preimage (hs.inter hO).nullMeasurableSet

private lemma rotZ_measurableEmbedding (tt : ℝ) : MeasurableEmbedding (rotZ tt) :=
  (rotZEquiv tt).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding

private lemma integral_rotZ_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (tt : ℝ) (f : E3 → E) :
    ∫ x, f (rotZ tt x) = ∫ x, f x :=
  (measurePreserving_rotZ tt).integral_comp (rotZ_measurableEmbedding tt) f

private lemma setIntegral_rotZ_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Om : Set E3} (hO : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) (tt : ℝ) (f : E3 → E) :
    ∫ x in Om, f (rotZ tt x) = ∫ x in Om, f x :=
  (measurePreserving_rotZ_restrict hO hax tt).integral_comp (rotZ_measurableEmbedding tt) f

/-! ### Azimuthal average helpers -/

private lemma intervalIntegral_rotZ_comm (tt a b : ℝ) (f : ℝ → E3) :
    (∫ s in a..b, rotZ tt (f s)) = rotZ tt (∫ s in a..b, f s) := by
  let L : E3 →L[ℝ] E3 := (rotZEquiv tt).toContinuousLinearEquiv.toContinuousLinearMap
  let Linv : E3 →L[ℝ] E3 := (rotZEquiv (-tt)).toContinuousLinearEquiv.toContinuousLinearMap
  by_cases hf : IntervalIntegrable f volume a b
  · exact L.intervalIntegral_comp_comm hf
  · have hf' : ¬ IntervalIntegrable (fun s => rotZ tt (f s)) volume a b := by
      intro h
      apply hf
      have h1 : IntegrableOn (fun s => Linv (rotZ tt (f s))) (Ioc a b) volume :=
        Linv.integrable_comp h.1
      have h2 : IntegrableOn (fun s => Linv (rotZ tt (f s))) (Ioc b a) volume :=
        Linv.integrable_comp h.2
      have heq : (fun s => Linv (rotZ tt (f s))) = f := by
        funext s; exact rotZ_neg_add tt (f s)
      rw [heq] at h1 h2
      exact ⟨h1, h2⟩
    rw [intervalIntegral.integral_undef hf', intervalIntegral.integral_undef hf, rotZ_zero_vec]

private lemma axMeanField_rotZ_aux (FF : E3 → E3) (tt : ℝ) (xx : E3) :
    axMeanField FF (rotZ tt xx) = rotZ tt (axMeanField FF xx) := by
  unfold axMeanField
  have h1 : (fun s => rotZ (-s) (FF (rotZ s (rotZ tt xx)))) =
      fun s => rotZ tt (rotZ (-(s + tt)) (FF (rotZ (s + tt) xx))) := by
    funext s
    rw [rotZ_add s tt xx, rotZ_add tt (-(s + tt))]
    have heq : tt + -(s + tt) = -s := by ring
    rw [heq]
  rw [h1, intervalIntegral_rotZ_comm, ← rotZ_smul]
  congr 2
  let g : ℝ → E3 := fun s => rotZ (-s) (FF (rotZ s xx))
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro s
    simp only [g, rotZ_add_two_pi, rotZ_neg_add_two_pi]
  change (∫ s in (0 : ℝ)..2 * Real.pi, g (s + tt)) = ∫ s in (0 : ℝ)..2 * Real.pi, g s
  rw [intervalIntegral.integral_comp_add_right g tt]
  rw [zero_add, add_comm (2 * Real.pi) tt]
  simpa [zero_add] using hper.intervalIntegral_add_eq tt 0

private lemma continuous_axMeanField_aux {BB : E3 → E3} (hB : Continuous BB) :
    Continuous (axMeanField BB) := by
  unfold axMeanField
  have hint : Continuous (fun xx : E3 => ∫ tt in (0 : ℝ)..2 * Real.pi, rotZ (-tt) (BB (rotZ tt xx))) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * Real.pi)
    change Continuous (fun p : E3 × ℝ => rotZ (-p.2) (BB (rotZ p.2 p.1)))
    have h1 : Continuous (fun p : E3 × ℝ => rotZ p.2 p.1) :=
      continuous_rotZ_uncurry.comp (continuous_snd.prodMk continuous_fst)
    exact continuous_rotZ_uncurry.comp ((continuous_neg.comp continuous_snd).prodMk (hB.comp h1))
  exact hint.const_smul (2 * Real.pi)⁻¹

private lemma axMean_rotZ (ff : E3 → ℝ) (tt : ℝ) (yy : E3) :
    axMean ff (rotZ tt yy) = axMean ff yy := by
  unfold axMean
  congr 1
  let g : ℝ → ℝ := fun s => ff (rotZ s yy)
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro s; simp only [g, rotZ_add_two_pi]
  have h1 : (fun s => ff (rotZ s (rotZ tt yy))) = fun s => g (s + tt) := by
    funext s; simp only [g, rotZ_add]
  rw [h1, intervalIntegral.integral_comp_add_right g tt]
  rw [zero_add, add_comm (2 * Real.pi) tt]
  simpa [zero_add] using hper.intervalIntegral_add_eq tt 0

private lemma axMeanField_coord_2 {BB : E3 → E3} (hB : Continuous BB) (x : E3) :
    axMeanField BB x 2 = axMean (fun y => BB y 2) x := by
  unfold axMeanField axMean
  have hcont : Continuous (fun t : ℝ => rotZ (-t) (BB (rotZ t x))) :=
    continuous_rotZ_uncurry.comp
      (continuous_neg.prodMk (hB.comp (continuous_rotZ_uncurry.comp (continuous_id.prodMk continuous_const))))
  have hint : IntervalIntegrable (fun t : ℝ => rotZ (-t) (BB (rotZ t x))) volume 0 (2 * Real.pi) :=
    hcont.intervalIntegrable 0 (2 * Real.pi)
  change coordCLM 2 ((2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi, rotZ (-t) (BB (rotZ t x))) = _
  rw [map_smul, ← (coordCLM 2).intervalIntegral_comp_comm hint]
  simp [coordCLM_apply, rotZ_apply_2, smul_eq_mul]

private lemma axMeanField_idem (FF : E3 → E3) (x : E3) :
    axMeanField (axMeanField FF) x = axMeanField FF x := by
  change (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi, rotZ (-t) (axMeanField FF (rotZ t x)) =
    axMeanField FF x
  have h1 : (fun t => rotZ (-t) (axMeanField FF (rotZ t x))) = fun _ => axMeanField FF x := by
    funext t
    rw [axMeanField_rotZ_aux, rotZ_neg_add]
  rw [h1, intervalIntegral.integral_const, sub_zero, smul_smul]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ hpi, one_smul]

private lemma axMeanField_sub_axMeanField {BB : E3 → E3} (hB : Continuous BB) (x : E3) :
    axMeanField (fun y => BB y - axMeanField BB y) x = 0 := by
  have hM := continuous_axMeanField_aux hB
  change (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
      rotZ (-t) (BB (rotZ t x) - axMeanField BB (rotZ t x)) = 0
  have h1 : (fun t => rotZ (-t) (BB (rotZ t x) - axMeanField BB (rotZ t x))) =
      fun t => rotZ (-t) (BB (rotZ t x)) - rotZ (-t) (axMeanField BB (rotZ t x)) := by
    funext t; exact rotZ_sub (-t) _ _
  have hc1 : Continuous (fun t : ℝ => rotZ (-t) (BB (rotZ t x))) :=
    continuous_rotZ_uncurry.comp
      (continuous_neg.prodMk (hB.comp (continuous_rotZ_uncurry.comp (continuous_id.prodMk continuous_const))))
  have hc2 : Continuous (fun t : ℝ => rotZ (-t) (axMeanField BB (rotZ t x))) :=
    continuous_rotZ_uncurry.comp
      (continuous_neg.prodMk (hM.comp (continuous_rotZ_uncurry.comp (continuous_id.prodMk continuous_const))))
  rw [h1, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    smul_sub]
  change axMeanField BB x - axMeanField (axMeanField BB) x = 0
  rw [axMeanField_idem, sub_self]

/-! ### Weak divergence-free property of `axMeanField BB` -/

private lemma gradient_eq_zero_of_notMem_tsupport {ph : E3 → ℝ} {x : E3}
    (hx : x ∉ tsupport ph) : ∇ ph x = 0 := by
  have hmem : (tsupport ph)ᶜ ∈ 𝓝 x := (isClosed_tsupport ph).isOpen_compl.mem_nhds hx
  have hev : ph =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hmem] with y hy
    by_contra hne
    exact hy (subset_tsupport ph hne)
  have hfd : fderiv ℝ ph x = 0 := by
    rw [hev.fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  simp [gradient, hfd]

private lemma gradient_comp_rotZ {ph : E3 → ℝ} (hph : ContDiff ℝ 1 ph) (t : ℝ) (x : E3) :
    ∇ (fun y => ph (rotZ (-t) y)) x = rotZ t (∇ ph (rotZ (-t) x)) := by
  have hd : HasFDerivAt ph (InnerProductSpace.toDual ℝ E3 (∇ ph (rotZ (-t) x))) (rotZ (-t) x) :=
    hasGradientAt_iff_hasFDerivAt.1 (hph.differentiable one_ne_zero (rotZ (-t) x)).hasGradientAt
  have hrot : HasFDerivAt (rotZ (-t))
      (rotZEquiv (-t)).toContinuousLinearEquiv.toContinuousLinearMap x :=
    (rotZEquiv (-t)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hcomp : HasFDerivAt (fun y => ph (rotZ (-t) y))
      ((InnerProductSpace.toDual ℝ E3 (∇ ph (rotZ (-t) x))).comp
        (rotZEquiv (-t)).toContinuousLinearEquiv.toContinuousLinearMap) x :=
    hd.comp x hrot
  have hdual : (InnerProductSpace.toDual ℝ E3 (∇ ph (rotZ (-t) x))).comp
      (rotZEquiv (-t)).toContinuousLinearEquiv.toContinuousLinearMap =
      InnerProductSpace.toDual ℝ E3 (rotZ t (∇ ph (rotZ (-t) x))) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, toDual_eval]
    change ⟪∇ ph (rotZ (-t) x), rotZ (-t) v⟫ = ⟪rotZ t (∇ ph (rotZ (-t) x)), v⟫
    rw [← inner_rotZ t, rotZ_add_neg]
  rw [hdual] at hcomp
  exact (hasGradientAt_iff_hasFDerivAt.2 hcomp).gradient

private lemma axMeanField_weak_div_zero {BB : E3 → E3} (hB : Continuous BB)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪BB xx, ∇ ph xx⟫ = 0)
    (ph : E3 → ℝ) (hph : ContDiff ℝ 1 ph) (hsupp : HasCompactSupport ph) :
    ∫ xx, ⟪axMeanField BB xx, ∇ ph xx⟫ = 0 := by
  have hgrad_cont : Continuous (∇ ph) := continuous_gradient hph
  have hrot_div : ∀ t : ℝ, ∫ x, ⟪rotZ (-t) (BB (rotZ t x)), ∇ ph x⟫ = 0 := by
    intro t
    let ph_t : E3 → ℝ := fun y => ph (rotZ (-t) y)
    have hph_t : ContDiff ℝ 1 ph_t :=
      hph.comp (rotZEquiv (-t)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    have hsupp_t : HasCompactSupport ph_t :=
      hsupp.comp_homeomorph (rotZEquiv (-t)).toContinuousLinearEquiv.toHomeomorph
    have h0 := hg ph_t hph_t hsupp_t
    have h1 : (fun y => ⟪BB y, ∇ ph_t y⟫) = fun y => ⟪BB y, rotZ t (∇ ph (rotZ (-t) y))⟫ := by
      funext y; rw [gradient_comp_rotZ hph t y]
    rw [h1, ← integral_rotZ_eq t (fun y => ⟪BB y, rotZ t (∇ ph (rotZ (-t) y))⟫)] at h0
    have h2 : (fun x => ⟪BB (rotZ t x), rotZ t (∇ ph (rotZ (-t) (rotZ t x)))⟫) =
        fun x => ⟪rotZ (-t) (BB (rotZ t x)), ∇ ph x⟫ := by
      funext x
      rw [rotZ_neg_add, ← inner_rotZ (-t), rotZ_neg_add]
    rwa [h2] at h0
  let μt : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let G : ℝ × E3 → ℝ := fun p => ⟪rotZ (-p.1) (BB (rotZ p.1 p.2)), ∇ ph p.2⟫
  have hG_cont : Continuous G := by
    refine Continuous.inner ?_ (hgrad_cont.comp continuous_snd)
    have h1 : Continuous (fun p : ℝ × E3 => rotZ p.1 p.2) := continuous_rotZ_uncurry
    exact continuous_rotZ_uncurry.comp ((continuous_neg.comp continuous_fst).prodMk (hB.comp h1))
  have hG_int : Integrable G (μt.prod volume) := by
    let S : Set (ℝ × E3) := Icc (0 : ℝ) (2 * Real.pi) ×ˢ tsupport ph
    have hS_comp : IsCompact S := isCompact_Icc.prod hsupp
    have hS_int : IntegrableOn G S (volume.prod volume) :=
      hG_cont.continuousOn.integrableOn_compact hS_comp
    have hsub : IntegrableOn G (Ioc (0 : ℝ) (2 * Real.pi) ×ˢ (univ : Set E3)) (volume.prod volume) := by
      have hsub1 : IntegrableOn G (Ioc (0 : ℝ) (2 * Real.pi) ×ˢ tsupport ph) (volume.prod volume) :=
        hS_int.mono_set (prod_mono Ioc_subset_Icc_self Subset.rfl)
      have hmeas1 : MeasurableSet (Ioc (0 : ℝ) (2 * Real.pi) ×ˢ tsupport ph) :=
        measurableSet_Ioc.prod (isClosed_tsupport ph).measurableSet
      rw [IntegrableOn, ← Measure.restrict_restrict_of_subset
        (prod_mono Subset.rfl (subset_univ (tsupport ph)))] at hsub1
      have hind : Integrable ((Ioc (0 : ℝ) (2 * Real.pi) ×ˢ tsupport ph).indicator G)
          ((volume.prod volume).restrict (Ioc (0 : ℝ) (2 * Real.pi) ×ˢ (univ : Set E3))) :=
        (integrable_indicator_iff hmeas1).mpr hsub1
      refine hind.congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with ⟨t, x⟩ ⟨ht, _⟩
      by_cases hx : x ∈ tsupport ph
      · have hmem : (t, x) ∈ Ioc (0 : ℝ) (2 * Real.pi) ×ˢ tsupport ph := ⟨ht, hx⟩
        exact Set.indicator_of_mem hmem G
      · have hnmem : (t, x) ∉ Ioc (0 : ℝ) (2 * Real.pi) ×ˢ tsupport ph := fun h => hx h.2
        rw [Set.indicator_of_notMem hnmem]
        symm
        dsimp only [G]
        rw [gradient_eq_zero_of_notMem_tsupport hx, inner_zero_right]
    have hprod : μt.prod (volume : Measure E3) =
        (volume.prod volume).restrict (Ioc (0 : ℝ) (2 * Real.pi) ×ˢ (univ : Set E3)) := by
      have h := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure E3))
        (Ioc (0 : ℝ) (2 * Real.pi)) (univ : Set E3)
      first | simpa [μt, Measure.restrict_univ] using h | simpa [μt, Measure.restrict_univ] using h.symm
    rw [hprod]
    exact hsub
  have hswap := MeasureTheory.integral_integral_swap (f := fun t x => G (t, x)) hG_int
  have hlhs : ∫ t, (∫ x, G (t, x)) ∂μt = 0 := by
    simp only [G, hrot_div, integral_zero]
  rw [hlhs] at hswap
  have hrhs : (fun x => ∫ t, G (t, x) ∂μt) = fun x => (2 * Real.pi) * ⟪axMeanField BB x, ∇ ph x⟫ := by
    funext x
    have hcx : Continuous (fun t : ℝ => rotZ (-t) (BB (rotZ t x))) :=
      continuous_rotZ_uncurry.comp
        (continuous_neg.prodMk (hB.comp (continuous_rotZ_uncurry.comp (continuous_id.prodMk continuous_const))))
    have hix : Integrable (fun t : ℝ => rotZ (-t) (BB (rotZ t x))) μt :=
      (hcx.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    let L : E3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E3 (∇ ph x)
    have hG_eq : (fun t => G (t, x)) = fun t => L (rotZ (-t) (BB (rotZ t x))) := by
      funext t
      simp only [G, L, toDual_eval]
      exact real_inner_comm _ _
    rw [hG_eq, L.integral_comp_comm hix]
    simp only [L, toDual_eval]
    rw [real_inner_comm]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hmean : ∫ t, rotZ (-t) (BB (rotZ t x)) ∂μt = (2 * Real.pi) • axMeanField BB x := by
      unfold axMeanField
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        smul_smul, mul_inv_cancel₀ hpi, one_smul]
    rw [hmean, inner_smul_left]
    congr 1
  rw [hrhs, integral_const_mul] at hswap
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hswap.symm).resolve_left hpi

/-! ### Differentiating parameter-dependent integrals over compactly supported domains -/

private lemma hasFDerivAt_integral_of_compact_ae
    {α E : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} {K : Set α} (hK : IsCompact K) (hK_fin : μ K < ⊤)
    (hK_ae : ∀ᵐ a ∂μ, a ∈ K)
    {G : α → E3 → E} {G' : α → E3 → E3 →L[ℝ] E} {x₀ : E3}
    (hG_cont : ContinuousOn (fun p : α × E3 => G p.1 p.2) (K ×ˢ Metric.closedBall x₀ 1))
    (hG'_cont : ContinuousOn (fun p : α × E3 => G' p.1 p.2) (K ×ˢ Metric.closedBall x₀ 1))
    (hdiff : ∀ a ∈ K, ∀ x ∈ Metric.closedBall x₀ 1, HasFDerivAt (G a) (G' a x) x) :
    HasFDerivAt (fun x => ∫ a, G a x ∂μ) (∫ a, G' a x₀ ∂μ) x₀ := by
  have hμK : μ.restrict K = μ := by
    ext s hs
    rw [Measure.restrict_apply hs]
    exact measure_congr (Filter.eventuallyEq_set.mpr
      (by filter_upwards [hK_ae] with a ha; simp [ha]))
  haveI : IsFiniteMeasure μ := ⟨by rw [← hμK, Measure.restrict_apply_univ]; exact hK_fin⟩
  have hG_int : ∀ x ∈ Metric.closedBall x₀ 1, Integrable (fun a => G a x) μ := by
    intro x hx
    rw [← hμK]
    refine (hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun a ha => ⟨ha, hx⟩)).integrableOn_compact hK
  have hG'_int : Integrable (fun a => G' a x₀) μ := by
    rw [← hμK]
    refine (hG'_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun a ha => ⟨ha, Metric.mem_closedBall_self zero_le_one⟩)).integrableOn_compact hK
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let c' : ℝ := c / (μ.real K + 1)
  have hc' : 0 < c' := div_pos hc (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos)
  have huc : UniformContinuousOn (fun p : α × E3 => G' p.1 p.2) (K ×ˢ Metric.closedBall x₀ 1) :=
    (hK.prod (isCompact_closedBall x₀ 1)).uniformContinuousOn_of_continuous hG'_cont
  rcases Metric.uniformContinuousOn_iff.mp huc c' hc' with ⟨δ, hδ, hδ_prop⟩
  let r : ℝ := min δ 1
  have hr : 0 < r := lt_min hδ one_pos
  filter_upwards [Metric.ball_mem_nhds (0 : E3) hr] with h hh
  have hh_norm : ‖h‖ < r := by simpa [Metric.mem_ball] using hh
  have hh_lt_δ : ‖h‖ < δ := lt_of_lt_of_le hh_norm (min_le_left _ _)
  have hh_le_one : ‖h‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hh_norm (min_le_right _ _))
  have hx₀h : x₀ + h ∈ Metric.closedBall x₀ 1 := by
    simp [Metric.mem_closedBall, dist_eq_norm, hh_le_one]
  have hpt : ∀ a ∈ K, ‖G a (x₀ + h) - G a x₀ - G' a x₀ h‖ ≤ c' * ‖h‖ := by
    intro a ha
    let f : ℝ → E := fun t => G a (x₀ + t • h) - G' a x₀ (t • h)
    let f' : ℝ → E := fun t => G' a (x₀ + t • h) h - G' a x₀ h
    have ht_mem : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • h ∈ Metric.closedBall x₀ 1 := by
      intro t ht
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans hh_le_one
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hline : HasDerivAt (fun s : ℝ => x₀ + s • h) h t := by
        simpa using ((hasDerivAt_id t).smul_const h).const_add x₀
      have h1 : HasDerivAt (fun s : ℝ => G a (x₀ + s • h)) (G' a (x₀ + t • h) h) t :=
        (hdiff a ha (x₀ + t • h) (ht_mem t ht)).comp_hasDerivAt t hline
      have h2 : HasDerivAt (fun s : ℝ => G' a x₀ (s • h)) (G' a x₀ h) t := by
        have heq : (fun s : ℝ => G' a x₀ (s • h)) = fun s => s • G' a x₀ h := by
          funext s; exact map_smul (G' a x₀) s h
        rw [heq]
        simpa using (hasDerivAt_id t).smul_const (G' a x₀ h)
      exact h1.fun_sub h2
    have hcont_f' : ContinuousOn f' (Icc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (fun t : ℝ => G' a (x₀ + t • h)) (Icc (0 : ℝ) 1) :=
        hG'_cont.comp
          (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
          (fun t ht => ⟨ha, ht_mem t ht⟩)
      exact ((ContinuousLinearMap.apply ℝ E h).continuous.comp_continuousOn h1).sub continuousOn_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_f'.intervalIntegrable_of_Icc zero_le_one)
    have hfeq : f 1 - f 0 = G a (x₀ + h) - G a x₀ - G' a x₀ h := by
      simp [f]
      abel
    rw [← hfeq, ← hftc]
    have hbound : ∀ t ∈ uIoc (0 : ℝ) 1, ‖f' t‖ ≤ c' * ‖h‖ := by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hdist : dist (a, x₀ + t • h) (a, x₀) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg htIcc.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg h) htIcc.2) hh_lt_δ
      have hG'le : ‖G' a (x₀ + t • h) - G' a x₀‖ ≤ c' := by
        rw [← dist_eq_norm]
        exact le_of_lt (hδ_prop (a, x₀ + t • h) ⟨ha, ht_mem t htIcc⟩
          (a, x₀) ⟨ha, Metric.mem_closedBall_self zero_le_one⟩ hdist)
      have hsub : f' t = (G' a (x₀ + t • h) - G' a x₀) h := by
        simp [f']
      rw [hsub]
      exact ((G' a (x₀ + t • h) - G' a x₀).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right hG'le (norm_nonneg h))
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have happly : (∫ a, G' a x₀ ∂μ) h = ∫ a, G' a x₀ h ∂μ := by
    exact ((ContinuousLinearMap.apply ℝ E h).integral_comp_comm hG'_int).symm
  have hint_ev : Integrable (fun a => G' a x₀ h) μ :=
    (ContinuousLinearMap.apply ℝ E h).integrable_comp hG'_int
  have h12 : Integrable (fun a => G a (x₀ + h) - G a x₀) μ :=
    (hG_int (x₀ + h) hx₀h).sub (hG_int x₀ (Metric.mem_closedBall_self zero_le_one))
  have h123 : Integrable (fun a => G a (x₀ + h) - G a x₀ - G' a x₀ h) μ :=
    h12.sub hint_ev
  have hcomb : (∫ a, G a (x₀ + h) ∂μ) - (∫ a, G a x₀ ∂μ) - (∫ a, G' a x₀ ∂μ) h =
      ∫ a, (G a (x₀ + h) - G a x₀ - G' a x₀ h) ∂μ := by
    rw [happly, ← integral_sub (hG_int (x₀ + h) hx₀h) (hG_int x₀ (Metric.mem_closedBall_self zero_le_one)),
      ← integral_sub h12 hint_ev]
  rw [hcomb]
  have hint_diff : Integrable (fun a => ‖G a (x₀ + h) - G a x₀ - G' a x₀ h‖) μ :=
    h123.norm
  calc ‖∫ a, (G a (x₀ + h) - G a x₀ - G' a x₀ h) ∂μ‖
      ≤ ∫ a, ‖G a (x₀ + h) - G a x₀ - G' a x₀ h‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _a, (c' * ‖h‖) ∂μ := by
        refine integral_mono_ae hint_diff (integrable_const _) ?_
        filter_upwards [hK_ae] with a ha
        exact hpt a ha
    _ = μ.real univ * (c' * ‖h‖) := by rw [integral_const, smul_eq_mul]
    _ = μ.real K * (c' * ‖h‖) := by
        have hμu : μ univ = μ K := by
          calc μ univ = (μ.restrict K) univ := by rw [hμK]
            _ = μ K := Measure.restrict_apply_univ K
        simp [Measure.real, hμu]
    _ ≤ c * ‖h‖ := by
        have hpos : 0 < μ.real K + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
        have hle : μ.real K * c' ≤ c := by
          dsimp only [c']
          rw [mul_div_assoc', div_le_iff₀ hpos]
          nlinarith [ENNReal.toReal_nonneg (a := μ K)]
        calc μ.real K * (c' * ‖h‖) = (μ.real K * c') * ‖h‖ := by ring
          _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg h)

/-! ### Radial smooth mollifier -/

private def unitBump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def rawBump (ep : ℝ) (x : E3) : ℝ :=
  unitBump1D (‖x‖ ^ 2 / ep ^ 2)

private lemma rawBump_nonneg (ep : ℝ) (x : E3) : 0 ≤ rawBump ep x :=
  unitBump1D.nonneg

private lemma rawBump_rotZ (ep t : ℝ) (x : E3) : rawBump ep (rotZ t x) = rawBump ep x := by
  simp [rawBump, norm_rotZ]

private lemma rawBump_eq_zero_of_le_norm {ep : ℝ} (hep : 0 < ep) {x : E3} (hx : ep ≤ ‖x‖) :
    rawBump ep x = 0 := by
  have h1 : 1 ≤ ‖x‖ ^ 2 / ep ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hep)]
    exact pow_le_pow_left₀ hep.le hx 2
  have hnot : ‖x‖ ^ 2 / ep ^ 2 ∉ Function.support unitBump1D := by
    rw [unitBump1D.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    change ¬ (‖x‖ ^ 2 / ep ^ 2 < 1)
    linarith
  exact Function.notMem_support.mp hnot

private lemma rawBump_eq_one_of_norm_lt {ep : ℝ} (hep : 0 < ep) {x : E3} (hx : ‖x‖ < ep / 2) :
    rawBump ep x = 1 := by
  apply unitBump1D.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change ‖x‖ ^ 2 / ep ^ 2 ≤ 1 / 2
  rw [div_le_iff₀ (sq_pos_of_pos hep)]
  have hsq : ‖x‖ ^ 2 ≤ (ep / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx.le 2
  nlinarith [sq_pos_of_pos hep]

private lemma contDiff_rawBump (ep : ℝ) : ContDiff ℝ 1 (rawBump ep) := by
  have hnormsq : ContDiff ℝ 1 (fun x : E3 => ‖x‖ ^ 2) := by
    have h : (fun x : E3 => ‖x‖ ^ 2) = fun x : E3 => ⟪x, x⟫ := by
      funext x; exact (real_inner_self_eq_norm_sq x).symm
    rw [h]
    exact contDiff_id.inner ℝ contDiff_id
  exact unitBump1D.contDiff.comp (hnormsq.div_const (ep ^ 2))

private lemma hasCompactSupport_rawBump {ep : ℝ} (hep : 0 < ep) :
    HasCompactSupport (rawBump ep) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) ep) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push_neg at hlt
  exact hx (rawBump_eq_zero_of_le_norm hep hlt.le)

private lemma integral_rawBump_pos {ep : ℝ} (hep : 0 < ep) : 0 < ∫ x, rawBump ep x := by
  have hint : Integrable (rawBump ep) volume :=
    (contDiff_rawBump ep).continuous.integrable_of_hasCompactSupport (hasCompactSupport_rawBump hep)
  have hball_pos : 0 < volume.real (Metric.ball (0 : E3) (ep / 2)) :=
    ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : E3) (half_pos hep)).ne'
      measure_ball_lt_top.ne
  have heq : ∫ x in Metric.ball (0 : E3) (ep / 2), rawBump ep x =
      volume.real (Metric.ball (0 : E3) (ep / 2)) := by
    have hcongr : ∫ x in Metric.ball (0 : E3) (ep / 2), rawBump ep x =
        ∫ _x in Metric.ball (0 : E3) (ep / 2), (1 : ℝ) := by
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet ?_
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact rawBump_eq_one_of_norm_lt hep hx
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
  calc 0 < volume.real (Metric.ball (0 : E3) (ep / 2)) := hball_pos
    _ = ∫ x in Metric.ball (0 : E3) (ep / 2), rawBump ep x := heq.symm
    _ ≤ ∫ x, rawBump ep x :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall (rawBump_nonneg ep))

private def normedBump (ep : ℝ) (x : E3) : ℝ :=
  (∫ y, rawBump ep y)⁻¹ * rawBump ep x

private lemma normedBump_nonneg {ep : ℝ} (hep : 0 < ep) (x : E3) : 0 ≤ normedBump ep x :=
  mul_nonneg (inv_nonneg.mpr (integral_rawBump_pos hep).le) (rawBump_nonneg ep x)

private lemma normedBump_rotZ (ep t : ℝ) (x : E3) :
    normedBump ep (rotZ t x) = normedBump ep x := by
  simp [normedBump, rawBump_rotZ]

private lemma normedBump_eq_zero_of_le_norm {ep : ℝ} (hep : 0 < ep) {x : E3} (hx : ep ≤ ‖x‖) :
    normedBump ep x = 0 := by
  simp [normedBump, rawBump_eq_zero_of_le_norm hep hx]

private lemma contDiff_normedBump (ep : ℝ) : ContDiff ℝ 1 (normedBump ep) :=
  contDiff_const.mul (contDiff_rawBump ep)

private lemma continuous_fderiv_real {ph : E3 → ℝ} (hph : ContDiff ℝ 1 ph) :
    Continuous (fderiv ℝ ph) := by
  have h : fderiv ℝ ph = fun x => InnerProductSpace.toDual ℝ E3 (∇ ph x) := by
    funext x
    exact (hasGradientAt_iff_hasFDerivAt.1 (hph.differentiable one_ne_zero x).hasGradientAt).fderiv
  rw [h]
  exact (InnerProductSpace.toDual ℝ E3).continuous.comp (continuous_gradient hph)

private lemma fderiv_normedBump_eq_zero_of_lt_norm {ep : ℝ} (hep : 0 < ep) {z : E3}
    (hz : ep < ‖z‖) : fderiv ℝ (normedBump ep) z = 0 := by
  have hopen : IsOpen {w : E3 | ep < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hev : normedBump ep =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact normedBump_eq_zero_of_le_norm hep (le_of_lt hw)
  rw [hev.fderiv_eq]
  exact fderiv_const_apply (0 : ℝ)

private lemma hasCompactSupport_normedBump {ep : ℝ} (hep : 0 < ep) :
    HasCompactSupport (normedBump ep) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) ep) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push_neg at hlt
  exact hx (normedBump_eq_zero_of_le_norm hep hlt.le)

private lemma integral_normedBump {ep : ℝ} (hep : 0 < ep) : ∫ x, normedBump ep x = 1 := by
  unfold normedBump
  rw [integral_const_mul, inv_mul_cancel₀ (integral_rawBump_pos hep).ne']

/-! ### Mollification of a continuous axisymmetric divergence-free field -/

private lemma norm_smulRight_sub_le (L1 L2 : E3 →L[ℝ] ℝ) (v1 v2 : E3) :
    ‖L1.smulRight v1 - L2.smulRight v2‖ ≤ ‖L1 - L2‖ * ‖v1‖ + ‖L2‖ * ‖v1 - v2‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
  have h1 : (L1.smulRight v1 - L2.smulRight v2) w =
      (L1 - L2) w • v1 + L2 w • (v1 - v2) := by
    simp [ContinuousLinearMap.smulRight_apply, sub_smul, smul_sub]
  rw [h1]
  calc ‖(L1 - L2) w • v1 + L2 w • (v1 - v2)‖
      ≤ ‖(L1 - L2) w • v1‖ + ‖L2 w • (v1 - v2)‖ := norm_add_le _ _
    _ = ‖(L1 - L2) w‖ * ‖v1‖ + ‖L2 w‖ * ‖v1 - v2‖ := by simp [norm_smul]
    _ ≤ (‖L1 - L2‖ * ‖w‖) * ‖v1‖ + (‖L2‖ * ‖w‖) * ‖v1 - v2‖ := by
        gcongr
        · exact (L1 - L2).le_opNorm w
        · exact L2.le_opNorm w
    _ = (‖L1 - L2‖ * ‖v1‖ + ‖L2‖ * ‖v1 - v2‖) * ‖w‖ := by ring

private lemma continuous_smulRight {α : Type*} [TopologicalSpace α]
    {L : α → E3 →L[ℝ] ℝ} {v : α → E3} (hL : Continuous L) (hv : Continuous v) :
    Continuous (fun a => (L a).smulRight (v a)) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun b => norm_smulRight_sub_le (L b) (L a) (v b) (v a)) ?_
  have hL0 : Tendsto (fun b => ‖L b - L a‖) (𝓝 a) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hL.continuousAt
  have hv0 : Tendsto (fun b => ‖v b - v a‖) (𝓝 a) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hv.continuousAt
  have hv_norm : Tendsto (fun b => ‖v b‖) (𝓝 a) (𝓝 ‖v a‖) :=
    (continuous_norm.comp hv).continuousAt
  simpa using (hL0.mul hv_norm).add ((tendsto_const_nhds (x := ‖L a‖)).mul hv0)

private def moll (ep : ℝ) (M : E3 → E3) (x : E3) : E3 :=
  ∫ y, normedBump ep (x - y) • M y

private def mollDeriv (ep : ℝ) (M : E3 → E3) (x : E3) : E3 →L[ℝ] E3 :=
  ∫ y, (fderiv ℝ (normedBump ep) (x - y)).smulRight (M y)

private lemma moll_rotZ {ep : ℝ} (hep : 0 < ep) {M : E3 → E3} (hM : Continuous M)
    (hMrot : ∀ t x, M (rotZ t x) = rotZ t (M x)) (t : ℝ) (x : E3) :
    moll ep M (rotZ t x) = rotZ t (moll ep M x) := by
  unfold moll
  rw [← integral_rotZ_eq t (fun y => normedBump ep (rotZ t x - y) • M y)]
  have h1 : (fun z => normedBump ep (rotZ t x - rotZ t z) • M (rotZ t z)) =
      fun z => (rotZEquiv t).toContinuousLinearEquiv.toContinuousLinearMap
        (normedBump ep (x - z) • M z) := by
    funext z
    rw [← rotZ_sub, normedBump_rotZ, hMrot, ← rotZ_smul]
    rfl
  have hint : Integrable (fun z => normedBump ep (x - z) • M z) volume := by
    have hc : Continuous (fun z => normedBump ep (x - z) • M z) :=
      ((contDiff_normedBump ep).continuous.comp (continuous_const.sub continuous_id)).smul hM
    have hcs : HasCompactSupport (fun z => normedBump ep (x - z) • M z) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ep) ?_
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      by_contra hlt
      push_neg at hlt
      have h0 : normedBump ep (x - z) = 0 := normedBump_eq_zero_of_le_norm hep hlt.le
      exact hz (by simp [h0])
    exact hc.integrable_of_hasCompactSupport hcs
  rw [h1, (rotZEquiv t).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hint]
  rfl

private lemma hasFDerivAt_moll {ep : ℝ} (hep : 0 < ep) {M : E3 → E3} (hM : Continuous M) (x₀ : E3) :
    HasFDerivAt (moll ep M) (mollDeriv ep M x₀) x₀ := by
  let R : ℝ := ‖x₀‖ + ep + 2
  let K : Set E3 := Metric.closedBall (0 : E3) R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hK_fin : volume K < ⊤ := measure_closedBall_lt_top
  have hout : ∀ x ∈ Metric.closedBall x₀ 1, ∀ y ∉ K, ep < ‖x - y‖ := by
    intro x hx y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have h1 : ‖x‖ ≤ ‖x₀‖ + 1 := by
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖x₀‖ := by linarith
        _ = ‖x₀‖ + 1 := by ring
    have h2 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le y x
    linarith
  have hmoll_eq : ∀ x ∈ Metric.closedBall x₀ 1,
      moll ep M x = ∫ y in K, normedBump ep (x - y) • M y := by
    intro x hx
    unfold moll
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro y hy
    rw [normedBump_eq_zero_of_le_norm hep (hout x hx y hy).le, zero_smul]
  have hderiv_eq : mollDeriv ep M x₀ =
      ∫ y in K, (fderiv ℝ (normedBump ep) (x₀ - y)).smulRight (M y) := by
    unfold mollDeriv
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro y hy
    rw [fderiv_normedBump_eq_zero_of_lt_norm hep
      (hout x₀ (Metric.mem_closedBall_self zero_le_one) y hy)]
    ext v; simp [ContinuousLinearMap.smulRight_apply]
  have hG_cont : Continuous (fun p : E3 × E3 => normedBump ep (p.2 - p.1) • M p.1) :=
    ((contDiff_normedBump ep).continuous.comp (continuous_snd.sub continuous_fst)).smul
      (hM.comp continuous_fst)
  have hG'_cont : Continuous (fun p : E3 × E3 =>
      (fderiv ℝ (normedBump ep) (p.2 - p.1)).smulRight (M p.1)) :=
    continuous_smulRight
      ((continuous_fderiv_real (contDiff_normedBump ep)).comp (continuous_snd.sub continuous_fst))
      (hM.comp continuous_fst)
  have hdiff : ∀ y ∈ K, ∀ x ∈ Metric.closedBall x₀ 1,
      HasFDerivAt (fun z => normedBump ep (z - y) • M y)
        ((fderiv ℝ (normedBump ep) (x - y)).smulRight (M y)) x := by
    intro y _ x _
    have h1 : HasFDerivAt (fun z => normedBump ep (z - y)) (fderiv ℝ (normedBump ep) (x - y)) x := by
      have hg := hasGradientAt_iff_hasFDerivAt.1
        ((contDiff_normedBump ep).differentiable one_ne_zero (x - y)).hasGradientAt
      have hd : HasFDerivAt (normedBump ep) (fderiv ℝ (normedBump ep) (x - y)) (x - y) := by
        rwa [← hg.fderiv] at hg
      have hcomp : HasFDerivAt (fun z => normedBump ep (z - y))
          ((fderiv ℝ (normedBump ep) (x - y)).comp (ContinuousLinearMap.id ℝ E3)) x := by
        have hs : HasFDerivAt (fun z : E3 => z - y) (ContinuousLinearMap.id ℝ E3) x :=
          (hasFDerivAt_id x).sub_const y
        exact HasFDerivAt.comp (g := normedBump ep) x hd hs
      rwa [ContinuousLinearMap.comp_id] at hcomp
    exact h1.smul_const (M y)
  have hfd := hasFDerivAt_integral_of_compact_ae (μ := volume.restrict K) hK
    (by rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, inter_self]; exact hK_fin)
    (ae_restrict_mem Metric.isClosed_closedBall.measurableSet)
    hG_cont.continuousOn hG'_cont.continuousOn hdiff
  rw [hderiv_eq]
  refine hfd.congr_of_eventuallyEq ?_
  filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
  exact hmoll_eq x hx

private lemma continuous_mollDeriv {ep : ℝ} (hep : 0 < ep) {M : E3 → E3} (hM : Continuous M) :
    Continuous (mollDeriv ep M) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro c hc
  let R : ℝ := ‖x₀‖ + ep + 2
  let K : Set E3 := Metric.closedBall (0 : E3) R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hK_fin : volume K < ⊤ := measure_closedBall_lt_top
  have hout : ∀ x ∈ Metric.closedBall x₀ 1, ∀ y ∉ K, ep < ‖x - y‖ := by
    intro x hx y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have h1 : ‖x‖ ≤ ‖x₀‖ + 1 := by
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖x₀‖ := by linarith
        _ = ‖x₀‖ + 1 := by ring
    have h2 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le y x
    linarith
  have hderiv_eq : ∀ x ∈ Metric.closedBall x₀ 1,
      mollDeriv ep M x = ∫ y in K, (fderiv ℝ (normedBump ep) (x - y)).smulRight (M y) := by
    intro x hx
    unfold mollDeriv
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro y hy
    rw [fderiv_normedBump_eq_zero_of_lt_norm hep (hout x hx y hy)]
    ext v; simp [ContinuousLinearMap.smulRight_apply]
  have hG'_cont : Continuous (fun p : E3 × E3 =>
      (fderiv ℝ (normedBump ep) (p.2 - p.1)).smulRight (M p.1)) :=
    continuous_smulRight
      ((continuous_fderiv_real (contDiff_normedBump ep)).comp (continuous_snd.sub continuous_fst))
      (hM.comp continuous_fst)
  let c' : ℝ := c / (volume.real K + 1)
  have hc' : 0 < c' := div_pos hc (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos)
  have huc := (hK.prod (isCompact_closedBall x₀ 1)).uniformContinuousOn_of_continuous hG'_cont.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp huc c' hc' with ⟨δ, hδ, hδ_prop⟩
  refine ⟨min δ 1, lt_min hδ one_pos, ?_⟩
  intro x hx
  have hx_lt_δ : dist x x₀ < δ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx_mem : x ∈ Metric.closedBall x₀ 1 :=
    Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hx (min_le_right _ _)))
  rw [dist_eq_norm, hderiv_eq x hx_mem, hderiv_eq x₀ (Metric.mem_closedBall_self zero_le_one)]
  have hint_x : IntegrableOn (fun y => (fderiv ℝ (normedBump ep) (x - y)).smulRight (M y)) K volume :=
    (hG'_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact hK
  have hint_x₀ : IntegrableOn (fun y => (fderiv ℝ (normedBump ep) (x₀ - y)).smulRight (M y)) K volume :=
    (hG'_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact hK
  have hdiff_int : IntegrableOn (fun y => (fderiv ℝ (normedBump ep) (x - y)).smulRight (M y) -
      (fderiv ℝ (normedBump ep) (x₀ - y)).smulRight (M y)) K volume :=
    hint_x.sub hint_x₀
  rw [← integral_sub hint_x hint_x₀]
  haveI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_fin⟩
  have hle : ‖∫ y in K, ((fderiv ℝ (normedBump ep) (x - y)).smulRight (M y) -
        (fderiv ℝ (normedBump ep) (x₀ - y)).smulRight (M y))‖ ≤ volume.real K * c' := by
    calc ‖∫ y in K, ((fderiv ℝ (normedBump ep) (x - y)).smulRight (M y) -
            (fderiv ℝ (normedBump ep) (x₀ - y)).smulRight (M y))‖
        ≤ ∫ y in K, ‖(fderiv ℝ (normedBump ep) (x - y)).smulRight (M y) -
            (fderiv ℝ (normedBump ep) (x₀ - y)).smulRight (M y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _y in K, c' := by
          refine integral_mono_ae hdiff_int.norm (integrable_const c') ?_
          filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y hy
          have hd : dist (y, x) (y, x₀) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
            exact hx_lt_δ
          rw [← dist_eq_norm]
          exact le_of_lt (hδ_prop (y, x) ⟨hy, hx_mem⟩ (y, x₀) ⟨hy, Metric.mem_closedBall_self zero_le_one⟩ hd)
      _ = volume.real K * c' := by rw [setIntegral_const, smul_eq_mul]
  have hstrict : volume.real K * c' < c := by
    dsimp only [c']
    have hpos : 0 < volume.real K + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    nlinarith [ENNReal.toReal_nonneg (a := volume K)]
  exact lt_of_le_of_lt hle hstrict

private lemma moll_div_zero {ep : ℝ} (hep : 0 < ep) {M : E3 → E3} (hM : Continuous M)
    (hMdiv : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ y, ⟪M y, ∇ ph y⟫ = 0)
    (x : E3) :
    mollDeriv ep M x (basisVec 0) 0 + mollDeriv ep M x (basisVec 1) 1 +
      mollDeriv ep M x (basisVec 2) 2 = 0 := by
  have hint : Integrable (fun y => (fderiv ℝ (normedBump ep) (x - y)).smulRight (M y)) volume := by
    have hc : Continuous (fun y => (fderiv ℝ (normedBump ep) (x - y)).smulRight (M y)) :=
      continuous_smulRight
        ((continuous_fderiv_real (contDiff_normedBump ep)).comp (continuous_const.sub continuous_id)) hM
    have hcs : HasCompactSupport (fun y => (fderiv ℝ (normedBump ep) (x - y)).smulRight (M y)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (ep + 1)) ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      by_contra hlt
      push_neg at hlt
      have h0 : fderiv ℝ (normedBump ep) (x - y) = 0 :=
        fderiv_normedBump_eq_zero_of_lt_norm hep (by linarith)
      exact hy (by dsimp only; rw [h0]; ext v; simp [ContinuousLinearMap.smulRight_apply])
    exact hc.integrable_of_hasCompactSupport hcs
  have heval : ∀ i : Fin 3,
      mollDeriv ep M x (basisVec i) i =
      ∫ y, fderiv ℝ (normedBump ep) (x - y) (basisVec i) * M y i := by
    intro i
    unfold mollDeriv
    rw [integral_clm_apply hint (basisVec i)]
    have hint_v : Integrable
        (fun y => ((fderiv ℝ (normedBump ep) (x - y)).smulRight (M y)) (basisVec i)) volume :=
      (ContinuousLinearMap.apply ℝ E3 (basisVec i)).integrable_comp hint
    change coordCLM i (∫ y, ((fderiv ℝ (normedBump ep) (x - y)).smulRight (M y)) (basisVec i)) = _
    rw [← (coordCLM i).integral_comp_comm hint_v]
    congr 1
  have hint_i : ∀ i : Fin 3,
      Integrable (fun y => fderiv ℝ (normedBump ep) (x - y) (basisVec i) * M y i) volume := by
    intro i
    let ev : (E3 →L[ℝ] E3) →L[ℝ] ℝ :=
      (coordCLM i).comp (ContinuousLinearMap.apply ℝ E3 (basisVec i))
    have heq : (fun y => ev ((fderiv ℝ (normedBump ep) (x - y)).smulRight (M y))) =
        fun y => fderiv ℝ (normedBump ep) (x - y) (basisVec i) * M y i := by
      funext y; simp [ev, coordCLM_apply, ContinuousLinearMap.smulRight_apply]
    rw [← heq]
    exact ev.integrable_comp hint
  have hint01 : Integrable (fun y =>
      fderiv ℝ (normedBump ep) (x - y) (basisVec 0) * M y 0 +
      fderiv ℝ (normedBump ep) (x - y) (basisVec 1) * M y 1) volume :=
    (hint_i 0).add (hint_i 1)
  rw [heval 0, heval 1, heval 2,
    ← integral_add (hint_i 0) (hint_i 1),
    ← integral_add hint01 (hint_i 2)]
  let ph : E3 → ℝ := fun y => normedBump ep (x - y)
  have hph : ContDiff ℝ 1 ph := (contDiff_normedBump ep).comp (contDiff_const.sub contDiff_id)
  have hsupp : HasCompactSupport ph := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ep) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    by_contra hlt
    push_neg at hlt
    exact hy (normedBump_eq_zero_of_le_norm hep hlt.le)
  have hgrad : ∀ y (i : Fin 3),
      fderiv ℝ (normedBump ep) (x - y) (basisVec i) = -(∇ ph y i) := by
    intro y i
    have hsub : HasFDerivAt (fun z : E3 => x - z) (-ContinuousLinearMap.id ℝ E3) y := by
      simpa using (hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)
    have hg := hasGradientAt_iff_hasFDerivAt.1
      ((contDiff_normedBump ep).differentiable one_ne_zero (x - y)).hasGradientAt
    have hd : HasFDerivAt (normedBump ep) (fderiv ℝ (normedBump ep) (x - y)) (x - y) := by
      rwa [← hg.fderiv] at hg
    have hcomp : HasFDerivAt ph
        ((fderiv ℝ (normedBump ep) (x - y)).comp (-ContinuousLinearMap.id ℝ E3)) y :=
      hd.comp y hsub
    have hfd_ph : fderiv ℝ ph y = -fderiv ℝ (normedBump ep) (x - y) := by
      rw [hcomp.fderiv]
      ext v
      simp
    have hgi : ∇ ph y i = fderiv ℝ ph y (basisVec i) := by
      rw [← inner_basisVec]
      have hg1 := hasGradientAt_iff_hasFDerivAt.1 (hph.differentiable one_ne_zero y).hasGradientAt
      have hfd1 := hg1.fderiv
      rw [hfd1, toDual_eval]
    rw [hgi, hfd_ph]
    simp
  have hintegrand : (fun y => fderiv ℝ (normedBump ep) (x - y) (basisVec 0) * M y 0 +
      fderiv ℝ (normedBump ep) (x - y) (basisVec 1) * M y 1 +
      fderiv ℝ (normedBump ep) (x - y) (basisVec 2) * M y 2) =
      fun y => -⟪M y, ∇ ph y⟫ := by
    funext y
    rw [hgrad y 0, hgrad y 1, hgrad y 2, inner_eq_sum]
    ring
  rw [hintegrand, integral_neg, hMdiv ph hph hsupp, neg_zero]

private lemma moll_uniform_approx {M : E3 → E3} (hM : Continuous M)
    {R : ℝ} (hR : 0 ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ep > 0, ∀ x ∈ Metric.closedBall (0 : E3) R, ‖moll ep M x - M x‖ ≤ δ := by
  let Kbig : Set E3 := Metric.closedBall (0 : E3) (R + 1)
  have huc : UniformContinuousOn M Kbig :=
    (isCompact_closedBall (0 : E3) (R + 1)).uniformContinuousOn_of_continuous hM.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp huc δ hδ with ⟨r, hr, hr_prop⟩
  let ep : ℝ := min (r / 2) (1 / 2)
  have hep : 0 < ep := lt_min (half_pos hr) (by norm_num)
  have hep_lt_r : ep < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hep_le_one : ep ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  refine ⟨ep, hep, ?_⟩
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hint_bump : Integrable (fun y => normedBump ep (x - y)) volume := by
    have hc : Continuous (fun y => normedBump ep (x - y)) :=
      (contDiff_normedBump ep).continuous.comp (continuous_const.sub continuous_id)
    have hcs : HasCompactSupport (fun y => normedBump ep (x - y)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ep) ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      by_contra hlt
      push_neg at hlt
      exact hy (normedBump_eq_zero_of_le_norm hep hlt.le)
    exact hc.integrable_of_hasCompactSupport hcs
  have hint1 : Integrable (fun y => normedBump ep (x - y) • M y) volume := by
    have hc : Continuous (fun y => normedBump ep (x - y) • M y) :=
      ((contDiff_normedBump ep).continuous.comp (continuous_const.sub continuous_id)).smul hM
    have hcs : HasCompactSupport (fun y => normedBump ep (x - y) • M y) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ep) ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      by_contra hlt
      push_neg at hlt
      have h0 := normedBump_eq_zero_of_le_norm hep hlt.le
      exact hy (by simp [h0])
    exact hc.integrable_of_hasCompactSupport hcs
  have hint2 : Integrable (fun y => normedBump ep (x - y) • M x) volume :=
    hint_bump.smul_const (M x)
  have h1 : ∫ y, normedBump ep (x - y) = 1 := by
    rw [integral_sub_left_eq_self (normedBump ep) volume x, integral_normedBump hep]
  have hMx : M x = ∫ y, normedBump ep (x - y) • M x := by
    rw [integral_smul_const, h1, one_smul]
  have hsub : moll ep M x - M x = ∫ y, normedBump ep (x - y) • (M y - M x) := by
    unfold moll
    conv_lhs => rw [hMx]
    rw [← integral_sub hint1 hint2]
    congr 1; funext y; rw [smul_sub]
  rw [hsub]
  have hpt : ∀ y : E3, ‖normedBump ep (x - y) • (M y - M x)‖ ≤ normedBump ep (x - y) * δ := by
    intro y
    by_cases hy : ep ≤ ‖x - y‖
    · rw [normedBump_eq_zero_of_le_norm hep hy]; simp
    · push_neg at hy
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (normedBump_nonneg hep _)]
      refine mul_le_mul_of_nonneg_left ?_ (normedBump_nonneg hep _)
      have hxK : x ∈ Kbig := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hyK : y ∈ Kbig := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
          _ ≤ R + 1 := by linarith
      have hdist : dist y x < r := by
        rw [dist_eq_norm, norm_sub_rev]; exact lt_trans hy hep_lt_r
      rw [← dist_eq_norm]
      exact le_of_lt (hr_prop y hyK x hxK hdist)
  have hint_sub : Integrable (fun y => ‖normedBump ep (x - y) • (M y - M x)‖) volume := by
    have heq : (fun y => ‖normedBump ep (x - y) • (M y - M x)‖) =
        fun y => ‖normedBump ep (x - y) • M y - normedBump ep (x - y) • M x‖ := by
      funext y; rw [smul_sub]
    rw [heq]
    exact (hint1.sub hint2).norm
  calc ‖∫ y, normedBump ep (x - y) • (M y - M x)‖
      ≤ ∫ y, ‖normedBump ep (x - y) • (M y - M x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, normedBump ep (x - y) * δ :=
        integral_mono hint_sub (hint_bump.mul_const δ) hpt
    _ = (∫ y, normedBump ep (x - y)) * δ := integral_mul_const δ _
    _ = δ := by rw [h1, one_mul]

/-! ### Gradient of the flux function for a C¹ axisymmetric divergence-free field -/

private def projH : E3 →L[ℝ] E3 :=
  (coordCLM 0).smulRight (basisVec 0) +
  (coordCLM 1).smulRight (basisVec 1)

private def projZ : E3 →L[ℝ] E3 :=
  (coordCLM 2).smulRight (basisVec 2)

private def scaleH (ta : ℝ) : E3 →L[ℝ] E3 := ta • projH + projZ

private lemma scaleH_apply (ta : ℝ) (x : E3) :
    scaleH ta x = !₂[ta * x 0, ta * x 1, x 2] := by
  rw [vec3_eq_sum]
  simp [scaleH, projH, projZ, ContinuousLinearMap.smulRight_apply, coordCLM_apply, smul_add, smul_smul]

private lemma scaleH_coord_0 (ta : ℝ) (x : E3) : scaleH ta x 0 = ta * x 0 := by
  rw [scaleH_apply, vec3_apply_0]

private lemma scaleH_coord_1 (ta : ℝ) (x : E3) : scaleH ta x 1 = ta * x 1 := by
  rw [scaleH_apply, vec3_apply_1]

private lemma scaleH_one (x : E3) : scaleH 1 x = x := by
  ext i
  fin_cases i <;> simp [scaleH_apply, vec3_apply_0, vec3_apply_1, vec3_apply_2]

private lemma scaleH_basisVec_0 (ta : ℝ) : scaleH ta (basisVec 0) = ta • basisVec 0 := by
  ext i
  fin_cases i <;>
    simp [scaleH_apply, vec3_apply_0, vec3_apply_1, vec3_apply_2, basisVec_self, basisVec_ne]

private lemma scaleH_basisVec_1 (ta : ℝ) : scaleH ta (basisVec 1) = ta • basisVec 1 := by
  ext i
  fin_cases i <;>
    simp [scaleH_apply, vec3_apply_0, vec3_apply_1, vec3_apply_2, basisVec_self, basisVec_ne]

private lemma scaleH_basisVec_2 (ta : ℝ) : scaleH ta (basisVec 2) = basisVec 2 := by
  ext i
  fin_cases i <;>
    simp [scaleH_apply, vec3_apply_0, vec3_apply_1, vec3_apply_2, basisVec_self, basisVec_ne]

private lemma projH_apply (x : E3) : projH x = x 0 • basisVec 0 + x 1 • basisVec 1 := by
  simp [projH, ContinuousLinearMap.smulRight_apply, coordCLM_apply]

private lemma norm_scaleH_le {ta : ℝ} (hta : ta ∈ Icc (0 : ℝ) 1) (x : E3) :
    ‖scaleH ta x‖ ≤ ‖x‖ := by
  have hsq : ‖scaleH ta x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, scaleH_apply, vec3_apply_0, vec3_apply_1, vec3_apply_2]
    have ht1 : ta ^ 2 ≤ 1 := by nlinarith [hta.1, hta.2]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at h

private def fluxOf (MM : E3 → E3) (xx : E3) : ℝ :=
  (xx 0 ^ 2 + xx 1 ^ 2) * ∫ ta in (0 : ℝ)..1, ta * MM (scaleH ta xx) 2

private lemma poloidalFlux_eq_fluxOf {BB : E3 → E3} (hB : Continuous BB) (xx : E3) :
    poloidalFlux BB xx = fluxOf (axMeanField BB) xx := by
  unfold poloidalFlux fluxOf
  congr 1
  refine intervalIntegral.integral_congr ?_
  intro ta _
  dsimp only
  rw [scaleH_apply, axMeanField_coord_2 hB]

private lemma hasDerivAt_rotZ_zero (y : E3) :
    HasDerivAt (fun t : ℝ => rotZ t y) (azimuthal y) 0 := by
  have hfun : (fun t : ℝ => rotZ t y) =
      fun t => (Real.cos t * y 0 - Real.sin t * y 1) • basisVec 0 +
        (Real.sin t * y 0 + Real.cos t * y 1) • basisVec 1 + y 2 • basisVec 2 := by
    funext t
    exact vec3_eq_sum _ _ _
  rw [hfun]
  have hc0 : HasDerivAt (fun t => Real.cos t * y 0 - Real.sin t * y 1) (-y 1) 0 := by
    have h1 := (Real.hasDerivAt_cos 0).mul_const (y 0)
    have h2 := (Real.hasDerivAt_sin 0).mul_const (y 1)
    simpa using h1.fun_sub h2
  have hc1 : HasDerivAt (fun t => Real.sin t * y 0 + Real.cos t * y 1) (y 0) 0 := by
    have h1 := (Real.hasDerivAt_sin 0).mul_const (y 0)
    have h2 := (Real.hasDerivAt_cos 0).mul_const (y 1)
    simpa using h1.fun_add h2
  have hc2 : HasDerivAt (fun _ : ℝ => y 2 • basisVec 2) 0 0 := hasDerivAt_const 0 _
  have hsum := ((hc0.smul_const (basisVec 0)).fun_add (hc1.smul_const (basisVec 1))).fun_add hc2
  simpa [azimuthal_eq_sum] using hsum

private lemma fderiv_azimuthal_eq {F : E3 → E3} {F' : E3 → E3 →L[ℝ] E3}
    (hFd : ∀ x, HasFDerivAt F (F' x) x)
    (hFrot : ∀ t x, F (rotZ t x) = rotZ t (F x)) (y : E3) :
    F' y (azimuthal y) = azimuthal (F y) := by
  have h1 : HasDerivAt (fun t : ℝ => F (rotZ t y)) (F' y (azimuthal y)) 0 := by
    have hd := (hFd (rotZ 0 y)).comp_hasDerivAt 0 (hasDerivAt_rotZ_zero y)
    rwa [rotZ_zero] at hd
  have h2 : HasDerivAt (fun t : ℝ => F (rotZ t y)) (azimuthal (F y)) 0 := by
    have heq : (fun t : ℝ => F (rotZ t y)) = fun t => rotZ t (F y) := by
      funext t; exact hFrot t y
    rw [heq]
    exact hasDerivAt_rotZ_zero (F y)
  exact h1.unique h2

private lemma continuous_clm_comp {α : Type*} [TopologicalSpace α]
    {E1 E2 E3' : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [NormedAddCommGroup E3'] [NormedSpace ℝ E3']
    {g : α → E2 →L[ℝ] E3'} {f : α → E1 →L[ℝ] E2} (hg : Continuous g) (hf : Continuous f) :
    Continuous (fun a => (g a).comp (f a)) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ b, ‖(g b).comp (f b) - (g a).comp (f a)‖ ≤
      ‖g b - g a‖ * ‖f b‖ + ‖g a‖ * ‖f b - f a‖ := by
    intro b
    have hsplit : (g b).comp (f b) - (g a).comp (f a) =
        (g b - g a).comp (f b) + (g a).comp (f b - f a) := by
      ext v; simp [map_sub]
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add
      (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _))
  refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
  have hg0 : Tendsto (fun b => ‖g b - g a‖) (𝓝 a) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hg.continuousAt
  have hf0 : Tendsto (fun b => ‖f b - f a‖) (𝓝 a) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hf.continuousAt
  have hfn : Tendsto (fun b => ‖f b‖) (𝓝 a) (𝓝 ‖f a‖) :=
    (continuous_norm.comp hf).continuousAt
  simpa using (hg0.mul hfn).add ((tendsto_const_nhds (x := ‖g a‖)).mul hf0)

private lemma hasGradientAt_fluxOf_of_c1 {F : E3 → E3} {F' : E3 → E3 →L[ℝ] E3}
    (hFd : ∀ x, HasFDerivAt F (F' x) x) (hFc : Continuous F')
    (hFrot : ∀ t x, F (rotZ t x) = rotZ t (F x))
    (hFdiv : ∀ x, F' x (basisVec 0) 0 + F' x (basisVec 1) 1 + F' x (basisVec 2) 2 = 0)
    (x : E3) :
    HasGradientAt (fluxOf F) (cross (azimuthal x) (F x)) x := by
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr (fun y => (hFd y).continuousAt)
  have hscale_cont : Continuous (fun p : ℝ × E3 => scaleH p.1 p.2) := by
    have h : (fun p : ℝ × E3 => scaleH p.1 p.2) =
        fun p => !₂[p.1 * p.2 0, p.1 * p.2 1, p.2 2] := by
      funext p; exact scaleH_apply p.1 p.2
    rw [h]
    exact continuous_vec3
      (continuous_fst.mul ((continuous_coord 0).comp continuous_snd))
      (continuous_fst.mul ((continuous_coord 1).comp continuous_snd))
      ((continuous_coord 2).comp continuous_snd)
  have hscale_clm_cont : Continuous scaleH :=
    (continuous_id.smul (continuous_const : Continuous fun _ : ℝ => projH)).add continuous_const
  let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let G : ℝ → E3 → ℝ := fun ta y => ta * F (scaleH ta y) 2
  let G' : ℝ → E3 → E3 →L[ℝ] ℝ := fun ta y =>
    ta • ((coordCLM 2).comp ((F' (scaleH ta y)).comp (scaleH ta)))
  have hG_cont : Continuous (fun p : ℝ × E3 => G p.1 p.2) :=
    continuous_fst.mul ((continuous_coord 2).comp (hFcont.comp hscale_cont))
  have hG'_cont : Continuous (fun p : ℝ × E3 => G' p.1 p.2) :=
    continuous_fst.smul (continuous_clm_comp (continuous_const : Continuous fun _ : ℝ × E3 => coordCLM 2)
      (continuous_clm_comp (hFc.comp hscale_cont) (hscale_clm_cont.comp continuous_fst)))
  have hdiff : ∀ ta ∈ Icc (0 : ℝ) 1, ∀ y ∈ Metric.closedBall x 1,
      HasFDerivAt (G ta) (G' ta y) y := by
    intro ta _ y _
    have h1 : HasFDerivAt (fun z => F (scaleH ta z)) ((F' (scaleH ta y)).comp (scaleH ta)) y :=
      (hFd (scaleH ta y)).comp y (scaleH ta).hasFDerivAt
    have h2 : HasFDerivAt (fun z => F (scaleH ta z) 2)
        ((coordCLM 2).comp ((F' (scaleH ta y)).comp (scaleH ta))) y :=
      (coordCLM 2).hasFDerivAt.comp y h1
    exact h2.const_mul ta
  have hμI_fin : μI (Icc (0 : ℝ) 1) < ⊤ := by
    have hle : μI (Icc (0 : ℝ) 1) ≤ volume (Icc (0 : ℝ) 1) := by
      rw [Measure.restrict_apply measurableSet_Icc]
      exact measure_mono inter_subset_left
    exact lt_of_le_of_lt hle (by simp [Real.volume_Icc])
  have hμI_ae : ∀ᵐ ta ∂μI, ta ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ta hta
    exact Ioc_subset_Icc_self hta
  have hI_fd : HasFDerivAt (fun y => ∫ ta in (0 : ℝ)..1, G ta y) (∫ ta, G' ta x ∂μI) x := by
    have hfd := hasFDerivAt_integral_of_compact_ae (μ := μI) isCompact_Icc hμI_fin hμI_ae
      hG_cont.continuousOn hG'_cont.continuousOn hdiff
    have heq : (fun y => ∫ ta, G ta y ∂μI) = fun y => ∫ ta in (0 : ℝ)..1, G ta y := by
      funext y; exact (intervalIntegral.integral_of_le zero_le_one).symm
    rwa [heq] at hfd
  have hs2_fd : HasFDerivAt (fun y : E3 => y 0 ^ 2 + y 1 ^ 2)
      ((2 * x 0) • coordCLM 0 + (2 * x 1) • coordCLM 1) x := by
    have h0 := (hasFDerivAt_coord 0 x).fun_mul (hasFDerivAt_coord 0 x)
    have h1 := (hasFDerivAt_coord 1 x).fun_mul (hasFDerivAt_coord 1 x)
    have hsum := h0.fun_add h1
    have hfun : (fun y : E3 => y 0 * y 0 + y 1 * y 1) = fun y : E3 => y 0 ^ 2 + y 1 ^ 2 := by
      funext y; ring
    have hder : (x 0 • coordCLM 0 + x 0 • coordCLM 0) +
        (x 1 • coordCLM 1 + x 1 • coordCLM 1) =
        (2 * x 0) • coordCLM 0 + (2 * x 1) • coordCLM 1 := by
      ext v; simp [coordCLM_apply]; ring
    rw [hfun, hder] at hsum
    exact hsum
  have htot := hs2_fd.fun_mul hI_fd
  rw [hasGradientAt_iff_hasFDerivAt]
  have hG'_int : Integrable (fun ta => G' ta x) μI :=
    ((hG'_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hLI_eval : ∀ i : Fin 3,
      (∫ ta, G' ta x ∂μI) (basisVec i) =
      ∫ ta in (0 : ℝ)..1, ta * F' (scaleH ta x) (scaleH ta (basisVec i)) 2 := by
    intro i
    rw [integral_clm_apply hG'_int (basisVec i),
      ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr (fun ta _ => ?_)
    simp [G', coordCLM_apply]
  have hrot_id : ∀ y : E3,
      (-y 1 * F' y (basisVec 0) 0 + y 0 * F' y (basisVec 1) 0 = -F y 1) ∧
      (-y 1 * F' y (basisVec 0) 1 + y 0 * F' y (basisVec 1) 1 = F y 0) ∧
      (-y 1 * F' y (basisVec 0) 2 + y 0 * F' y (basisVec 1) 2 = 0) := by
    intro y
    have heq := fderiv_azimuthal_eq hFd hFrot y
    rw [azimuthal_eq_sum y, map_add, map_smul, map_smul] at heq
    refine ⟨?_, ?_, ?_⟩
    · have h := congr_arg (fun v : E3 => v 0) heq
      simpa [azimuthal_apply_0] using h
    · have h := congr_arg (fun v : E3 => v 1) heq
      simpa [azimuthal_apply_1] using h
    · have h := congr_arg (fun v : E3 => v 2) heq
      simpa [azimuthal_apply_2] using h
  have hderiv_F_scale : ∀ (ta : ℝ) (j : Fin 3),
      HasDerivAt (fun s => F (scaleH s x) j)
        (x 0 * F' (scaleH ta x) (basisVec 0) j + x 1 * F' (scaleH ta x) (basisVec 1) j) ta := by
    intro ta j
    rw [hasDerivAt_iff_hasFDerivAt]
    have hline : HasFDerivAt (fun s => scaleH s x)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (projH x)) ta := by
      have h : (fun s => scaleH s x) = fun s => s • projH x + projZ x := by
        funext s; simp [scaleH]
      rw [h]
      exact ((hasFDerivAt_id ta).smul_const (projH x)).add_const (projZ x)
    have hF : HasFDerivAt (fun s => F (scaleH s x))
        ((F' (scaleH ta x)).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (projH x))) ta :=
      (hFd (scaleH ta x)).comp ta hline
    have hj : HasFDerivAt (fun s => F (scaleH s x) j)
        ((coordCLM j).comp ((F' (scaleH ta x)).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (projH x)))) ta :=
      (coordCLM j).hasFDerivAt.comp ta hF
    have heq : (coordCLM j).comp ((F' (scaleH ta x)).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (projH x))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight
          (x 0 * F' (scaleH ta x) (basisVec 0) j + x 1 * F' (scaleH ta x) (basisVec 1) j) := by
      ext r
      simp [ContinuousLinearMap.smulRight_apply, projH_apply, map_add, map_smul, coordCLM_apply]
    rwa [heq] at hj
  have hcont_F2 : Continuous (fun ta : ℝ => ta * F (scaleH ta x) 2) :=
    continuous_id.mul ((continuous_coord 2).comp (hFcont.comp (hscale_cont.comp (continuous_id.prodMk continuous_const))))
  have hcont_dF : ∀ i j : Fin 3, Continuous (fun ta : ℝ => F' (scaleH ta x) (basisVec i) j) := by
    intro i j
    exact (continuous_coord j).comp
      ((ContinuousLinearMap.apply ℝ E3 (basisVec i)).continuous.comp
        (hFc.comp (hscale_cont.comp (continuous_id.prodMk continuous_const))))
  have hval0 : ((x 0 ^ 2 + x 1 ^ 2) • (∫ ta, G' ta x ∂μI) +
      (∫ ta in (0 : ℝ)..1, G ta x) •
        ((2 * x 0) • coordCLM 0 + (2 * x 1) • coordCLM 1)) (basisVec 0) =
      x 0 * F x 2 := by
    simp only [clm_add_apply, clm_smul_apply,
      coordCLM_apply, basisVec_self, basisVec_ne (by decide : (0 : Fin 3) ≠ 1),
      smul_eq_mul, mul_one, mul_zero, add_zero]
    rw [hLI_eval 0]
    have hsimp : (fun ta : ℝ => ta * F' (scaleH ta x) (scaleH ta (basisVec 0)) 2) =
        fun ta : ℝ => ta ^ 2 * F' (scaleH ta x) (basisVec 0) 2 := by
      funext ta; rw [scaleH_basisVec_0, map_smul]; simp; ring
    rw [hsimp, ← intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun ta => (x 0 ^ 2 + x 1 ^ 2) * (ta ^ 2 * F' (scaleH ta x) (basisVec 0) 2)) volume 0 1 :=
      (((continuous_pow 2).mul (hcont_dF 0 2)).const_mul _).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun ta => (2 * x 0) * G ta x) volume 0 1 :=
      (hcont_F2.const_mul _).intervalIntegrable 0 1
    have hi12 : IntervalIntegrable (fun ta => (x 0 ^ 2 + x 1 ^ 2) * (ta ^ 2 * F' (scaleH ta x) (basisVec 0) 2) +
        (2 * x 0) * G ta x) volume 0 1 := hi1.add hi2
    rw [mul_comm (∫ ta in (0 : ℝ)..1, G ta x) (2 * x 0), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi1 hi2]
    let g0 : ℝ → ℝ := fun ta => x 0 * ta ^ 2 * F (scaleH ta x) 2
    have hg0 : ∀ ta ∈ uIcc (0 : ℝ) 1,
        HasDerivAt g0 ((x 0 ^ 2 + x 1 ^ 2) * (ta ^ 2 * F' (scaleH ta x) (basisVec 0) 2) +
          2 * x 0 * G ta x) ta := by
      intro ta _
      have h1 : HasDerivAt (fun s => x 0 * s ^ 2) (x 0 * (2 * ta)) ta := by
        simpa using (hasDerivAt_pow 2 ta).const_mul (x 0)
      have hprod := h1.fun_mul (hderiv_F_scale ta 2)
      have h2 := (hrot_id (scaleH ta x)).2.2
      simp only [scaleH_coord_0, scaleH_coord_1] at h2
      have hmul : ta ^ 2 * x 0 * x 1 * F' (scaleH ta x) (basisVec 1) 2 =
          ta ^ 2 * x 1 ^ 2 * F' (scaleH ta x) (basisVec 0) 2 := by
        linear_combination (ta * x 1) * h2
      have heq : x 0 * (2 * ta) * F (scaleH ta x) 2 +
          x 0 * ta ^ 2 * (x 0 * F' (scaleH ta x) (basisVec 0) 2 + x 1 * F' (scaleH ta x) (basisVec 1) 2) =
          (x 0 ^ 2 + x 1 ^ 2) * (ta ^ 2 * F' (scaleH ta x) (basisVec 0) 2) + 2 * x 0 * G ta x := by
        dsimp only [G]; linear_combination hmul
      rwa [heq] at hprod
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg0 hi12]
    simp [g0, scaleH_one]
  have hval1 : ((x 0 ^ 2 + x 1 ^ 2) • (∫ ta, G' ta x ∂μI) +
      (∫ ta in (0 : ℝ)..1, G ta x) •
        ((2 * x 0) • coordCLM 0 + (2 * x 1) • coordCLM 1)) (basisVec 1) =
      x 1 * F x 2 := by
    simp only [clm_add_apply, clm_smul_apply,
      coordCLM_apply, basisVec_self, basisVec_ne (by decide : (1 : Fin 3) ≠ 0),
      smul_eq_mul, mul_one, mul_zero, zero_add]
    rw [hLI_eval 1]
    have hsimp : (fun ta : ℝ => ta * F' (scaleH ta x) (scaleH ta (basisVec 1)) 2) =
        fun ta : ℝ => ta ^ 2 * F' (scaleH ta x) (basisVec 1) 2 := by
      funext ta; rw [scaleH_basisVec_1, map_smul]; simp; ring
    rw [hsimp, ← intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun ta => (x 0 ^ 2 + x 1 ^ 2) * (ta ^ 2 * F' (scaleH ta x) (basisVec 1) 2)) volume 0 1 :=
      (((continuous_pow 2).mul (hcont_dF 1 2)).const_mul _).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun ta => (2 * x 1) * G ta x) volume 0 1 :=
      (hcont_F2.const_mul _).intervalIntegrable 0 1
    have hi12 : IntervalIntegrable (fun ta => (x 0 ^ 2 + x 1 ^ 2) * (ta ^ 2 * F' (scaleH ta x) (basisVec 1) 2) +
        (2 * x 1) * G ta x) volume 0 1 := hi1.add hi2
    rw [mul_comm (∫ ta in (0 : ℝ)..1, G ta x) (2 * x 1), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi1 hi2]
    let g1 : ℝ → ℝ := fun ta => x 1 * ta ^ 2 * F (scaleH ta x) 2
    have hg1 : ∀ ta ∈ uIcc (0 : ℝ) 1,
        HasDerivAt g1 ((x 0 ^ 2 + x 1 ^ 2) * (ta ^ 2 * F' (scaleH ta x) (basisVec 1) 2) +
          2 * x 1 * G ta x) ta := by
      intro ta _
      have h1 : HasDerivAt (fun s => x 1 * s ^ 2) (x 1 * (2 * ta)) ta := by
        simpa using (hasDerivAt_pow 2 ta).const_mul (x 1)
      have hprod := h1.fun_mul (hderiv_F_scale ta 2)
      have h2 := (hrot_id (scaleH ta x)).2.2
      simp only [scaleH_coord_0, scaleH_coord_1] at h2
      have hmul : ta ^ 2 * x 0 * x 1 * F' (scaleH ta x) (basisVec 0) 2 =
          ta ^ 2 * x 0 ^ 2 * F' (scaleH ta x) (basisVec 1) 2 := by
        linear_combination -(ta * x 0) * h2
      have heq : x 1 * (2 * ta) * F (scaleH ta x) 2 +
          x 1 * ta ^ 2 * (x 0 * F' (scaleH ta x) (basisVec 0) 2 + x 1 * F' (scaleH ta x) (basisVec 1) 2) =
          (x 0 ^ 2 + x 1 ^ 2) * (ta ^ 2 * F' (scaleH ta x) (basisVec 1) 2) + 2 * x 1 * G ta x := by
        dsimp only [G]; linear_combination hmul
      rwa [heq] at hprod
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg1 hi12]
    simp [g1, scaleH_one]
  have hval2 : ((x 0 ^ 2 + x 1 ^ 2) • (∫ ta, G' ta x ∂μI) +
      (∫ ta in (0 : ℝ)..1, G ta x) •
        ((2 * x 0) • coordCLM 0 + (2 * x 1) • coordCLM 1)) (basisVec 2) =
      -(x 0 * F x 0 + x 1 * F x 1) := by
    simp only [clm_add_apply, clm_smul_apply,
      coordCLM_apply, basisVec_ne (by decide : (2 : Fin 3) ≠ 0),
      basisVec_ne (by decide : (2 : Fin 3) ≠ 1),
      smul_eq_mul, mul_zero, add_zero]
    rw [hLI_eval 2]
    have hsimp : (fun ta : ℝ => ta * F' (scaleH ta x) (scaleH ta (basisVec 2)) 2) =
        fun ta : ℝ => ta * F' (scaleH ta x) (basisVec 2) 2 := by
      funext ta; rw [scaleH_basisVec_2]
    rw [hsimp, ← intervalIntegral.integral_const_mul]
    have hi : IntervalIntegrable (fun ta => (x 0 ^ 2 + x 1 ^ 2) * (ta * F' (scaleH ta x) (basisVec 2) 2)) volume 0 1 :=
      ((continuous_id.mul (hcont_dF 2 2)).const_mul _).intervalIntegrable 0 1
    let g2 : ℝ → ℝ := fun ta => -(ta * (x 0 * F (scaleH ta x) 0 + x 1 * F (scaleH ta x) 1))
    have hg2 : ∀ ta ∈ uIcc (0 : ℝ) 1,
        HasDerivAt g2 ((x 0 ^ 2 + x 1 ^ 2) * (ta * F' (scaleH ta x) (basisVec 2) 2)) ta := by
      intro ta _
      have hlin := ((hderiv_F_scale ta 0).const_mul (x 0)).fun_add
        ((hderiv_F_scale ta 1).const_mul (x 1))
      have hprod := ((hasDerivAt_id ta).fun_mul hlin).fun_neg
      simp only [id_eq] at hprod
      have hr0 := (hrot_id (scaleH ta x)).1
      have hr1 := (hrot_id (scaleH ta x)).2.1
      simp only [scaleH_coord_0, scaleH_coord_1] at hr0 hr1
      have hdiv := hFdiv (scaleH ta x)
      have hF0 : F (scaleH ta x) 0 =
          -(ta * x 1) * F' (scaleH ta x) (basisVec 0) 1 +
          (ta * x 0) * F' (scaleH ta x) (basisVec 1) 1 := hr1.symm
      have hF1 : F (scaleH ta x) 1 =
          (ta * x 1) * F' (scaleH ta x) (basisVec 0) 0 -
          (ta * x 0) * F' (scaleH ta x) (basisVec 1) 0 := by linarith
      have hF22 : F' (scaleH ta x) (basisVec 2) 2 =
          -F' (scaleH ta x) (basisVec 0) 0 - F' (scaleH ta x) (basisVec 1) 1 := by linarith
      have heq : -(1 * (x 0 * F (scaleH ta x) 0 + x 1 * F (scaleH ta x) 1) +
          ta * (x 0 * (x 0 * F' (scaleH ta x) (basisVec 0) 0 + x 1 * F' (scaleH ta x) (basisVec 1) 0) +
                x 1 * (x 0 * F' (scaleH ta x) (basisVec 0) 1 + x 1 * F' (scaleH ta x) (basisVec 1) 1))) =
          (x 0 ^ 2 + x 1 ^ 2) * (ta * F' (scaleH ta x) (basisVec 2) 2) := by
        rw [hF0, hF1, hF22]; ring
      rwa [heq] at hprod
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg2 hi]
    simp [g2, scaleH_one]
  have hL_eq : (x 0 ^ 2 + x 1 ^ 2) • (∫ ta, G' ta x ∂μI) +
      (∫ ta in (0 : ℝ)..1, G ta x) •
        ((2 * x 0) • coordCLM 0 + (2 * x 1) • coordCLM 1) =
      InnerProductSpace.toDual ℝ E3 (cross (azimuthal x) (F x)) := by
    ext v
    rw [eq_sum_basisVec v, map_add, map_add, map_smul, map_smul, map_smul,
      map_add, map_add, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul, hval0, hval1, hval2, toDual_eval,
      inner_basisVec, cross_apply_0, cross_apply_1, cross_apply_2,
      azimuthal_apply_0, azimuthal_apply_1, azimuthal_apply_2]
    ring
  first | rwa [hL_eq] at htot | (rw [add_comm] at hL_eq; rwa [hL_eq] at htot)

private lemma fluxOf_segment_of_c1 {F : E3 → E3} {F' : E3 → E3 →L[ℝ] E3}
    (hFd : ∀ x, HasFDerivAt F (F' x) x) (hFc : Continuous F')
    (hFrot : ∀ t x, F (rotZ t x) = rotZ t (F x))
    (hFdiv : ∀ x, F' x (basisVec 0) 0 + F' x (basisVec 1) 1 + F' x (basisVec 2) 2 = 0)
    (x h : E3) :
    fluxOf F (x + h) - fluxOf F x =
      ∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (x + t • h)) (F (x + t • h)), h⟫ := by
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr (fun y => (hFd y).continuousAt)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => fluxOf F (x + s • h))
        ⟪cross (azimuthal (x + t • h)) (F (x + t • h)), h⟫ t := by
    intro t _
    have hgrad : HasFDerivAt (fluxOf F)
        (InnerProductSpace.toDual ℝ E3 (cross (azimuthal (x + t • h)) (F (x + t • h))))
        (x + t • h) :=
      hasGradientAt_iff_hasFDerivAt.1
        (hasGradientAt_fluxOf_of_c1 hFd hFc hFrot hFdiv (x + t • h))
    have hline : HasDerivAt (fun s : ℝ => x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have hcomp := HasFDerivAt.comp_hasDerivAt (l := fluxOf F) t hgrad hline
    rw [toDual_eval] at hcomp
    exact hcomp
  have hcont : Continuous (fun t : ℝ => ⟪cross (azimuthal (x + t • h)) (F (x + t • h)), h⟫) := by
    have hline : Continuous (fun t : ℝ => x + t • h) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (continuous_cross (continuous_azimuthal.comp hline) (hFcont.comp hline)).inner
      continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  simpa using hftc.symm

/-! ### Main theorems -/

/-- `∇ψ = k × B̄` for a continuous divergence-free field: `∂_s ψ = s B̄_z` and `∂_z ψ = -s B̄_s`. -/
theorem hasGradientAt_poloidalFlux {BB : E3 → E3} (hB : Continuous BB)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪BB xx, ∇ ph xx⟫ = 0)
    (xx : E3) :
    HasGradientAt (poloidalFlux BB) (cross (azimuthal xx) (axMeanField BB xx)) xx := by
  let M : E3 → E3 := axMeanField BB
  have hMcont : Continuous M := continuous_axMeanField_aux hB
  have hMrot : ∀ t y, M (rotZ t y) = rotZ t (M y) := axMeanField_rotZ_aux BB
  have hMdiv : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ y, ⟪M y, ∇ ph y⟫ = 0 :=
    axMeanField_weak_div_zero hB hg
  have hflux_eq : poloidalFlux BB = fluxOf M := funext (poloidalFlux_eq_fluxOf hB)
  rw [hflux_eq]
  have hseg : ∀ h : E3,
      fluxOf M (xx + h) - fluxOf M xx =
      ∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫ := by
    intro h
    by_contra hne
    have hpos : 0 < |fluxOf M (xx + h) - fluxOf M xx -
        ∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    let R : ℝ := ‖xx‖ + ‖h‖ + 1
    let C : ℝ := ((xx + h) 0 ^ 2 + (xx + h) 1 ^ 2) + (xx 0 ^ 2 + xx 1 ^ 2) + R * ‖h‖ + 1
    have hCpos : 0 < C := by
      dsimp only [C, R]
      have h1 : 0 ≤ (xx + h) 0 ^ 2 + (xx + h) 1 ^ 2 := by positivity
      have h2 : 0 ≤ xx 0 ^ 2 + xx 1 ^ 2 := by positivity
      have h3 : 0 ≤ (‖xx‖ + ‖h‖ + 1) * ‖h‖ := by positivity
      linarith
    let δ : ℝ := |fluxOf M (xx + h) - fluxOf M xx -
        ∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫| / (2 * C)
    have hδpos : 0 < δ := div_pos hpos (by positivity)
    have hRpos : 0 < R := by dsimp only [R]; positivity
    rcases moll_uniform_approx hMcont hRpos.le hδpos with ⟨ep, hep, hepb⟩
    let Mn : E3 → E3 := moll ep M
    have hMn_fd : ∀ y, HasFDerivAt Mn (mollDeriv ep M y) y := hasFDerivAt_moll hep hMcont
    have hMn_cont : Continuous Mn := continuous_iff_continuousAt.mpr (fun y => (hMn_fd y).continuousAt)
    have hseg_n := fluxOf_segment_of_c1 hMn_fd (continuous_mollDeriv hep hMcont)
      (moll_rotZ hep hMcont hMrot) (moll_div_zero hep hMcont hMdiv) xx h
    have hflux_diff : ∀ y : E3, ‖y‖ ≤ R →
        |fluxOf Mn y - fluxOf M y| ≤ (y 0 ^ 2 + y 1 ^ 2) * δ := by
      intro y hy
      unfold fluxOf
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ y 0 ^ 2 + y 1 ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hc1 : Continuous (fun ta : ℝ => ta * Mn (scaleH ta y) 2) := by
        have hs : Continuous (fun ta : ℝ => scaleH ta y) := by
          have : (fun ta : ℝ => scaleH ta y) = fun ta => !₂[ta * y 0, ta * y 1, y 2] := by
            funext ta; exact scaleH_apply ta y
          rw [this]
          exact continuous_vec3 (continuous_id.mul continuous_const)
            (continuous_id.mul continuous_const) continuous_const
        exact continuous_id.mul ((continuous_coord 2).comp (hMn_cont.comp hs))
      have hc2 : Continuous (fun ta : ℝ => ta * M (scaleH ta y) 2) := by
        have hs : Continuous (fun ta : ℝ => scaleH ta y) := by
          have : (fun ta : ℝ => scaleH ta y) = fun ta => !₂[ta * y 0, ta * y 1, y 2] := by
            funext ta; exact scaleH_apply ta y
          rw [this]
          exact continuous_vec3 (continuous_id.mul continuous_const)
            (continuous_id.mul continuous_const) continuous_const
        exact continuous_id.mul ((continuous_coord 2).comp (hMcont.comp hs))
      rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
        ← Real.norm_eq_abs]
      have hbd : ∀ ta ∈ uIoc (0 : ℝ) 1, ‖ta * Mn (scaleH ta y) 2 - ta * M (scaleH ta y) 2‖ ≤ δ := by
        intro ta hta
        rw [uIoc_of_le zero_le_one] at hta
        have htaIcc : ta ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hta
        have hmem : scaleH ta y ∈ Metric.closedBall (0 : E3) R := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (norm_scaleH_le htaIcc y).trans hy
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg htaIcc.1]
        have hc : |Mn (scaleH ta y) 2 - M (scaleH ta y) 2| ≤ ‖Mn (scaleH ta y) - M (scaleH ta y)‖ := by
          simpa using abs_coord_le_norm (Mn (scaleH ta y) - M (scaleH ta y)) 2
        calc ta * |Mn (scaleH ta y) 2 - M (scaleH ta y) 2|
            ≤ 1 * ‖Mn (scaleH ta y) - M (scaleH ta y)‖ :=
              mul_le_mul htaIcc.2 hc (abs_nonneg _) zero_le_one
          _ ≤ δ := by rw [one_mul]; exact hepb _ hmem
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hseg_diff : |(∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (Mn (xx + t • h)), h⟫) -
        ∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫| ≤ R * ‖h‖ * δ := by
      have hline : Continuous (fun t : ℝ => xx + t • h) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hc1 : Continuous (fun t : ℝ => ⟪cross (azimuthal (xx + t • h)) (Mn (xx + t • h)), h⟫) :=
        (continuous_cross (continuous_azimuthal.comp hline) (hMn_cont.comp hline)).inner continuous_const
      have hc2 : Continuous (fun t : ℝ => ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫) :=
        (continuous_cross (continuous_azimuthal.comp hline) (hMcont.comp hline)).inner continuous_const
      rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
        ← Real.norm_eq_abs]
      have hbd : ∀ t ∈ uIoc (0 : ℝ) 1,
          ‖⟪cross (azimuthal (xx + t • h)) (Mn (xx + t • h)), h⟫ -
            ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫‖ ≤ R * ‖h‖ * δ := by
        intro t ht
        rw [uIoc_of_le zero_le_one] at ht
        have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
        have hnorm_pt : ‖xx + t • h‖ ≤ R := by
          calc ‖xx + t • h‖ ≤ ‖xx‖ + ‖t • h‖ := norm_add_le _ _
            _ = ‖xx‖ + t * ‖h‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htIcc.1]
            _ ≤ ‖xx‖ + 1 * ‖h‖ := by gcongr; exact htIcc.2
            _ ≤ R := by dsimp only [R]; linarith
        have hmem : xx + t • h ∈ Metric.closedBall (0 : E3) R := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm_pt
        rw [← inner_sub_left, ← cross_sub_right, Real.norm_eq_abs]
        calc |⟪cross (azimuthal (xx + t • h)) (Mn (xx + t • h) - M (xx + t • h)), h⟫|
            ≤ ‖cross (azimuthal (xx + t • h)) (Mn (xx + t • h) - M (xx + t • h))‖ * ‖h‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖azimuthal (xx + t • h)‖ * ‖Mn (xx + t • h) - M (xx + t • h)‖) * ‖h‖ :=
              mul_le_mul_of_nonneg_right (norm_cross_le _ _) (norm_nonneg h)
          _ ≤ (R * δ) * ‖h‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
              exact mul_le_mul ((norm_azimuthal_le _).trans hnorm_pt) (hepb _ hmem)
                (norm_nonneg _) (by dsimp only [R]; positivity)
          _ = R * ‖h‖ * δ := by ring
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have h1 := hflux_diff (xx + h) (by
      calc ‖xx + h‖ ≤ ‖xx‖ + ‖h‖ := norm_add_le _ _
        _ ≤ R := by dsimp only [R]; linarith)
    have h2 := hflux_diff xx (by dsimp only [R]; linarith [norm_nonneg h])
    have htri : |fluxOf M (xx + h) - fluxOf M xx -
        ∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫| ≤
        |fluxOf Mn (xx + h) - fluxOf M (xx + h)| + |fluxOf Mn xx - fluxOf M xx| +
        |(∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (Mn (xx + t • h)), h⟫) -
          ∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫| := by
      have hid : fluxOf M (xx + h) - fluxOf M xx -
          ∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫ =
          -(fluxOf Mn (xx + h) - fluxOf M (xx + h)) + (fluxOf Mn xx - fluxOf M xx) +
          ((∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (Mn (xx + t • h)), h⟫) -
            ∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫) := by
        linarith [hseg_n]
      rw [hid]
      calc |-(fluxOf Mn (xx + h) - fluxOf M (xx + h)) + (fluxOf Mn xx - fluxOf M xx) +
              ((∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (Mn (xx + t • h)), h⟫) -
                ∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫)|
          ≤ |-(fluxOf Mn (xx + h) - fluxOf M (xx + h)) + (fluxOf Mn xx - fluxOf M xx)| +
            |(∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (Mn (xx + t • h)), h⟫) -
              ∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫| :=
            abs_add_le _ _
        _ ≤ |-(fluxOf Mn (xx + h) - fluxOf M (xx + h))| + |fluxOf Mn xx - fluxOf M xx| +
            |(∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (Mn (xx + t • h)), h⟫) -
              ∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫| := by
            gcongr; exact abs_add_le _ _
        _ = _ := by rw [abs_neg]
    have hlt : C * δ < |fluxOf M (xx + h) - fluxOf M xx -
        ∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫| := by
      dsimp only [δ]
      have hneC : C ≠ 0 := hCpos.ne'
      have heq : C * (|fluxOf M (xx + h) - fluxOf M xx -
          ∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫| / (2 * C)) =
          |fluxOf M (xx + h) - fluxOf M xx -
            ∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫| / 2 := by
        rw [← mul_div_assoc, mul_comm 2 C, mul_div_mul_left _ _ hneC]
      rw [heq]
      linarith
    have hleC : |fluxOf Mn (xx + h) - fluxOf M (xx + h)| + |fluxOf Mn xx - fluxOf M xx| +
        |(∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (Mn (xx + t • h)), h⟫) -
          ∫ t in (0 : ℝ)..1, ⟪cross (azimuthal (xx + t • h)) (M (xx + t • h)), h⟫| ≤ C * δ := by
      dsimp only [C]
      nlinarith [h1, h2, hseg_diff, hδpos]
    linarith
  let V : E3 → E3 := fun y => cross (azimuthal y) (M y)
  have hVcont : Continuous V := continuous_cross continuous_azimuthal hMcont
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  rcases Metric.continuousAt_iff.mp hVcont.continuousAt c hc with ⟨δ, hδ, hδ_prop⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E3) hδ] with h hh
  have hh_lt : ‖h‖ < δ := by simpa [Metric.mem_ball] using hh
  simp only [toDual_eval]
  rw [hseg h]
  change ‖(∫ t in (0 : ℝ)..1, ⟪V (xx + t • h), h⟫) - ⟪V xx, h⟫‖ ≤ c * ‖h‖
  have hconst : ⟪V xx, h⟫ = ∫ _t in (0 : ℝ)..1, ⟪V xx, h⟫ := by
    simp
  have hline : Continuous (fun t : ℝ => xx + t • h) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hc1 : Continuous (fun t : ℝ => ⟪V (xx + t • h), h⟫) :=
    (hVcont.comp hline).inner continuous_const
  rw [hconst, ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1)]
  have hbd : ∀ t ∈ uIoc (0 : ℝ) 1, ‖⟪V (xx + t • h), h⟫ - ⟪V xx, h⟫‖ ≤ c * ‖h‖ := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    rw [← inner_sub_left, Real.norm_eq_abs]
    have hd : dist (xx + t • h) xx < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg htIcc.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg h) htIcc.2) hh_lt
    have hVle : ‖V (xx + t • h) - V xx‖ ≤ c := by
      rw [← dist_eq_norm]; exact le_of_lt (hδ_prop hd)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hVle (norm_nonneg h))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

theorem continuous_axMeanField {BB : E3 → E3} (hB : Continuous BB) : Continuous (axMeanField BB) :=
  continuous_axMeanField_aux hB

/-- The azimuthal average commutes with rotations about the axis. -/
theorem axMeanField_rotZ (FF : E3 → E3) (tt : ℝ) (xx : E3) :
    axMeanField FF (rotZ tt xx) = rotZ tt (axMeanField FF xx) :=
  axMeanField_rotZ_aux FF tt xx

theorem poloidalFlux_rotZ (BB : E3 → E3) (tt : ℝ) (xx : E3) :
    poloidalFlux BB (rotZ tt xx) = poloidalFlux BB xx := by
  unfold poloidalFlux
  have hs2 : rotZ tt xx 0 ^ 2 + rotZ tt xx 1 ^ 2 = xx 0 ^ 2 + xx 1 ^ 2 := by
    simp only [rotZ_apply_0, rotZ_apply_1]
    have hsc := Real.sin_sq_add_cos_sq tt
    calc (Real.cos tt * xx 0 - Real.sin tt * xx 1) ^ 2 +
          (Real.sin tt * xx 0 + Real.cos tt * xx 1) ^ 2
        = (Real.sin tt ^ 2 + Real.cos tt ^ 2) * (xx 0 ^ 2 + xx 1 ^ 2) := by ring
      _ = xx 0 ^ 2 + xx 1 ^ 2 := by rw [hsc, one_mul]
  rw [hs2]
  congr 1
  refine intervalIntegral.integral_congr ?_
  intro ta _
  have hpt : (!₂[ta * rotZ tt xx 0, ta * rotZ tt xx 1, rotZ tt xx 2] : E3) =
      rotZ tt !₂[ta * xx 0, ta * xx 1, xx 2] := by
    ext i
    fin_cases i
    · change ta * rotZ tt xx 0 = Real.cos tt * (ta * xx 0) - Real.sin tt * (ta * xx 1)
      rw [rotZ_apply_0]; ring
    · change ta * rotZ tt xx 1 = Real.sin tt * (ta * xx 0) + Real.cos tt * (ta * xx 1)
      rw [rotZ_apply_1]; ring
    · rfl
  dsimp only
  rw [hpt, axMean_rotZ]

private lemma measurable_rotZ_uncurry : Measurable (fun p : ℝ × E3 => rotZ p.1 p.2) :=
  continuous_rotZ_uncurry.measurable

private lemma measurable_rotZ_comp {α : Type*} [MeasurableSpace α] {ff : α → ℝ} {gg : α → E3}
    (hf : Measurable ff) (hg : Measurable gg) : Measurable (fun a => rotZ (ff a) (gg a)) := by
  have h2 : Measurable (fun a => (ff a, gg a)) := hf.prodMk hg
  have h3 := measurable_rotZ_uncurry.comp h2
  exact h3

private lemma isFiniteMeasure_circle :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma axMeanField_eq_setIntegral (FF : E3 → E3) (x : E3) :
    axMeanField FF x =
      (2 * Real.pi)⁻¹ • ∫ t in Ioc (0 : ℝ) (2 * Real.pi), rotZ (-t) (FF (rotZ t x)) := by
  unfold axMeanField
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

private lemma integrable_axMeanField_of_stronglyMeasurable {Om : Set E3} (hO : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {UU : E3 → E3} (hUm : StronglyMeasurable UU)
    (hU : IntegrableOn UU Om) : IntegrableOn (axMeanField UU) Om := by
  have := isFiniteMeasure_circle
  have hF_meas : Measurable (fun p : ℝ × E3 => rotZ (-p.1) (UU (rotZ p.1 p.2))) :=
    measurable_rotZ_comp measurable_fst.neg (hUm.measurable.comp measurable_rotZ_uncurry)
  have hslice : ∀ t : ℝ, Integrable (fun x => rotZ (-t) (UU (rotZ t x))) (volume.restrict Om) := by
    intro t
    have hrot_int : Integrable (fun x => UU (rotZ t x)) (volume.restrict Om) :=
      ((measurePreserving_rotZ_restrict hO hax t).integrable_comp_emb
        (rotZ_measurableEmbedding t)).mpr hU
    exact (rotZEquiv (-t)).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hrot_int
  have hnorm : ∀ t : ℝ, ∫ x in Om, ‖rotZ (-t) (UU (rotZ t x))‖ = ∫ x in Om, ‖UU x‖ := by
    intro t
    simp only [norm_rotZ]
    exact setIntegral_rotZ_eq hO hax t (fun x => ‖UU x‖)
  have hF_int : Integrable (fun p : ℝ × E3 => rotZ (-p.1) (UU (rotZ p.1 p.2)))
      ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.restrict Om)) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hslice, ?_⟩
    simp only [hnorm]
    exact integrable_const _
  have h1 := hF_int.integral_prod_right.smul (2 * Real.pi)⁻¹
  refine Integrable.congr h1 (Filter.Eventually.of_forall (fun x => ?_))
  exact (axMeanField_eq_setIntegral UU x).symm

private lemma axMeanField_congr_ae {Om : Set E3} (hO : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {UU VV : E3 → E3}
    (hUV : UU =ᵐ[volume.restrict Om] VV) :
    axMeanField VV =ᵐ[volume.restrict Om] axMeanField UU := by
  have := isFiniteMeasure_circle
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ : ∃ N, {x | UU x ≠ VV x} ⊆ N ∧ MeasurableSet N ∧
      (volume.restrict Om : Measure E3) N = 0 :=
    exists_measurable_superset_of_null (ae_iff.mp hUV)
  have hE_meas : MeasurableSet ((fun p : ℝ × E3 => rotZ p.1 p.2) ⁻¹' N) :=
    measurable_rotZ_uncurry hN_meas
  have hslice : ∀ t : ℝ, (volume.restrict Om : Measure E3)
      (Prod.mk t ⁻¹' ((fun p : ℝ × E3 => rotZ p.1 p.2) ⁻¹' N)) = 0 := by
    intro t
    change (volume.restrict Om : Measure E3) (rotZ t ⁻¹' N) = 0
    rw [(measurePreserving_rotZ_restrict hO hax t).measure_preimage hN_meas.nullMeasurableSet,
      hN_zero]
  have hE_zero : ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.restrict Om))
      ((fun p : ℝ × E3 => rotZ p.1 p.2) ⁻¹' N) = 0 := by
    rw [Measure.prod_apply hE_meas]
    simp only [hslice, lintegral_zero]
  rw [Measure.prod_apply_symm hE_meas,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right hE_meas)] at hE_zero
  filter_upwards [hE_zero] with x hx
  rw [axMeanField_eq_setIntegral, axMeanField_eq_setIntegral]
  congr 1
  refine integral_congr_ae ?_
  have ht_ae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)) : Measure ℝ), rotZ t x ∉ N := by
    rw [ae_iff]
    simp only [not_not]
    exact hx
  filter_upwards [ht_ae] with t ht
  have heq : UU (rotZ t x) = VV (rotZ t x) := by
    by_contra hne
    exact ht (hN_sub hne)
  rw [heq]

private lemma integrableOn_axMeanField {Om : Set E3} (hO : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {UU : E3 → E3} (hU : IntegrableOn UU Om) :
    IntegrableOn (axMeanField UU) Om := by
  obtain ⟨VV, hVm, hUV⟩ := hU.aestronglyMeasurable
  have hV : IntegrableOn VV Om := Integrable.congr hU hUV
  exact Integrable.congr (integrable_axMeanField_of_stronglyMeasurable hO hax hVm hV)
    (axMeanField_congr_ae hO hax hUV)

private lemma integral_axMean_cross_aux {Om : Set E3} (hO : MeasurableSet Om)
    (hb : Bornology.IsBounded Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {XX : E3 → ℝ} (hX : Continuous XX)
    (hXax : ∀ tt : ℝ, ∀ xx, XX (rotZ tt xx) = XX xx) {UU : E3 → E3}
    (hU_int_ax : IntegrableOn (axMeanField UU) Om)
    {BB : E3 → E3} (hB : Continuous BB) :
    ∫ xx in Om, XX xx * ⟪cross (axMeanField UU xx) (BB xx - axMeanField BB xx), azimuthal xx⟫ = 0 := by
  let μt : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let μx : Measure E3 := volume.restrict Om
  haveI : IsFiniteMeasure μt :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let V : E3 → E3 := axMeanField UU
  let B' : E3 → E3 := fun x => BB x - axMeanField BB x
  let h : E3 → ℝ := fun x => XX x * ⟪cross (V x) (B' x), azimuthal x⟫
  have hB'_cont : Continuous B' := hB.sub (continuous_axMeanField_aux hB)
  obtain ⟨V', hV'_sm, hV'_eq⟩ : ∃ V' : E3 → E3, StronglyMeasurable V' ∧ V =ᵐ[μx] V' :=
    hU_int_ax.aestronglyMeasurable
  have hV'_int : Integrable V' μx := hU_int_ax.congr hV'_eq
  let H : ℝ → E3 → ℝ := fun t x =>
    XX x * ⟪cross (V x) (rotZ (-t) (B' (rotZ t x))), azimuthal x⟫
  let H' : ℝ → E3 → ℝ := fun t x =>
    XX x * ⟪cross (V' x) (rotZ (-t) (B' (rotZ t x))), azimuthal x⟫
  have h_rot : ∀ t x, h (rotZ t x) = H t x := by
    intro t x
    dsimp only [h, H, V]
    rw [hXax t x, axMeanField_rotZ_aux, azimuthal_rotZ]
    have hcr : cross (rotZ t (axMeanField UU x)) (B' (rotZ t x)) =
        rotZ t (cross (axMeanField UU x) (rotZ (-t) (B' (rotZ t x)))) := by
      rw [← rotZ_cross, rotZ_add_neg]
    rw [hcr, inner_rotZ]
  have hint_t : ∀ t : ℝ, ∫ x in Om, h x = ∫ x in Om, H' t x := by
    intro t
    rw [← setIntegral_rotZ_eq hO hax t h]
    have h1 : (fun x => h (rotZ t x)) = fun x => H t x := funext (h_rot t)
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hV'_eq] with x hx
    simp only [H, H', hx]
  have hH'_meas : Measurable (Function.uncurry H') := by
    have hB'rot : Continuous (fun p : ℝ × E3 => rotZ (-p.1) (B' (rotZ p.1 p.2))) :=
      continuous_rotZ_uncurry.comp
        ((continuous_neg.comp continuous_fst).prodMk (hB'_cont.comp continuous_rotZ_uncurry))
    have hcr : Measurable (fun p : ℝ × E3 => cross (V' p.2) (rotZ (-p.1) (B' (rotZ p.1 p.2)))) :=
      (continuous_cross continuous_fst continuous_snd).measurable.comp
        ((hV'_sm.measurable.comp continuous_snd.measurable).prodMk hB'rot.measurable)
    have hinn : Measurable (fun p : ℝ × E3 =>
        ⟪cross (V' p.2) (rotZ (-p.1) (B' (rotZ p.1 p.2))), azimuthal p.2⟫) :=
      ((continuous_fst : Continuous fun q : E3 × E3 => q.1).inner continuous_snd).measurable.comp
        (hcr.prodMk (continuous_azimuthal.comp continuous_snd).measurable)
    exact (hX.comp continuous_snd).measurable.mul hinn
  have hK : IsCompact (closure Om) := hb.isCompact_closure
  rcases hK.exists_bound_of_continuousOn hX.continuousOn with ⟨CX0, hCX0⟩
  rcases hK.exists_bound_of_continuousOn hB'_cont.continuousOn with ⟨CB0, hCB0⟩
  rcases hK.exists_bound_of_continuousOn continuous_azimuthal.continuousOn with ⟨Ck0, hCk0⟩
  let CX : ℝ := max CX0 0
  let CB : ℝ := max CB0 0
  let Ck : ℝ := max Ck0 0
  have hH'_int : Integrable (Function.uncurry H') (μt.prod μx) := by
    have hdom : Integrable (fun p : ℝ × E3 => (CX * CB * Ck) * ‖V' p.2‖) (μt.prod μx) :=
      (hV'_int.norm.comp_snd μt).const_mul (CX * CB * Ck)
    refine hdom.mono' hH'_meas.stronglyMeasurable.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p ∂(μt.prod μx), p.2 ∈ Om := by
      have hprod : μt.prod μx = (volume.prod volume).restrict (Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Om) := by
        have h := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure E3))
          (Ioc (0 : ℝ) (2 * Real.pi)) Om
        first | simpa [μt, μx] using h | simpa [μt, μx] using h.symm
      rw [hprod]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hO)] with p hp
      exact hp.2
    filter_upwards [hmem] with p hp
    have hxc : p.2 ∈ closure Om := subset_closure hp
    have hrotc : rotZ p.1 p.2 ∈ closure Om := subset_closure ((hax p.1 p.2).mpr hp)
    have h1 : ‖XX p.2‖ ≤ CX := (hCX0 p.2 hxc).trans (le_max_left _ _)
    have h2 : ‖B' (rotZ p.1 p.2)‖ ≤ CB := (hCB0 _ hrotc).trans (le_max_left _ _)
    have h3 : ‖azimuthal p.2‖ ≤ Ck := (hCk0 p.2 hxc).trans (le_max_left _ _)
    have hCXnn : 0 ≤ CX := le_max_right _ _
    have hCBnn : 0 ≤ CB := le_max_right _ _
    have hCknn : 0 ≤ Ck := le_max_right _ _
    change ‖XX p.2 * ⟪cross (V' p.2) (rotZ (-p.1) (B' (rotZ p.1 p.2))), azimuthal p.2⟫‖ ≤
      CX * CB * Ck * ‖V' p.2‖
    rw [norm_mul]
    have hinner : ‖⟪cross (V' p.2) (rotZ (-p.1) (B' (rotZ p.1 p.2))), azimuthal p.2⟫‖ ≤
        ‖cross (V' p.2) (rotZ (-p.1) (B' (rotZ p.1 p.2)))‖ * ‖azimuthal p.2‖ := by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
    calc ‖XX p.2‖ * ‖⟪cross (V' p.2) (rotZ (-p.1) (B' (rotZ p.1 p.2))), azimuthal p.2⟫‖
        ≤ CX * (‖cross (V' p.2) (rotZ (-p.1) (B' (rotZ p.1 p.2)))‖ * ‖azimuthal p.2‖) :=
          mul_le_mul h1 hinner (norm_nonneg _) hCXnn
      _ ≤ CX * ((‖V' p.2‖ * ‖rotZ (-p.1) (B' (rotZ p.1 p.2))‖) * Ck) := by
          refine mul_le_mul_of_nonneg_left ?_ hCXnn
          exact mul_le_mul (norm_cross_le _ _) h3 (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = CX * ((‖V' p.2‖ * ‖B' (rotZ p.1 p.2)‖) * Ck) := by rw [norm_rotZ]
      _ ≤ CX * ((‖V' p.2‖ * CB) * Ck) := by
          gcongr
      _ = CX * CB * Ck * ‖V' p.2‖ := by ring
  have hswap := MeasureTheory.integral_integral_swap (f := H') hH'_int
  have hlhs : ∫ t, (∫ x, H' t x ∂μx) ∂μt = (2 * Real.pi) * ∫ x in Om, h x := by
    have hcon : (fun t => ∫ x, H' t x ∂μx) = fun _ => ∫ x in Om, h x := by
      funext t; exact (hint_t t).symm
    rw [hcon, integral_const, smul_eq_mul]
    have hvol : μt.real univ = 2 * Real.pi := by
      rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by positivity)]
    rw [hvol]
  have hrhs : ∀ x : E3, ∫ t, H' t x ∂μt = 0 := by
    intro x
    let L : E3 →L[ℝ] ℝ := XX x • ((InnerProductSpace.toDual ℝ E3 (azimuthal x)).comp (crossCLM (V' x)))
    have hHeq : (fun t => H' t x) = fun t => L (rotZ (-t) (B' (rotZ t x))) := by
      funext t
      simp only [H', L, clm_smul_apply, ContinuousLinearMap.comp_apply,
        toDual_eval, crossCLM_apply, smul_eq_mul]
      rw [real_inner_comm]
    have hc : Continuous (fun t : ℝ => rotZ (-t) (B' (rotZ t x))) :=
      continuous_rotZ_uncurry.comp
        (continuous_neg.prodMk
          (hB'_cont.comp (continuous_rotZ_uncurry.comp (continuous_id.prodMk continuous_const))))
    have hi : Integrable (fun t : ℝ => rotZ (-t) (B' (rotZ t x))) μt :=
      (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [hHeq, L.integral_comp_comm hi]
    have hzero : ∫ t, rotZ (-t) (B' (rotZ t x)) ∂μt = 0 := by
      have h0 := axMeanField_sub_axMeanField hB x
      unfold axMeanField at h0
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at h0
      have hpi : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
      exact (smul_eq_zero.mp h0).resolve_left hpi
    rw [hzero, map_zero]
  rw [hlhs] at hswap
  simp only [hrhs, integral_zero] at hswap
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hswap).resolve_left hpi

/-- Orthogonality of the azimuthal averages: an axisymmetric weight, an axisymmetric field and a
field without azimuthal mean give no mean electromotive force. -/
theorem integral_axMean_cross {Om : Set E3} (hO : MeasurableSet Om) (hb : Bornology.IsBounded Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {XX : E3 → ℝ} (hX : Continuous XX)
    (hXax : ∀ tt : ℝ, ∀ xx, XX (rotZ tt xx) = XX xx) {UU : E3 → E3} (hU : IntegrableOn UU Om)
    {BB : E3 → E3} (hB : Continuous BB) :
    IntegrableOn (axMeanField UU) Om ∧
    ∫ xx in Om, XX xx * ⟪cross (axMeanField UU xx) (BB xx - axMeanField BB xx), azimuthal xx⟫ = 0 := by
  exact ⟨integrableOn_axMeanField hO hax hU,
    integral_axMean_cross_aux hO hb hax hX hXax (integrableOn_axMeanField hO hax hU) hB⟩

end DynamoLaws
