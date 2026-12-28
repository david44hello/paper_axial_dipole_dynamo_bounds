-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Defs

/-!
# Moments of ellipsoids and the projected dipole fields
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient

/-- The projected dipole field `2/(a_i² + a_j²) (-a_i² x_j e_i + a_j² x_i e_j)` in the plane of the
axes `i, j`. -/
def dipoleField (aa : Fin 3 → ℝ) (ii jj : Fin 3) (xx : E3) : E3 :=
  (2 / (aa ii ^ 2 + aa jj ^ 2)) •
    ((aa jj ^ 2 * xx ii) • basisVec jj - (aa ii ^ 2 * xx jj) • basisVec ii)

private lemma basisVec_apply (ii jj : Fin 3) :
    basisVec ii jj = if jj = ii then 1 else 0 := by
  by_cases h : jj = ii
  · subst h; simp [basisVec]
  · simp [basisVec, h]

private lemma norm_sq_E3 (x : E3) : ‖x‖ ^ 2 = ∑ i : Fin 3, x i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

private lemma continuous_coord (k : Fin 3) : Continuous (fun y : E3 => y k) :=
  (continuous_apply k).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous

private lemma det_toMatrix_basisFun (f : E3 →ₗ[ℝ] E3) :
    LinearMap.det f = (Matrix.of fun i j : Fin 3 => f (basisVec j) i).det := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  congr 1

private lemma setIntegral_image_clm (L : E3 →L[ℝ] E3) (hL : Function.Injective L)
    {s : Set E3} (hs : MeasurableSet s) (g : E3 → ℝ) :
    ∫ x in L '' s, g x = |LinearMap.det (L : E3 →ₗ[ℝ] E3)| * ∫ x in s, g (L x) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x _ => L.hasFDerivAt.hasFDerivWithinAt) hL.injOn g]
  change ∫ x in s, |LinearMap.det (L : E3 →ₗ[ℝ] E3)| * g (L x) = _
  exact integral_const_mul _ _

private lemma setIntegral_image_lm (L : E3 →ₗ[ℝ] E3) (hL : Function.Injective L)
    {s : Set E3} (hs : MeasurableSet s) (g : E3 → ℝ) :
    ∫ x in L '' s, g x = |LinearMap.det L| * ∫ x in s, g (L x) := by
  have h1 : (L.toContinuousLinearMap : E3 →ₗ[ℝ] E3) = L := by
    refine LinearMap.ext fun x => ?_
    simp [LinearMap.coe_toContinuousLinearMap']
  have h2 : Function.Injective L.toContinuousLinearMap := by
    intro x y hxy
    rw [LinearMap.coe_toContinuousLinearMap'] at hxy
    exact hL hxy
  have h := setIntegral_image_clm L.toContinuousLinearMap h2 hs g
  rw [h1, LinearMap.coe_toContinuousLinearMap'] at h
  exact h

private def scaleLM (aa : Fin 3 → ℝ) : E3 →ₗ[ℝ] E3 where
  toFun x := WithLp.toLp 2 (fun i => aa i * x i)
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp [mul_left_comm]

private lemma scaleLM_apply (aa : Fin 3 → ℝ) (x : E3) (i : Fin 3) :
    scaleLM aa x i = aa i * x i := rfl

private lemma scaleLM_injective {aa : Fin 3 → ℝ} (ha : ∀ i, aa i ≠ 0) :
    Function.Injective (scaleLM aa) := by
  intro x y hxy
  ext i
  have hi : aa i * x i = aa i * y i := congrArg (fun z : E3 => z i) hxy
  exact mul_left_cancel₀ (ha i) hi

private lemma scaleLM_image_ball {aa : Fin 3 → ℝ} (ha : ∀ i, 0 < aa i) :
    scaleLM aa '' Metric.ball (0 : E3) 1 = ellipsoid aa := by
  ext x
  simp only [mem_image, Metric.mem_ball, dist_zero_right, ellipsoid, mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hysq : ∑ i : Fin 3, y i ^ 2 < 1 := by
      rw [← norm_sq_E3]
      nlinarith [norm_nonneg y]
    have hterm : ∀ i : Fin 3, (scaleLM aa y i) ^ 2 / aa i ^ 2 = y i ^ 2 := by
      intro i
      rw [scaleLM_apply, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 (ha i).ne')]
    simpa [hterm] using hysq
  · intro hx
    refine ⟨WithLp.toLp 2 (fun i => x i / aa i), ?_, ?_⟩
    · have hsq : ‖WithLp.toLp 2 (fun i => x i / aa i)‖ ^ 2 < 1 := by
        rw [norm_sq_E3]
        simpa [div_pow] using hx
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => x i / aa i))]
    · ext i
      change aa i * (x i / aa i) = x i
      exact mul_div_cancel₀ _ (ha i).ne'

private lemma det_scaleLM (aa : Fin 3 → ℝ) :
    LinearMap.det (scaleLM aa) = aa 0 * aa 1 * aa 2 := by
  rw [det_toMatrix_basisFun, Matrix.det_fin_three]
  simp [scaleLM_apply, basisVec_apply]

private lemma integral_ellipsoid_eq {aa : Fin 3 → ℝ} (ha : ∀ ii, 0 < aa ii) (g : E3 → ℝ) :
    ∫ xx in ellipsoid aa, g xx =
      (aa 0 * aa 1 * aa 2) * ∫ yy in Metric.ball (0 : E3) 1, g (scaleLM aa yy) := by
  rw [← scaleLM_image_ball ha,
    setIntegral_image_lm (scaleLM aa) (scaleLM_injective fun i => (ha i).ne') measurableSet_ball,
    det_scaleLM, abs_of_pos (mul_pos (mul_pos (ha 0) (ha 1)) (ha 2))]

private def signVec (ii : Fin 3) : Fin 3 → ℝ := fun k => if k = ii then -1 else 1

private lemma scaleLM_signVec_involutive (ii : Fin 3) (y : E3) :
    scaleLM (signVec ii) (scaleLM (signVec ii) y) = y := by
  ext k
  by_cases hk : k = ii <;> simp [scaleLM_apply, signVec, hk]

private lemma scaleLM_signVec_injective (ii : Fin 3) :
    Function.Injective (scaleLM (signVec ii)) :=
  Function.Involutive.injective (scaleLM_signVec_involutive ii)

private lemma norm_scaleLM_signVec (ii : Fin 3) (y : E3) :
    ‖scaleLM (signVec ii) y‖ = ‖y‖ := by
  have hsq : ‖scaleLM (signVec ii) y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_E3, norm_sq_E3]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = ii <;> simp [scaleLM_apply, signVec, hk]
  nlinarith [norm_nonneg (scaleLM (signVec ii) y), norm_nonneg y]

private lemma scaleLM_signVec_image_ball (ii : Fin 3) :
    scaleLM (signVec ii) '' Metric.ball (0 : E3) 1 = Metric.ball (0 : E3) 1 := by
  ext x
  simp only [mem_image, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [norm_scaleLM_signVec]
  · intro hx
    refine ⟨scaleLM (signVec ii) x, ?_, scaleLM_signVec_involutive ii x⟩
    rwa [norm_scaleLM_signVec]

private lemma abs_det_scaleLM_signVec (ii : Fin 3) :
    |LinearMap.det (scaleLM (signVec ii))| = 1 := by
  rw [det_scaleLM]
  fin_cases ii <;> simp [signVec]

private lemma integral_ball_mul_zero {ii jj : Fin 3} (hij : ii ≠ jj) :
    ∫ yy in Metric.ball (0 : E3) 1, yy ii * yy jj = 0 := by
  have h := setIntegral_image_lm (scaleLM (signVec ii)) (scaleLM_signVec_injective ii)
    (s := Metric.ball (0 : E3) 1) measurableSet_ball (fun yy : E3 => yy ii * yy jj)
  rw [scaleLM_signVec_image_ball ii, abs_det_scaleLM_signVec ii, one_mul] at h
  have hneg : (fun yy : E3 =>
      scaleLM (signVec ii) yy ii * scaleLM (signVec ii) yy jj) =
      fun yy => -(yy ii * yy jj) := by
    ext yy
    change (signVec ii ii * yy ii) * (signVec ii jj * yy jj) = -(yy ii * yy jj)
    simp [signVec, hij.symm]
  rw [hneg, integral_neg] at h
  linarith

private def swapLM (ii jj : Fin 3) : E3 →ₗ[ℝ] E3 where
  toFun y := WithLp.toLp 2 (fun k => y (Equiv.swap ii jj k))
  map_add' x y := by ext k; rfl
  map_smul' c x := by ext k; rfl

private lemma swapLM_apply (ii jj : Fin 3) (y : E3) (k : Fin 3) :
    swapLM ii jj y k = y (Equiv.swap ii jj k) := rfl

private lemma swapLM_involutive (ii jj : Fin 3) (y : E3) :
    swapLM ii jj (swapLM ii jj y) = y := by
  ext k
  simp [swapLM_apply]

private lemma swapLM_injective (ii jj : Fin 3) :
    Function.Injective (swapLM ii jj) :=
  Function.Involutive.injective (swapLM_involutive ii jj)

private lemma norm_swapLM (ii jj : Fin 3) (y : E3) :
    ‖swapLM ii jj y‖ = ‖y‖ := by
  have hsq : ‖swapLM ii jj y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_E3, norm_sq_E3]
    exact Equiv.sum_comp (Equiv.swap ii jj) (fun k : Fin 3 => y k ^ 2)
  nlinarith [norm_nonneg (swapLM ii jj y), norm_nonneg y]

private lemma swapLM_image_ball (ii jj : Fin 3) :
    swapLM ii jj '' Metric.ball (0 : E3) 1 = Metric.ball (0 : E3) 1 := by
  ext x
  simp only [mem_image, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [norm_swapLM]
  · intro hx
    refine ⟨swapLM ii jj x, ?_, swapLM_involutive ii jj x⟩
    rwa [norm_swapLM]

private lemma abs_det_swapLM (ii jj : Fin 3) :
    |LinearMap.det (swapLM ii jj)| = 1 := by
  rw [det_toMatrix_basisFun, Matrix.det_fin_three]
  fin_cases ii <;> fin_cases jj <;>
    simp [swapLM_apply, basisVec_apply, Equiv.swap_apply_def]

private lemma integral_ball_sq_eq (ii jj : Fin 3) :
    ∫ yy in Metric.ball (0 : E3) 1, yy ii ^ 2 =
      ∫ yy in Metric.ball (0 : E3) 1, yy jj ^ 2 := by
  have h := setIntegral_image_lm (swapLM ii jj) (swapLM_injective ii jj)
    (s := Metric.ball (0 : E3) 1) measurableSet_ball (fun yy : E3 => yy ii ^ 2)
  rw [swapLM_image_ball ii jj, abs_det_swapLM ii jj, one_mul] at h
  simpa [swapLM_apply] using h

private def rotPlaneLM (ii jj : Fin 3) (t : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun y := WithLp.toLp 2 (fun k =>
    if k = ii then Real.cos t * y ii - Real.sin t * y jj
    else if k = jj then Real.sin t * y ii + Real.cos t * y jj
    else y k)
  map_add' x y := by
    ext k
    simp only [PiLp.add_apply, WithLp.ofLp_toLp]
    split_ifs <;> ring
  map_smul' c x := by
    ext k
    simp only [PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma rotPlaneLM_apply (ii jj : Fin 3) (t : ℝ) (y : E3) (k : Fin 3) :
    rotPlaneLM ii jj t y k =
      if k = ii then Real.cos t * y ii - Real.sin t * y jj
      else if k = jj then Real.sin t * y ii + Real.cos t * y jj
      else y k := rfl

private def rotGen (ii jj : Fin 3) (y : E3) : E3 :=
  y ii • basisVec jj - y jj • basisVec ii

private lemma rot_sq_add_sq (t a b : ℝ) :
    (Real.cos t * a - Real.sin t * b) ^ 2 + (Real.sin t * a + Real.cos t * b) ^ 2 =
      a ^ 2 + b ^ 2 := by
  linear_combination (a ^ 2 + b ^ 2) * Real.cos_sq_add_sin_sq t

private lemma norm_rotPlaneLM {ii jj : Fin 3} (hij : ii ≠ jj) (t : ℝ) (y : E3) :
    ‖rotPlaneLM ii jj t y‖ = ‖y‖ := by
  have hsq : ‖rotPlaneLM ii jj t y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_E3, norm_sq_E3]
    have hsplit : ∀ f : Fin 3 → ℝ,
        ∑ k : Fin 3, f k = f ii + f jj + ∑ k ∈ (Finset.univ.erase ii).erase jj, f k := by
      intro f
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ ii),
        ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ jj⟩)]
      ring
    rw [hsplit (fun k => rotPlaneLM ii jj t y k ^ 2), hsplit (fun k => y k ^ 2)]
    have hrest : ∑ k ∈ (Finset.univ.erase ii).erase jj, rotPlaneLM ii jj t y k ^ 2 =
        ∑ k ∈ (Finset.univ.erase ii).erase jj, y k ^ 2 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≠ jj := (Finset.mem_erase.mp hk).1
      have hki : k ≠ ii := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [rotPlaneLM_apply, hki, hkj]
    rw [hrest]
    simp only [rotPlaneLM_apply, eq_self_iff_true, ↓reduceIte, hij.symm]
    linarith [rot_sq_add_sq t (y ii) (y jj)]
  nlinarith [norm_nonneg (rotPlaneLM ii jj t y), norm_nonneg y]

private lemma rotPlaneLM_neg_cancel {ii jj : Fin 3} (hij : ii ≠ jj) (t : ℝ) (y : E3) :
    rotPlaneLM ii jj (-t) (rotPlaneLM ii jj t y) = y := by
  ext k
  by_cases hk1 : k = ii
  · subst hk1
    simp only [rotPlaneLM_apply, ↓reduceIte, hij, hij.symm, Real.cos_neg, Real.sin_neg]
    linear_combination y k * Real.cos_sq_add_sin_sq t
  · by_cases hk2 : k = jj
    · subst hk2
      simp only [rotPlaneLM_apply, ↓reduceIte, hk1, hij, hij.symm, Real.cos_neg, Real.sin_neg]
      linear_combination y k * Real.cos_sq_add_sin_sq t
    · simp [rotPlaneLM_apply, hk1, hk2]

private lemma rotPlaneLM_injective {ii jj : Fin 3} (hij : ii ≠ jj) (t : ℝ) :
    Function.Injective (rotPlaneLM ii jj t) := by
  intro x y hxy
  have h := congrArg (rotPlaneLM ii jj (-t)) hxy
  simpa [rotPlaneLM_neg_cancel hij] using h

private lemma rotPlaneLM_image_ball {ii jj : Fin 3} (hij : ii ≠ jj) (t : ℝ) :
    rotPlaneLM ii jj t '' Metric.ball (0 : E3) 1 = Metric.ball (0 : E3) 1 := by
  ext x
  simp only [mem_image, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [norm_rotPlaneLM hij]
  · intro hx
    refine ⟨rotPlaneLM ii jj (-t) x, ?_, ?_⟩
    · rwa [norm_rotPlaneLM hij]
    · have h := rotPlaneLM_neg_cancel hij (-t) x
      simpa using h

private lemma rotPlaneLM_zero {ii jj : Fin 3} (hij : ii ≠ jj) (y : E3) :
    rotPlaneLM ii jj 0 y = y := by
  ext k
  by_cases hk1 : k = ii
  · subst hk1; simp [rotPlaneLM_apply]
  · by_cases hk2 : k = jj
    · subst hk2; simp [rotPlaneLM_apply, hk1]
    · simp [rotPlaneLM_apply, hk1, hk2]

private lemma rotPlaneLM_two_pi {ii jj : Fin 3} (hij : ii ≠ jj) (y : E3) :
    rotPlaneLM ii jj (2 * Real.pi) y = y := by
  ext k
  by_cases hk1 : k = ii
  · subst hk1; simp [rotPlaneLM_apply]
  · by_cases hk2 : k = jj
    · subst hk2; simp [rotPlaneLM_apply, hk1]
    · simp [rotPlaneLM_apply, hk1, hk2]

private lemma det_rotPlaneLM {ii jj : Fin 3} (hij : ii ≠ jj) (t : ℝ) :
    LinearMap.det (rotPlaneLM ii jj t) = 1 := by
  rw [det_toMatrix_basisFun, Matrix.det_fin_three]
  fin_cases ii <;> fin_cases jj
  all_goals first | exact (hij rfl).elim | (simp [rotPlaneLM_apply, basisVec_apply]; linear_combination Real.cos_sq_add_sin_sq t)

private lemma rotPlaneLM_eq_combo {ii jj : Fin 3} (hij : ii ≠ jj) (t : ℝ) (y : E3) :
    rotPlaneLM ii jj t y =
      (Real.cos t * y ii - Real.sin t * y jj) • basisVec ii +
      (Real.sin t * y ii + Real.cos t * y jj) • basisVec jj +
      (y - y ii • basisVec ii - y jj • basisVec jj) := by
  ext k
  by_cases hk1 : k = ii
  · subst hk1; simp [rotPlaneLM_apply, basisVec_apply, hij]
  · by_cases hk2 : k = jj
    · subst hk2; simp [rotPlaneLM_apply, basisVec_apply, hk1]
    · simp [rotPlaneLM_apply, basisVec_apply, hk1, hk2]

private lemma hasDerivAt_rotPlaneLM {ii jj : Fin 3} (hij : ii ≠ jj) (y : E3) (t : ℝ) :
    HasDerivAt (fun s => rotPlaneLM ii jj s y) (rotGen ii jj (rotPlaneLM ii jj t y)) t := by
  have heq : (fun s => rotPlaneLM ii jj s y) = fun s =>
      (Real.cos s * y ii - Real.sin s * y jj) • basisVec ii +
      (Real.sin s * y ii + Real.cos s * y jj) • basisVec jj +
      (y - y ii • basisVec ii - y jj • basisVec jj) :=
    funext fun s => rotPlaneLM_eq_combo hij s y
  rw [heq]
  have h1 : HasDerivAt (fun s => Real.cos s * y ii - Real.sin s * y jj)
      (-Real.sin t * y ii - Real.cos t * y jj) t :=
    ((Real.hasDerivAt_cos t).mul_const (y ii)).fun_sub ((Real.hasDerivAt_sin t).mul_const (y jj))
  have h2 : HasDerivAt (fun s => Real.sin s * y ii + Real.cos s * y jj)
      (Real.cos t * y ii + -Real.sin t * y jj) t :=
    ((Real.hasDerivAt_sin t).mul_const (y ii)).fun_add ((Real.hasDerivAt_cos t).mul_const (y jj))
  have h3 := ((h1.smul_const (basisVec ii)).fun_add (h2.smul_const (basisVec jj))).fun_add
    (hasDerivAt_const t (y - y ii • basisVec ii - y jj • basisVec jj))
  refine h3.congr_deriv ?_
  ext k
  by_cases hk1 : k = ii
  · subst hk1
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      rotGen, rotPlaneLM_apply, basisVec_apply, ↓reduceIte, hij, hij.symm]
    ring
  · by_cases hk2 : k = jj
    · subst hk2
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        rotGen, rotPlaneLM_apply, basisVec_apply, ↓reduceIte, hk1, hij, hij.symm]
      ring
    · simp [rotGen, basisVec_apply, hk1, hk2]

private lemma integral_ball_rotGen_eq_zero {ii jj : Fin 3} (hij : ii ≠ jj)
    {ps : E3 → ℝ} (hps : ContDiff ℝ 1 ps) :
    ∫ yy in Metric.ball (0 : E3) 1, fderiv ℝ ps yy (rotGen ii jj yy) = 0 := by
  let F : ℝ → E3 → ℝ := fun t y =>
    fderiv ℝ ps (rotPlaneLM ii jj t y) (rotGen ii jj (rotPlaneLM ii jj t y))
  have hrot_cont : Continuous (fun p : ℝ × E3 => rotPlaneLM ii jj p.1 p.2) := by
    have heq : (fun p : ℝ × E3 => rotPlaneLM ii jj p.1 p.2) = fun p =>
        (Real.cos p.1 * p.2 ii - Real.sin p.1 * p.2 jj) • basisVec ii +
        (Real.sin p.1 * p.2 ii + Real.cos p.1 * p.2 jj) • basisVec jj +
        (p.2 - p.2 ii • basisVec ii - p.2 jj • basisVec jj) :=
      funext fun p => rotPlaneLM_eq_combo hij p.1 p.2
    rw [heq]
    have hci : Continuous (fun p : ℝ × E3 => p.2 ii) := (continuous_coord ii).comp continuous_snd
    have hcj : Continuous (fun p : ℝ × E3 => p.2 jj) := (continuous_coord jj).comp continuous_snd
    have hcos : Continuous (fun p : ℝ × E3 => Real.cos p.1) := Real.continuous_cos.comp continuous_fst
    have hsin : Continuous (fun p : ℝ × E3 => Real.sin p.1) := Real.continuous_sin.comp continuous_fst
    exact ((((hcos.mul hci).sub (hsin.mul hcj)).smul continuous_const).add
      (((hsin.mul hci).add (hcos.mul hcj)).smul continuous_const)).add
      ((continuous_snd.sub (hci.smul continuous_const)).sub (hcj.smul continuous_const))
  have hgen_cont : Continuous (rotGen ii jj) :=
    ((continuous_coord ii).smul continuous_const).sub ((continuous_coord jj).smul continuous_const)
  have hfd_cont : Continuous (fderiv ℝ ps) := (contDiff_one_iff_fderiv.mp hps).2
  have hF_cont : Continuous (Function.uncurry F) :=
    (hfd_cont.comp hrot_cont).clm_apply (hgen_cont.comp hrot_cont)
  let μ₁ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))
  let μ₂ : Measure E3 := volume.restrict (Metric.ball (0 : E3) 1)
  haveI : IsFiniteMeasure μ₁ := ⟨by
    dsimp only [μ₁]
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono Ioo_subset_Icc_self) isCompact_Icc.measure_lt_top⟩
  haveI : IsFiniteMeasure μ₂ := ⟨by
    dsimp only [μ₂]
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : E3) 1).measure_lt_top⟩
  have hae1 : μ₁ (Ioo (0 : ℝ) (2 * Real.pi))ᶜ = 0 := by
    dsimp only [μ₁]
    rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  have hae2 : μ₂ (Metric.ball (0 : E3) 1)ᶜ = 0 := by
    dsimp only [μ₂]
    rw [Measure.restrict_apply measurableSet_ball.compl, compl_inter_self, measure_empty]
  have hae : ∀ᵐ p ∂(μ₁.prod μ₂), p ∈ Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Metric.ball (0 : E3) 1 := by
    rw [ae_iff]
    refine measure_mono_null
      (t := (Ioo (0 : ℝ) (2 * Real.pi))ᶜ ×ˢ univ ∪ univ ×ˢ (Metric.ball (0 : E3) 1)ᶜ) ?_ ?_
    · rintro ⟨t, y⟩ h
      simp only [mem_setOf_eq, mem_prod, not_and_or] at h
      simpa [mem_union, mem_prod] using h
    · refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, hae1, zero_mul]
      · rw [Measure.prod_prod, hae2, mul_zero]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E3) 1)).exists_bound_of_continuousOn
    hF_cont.continuousOn
  have hF_int : Integrable (Function.uncurry F) (μ₁.prod μ₂) := by
    refine Integrable.of_bound hF_cont.aestronglyMeasurable C ?_
    filter_upwards [hae] with p hp
    exact hC p ⟨Ioo_subset_Icc_self hp.1, Metric.ball_subset_closedBall hp.2⟩
  have hrot_inv : ∀ t : ℝ,
      ∫ yy in Metric.ball (0 : E3) 1, F t yy =
        ∫ yy in Metric.ball (0 : E3) 1, fderiv ℝ ps yy (rotGen ii jj yy) := by
    intro t
    have h := setIntegral_image_lm (rotPlaneLM ii jj t) (rotPlaneLM_injective hij t)
      (s := Metric.ball (0 : E3) 1) measurableSet_ball
      (fun yy : E3 => fderiv ℝ ps yy (rotGen ii jj yy))
    rw [rotPlaneLM_image_ball hij t, det_rotPlaneLM hij t, abs_one, one_mul] at h
    exact h.symm
  have hftc : ∀ y : E3, ∫ t in Ioo (0 : ℝ) (2 * Real.pi), F t y = 0 := by
    intro y
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity)]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s => ps (rotPlaneLM ii jj s y)) (F t y) t := by
      intro t _
      exact ((hps.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
        (hasDerivAt_rotPlaneLM hij y t)
    have hint_t : IntervalIntegrable (fun t => F t y) volume 0 (2 * Real.pi) :=
      (hF_cont.comp (continuous_id.prodMk continuous_const : Continuous fun t : ℝ => (t, y))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_t,
      rotPlaneLM_two_pi hij, rotPlaneLM_zero hij, sub_self]
  have hmul : (2 * Real.pi) *
      ∫ yy in Metric.ball (0 : E3) 1, fderiv ℝ ps yy (rotGen ii jj yy) = 0 := by
    calc (2 * Real.pi) * ∫ yy in Metric.ball (0 : E3) 1, fderiv ℝ ps yy (rotGen ii jj yy)
        = ∫ _t in Ioo (0 : ℝ) (2 * Real.pi),
            ∫ yy in Metric.ball (0 : E3) 1, fderiv ℝ ps yy (rotGen ii jj yy) := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
              intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ = ∫ t in Ioo (0 : ℝ) (2 * Real.pi), ∫ yy in Metric.ball (0 : E3) 1, F t yy := by
            simp_rw [hrot_inv]
      _ = ∫ yy in Metric.ball (0 : E3) 1, ∫ t in Ioo (0 : ℝ) (2 * Real.pi), F t yy :=
            integral_integral_swap hF_int
      _ = ∫ _yy in Metric.ball (0 : E3) 1, (0 : ℝ) := by
            simp_rw [hftc]
      _ = 0 := integral_zero _ _
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hmul).resolve_left hpi

private def e3ToProd : E3 ≃ᵐ ℝ × (ℝ × ℝ) where
  toFun y := (y 2, (y 0, y 1))
  invFun q := WithLp.toLp 2 ![q.2.1, q.2.2, q.1]
  left_inv y := by
    ext i
    fin_cases i <;> rfl
  right_inv q := rfl
  measurable_toFun :=
    ((continuous_coord 2).measurable).prodMk
      (((continuous_coord 0).measurable).prodMk (continuous_coord 1).measurable)
  measurable_invFun := by
    have hcont : Continuous (fun q : ℝ × (ℝ × ℝ) => (WithLp.toLp 2 ![q.2.1, q.2.2, q.1] : E3)) := by
      have heq : (fun q : ℝ × (ℝ × ℝ) => (WithLp.toLp 2 ![q.2.1, q.2.2, q.1] : E3)) =
          fun q => q.2.1 • basisVec 0 + q.2.2 • basisVec 1 + q.1 • basisVec 2 := by
        funext q
        ext i
        fin_cases i <;> simp [basisVec_apply] <;> rfl
      rw [heq]
      exact (((continuous_fst.comp continuous_snd).smul continuous_const).add
        ((continuous_snd.comp continuous_snd).smul continuous_const)).add
        (continuous_fst.smul continuous_const)
    exact hcont.measurable

private lemma e3ToProd_apply (y : E3) : e3ToProd y = (y 2, (y 0, y 1)) := rfl

private lemma e3ToProd_mp :
    MeasurePreserving e3ToProd (volume : Measure E3) (volume : Measure (ℝ × (ℝ × ℝ))) := by
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    { toFun := fun f => (f 2, (f 0, f 1))
      invFun := fun q => ![q.2.1, q.2.2, q.1]
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl
      measurable_toFun :=
        (measurable_pi_apply (2 : Fin 3)).prodMk
          ((measurable_pi_apply (0 : Fin 3)).prodMk (measurable_pi_apply (1 : Fin 3)))
      measurable_invFun := by
        rw [measurable_pi_iff]
        intro i
        fin_cases i
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_snd
        · exact measurable_fst }
  have he2_symm : MeasurePreserving e2.symm
      (volume : Measure (ℝ × (ℝ × ℝ))) (volume : Measure (Fin 3 → ℝ)) := by
    refine ⟨e2.symm.measurable, ?_⟩
    have hrect : ∀ s : Fin 3 → Set ℝ, (∀ i, MeasurableSet (s i)) →
        Measure.map e2.symm (volume : Measure (ℝ × (ℝ × ℝ))) (Set.univ.pi s) =
          ∏ i : Fin 3, (volume : Measure ℝ) (s i) := by
      intro s hs
      rw [Measure.map_apply e2.symm.measurable (MeasurableSet.univ_pi hs)]
      have hpre : e2.symm ⁻¹' Set.univ.pi s = s 2 ×ˢ (s 0 ×ˢ s 1) := by
        ext ⟨z, x, y⟩
        simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
        constructor
        · intro h
          exact ⟨h 2, h 0, h 1⟩
        · rintro ⟨h2, h0, h1⟩ i
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
      rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
        Fin.prod_univ_three]
      ac_rfl
    first | exact Measure.pi_eq hrect | exact (Measure.pi_eq hrect).symm
  have he2 : MeasurePreserving e2
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure (ℝ × (ℝ × ℝ))) := by
    refine ⟨e2.measurable, ?_⟩
    have hid : (e2 : (Fin 3 → ℝ) → ℝ × (ℝ × ℝ)) ∘ e2.symm = id :=
      funext fun q => e2.apply_symm_apply q
    rw [← he2_symm.map_eq, Measure.map_map e2.measurable e2.symm.measurable, hid, Measure.map_id]
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
      (volume : Measure E3) (volume : Measure (Fin 3 → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hmp : MeasurePreserving
      ((e2 : (Fin 3 → ℝ) → ℝ × (ℝ × ℝ)) ∘ (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm)
      (volume : Measure E3) (volume : Measure (ℝ × (ℝ × ℝ))) :=
    he2.comp h1
  have hfun : (e2 : (Fin 3 → ℝ) → ℝ × (ℝ × ℝ)) ∘ (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm =
      (e3ToProd : E3 → ℝ × (ℝ × ℝ)) := by
    funext y
    rfl
  rwa [hfun] at hmp

private lemma integral_disk_pow {R : ℝ} (hR : 0 < R) (jj : ℕ) :
    ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R}, (p.1 ^ 2 + p.2 ^ 2) ^ jj =
      Real.pi * R ^ (jj + 1) / (jj + 1) := by
  let D : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < R}
  have hD : MeasurableSet D := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  rw [← integral_indicator hD, ← integral_comp_polarCoord_symm]
  have htarget : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]
    exact measurableSet_Ioi.prod measurableSet_Ioo
  have hcongr : EqOn
      (fun p : ℝ × ℝ => p.1 • D.indicator (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2) ^ jj) (polarCoord.symm p))
      ((Ioo 0 (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun p : ℝ × ℝ => p.1 ^ (2 * jj + 1)))
      polarCoord.target := by
    intro p hp
    rw [polarCoord_target] at hp
    have hrad : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      rw [polarCoord_symm_apply]
      dsimp only
      linear_combination p.1 ^ 2 * Real.cos_sq_add_sin_sq p.2
    have hp1 : 0 < p.1 := hp.1
    have hlt : p.1 ^ 2 < R ↔ p.1 < Real.sqrt R := by
      constructor
      · intro h; exact Real.lt_sqrt_of_sq_lt h
      · intro h; nlinarith [Real.sq_sqrt hR.le, hp1]
    by_cases h1 : p.1 < Real.sqrt R
    · have hmem1 : polarCoord.symm p ∈ D := by
        simp only [D, mem_setOf_eq, hrad]
        exact hlt.mpr h1
      have hmem2 : p ∈ Ioo 0 (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, h1⟩, hp.2⟩
      simp only [Set.indicator_apply, hmem1, hmem2, ↓reduceIte, hrad, smul_eq_mul]
      rw [← pow_mul, ← pow_succ']
    · have hmem1 : polarCoord.symm p ∉ D := by
        simp only [D, mem_setOf_eq, hrad, hlt]
        exact h1
      have hmem2 : p ∉ Ioo 0 (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi := fun h => h1 h.1.2
      simp only [Set.indicator_apply, hmem1, hmem2, ↓reduceIte, smul_zero]
  rw [setIntegral_congr_fun htarget hcongr,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hinter : polarCoord.target ∩ (Ioo 0 (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi) =
      Ioo 0 (Real.sqrt R) ×ˢ Ioo (-Real.pi) Real.pi := by
    rw [polarCoord_target, Set.prod_inter_prod, inter_eq_right.mpr Ioo_subset_Ioi_self, inter_self]
  rw [hinter]
  have hmul : (fun p : ℝ × ℝ => p.1 ^ (2 * jj + 1)) = fun p => p.1 ^ (2 * jj + 1) * (1 : ℝ) := by
    ext p; ring
  rw [hmul, Measure.volume_eq_prod,
    setIntegral_prod_mul (f := fun r : ℝ => r ^ (2 * jj + 1)) (g := fun _ : ℝ => (1 : ℝ))]
  have htheta : ∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hrad_int : ∫ r in Ioo 0 (Real.sqrt R), r ^ (2 * jj + 1) =
      R ^ (jj + 1) / (2 * (jj : ℝ) + 2) := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (Real.sqrt_nonneg R),
      integral_pow]
    have hsqrt : Real.sqrt R ^ (2 * jj + 1 + 1) = R ^ (jj + 1) := by
      rw [show 2 * jj + 1 + 1 = 2 * (jj + 1) by omega, pow_mul, Real.sq_sqrt hR.le]
    rw [hsqrt, zero_pow (by omega), sub_zero]
    push_cast
    ring
  rw [htheta, hrad_int]
  have hne : ((jj : ℝ) + 1) ≠ 0 := by positivity
  have hne2 : (2 * (jj : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hne, hne2] <;> ring

private lemma intervalIntegral_pow_mul_one_sub_sq_pow (jj kk : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ (2 * kk) * (1 - t ^ 2) ^ jj =
      Real.Gamma (jj + 1) * Real.Gamma (kk + 1 / 2) / (2 * Real.Gamma (jj + kk + 3 / 2)) := by
  induction jj with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_add]
    rw [integral_pow, one_pow, zero_pow (by omega), sub_zero, Real.Gamma_one, one_mul]
    have harg : (kk : ℝ) + 3 / 2 = ((kk : ℝ) + 1 / 2) + 1 := by ring
    have hpos : 0 < (kk : ℝ) + 1 / 2 := by positivity
    rw [harg, Real.Gamma_add_one hpos.ne']
    have hGne : Real.Gamma ((kk : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
    push_cast
    field_simp [hGne] <;> ring
  | succ jj ih =>
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => s ^ (2 * kk + 1) * (1 - s ^ 2) ^ (jj + 1))
          ((2 * (jj : ℝ) + 2 * (kk : ℝ) + 3) * (t ^ (2 * kk) * (1 - t ^ 2) ^ (jj + 1)) -
            2 * ((jj : ℝ) + 1) * (t ^ (2 * kk) * (1 - t ^ 2) ^ jj)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => s ^ (2 * kk + 1))
          (((2 * kk + 1 : ℕ) : ℝ) * t ^ (2 * kk)) t := by
        simpa using hasDerivAt_pow (2 * kk + 1) t
      have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (0 - ((2 : ℕ) : ℝ) * t ^ 1) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
      have h3 : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ (jj + 1))
          (((jj + 1 : ℕ) : ℝ) * (1 - t ^ 2) ^ jj * (0 - ((2 : ℕ) : ℝ) * t ^ 1)) t := by
        simpa [Function.comp_def] using (hasDerivAt_pow (jj + 1) (1 - t ^ 2)).comp t h2
      exact (h1.fun_mul h3).congr_deriv (by push_cast; ring)
    have hcont1 : Continuous
        (fun t : ℝ => (2 * (jj : ℝ) + 2 * (kk : ℝ) + 3) * (t ^ (2 * kk) * (1 - t ^ 2) ^ (jj + 1))) := by
      fun_prop
    have hcont2 : Continuous
        (fun t : ℝ => 2 * ((jj : ℝ) + 1) * (t ^ (2 * kk) * (1 - t ^ 2) ^ jj)) := by
      fun_prop
    have hcont_diff : Continuous
        (fun t : ℝ =>
          (2 * (jj : ℝ) + 2 * (kk : ℝ) + 3) * (t ^ (2 * kk) * (1 - t ^ 2) ^ (jj + 1)) -
            2 * ((jj : ℝ) + 1) * (t ^ (2 * kk) * (1 - t ^ 2) ^ jj)) := by
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_diff.intervalIntegrable 0 1)
    simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero jj), mul_zero,
      zero_pow (Nat.succ_ne_zero (2 * kk)), zero_mul, sub_zero] at hftc
    rw [intervalIntegral.integral_sub
        (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih] at hftc
    have hden1 : (2 * (jj : ℝ) + 2 * (kk : ℝ) + 3) ≠ 0 := by positivity
    have hstep : ∫ t in (0 : ℝ)..1, t ^ (2 * kk) * (1 - t ^ 2) ^ (jj + 1) =
        (2 * ((jj : ℝ) + 1) / (2 * (jj : ℝ) + 2 * (kk : ℝ) + 3)) *
          (Real.Gamma (jj + 1) * Real.Gamma (kk + 1 / 2) / (2 * Real.Gamma (jj + kk + 3 / 2))) := by
      apply mul_left_cancel₀ hden1
      rw [← mul_assoc, mul_div_cancel₀ _ hden1]
      linarith
    rw [hstep]
    push_cast
    have hG1 : Real.Gamma ((jj : ℝ) + 1 + 1) = ((jj : ℝ) + 1) * Real.Gamma ((jj : ℝ) + 1) :=
      Real.Gamma_add_one (by positivity)
    have harg2 : (jj : ℝ) + 1 + (kk : ℝ) + 3 / 2 = ((jj : ℝ) + (kk : ℝ) + 3 / 2) + 1 := by ring
    have hG2 : Real.Gamma ((jj : ℝ) + 1 + (kk : ℝ) + 3 / 2) =
        ((jj : ℝ) + (kk : ℝ) + 3 / 2) * Real.Gamma ((jj : ℝ) + (kk : ℝ) + 3 / 2) := by
      rw [harg2]
      exact Real.Gamma_add_one (by positivity)
    rw [hG1, hG2]
    have hGne : Real.Gamma ((jj : ℝ) + (kk : ℝ) + 3 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hden2 : ((jj : ℝ) + (kk : ℝ) + 3 / 2) ≠ 0 := by positivity
    field_simp [hGne, hden1, hden2] <;> ring

private lemma integral_Ioo_neg_one_one_pow (jj kk : ℕ) :
    ∫ t in Ioo (-1 : ℝ) 1, t ^ (2 * kk) * (1 - t ^ 2) ^ jj =
      Real.Gamma (jj + 1) * Real.Gamma (kk + 1 / 2) / Real.Gamma (jj + kk + 3 / 2) := by
  let f : ℝ → ℝ := fun t => t ^ (2 * kk) * (1 - t ^ 2) ^ jj
  have hf_cont : Continuous f :=
    (continuous_id.pow (2 * kk)).mul ((continuous_const.sub (continuous_id.pow 2)).pow jj)
  change ∫ t in Ioo (-1 : ℝ) 1, f t = _
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-1) 0) (hf_cont.intervalIntegrable 0 1)]
  have heven : ∫ t in (-1 : ℝ)..0, f t = ∫ t in (0 : ℝ)..1, f t := by
    have hneg : ∀ t : ℝ, f (-t) = f t := by
      intro t
      simp only [f, pow_mul, neg_sq]
    have hcomp := intervalIntegral.integral_comp_neg f (a := (-1 : ℝ)) (b := 0)
    simp only [hneg, neg_zero, neg_neg] at hcomp
    exact hcomp
  have hGne : Real.Gamma ((jj : ℝ) + (kk : ℝ) + 3 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [heven, ← two_mul]
  dsimp only [f]
  rw [intervalIntegral_pow_mul_one_sub_sq_pow]
  field_simp [hGne] <;> ring

private lemma integral_ball_spheroid_moments (jj kk : ℕ) :
    ∫ yy in Metric.ball (0 : E3) 1, (yy 0 ^ 2 + yy 1 ^ 2) ^ jj * yy 2 ^ (2 * kk) =
      Real.pi * (Real.Gamma (jj + 1) * Real.Gamma (kk + 1 / 2) / Real.Gamma (jj + kk + 5 / 2)) := by
  let s : Set (ℝ × (ℝ × ℝ)) := {q | q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2) < 1}
  let g : ℝ × (ℝ × ℝ) → ℝ := fun q => (q.2.1 ^ 2 + q.2.2 ^ 2) ^ jj * q.1 ^ (2 * kk)
  have hs : MeasurableSet s :=
    (isOpen_lt ((continuous_fst.pow 2).add
      (((continuous_fst.comp continuous_snd).pow 2).add
        ((continuous_snd.comp continuous_snd).pow 2))) continuous_const).measurableSet
  have hpre : e3ToProd ⁻¹' s = Metric.ball (0 : E3) 1 := by
    ext y
    simp only [mem_preimage, mem_setOf_eq, Metric.mem_ball, dist_zero_right, s, e3ToProd_apply]
    have hnorm : ‖y‖ < 1 ↔ ‖y‖ ^ 2 < 1 := by
      constructor <;> intro h <;> nlinarith [norm_nonneg y]
    rw [hnorm, norm_sq_E3, Fin.sum_univ_three]
    constructor <;> intro h <;> linarith
  have htrans : ∫ yy in Metric.ball (0 : E3) 1, (yy 0 ^ 2 + yy 1 ^ 2) ^ jj * yy 2 ^ (2 * kk) =
      ∫ q in s, g q := by
    rw [← hpre]
    exact e3ToProd_mp.setIntegral_preimage_emb e3ToProd.measurableEmbedding g s
  rw [htrans, ← integral_indicator hs]
  have hsub : s ⊆ Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    rintro ⟨z, x, y⟩ h
    simp only [s, mem_setOf_eq] at h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have hg_cont : Continuous g :=
    ((((continuous_fst.comp continuous_snd).pow 2).add
      ((continuous_snd.comp continuous_snd).pow 2)).pow jj).mul (continuous_fst.pow (2 * kk))
  have hint : Integrable (s.indicator g) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hs]
    exact (hg_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set hsub
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  have hinner : ∀ t : ℝ, (∫ p : ℝ × ℝ, s.indicator g (t, p)) =
      (Ioo (-1 : ℝ) 1).indicator
        (fun t => Real.pi / ((jj : ℝ) + 1) * (t ^ (2 * kk) * (1 - t ^ 2) ^ (jj + 1))) t := by
    intro t
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · have hR : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have heq : (fun p : ℝ × ℝ => s.indicator g (t, p)) =
          {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1 - t ^ 2}.indicator
            (fun p => (p.1 ^ 2 + p.2 ^ 2) ^ jj * t ^ (2 * kk)) := by
        ext p
        by_cases hp : p.1 ^ 2 + p.2 ^ 2 < 1 - t ^ 2
        · have hmem : (t, p) ∈ s := by simp only [s, mem_setOf_eq]; linarith
          simp only [Set.indicator_apply, mem_setOf_eq, hmem, hp, ↓reduceIte, g]
        · have hmem : (t, p) ∉ s := by simp only [s, mem_setOf_eq]; linarith
          simp only [Set.indicator_apply, mem_setOf_eq, hmem, hp, ↓reduceIte]
      rw [heq, integral_indicator (isOpen_lt (by fun_prop) continuous_const).measurableSet,
        integral_mul_const, integral_disk_pow hR jj]
      simp only [Set.indicator_apply, ht, ↓reduceIte]
      ring
    · have hzero : ∀ p : ℝ × ℝ, s.indicator g (t, p) = 0 := by
        intro p
        have hmem : (t, p) ∉ s := by
          simp only [s, mem_setOf_eq, not_lt]
          simp only [mem_Ioo, not_and_or, not_lt] at ht
          rcases ht with h1 | h2 <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
        simp only [Set.indicator_apply, hmem, ↓reduceIte]
      simp only [hzero, integral_zero, Set.indicator_apply, ht, ↓reduceIte]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo, integral_const_mul,
    integral_Ioo_neg_one_one_pow (jj + 1) kk]
  push_cast
  have hG1 : Real.Gamma ((jj : ℝ) + 1 + 1) = ((jj : ℝ) + 1) * Real.Gamma ((jj : ℝ) + 1) :=
    Real.Gamma_add_one (by positivity)
  have harg2 : (jj : ℝ) + 1 + (kk : ℝ) + 3 / 2 = (jj : ℝ) + (kk : ℝ) + 5 / 2 := by ring
  rw [hG1, harg2]
  have hne : ((jj : ℝ) + 1) ≠ 0 := by positivity
  have hGne : Real.Gamma ((jj : ℝ) + (kk : ℝ) + 5 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hne, hGne] <;> ring

private lemma integral_ball_sq (ii : Fin 3) :
    ∫ yy in Metric.ball (0 : E3) 1, yy ii ^ 2 = 4 * Real.pi / 15 := by
  rw [integral_ball_sq_eq ii 2]
  have h := integral_ball_spheroid_moments 0 1
  simp only [pow_zero, one_mul, mul_one, Nat.cast_zero, zero_add, Nat.cast_one] at h
  rw [h, Real.Gamma_one, one_mul]
  have h1 : (1 : ℝ) + 5 / 2 = (5 / 2 : ℝ) + 1 := by norm_num
  have h2 : (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 := by norm_num
  have h3 : (1 : ℝ) + 1 / 2 = (3 / 2 : ℝ) := by norm_num
  rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num), h3]
  have hpos : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hpos] <;> ring

/-- Second moments of an ellipsoid. -/
theorem integral_ellipsoid_sq {aa : Fin 3 → ℝ} (ha : ∀ ii, 0 < aa ii) (ii : Fin 3) :
    ∫ xx in ellipsoid aa, xx ii ^ 2 = 4 * Real.pi / 15 * (aa 0 * aa 1 * aa 2) * aa ii ^ 2 := by
  rw [integral_ellipsoid_eq ha]
  simp_rw [scaleLM_apply, mul_pow]
  rw [integral_const_mul, integral_ball_sq ii]
  ring

/-- Mixed second moments of an ellipsoid vanish. -/
theorem integral_ellipsoid_mul {aa : Fin 3 → ℝ} (ha : ∀ ii, 0 < aa ii) {ii jj : Fin 3}
    (hij : ii ≠ jj) : ∫ xx in ellipsoid aa, xx ii * xx jj = 0 := by
  rw [integral_ellipsoid_eq ha]
  have hpull : (fun yy : E3 => scaleLM aa yy ii * scaleLM aa yy jj) =
      fun yy => (aa ii * aa jj) * (yy ii * yy jj) := by
    ext yy
    simp only [scaleLM_apply]
    ring
  rw [hpull, integral_const_mul, integral_ball_mul_zero hij, mul_zero, mul_zero]

/-- The projected dipole field is weakly divergence free and tangential to the ellipsoid. -/
theorem integral_dipoleField_gradient {aa : Fin 3 → ℝ} (ha : ∀ ii, 0 < aa ii) {ii jj : Fin 3}
    (hij : ii ≠ jj) {ph : E3 → ℝ} (hph : ContDiff ℝ 1 ph) :
    ∫ xx in ellipsoid aa, ⟪dipoleField aa ii jj xx, ∇ ph xx⟫ = 0 := by
  rw [integral_ellipsoid_eq ha]
  let L : E3 →L[ℝ] E3 := (scaleLM aa).toContinuousLinearMap
  have hL : ∀ yy, L yy = scaleLM aa yy := fun yy =>
    congrFun (LinearMap.coe_toContinuousLinearMap' (scaleLM aa)) yy
  let ps : E3 → ℝ := fun yy => ph (L yy)
  have hps : ContDiff ℝ 1 ps := hph.comp L.contDiff
  let c : ℝ := 2 * aa ii * aa jj / (aa ii ^ 2 + aa jj ^ 2)
  have hintegrand :
      (fun yy : E3 => ⟪dipoleField aa ii jj (scaleLM aa yy), ∇ ph (scaleLM aa yy)⟫) =
        fun yy => c * fderiv ℝ ps yy (rotGen ii jj yy) := by
    ext yy
    have hdip : dipoleField aa ii jj (scaleLM aa yy) = c • scaleLM aa (rotGen ii jj yy) := by
      ext k
      by_cases hk1 : k = ii
      · subst hk1
        simp only [dipoleField, scaleLM_apply, rotGen, basisVec_apply, c,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, eq_self_iff_true, ↓reduceIte, hij]
        ring
      · by_cases hk2 : k = jj
        · subst hk2
          simp only [dipoleField, scaleLM_apply, rotGen, basisVec_apply, c,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, eq_self_iff_true, ↓reduceIte, hk1]
          ring
        · simp [dipoleField, scaleLM_apply, rotGen, basisVec_apply, hk1, hk2]
    rw [hdip, real_inner_smul_left]
    congr 1
    rw [← hL yy]
    have hgrad : HasGradientAt ph (∇ ph (L yy)) (L yy) :=
      (hph.differentiable one_ne_zero (L yy)).hasGradientAt
    have hfd : HasFDerivAt ph
        (InnerProductSpace.toDual ℝ E3 (∇ ph (L yy))) (L yy) :=
      hasGradientAt_iff_hasFDerivAt.mp hgrad
    have hcomp : HasFDerivAt ps
        ((InnerProductSpace.toDual ℝ E3 (∇ ph (L yy))).comp L) yy :=
      hfd.comp yy L.hasFDerivAt
    rw [hcomp.fderiv]
    change ⟪scaleLM aa (rotGen ii jj yy), ∇ ph (L yy)⟫ =
      InnerProductSpace.toDual ℝ E3 (∇ ph (L yy)) (L (rotGen ii jj yy))
    rw [hL (rotGen ii jj yy), InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [hintegrand, integral_const_mul, integral_ball_rotGen_eq_zero hij hps, mul_zero, mul_zero]

/-- Even moments of an ellipsoid of revolution that occur in the oblate zonal couplings. -/
theorem integral_spheroid_moments {ae cp : ℝ} (ha : 0 < ae) (hc : 0 < cp) (jj kk : ℕ) :
    ∫ xx in ellipsoid ![ae, ae, cp], (xx 0 ^ 2 + xx 1 ^ 2) ^ jj * xx 2 ^ (2 * kk)
      = Real.pi * ae ^ (2 * jj + 2) * cp ^ (2 * kk + 1)
        * (Real.Gamma (jj + 1) * Real.Gamma (kk + 1 / 2) / Real.Gamma (jj + kk + 5 / 2)) := by
  let aa : Fin 3 → ℝ := ![ae, ae, cp]
  have haa : ∀ ii, 0 < aa ii := fun ii => by fin_cases ii <;> assumption
  have h0 : aa 0 = ae := rfl
  have h1 : aa 1 = ae := rfl
  have h2 : aa 2 = cp := rfl
  rw [show ellipsoid ![ae, ae, cp] = ellipsoid aa from rfl, integral_ellipsoid_eq haa]
  have hpull : (fun yy : E3 =>
      (scaleLM aa yy 0 ^ 2 + scaleLM aa yy 1 ^ 2) ^ jj * scaleLM aa yy 2 ^ (2 * kk)) =
      fun yy => (ae ^ (2 * jj) * cp ^ (2 * kk)) * ((yy 0 ^ 2 + yy 1 ^ 2) ^ jj * yy 2 ^ (2 * kk)) := by
    ext yy
    simp only [scaleLM_apply, h0, h1, h2]
    have hsq : (ae * yy 0) ^ 2 + (ae * yy 1) ^ 2 = ae ^ 2 * (yy 0 ^ 2 + yy 1 ^ 2) := by ring
    rw [hsq, mul_pow, mul_pow, ← pow_mul]
    ring
  rw [hpull, integral_const_mul, integral_ball_spheroid_moments jj kk, h0, h1, h2,
    pow_add ae (2 * jj) 2, pow_succ cp (2 * kk)]
  ring

end DynamoLaws
