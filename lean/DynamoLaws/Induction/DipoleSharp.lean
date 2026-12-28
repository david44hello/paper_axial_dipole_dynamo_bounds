-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.MultipoleFloor
public import DynamoLaws.Induction.FluxGradient
public import DynamoLaws.Gubbins.GaussConverse
public import DynamoLaws.Gubbins.Triaxial

/-!
# The floor for a pure dipole is the best constant
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal NNReal

/-! ### Vector algebra -/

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

private lemma integral_fderiv_zero {ww : E3 → ℝ} (hw : ContDiff ℝ 1 ww) (hs : HasCompactSupport ww)
    (vv : E3) : Integrable (fun xx => fderiv ℝ ww xx vv) ∧ ∫ xx, fderiv ℝ ww xx vv = 0 := by
  have h1 : Integrable (fun xx => fderiv ℝ ww xx vv) :=
    ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply (𝕜 := ℝ) vv)
  refine ⟨h1, ?_⟩
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3))
    (f := fun _ => (1 : ℝ)) (g := ww) (v := vv) (by simp) (by simpa using h1)
    (by simpa using hw.continuous.integrable_of_hasCompactSupport hs)
    (fun xx _ => differentiableAt_const _) (fun xx _ => hw.differentiable one_ne_zero xx)
  simpa using h2

private lemma integral_dive {VV : E3 → E3} (hV : ContDiff ℝ 1 VV) (hs : HasCompactSupport VV) :
    ∫ xx, dive VV xx = 0 := by
  have h1 : ∀ ii : Fin 3, ∀ vv, Integrable (fun xx => fderiv ℝ VV xx vv ii) ∧
      ∫ xx, fderiv ℝ VV xx vv ii = 0 := fun ii vv => by
    have h2 := integral_fderiv_zero (contDiff_euclidean.1 hV ii)
      (hs.comp_left (g := fun yy : E3 => yy ii) rfl) vv
    have h3 : ∀ xx, fderiv ℝ (fun yy => VV yy ii) xx vv = fderiv ℝ VV xx vv ii := fun xx => by
      rw [(hasFDerivAt_co (hV.differentiable one_ne_zero xx) ii).fderiv]; rfl
    simpa only [h3] using h2
  unfold dive
  rw [integral_add ((h1 0 _).1.fun_add (h1 1 _).1) (h1 2 _).1, integral_add (h1 0 _).1 (h1 1 _).1,
    (h1 0 _).2, (h1 1 _).2, (h1 2 _).2]
  simp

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


/-! ### The power `t^{-3/2}` -/

private def pw (tt : ℝ) : ℝ := tt ^ (-3 / 2 : ℝ)
private def pw1 (tt : ℝ) : ℝ := -(3 / 2) * tt ^ (-5 / 2 : ℝ)

private lemma hasDerivAt_pw {tt : ℝ} (ht : 0 < tt) : HasDerivAt pw (pw1 tt) tt := by
  have h1 := Real.hasDerivAt_rpow_const (x := tt) (p := (-3 / 2 : ℝ)) (Or.inl ht.ne')
  have h2 : pw1 tt = -3 / 2 * tt ^ (-3 / 2 - 1 : ℝ) := by
    rw [pw1, show (-3 / 2 - 1 : ℝ) = -5 / 2 by norm_num]; ring
  rw [h2]; exact h1

private lemma contDiffAt_pw {tt : ℝ} (ht : 0 < tt) {nn : WithTop ℕ∞} : ContDiffAt ℝ nn pw tt :=
  Real.contDiffAt_rpow_const_of_ne ht.ne'

private lemma pw_sq {rr : ℝ} (hr : 0 < rr) : pw (rr ^ 2) = (rr ^ 3)⁻¹ := by
  rw [pw, ← Real.rpow_natCast rr 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast rr 3, ← Real.rpow_neg hr.le]
  norm_num

private lemma pw1_sq {rr : ℝ} (hr : 0 < rr) : pw1 (rr ^ 2) = -(3 / 2) * (rr ^ 5)⁻¹ := by
  rw [pw1, ← Real.rpow_natCast rr 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast rr 5, ← Real.rpow_neg hr.le]
  norm_num

/-! ### The two quadratic forms -/

private def tq (xx : E3) : ℝ := xx 0 * xx 0 + xx 1 * xx 1 + xx 2 * xx 2
private def sq (xx : E3) : ℝ := xx 0 * xx 0 + xx 1 * xx 1

private lemma tq_eq (xx : E3) : tq xx = ‖xx‖ ^ 2 := by rw [norm_sq_E3, tq]; ring
private lemma sq_nonneg' (xx : E3) : 0 ≤ sq xx := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
private lemma sq_le_tq (xx : E3) : sq xx ≤ tq xx := le_add_of_nonneg_right (mul_self_nonneg _)

private lemma contDiff_co (ii : Fin 3) {nn : WithTop ℕ∞} : ContDiff ℝ nn fun xx : E3 => xx ii :=
  (coordCLM ii).contDiff

private lemma contDiff_tq {nn : WithTop ℕ∞} : ContDiff ℝ nn tq :=
  (((contDiff_co 0).mul (contDiff_co 0)).add ((contDiff_co 1).mul (contDiff_co 1))).add
    ((contDiff_co 2).mul (contDiff_co 2))
private lemma contDiff_sq {nn : WithTop ℕ∞} : ContDiff ℝ nn sq :=
  ((contDiff_co 0).mul (contDiff_co 0)).add ((contDiff_co 1).mul (contDiff_co 1))

private lemma exists_dtq (xx : E3) : ∃ dz : E3 →L[ℝ] ℝ, HasFDerivAt tq dz xx ∧
    ∀ vv, dz vv = 2 * (xx 0 * vv 0 + xx 1 * vv 1 + xx 2 * vv 2) := by
  have h := fun ii => hasFDerivAt_id_co xx ii
  refine ⟨_, ((((h 0).fun_mul (h 0)).fun_add ((h 1).fun_mul (h 1))).fun_add
    ((h 2).fun_mul (h 2))), fun vv => ?_⟩
  simp only [clm_add_apply, clm_smul_apply, coordCLM_apply]
  ring

private lemma exists_dsq (xx : E3) : ∃ dz : E3 →L[ℝ] ℝ, HasFDerivAt sq dz xx ∧
    ∀ vv, dz vv = 2 * (xx 0 * vv 0 + xx 1 * vv 1) := by
  have h := fun ii => hasFDerivAt_id_co xx ii
  refine ⟨_, (((h 0).fun_mul (h 0)).fun_add ((h 1).fun_mul (h 1))), fun vv => ?_⟩
  simp only [clm_add_apply, clm_smul_apply, coordCLM_apply]
  ring

private lemma tq_rotZ (tt : ℝ) (xx : E3) : tq (rotZ tt xx) = tq xx := by
  rw [tq_eq, tq_eq, norm_rotZ]
private lemma sq_rotZ (tt : ℝ) (xx : E3) : sq (rotZ tt xx) = sq xx := by
  have h1 : rotZ tt xx 0 = Real.cos tt * xx 0 - Real.sin tt * xx 1 := rfl
  have h2 : rotZ tt xx 1 = Real.sin tt * xx 0 + Real.cos tt * xx 1 := rfl
  rw [sq, sq, h1, h2]
  linear_combination (xx 0 ^ 2 + xx 1 ^ 2) * Real.sin_sq_add_cos_sq tt

/-! ### The field with the flux function `s² h` -/

private def dd (hh : E3 → ℝ) (ii : Fin 3) (xx : E3) : ℝ := fderiv ℝ hh xx (basisVec ii)

/-- The curl of `h e_z × x` for an axisymmetric `h`. -/
private def bf (hh : E3 → ℝ) (xx : E3) : E3 :=
  !₂[-(xx 0 * dd hh 2 xx), -(xx 1 * dd hh 2 xx), 2 * hh xx + xx 0 * dd hh 0 xx + xx 1 * dd hh 1 xx]

private lemma hasFDerivAt_dd {hh : E3 → ℝ} {xx : E3} (hC : ContDiffAt ℝ 2 hh xx) (ii : Fin 3) :
    HasFDerivAt (dd hh ii)
      ((ContinuousLinearMap.apply ℝ ℝ (basisVec ii)).comp (fderiv ℝ (fderiv ℝ hh) xx)) xx :=
  (ContinuousLinearMap.apply ℝ ℝ (basisVec ii)).hasFDerivAt.comp xx
    ((hC.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

private lemma snd_symm {hh : E3 → ℝ} {xx : E3} (hC : ContDiffAt ℝ 2 hh xx) (uu vv : E3) :
    fderiv ℝ (fderiv ℝ hh) xx uu vv = fderiv ℝ (fderiv ℝ hh) xx vv uu :=
  (hC.isSymmSndFDerivAt (by simp)) uu vv

private lemma contDiff_dd {hh : E3 → ℝ} (hC : ContDiff ℝ 2 hh) (ii : Fin 3) : ContDiff ℝ 1 (dd hh ii) :=
  (hC.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma contDiff_bf {hh : E3 → ℝ} (hC : ContDiff ℝ 2 hh) : ContDiff ℝ 1 (bf hh) := by
  have h := fun ii => contDiff_dd hC ii
  refine contDiff_euclidean.2 fun ii => ?_
  fin_cases ii
  · exact ((contDiff_co 0).mul (h 2)).neg
  · exact ((contDiff_co 1).mul (h 2)).neg
  · exact ((contDiff_const.mul (hC.of_le (by norm_num))).add ((contDiff_co 0).mul (h 0))).add
      ((contDiff_co 1).mul (h 1))

private lemma dive_bf {hh : E3 → ℝ} (hC : ContDiff ℝ 2 hh) (xx : E3) : dive (bf hh) xx = 0 := by
  have h := fun ii => hasFDerivAt_id_co xx ii
  have hD := fun ii => hasFDerivAt_dd (hC.contDiffAt (x := xx)) ii
  have h0 : HasFDerivAt hh (fderiv ℝ hh xx) xx := (hC.differentiable two_ne_zero xx).hasFDerivAt
  have b0 := ((h 0).fun_mul (hD 2)).fun_neg
  have b1 := ((h 1).fun_mul (hD 2)).fun_neg
  have b2 := ((h0.const_mul 2).fun_add ((h 0).fun_mul (hD 0))).fun_add ((h 1).fun_mul (hD 1))
  have hb : ∀ ii, HasFDerivAt (fun yy => bf hh yy ii) ((![_, _, _] : Fin 3 → E3 →L[ℝ] ℝ) ii) xx :=
    fun ii => by fin_cases ii; exacts [b0, b1, b2]
  have db := dive_of hb
  have s0 := snd_symm (hC.contDiffAt (x := xx)) (basisVec 0) (basisVec 2)
  have s1 := snd_symm (hC.contDiffAt (x := xx)) (basisVec 1) (basisVec 2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, clm_sub_apply, clm_add_apply,
    clm_smul_apply, clm_neg_apply, clm_zero_apply, coordCLM_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply,
    basisVec_0_0, basisVec_0_1, basisVec_0_2, basisVec_1_0, basisVec_1_1, basisVec_1_2, basisVec_2_0,
    basisVec_2_1, basisVec_2_2, s0, s1] at db
  rw [db]
  simp only [dd]
  ring

/-! ### The dipole outside -/

private def dip (mm : ℝ) (xx : E3) : ℝ := mm * (xx 2 * pw (tq xx))

private lemma tq_pos {xx : E3} (hx : 0 < ‖xx‖) : 0 < tq xx := by rw [tq_eq]; positivity

private lemma contDiffAt_dip (mm : ℝ) {xx : E3} (hx : 0 < ‖xx‖) {nn : WithTop ℕ∞} :
    ContDiffAt ℝ nn (dip mm) xx :=
  contDiffAt_const.mul ((contDiff_co 2).contDiffAt.mul
    ((contDiffAt_pw (tq_pos hx)).comp xx contDiff_tq.contDiffAt))

private lemma fderiv_dip (mm : ℝ) {xx : E3} (hx : 0 < ‖xx‖) (vv : E3) :
    fderiv ℝ (dip mm) xx vv
      = mm * (vv 2 * pw (tq xx) + xx 2 * (pw1 (tq xx) * (2 * (xx 0 * vv 0 + xx 1 * vv 1 + xx 2 * vv 2)))) := by
  obtain ⟨dz, hz, hdz⟩ := exists_dtq xx
  have h1 := (hasDerivAt_pw (tq_pos hx)).comp_hasFDerivAt xx hz
  have h2 := ((hasFDerivAt_id_co xx 2).fun_mul h1).const_mul mm
  have h3 : HasFDerivAt (dip mm) _ xx := h2
  rw [h3.fderiv]
  simp only [clm_add_apply, clm_smul_apply, coordCLM_apply, hdz, Function.comp_apply]
  ring

private lemma pw_ode {rr : ℝ} (hr : 0 < rr) : 3 * pw (rr ^ 2) + 2 * rr ^ 2 * pw1 (rr ^ 2) = 0 := by
  rw [pw_sq hr, pw1_sq hr]; field_simp; ring

private lemma fderiv_far {hh : E3 → ℝ} {R1 mm : ℝ} (h1 : 0 < R1)
    (hfar : ∀ xx, R1 < ‖xx‖ → hh xx = mm * pw (tq xx)) {xx : E3} (hx : R1 < ‖xx‖) (vv : E3) :
    fderiv ℝ hh xx vv = mm * (pw1 (tq xx) * (2 * (xx 0 * vv 0 + xx 1 * vv 1 + xx 2 * vv 2))) := by
  obtain ⟨dz, hz, hdz⟩ := exists_dtq xx
  have h2 := ((hasDerivAt_pw (tq_pos (h1.trans hx))).comp_hasFDerivAt xx hz).const_mul mm
  have h3 : hh =ᶠ[𝓝 xx] fun yy => mm * pw (tq yy) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with yy hy using hfar yy hy
  rw [(h2.congr_of_eventuallyEq h3).fderiv]
  simp only [clm_smul_apply, hdz]

/-- Outside, the field is the gradient of the dipole potential. -/
private lemma bf_far {hh : E3 → ℝ} {R1 mm : ℝ} (h1 : 0 < R1)
    (hfar : ∀ xx, R1 < ‖xx‖ → hh xx = mm * pw (tq xx)) {xx : E3} (hx : R1 < ‖xx‖) (ii : Fin 3) :
    bf hh xx ii = -fderiv ℝ (dip mm) xx (basisVec ii) := by
  have hx0 := h1.trans hx
  have ho := pw_ode hx0
  rw [← tq_eq] at ho
  have ht : tq xx = xx 0 * xx 0 + xx 1 * xx 1 + xx 2 * xx 2 := rfl
  rw [fderiv_dip mm hx0]
  fin_cases ii
  · change -(xx 0 * dd hh 2 xx) = _
    rw [dd, fderiv_far h1 hfar hx]
    simp only [Fin.zero_eta, basisVec_0_0, basisVec_0_1, basisVec_0_2, basisVec_2_0, basisVec_2_1, basisVec_2_2]
    ring
  · change -(xx 1 * dd hh 2 xx) = _
    rw [dd, fderiv_far h1 hfar hx]
    simp only [Fin.mk_one, basisVec_1_0, basisVec_1_1, basisVec_1_2, basisVec_2_0, basisVec_2_1, basisVec_2_2]
    ring
  · change 2 * hh xx + xx 0 * dd hh 0 xx + xx 1 * dd hh 1 xx = _
    rw [dd, dd, fderiv_far h1 hfar hx, fderiv_far h1 hfar hx, hfar xx hx]
    simp only [Fin.reduceFinMk, basisVec_0_0, basisVec_0_1, basisVec_0_2, basisVec_1_0, basisVec_1_1,
      basisVec_1_2, basisVec_2_0, basisVec_2_1, basisVec_2_2]
    linear_combination mm * ho - 2 * mm * pw1 (tq xx) * ht

private lemma curl_bf_far {hh : E3 → ℝ} {R1 mm : ℝ} (h1 : 0 < R1)
    (hfar : ∀ xx, R1 < ‖xx‖ → hh xx = mm * pw (tq xx)) {xx : E3} (hx : R1 < ‖xx‖) : curl (bf hh) xx = 0 := by
  have hC := contDiffAt_dip mm (h1.trans hx) (nn := 2)
  have hb : ∀ ii, HasFDerivAt (fun yy => bf hh yy ii)
      ((fun ii => -((ContinuousLinearMap.apply ℝ ℝ (basisVec ii)).comp
        (fderiv ℝ (fderiv ℝ (dip mm)) xx))) ii) xx := fun ii => by
    refine (hasFDerivAt_dd hC ii).fun_neg.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with yy hy
    exact bf_far h1 hfar hy ii
  obtain ⟨c0, c1, c2⟩ := curl_of hb
  simp only [clm_neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at c0 c1 c2
  have s0 := snd_symm hC (basisVec 1) (basisVec 2)
  have s1 := snd_symm hC (basisVec 2) (basisVec 0)
  have s2 := snd_symm hC (basisVec 0) (basisVec 1)
  apply ext_E3
  · rw [c0, s0]; simp
  · rw [c1, s1]; simp
  · rw [c2, s2]; simp

private lemma norm_bf_far {hh : E3 → ℝ} {R1 mm : ℝ} (h1 : 0 < R1)
    (hfar : ∀ xx, R1 < ‖xx‖ → hh xx = mm * pw (tq xx)) {xx : E3} (hx : R1 < ‖xx‖) :
    ‖bf hh xx‖ ≤ 4 * |mm| / ‖xx‖ ^ 3 := by
  have hx0 := h1.trans hx
  have h2 : bf hh xx = (-(mm * pw (tq xx))) • basisVec 2 + (-(2 * mm * xx 2 * pw1 (tq xx))) • xx := by
    apply ext_E3
    · rw [bf_far h1 hfar hx, fderiv_dip mm hx0]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_0_0, basisVec_0_1, basisVec_0_2,
        basisVec_2_0]
      ring
    · rw [bf_far h1 hfar hx, fderiv_dip mm hx0]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_1_0, basisVec_1_1, basisVec_1_2,
        basisVec_2_1]
      ring
    · rw [bf_far h1 hfar hx, fderiv_dip mm hx0]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_2_0, basisVec_2_1, basisVec_2_2]
      ring
  have h3 : |xx 2| ≤ ‖xx‖ := PiLp.norm_apply_le xx 2
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_basisVec, tq_eq, pw_sq hx0, pw1_sq hx0, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_neg, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (‖xx‖ ^ 3)⁻¹),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (‖xx‖ ^ 5)⁻¹)]
  norm_num
  have h4 : 2 * |mm| * |xx 2| * (3 / 2 * (‖xx‖ ^ 5)⁻¹) * ‖xx‖ ≤ 2 * |mm| * ‖xx‖ * (3 / 2 * (‖xx‖ ^ 5)⁻¹) * ‖xx‖ := by
    gcongr
  refine (add_le_add_right h4 _).trans (le_of_eq ?_)
  field_simp
  ring

/-! ### The field equations -/

private lemma curl_eq_zero_of_notMem {BB : E3 → E3} {xx : E3} (hx : xx ∉ tsupport BB) :
    curl BB xx = 0 := by
  have h : fderiv ℝ BB xx = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  refine ext_E3 ?_ ?_ ?_ <;> simp [curl_0, curl_1, curl_2, h]

private lemma isFieldOf_curl {mu0 : ℝ} (hmu : 0 < mu0) {Om : Set E3} {BB : E3 → E3} (hB : ContDiff ℝ 1 BB)
    (hO : ∀ xx, xx ∉ Om → curl BB xx = 0) (hd : ∀ xx, dive BB xx = 0) :
    IsFieldOf mu0 Om (fun xx => mu0⁻¹ • curl BB xx) BB where
  locallyIntegrable := hB.continuous.locallyIntegrable
  ampere := fun Ph hP hPs => by
    have hcs : HasCompactSupport (curl Ph) :=
      HasCompactSupport.of_support_subset_isCompact hPs fun xx hx => by
        by_contra h
        exact hx (curl_eq_zero_of_notMem h)
    have i1 : Integrable fun xx => ⟪BB xx, curl Ph xx⟫ :=
      (hB.continuous.inner (continuous_curl hP)).integrable_of_hasCompactSupport
        (hcs.mono fun xx hx => by contrapose! hx; simp_all)
    have i2 : Integrable fun xx => ⟪curl BB xx, Ph xx⟫ :=
      ((continuous_curl hB).inner hP.continuous).integrable_of_hasCompactSupport
        (hPs.mono fun xx hx => by contrapose! hx; simp_all)
    have hcd : ContDiff ℝ 1 fun yy => cross (Ph yy) (BB yy) := by
      have hp := contDiff_euclidean.1 hP
      have hb := contDiff_euclidean.1 hB
      refine contDiff_euclidean.2 fun ii => ?_
      fin_cases ii
      · exact ((hp 1).mul (hb 2)).sub ((hp 2).mul (hb 1))
      · exact ((hp 2).mul (hb 0)).sub ((hp 0).mul (hb 2))
      · exact ((hp 0).mul (hb 1)).sub ((hp 1).mul (hb 0))
    have hcc : HasCompactSupport fun yy => cross (Ph yy) (BB yy) :=
      hPs.mono fun xx hx => by
        contrapose! hx
        have h0 : Ph xx = 0 := by simpa using hx
        simp [h0, cross_zero_left]
    have h1 := integral_dive hcd hcc
    simp only [dive_cross (hP.differentiable one_ne_zero _) (hB.differentiable one_ne_zero _)] at h1
    rw [integral_sub i1 i2, sub_eq_zero] at h1
    have h2 : ∫ xx in Om, ⟪curl BB xx, Ph xx⟫ = ∫ xx, ⟪curl BB xx, Ph xx⟫ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun xx hx => by rw [hO xx hx, inner_zero_left]
    simp only [real_inner_smul_left]
    rw [integral_const_mul, h2, h1, ← mul_assoc, mul_inv_cancel₀ hmu.ne', one_mul]
  gauss := fun ph hp hps => by
    have h1 := integral_dive (hp.smul hB) (hps.smul_right (f' := BB))
    have h2 : ∀ xx, dive (fun yy => ph yy • BB yy) xx = ⟪BB xx, ∇ ph xx⟫ := fun xx => by
      rw [dive_smul (hp.differentiable one_ne_zero xx) (hB.differentiable one_ne_zero xx), hd]; ring
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun xx => (h2 xx).symm)

/-! ### The flux function -/

private def sc (ta : ℝ) (xx : E3) : E3 := !₂[ta * xx 0, ta * xx 1, xx 2]

private lemma hasDerivAt_sc (xx : E3) (ta : ℝ) :
    HasDerivAt (fun ss => sc ss xx) (xx 0 • basisVec 0 + xx 1 • basisVec 1) ta := by
  have h1 : (fun ss => sc ss xx) = fun ss : ℝ => ss • (xx 0 • basisVec 0 + xx 1 • basisVec 1) + xx 2 • basisVec 2 := by
    funext ss
    rw [sc, vec_eq_sum_basis]
    module
  rw [h1]
  simpa using ((hasDerivAt_id' ta).smul_const (xx 0 • basisVec 0 + xx 1 • basisVec 1 : E3)).add_const
    (xx 2 • basisVec 2 : E3)

private lemma hasDerivAt_along {hh : E3 → ℝ} (hC : ContDiff ℝ 2 hh) (xx : E3) (ta : ℝ) :
    HasDerivAt (fun ss => hh (sc ss xx)) (xx 0 * dd hh 0 (sc ta xx) + xx 1 * dd hh 1 (sc ta xx)) ta := by
  have h1 := (hC.differentiable two_ne_zero (sc ta xx)).hasFDerivAt.comp_hasDerivAt ta (hasDerivAt_sc xx ta)
  refine HasDerivAt.congr_deriv h1 ?_
  simp [dd]

private lemma sc_one (xx : E3) : sc 1 xx = xx := by
  apply ext_E3 <;> simp [sc]

private lemma sc_rotZ (ta tt : ℝ) (xx : E3) : sc ta (rotZ tt xx) = rotZ tt (sc ta xx) := by
  apply ext_E3
  · change ta * (Real.cos tt * xx 0 - Real.sin tt * xx 1) = Real.cos tt * (ta * xx 0) - Real.sin tt * (ta * xx 1)
    ring
  · change ta * (Real.sin tt * xx 0 + Real.cos tt * xx 1) = Real.sin tt * (ta * xx 0) + Real.cos tt * (ta * xx 1)
    ring
  · rfl

private lemma bf_rotZ {hh : E3 → ℝ} (hC : ContDiff ℝ 2 hh) (hax : ∀ tt xx, hh (rotZ tt xx) = hh xx)
    (tt : ℝ) (xx : E3) : bf hh (rotZ tt xx) 2 = bf hh xx 2 := by
  have h1 := hasDerivAt_along hC (rotZ tt xx) 1
  have h2 := hasDerivAt_along hC xx 1
  simp only [sc_rotZ, hax] at h1
  have h3 := h1.unique h2
  rw [sc_one] at h3
  change 2 * hh (rotZ tt xx) + rotZ tt xx 0 * dd hh 0 (rotZ tt xx) + rotZ tt xx 1 * dd hh 1 (rotZ tt xx)
    = 2 * hh xx + xx 0 * dd hh 0 xx + xx 1 * dd hh 1 xx
  rw [hax]
  linarith

private lemma poloidalFlux_bf {hh : E3 → ℝ} (hC : ContDiff ℝ 2 hh) (hax : ∀ tt xx, hh (rotZ tt xx) = hh xx)
    (xx : E3) : poloidalFlux (bf hh) xx = sq xx * hh xx := by
  have h1 : ∀ yy, axMean (fun yy => bf hh yy 2) yy = bf hh yy 2 := fun yy => by
    have hp := Real.pi_pos
    simp only [axMean, bf_rotZ hC hax]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← mul_assoc, inv_mul_cancel₀ (by positivity),
      one_mul]
  have h2 : ∀ ta : ℝ, HasDerivAt (fun ss => ss ^ 2 * hh (sc ss xx)) (ta * bf hh (sc ta xx) 2) ta := fun ta => by
    have h3 := (hasDerivAt_pow 2 ta).fun_mul (hasDerivAt_along hC xx ta)
    refine h3.congr_deriv ?_
    change _ = ta * (2 * hh (sc ta xx) + ta * xx 0 * dd hh 0 (sc ta xx) + ta * xx 1 * dd hh 1 (sc ta xx))
    push_cast
    ring
  have hsc : Continuous fun ta : ℝ => sc ta xx :=
    continuous_iff_continuousAt.2 fun ta => (hasDerivAt_sc xx ta).continuousAt
  have hc : Continuous fun ta : ℝ => ta * bf hh (sc ta xx) 2 :=
    continuous_id.mul ((continuous_co 2).comp ((contDiff_bf hC).continuous.comp hsc))
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun ta _ => h2 ta)
    (hc.intervalIntegrable _ _)
  have h5 : poloidalFlux (bf hh) xx = (xx 0 ^ 2 + xx 1 ^ 2) * ∫ ta in (0 : ℝ)..1, ta * bf hh (sc ta xx) 2 := by
    rw [poloidalFlux]
    simp only [h1]
    rfl
  rw [h5, h4, sc_one, sq]
  ring

/-! ### Gauss coefficients of the dipole -/

private lemma realPoly_zonalPoly_one' (xx : E3) : realPoly (zonalPoly 1) xx = xx 2 := by
  simp [realPoly, zonalPoly]

private lemma dip_smul (mm : ℝ) {rr : ℝ} (hr : 0 < rr) (ww : S2) :
    dip mm (rr • (ww : E3)) = mm * (rr ^ 2)⁻¹ * (ww : E3) 2 := by
  have h1 : ‖(ww : E3)‖ = 1 := norm_eq_of_mem_sphere ww
  have h2 : tq (rr • (ww : E3)) = rr ^ 2 := by
    rw [tq_eq, norm_smul, h1, mul_one, Real.norm_of_nonneg hr.le]
  rw [dip, h2, pw_sq hr]
  change mm * (rr * (ww : E3) 2 * _) = _
  field_simp

private lemma gauss_dip {aa RR gg : ℝ} {R1 : ℝ} (h1 : 0 < R1) (hR : R1 < RR) {hh : E3 → ℝ}
    (hfar : ∀ xx, R1 < ‖xx‖ → hh xx = aa ^ 3 * gg * pw (tq xx)) (ll : ℕ) (hl : 1 ≤ ll) :
    HasGaussCoefficient (Metric.ball 0 RR) (bf hh) aa ll (zonalPoly ll) (if ll = 1 then gg else 0) := by
  refine ⟨dip (aa ^ 3 * gg), RR, h1.trans hR, le_rfl, fun xx hx => ?_, fun xx hx => ?_, fun rr hr => ?_⟩
  · exact (contDiffAt_dip _ ((h1.trans hR).trans hx)).contDiffWithinAt
  · have h2 : ∀ ii, bf hh xx ii = (-∇ (dip (aa ^ 3 * gg)) xx) ii := fun ii => by
      rw [bf_far h1 hfar (hR.trans hx), PiLp.neg_apply, grad_co]
    exact ext_E3 (h2 0) (h2 1) (h2 2)
  · have hr0 : 0 < rr := (h1.trans hR).trans hr
    simp only [dip_smul _ hr0, mul_assoc, integral_const_mul]
    split_ifs with h
    · subst h
      have h3 := integral_sphere_coord 2 2
      simp only [ite_true] at h3
      simp only [realPoly_zonalPoly_one', h3]
      push_cast
      field_simp
      ring
    · have h3 := integral_sphere_mul_of_ne (l1 := 1) (l2 := ll) (fun hh => h hh.symm)
        (zonalPoly_isHomogeneous 1) (zonalPoly_isHomogeneous ll) (polyLaplacian_zonalPoly 1)
        (polyLaplacian_zonalPoly ll)
      simp only [realPoly_zonalPoly_one'] at h3
      rw [h3]; ring

/-- Every smooth axisymmetric profile that is a dipole outside gives an admissible field. -/
private lemma field_of_profile {mu0 aa RR gg R1 : ℝ} (hmu : 0 < mu0) (h1 : 0 < R1) (hR : R1 < RR)
    {hh : E3 → ℝ} (hC : ContDiff ℝ 2 hh) (hax : ∀ tt xx, hh (rotZ tt xx) = hh xx)
    (hfar : ∀ xx, R1 < ‖xx‖ → hh xx = aa ^ 3 * gg * pw (tq xx)) :
    ∃ JJ BB : E3 → E3, MemLp JJ 2 (volume.restrict (Metric.ball 0 RR)) ∧ Continuous BB ∧
      (∃ CC R0 : ℝ, 0 < R0 ∧ ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3) ∧
      IsFieldOf mu0 (Metric.ball 0 RR) JJ BB ∧
      HasGaussCoefficient (Metric.ball 0 RR) BB aa 1 (zonalPoly 1) gg ∧
      (∀ ll, 2 ≤ ll → HasGaussCoefficient (Metric.ball 0 RR) BB aa ll (zonalPoly ll) 0) ∧
      poloidalFlux BB = fun xx => sq xx * hh xx := by
  have hB := contDiff_bf hC
  have hR0 : 0 < RR := h1.trans hR
  refine ⟨fun xx => mu0⁻¹ • curl (bf hh) xx, bf hh, ?_, hB.continuous, ⟨4 * |aa ^ 3 * gg|, RR, hR0,
    fun xx hx => norm_bf_far h1 hfar (hR.trans_le hx)⟩, ?_, ?_, fun ll hl => ?_, ?_⟩
  · have hJ : Continuous fun xx => mu0⁻¹ • curl (bf hh) xx := (continuous_curl hB).fun_const_smul _
    obtain ⟨CC, hCC⟩ := (isCompact_closedBall (0 : E3) RR).exists_bound_of_continuousOn hJ.continuousOn
    haveI : IsFiniteMeasure ((volume : Measure E3).restrict (Metric.ball 0 RR)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    refine MemLp.of_bound hJ.aestronglyMeasurable CC ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with xx hx
    exact hCC xx (Metric.ball_subset_closedBall hx)
  · refine isFieldOf_curl hmu hB (fun xx hx => ?_) (dive_bf hC)
    exact curl_bf_far h1 hfar (hR.trans_le (by simpa using hx))
  · simpa using gauss_dip (gg := gg) h1 hR hfar 1 le_rfl
  · have h2 := gauss_dip (gg := gg) h1 hR hfar ll (by omega)
    rwa [if_neg (by omega)] at h2
  · funext xx; exact poloidalFlux_bf hC hax xx

/-! ### Cut-offs -/

private lemma hasDerivAt_sT (yy : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition yy) yy :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) yy).hasDerivAt

private lemma continuous_dsT : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)

private lemma dsT_zero {yy : ℝ} (h : yy < 0 ∨ 1 < yy) : deriv Real.smoothTransition yy = 0 := by
  rcases h with h | h
  · have h1 : Real.smoothTransition =ᶠ[𝓝 yy] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with zz hz using Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    rw [h1.deriv_eq, deriv_const]
  · have h1 : Real.smoothTransition =ᶠ[𝓝 yy] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with zz hz using Real.smoothTransition.one_of_one_le (le_of_lt hz)
    rw [h1.deriv_eq, deriv_const]

private lemma exists_dsT_bound : ∃ CC : ℝ, 0 ≤ CC ∧ ∀ yy, |deriv Real.smoothTransition yy| ≤ CC := by
  obtain ⟨CC, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_dsT.continuousOn
  have hC0 : 0 ≤ CC := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨CC, hC0, fun yy => ?_⟩
  by_cases h : yy ∈ Icc (0 : ℝ) 1
  · exact hC yy h
  · rw [dsT_zero, abs_zero]
    · exact hC0
    · by_contra h2
      push Not at h2
      exact h h2

private def th (RR kk tt : ℝ) : ℝ := Real.smoothTransition (kk * (RR ^ 2 - tt) - 1)
private def th1 (RR kk tt : ℝ) : ℝ := deriv Real.smoothTransition (kk * (RR ^ 2 - tt) - 1) * (-kk)

private lemma hasDerivAt_th (RR kk tt : ℝ) : HasDerivAt (th RR kk) (th1 RR kk tt) tt := by
  have h1 : HasDerivAt (fun ss => kk * (RR ^ 2 - ss) - 1) (-kk) tt := by
    simpa using (((hasDerivAt_id' tt).const_sub (RR ^ 2)).const_mul kk).sub_const 1
  exact (hasDerivAt_sT _).comp tt h1

private lemma contDiff_th (RR kk : ℝ) : ContDiff ℝ 2 (th RR kk) := by
  have h1 : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff (n := 2)
  exact h1.comp ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const)

private lemma th_one {RR kk tt : ℝ} (h : 2 ≤ kk * (RR ^ 2 - tt)) : th RR kk tt = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
private lemma th_zero {RR kk tt : ℝ} (h : kk * (RR ^ 2 - tt) ≤ 1) : th RR kk tt = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
private lemma th1_zero {RR kk tt : ℝ} (h : kk * (RR ^ 2 - tt) < 1 ∨ 2 < kk * (RR ^ 2 - tt)) :
    th1 RR kk tt = 0 := by
  rw [th1, dsT_zero, zero_mul]
  rcases h with h | h
  · left; linarith
  · right; linarith
private lemma th_nonneg (RR kk tt : ℝ) : 0 ≤ th RR kk tt := Real.smoothTransition.nonneg _
private lemma th_le_one (RR kk tt : ℝ) : th RR kk tt ≤ 1 := Real.smoothTransition.le_one _

/-- `|θ'| (R² - t) ≤ 2 C`. -/
private lemma th1_bound {CC : ℝ} (hC0 : 0 ≤ CC) (hC : ∀ yy, |deriv Real.smoothTransition yy| ≤ CC)
    {RR kk tt : ℝ} (hk : 0 ≤ kk) (ht : tt ≤ RR ^ 2) : |th1 RR kk tt| * (RR ^ 2 - tt) ≤ 2 * CC := by
  rcases le_or_gt (kk * (RR ^ 2 - tt)) 2 with h | h
  · rw [th1, abs_mul, abs_neg, abs_of_nonneg hk, mul_assoc]
    calc _ ≤ CC * 2 := mul_le_mul (hC _) h (mul_nonneg hk (sub_nonneg.2 ht)) hC0
      _ = _ := by ring
  · rw [th1_zero (Or.inr h)]; simpa using hC0

private def Gp (RR kk tt : ℝ) : ℝ := th RR kk tt * (RR ^ 3)⁻¹ + (1 - th RR kk tt) * pw tt
private def Gp1 (RR kk tt : ℝ) : ℝ :=
  th1 RR kk tt * ((RR ^ 3)⁻¹ - pw tt) + (1 - th RR kk tt) * pw1 tt
private def Vp (RR kk tt : ℝ) : ℝ := th RR kk tt * (2 / 3 * (RR ^ 3)⁻¹ * (RR ^ 2 - tt))
private def Vp1 (RR kk tt : ℝ) : ℝ :=
  th1 RR kk tt * (2 / 3 * (RR ^ 3)⁻¹ * (RR ^ 2 - tt)) - th RR kk tt * (2 / 3 * (RR ^ 3)⁻¹)

private lemma inner_region {RR kk tt : ℝ} (hk : 4 ≤ kk * RR ^ 2) (hk0 : 0 < kk) (h : tt < RR ^ 2 / 2) :
    2 < kk * (RR ^ 2 - tt) := by
  have h1 : kk * (RR ^ 2 / 2) < kk * (RR ^ 2 - tt) := mul_lt_mul_of_pos_left (by linarith) hk0
  linarith

private lemma Gp_event {RR kk tt : ℝ} (hk : 4 ≤ kk * RR ^ 2) (hk0 : 0 < kk) (h : tt < RR ^ 2 / 2) :
    Gp RR kk =ᶠ[𝓝 tt] fun _ => (RR ^ 3)⁻¹ := by
  filter_upwards [Iio_mem_nhds h] with ss hs
  rw [Gp, th_one (inner_region hk hk0 hs).le]; ring

private lemma hasDerivAt_Gp {RR kk : ℝ} (hR : 0 < RR) (hk : 4 ≤ kk * RR ^ 2) (hk0 : 0 < kk) (tt : ℝ) :
    HasDerivAt (Gp RR kk) (Gp1 RR kk tt) tt := by
  rcases lt_or_ge tt (RR ^ 2 / 2) with h | h
  · have h2 := inner_region hk hk0 h
    rw [Gp1, th1_zero (Or.inr h2), th_one h2.le]
    simpa using (hasDerivAt_const tt ((RR ^ 3)⁻¹)).congr_of_eventuallyEq (Gp_event hk hk0 h)
  · have ht : 0 < tt := lt_of_lt_of_le (by positivity) h
    have h1 := ((hasDerivAt_th RR kk tt).mul_const ((RR ^ 3)⁻¹)).fun_add
      (((hasDerivAt_th RR kk tt).const_sub 1).fun_mul (hasDerivAt_pw ht))
    refine h1.congr_deriv ?_
    rw [Gp1]; ring

private lemma contDiffAt_Gp {RR kk : ℝ} (hR : 0 < RR) (hk : 4 ≤ kk * RR ^ 2) (hk0 : 0 < kk) (tt : ℝ) :
    ContDiffAt ℝ 2 (Gp RR kk) tt := by
  rcases lt_or_ge tt (RR ^ 2 / 2) with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq (Gp_event hk hk0 h)
  · have ht : 0 < tt := lt_of_lt_of_le (by positivity) h
    exact ((contDiff_th RR kk).contDiffAt.mul contDiffAt_const).add
      ((contDiffAt_const.sub (contDiff_th RR kk).contDiffAt).mul (contDiffAt_pw ht))

private lemma hasDerivAt_Vp (RR kk tt : ℝ) : HasDerivAt (Vp RR kk) (Vp1 RR kk tt) tt := by
  have h1 := (hasDerivAt_th RR kk tt).fun_mul
    (((hasDerivAt_id' tt).const_sub (RR ^ 2)).const_mul (2 / 3 * (RR ^ 3)⁻¹))
  refine h1.congr_deriv ?_
  rw [Vp1]; ring

private lemma contDiff_Vp (RR kk : ℝ) : ContDiff ℝ 2 (Vp RR kk) :=
  (contDiff_th RR kk).mul (contDiff_const.mul (contDiff_const.sub contDiff_id))

/-! ### The cut-off at the axis -/

private def cc (LL : ℝ) : ℝ := Real.exp (-(2 * LL)) / 2
private lemma cc_pos (LL : ℝ) : 0 < cc LL := by unfold cc; positivity
private def Xp (LL ss : ℝ) : ℝ := Real.smoothTransition (2 + Real.log (ss + cc LL) / LL)
private def Xp1 (LL ss : ℝ) : ℝ :=
  deriv Real.smoothTransition (2 + Real.log (ss + cc LL) / LL) * ((ss + cc LL)⁻¹ / LL)

private lemma Xp_nonneg (LL ss : ℝ) : 0 ≤ Xp LL ss := Real.smoothTransition.nonneg _
private lemma Xp_le_one (LL ss : ℝ) : Xp LL ss ≤ 1 := Real.smoothTransition.le_one _

private lemma Xp_zero {LL ss : ℝ} (hL : 0 < LL) (h1 : -cc LL < ss) (h2 : ss ≤ cc LL) : Xp LL ss = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h3 : Real.log (ss + cc LL) ≤ -(2 * LL) := by
    rw [Real.log_le_iff_le_exp (by linarith)]
    unfold cc at h2 ⊢; linarith
  have h4 : Real.log (ss + cc LL) / LL ≤ -2 := by
    rw [div_le_iff₀ hL]; linarith
  linarith

private lemma hasDerivAt_Xp (LL : ℝ) {ss : ℝ} (hs : 0 ≤ ss) : HasDerivAt (Xp LL) (Xp1 LL ss) ss := by
  have hp := cc_pos LL
  have h1 := ((((hasDerivAt_id' ss).add_const (cc LL)).log (by linarith : ss + cc LL ≠ 0)).div_const LL).const_add 2
  have h2 := (hasDerivAt_sT (2 + Real.log (ss + cc LL) / LL)).comp ss h1
  refine HasDerivAt.congr_deriv h2 ?_
  rw [Xp1, one_div]

private def Yp (LL ss : ℝ) : ℝ := Xp LL ss / ss

private lemma contDiffAt_Yp {LL : ℝ} (hL : 0 < LL) {ss : ℝ} (hs : 0 ≤ ss) : ContDiffAt ℝ 2 (Yp LL) ss := by
  have hp := cc_pos LL
  rcases hs.eq_or_lt with h | h
  · subst h
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hp) hp] with zz hz
    rw [Yp, Xp_zero hL hz.1 hz.2.le, zero_div]
  · have h1 : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff (n := 2)
    have h2 : ContDiffAt ℝ 2 (fun zz => 2 + Real.log (zz + cc LL) / LL) ss :=
      contDiffAt_const.add (((contDiffAt_id.add contDiffAt_const).log (by simp only [id]; positivity)).div_const LL)
    exact (h1.contDiffAt.comp ss h2).div contDiffAt_id h.ne'

private lemma mul_Yp {LL : ℝ} (hL : 0 < LL) (ss : ℝ) : ss * Yp LL ss = Xp LL ss := by
  rcases eq_or_ne ss 0 with h | h
  · rw [h, Xp_zero hL (neg_lt_zero.2 (cc_pos LL)) (cc_pos LL).le, zero_mul]
  · rw [Yp]; field_simp

/-! ### The profile and the gradient of its flux function -/

private def prof (RR kk LL : ℝ) (xx : E3) : ℝ :=
  Gp RR kk (tq xx) + Yp LL (sq xx) * Vp RR kk (tq xx)

private lemma contDiff_prof {RR kk LL : ℝ} (hR : 0 < RR) (hk : 4 ≤ kk * RR ^ 2) (hk0 : 0 < kk) (hL : 0 < LL) :
    ContDiff ℝ 2 (prof RR kk LL) :=
  contDiff_iff_contDiffAt.2 fun xx =>
    ((contDiffAt_Gp hR hk hk0 _).comp xx contDiff_tq.contDiffAt).add
      (((contDiffAt_Yp hL (sq_nonneg' xx)).comp xx contDiff_sq.contDiffAt).mul
        ((contDiff_Vp RR kk).contDiffAt.comp xx contDiff_tq.contDiffAt))

private lemma prof_rotZ (RR kk LL tt : ℝ) (xx : E3) : prof RR kk LL (rotZ tt xx) = prof RR kk LL xx := by
  rw [prof, tq_rotZ, sq_rotZ, prof]

private def hor (xx : E3) : E3 := !₂[xx 0, xx 1, 0]

private lemma norm_hor_sq (xx : E3) : ‖hor xx‖ ^ 2 = sq xx := by
  rw [norm_sq_E3, sq]; change xx 0 ^ 2 + xx 1 ^ 2 + (0 : ℝ) ^ 2 = _; ring
private lemma norm_hor_le (xx : E3) : ‖hor xx‖ ≤ ‖xx‖ := by
  have h1 := norm_hor_sq xx
  have h2 := sq_le_tq xx
  rw [← h1, tq_eq] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
private lemma continuous_hor : Continuous hor := by
  have h1 : hor = fun xx => xx 0 • basisVec 0 + xx 1 • basisVec 1 := by
    funext xx
    apply ext_E3 <;> simp [hor, basisVec_0_0, basisVec_0_1, basisVec_0_2, basisVec_1_0, basisVec_1_1, basisVec_1_2]
  rw [h1]
  exact ((continuous_co 0).smul continuous_const).add ((continuous_co 1).smul continuous_const)

private def aq (RR kk LL : ℝ) (xx : E3) : E3 :=
  (2 * Gp RR kk (tq xx)) • hor xx
    + (2 * (sq xx * Gp1 RR kk (tq xx) + Xp LL (sq xx) * Vp1 RR kk (tq xx))) • xx
private def bq (RR kk LL : ℝ) (xx : E3) : E3 :=
  (2 * (Xp1 LL (sq xx) * Vp RR kk (tq xx))) • hor xx

private lemma gradient_flux {RR kk LL mm : ℝ} (hR : 0 < RR) (hk : 4 ≤ kk * RR ^ 2) (hk0 : 0 < kk)
    (hL : 0 < LL) (xx : E3) :
    ∇ (fun yy => sq yy * (mm * prof RR kk LL yy)) xx = mm • (aq RR kk LL xx + bq RR kk LL xx) := by
  have h0 : (fun yy => sq yy * (mm * prof RR kk LL yy))
      = fun yy => mm * (sq yy * Gp RR kk (tq yy) + Xp LL (sq yy) * Vp RR kk (tq yy)) := by
    funext yy
    rw [prof, ← mul_Yp hL]; ring
  obtain ⟨dz, hz, hdz⟩ := exists_dtq xx
  obtain ⟨ds, hs, hds⟩ := exists_dsq xx
  have h1 := (hasDerivAt_Gp hR hk hk0 (tq xx)).comp_hasFDerivAt xx hz
  have h2 := (hasDerivAt_Xp LL (sq_nonneg' xx)).comp_hasFDerivAt xx hs
  have h3 := (hasDerivAt_Vp RR kk (tq xx)).comp_hasFDerivAt xx hz
  have h4 := ((hs.fun_mul h1).fun_add (h2.fun_mul h3)).const_mul mm
  have h6 : HasFDerivAt (fun yy => mm * (sq yy * Gp RR kk (tq yy) + Xp LL (sq yy) * Vp RR kk (tq yy))) _ xx := h4
  have h5 : ∀ vv, fderiv ℝ (fun yy => sq yy * (mm * prof RR kk LL yy)) xx vv
      = ⟪mm • (aq RR kk LL xx + bq RR kk LL xx), vv⟫ := fun vv => by
    rw [h0, h6.fderiv, inner_E3]
    simp only [clm_add_apply, clm_smul_apply, hdz, hds, Function.comp_apply, aq, bq, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [show hor xx 0 = xx 0 from rfl, show hor xx 1 = xx 1 from rfl, show hor xx 2 = 0 from rfl]
    ring
  refine ext_inner_right ℝ fun vv => ?_
  rw [inner_grad, h5]

/-! ### Bounds -/

private lemma pw_bounds {RR : ℝ} (hR : 0 < RR) : ∃ PP : ℝ, 0 ≤ PP ∧ ∀ tt ∈ Icc (RR ^ 2 / 2) (RR ^ 2),
    |pw tt| ≤ PP ∧ |pw1 tt| ≤ PP ∧ |(RR ^ 3)⁻¹ - pw tt| ≤ PP * (RR ^ 2 - tt) := by
  have hpos : ∀ tt ∈ Icc (RR ^ 2 / 2) (RR ^ 2), 0 < tt := fun tt ht => lt_of_lt_of_le (by positivity) ht.1
  have c0 : ContinuousOn pw (Icc (RR ^ 2 / 2) (RR ^ 2)) := fun tt ht =>
    (hasDerivAt_pw (hpos tt ht)).continuousAt.continuousWithinAt
  have c1 : ContinuousOn pw1 (Icc (RR ^ 2 / 2) (RR ^ 2)) := fun tt ht =>
    (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl (hpos tt ht).ne'))).continuousWithinAt
  obtain ⟨P0, h0⟩ := isCompact_Icc.exists_bound_of_continuousOn c0
  obtain ⟨P1, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn c1
  have hRm : RR ^ 2 ∈ Icc (RR ^ 2 / 2) (RR ^ 2) := ⟨by linarith [sq_nonneg RR], le_rfl⟩
  have hP0 : 0 ≤ P0 := (norm_nonneg _).trans (h0 _ hRm)
  have hP1 : 0 ≤ P1 := (norm_nonneg _).trans (h1 _ hRm)
  refine ⟨P0 + P1, by positivity, fun tt ht => ⟨?_, ?_, ?_⟩⟩
  · exact (h0 tt ht).trans (by linarith)
  · exact (h1 tt ht).trans (by linarith)
  · have h2 := (convex_Icc (RR ^ 2 / 2) (RR ^ 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ss hs => (hasDerivAt_pw (hpos ss hs)).hasDerivWithinAt) h1 ht hRm
    rw [pw_sq hR, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2)] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 ht.2))

private lemma ball_facts {RR : ℝ} {xx : E3} (hx : xx ∈ Metric.ball (0 : E3) RR) :
    tq xx < RR ^ 2 ∧ ‖xx‖ < RR ∧ sq xx ≤ RR ^ 2 := by
  have h1 : ‖xx‖ < RR := by simpa using hx
  have h2 : tq xx < RR ^ 2 := by rw [tq_eq]; exact pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
  exact ⟨h2, h1, (sq_le_tq xx).trans h2.le⟩

private lemma aq_bound {RR : ℝ} (hR : 0 < RR) : ∃ MM : ℝ, ∀ kk LL : ℝ, 4 ≤ kk * RR ^ 2 → 0 < kk →
    ∀ xx ∈ Metric.ball (0 : E3) RR, ‖aq RR kk LL xx‖ ≤ MM := by
  obtain ⟨CC, hC0, hC⟩ := exists_dsT_bound
  obtain ⟨PP, hP0, hP⟩ := pw_bounds hR
  set qq : ℝ := (RR ^ 3)⁻¹ with hq
  have hq0 : 0 < qq := by positivity
  refine ⟨2 * (qq + PP) * RR + 2 * (RR ^ 2 * (2 * CC * PP + PP) + 1 * (2 / 3 * qq * (2 * CC) + 2 / 3 * qq)) * RR,
    fun kk LL hk hk0 xx hx => ?_⟩
  obtain ⟨ht, hn, hs⟩ := ball_facts hx
  have hs0 := sq_nonneg' xx
  set tt := tq xx
  have a0 := th_nonneg RR kk tt
  have a1 := th_le_one RR kk tt
  have hth := th1_bound hC0 hC hk0.le ht.le
  have hG : |Gp RR kk tt| ≤ qq + PP ∧ |Gp1 RR kk tt| ≤ 2 * CC * PP + PP := by
    rcases lt_or_ge tt (RR ^ 2 / 2) with h | h
    · have h2 := inner_region hk hk0 h
      rw [Gp, Gp1, th1_zero (Or.inr h2), th_one h2.le]
      simp only [one_mul, sub_self, zero_mul, add_zero, abs_zero, ← hq]
      rw [abs_of_pos hq0]
      constructor
      · linarith
      · positivity
    · obtain ⟨p0, p1, p2⟩ := hP tt ⟨h, ht.le⟩
      constructor
      · rw [Gp]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg a0, ← hq, abs_of_pos hq0]
          exact mul_le_of_le_one_left hq0.le a1
        · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 a1)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans p0
      · rw [Gp1]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          calc _ ≤ |th1 RR kk tt| * (PP * (RR ^ 2 - tt)) := mul_le_mul_of_nonneg_left p2 (abs_nonneg _)
            _ = |th1 RR kk tt| * (RR ^ 2 - tt) * PP := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hth hP0
        · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 a1)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans p1
  have hV : |Vp1 RR kk tt| ≤ 2 / 3 * qq * (2 * CC) + 2 / 3 * qq := by
    rw [Vp1, ← hq]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 ht.le) :
        0 ≤ 2 / 3 * qq * (RR ^ 2 - tt))]
      calc _ = 2 / 3 * qq * (|th1 RR kk tt| * (RR ^ 2 - tt)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hth (by positivity)
    · rw [abs_mul, abs_of_nonneg a0, abs_of_pos (by positivity : 0 < 2 / 3 * qq)]
      exact mul_le_of_le_one_left (by positivity) a1
  have hX : |Xp LL (sq xx)| ≤ 1 := by rw [abs_of_nonneg (Xp_nonneg _ _)]; exact Xp_le_one _ _
  rw [aq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hG.1 zero_le_two) ((norm_hor_le xx).trans hn.le)
      (norm_nonneg _) (by positivity)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ zero_le_two) hn.le (norm_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hs0]
      exact mul_le_mul hs hG.2 (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul hX hV (abs_nonneg _) zero_le_one

private lemma bq_bound {RR : ℝ} (hR : 0 < RR) : ∃ DD : ℝ, 0 ≤ DD ∧ ∀ kk LL : ℝ, 0 < LL →
    ∀ xx ∈ Metric.ball (0 : E3) RR, ‖bq RR kk LL xx‖ ^ 2 ≤ DD / LL ^ 2 * (sq xx + cc LL)⁻¹ := by
  obtain ⟨CC, hC0, hC⟩ := exists_dsT_bound
  set qq : ℝ := (RR ^ 3)⁻¹ with hq
  have hq0 : 0 < qq := by positivity
  set vm : ℝ := 2 / 3 * qq * RR ^ 2 with hvm
  have hvm0 : 0 ≤ vm := by positivity
  refine ⟨4 * CC ^ 2 * vm ^ 2, by positivity, fun kk LL hL xx hx => ?_⟩
  obtain ⟨ht, hn, hs⟩ := ball_facts hx
  have hs0 := sq_nonneg' xx
  have ht0 : 0 ≤ tq xx := hs0.trans (sq_le_tq xx)
  have hc := cc_pos LL
  have hV : |Vp RR kk (tq xx)| ≤ vm := by
    rw [Vp, ← hq, abs_mul, abs_of_nonneg (th_nonneg _ _ _),
      abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 ht.le) : 0 ≤ 2 / 3 * qq * (RR ^ 2 - tq xx))]
    calc _ ≤ 1 * (2 / 3 * qq * RR ^ 2) :=
          mul_le_mul (th_le_one _ _ _) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (mul_nonneg (by positivity) (sub_nonneg.2 ht.le)) zero_le_one
      _ = _ := by rw [one_mul]
  have h1 : ‖bq RR kk LL xx‖ ^ 2 = 4 * (deriv Real.smoothTransition (2 + Real.log (sq xx + cc LL) / LL)) ^ 2
      * (Vp RR kk (tq xx)) ^ 2 * (sq xx * ((sq xx + cc LL)⁻¹) ^ 2) / LL ^ 2 := by
    rw [bq, norm_smul, mul_pow, norm_hor_sq, Real.norm_eq_abs, sq_abs, Xp1]
    field_simp
    ring
  have h2 : (deriv Real.smoothTransition (2 + Real.log (sq xx + cc LL) / LL)) ^ 2 ≤ CC ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 2
  have h3 : (Vp RR kk (tq xx)) ^ 2 ≤ vm ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hV 2
  have h4 : sq xx * ((sq xx + cc LL)⁻¹) ^ 2 ≤ (sq xx + cc LL)⁻¹ := by
    have h5 : 0 < sq xx + cc LL := by linarith
    calc _ ≤ (sq xx + cc LL) * ((sq xx + cc LL)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
  have h6 : 0 ≤ (sq xx + cc LL)⁻¹ := by positivity
  rw [h1]
  calc _ ≤ 4 * CC ^ 2 * vm ^ 2 * (sq xx + cc LL)⁻¹ / LL ^ 2 := by gcongr
    _ = _ := by ring

/-! ### The limit inside and the value outside -/

private def alim (RR : ℝ) (xx : E3) : E3 :=
  (2 * (RR ^ 3)⁻¹) • hor xx + (-(4 / 3) * (RR ^ 3)⁻¹) • xx
private def aout (xx : E3) : E3 := (2 * pw (tq xx)) • hor xx + (2 * (sq xx * pw1 (tq xx))) • xx

private lemma grad_out {RR kk LL : ℝ} (hk0 : 0 < kk) {xx : E3}
    (hx : xx ∉ Metric.ball (0 : E3) RR) (hR : 0 < RR) : aq RR kk LL xx + bq RR kk LL xx = aout xx := by
  have h1 : RR ≤ ‖xx‖ := by simpa using hx
  have h2 : RR ^ 2 ≤ tq xx := by rw [tq_eq]; exact pow_le_pow_left₀ hR.le h1 2
  have h3 : kk * (RR ^ 2 - tq xx) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk0.le (by linarith)
  have h4 : th RR kk (tq xx) = 0 := th_zero (by linarith)
  have h5 : th1 RR kk (tq xx) = 0 := th1_zero (Or.inl (by linarith))
  rw [aq, bq, Gp, Gp1, Vp, Vp1, h4, h5, aout]
  simp

private lemma aq_tendsto {RR : ℝ} {kn Ln : ℕ → ℝ} (hk : Tendsto kn atTop atTop) (hL : Tendsto Ln atTop atTop)
    {xx : E3} (hs : 0 < sq xx) (hx : xx ∈ Metric.ball (0 : E3) RR) :
    ∀ᶠ nn in atTop, aq RR (kn nn) (Ln nn) xx = alim RR xx := by
  obtain ⟨ht, hn, _⟩ := ball_facts hx
  have h1 : Tendsto (fun nn => kn nn * (RR ^ 2 - tq xx)) atTop atTop := hk.atTop_mul_const (sub_pos.2 ht)
  filter_upwards [h1.eventually_gt_atTop 2, hL.eventually_gt_atTop (max 1 (-Real.log (sq xx)))] with nn h2 h3
  have h4 : 1 < Ln nn := (le_max_left _ _).trans_lt h3
  have h5 : -Real.log (sq xx) < Ln nn := (le_max_right _ _).trans_lt h3
  have h6 : Xp (Ln nn) (sq xx) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have h7 : Real.log (sq xx) ≤ Real.log (sq xx + cc (Ln nn)) :=
      Real.log_le_log hs (by linarith [cc_pos (Ln nn)])
    have h8 : -1 ≤ Real.log (sq xx + cc (Ln nn)) / Ln nn := by
      rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  rw [aq, Gp, Gp1, Vp1, th_one h2.le, th1_zero (Or.inr h2), h6, alim]
  congr 1
  · congr 1; ring
  · congr 1; ring

private lemma norm_comb_sq (al be : ℝ) (xx : E3) :
    ‖al • hor xx + be • xx‖ ^ 2 = (al ^ 2 + 2 * al * be) * sq xx + be ^ 2 * tq xx := by
  rw [norm_sq_E3, sq, tq]
  change (al * xx 0 + be * xx 0) ^ 2 + (al * xx 1 + be * xx 1) ^ 2 + (al * 0 + be * xx 2) ^ 2 = _
  ring

private lemma sq_ae_pos : ∀ᵐ xx : E3, 0 < sq xx := by
  have h1 : ∀ᵐ xx : E3, xx 0 ≠ 0 := by
    have h2 : (volume : Measure E3) (LinearMap.ker (coordCLM 0).toLinearMap : Set E3) = 0 := by
      apply Measure.addHaar_submodule
      intro h
      have h3 : basisVec 0 ∈ LinearMap.ker (coordCLM 0).toLinearMap := by rw [h]; trivial
      have h4 : coordCLM 0 (basisVec 0) = 0 := h3
      rw [coordCLM_apply, basisVec_0_0] at h4
      exact one_ne_zero h4
    rw [ae_iff]
    refine measure_mono_null (fun xx hx => ?_) h2
    have h3 : xx 0 = 0 := by simpa using hx
    exact h3
  filter_upwards [h1] with xx hx
  have : 0 < xx 0 * xx 0 := mul_self_pos.2 hx
  exact add_pos_of_pos_of_nonneg this (mul_self_nonneg _)

private lemma measurable_aq (RR kk LL : ℝ) : Measurable (aq RR kk LL) := by
  have ht : Measurable tq := (contDiff_tq (nn := 0)).continuous.measurable
  have hs : Measurable sq := (contDiff_sq (nn := 0)).continuous.measurable
  have h0 : Measurable (th RR kk) := (contDiff_th RR kk).continuous.measurable
  have h1 : Measurable (th1 RR kk) :=
    ((continuous_dsT.comp (by fun_prop : Continuous fun tt : ℝ => kk * (RR ^ 2 - tt) - 1)).mul
      continuous_const).measurable
  have hp : Measurable pw := measurable_id.pow_const _
  have hp1 : Measurable pw1 := (measurable_id.pow_const _).const_mul _
  have hG : Measurable (Gp RR kk) := (h0.mul_const _).add ((measurable_const.sub h0).mul hp)
  have hG1 : Measurable (Gp1 RR kk) :=
    (h1.mul (measurable_const.sub hp)).add ((measurable_const.sub h0).mul hp1)
  have hV1 : Measurable (Vp1 RR kk) :=
    (h1.mul ((measurable_const.sub measurable_id).const_mul _)).sub (h0.mul_const _)
  have hX : Measurable (Xp LL) := Real.smoothTransition.continuous.measurable.comp
    (((Real.measurable_log.comp (measurable_id.add_const _)).div_const _).const_add _)
  exact (((hG.comp ht).const_mul 2).smul continuous_hor.measurable).add
    ((((hs.mul (hG1.comp ht)).add ((hX.comp hs).mul (hV1.comp ht))).const_mul 2).smul measurable_id)

/-! ### Cartesian and polar coordinates -/

private def e3ToProd : E3 ≃ᵐ ℝ × (ℝ × ℝ) where
  toFun y := (y 2, (y 0, y 1))
  invFun q := WithLp.toLp 2 ![q.2.1, q.2.2, q.1]
  left_inv y := by
    ext i
    fin_cases i
    all_goals rfl
  right_inv q := rfl
  measurable_toFun :=
    ((continuous_co 2).measurable).prodMk
      (((continuous_co 0).measurable).prodMk (continuous_co 1).measurable)
  measurable_invFun := by
    have hcont : Continuous (fun q : ℝ × (ℝ × ℝ) => (WithLp.toLp 2 ![q.2.1, q.2.2, q.1] : E3)) := by
      have heq : (fun q : ℝ × (ℝ × ℝ) => (WithLp.toLp 2 ![q.2.1, q.2.2, q.1] : E3)) =
          fun q => q.2.1 • basisVec 0 + q.2.2 • basisVec 1 + q.1 • basisVec 2 := by
        funext q
        ext i
        fin_cases i <;> simp [basisVec]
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
    exact (Measure.pi_eq hrect).symm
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

private lemma integral_split (f1 : ℝ → ℝ) (f2 : ℝ × ℝ → ℝ) :
    ∫ xx : E3, f1 (xx 2) * f2 (xx 0, xx 1) = (∫ zz, f1 zz) * ∫ pp, f2 pp := by
  rw [← integral_prod_mul, ← Measure.volume_eq_prod,
    ← e3ToProd_mp.integral_comp e3ToProd.measurableEmbedding]
  rfl

private lemma finrank_E3 : Module.finrank ℝ E3 = 3 := by
  simp [E3]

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


/-! ### The logarithmic integral at the axis -/

private def axF (RR c0 yy : ℝ) : ℝ := (Iic RR).indicator (fun zz => (zz ^ 2 + c0)⁻¹) yy

private lemma integral_axF {RR c0 : ℝ} (hR : 0 < RR) (hc : 0 < c0) :
    ∫ pp : ℝ × ℝ, axF RR c0 ‖pp‖ = 4 * Real.log ((RR ^ 2 + c0) / c0) := by
  have hv : (volume : Measure (ℝ × ℝ)).real (Metric.ball 0 1) = 4 := by
    rw [show (0 : ℝ × ℝ) = ((0 : ℝ), (0 : ℝ)) from rfl, ← ball_prod_same, Measure.volume_eq_prod,
      Measure.real, Measure.prod_prod, Real.volume_ball, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hd : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have h1 : ∫ yy in Ioi (0 : ℝ), yy ^ 1 • axF RR c0 yy = ∫ yy in (0 : ℝ)..RR, yy * (yy ^ 2 + c0)⁻¹ := by
    rw [intervalIntegral.integral_of_le hR.le, ← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioi fun yy _ => ?_
    by_cases h : yy ∈ Iic RR
    · simp only [axF, indicator_of_mem h, pow_one, smul_eq_mul]
    · simp only [axF, indicator_of_notMem h, smul_zero]
  have h2 : ∀ yy : ℝ, HasDerivAt (fun zz => Real.log (zz ^ 2 + c0) / 2) (yy * (yy ^ 2 + c0)⁻¹) yy := fun yy => by
    have h3 : yy ^ 2 + c0 ≠ 0 := by positivity
    refine ((((hasDerivAt_pow 2 yy).add_const c0).log h3).div_const 2).congr_deriv ?_
    push_cast
    field_simp
  have hcont : Continuous fun yy : ℝ => yy * (yy ^ 2 + c0)⁻¹ :=
    continuous_id.mul (((continuous_id.pow 2).add continuous_const).inv₀ fun yy =>
      (show yy ^ 2 + c0 ≠ 0 by positivity))
  rw [integral_fun_norm_addHaar (volume : Measure (ℝ × ℝ)) (axF RR c0), hd, hv, h1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun yy _ => h2 yy) (hcont.intervalIntegrable _ _),
    Real.log_div (by positivity) hc.ne']
  simp only [smul_eq_mul, nsmul_eq_mul]
  norm_num
  ring

private lemma integrableOn_axis {RR c0 : ℝ} (hc : 0 < c0) :
    IntegrableOn (fun xx => (sq xx + c0)⁻¹) (Metric.ball (0 : E3) RR) := by
  have h1 : Continuous fun xx => (sq xx + c0)⁻¹ :=
    ((contDiff_sq (nn := 0)).continuous.add continuous_const).inv₀ fun xx =>
      (add_pos_of_nonneg_of_pos (sq_nonneg' xx) hc).ne'
  exact (h1.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) RR)).mono_set
    Metric.ball_subset_closedBall

private lemma axis_bound {RR c0 : ℝ} (hR : 0 < RR) (hc : 0 < c0) :
    ∫ xx in Metric.ball (0 : E3) RR, (sq xx + c0)⁻¹ ≤ 8 * RR * Real.log ((RR ^ 2 + c0) / c0) := by
  have i1 : Integrable ((Icc (-RR) RR).indicator fun _ : ℝ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (continuousOn_const.integrableOn_compact isCompact_Icc)
  have i2 : Integrable fun pp : ℝ × ℝ => axF RR c0 ‖pp‖ := by
    have h1 : (fun pp : ℝ × ℝ => axF RR c0 ‖pp‖)
        = (Metric.closedBall (0 : ℝ × ℝ) RR).indicator fun pp => (‖pp‖ ^ 2 + c0)⁻¹ := by
      funext pp
      by_cases h : ‖pp‖ ≤ RR
      · rw [axF, indicator_of_mem (mem_Iic.2 h), indicator_of_mem (by simpa using h)]
      · rw [axF, indicator_of_notMem (fun h2 => h (mem_Iic.1 h2)), indicator_of_notMem (by simpa using h)]
    have h2 : Continuous fun pp : ℝ × ℝ => (‖pp‖ ^ 2 + c0)⁻¹ :=
      ((continuous_norm.pow 2).add continuous_const).inv₀ fun pp => (show ‖pp‖ ^ 2 + c0 ≠ 0 by positivity)
    rw [h1]
    exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (h2.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have i3 : Integrable fun xx : E3 => (Icc (-RR) RR).indicator (fun _ : ℝ => (1 : ℝ)) (xx 2)
      * axF RR c0 ‖((xx 0, xx 1) : ℝ × ℝ)‖ :=
    (e3ToProd_mp.integrable_comp_emb e3ToProd.measurableEmbedding).2 (i1.mul_prod i2)
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  have h3 : ∫ xx : E3, (Icc (-RR) RR).indicator (fun _ : ℝ => (1 : ℝ)) (xx 2)
      * axF RR c0 ‖((xx 0, xx 1) : ℝ × ℝ)‖ = 8 * RR * Real.log ((RR ^ 2 + c0) / c0) := by
    rw [integral_split ((Icc (-RR) RR).indicator fun _ : ℝ => (1 : ℝ)) (fun pp => axF RR c0 ‖pp‖),
      integral_axF hR hc, integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    simp only [smul_eq_mul]
    ring
  rw [← h3]
  refine integral_mono ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 (integrableOn_axis hc))
    i3 fun xx => ?_
  have hax : ∀ yy, 0 ≤ axF RR c0 yy := fun yy => indicator_nonneg (fun zz _ => by positivity) yy
  by_cases h : xx ∈ Metric.ball (0 : E3) RR
  · obtain ⟨_, hn, _⟩ := ball_facts h
    have hco : ∀ ii, |xx ii| ≤ RR := fun ii => (PiLp.norm_apply_le xx ii).trans hn.le
    have h4 : ‖((xx 0, xx 1) : ℝ × ℝ)‖ ≤ RR := by
      rw [Prod.norm_def]; exact max_le (hco 0) (hco 1)
    have h5 : ‖((xx 0, xx 1) : ℝ × ℝ)‖ ^ 2 ≤ sq xx := by
      rw [Prod.norm_def, sq]
      simp only [Real.norm_eq_abs]
      rcases max_choice |xx 0| |xx 1| with h6 | h6 <;> rw [h6, sq_abs] <;>
        nlinarith [mul_self_nonneg (xx 0), mul_self_nonneg (xx 1)]
    simp only [indicator_of_mem h, indicator_of_mem (mem_Icc.2 (abs_le.1 (hco 2))), one_mul]
    rw [axF, indicator_of_mem (mem_Iic.2 h4)]
    exact inv_anti₀ (by positivity) (by linarith)
  · simp only [indicator_of_notMem h]
    exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (hax _)

/-! ### Moments of the sphere and the two energies -/

private lemma sphere_two : ∫ ww : S2, (ww : E3) 2 ^ 2 ∂sphereMeasure = 4 * Real.pi / 3 := by
  have h1 := integral_sphere_coord 2 2
  simp only [ite_true] at h1
  rw [← h1]
  exact integral_congr_ae (ae_of_all _ fun ww => pow_two _)

private lemma sphere_four : ∫ ww : S2, (ww : E3) 2 ^ 4 ∂sphereMeasure = 4 * Real.pi / 5 := by
  have h1 := integral_sphere_laplacian (NN := 4) (pp := MvPolynomial.X 2 ^ 4)
    (MvPolynomial.isHomogeneous_X_pow 2 4)
  have h2 : ∀ xx : E3, realPoly (MvPolynomial.X 2 ^ 4) xx = xx 2 ^ 4 := fun xx => by simp [realPoly]
  have h3 : ∀ xx : E3, realPoly (polyLaplacian (MvPolynomial.X 2 ^ 4)) xx = 12 * xx 2 ^ 2 := fun xx => by
    simp only [realPoly, polyLaplacian, Fin.sum_univ_three]
    have h4 : MvPolynomial.pderiv (2 : Fin 3) (4 : MvPolynomial (Fin 3) ℝ) = 0 :=
      Derivation.map_natCast (MvPolynomial.pderiv (2 : Fin 3)) 4
    simp [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X, Pi.single_apply, h4]
    ring
  simp only [h2, h3, integral_const_mul, sphere_two] at h1
  push_cast at h1
  linarith

private lemma integral_radial3 {w0 w1 w2 : ℝ → ℝ}
    (hi : Integrable fun xx : E3 => w0 ‖xx‖ + w1 ‖xx‖ * xx 2 ^ 2 + w2 ‖xx‖ * xx 2 ^ 4) :
    ∫ xx : E3, (w0 ‖xx‖ + w1 ‖xx‖ * xx 2 ^ 2 + w2 ‖xx‖ * xx 2 ^ 4)
      = 4 * Real.pi * ∫ rr in Ioi (0 : ℝ), (rr ^ 2 * w0 rr + rr ^ 4 * w1 rr / 3 + rr ^ 6 * w2 rr / 5) := by
  rw [(integral_polar_eq hi).2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun rr hr => ?_
  have hr0 : 0 < rr := hr
  have hc : Continuous fun ww : S2 => (ww : E3) 2 := (continuous_co 2).comp continuous_subtypeVal
  have hint : ∀ ff : S2 → ℝ, Continuous ff → Integrable ff sphereMeasure := fun ff hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ∀ ww : S2, w0 ‖rr • (ww : E3)‖ + w1 ‖rr • (ww : E3)‖ * (rr • (ww : E3)) 2 ^ 2
      + w2 ‖rr • (ww : E3)‖ * (rr • (ww : E3)) 2 ^ 4
      = w0 rr * 1 + w1 rr * rr ^ 2 * (ww : E3) 2 ^ 2 + w2 rr * rr ^ 4 * (ww : E3) 2 ^ 4 := fun ww => by
    have h2 : ‖rr • (ww : E3)‖ = rr := by
      rw [norm_smul, norm_eq_of_mem_sphere ww, mul_one, Real.norm_of_nonneg hr0.le]
    rw [h2, PiLp.smul_apply, smul_eq_mul]
    ring
  simp only [h1]
  have g0 : Integrable (fun _ : S2 => w0 rr * 1) sphereMeasure := hint _ continuous_const
  have g1 : Integrable (fun ww : S2 => w1 rr * rr ^ 2 * (ww : E3) 2 ^ 2) sphereMeasure :=
    hint _ (continuous_const.mul (hc.pow 2))
  have g2 : Integrable (fun ww : S2 => w2 rr * rr ^ 4 * (ww : E3) 2 ^ 4) sphereMeasure :=
    hint _ (continuous_const.mul (hc.pow 4))
  rw [integral_add (g0.fun_add g1) g2, integral_add g0 g1,
    integral_const_mul, integral_const_mul, integral_const_mul, sphere_mass, sphere_two, sphere_four]
  ring

private lemma sq_eq_sub (xx : E3) : sq xx = ‖xx‖ ^ 2 - xx 2 ^ 2 := by rw [norm_sq_E3, sq]; ring

private lemma energy_in {RR : ℝ} (hR : 0 < RR) :
    ∫ xx in Metric.ball (0 : E3) RR, ‖alim RR xx‖ ^ 2 = 32 * Real.pi / 45 / RR := by
  set qq : ℝ := (RR ^ 3)⁻¹ with hq
  let w0 : ℝ → ℝ := (Iio RR).indicator fun rr => qq ^ 2 * (4 / 9) * rr ^ 2
  let w1 : ℝ → ℝ := (Iio RR).indicator fun _ => qq ^ 2 * (4 / 3)
  let w2 : ℝ → ℝ := fun _ => 0
  have h1 : (Metric.ball (0 : E3) RR).indicator (fun xx => ‖alim RR xx‖ ^ 2)
      = fun xx => w0 ‖xx‖ + w1 ‖xx‖ * xx 2 ^ 2 + w2 ‖xx‖ * xx 2 ^ 4 := by
    funext xx
    by_cases h : ‖xx‖ < RR
    · simp only [w0, w1, w2]
      rw [indicator_of_mem (by simpa using h), indicator_of_mem (mem_Iio.2 h), indicator_of_mem (mem_Iio.2 h),
        alim, norm_comb_sq, sq_eq_sub, tq_eq, ← hq]
      ring
    · simp only [w0, w1, w2]
      rw [indicator_of_notMem (by simpa using h), indicator_of_notMem (fun h2 => h (mem_Iio.1 h2)),
        indicator_of_notMem (fun h2 => h (mem_Iio.1 h2))]
      ring
  have hc : Continuous fun xx => ‖alim RR xx‖ ^ 2 :=
    ((continuous_hor.fun_const_smul _).add (continuous_id.fun_const_smul _)).norm.pow 2
  have hi : Integrable ((Metric.ball (0 : E3) RR).indicator (fun xx => ‖alim RR xx‖ ^ 2)) :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
      ((hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) RR)).mono_set
        Metric.ball_subset_closedBall)
  rw [← integral_indicator Metric.isOpen_ball.measurableSet, h1, integral_radial3 (by rw [← h1]; exact hi)]
  have h2 : ∫ rr in Ioi (0 : ℝ), (rr ^ 2 * w0 rr + rr ^ 4 * w1 rr / 3 + rr ^ 6 * w2 rr / 5)
      = ∫ rr in (0 : ℝ)..RR, qq ^ 2 * (8 / 9) * rr ^ 4 := by
    rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo, ← Ioi_inter_Iio,
      ← setIntegral_indicator measurableSet_Iio]
    refine setIntegral_congr_fun measurableSet_Ioi fun rr _ => ?_
    by_cases h : rr ∈ Iio RR
    · simp only [w0, w1, w2, indicator_of_mem h]; ring
    · simp only [w0, w1, w2, indicator_of_notMem h]; ring
  rw [h2, intervalIntegral.integral_const_mul, integral_pow, hq]
  norm_num
  field_simp
  ring

private lemma measurable_aout : Measurable aout := by
  have ht : Measurable tq := (contDiff_tq (nn := 0)).continuous.measurable
  have hs : Measurable sq := (contDiff_sq (nn := 0)).continuous.measurable
  have hp : Measurable pw := measurable_id.pow_const _
  have hp1 : Measurable pw1 := (measurable_id.pow_const _).const_mul _
  exact (((hp.comp ht).const_mul 2).smul continuous_hor.measurable).add
    (((hs.mul (hp1.comp ht)).const_mul 2).smul measurable_id)

private lemma energy_out {RR : ℝ} (hR : 0 < RR) :
    IntegrableOn (fun xx => ‖aout xx‖ ^ 2) (Metric.ball (0 : E3) RR)ᶜ ∧
    ∫ xx in (Metric.ball (0 : E3) RR)ᶜ, ‖aout xx‖ ^ 2 = 64 * Real.pi / 15 / RR := by
  let w0 : ℝ → ℝ := (Ici RR).indicator fun rr => (rr ^ 4)⁻¹
  let w1 : ℝ → ℝ := (Ici RR).indicator fun rr => 2 * (rr ^ 6)⁻¹
  let w2 : ℝ → ℝ := (Ici RR).indicator fun rr => -3 * (rr ^ 8)⁻¹
  have hm : MeasurableSet (Metric.ball (0 : E3) RR)ᶜ := Metric.isOpen_ball.measurableSet.compl
  have h0 : ∀ xx : E3, RR ≤ ‖xx‖ → ‖aout xx‖ ^ 2
      = (‖xx‖ ^ 4)⁻¹ + 2 * (‖xx‖ ^ 6)⁻¹ * xx 2 ^ 2 + -3 * (‖xx‖ ^ 8)⁻¹ * xx 2 ^ 4 := fun xx h => by
    have hx : 0 < ‖xx‖ := hR.trans_le h
    rw [aout, norm_comb_sq, tq_eq, pw_sq hx, pw1_sq hx, sq_eq_sub]
    field_simp
    ring
  have h1 : (Metric.ball (0 : E3) RR)ᶜ.indicator (fun xx => ‖aout xx‖ ^ 2)
      = fun xx => w0 ‖xx‖ + w1 ‖xx‖ * xx 2 ^ 2 + w2 ‖xx‖ * xx 2 ^ 4 := by
    funext xx
    by_cases h : RR ≤ ‖xx‖
    · simp only [w0, w1, w2]
      rw [indicator_of_mem (by simpa using h), indicator_of_mem (mem_Ici.2 h), indicator_of_mem (mem_Ici.2 h),
        indicator_of_mem (mem_Ici.2 h), h0 xx h]
    · simp only [w0, w1, w2]
      rw [indicator_of_notMem (by simpa using h), indicator_of_notMem (fun h2 => h (mem_Ici.1 h2)),
        indicator_of_notMem (fun h2 => h (mem_Ici.1 h2)), indicator_of_notMem (fun h2 => h (mem_Ici.1 h2))]
      ring
  obtain ⟨j1, j2⟩ := integral_Ioi_inv_pow hR 0
  simp only [zero_add, Nat.cast_zero, inv_one, one_mul, pow_one] at j1 j2
  have hg : Integrable fun xx : E3 => (Ici RR).indicator (fun rr => 3 * (rr ^ 4)⁻¹) ‖xx‖ := by
    rw [integrable_fun_norm_addHaar (volume : Measure E3)
      (f := (Ici RR).indicator (fun rr => 3 * (rr ^ 4)⁻¹)), finrank_E3]
    have h2 : Integrable ((Ici RR).indicator fun rr : ℝ => 3 * (rr ^ 2)⁻¹) :=
      (integrable_indicator_iff measurableSet_Ici).2 ((integrableOn_Ici_iff_integrableOn_Ioi enorm_ne_top).2 (j1.const_mul 3))
    refine h2.integrableOn.congr_fun (fun rr hr => ?_) measurableSet_Ioi
    have hr0 : 0 < rr := hr
    by_cases h : rr ∈ Ici RR
    · simp only [indicator_of_mem h, smul_eq_mul]; field_simp
    · simp only [indicator_of_notMem h, smul_zero]
  have hi : Integrable ((Metric.ball (0 : E3) RR)ᶜ.indicator (fun xx => ‖aout xx‖ ^ 2)) := by
    refine hg.mono' (((measurable_aout.norm.pow_const 2).indicator hm).aestronglyMeasurable)
      (ae_of_all _ fun xx => ?_)
    by_cases h : RR ≤ ‖xx‖
    · have hx : 0 < ‖xx‖ := hR.trans_le h
      rw [indicator_of_mem (by simpa using h), indicator_of_mem (mem_Ici.2 h),
        Real.norm_of_nonneg (by positivity), h0 xx h]
      have h3 : xx 2 ^ 2 ≤ ‖xx‖ ^ 2 := by
        rw [norm_sq_E3]; nlinarith [sq_nonneg (xx 0), sq_nonneg (xx 1)]
      have h4 : 2 * (‖xx‖ ^ 6)⁻¹ * xx 2 ^ 2 ≤ 2 * (‖xx‖ ^ 6)⁻¹ * ‖xx‖ ^ 2 := by gcongr
      have h5 : 2 * (‖xx‖ ^ 6)⁻¹ * ‖xx‖ ^ 2 = 2 * (‖xx‖ ^ 4)⁻¹ := by field_simp
      have h6 : 0 ≤ 3 * (‖xx‖ ^ 8)⁻¹ * xx 2 ^ 4 := by positivity
      linarith
    · rw [indicator_of_notMem (by simpa using h), indicator_of_notMem (fun h2 => h (mem_Ici.1 h2)), norm_zero]
  refine ⟨(integrable_indicator_iff hm).1 hi, ?_⟩
  rw [← integral_indicator hm, h1, integral_radial3 (by rw [← h1]; exact hi)]
  have h2 : ∫ rr in Ioi (0 : ℝ), (rr ^ 2 * w0 rr + rr ^ 4 * w1 rr / 3 + rr ^ 6 * w2 rr / 5)
      = ∫ rr in Ioi RR, 16 / 15 * (rr ^ 2)⁻¹ := by
    rw [← integral_Ici_eq_integral_Ioi (x := RR), ← inter_eq_right.2 (Ici_subset_Ioi.2 hR),
      ← setIntegral_indicator measurableSet_Ici]
    refine setIntegral_congr_fun measurableSet_Ioi fun rr hr => ?_
    have hr0 : 0 < rr := hr
    by_cases h : rr ∈ Ici RR
    · simp only [w0, w1, w2, indicator_of_mem h]; field_simp; ring
    · simp only [w0, w1, w2, indicator_of_notMem h]; ring
  rw [h2, integral_const_mul, j2]
  field_simp
  ring

/-! ### The energy of the trial fields -/

private lemma log_cc {RR LL : ℝ} (hL : 0 ≤ LL) :
    Real.log ((RR ^ 2 + cc LL) / cc LL) ≤ Real.log (1 + 2 * RR ^ 2) + 2 * LL := by
  have h0 := cc_pos LL
  have h1 : 1 ≤ Real.exp (2 * LL) := Real.one_le_exp (by linarith)
  have h2 : Real.exp (2 * LL) * cc LL = 1 / 2 := by
    rw [cc, mul_div_assoc', ← Real.exp_add]; simp
  have h3 : (RR ^ 2 + cc LL) / cc LL = 1 + 2 * RR ^ 2 * Real.exp (2 * LL) := by
    rw [div_eq_iff h0.ne']
    linear_combination (-(2 * RR ^ 2)) * h2
  have h4 : 1 + 2 * RR ^ 2 * Real.exp (2 * LL) ≤ (1 + 2 * RR ^ 2) * Real.exp (2 * LL) := by linarith
  calc _ ≤ Real.log ((1 + 2 * RR ^ 2) * Real.exp (2 * LL)) := by
        rw [h3]; exact Real.log_le_log (by positivity) h4
    _ = _ := by rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]

private lemma norm_add_sq_young (aa bb : E3) {NN : ℝ} (hN : 0 < NN) :
    ‖aa + bb‖ ^ 2 ≤ (1 + NN⁻¹) * ‖aa‖ ^ 2 + (1 + NN) * ‖bb‖ ^ 2 := by
  have h1 : ‖aa + bb‖ ^ 2 ≤ (‖aa‖ + ‖bb‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have h2 : 0 ≤ NN⁻¹ * (‖aa‖ - NN * ‖bb‖) ^ 2 := by positivity
  have h3 : NN⁻¹ * (‖aa‖ - NN * ‖bb‖) ^ 2 = NN⁻¹ * ‖aa‖ ^ 2 - 2 * ‖aa‖ * ‖bb‖ + NN * ‖bb‖ ^ 2 := by
    field_simp; ring
  linarith [h3 ▸ h2]

private lemma integrableOn_aq {RR kk LL : ℝ} (hR : 0 < RR) (hk : 4 ≤ kk * RR ^ 2) (hk0 : 0 < kk) :
    IntegrableOn (fun xx => ‖aq RR kk LL xx‖ ^ 2) (Metric.ball (0 : E3) RR) := by
  obtain ⟨MM, hM⟩ := aq_bound hR
  have hfin : (volume : Measure E3) (Metric.ball 0 RR) ≠ ⊤ := measure_ball_lt_top.ne
  refine Integrable.mono' (g := fun _ => MM ^ 2) (integrableOn_const hfin)
    ((measurable_aq RR kk LL).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with xx hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM kk LL hk hk0 xx hx) 2

private lemma energy_step {RR : ℝ} (hR : 0 < RR) : ∃ KK : ℝ, ∀ kk NN : ℝ, 4 ≤ kk * RR ^ 2 → 0 < kk → 1 ≤ NN →
    ∫ xx in Metric.ball (0 : E3) RR, ‖aq RR kk (NN ^ 2) xx + bq RR kk (NN ^ 2) xx‖ ^ 2
      ≤ (1 + NN⁻¹) * (∫ xx in Metric.ball (0 : E3) RR, ‖aq RR kk (NN ^ 2) xx‖ ^ 2) + KK * NN⁻¹ := by
  obtain ⟨DD, hD0, hD⟩ := bq_bound hR
  set qq := Real.log (1 + 2 * RR ^ 2) with hq
  have hq0 : 0 ≤ qq := Real.log_nonneg (by nlinarith [sq_nonneg RR])
  refine ⟨16 * DD * RR * (qq + 2), fun kk NN hk hk0 hN => ?_⟩
  have hN0 : 0 < NN := by linarith
  have hL : 0 < NN ^ 2 := by positivity
  have hc := cc_pos (NN ^ 2)
  have i1 := (integrableOn_aq (LL := NN ^ 2) hR hk hk0).const_mul (1 + NN⁻¹)
  have i2 := ((integrableOn_axis (RR := RR) hc).const_mul (DD / (NN ^ 2) ^ 2)).const_mul (1 + NN)
  have h1 : ∫ xx in Metric.ball (0 : E3) RR, ‖aq RR kk (NN ^ 2) xx + bq RR kk (NN ^ 2) xx‖ ^ 2
      ≤ ∫ xx in Metric.ball (0 : E3) RR, ((1 + NN⁻¹) * ‖aq RR kk (NN ^ 2) xx‖ ^ 2
        + (1 + NN) * (DD / (NN ^ 2) ^ 2 * (sq xx + cc (NN ^ 2))⁻¹)) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun xx => by positivity) (Integrable.fun_add i1 i2) ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with xx hx
    refine (norm_add_sq_young _ _ hN0).trans (add_le_add_right ?_ _)
    exact mul_le_mul_of_nonneg_left (hD kk _ hL xx hx) (by linarith)
  refine h1.trans ?_
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]
  refine add_le_add_right ?_ _
  have h2 := (axis_bound hR hc).trans (mul_le_mul_of_nonneg_left (log_cc (RR := RR) hL.le) (by positivity))
  rw [← hq] at h2
  have h3 : qq + 2 * NN ^ 2 ≤ (qq + 2) * NN ^ 2 := by nlinarith [mul_nonneg hq0 (sub_nonneg.2 (one_le_pow₀ hN (n := 2)))]
  calc _ ≤ (2 * NN) * (DD / (NN ^ 2) ^ 2 * (8 * RR * ((qq + 2) * NN ^ 2))) := by
        refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)) ?_ (by positivity)
        · exact mul_le_mul_of_nonneg_left h3 (by positivity)
        · exact mul_nonneg (by positivity) (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun xx _ => by
            have := sq_nonneg' xx
            exact inv_nonneg.2 (by linarith))
    _ = _ := by field_simp; ring

private lemma energy_total {RR : ℝ} (hR : 0 < RR) {kk NN : ℝ} (hk : 4 ≤ kk * RR ^ 2) (hk0 : 0 < kk) (hN : 0 < NN) :
    ∫ xx, ‖aq RR kk NN xx + bq RR kk NN xx‖ ^ 2
      = (∫ xx in Metric.ball (0 : E3) RR, ‖aq RR kk NN xx + bq RR kk NN xx‖ ^ 2) + 64 * Real.pi / 15 / RR := by
  obtain ⟨o1, o2⟩ := energy_out hR
  have hm : MeasurableSet (Metric.ball (0 : E3) RR) := Metric.isOpen_ball.measurableSet
  have hcd : ContDiff ℝ 1 fun yy => sq yy * (1 * prof RR kk NN yy) :=
    contDiff_sq.mul (contDiff_const.mul ((contDiff_prof hR hk hk0 hN).of_le (by norm_num)))
  have hc : Continuous fun xx => ‖aq RR kk NN xx + bq RR kk NN xx‖ ^ 2 := by
    have h1 := continuous_gradient hcd
    have h2 : (∇ fun yy => sq yy * (1 * prof RR kk NN yy)) = fun xx => aq RR kk NN xx + bq RR kk NN xx := by
      funext xx
      rw [gradient_flux hR hk hk0 hN, one_smul]
    rw [h2] at h1
    exact h1.norm.pow 2
  have h3 : ∀ xx ∈ (Metric.ball (0 : E3) RR)ᶜ, ‖aout xx‖ ^ 2 = ‖aq RR kk NN xx + bq RR kk NN xx‖ ^ 2 :=
    fun xx hx => by rw [grad_out hk0 hx hR]
  have i1 : IntegrableOn (fun xx => ‖aq RR kk NN xx + bq RR kk NN xx‖ ^ 2) (Metric.ball (0 : E3) RR) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) RR)).mono_set
      Metric.ball_subset_closedBall
  have i2 : IntegrableOn (fun xx => ‖aq RR kk NN xx + bq RR kk NN xx‖ ^ 2) (Metric.ball (0 : E3) RR)ᶜ :=
    o1.congr_fun h3 hm.compl
  have i3 : Integrable fun xx => ‖aq RR kk NN xx + bq RR kk NN xx‖ ^ 2 := by
    rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : E3) RR)]
    exact i1.union i2
  rw [← integral_add_compl hm i3, ← o2, setIntegral_congr_fun hm.compl h3]

private lemma tendsto_energy {RR : ℝ} (hR : 0 < RR) :
    Tendsto (fun nn : ℕ => ∫ xx in Metric.ball (0 : E3) RR,
      ‖aq RR (4 * ((nn : ℝ) + 1) / RR ^ 2) (((nn : ℝ) + 1) ^ 2) xx‖ ^ 2) atTop (𝓝 (32 * Real.pi / 45 / RR)) := by
  obtain ⟨MM, hM⟩ := aq_bound hR
  have hN : Tendsto (fun nn : ℕ => (nn : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hk : Tendsto (fun nn : ℕ => 4 * ((nn : ℝ) + 1) / RR ^ 2) atTop atTop :=
    (hN.const_mul_atTop (by norm_num)).atTop_div_const (by positivity)
  have hL : Tendsto (fun nn : ℕ => ((nn : ℝ) + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hN
  haveI : IsFiniteMeasure ((volume : Measure E3).restrict (Metric.ball 0 RR)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  rw [← energy_in hR]
  refine tendsto_integral_of_dominated_convergence (fun _ => MM ^ 2)
    (fun nn => ((measurable_aq _ _ _).norm.pow_const 2).aestronglyMeasurable) (integrable_const _)
    (fun nn => ?_) ?_
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with xx hx
    rw [Real.norm_of_nonneg (by positivity)]
    refine pow_le_pow_left₀ (norm_nonneg _) (hM _ _ ?_ (by positivity) xx hx) 2
    rw [div_mul_cancel₀ _ (by positivity)]
    linarith [(Nat.cast_nonneg nn : (0 : ℝ) ≤ nn)]
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, ae_restrict_of_ae sq_ae_pos] with xx hx hs
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [aq_tendsto hk hL hs hx] with nn hn
    rw [hn]

private lemma prof_far {RR kk LL : ℝ} (hk0 : 0 < kk) {xx : E3} (hx : √(RR ^ 2 - kk⁻¹) < ‖xx‖) :
    prof RR kk LL xx = pw (tq xx) := by
  have h1 : RR ^ 2 - kk⁻¹ < tq xx := by
    rw [tq_eq]; exact Real.lt_sq_of_sqrt_lt hx
  have h2 : kk * (RR ^ 2 - tq xx) ≤ 1 := by
    have h3 : RR ^ 2 - tq xx ≤ kk⁻¹ := by linarith
    calc _ ≤ kk * kk⁻¹ := mul_le_mul_of_nonneg_left h3 hk0.le
      _ = 1 := mul_inv_cancel₀ hk0.ne'
  rw [prof, Gp, Vp, th_zero h2]; ring

/-- The constant `224π/45` is kinematically sharp on the ball: for every `ε > 0` there is a continuous field of a
current in the ball of radius `R` whose external field is a pure zonal dipole with coefficient `g`, with
`∫_{ℝ³} |∇ψ|² < (224π/45) a⁶ g²/R + ε`. -/
theorem exists_dipole_sharp {mu0 aa RR gg ep : ℝ} (hmu : 0 < mu0) (ha : 0 < aa) (hR : 0 < RR) (hep : 0 < ep) :
    ∃ JJ BB : E3 → E3, MemLp JJ 2 (volume.restrict (Metric.ball 0 RR)) ∧ Continuous BB ∧
      (∃ CC R0 : ℝ, 0 < R0 ∧ ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3) ∧
      IsFieldOf mu0 (Metric.ball 0 RR) JJ BB ∧
      HasGaussCoefficient (Metric.ball 0 RR) BB aa 1 (zonalPoly 1) gg ∧
      (∀ ll, 2 ≤ ll → HasGaussCoefficient (Metric.ball 0 RR) BB aa ll (zonalPoly ll) 0) ∧
      ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2 < 224 * Real.pi / 45 * (aa ^ 6 * gg ^ 2 / RR) + ep := by
  set mm : ℝ := aa ^ 3 * gg with hmm
  obtain ⟨KK, hK⟩ := energy_step hR
  have hinv : Tendsto (fun nn : ℕ => ((nn : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim := ((((hinv.const_add 1).mul (tendsto_energy hR)).add (hinv.const_mul KK)).add_const
    (64 * Real.pi / 15 / RR)).const_mul (mm ^ 2)
  have hval : mm ^ 2 * ((1 + 0) * (32 * Real.pi / 45 / RR) + KK * 0 + 64 * Real.pi / 15 / RR)
      < 224 * Real.pi / 45 * (aa ^ 6 * gg ^ 2 / RR) + ep := by
    have h1 : mm ^ 2 * ((1 + 0) * (32 * Real.pi / 45 / RR) + KK * 0 + 64 * Real.pi / 15 / RR)
        = 224 * Real.pi / 45 * (aa ^ 6 * gg ^ 2 / RR) := by
      rw [hmm]; field_simp; ring
    linarith
  obtain ⟨nn, hn⟩ := (hlim.eventually_lt_const hval).exists
  set NN : ℝ := (nn : ℝ) + 1 with hNN
  have hN1 : 1 ≤ NN := by rw [hNN]; linarith [(Nat.cast_nonneg nn : (0 : ℝ) ≤ nn)]
  have hN0 : 0 < NN := by linarith
  set kk : ℝ := 4 * NN / RR ^ 2 with hkk
  have hk0 : 0 < kk := by positivity
  have hk : 4 ≤ kk * RR ^ 2 := by rw [hkk, div_mul_cancel₀ _ (by positivity)]; linarith
  have hL : 0 < NN ^ 2 := by positivity
  have hkR : kk⁻¹ < RR ^ 2 := by
    rw [inv_lt_iff_one_lt_mul₀ hk0]; linarith
  have h1 : 0 < √(RR ^ 2 - kk⁻¹) := Real.sqrt_pos.2 (by linarith)
  have h2 : √(RR ^ 2 - kk⁻¹) < RR := by
    rw [Real.sqrt_lt' hR]; linarith [inv_pos.2 hk0]
  obtain ⟨JJ, BB, b1, b2, b3, b4, b5, b6, b7⟩ := field_of_profile (gg := gg) (aa := aa) hmu h1 h2
    (hh := fun xx => mm * prof RR kk (NN ^ 2) xx) (contDiff_const.mul (contDiff_prof hR hk hk0 hL))
    (fun tt xx => by rw [prof_rotZ]) (fun xx hx => by rw [prof_far hk0 hx])
  refine ⟨JJ, BB, b1, b2, b3, b4, b5, b6, ?_⟩
  have h3 : ∀ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2
      = mm ^ 2 * ‖aq RR kk (NN ^ 2) xx + bq RR kk (NN ^ 2) xx‖ ^ 2 := fun xx => by
    rw [b7, gradient_flux hR hk hk0 hL, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [h3]
  rw [integral_const_mul, energy_total hR hk hk0 hL]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (sq_nonneg mm)) hn
  linarith [hK kk NN hk hk0 hN1]

end DynamoLaws
