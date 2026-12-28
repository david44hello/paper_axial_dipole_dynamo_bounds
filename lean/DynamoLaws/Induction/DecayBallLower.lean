-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Basic
public import DynamoLaws.Riesz.BiotSavart
public import DynamoLaws.Riesz.BiotSavartSymm
public import DynamoLaws.Riesz.TalentiProof
public import DynamoLaws.Gubbins.Radial
public import DynamoLaws.Gubbins.Triaxial
public import DynamoLaws.Induction.RadialEigenvalue
public import DynamoLaws.Induction.NonaxisymmetricField
public import DynamoLaws.Induction.WeakGradient
public import DynamoLaws.Induction.Average

/-!
# The free-decay bound for currents in a ball
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal NNReal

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

open scoped ContDiff

private lemma curl_eq_zero_of_notMem {BB : E3 → E3} {xx : E3} (hx : xx ∉ tsupport BB) :
    curl BB xx = 0 := by
  have h : fderiv ℝ BB xx = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  refine ext_E3 ?_ ?_ ?_ <;> simp [curl_0, curl_1, curl_2, h]

private lemma hasCompactSupport_curl {BB : E3 → E3} (hs : HasCompactSupport BB) :
    HasCompactSupport (curl BB) :=
  HasCompactSupport.of_support_subset_isCompact hs fun xx hx => by
    by_contra h
    exact hx (curl_eq_zero_of_notMem h)

private lemma contDiff_one {FF : Type*} [NormedAddCommGroup FF] [NormedSpace ℝ FF] {ff : E3 → FF}
    (hf : ContDiff ℝ ∞ ff) : ContDiff ℝ 1 ff := hf.of_le (by exact_mod_cast le_top)

private lemma snd_symm {FF : Type*} [NormedAddCommGroup FF] [NormedSpace ℝ FF] {gg : E3 → FF}
    (hg : ContDiff ℝ ∞ gg) (xx uu vv : E3) :
    fderiv ℝ (fderiv ℝ gg) xx uu vv = fderiv ℝ (fderiv ℝ gg) xx vv uu :=
  (hg.contDiffAt.isSymmSndFDerivAt (by simp)) uu vv

private lemma contDiff_fderiv {FF : Type*} [NormedAddCommGroup FF] [NormedSpace ℝ FF] {gg : E3 → FF}
    (hg : ContDiff ℝ ∞ gg) : ContDiff ℝ ∞ (fderiv ℝ gg) := hg.fderiv_right (m := ∞) (by simp)

private lemma fderiv_partial {FF : Type*} [NormedAddCommGroup FF] [NormedSpace ℝ FF] {gg : E3 → FF}
    (hg : ContDiff ℝ ∞ gg) (xx uu vv : E3) :
    fderiv ℝ (fun yy => fderiv ℝ gg yy uu) xx vv = fderiv ℝ (fderiv ℝ gg) xx vv uu := by
  have h1 := (ContinuousLinearMap.apply ℝ FF uu).hasFDerivAt.comp xx
    ((contDiff_one (contDiff_fderiv hg)).differentiable one_ne_zero xx).hasFDerivAt
  have h2 : fderiv ℝ (fun yy => fderiv ℝ gg yy uu) xx = _ := h1.fderiv
  rw [h2]; rfl

private lemma fderiv_partial_symm {FF : Type*} [NormedAddCommGroup FF] [NormedSpace ℝ FF] {gg : E3 → FF}
    (hg : ContDiff ℝ ∞ gg) (xx uu vv : E3) :
    fderiv ℝ (fun yy => fderiv ℝ gg yy uu) xx vv = fderiv ℝ (fun yy => fderiv ℝ gg yy vv) xx uu := by
  rw [fderiv_partial hg, fderiv_partial hg, snd_symm hg]

private lemma contDiff_partial {FF : Type*} [NormedAddCommGroup FF] [NormedSpace ℝ FF] {gg : E3 → FF}
    (hg : ContDiff ℝ ∞ gg) (uu : E3) : ContDiff ℝ ∞ fun yy => fderiv ℝ gg yy uu :=
  (contDiff_fderiv hg).clm_apply contDiff_const

private lemma fderiv_co {VV : E3 → E3} (hV : ContDiff ℝ ∞ VV) (ii : Fin 3) (xx vv : E3) :
    fderiv ℝ (fun yy => VV yy ii) xx vv = fderiv ℝ VV xx vv ii := by
  rw [(hasFDerivAt_co ((contDiff_one hV).differentiable one_ne_zero xx) ii).fderiv]; rfl

private lemma contDiff_curl {MM : E3 → E3} (hM : ContDiff ℝ ∞ MM) : ContDiff ℝ ∞ (curl MM) := by
  have h1 := fun vv ii => contDiff_euclidean.1 (contDiff_partial hM vv) ii
  refine contDiff_euclidean.2 fun ii => ?_
  fin_cases ii
  · exact (h1 (basisVec 1) 2).sub (h1 (basisVec 2) 1)
  · exact (h1 (basisVec 2) 0).sub (h1 (basisVec 0) 2)
  · exact (h1 (basisVec 0) 1).sub (h1 (basisVec 1) 0)

/-- Derivatives commute with the curl. -/
private lemma fderiv_curl {MM : E3 → E3} (hM : ContDiff ℝ ∞ MM) (xx vv : E3) :
    fderiv ℝ (curl MM) xx vv = curl (fun yy => fderiv ℝ MM yy vv) xx := by
  have h1 : ∀ uu, DifferentiableAt ℝ (fun yy => fderiv ℝ MM yy uu) xx := fun uu =>
    (contDiff_one (contDiff_partial hM uu)).differentiable one_ne_zero xx
  have h2 : ∀ (u1 u2 : E3) (i1 i2 : Fin 3),
      fderiv ℝ (fun yy => fderiv ℝ MM yy u1 i1 - fderiv ℝ MM yy u2 i2) xx vv
        = fderiv ℝ (fun yy => fderiv ℝ MM yy vv) xx u1 i1
          - fderiv ℝ (fun yy => fderiv ℝ MM yy vv) xx u2 i2 := fun u1 u2 i1 i2 => by
    rw [((hasFDerivAt_co (h1 u1) i1).fun_sub (hasFDerivAt_co (h1 u2) i2)).fderiv,
      ← fderiv_partial_symm hM xx u1 vv, ← fderiv_partial_symm hM xx u2 vv]
    rfl
  refine ext_E3 ?_ ?_ ?_
  · rw [← fderiv_co (contDiff_curl hM) 0]; exact h2 _ _ _ _
  · rw [← fderiv_co (contDiff_curl hM) 1]; exact h2 _ _ _ _
  · rw [← fderiv_co (contDiff_curl hM) 2]; exact h2 _ _ _ _

private lemma contDiff_gradient {gg : E3 → ℝ} (hg : ContDiff ℝ ∞ gg) : ContDiff ℝ ∞ (∇ gg) :=
  (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (contDiff_fderiv hg)

private lemma hasCompactSupport_gradient {gg : E3 → ℝ} (hs : HasCompactSupport gg) :
    HasCompactSupport (∇ gg) :=
  (hs.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E3).symm) (map_zero _)

/-- The curl of a gradient vanishes. -/
private lemma curl_gradient {gg : E3 → ℝ} (hg : ContDiff ℝ ∞ gg) (xx : E3) : curl (∇ gg) xx = 0 := by
  have h1 : ∀ (ii : Fin 3) (vv : E3), fderiv ℝ (∇ gg) xx vv ii
      = fderiv ℝ (fderiv ℝ gg) xx vv (basisVec ii) := fun ii vv => by
    rw [← fderiv_co (contDiff_gradient hg) ii, ← fderiv_partial hg]
    simp only [grad_co]
  refine ext_E3 ?_ ?_ ?_
  · rw [curl_0, h1, h1, snd_symm hg]; simp
  · rw [curl_1, h1, h1, snd_symm hg]; simp
  · rw [curl_2, h1, h1, snd_symm hg]; simp

/-- Curls of compactly supported fields are orthogonal to gradients. -/
private lemma integral_curl_gradient {MM : E3 → E3} (hM : ContDiff ℝ ∞ MM) (hs : HasCompactSupport MM)
    {ph : E3 → ℝ} (hp : ContDiff ℝ ∞ ph) : ∫ xx, ⟪curl MM xx, ∇ ph xx⟫ = 0 := by
  have hG := contDiff_one (contDiff_gradient hp)
  have hM1 := contDiff_one hM
  have hcd : ContDiff ℝ 1 fun yy => cross (MM yy) (∇ ph yy) := by
    have hp := contDiff_euclidean.1 hM1
    have hb := contDiff_euclidean.1 hG
    refine contDiff_euclidean.2 fun ii => ?_
    fin_cases ii
    · exact ((hp 1).mul (hb 2)).sub ((hp 2).mul (hb 1))
    · exact ((hp 2).mul (hb 0)).sub ((hp 0).mul (hb 2))
    · exact ((hp 0).mul (hb 1)).sub ((hp 1).mul (hb 0))
  have hcc : HasCompactSupport fun yy => cross (MM yy) (∇ ph yy) :=
    hs.mono fun xx hx => by
      contrapose! hx
      have h0 : MM xx = 0 := by simpa using hx
      simp [h0, cross_zero_left]
  have h1 := integral_dive hcd hcc
  simp only [dive_cross (hM1.differentiable one_ne_zero _) (hG.differentiable one_ne_zero _),
    curl_gradient hp, inner_zero_left, sub_zero] at h1
  rw [← h1]
  exact integral_congr_ae (ae_of_all _ fun xx => real_inner_comm _ _)

private lemma integrable_inner_of {mm : Measure E3} {uu vv : E3 → E3} (hu : MemLp uu 2 mm) (hv : MemLp vv 2 mm) :
    Integrable (fun xx => ⟪uu xx, vv xx⟫) mm := by
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hu.toLp uu) (hv.toLp vv)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with xx h1 h2
  rw [h1, h2]

/-! ### A radial cut-off -/

private def bump14 : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def cutoff (RR : ℝ) (xx : E3) : ℝ := bump14 (‖xx‖ ^ 2 / RR ^ 2)

private def cutoffCoeff (RR : ℝ) (xx : E3) : ℝ :=
  deriv bump14 (‖xx‖ ^ 2 / RR ^ 2) * (2 / RR ^ 2)

private lemma cutoff_nonneg (RR : ℝ) (xx : E3) : 0 ≤ cutoff RR xx := bump14.nonneg

private lemma cutoff_le_one (RR : ℝ) (xx : E3) : cutoff RR xx ≤ 1 := bump14.le_one

private lemma cutoff_eq_one {RR : ℝ} (hR : 0 < RR) {xx : E3} (hx : ‖xx‖ ≤ RR) :
    cutoff RR xx = 1 := by
  apply bump14.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change ‖xx‖ ^ 2 / RR ^ 2 ≤ 1
  rw [div_le_one (pow_pos hR 2)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

private lemma cutoff_eq_zero {RR : ℝ} (hR : 0 < RR) {xx : E3} (hx : 2 * RR ≤ ‖xx‖) :
    cutoff RR xx = 0 := by
  apply bump14.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change 4 ≤ ‖xx‖ ^ 2 / RR ^ 2
  rw [le_div_iff₀ (pow_pos hR 2)]
  have h1 : (2 * RR) ^ 2 ≤ ‖xx‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
  linarith

private lemma deriv_bump14_eq_zero_of_lt {uu : ℝ} (h0 : 0 ≤ uu) (h1 : uu < 1) :
    deriv bump14 uu = 0 := by
  have hev : (bump14 : ℝ → ℝ) =ᶠ[𝓝 uu] fun _ => (1 : ℝ) := by
    refine Filter.eventuallyEq_of_mem
      (Metric.isOpen_ball.mem_nhds (show uu ∈ Metric.ball (0 : ℝ) 1 by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)) ?_
    intro t ht
    exact bump14.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
  rw [hev.deriv_eq, deriv_const]

private lemma deriv_bump14_eq_zero_of_gt {uu : ℝ} (h4 : 4 < uu) :
    deriv bump14 uu = 0 := by
  have hev : (bump14 : ℝ → ℝ) =ᶠ[𝓝 uu] fun _ => (0 : ℝ) := by
    refine Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds h4) ?_
    intro t ht
    apply bump14.zero_of_le_dist
    simp only [dist_zero_right, dist_zero_left, Real.norm_eq_abs,
      abs_of_pos (lt_trans (by norm_num) ht)]
    exact le_of_lt ht
  rw [hev.deriv_eq, deriv_const]

private lemma cutoffCoeff_eq_zero_of_lt {RR : ℝ} (hR : 0 < RR) {xx : E3} (hx : ‖xx‖ < RR) :
    cutoffCoeff RR xx = 0 := by
  unfold cutoffCoeff
  have hlt : ‖xx‖ ^ 2 / RR ^ 2 < 1 := by
    rw [div_lt_one (pow_pos hR 2)]
    exact pow_lt_pow_left₀ hx (norm_nonneg _) (by norm_num)
  rw [deriv_bump14_eq_zero_of_lt (by positivity) hlt, zero_mul]

private lemma tendsto_nat_add_one_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_ge b
  exact ⟨N, fun n hn => by
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith⟩

private lemma deriv_bump14_eq_zero_of_ge {uu : ℝ} (h4 : 4 ≤ uu) :
    deriv bump14 uu = 0 := by
  rcases eq_or_lt_of_le h4 with rfl | hgt
  · have hcont : Continuous (deriv bump14) :=
      (bump14.contDiff (n := 1)).continuous_deriv (by simp)
    have hlim : Tendsto (fun n : ℕ => deriv bump14 (4 + 1 / ((n : ℝ) + 1)))
        atTop (𝓝 (deriv bump14 4)) := by
      have harg : Tendsto (fun n : ℕ => (4 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 4) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := (4 : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_nat_add_one_atTop)
      exact (hcont.tendsto 4).comp harg
    have hlim0 : Tendsto (fun n : ℕ => deriv bump14 (4 + 1 / ((n : ℝ) + 1)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n => (deriv_bump14_eq_zero_of_gt (by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)).symm
    exact tendsto_nhds_unique hlim hlim0
  · exact deriv_bump14_eq_zero_of_gt hgt

private lemma cutoffCoeff_eq_zero_of_gt {RR : ℝ} (hR : 0 < RR) {xx : E3} (hx : 2 * RR < ‖xx‖) :
    cutoffCoeff RR xx = 0 := by
  unfold cutoffCoeff
  have hgt : 4 < ‖xx‖ ^ 2 / RR ^ 2 := by
    rw [lt_div_iff₀ (pow_pos hR 2)]
    have h1 : (2 * RR) ^ 2 < ‖xx‖ ^ 2 := pow_lt_pow_left₀ hx (by positivity) (by norm_num)
    linarith
  rw [deriv_bump14_eq_zero_of_gt hgt, zero_mul]

private lemma cutoffCoeff_eq_zero_of_ge {RR : ℝ} (hR : 0 < RR) {xx : E3} (hx : 2 * RR ≤ ‖xx‖) :
    cutoffCoeff RR xx = 0 := by
  unfold cutoffCoeff
  have hge : 4 ≤ ‖xx‖ ^ 2 / RR ^ 2 := by
    rw [le_div_iff₀ (pow_pos hR 2)]
    have h1 : (2 * RR) ^ 2 ≤ ‖xx‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    linarith
  rw [deriv_bump14_eq_zero_of_ge hge, zero_mul]

private lemma exists_bound_deriv_bump14 : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ t : ℝ, |deriv bump14 t| ≤ Cb := by
  have hcont : Continuous (deriv bump14) :=
    (bump14.contDiff (n := 1)).continuous_deriv (by simp)
  rcases (isCompact_closedBall (0 : ℝ) 4).exists_bound_of_continuousOn hcont.continuousOn
    with ⟨Cb, hCb⟩
  refine ⟨max Cb 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Metric.closedBall (0 : ℝ) 4
  · have := hCb t ht
    rw [Real.norm_eq_abs] at this
    exact le_trans this (le_max_left _ _)
  · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht
    have hev : (bump14 : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      refine Filter.eventuallyEq_of_mem
        ((isCompact_closedBall (0 : ℝ) 4).isClosed.isOpen_compl.mem_nhds (by
          rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le]
          exact ht)) ?_
      intro u hu
      apply bump14.zero_of_le_dist
      rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hu
      exact le_of_lt hu
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _

private lemma contDiff_norm_sq_E3 : ContDiff ℝ 1 (fun xx : E3 => ‖xx‖ ^ 2) := by
  have heq : (fun xx : E3 => ‖xx‖ ^ 2) = fun xx =>
      coordCLM 0 xx * coordCLM 0 xx + coordCLM 1 xx * coordCLM 1 xx +
        coordCLM 2 xx * coordCLM 2 xx := by
    funext xx
    rw [norm_sq_E3]
    change xx 0 ^ 2 + xx 1 ^ 2 + xx 2 ^ 2 = xx 0 * xx 0 + xx 1 * xx 1 + xx 2 * xx 2
    ring
  rw [heq]
  exact (((coordCLM 0).contDiff.mul (coordCLM 0).contDiff).add
    ((coordCLM 1).contDiff.mul (coordCLM 1).contDiff)).add
    ((coordCLM 2).contDiff.mul (coordCLM 2).contDiff)

private lemma hasGradientAt_norm_sq_E3 (xx : E3) :
    HasGradientAt (fun yy : E3 => ‖yy‖ ^ 2) ((2 : ℝ) • xx) xx := by
  have heq : (fun yy : E3 => ‖yy‖ ^ 2) = fun yy =>
      coordCLM 0 yy * coordCLM 0 yy + coordCLM 1 yy * coordCLM 1 yy +
        coordCLM 2 yy * coordCLM 2 yy := by
    funext yy
    rw [norm_sq_E3]
    change yy 0 ^ 2 + yy 1 ^ 2 + yy 2 ^ 2 = yy 0 * yy 0 + yy 1 * yy 1 + yy 2 * yy 2
    ring
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have h0 := (coordCLM 0).hasFDerivAt (x := xx) |>.fun_mul ((coordCLM 0).hasFDerivAt (x := xx))
  have h1 := (coordCLM 1).hasFDerivAt (x := xx) |>.fun_mul ((coordCLM 1).hasFDerivAt (x := xx))
  have h2 := (coordCLM 2).hasFDerivAt (x := xx) |>.fun_mul ((coordCLM 2).hasFDerivAt (x := xx))
  convert (h0.fun_add h1).fun_add h2 using 1
  ext vv
  simp [toDual_apply_eq, real_inner_smul_left, inner_E3, coordCLM_apply] <;> ring

private lemma contDiff_cutoff (RR : ℝ) : ContDiff ℝ 1 (cutoff RR) :=
  bump14.contDiff.comp (contDiff_norm_sq_E3.div_const (RR ^ 2))

private lemma continuous_cutoffCoeff (RR : ℝ) : Continuous (cutoffCoeff RR) :=
  (((bump14.contDiff (n := 1)).continuous_deriv (by simp)).comp
    (contDiff_norm_sq_E3.continuous.div_const (RR ^ 2))).mul continuous_const

private lemma hasGradientAt_cutoff (RR : ℝ) (xx : E3) :
    HasGradientAt (cutoff RR) (cutoffCoeff RR xx • xx) xx := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hu : HasFDerivAt (fun yy : E3 => ‖yy‖ ^ 2 / RR ^ 2)
      ((RR ^ 2)⁻¹ • InnerProductSpace.toDual ℝ E3 ((2 : ℝ) • xx)) xx := by
    have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_norm_sq_E3 xx)).const_mul (RR ^ 2)⁻¹
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun yy => by
      simp [div_eq_inv_mul])
  have hb : HasDerivAt bump14 (deriv bump14 (‖xx‖ ^ 2 / RR ^ 2)) (‖xx‖ ^ 2 / RR ^ 2) :=
    ((bump14.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  change HasFDerivAt ((bump14 : ℝ → ℝ) ∘ fun yy : E3 => ‖yy‖ ^ 2 / RR ^ 2)
    (InnerProductSpace.toDual ℝ E3 (cutoffCoeff RR xx • xx)) xx
  convert hb.comp_hasFDerivAt xx hu using 1
  ext vv
  simp [cutoffCoeff, toDual_apply_eq, real_inner_smul_left, div_eq_mul_inv] <;> ring



private lemma eLpNorm_average_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ww : E3 → ℝ} (hw : Continuous ww) (h0 : ∀ tt, 0 ≤ ww tt) (hi : Integrable ww volume)
    (h1 : ∫ tt, ww tt = 1) {gg : E3 → F} (hg : AEStronglyMeasurable gg volume)
    {pp : ℝ≥0∞} (hp : 1 ≤ pp) (hpt : pp ≠ ⊤)
    (hm : AEStronglyMeasurable (fun xx => ∫ tt, ww tt • gg (xx - tt)) volume) :
    eLpNorm (fun xx => ∫ tt, ww tt • gg (xx - tt)) pp volume ≤ eLpNorm gg pp volume := by
  have hp0 : pp ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr1 : 1 ≤ pp.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hpt hp
  have hr0 : 0 < pp.toReal := zero_lt_one.trans_le hr1
  let we : E3 → ℝ≥0∞ := fun tt => ENNReal.ofReal (ww tt)
  have hwe : Measurable we := ENNReal.measurable_ofReal.comp hw.measurable
  have hwe1 : ∫⁻ tt, we tt = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), h1, ENNReal.ofReal_one]
  let nu : Measure E3 := volume.withDensity we
  have hnu : IsProbabilityMeasure nu := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hwe1]⟩
  have hac : nu ≪ volume := withDensity_absolutelyContinuous _ _
  have hgx : ∀ xx : E3, AEStronglyMeasurable (fun tt => gg (xx - tt)) volume := fun xx =>
    hg.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left (volume : Measure E3) xx).quasiMeasurePreserving
  have hpt1 : ∀ xx : E3, ‖∫ tt, ww tt • gg (xx - tt)‖ₑ ^ pp.toReal
      ≤ ∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal := by
    intro xx
    have a1 : ‖∫ tt, ww tt • gg (xx - tt)‖ₑ ≤ ∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun tt => ?_))
      rw [eNorm_smul, Real.eNorm_of_nonneg (h0 tt)]
    have a2 := eLpNorm'_le_eLpNorm'_of_exponent_le zero_lt_one hr1 nu ((hgx xx).mono_ac hac)
    rw [eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm] at a2
    simp only [ENNReal.rpow_one, one_div, inv_one] at a2
    have a3 : ∫⁻ tt, ‖gg (xx - tt)‖ₑ ∂nu = ∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ :=
      lintegral_withDensity_eq_lintegral_mul₀ hwe.aemeasurable (hgx xx).eNorm
    have a4 : ∫⁻ tt, ‖gg (xx - tt)‖ₑ ^ pp.toReal ∂nu
        = ∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal :=
      lintegral_withDensity_eq_lintegral_mul₀ hwe.aemeasurable ((hgx xx).eNorm.pow_const _)
    rw [a3, a4] at a2
    calc ‖∫ tt, ww tt • gg (xx - tt)‖ₑ ^ pp.toReal
        ≤ ((∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal) ^ (pp.toReal)⁻¹) ^ pp.toReal :=
          ENNReal.rpow_le_rpow (a1.trans a2) hr0.le
      _ = _ := ENNReal.rpow_inv_rpow hr0.ne' _
  have hprod : AEMeasurable (Function.uncurry fun (xx tt : E3) => we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal)
      ((volume : Measure E3).prod volume) := by
    have b1 : AEStronglyMeasurable (fun zz : E3 × E3 => gg (zz.1 - zz.2))
        ((volume : Measure E3).prod volume) :=
      hg.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant (volume : Measure E3) volume)
    exact (hwe.comp measurable_snd).aemeasurable.mul (b1.eNorm.pow_const _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∫⁻ xx, ‖∫ tt, ww tt • gg (xx - tt)‖ₑ ^ pp.toReal
      ≤ ∫⁻ xx, ∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal := lintegral_mono hpt1
    _ = ∫⁻ tt, ∫⁻ xx, we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal := lintegral_lintegral_swap hprod
    _ = ∫⁻ tt, we tt * ∫⁻ xx, ‖gg xx‖ₑ ^ pp.toReal := by
        refine lintegral_congr fun tt => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (fun xx => ‖gg xx‖ₑ ^ pp.toReal) tt]
    _ = ∫⁻ xx, ‖gg xx‖ₑ ^ pp.toReal := by
        rw [lintegral_mul_const _ hwe, hwe1, one_mul]



/-- The Pohozaev field `(x·b) b - |b|² x/2`. -/
private def pohField (BB : E3 → E3) (xx : E3) : E3 := ⟪xx, BB xx⟫ • BB xx - (‖BB xx‖ ^ 2 / 2) • xx

private lemma dive_poh {BB : E3 → E3} {xx : E3} (hB : DifferentiableAt ℝ BB xx)
    (hd : dive BB xx = 0) :
    dive (pohField BB) xx = ⟪curl BB xx, cross (BB xx) xx⟫ - ‖BB xx‖ ^ 2 / 2 := by
  have hb := hasFDerivAt_co hB
  have hx := hasFDerivAt_id_co xx
  have hS := (((hx 0).fun_mul (hb 0)).fun_add ((hx 1).fun_mul (hb 1))).fun_add ((hx 2).fun_mul (hb 2))
  have hN := (((hb 0).fun_mul (hb 0)).fun_add ((hb 1).fun_mul (hb 1))).fun_add ((hb 2).fun_mul (hb 2))
  have hc : ∀ yy ii, pohField BB yy ii
      = (yy 0 * BB yy 0 + yy 1 * BB yy 1 + yy 2 * BB yy 2) * BB yy ii
        - (1 / 2 : ℝ) * ((BB yy 0 * BB yy 0 + BB yy 1 * BB yy 1 + BB yy 2 * BB yy 2) * yy ii) := by
    intro yy ii
    simp only [pohField, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_E3, norm_sq_E3]
    ring
  have hh := dive_of (VV := pohField BB) (xx := xx) (fun ii => by
    simp only [hc]
    exact (hS.fun_mul (hb ii)).fun_sub ((hN.fun_mul (hx ii)).const_mul (1 / 2 : ℝ)))
  have hd' : fderiv ℝ BB xx (basisVec 2) 2
      = -(fderiv ℝ BB xx (basisVec 0) 0 + fderiv ℝ BB xx (basisVec 1) 1) := by
    unfold dive at hd; linarith
  rw [hh, inner_E3, norm_sq_E3]
  simp only [curl_0, curl_1, curl_2, cross_0, cross_1, cross_2,
    clm_sub_apply, clm_add_apply, clm_smul_apply,
    ContinuousLinearMap.comp_apply, coordCLM_apply, smul_eq_mul, basisVec_0_0, basisVec_0_1,
    basisVec_0_2, basisVec_1_0, basisVec_1_1, basisVec_1_2, basisVec_2_0, basisVec_2_1,
    basisVec_2_2, hd']
  ring

/-! ### The bound for smooth fields -/

private lemma exists_cutoffCoeff_bound : ∃ CC : ℝ, 0 ≤ CC ∧ ∀ RR : ℝ, 0 < RR → ∀ xx : E3,
    |cutoffCoeff RR xx| * ‖xx‖ ^ 2 ≤ CC := by
  obtain ⟨Cb, hCb, hb⟩ := exists_bound_deriv_bump14
  refine ⟨8 * Cb, by positivity, fun RR hR xx => ?_⟩
  rcases le_or_gt (2 * RR) ‖xx‖ with h | h
  · rw [cutoffCoeff_eq_zero_of_ge hR h]; simpa using hCb
  · have h1 : ‖xx‖ ^ 2 ≤ (2 * RR) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h.le 2
    have h2 : |cutoffCoeff RR xx| ≤ Cb * (2 / RR ^ 2) := by
      rw [cutoffCoeff, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 / RR ^ 2 by positivity)]
      exact mul_le_mul_of_nonneg_right (hb _) (by positivity)
    calc |cutoffCoeff RR xx| * ‖xx‖ ^ 2 ≤ Cb * (2 / RR ^ 2) * (2 * RR) ^ 2 := by gcongr
      _ = 8 * Cb := by field_simp; ring

private lemma abs_inner_poh_le (BB : E3 → E3) (xx : E3) :
    |⟪xx, pohField BB xx⟫| ≤ ‖xx‖ ^ 2 * ‖BB xx‖ ^ 2 := by
  have h1 : ⟪xx, pohField BB xx⟫ = ⟪xx, BB xx⟫ ^ 2 - ‖BB xx‖ ^ 2 / 2 * ‖xx‖ ^ 2 := by
    rw [pohField, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]; ring
  have h2 : ⟪xx, BB xx⟫ ^ 2 ≤ ‖xx‖ ^ 2 * ‖BB xx‖ ^ 2 := by
    rw [← mul_pow]; exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)
  have h3 : 0 ≤ ‖xx‖ ^ 2 * ‖BB xx‖ ^ 2 := by positivity
  rw [h1, abs_le]
  constructor <;> nlinarith [sq_nonneg ⟪xx, BB xx⟫]

private lemma contDiff_poh {BB : E3 → E3} (hB : ContDiff ℝ 1 BB) : ContDiff ℝ 1 (pohField BB) :=
  ((contDiff_id.inner ℝ hB).smul hB).sub (((hB.norm_sq ℝ).div_const 2).smul contDiff_id)

/-- `∫ |b|²/2 = ∫ (∇ × b)·(b × x)` for divergence-free `b ∈ L²` whose curl has compact support. -/
private lemma pohozaev {BB : E3 → E3} (hB : ContDiff ℝ 1 BB) (hd : ∀ xx, dive BB xx = 0)
    (h2 : Integrable fun xx => ‖BB xx‖ ^ 2) (hK : Integrable fun xx => ⟪curl BB xx, cross (BB xx) xx⟫) :
    ∫ xx, ‖BB xx‖ ^ 2 = 2 * ∫ xx, ⟪curl BB xx, cross (BB xx) xx⟫ := by
  obtain ⟨CC, hC0, hC⟩ := exists_cutoffCoeff_bound
  let rn : ℕ → ℝ := fun nn => (nn : ℝ) + 1
  have hrn : ∀ nn, 0 < rn nn := fun nn => by positivity
  let GG : E3 → ℝ := fun xx => ⟪curl BB xx, cross (BB xx) xx⟫ - ‖BB xx‖ ^ 2 / 2
  let FF : ℕ → E3 → ℝ := fun nn xx =>
    cutoffCoeff (rn nn) xx * ⟪xx, pohField BB xx⟫ + cutoff (rn nn) xx * GG xx
  have hGc : Continuous GG :=
    ((continuous_curl hB).inner (continuous_cross hB.continuous continuous_id)).sub
      ((hB.continuous.norm.pow 2).div_const 2)
  have hGi : Integrable GG := hK.sub (h2.div_const 2)
  have hF0 : ∀ nn, ∫ xx, FF nn xx = 0 := fun nn => by
    have h3 : HasCompactSupport (cutoff (rn nn)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (2 * rn nn))
        fun xx hx => by
          rw [mem_closedBall_zero_iff]
          by_contra h
          exact hx (cutoff_eq_zero (hrn nn) (not_le.1 h).le)
    rw [← integral_dive ((contDiff_cutoff (rn nn)).smul (contDiff_poh hB)) h3.smul_right]
    refine integral_congr_ae (ae_of_all _ fun xx => ?_)
    have h4 := dive_smul (ph := cutoff (rn nn)) (BB := pohField BB) (xx := xx)
      ((contDiff_cutoff (rn nn)).differentiable one_ne_zero xx)
      ((contDiff_poh hB).differentiable one_ne_zero xx)
    rw [(hasGradientAt_cutoff (rn nn) xx).gradient,
      dive_poh (hB.differentiable one_ne_zero xx) (hd xx), real_inner_smul_right,
      real_inner_comm] at h4
    exact h4.symm
  have hlim : Tendsto (fun nn => ∫ xx, FF nn xx) atTop (𝓝 (∫ xx, GG xx)) := by
    refine tendsto_integral_of_dominated_convergence (fun xx => CC * ‖BB xx‖ ^ 2 + |GG xx|)
      (fun nn => ?_) ((h2.const_mul CC).add hGi.abs) (fun nn => ae_of_all _ fun xx => ?_)
      (ae_of_all _ fun xx => ?_)
    · exact (((continuous_cutoffCoeff _).mul (continuous_id.inner (contDiff_poh hB).continuous)).add
        ((contDiff_cutoff _).continuous.mul hGc)).aestronglyMeasurable
    · have h3 := abs_inner_poh_le BB xx
      have h4 := hC (rn nn) (hrn nn) xx
      have h5 : |cutoff (rn nn) xx| ≤ 1 := by
        rw [abs_of_nonneg (cutoff_nonneg _ _)]; exact cutoff_le_one _ _
      calc ‖FF nn xx‖ ≤ |cutoffCoeff (rn nn) xx * ⟪xx, pohField BB xx⟫| + |cutoff (rn nn) xx * GG xx| :=
            abs_add_le _ _
        _ = |cutoffCoeff (rn nn) xx| * |⟪xx, pohField BB xx⟫| + |cutoff (rn nn) xx| * |GG xx| := by
            rw [abs_mul, abs_mul]
        _ ≤ |cutoffCoeff (rn nn) xx| * (‖xx‖ ^ 2 * ‖BB xx‖ ^ 2) + 1 * |GG xx| := by gcongr
        _ = (|cutoffCoeff (rn nn) xx| * ‖xx‖ ^ 2) * ‖BB xx‖ ^ 2 + |GG xx| := by ring
        _ ≤ _ := by gcongr
    · obtain ⟨NN, hN⟩ := exists_nat_gt ‖xx‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop NN] with nn hn
      have h3 : ‖xx‖ < rn nn := by
        have : (NN : ℝ) ≤ nn := by exact_mod_cast hn
        change ‖xx‖ < (nn : ℝ) + 1
        linarith
      change GG xx = cutoffCoeff (rn nn) xx * _ + cutoff (rn nn) xx * GG xx
      rw [cutoffCoeff_eq_zero_of_lt (hrn nn) h3, cutoff_eq_one (hrn nn) h3.le]
      ring
  have h3 : ∫ xx, GG xx = 0 := by
    refine tendsto_nhds_unique hlim ?_
    simp only [hF0]
    exact tendsto_const_nhds
  have h4 : ∫ xx, GG xx = (∫ xx, ⟪curl BB xx, cross (BB xx) xx⟫) - (∫ xx, ‖BB xx‖ ^ 2) / 2 := by
    change ∫ xx, (⟪curl BB xx, cross (BB xx) xx⟫ - ‖BB xx‖ ^ 2 / 2) = _
    rw [integral_sub hK (h2.div_const 2), integral_div]
  linarith

private lemma smooth_bound {BB : E3 → E3} (hB : ContDiff ℝ 1 BB) (hd : ∀ xx, dive BB xx = 0)
    (h2 : Integrable fun xx => ‖BB xx‖ ^ 2) {RR : ℝ} (hR : 0 < RR)
    (hs : ∀ xx, RR < ‖xx‖ → curl BB xx = 0) :
    ∫ xx, ‖BB xx‖ ^ 2 ≤ 4 * RR ^ 2 * ∫ xx, ‖curl BB xx‖ ^ 2 := by
  have hcs : HasCompactSupport (curl BB) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) RR) fun xx hx => by
      rw [mem_closedBall_zero_iff]
      by_contra h
      exact hx (hs xx (not_le.1 h))
  have hc := continuous_curl hB
  have hK : Integrable fun xx => ⟪curl BB xx, cross (BB xx) xx⟫ := by
    refine (hc.inner (continuous_cross hB.continuous continuous_id)).integrable_of_hasCompactSupport ?_
    refine hcs.mono fun xx hx => ?_
    contrapose! hx
    have h0 : curl BB xx = 0 := by simpa using hx
    simp [h0]
  have hK2 : Integrable fun xx => ‖curl BB xx‖ ^ 2 := by
    refine (hc.norm.pow 2).integrable_of_hasCompactSupport ?_
    exact hcs.comp_left (g := fun vv : E3 => ‖vv‖ ^ 2) (by simp)
  have h3 := pohozaev hB hd h2 hK
  have h4 : ∫ xx, ⟪curl BB xx, cross (BB xx) xx⟫
      ≤ ∫ xx, (1 / 4 * ‖BB xx‖ ^ 2 + RR ^ 2 * ‖curl BB xx‖ ^ 2) := by
    refine integral_mono hK ((h2.const_mul _).add (hK2.const_mul _)) fun xx => ?_
    simp only []
    rcases le_or_gt ‖xx‖ RR with h | h
    · calc ⟪curl BB xx, cross (BB xx) xx⟫ ≤ ‖curl BB xx‖ * ‖cross (BB xx) xx‖ := real_inner_le_norm _ _
        _ ≤ ‖curl BB xx‖ * (‖BB xx‖ * RR) := by
            gcongr; exact (norm_cross_le _ _).trans (by gcongr)
        _ ≤ _ := by nlinarith [sq_nonneg (1 / 2 * ‖BB xx‖ - RR * ‖curl BB xx‖)]
    · rw [hs xx h, inner_zero_left]; positivity
  rw [integral_add (h2.const_mul _) (hK2.const_mul _), integral_const_mul, integral_const_mul] at h4
  linarith

/-! ### Mollification of the trial fields -/

private lemma curl_smul_const {ps : E3 → ℝ} {xx : E3} (hd : DifferentiableAt ℝ ps xx) (aa : E3) :
    curl (fun yy => ps yy • aa) xx
      = !₂[fderiv ℝ ps xx (basisVec 1) * aa 2 - fderiv ℝ ps xx (basisVec 2) * aa 1,
        fderiv ℝ ps xx (basisVec 2) * aa 0 - fderiv ℝ ps xx (basisVec 0) * aa 2,
        fderiv ℝ ps xx (basisVec 0) * aa 1 - fderiv ℝ ps xx (basisVec 1) * aa 0] := by
  have h1 : fderiv ℝ (fun yy => ps yy • aa) xx = (fderiv ℝ ps xx).smulRight aa :=
    (hd.hasFDerivAt.smul_const aa).fderiv
  rw [curl, h1]
  rfl

private lemma fderiv_shift {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff) (xx tt vv : E3) :
    fderiv ℝ (fun yy => ff (xx - yy)) tt vv = -fderiv ℝ ff (xx - tt) vv := by
  have h1 := ((hf.differentiable one_ne_zero (xx - tt)).hasFDerivAt).comp tt
    ((hasFDerivAt_id (𝕜 := ℝ) tt).const_sub xx)
  have h2 : fderiv ℝ (fun yy => ff (xx - yy)) tt = _ := h1.fderiv
  rw [h2]
  simp

/-- The average of a field with weight `w`. -/
private def avg (ww : E3 → ℝ) (BB : E3 → E3) (xx : E3) : E3 := ∫ tt, ww tt • BB (xx - tt)

private lemma contDiff_avg {ww : E3 → ℝ} (hw : ContDiff ℝ 1 ww) (hs : HasCompactSupport ww)
    {BB : E3 → E3} (hB : LocallyIntegrable BB volume) : ContDiff ℝ 1 (avg ww BB) :=
  hs.contDiff_convolution_left (n := 1) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E3 →L[ℝ] E3) hw hB

private lemma avg_co {ww : E3 → ℝ} (hw : ContDiff ℝ 1 ww) (hs : HasCompactSupport ww)
    {BB : E3 → E3} (hB : LocallyIntegrable BB volume) (xx : E3) (jj : Fin 3) :
    avg ww BB xx jj = ∫ tt, ww (xx - tt) * BB tt jj := by
  have hint : Integrable (fun tt => ww tt • BB (xx - tt)) volume :=
    hs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E3 →L[ℝ] E3)
      hw.continuous hB xx
  have h1 : avg ww BB xx jj = ∫ tt, (ww tt • BB (xx - tt)) jj :=
    ((coordCLM jj).integral_comp_comm hint).symm
  rw [h1, ← integral_sub_left_eq_self _ volume xx]
  refine integral_congr_ae (ae_of_all _ fun yy => ?_)
  simp only [sub_sub_cancel, PiLp.smul_apply, smul_eq_mul]

private lemma fderiv_avg_co {ww : E3 → ℝ} (hw : ContDiff ℝ 1 ww) (hs : HasCompactSupport ww)
    {BB : E3 → E3} (hB : LocallyIntegrable BB volume) (xx uu : E3) (jj : Fin 3) :
    Integrable (fun tt => fderiv ℝ ww (xx - tt) uu * BB tt jj) ∧
    fderiv ℝ (avg ww BB) xx uu jj = ∫ tt, fderiv ℝ ww (xx - tt) uu * BB tt jj := by
  let LL : ℝ →L[ℝ] E3 →L[ℝ] E3 := ContinuousLinearMap.lsmul ℝ ℝ
  have hcomp : CompleteSpace (E3 →L[ℝ] E3) := FiniteDimensional.completeSpace ℝ (E3 →L[ℝ] E3)
  have hfd : fderiv ℝ (avg ww BB) xx = ∫ tt, (LL.precompL E3) (fderiv ℝ ww tt) (BB (xx - tt)) :=
    (hs.hasFDerivAt_convolution_left LL hw hB xx).fderiv
  have hint1 : Integrable (fun tt => (LL.precompL E3) (fderiv ℝ ww tt) (BB (xx - tt))) volume :=
    (hs.fderiv ℝ).convolutionExists_left (LL.precompL E3) (hw.continuous_fderiv one_ne_zero) hB xx
  let TT : (E3 →L[ℝ] E3) →L[ℝ] ℝ := (coordCLM jj).comp (ContinuousLinearMap.apply ℝ E3 uu)
  have hT : ∀ tt, TT ((LL.precompL E3) (fderiv ℝ ww tt) (BB (xx - tt)))
      = fderiv ℝ ww tt uu * BB (xx - tt) jj := fun tt => rfl
  have h2 : Integrable fun tt => fderiv ℝ ww tt uu * BB (xx - tt) jj := by
    simpa only [hT] using TT.integrable_comp hint1
  constructor
  · simpa only [sub_sub_cancel] using h2.comp_sub_left xx
  · have h3 : fderiv ℝ (avg ww BB) xx uu jj = ∫ tt, fderiv ℝ ww tt uu * BB (xx - tt) jj := by
      have h4 := TT.integral_comp_comm hint1
      simp only [hT] at h4
      rw [h4, ← hfd]; rfl
    rw [h3, ← integral_sub_left_eq_self _ volume xx]
    simp only [sub_sub_cancel]

private lemma dive_avg {bb : E3 → E3} (hb : LocallyIntegrable bb volume)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ ∞ ph → HasCompactSupport ph → ∫ xx, ⟪bb xx, ∇ ph xx⟫ = 0) {ww : E3 → ℝ}
    (hwi : ContDiff ℝ ∞ ww) (hs : HasCompactSupport ww) (xx : E3) : dive (avg ww bb) xx = 0 := by
  have hw := contDiff_one hwi
  have hd := fun uu jj => fderiv_avg_co hw hs hb xx uu jj
  have hps : ContDiff ℝ ∞ fun yy => ww (xx - yy) := hwi.comp (contDiff_const.sub contDiff_id)
  have h1 := hg (fun yy => ww (xx - yy)) hps (hs.comp_homeomorph (Homeomorph.subLeft xx))
  have h2 : ∀ yy, ⟪bb yy, ∇ (fun yy => ww (xx - yy)) yy⟫
      = -(fderiv ℝ ww (xx - yy) (basisVec 0) * bb yy 0 + fderiv ℝ ww (xx - yy) (basisVec 1) * bb yy 1
        + fderiv ℝ ww (xx - yy) (basisVec 2) * bb yy 2) := fun yy => by
    rw [inner_E3]; simp only [grad_co, fderiv_shift hw]; ring
  simp only [h2] at h1
  rw [integral_neg, integral_add ((hd _ 0).1.fun_add (hd _ 1).1) (hd _ 2).1,
    integral_add (hd _ 0).1 (hd _ 1).1] at h1
  rw [dive, (hd _ 0).2, (hd _ 1).2, (hd _ 2).2]
  linarith

private lemma curl_avg {bb : E3 → E3} (hb : LocallyIntegrable bb volume)
    (ha : ∀ Ph : E3 → E3, ContDiff ℝ ∞ Ph → HasCompactSupport Ph → ∫ xx, ⟪bb xx, curl Ph xx⟫ = 0)
    {ww : E3 → ℝ} (hwi : ContDiff ℝ ∞ ww) (hs : HasCompactSupport ww) (xx : E3) :
    curl (avg ww bb) xx = 0 := by
  have hw := contDiff_one hwi
  have hd := fun uu jj => fderiv_avg_co hw hs hb xx uu jj
  have hps : ContDiff ℝ ∞ fun yy => ww (xx - yy) := hwi.comp (contDiff_const.sub contDiff_id)
  have hpc : HasCompactSupport fun yy => ww (xx - yy) := hs.comp_homeomorph (Homeomorph.subLeft xx)
  have h1 : ∀ jj : Fin 3, ∫ yy, ⟪bb yy, curl (fun yy => ww (xx - yy) • basisVec jj) yy⟫ = 0 := fun jj =>
    ha (fun yy => ww (xx - yy) • basisVec jj) (hps.smul contDiff_const) hpc.smul_right
  have hdf : ∀ yy, DifferentiableAt ℝ (fun yy => ww (xx - yy)) yy := fun yy =>
    (contDiff_one hps).differentiable one_ne_zero yy
  have z0 : ∀ jj : Fin 3, (0 : E3) jj = 0 := fun jj => rfl
  refine ext_E3 ?_ ?_ ?_
  · rw [z0, ← h1 0, curl_0, (hd _ 2).2, (hd _ 1).2, ← integral_sub (hd _ 2).1 (hd _ 1).1]
    refine integral_congr_ae (ae_of_all _ fun yy => ?_)
    simp only [curl_smul_const (hdf yy), inner_E3, fderiv_shift hw, vec_apply_0, vec_apply_1,
      vec_apply_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, basisVec_0_0, basisVec_0_1, basisVec_0_2]
    ring
  · rw [z0, ← h1 1, curl_1, (hd _ 0).2, (hd _ 2).2, ← integral_sub (hd _ 0).1 (hd _ 2).1]
    refine integral_congr_ae (ae_of_all _ fun yy => ?_)
    simp only [curl_smul_const (hdf yy), inner_E3, fderiv_shift hw, vec_apply_0, vec_apply_1,
      vec_apply_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, basisVec_1_0, basisVec_1_1, basisVec_1_2]
    ring
  · rw [z0, ← h1 2, curl_2, (hd _ 1).2, (hd _ 0).2, ← integral_sub (hd _ 1).1 (hd _ 0).1]
    refine integral_congr_ae (ae_of_all _ fun yy => ?_)
    simp only [curl_smul_const (hdf yy), inner_E3, fderiv_shift hw, vec_apply_0, vec_apply_1,
      vec_apply_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, basisVec_2_0, basisVec_2_1, basisVec_2_2]
    ring

/-- A square-integrable field with vanishing weak divergence and vanishing weak curl is zero. -/
private lemma ae_zero_of_weak {bb : E3 → E3} (hb : MemLp bb 2 volume)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ ∞ ph → HasCompactSupport ph → ∫ xx, ⟪bb xx, ∇ ph xx⟫ = 0)
    (ha : ∀ Ph : E3 → E3, ContDiff ℝ ∞ Ph → HasCompactSupport Ph → ∫ xx, ⟪bb xx, curl Ph xx⟫ = 0) :
    bb =ᵐ[volume] 0 := by
  have hbl : LocallyIntegrable bb volume := hb.locallyIntegrable (by norm_num)
  let ph : ℕ → ContDiffBump (0 : E3) := fun nn =>
    ⟨1 / 2 * (1 / (nn + 1 : ℝ)), 1 / (nn + 1 : ℝ), by positivity, by
      have : (0 : ℝ) < 1 / (nn + 1 : ℝ) := by positivity
      linarith⟩
  let wn : ℕ → E3 → ℝ := fun nn => (ph nn).normed volume
  have hw : ∀ nn, ContDiff ℝ ∞ (wn nn) := fun nn => (ph nn).contDiff_normed
  have hs : ∀ nn, HasCompactSupport (wn nn) := fun nn => (ph nn).hasCompactSupport_normed
  have hle : ∀ nn, MemLp (avg (wn nn) bb) 2 volume := by
    intro nn
    have hm := (contDiff_avg (contDiff_one (hw nn)) (hs nn) hbl).continuous.aestronglyMeasurable
      (μ := (volume : Measure E3))
    have h1 : eLpNorm (avg (wn nn) bb) 2 volume ≤ eLpNorm bb 2 volume :=
      eLpNorm_average_le (ph nn).continuous_normed (ph nn).nonneg_normed (ph nn).integrable_normed
        (ph nn).integral_normed hb.aestronglyMeasurable (by norm_num) (by norm_num) hm
    exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (h1.trans_lt hb.eLpNorm_lt_top)
  have hbn : ∀ nn, eLpNorm (avg (wn nn) bb) 2 volume ≤ 0 := by
    intro nn
    have hc := fun xx => curl_avg hbl ha (hw nn) (hs nn) xx
    have h1 := smooth_bound (contDiff_avg (contDiff_one (hw nn)) (hs nn) hbl) (dive_avg hbl hg (hw nn) (hs nn))
      ((memLp_two_iff_integrable_sq_norm (hle nn).aestronglyMeasurable).1 (hle nn)) one_pos (fun xx _ => hc xx)
    simp only [hc, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
      mul_zero] at h1
    rw [eLpNorm_two_eq (hle nn), Real.sqrt_eq_zero_of_nonpos h1, ENNReal.ofReal_zero]
  have hlim : ∀ᵐ xx, Tendsto (fun nn => avg (wn nn) bb xx) atTop (𝓝 (bb xx)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := ph) (K := 2) ?_
      (Eventually.of_forall fun nn => ?_) hbl
    · exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · change 1 / ((nn : ℝ) + 1) ≤ 2 * (1 / 2 * (1 / ((nn : ℝ) + 1)))
      linarith
  have h1 : eLpNorm bb 2 volume ≤ 0 :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbn)
      (fun nn => (hle nn).aestronglyMeasurable) hb.aestronglyMeasurable hlim
  exact (eLpNorm_eq_zero_iff (by norm_num)).1 (nonpos_iff_eq_zero.1 h1)

/-! ### Curls are dense in the solenoidal fields -/

private lemma memLp_two_of_cs {gg : E3 → E3} (hg : Continuous gg) (hs : HasCompactSupport gg) :
    MemLp gg 2 volume := hg.memLp_of_hasCompactSupport hs

private lemma curl_const_smul (cc : ℝ) {MM : E3 → E3} (hM : ContDiff ℝ ∞ MM) (xx : E3) :
    curl (fun yy => cc • MM yy) xx = cc • curl MM xx := by
  have h3 : ∀ (vv : E3) (ii : Fin 3), fderiv ℝ (fun yy => cc • MM yy) xx vv ii
      = cc * fderiv ℝ MM xx vv ii := fun vv ii => by
    rw [fderiv_fun_const_smul ((contDiff_one hM).differentiable one_ne_zero xx) cc]; rfl
  refine ext_E3 ?_ ?_ ?_ <;>
    simp only [curl_0, curl_1, curl_2, h3, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- The curls of the fields of class `C_c^∞` as a subspace of `L²(ℝ³; ℝ³)`. -/
private def curlSet : Submodule ℝ (Lp E3 2 (volume : Measure E3)) where
  carrier := {vv | ∃ MM : E3 → E3, ContDiff ℝ ∞ MM ∧ HasCompactSupport MM ∧ vv =ᵐ[volume] curl MM}
  zero_mem' := by
    refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, ?_⟩
    filter_upwards [Lp.coeFn_zero E3 2 (volume : Measure E3)] with xx hx
    rw [hx]
    refine ext_E3 ?_ ?_ ?_ <;> simp [curl_0, curl_1, curl_2]
  add_mem' := by
    rintro uu vv ⟨M1, h1, s1, e1⟩ ⟨M2, h2, s2, e2⟩
    refine ⟨fun xx => M1 xx + M2 xx, h1.add h2, s1.add s2, ?_⟩
    filter_upwards [Lp.coeFn_add uu vv, e1, e2] with xx a1 a2 a3
    rw [a1, Pi.add_apply, a2, a3]
    have h3 := fderiv_fun_add ((contDiff_one h1).differentiable one_ne_zero xx)
      ((contDiff_one h2).differentiable one_ne_zero xx)
    refine ext_E3 ?_ ?_ ?_ <;>
      simp only [curl_0, curl_1, curl_2, h3, PiLp.add_apply, add_apply] <;> ring
  smul_mem' := by
    rintro cc uu ⟨M1, h1, s1, e1⟩
    have s2 : HasCompactSupport fun xx => cc • M1 xx :=
      s1.comp_left (g := fun vv : E3 => cc • vv) (smul_zero cc)
    refine ⟨fun xx => cc • M1 xx, h1.const_smul cc, s2, ?_⟩
    filter_upwards [Lp.coeFn_smul cc uu, e1] with xx a1 a2
    rw [a1, Pi.smul_apply, a2, curl_const_smul cc h1]

private lemma inner_toLp {ff gg : E3 → E3} (hf : MemLp ff 2 volume) (hg : MemLp gg 2 volume) :
    ⟪hf.toLp ff, hg.toLp gg⟫ = ∫ xx, ⟪ff xx, gg xx⟫ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with xx h1 h2
  rw [h1, h2]

private lemma inner_toLp_right (uu : Lp E3 2 (volume : Measure E3)) {gg : E3 → E3} (hg : MemLp gg 2 volume) :
    ⟪uu, hg.toLp gg⟫ = ∫ xx, ⟪uu xx, gg xx⟫ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with xx h2
  rw [h2]

private lemma mem_closure_curlSet {bb : E3 → E3} (hb : MemLp bb 2 volume)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ ∞ ph → HasCompactSupport ph → ∫ xx, ⟪bb xx, ∇ ph xx⟫ = 0) :
    hb.toLp bb ∈ curlSet.topologicalClosure := by
  obtain ⟨pp, hp, dd, hd, he⟩ := curlSet.topologicalClosure.exists_add_mem_mem_orthogonal (hb.toLp bb)
  have mC : ∀ {Ph : E3 → E3}, ContDiff ℝ ∞ Ph → HasCompactSupport Ph → MemLp (curl Ph) 2 volume :=
    fun h1 h2 => memLp_two_of_cs (contDiff_curl h1).continuous (hasCompactSupport_curl h2)
  have mG : ∀ {ph : E3 → ℝ}, ContDiff ℝ ∞ ph → HasCompactSupport ph → MemLp (∇ ph) 2 volume :=
    fun h1 h2 => memLp_two_of_cs (contDiff_gradient h1).continuous (hasCompactSupport_gradient h2)
  have h0 : dd = 0 := by
    have h1 : dd =ᵐ[volume] 0 := by
      refine ae_zero_of_weak (Lp.memLp dd) (fun ph h1 h2 => ?_) fun Ph h1 h2 => ?_
      · have hker : curlSet.topologicalClosure
            ≤ LinearMap.ker (innerSL ℝ ((mG h1 h2).toLp (∇ ph))).toLinearMap := by
          refine Submodule.topologicalClosure_minimal _ ?_ (innerSL ℝ ((mG h1 h2).toLp (∇ ph))).isClosed_ker
          rintro vv ⟨MM, m1, m2, m3⟩
          rw [LinearMap.mem_ker]
          change ⟪(mG h1 h2).toLp (∇ ph), vv⟫ = 0
          rw [real_inner_comm, inner_toLp_right, ← integral_curl_gradient m1 m2 h1]
          refine integral_congr_ae ?_
          filter_upwards [m3] with xx hx
          rw [hx]
        have h3 : ⟪(mG h1 h2).toLp (∇ ph), pp⟫ = 0 := hker hp
        have h4 : ⟪hb.toLp bb, (mG h1 h2).toLp (∇ ph)⟫ = 0 := by rw [inner_toLp, hg ph h1 h2]
        rw [he, inner_add_left, real_inner_comm, h3, zero_add, inner_toLp_right] at h4
        exact h4
      · have h3 : (mC h1 h2).toLp (curl Ph) ∈ curlSet.topologicalClosure :=
          Submodule.le_topologicalClosure _ ⟨Ph, h1, h2, (mC h1 h2).coeFn_toLp⟩
        have h4 := hd _ h3
        rw [real_inner_comm, inner_toLp_right] at h4
        exact h4
    exact (Lp.eq_zero_iff_ae_eq_zero).2 h1
  rw [he, h0, add_zero]
  exact hp

/-- A bound for the integrals against curls of `C_c^∞` fields is a bound for a solenoidal field. -/
private lemma bound_of_curls {bb : E3 → E3} (hb : MemLp bb 2 volume)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ ∞ ph → HasCompactSupport ph → ∫ xx, ⟪bb xx, ∇ ph xx⟫ = 0)
    {CC : ℝ} (h : ∀ MM : E3 → E3, ContDiff ℝ ∞ MM → HasCompactSupport MM →
      ∫ xx, ⟪bb xx, curl MM xx⟫ ≤ CC * Real.sqrt (∫ xx, ‖curl MM xx‖ ^ 2)) :
    ∫ xx, ‖bb xx‖ ^ 2 ≤ CC ^ 2 := by
  have hn : ∀ {gg : E3 → E3} (hG : MemLp gg 2 volume), ‖hG.toLp gg‖ ^ 2 = ∫ xx, ‖gg xx‖ ^ 2 := fun hG => by
    rw [← real_inner_self_eq_norm_sq, inner_toLp]
    simp only [real_inner_self_eq_norm_sq]
  have h1 : (curlSet.topologicalClosure : Set (Lp E3 2 (volume : Measure E3)))
      ⊆ {vv | ⟪hb.toLp bb, vv⟫ ≤ CC * ‖vv‖} := by
    rw [Submodule.topologicalClosure_coe]
    refine closure_minimal ?_ (isClosed_le (continuous_const.inner continuous_id)
      (continuous_const.mul continuous_norm))
    rintro vv ⟨MM, m1, m2, m3⟩
    have mC : MemLp (curl MM) 2 volume :=
      memLp_two_of_cs (contDiff_curl m1).continuous (hasCompactSupport_curl m2)
    have h2 : vv = mC.toLp (curl MM) := Lp.ext (m3.trans mC.coeFn_toLp.symm)
    change ⟪hb.toLp bb, vv⟫ ≤ CC * ‖vv‖
    rw [h2, inner_toLp, ← Real.sqrt_sq (norm_nonneg (mC.toLp (curl MM))), hn mC]
    exact h MM m1 m2
  have h2 : ⟪hb.toLp bb, hb.toLp bb⟫ ≤ CC * ‖hb.toLp bb‖ := h1 (mem_closure_curlSet hb hg)
  rw [real_inner_self_eq_norm_sq] at h2
  rw [← hn hb]
  nlinarith [norm_nonneg (hb.toLp bb), sq_nonneg (‖hb.toLp bb‖ - CC)]

/-! ### The curl of the Biot–Savart field of a curl -/

private def kerJ (jj : Fin 3) (zz : E3) : ℝ := (‖zz‖ ^ 3)⁻¹ * zz jj

private lemma integrable_kerJ {gg : E3 → ℝ} (hg : Continuous gg) (hs : HasCompactSupport gg) (jj : Fin 3)
    (xx : E3) : Integrable fun zz => kerJ jj zz * gg (xx - zz) := by
  have h1 : LocallyIntegrable (kerJ jj) volume := by
    intro yy
    obtain ⟨SS, hS, h2⟩ := locallyIntegrable_kernel yy
    exact ⟨SS, hS, (coordCLM jj).integrable_comp h2⟩
  have h2 := h1.integrable_smul_left_of_hasCompactSupport (g := fun zz => gg (xx - zz))
    (hg.comp (continuous_const.sub continuous_id)) (hs.comp_homeomorph (Homeomorph.subLeft xx))
  refine h2.congr (ae_of_all _ fun zz => ?_)
  simp [mul_comm]

/-- The integral `∫ z_j |z|⁻³ (∂_v N)_i(x - z) dz`. -/
private def kerInt (NN : E3 → E3) (xx : E3) (jj : Fin 3) (vv : E3) (ii : Fin 3) : ℝ :=
  ∫ zz, kerJ jj zz * fderiv ℝ NN (xx - zz) vv ii

private lemma integrable_kerInt {NN : E3 → E3} (hN : ContDiff ℝ ∞ NN) (hs : HasCompactSupport NN)
    (xx : E3) (jj : Fin 3) (vv : E3) (ii : Fin 3) :
    Integrable fun zz => kerJ jj zz * fderiv ℝ NN (xx - zz) vv ii :=
  integrable_kerJ (gg := fun yy => fderiv ℝ NN yy vv ii)
    ((continuous_co ii).comp (contDiff_partial hN vv).continuous)
    ((hs.fderiv_apply (𝕜 := ℝ) vv).comp_left (g := fun yy : E3 => yy ii) rfl) jj xx

private lemma sum_kerInt {NN : E3 → E3} (hN : ContDiff ℝ ∞ NN) (hs : HasCompactSupport NN) (xx : E3)
    (ii : Fin 3) : kerInt NN xx 0 (basisVec 0) ii + kerInt NN xx 1 (basisVec 1) ii
      + kerInt NN xx 2 (basisVec 2) ii = 4 * Real.pi * NN xx ii := by
  have h1 := integral_gradient_kernel (ff := fun yy => NN yy ii) (contDiff_euclidean.1 (contDiff_one hN) ii)
    (hs.comp_left (g := fun yy : E3 => yy ii) rfl) xx
  have hi := integrable_kerInt hN hs xx
  rw [← h1]
  unfold kerInt
  rw [← integral_add (hi _ _ _) (hi _ _ _), ← integral_add ((hi _ _ _).fun_add (hi _ _ _)) (hi _ _ _)]
  refine integral_congr_ae (ae_of_all _ fun zz => ?_)
  simp only [inner_E3, grad_co, fderiv_co hN, kerJ]
  ring

private lemma biotSavart_curl_co {NN : E3 → E3} (hN : ContDiff ℝ ∞ NN) (hs : HasCompactSupport NN) (xx : E3)
    (ii : Fin 3) : biotSavart (curl NN) xx ii = NN xx ii - (4 * Real.pi)⁻¹ *
      (kerInt NN xx 0 (basisVec ii) 0 + kerInt NN xx 1 (basisVec ii) 1 + kerInt NN xx 2 (basisVec ii) 2) := by
  have hi := integrable_kerInt hN hs xx
  have hcc := hasCompactSupport_curl hs
  have hc := (contDiff_curl hN).continuous
  have h0 : Integrable (fun yy => (‖xx - yy‖ ^ 3)⁻¹ • cross (curl NN yy) (xx - yy)) volume := by
    obtain ⟨CC, hC⟩ := hcc.exists_bound_of_continuous hc
    obtain ⟨RR, hR⟩ := hcc.isCompact.isBounded.subset_closedBall (0 : E3)
    refine (biotSavart_bound hc.aestronglyMeasurable (RR := |RR| + 1) (by positivity) hC (fun yy hy => ?_) xx).1
    by_contra h
    have h2 := hR (subset_tsupport _ h)
    rw [mem_closedBall_zero_iff] at h2
    have h3 := le_abs_self RR
    linarith
  have h1 : biotSavart (curl NN) xx ii
      = (4 * Real.pi)⁻¹ * ∫ zz, (‖zz‖ ^ 3)⁻¹ * cross (curl NN (xx - zz)) zz ii := by
    have h2 := (coordCLM ii).integral_comp_comm h0
    change (4 * Real.pi)⁻¹ * (coordCLM ii) (∫ yy, (‖xx - yy‖ ^ 3)⁻¹ • cross (curl NN yy) (xx - yy)) = _
    rw [← h2, ← integral_sub_left_eq_self _ volume xx]
    simp only [sub_sub_cancel]
    rfl
  have h3 := sum_kerInt hN hs xx ii
  have h4 : ∫ zz, (‖zz‖ ^ 3)⁻¹ * cross (curl NN (xx - zz)) zz ii
      = (kerInt NN xx 0 (basisVec 0) ii + kerInt NN xx 1 (basisVec 1) ii + kerInt NN xx 2 (basisVec 2) ii)
        - (kerInt NN xx 0 (basisVec ii) 0 + kerInt NN xx 1 (basisVec ii) 1 + kerInt NN xx 2 (basisVec ii) 2) := by
    unfold kerInt
    rw [← integral_add (hi _ _ _) (hi _ _ _), ← integral_add ((hi _ _ _).fun_add (hi _ _ _)) (hi _ _ _),
      ← integral_add (hi _ _ _) (hi _ _ _), ← integral_add ((hi _ _ _).fun_add (hi _ _ _)) (hi _ _ _),
      ← integral_sub (((hi _ _ _).fun_add (hi _ _ _)).fun_add (hi _ _ _))
        (((hi _ _ _).fun_add (hi _ _ _)).fun_add (hi _ _ _))]
    refine integral_congr_ae (ae_of_all _ fun zz => ?_)
    fin_cases ii
    · simp only [Fin.zero_eta, cross_0, curl_1, curl_2, kerJ]; ring
    · simp only [Fin.mk_one, cross_1, curl_2, curl_0, kerJ]; ring
    · simp only [Fin.reduceFinMk, cross_2, curl_0, curl_1, kerJ]; ring
  rw [h1, h4, h3]
  field_simp

/-- For `L = ∇ × M` with `M ∈ C_c^∞` the Biot–Savart field of `L` has the curl `L`. -/
private lemma curl_biotSavart_curl {MM : E3 → E3} (hM : ContDiff ℝ ∞ MM) (hs : HasCompactSupport MM)
    (xx : E3) : curl (biotSavart (curl MM)) xx = curl MM xx := by
  have h1 : ∀ (vv : E3) (ii : Fin 3), fderiv ℝ (biotSavart (curl MM)) xx vv ii
      = fderiv ℝ MM xx vv ii - (4 * Real.pi)⁻¹ *
        (kerInt (fun yy => fderiv ℝ MM yy vv) xx 0 (basisVec ii) 0
          + kerInt (fun yy => fderiv ℝ MM yy vv) xx 1 (basisVec ii) 1
          + kerInt (fun yy => fderiv ℝ MM yy vv) xx 2 (basisVec ii) 2) := fun vv ii => by
    rw [fderiv_biotSavart (contDiff_curl hM) (hasCompactSupport_curl hs),
      ← biotSavart_curl_co (contDiff_partial hM vv) (hs.fderiv_apply (𝕜 := ℝ) vv)]
    simp only [fderiv_curl hM]
  have h2 : ∀ (aa bb jj : Fin 3), kerInt (fun yy => fderiv ℝ MM yy (basisVec aa)) xx jj (basisVec bb) jj
      = kerInt (fun yy => fderiv ℝ MM yy (basisVec bb)) xx jj (basisVec aa) jj := fun aa bb jj => by
    unfold kerInt
    simp only [fderiv_partial_symm hM _ (basisVec aa) (basisVec bb)]
  refine ext_E3 ?_ ?_ ?_
  · rw [curl_0, curl_0, h1, h1, h2 1 2, h2 1 2, h2 1 2]; ring
  · rw [curl_1, curl_1, h1, h1, h2 2 0, h2 2 0, h2 2 0]; ring
  · rw [curl_2, curl_2, h1, h1, h2 0 1, h2 0 1, h2 0 1]; ring

/-! ### Test fields with decay -/

private lemma curl_smul {ph : E3 → ℝ} {AA : E3 → E3} {xx : E3} (hp : DifferentiableAt ℝ ph xx)
    (hA : DifferentiableAt ℝ AA xx) :
    curl (fun yy => ph yy • AA yy) xx = ph xx • curl AA xx + cross (∇ ph xx) (AA xx) := by
  have h1 : fderiv ℝ (fun yy => ph yy • AA yy) xx
      = ph xx • fderiv ℝ AA xx + (fderiv ℝ ph xx).smulRight (AA xx) :=
    (hp.hasFDerivAt.fun_smul hA.hasFDerivAt).fderiv
  have h2 : ∀ (vv : E3) (ii : Fin 3), fderiv ℝ (fun yy => ph yy • AA yy) xx vv ii
      = ph xx * fderiv ℝ AA xx vv ii + fderiv ℝ ph xx vv * AA xx ii := fun vv ii => by
    rw [h1]; rfl
  refine ext_E3 ?_ ?_ ?_ <;>
    simp only [curl_0, curl_1, curl_2, cross_0, cross_1, cross_2, h2, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, grad_co] <;> ring

private lemma cutoffCoeff_mul_norm_le {CC : ℝ} (hC0 : 0 ≤ CC)
    (hC : ∀ RR : ℝ, 0 < RR → ∀ xx : E3, |cutoffCoeff RR xx| * ‖xx‖ ^ 2 ≤ CC) {RR : ℝ} (hR : 0 < RR) (xx : E3) :
    |cutoffCoeff RR xx| * ‖xx‖ ≤ CC / RR := by
  rcases lt_or_ge ‖xx‖ RR with h | h
  · rw [cutoffCoeff_eq_zero_of_lt hR h, abs_zero, zero_mul]; positivity
  · rw [le_div_iff₀ hR]
    refine le_trans ?_ (hC RR hR xx)
    have h1 : 0 ≤ |cutoffCoeff RR xx| * ‖xx‖ := by positivity
    nlinarith

/-- Ampère's law for a square-integrable test field whose curl has compact support. -/
private lemma ampere_decay {RR : ℝ} {KK bb AA : E3 → E3} (hF : IsFieldOf 1 (Metric.ball 0 RR) KK bb)
    (hb : MemLp bb 2 volume) (hA : ContDiff ℝ 1 AA) (hA2 : MemLp AA 2 volume)
    (hs : HasCompactSupport (curl AA)) :
    ∫ xx, ⟪bb xx, curl AA xx⟫ = ∫ xx in Metric.ball 0 RR, ⟪KK xx, AA xx⟫ := by
  obtain ⟨CC, hC0, hC⟩ := exists_cutoffCoeff_bound
  obtain ⟨R1, hR1⟩ := hs.isCompact.isBounded.subset_closedBall (0 : E3)
  have hcA := continuous_curl hA
  have hAm : MemLp (curl AA) 2 volume := memLp_two_of_cs hcA hs
  have i1 : Integrable fun xx => ⟪bb xx, curl AA xx⟫ := integrable_inner_of hb hAm
  have i2 : Integrable fun xx => ‖bb xx‖ * ‖AA xx‖ := hb.norm.integrable_mul hA2.norm
  set JJ : ℝ := ∫ xx, ‖bb xx‖ * ‖AA xx‖ with hJJ
  have key : ∀ rn : ℝ, 0 < rn → RR ≤ rn → R1 ≤ rn →
      |(∫ xx, ⟪bb xx, curl AA xx⟫) - ∫ xx in Metric.ball 0 RR, ⟪KK xx, AA xx⟫| ≤ CC * JJ / rn := by
    intro rn h0 h1 h2
    have h3 : HasCompactSupport (cutoff rn) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (2 * rn))
        fun xx hx => by
          rw [mem_closedBall_zero_iff]
          by_contra h
          exact hx (cutoff_eq_zero h0 (not_le.1 h).le)
    have h4 := hF.ampere (fun xx => cutoff rn xx • AA xx) ((contDiff_cutoff rn).smul hA) h3.smul_right
    have h5 : ∫ xx in Metric.ball 0 RR, ⟪KK xx, cutoff rn xx • AA xx⟫
        = ∫ xx in Metric.ball 0 RR, ⟪KK xx, AA xx⟫ := by
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun xx hx => ?_
      rw [mem_ball_zero_iff] at hx
      simp only [cutoff_eq_one h0 (hx.le.trans h1), one_smul]
    have h6 : ∀ xx, ⟪bb xx, curl (fun yy => cutoff rn yy • AA yy) xx⟫
        = ⟪bb xx, curl AA xx⟫ + ⟪bb xx, cross (cutoffCoeff rn xx • xx) (AA xx)⟫ := fun xx => by
      rw [curl_smul ((contDiff_cutoff rn).differentiable one_ne_zero xx) (hA.differentiable one_ne_zero xx),
        (hasGradientAt_cutoff rn xx).gradient, inner_add_right]
      congr 1
      by_cases h7 : curl AA xx = 0
      · rw [h7, smul_zero]
      · have h8 := hR1 (subset_tsupport _ h7)
        rw [mem_closedBall_zero_iff] at h8
        rw [cutoff_eq_one h0 (h8.trans h2), one_smul]
    have h9 : ∀ xx, ‖⟪bb xx, cross (cutoffCoeff rn xx • xx) (AA xx)⟫‖ ≤ CC / rn * (‖bb xx‖ * ‖AA xx‖) := fun xx => by
      have h10 := cutoffCoeff_mul_norm_le hC0 hC h0 xx
      calc ‖⟪bb xx, cross (cutoffCoeff rn xx • xx) (AA xx)⟫‖
          ≤ ‖bb xx‖ * ‖cross (cutoffCoeff rn xx • xx) (AA xx)‖ := norm_inner_le_norm _ _
        _ ≤ ‖bb xx‖ * (‖cutoffCoeff rn xx • xx‖ * ‖AA xx‖) := by gcongr; exact norm_cross_le _ _
        _ = (|cutoffCoeff rn xx| * ‖xx‖) * (‖bb xx‖ * ‖AA xx‖) := by
            rw [norm_smul, Real.norm_eq_abs]; ring
        _ ≤ _ := by gcongr
    have i3 : Integrable fun xx => ⟪bb xx, cross (cutoffCoeff rn xx • xx) (AA xx)⟫ := by
      refine (i2.const_mul (CC / rn)).mono' ?_ (ae_of_all _ h9)
      exact hb.aestronglyMeasurable.inner (continuous_cross
        ((continuous_cutoffCoeff rn).smul continuous_id) hA.continuous).aestronglyMeasurable
    simp only [h6] at h4
    rw [integral_add i1 i3, h5, one_mul] at h4
    have h11 : (∫ xx, ⟪bb xx, curl AA xx⟫) - (∫ xx in Metric.ball 0 RR, ⟪KK xx, AA xx⟫)
        = -∫ xx, ⟪bb xx, cross (cutoffCoeff rn xx • xx) (AA xx)⟫ := by linarith
    rw [h11, abs_neg, ← Real.norm_eq_abs]
    calc ‖∫ xx, ⟪bb xx, cross (cutoffCoeff rn xx • xx) (AA xx)⟫‖
        ≤ ∫ xx, CC / rn * (‖bb xx‖ * ‖AA xx‖) :=
          norm_integral_le_of_norm_le (i2.const_mul _) (ae_of_all _ h9)
      _ = _ := by rw [integral_const_mul]; ring
  have hlim : Tendsto (fun rn : ℝ => CC * JJ / rn) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h1 := ge_of_tendsto hlim (by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop RR, eventually_ge_atTop R1] with rn a1 a2 a3
    exact key rn a1 a2 a3)
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _)))

/-- A current that carries a field without current sheets has the mean zero. -/
private lemma mean_current {RR : ℝ} (hR : 0 < RR) {KK bb : E3 → E3} (hF : IsFieldOf 1 (Metric.ball 0 RR) KK bb)
    (ii : Fin 3) : ∫ xx in Metric.ball 0 RR, KK xx ii = 0 := by
  let ch : ContDiffBump (0 : E3) := ⟨RR, 2 * RR, hR, by linarith⟩
  let gg : E3 → ℝ := fun yy => coordCLM ii yy * ch yy
  have hg : ContDiff ℝ ∞ gg := (coordCLM ii).contDiff.mul ch.contDiff
  have hs : HasCompactSupport gg := ch.hasCompactSupport.mul_left
  have h1 := hF.ampere (∇ gg) (contDiff_one (contDiff_gradient hg)) (hasCompactSupport_gradient hs)
  simp only [curl_gradient hg, inner_zero_right, integral_zero, one_mul] at h1
  rw [h1]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun xx hx => ?_
  have h2 : gg =ᶠ[𝓝 xx] coordCLM ii := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with yy hy
    have h3 : ch yy = 1 := ch.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp only [gg, h3, mul_one]
  have h4 : ∇ gg xx = basisVec ii := by
    refine ext_inner_left ℝ fun vv => ?_
    rw [real_inner_comm, inner_grad, h2.fderiv_eq, (coordCLM ii).fderiv, inner_basisVec]
    rfl
  simp only [h4, inner_basisVec]

/-! ### A one-dimensional inequality -/

private lemma mul_cos_le_sin {tt : ℝ} (h0 : 0 < tt) (h1 : tt < Real.pi) :
    tt * Real.cos tt ≤ Real.sin tt := by
  rcases lt_or_ge tt (Real.pi / 2) with h | h
  · have hc : 0 < Real.cos tt := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
    have h2 := (Real.lt_tan h0 h).le
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at h2
    exact h2
  · have hc : Real.cos tt ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    have hs : 0 ≤ Real.sin tt := Real.sin_nonneg_of_nonneg_of_le_pi h0.le h1.le
    nlinarith

private def cotW (kk rr : ℝ) : ℝ := kk * rr ^ 2 * Real.cos (kk * rr) / Real.sin (kk * rr) - rr

private lemma hasDerivAt_cotW {kk rr : ℝ} (hs : Real.sin (kk * rr) ≠ 0) (hr : rr ≠ 0) :
    HasDerivAt (cotW kk) (-(kk ^ 2 * rr ^ 2) - (cotW kk rr / rr) ^ 2) rr := by
  have h1 : HasDerivAt (fun ss : ℝ => kk * ss) kk rr := by
    simpa using (hasDerivAt_id rr).const_mul kk
  have h2 : HasDerivAt (fun ss : ℝ => kk * ss ^ 2) (kk * (2 * rr)) rr := by
    simpa using (hasDerivAt_pow 2 rr).const_mul kk
  have h3 := (h2.fun_mul h1.cos).fun_div h1.sin hs
  have h4 := h3.fun_sub (hasDerivAt_id' rr)
  refine h4.congr_deriv ?_
  have h5 : Real.cos (kk * rr) ^ 2 = 1 - Real.sin (kk * rr) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (kk * rr)]
  unfold cotW
  field_simp
  ring_nf

private lemma radial_dirichlet_aux {ff df : ℝ → ℝ} (hf : ∀ rr, HasDerivAt ff (df rr) rr)
    (hc : Continuous df) {RR : ℝ} (hR : 0 < RR) (h0 : ff RR = 0) {kk : ℝ} (hk : 0 < kk)
    (hkR : kk * RR < Real.pi) :
    kk ^ 2 * ∫ rr in (0 : ℝ)..RR, rr ^ 2 * ff rr ^ 2 ≤ ∫ rr in (0 : ℝ)..RR, rr ^ 2 * df rr ^ 2 := by
  have hfc : Continuous ff := continuous_iff_continuousAt.2 fun rr => (hf rr).continuousAt
  have hgc : Continuous fun rr : ℝ => rr ^ 2 * df rr ^ 2 - kk ^ 2 * (rr ^ 2 * ff rr ^ 2) := by fun_prop
  have hsin : ∀ rr, 0 < rr → rr ≤ RR → 0 < Real.sin (kk * rr) := fun rr h1 h2 =>
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hstep : ∀ ep, 0 < ep → ep < RR →
      0 ≤ ∫ rr in ep..RR, (rr ^ 2 * df rr ^ 2 - kk ^ 2 * (rr ^ 2 * ff rr ^ 2)) := by
    intro ep he heR
    have hder : ∀ rr, 0 < rr → rr ≤ RR → HasDerivAt (fun ss => cotW kk ss * ff ss ^ 2)
        ((-(kk ^ 2 * rr ^ 2) - (cotW kk rr / rr) ^ 2) * ff rr ^ 2
          + cotW kk rr * (2 * ff rr * df rr)) rr := fun rr h1 h2 => by
      have h3 := (hasDerivAt_cotW (hsin rr h1 h2).ne' h1.ne').fun_mul ((hf rr).fun_pow 2)
      refine h3.congr_deriv ?_
      simp
    have h3 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le heR.le
      (g := fun ss => cotW kk ss * ff ss ^ 2)
      (fun rr hr => (hder rr (he.trans_le hr.1) hr.2).continuousAt.continuousWithinAt)
      (fun rr hr => (hder rr (he.trans hr.1) hr.2.le).hasDerivWithinAt)
      (φ := fun rr => rr ^ 2 * df rr ^ 2 - kk ^ 2 * (rr ^ 2 * ff rr ^ 2))
      hgc.continuousOn.integrableOn_Icc
      (fun rr hr => by
        have hr0 : rr ≠ 0 := (he.trans hr.1).ne'
        have h4 : rr ^ 2 * df rr ^ 2 - kk ^ 2 * (rr ^ 2 * ff rr ^ 2)
            - ((-(kk ^ 2 * rr ^ 2) - (cotW kk rr / rr) ^ 2) * ff rr ^ 2
              + cotW kk rr * (2 * ff rr * df rr)) = (rr * df rr - cotW kk rr / rr * ff rr) ^ 2 := by
          field_simp
          ring
        nlinarith [sq_nonneg (rr * df rr - cotW kk rr / rr * ff rr)])
    have h5 : cotW kk ep ≤ 0 := by
      have h6 := hsin ep he heR.le
      have h7 := mul_cos_le_sin (tt := kk * ep) (by positivity) (by nlinarith)
      unfold cotW
      rw [sub_nonpos, div_le_iff₀ h6]
      nlinarith
    simp only [h0] at h3
    have h8 : cotW kk ep * ff ep ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h5 (sq_nonneg _)
    linarith
  have hlim : Tendsto (fun ep => ∫ rr in ep..RR, (rr ^ 2 * df rr ^ 2 - kk ^ 2 * (rr ^ 2 * ff rr ^ 2)))
      (𝓝[>] 0) (𝓝 (∫ rr in (0 : ℝ)..RR, (rr ^ 2 * df rr ^ 2 - kk ^ 2 * (rr ^ 2 * ff rr ^ 2)))) := by
    have h1 : Continuous fun ep =>
        ∫ rr in ep..RR, (rr ^ 2 * df rr ^ 2 - kk ^ 2 * (rr ^ 2 * ff rr ^ 2)) := by
      have h2 := (intervalIntegral.continuous_primitive (μ := volume)
        (fun aa bb => hgc.intervalIntegrable aa bb) RR).neg
      refine h2.congr fun ep => ?_
      rw [intervalIntegral.integral_symm RR ep]; rfl
    exact h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1 := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT hR] with ep hep using hstep ep hep.1 hep.2)
  have i1 : Continuous fun rr : ℝ => rr ^ 2 * df rr ^ 2 := by fun_prop
  have i2 : Continuous fun rr : ℝ => kk ^ 2 * (rr ^ 2 * ff rr ^ 2) := by fun_prop
  rw [intervalIntegral.integral_sub (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at h1
  linarith

private lemma radial_dirichlet {ff df : ℝ → ℝ} (hf : ∀ rr, HasDerivAt ff (df rr) rr)
    (hc : Continuous df) {RR : ℝ} (hR : 0 < RR) (h0 : ff RR = 0) :
    Real.pi ^ 2 * ∫ rr in (0 : ℝ)..RR, rr ^ 2 * ff rr ^ 2
      ≤ RR ^ 2 * ∫ rr in (0 : ℝ)..RR, rr ^ 2 * df rr ^ 2 := by
  have h1 : Tendsto (fun kk : ℝ => kk ^ 2 * ∫ rr in (0 : ℝ)..RR, rr ^ 2 * ff rr ^ 2)
      (𝓝[<] (Real.pi / RR)) (𝓝 ((Real.pi / RR) ^ 2 * ∫ rr in (0 : ℝ)..RR, rr ^ 2 * ff rr ^ 2)) :=
    ((continuous_pow 2).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := le_of_tendsto h1 (by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / RR by positivity)] with kk hk
    exact radial_dirichlet_aux hf hc hR h0 hk.1 ((lt_div_iff₀ hR).1 hk.2))
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
  linarith

/-! ### Spherical means of a continuously differentiable function -/

private lemma integrable_S2 {ff : S2 → ℝ} (hf : Continuous ff) : Integrable ff sphereMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace ff)

private lemma continuous_ray (rr : ℝ) : Continuous fun om : S2 => rr • (om : E3) :=
  (continuous_const_smul rr).comp continuous_subtypeVal

private lemma norm_ray {rr : ℝ} (hr : 0 ≤ rr) (om : S2) : ‖rr • (om : E3)‖ = rr := by
  rw [norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere om, mul_one]

/-- The mean of `w` over the sphere of radius `r`. -/
private def sm (ww : E3 → ℝ) (rr : ℝ) : ℝ := (4 * Real.pi)⁻¹ * ∫ om : S2, ww (rr • (om : E3)) ∂sphereMeasure

private def dsm (ww : E3 → ℝ) (rr : ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ om : S2, ⟪∇ ww (rr • (om : E3)), (om : E3)⟫ ∂sphereMeasure

private lemma hasGradientAt_of {ww : E3 → ℝ} (hw : ContDiff ℝ 1 ww) (xx : E3) :
    HasGradientAt ww (∇ ww xx) xx := (hw.differentiable one_ne_zero xx).hasGradientAt

private lemma hasDerivAt_sm {ww : E3 → ℝ} (hw : ContDiff ℝ 1 ww) (rr : ℝ) :
    HasDerivAt (sm ww) (dsm ww rr) rr := by
  have hcont : Continuous fun pp : ℝ × S2 => ⟪∇ ww (pp.1 • (pp.2 : E3)), (pp.2 : E3)⟫ :=
    ((continuous_gradient hw).comp (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))).inner
      (continuous_subtypeVal.comp continuous_snd)
  obtain ⟨MM, hM⟩ := ((isCompact_Icc (a := rr - 1) (b := rr + 1)).prod
    (isCompact_univ (X := S2))).exists_bound_of_continuousOn hcont.continuousOn
  have hnhds : Icc (rr - 1) (rr + 1) ∈ 𝓝 rr := Icc_mem_nhds (by linarith) (by linarith)
  have h2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sphereMeasure) (𝕜 := ℝ)
    (F := fun (ss : ℝ) (om : S2) => ww (ss • (om : E3)))
    (F' := fun (ss : ℝ) (om : S2) => ⟪∇ ww (ss • (om : E3)), (om : E3)⟫)
    (bound := fun _ => MM) (x₀ := rr) hnhds ?_ ?_ ?_ ?_ (integrable_const MM) ?_
  · exact h2.2.const_mul _
  · exact Eventually.of_forall fun ss => (hw.continuous.comp (continuous_ray ss)).aestronglyMeasurable
  · exact integrable_S2 (hw.continuous.comp (continuous_ray rr))
  · exact (hcont.comp (Continuous.prodMk_right rr)).aestronglyMeasurable
  · exact ae_of_all _ fun om ss hss => hM (ss, om) ⟨hss, mem_univ _⟩
  · refine ae_of_all _ fun om ss hss => ?_
    have h5 : HasDerivAt (fun tt : ℝ => tt • (om : E3)) (om : E3) ss := by
      simpa using (hasDerivAt_id ss).smul_const (om : E3)
    refine ((hasGradientAt_of hw _).hasFDerivAt.comp_hasDerivAt ss h5).congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply]

private lemma continuous_dsm {ww : E3 → ℝ} (hw : ContDiff ℝ 1 ww) : Continuous (dsm ww) := by
  have hcont : Continuous (Function.uncurry fun (rr : ℝ) (om : S2) => ⟪∇ ww (rr • (om : E3)), (om : E3)⟫) :=
    ((continuous_gradient hw).comp (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))).inner
      (continuous_subtypeVal.comp continuous_snd)
  have h1 := continuous_parametric_integral_of_continuous (μ := sphereMeasure) hcont
    (isCompact_univ (X := S2))
  simp only [Measure.restrict_univ] at h1
  exact continuous_const.mul h1

private lemma integral_sphere_co (ii : Fin 3) : ∫ om : S2, (om : E3) ii ∂sphereMeasure = 0 := by
  have h1 := integral_sphere_mul_of_ne (l1 := 0) (l2 := 1) (by norm_num)
    (p1 := MvPolynomial.C 1) (p2 := MvPolynomial.X ii) (MvPolynomial.isHomogeneous_C _ _)
    (MvPolynomial.isHomogeneous_X _ _) (by simp [polyLaplacian])
    (by simp [polyLaplacian, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite])
  simpa [realPoly] using h1

private lemma dsm_zero (ww : E3 → ℝ) : dsm ww 0 = 0 := by
  have hc : ∀ ii : Fin 3, Integrable (fun om : S2 => (om : E3) ii) sphereMeasure := fun ii =>
    integrable_S2 ((EuclideanSpace.proj ii : E3 →L[ℝ] ℝ).continuous.comp continuous_subtypeVal)
  have h1 : ∀ om : S2, ⟪∇ ww ((0 : ℝ) • (om : E3)), (om : E3)⟫
      = (∇ ww 0) 0 * (om : E3) 0 + (∇ ww 0) 1 * (om : E3) 1 + (∇ ww 0) 2 * (om : E3) 2 := fun om => by
    rw [zero_smul, PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  unfold dsm
  simp only [h1]
  rw [integral_add (((hc 0).const_mul _).fun_add ((hc 1).const_mul _)) ((hc 2).const_mul _),
    integral_add ((hc 0).const_mul _) ((hc 1).const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sphere_co, integral_sphere_co, integral_sphere_co]
  simp

/-- The gradient of the radial function `x ↦ sm w |x|`. -/
private def smG (ww : E3 → ℝ) (xx : E3) : E3 := (dsm ww ‖xx‖ / ‖xx‖) • xx

private lemma norm_smG (ww : E3 → ℝ) (xx : E3) : ‖smG ww xx‖ = |dsm ww ‖xx‖| := by
  rcases eq_or_ne xx 0 with h | h
  · simp [smG, h, dsm_zero]
  · have h1 : ‖xx‖ ≠ 0 := norm_ne_zero_iff.2 h
    rw [smG, norm_smul, Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ h1]

private lemma hasFDerivAt_norm_ne {xx : E3} (hx : xx ≠ 0) :
    HasFDerivAt (fun yy : E3 => ‖yy‖) (InnerProductSpace.toDual ℝ E3 (‖xx‖⁻¹ • xx)) xx := by
  have h1 : ‖xx‖ ^ 2 ≠ 0 := by positivity
  have h2 := (hasStrictFDerivAt_norm_sq xx).hasFDerivAt.sqrt h1
  have h3 : (fun yy : E3 => √(‖yy‖ ^ 2)) = fun yy => ‖yy‖ := funext fun yy => Real.sqrt_sq (norm_nonneg _)
  rw [h3, Real.sqrt_sq (norm_nonneg _)] at h2
  refine h2.congr_fderiv ?_
  ext vv
  have h4 : ‖xx‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h5 : ((1 / (2 * ‖xx‖)) • 2 • (innerSL ℝ) xx) vv = 1 / (2 * ‖xx‖) * (2 • ⟪xx, vv⟫) := rfl
  rw [h5, InnerProductSpace.toDual_apply_apply, real_inner_smul_left, nsmul_eq_mul]
  field_simp
  simp

private lemma hasFDerivAt_smN {ww : E3 → ℝ} (hw : ContDiff ℝ 1 ww) (xx : E3) :
    HasFDerivAt (fun yy => sm ww ‖yy‖) (InnerProductSpace.toDual ℝ E3 (smG ww xx)) xx := by
  rcases eq_or_ne xx 0 with h | h
  · subst h
    have h1 : InnerProductSpace.toDual ℝ E3 (smG ww 0) = 0 := by simp [smG]
    rw [h1, hasFDerivAt_iff_isLittleO_nhds_zero]
    have h2 := hasDerivAt_iff_isLittleO_nhds_zero.1 (hasDerivAt_sm hw 0)
    rw [dsm_zero] at h2
    have h3 : Tendsto (fun hh : E3 => ‖hh‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm (E := E3)).tendsto 0
    have h5 : (fun hh : E3 => ‖hh‖) =O[𝓝 0] fun hh : E3 => hh :=
      Asymptotics.isBigO_norm_left.2 (Asymptotics.isBigO_refl _ _)
    have h4 := (h2.comp_tendsto h3).trans_isBigO h5
    simpa [Function.comp_def] using h4
  · refine ((hasDerivAt_sm hw ‖xx‖).comp_hasFDerivAt xx (hasFDerivAt_norm_ne h)).congr_fderiv ?_
    simp only [smG, div_eq_mul_inv, mul_smul, map_smul]

private lemma continuous_smG {ww : E3 → ℝ} (hw : ContDiff ℝ 1 ww) : Continuous (smG ww) := by
  have hd := continuous_dsm hw
  rw [continuous_iff_continuousAt]
  intro xx
  rcases eq_or_ne xx 0 with h | h
  · subst h
    have h1 : Tendsto (fun yy : E3 => |dsm ww ‖yy‖|) (𝓝 0) (𝓝 0) := by
      have h2 := (hd.abs.comp (continuous_norm (E := E3))).tendsto 0
      simpa [Function.comp_def, dsm_zero] using h2
    have h3 : smG ww 0 = 0 := by simp [smG]
    rw [ContinuousAt, h3]
    exact squeeze_zero_norm (fun yy => (norm_smG ww yy).le) h1
  · exact ((hd.continuousAt.comp continuous_norm.continuousAt).div continuous_norm.continuousAt
      (norm_ne_zero_iff.2 h)).smul continuousAt_id

private lemma contDiff_smN {ww : E3 → ℝ} (hw : ContDiff ℝ 1 ww) :
    ContDiff ℝ 1 fun yy : E3 => sm ww ‖yy‖ :=
  contDiff_one_iff_hasFDerivAt.2 ⟨fun xx => InnerProductSpace.toDual ℝ E3 (smG ww xx),
    (InnerProductSpace.toDual ℝ E3).continuous.comp (continuous_smG hw), hasFDerivAt_smN hw⟩

private lemma gradient_smN {ww : E3 → ℝ} (hw : ContDiff ℝ 1 ww) (xx : E3) :
    ∇ (fun yy : E3 => sm ww ‖yy‖) xx = smG ww xx :=
  (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_smN hw xx)).gradient

private lemma sphere_total {ww : E3 → ℝ} (rr : ℝ) :
    ∫ om : S2, ww (rr • (om : E3)) ∂sphereMeasure = 4 * Real.pi * sm ww rr := by
  unfold sm; field_simp

private lemma sphere_const (cc : ℝ) : ∫ _ : S2, cc ∂sphereMeasure = 4 * Real.pi * cc := by
  have h1 := integral_const_mul (μ := sphereMeasure) cc (fun _ : S2 => (1 : ℝ))
  rw [sphere_mass] at h1
  simpa [mul_comm] using h1

private lemma shell_eq_ball (RR : ℝ) : shell 0 RR = Metric.ball (0 : E3) RR := by
  ext xx; simp [shell]

private lemma integrableOn_ball {ff : E3 → ℝ} (hf : Continuous ff) (RR : ℝ) :
    IntegrableOn ff (Metric.ball 0 RR) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) RR)).mono_set
    Metric.ball_subset_closedBall

private lemma integral_ball_polar {RR : ℝ} (hR : 0 < RR) {ff : E3 → ℝ} (hf : Continuous ff) :
    ∫ xx in Metric.ball (0 : E3) RR, ff xx
      = ∫ rr in (0 : ℝ)..RR, rr ^ 2 * ∫ om : S2, ff (rr • (om : E3)) ∂sphereMeasure := by
  rw [← shell_eq_ball]
  exact integral_shell le_rfl hR (by rw [shell_eq_ball]; exact integrableOn_ball hf RR)

private lemma integral_ball_zero {RR : ℝ} (hR : 0 < RR) {ff : E3 → ℝ} (hf : Continuous ff)
    (h0 : ∀ rr : ℝ, 0 < rr → ∫ om : S2, ff (rr • (om : E3)) ∂sphereMeasure = 0) :
    ∫ xx in Metric.ball (0 : E3) RR, ff xx = 0 := by
  rw [integral_ball_polar hR hf, intervalIntegral.integral_of_le hR.le]
  refine setIntegral_eq_zero_of_forall_eq_zero fun rr hr => ?_
  simp [h0 rr hr.1]

/-- For a continuously differentiable `w` with square-integrable gradient, some constant `c` has
`π² ∫_{B_R} (w - c)² ≤ R² ∫ |∇w|²`. -/
private lemma radial_split {ww : E3 → ℝ} (hw : ContDiff ℝ 1 ww)
    (hi : Integrable fun xx => ‖∇ ww xx‖ ^ 2) {RR : ℝ} (hR : 0 < RR) :
    ∃ cc : ℝ, Real.pi ^ 2 * ∫ xx in Metric.ball (0 : E3) RR, (ww xx - cc) ^ 2
      ≤ RR ^ 2 * ∫ xx, ‖∇ ww xx‖ ^ 2 := by
  set mm : E3 → ℝ := fun yy => sm ww ‖yy‖ with hmm
  have hm : ContDiff ℝ 1 mm := contDiff_smN hw
  set aa : E3 → ℝ := fun yy => ww yy - mm yy with haa
  have ha : ContDiff ℝ 1 aa := hw.sub hm
  have hga : ∀ xx, ∇ aa xx = ∇ ww xx - smG ww xx := fun xx => by
    have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_of hw xx)).fun_sub (hasFDerivAt_smN hw xx)
    rw [← map_sub] at h1
    exact (hasGradientAt_iff_hasFDerivAt.2 h1).gradient
  have cW : Continuous (∇ ww) := continuous_gradient hw
  have cG : Continuous (smG ww) := continuous_smG hw
  have cA : Continuous (∇ aa) := continuous_gradient ha
  have hmean : ∀ rr : ℝ, 0 < rr → ∫ om : S2, aa (rr • (om : E3)) ∂sphereMeasure = 0 := fun rr hr => by
    simp only [haa, hmm, norm_ray hr.le]
    rw [integral_sub (integrable_S2 (ff := fun om : S2 => ww (rr • (om : E3)))
      (hw.continuous.comp (continuous_ray rr))) (integrable_const _),
      sphere_total, sphere_const, sub_self]
  -- the two gradients are orthogonal on every sphere
  have hG_ray : ∀ rr : ℝ, 0 < rr → ∀ om : S2, smG ww (rr • (om : E3)) = dsm ww rr • (om : E3) := fun rr hr om => by
    rw [smG, norm_ray hr.le, smul_smul, div_mul_cancel₀ _ hr.ne']
  have horth : ∀ rr : ℝ, 0 < rr →
      ∫ om : S2, ⟪∇ aa (rr • (om : E3)), smG ww (rr • (om : E3))⟫ ∂sphereMeasure = 0 := fun rr hr => by
    have h1 : ∀ om : S2, ⟪∇ aa (rr • (om : E3)), smG ww (rr • (om : E3))⟫
        = dsm ww rr * ⟪∇ ww (rr • (om : E3)), (om : E3)⟫ - dsm ww rr ^ 2 := fun om => by
      rw [hga, hG_ray rr hr, inner_sub_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere om]
      ring
    have i1 : Integrable (fun om : S2 => ⟪∇ ww (rr • (om : E3)), (om : E3)⟫) sphereMeasure :=
      integrable_S2 ((cW.comp (continuous_ray rr)).inner continuous_subtypeVal)
    simp only [h1]
    rw [integral_sub (i1.const_mul _) (integrable_const _), integral_const_mul, sphere_const]
    have h2 : ∫ om : S2, ⟪∇ ww (rr • (om : E3)), (om : E3)⟫ ∂sphereMeasure = 4 * Real.pi * dsm ww rr := by
      unfold dsm; field_simp
    rw [h2]; ring
  have hpt : ∀ xx, ‖∇ ww xx‖ ^ 2 = ‖∇ aa xx‖ ^ 2 + ‖smG ww xx‖ ^ 2 + 2 * ⟪∇ aa xx, smG ww xx⟫ := fun xx => by
    have h1 : ∇ ww xx = ∇ aa xx + smG ww xx := by rw [hga]; abel
    rw [h1, norm_add_sq_real]; ring
  have iA : ∀ rr, IntegrableOn (fun xx => ‖∇ aa xx‖ ^ 2) (Metric.ball 0 rr) := integrableOn_ball (cA.norm.pow 2)
  have iG : ∀ rr, IntegrableOn (fun xx => ‖smG ww xx‖ ^ 2) (Metric.ball 0 rr) := integrableOn_ball (cG.norm.pow 2)
  have hball : ∀ rr : ℝ, 0 < rr → (∫ xx in Metric.ball (0 : E3) rr, ‖∇ aa xx‖ ^ 2)
      + ∫ xx in Metric.ball (0 : E3) rr, ‖smG ww xx‖ ^ 2 ≤ ∫ xx, ‖∇ ww xx‖ ^ 2 := fun rr hr => by
    have h1 := integral_ball_zero hr (cA.inner cG) horth
    have h2 : ∫ xx in Metric.ball (0 : E3) rr, ‖∇ ww xx‖ ^ 2
        = (∫ xx in Metric.ball (0 : E3) rr, ‖∇ aa xx‖ ^ 2)
          + ∫ xx in Metric.ball (0 : E3) rr, ‖smG ww xx‖ ^ 2 := by
      simp only [hpt]
      rw [integral_add ((iA rr).fun_add (iG rr)) ((integrableOn_ball (cA.inner cG) rr).const_mul 2),
        integral_add (iA rr) (iG rr), integral_const_mul, h1]
      ring
    rw [← h2]
    exact setIntegral_le_integral hi (ae_of_all _ fun xx => by positivity)
  have hcov : AECover (volume : Measure E3) atTop fun nn : ℕ => Metric.ball (0 : E3) ((nn : ℝ) + 1) :=
    aecover_ball (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hpos : ∀ nn : ℕ, (0 : ℝ) < (nn : ℝ) + 1 := fun nn => by positivity
  have nA : ∀ rr, 0 ≤ ∫ xx in Metric.ball (0 : E3) rr, ‖∇ aa xx‖ ^ 2 := fun rr =>
    integral_nonneg fun xx => by positivity
  have nG : ∀ rr, 0 ≤ ∫ xx in Metric.ball (0 : E3) rr, ‖smG ww xx‖ ^ 2 := fun rr =>
    integral_nonneg fun xx => by positivity
  have jA : Integrable fun xx => ‖∇ aa xx‖ ^ 2 :=
    hcov.integrable_of_integral_bounded_of_nonneg_ae (∫ xx, ‖∇ ww xx‖ ^ 2) (fun nn => iA _) (ae_of_all _ fun xx => by positivity)
      (Eventually.of_forall fun nn => by linarith [hball _ (hpos nn), nG ((nn : ℝ) + 1)])
  have htot : ∀ rr : ℝ, 0 < rr → (∫ xx, ‖∇ aa xx‖ ^ 2) + ∫ xx in Metric.ball (0 : E3) rr, ‖smG ww xx‖ ^ 2
      ≤ ∫ xx, ‖∇ ww xx‖ ^ 2 := fun rr hr => by
    have h1 := (hcov.integral_tendsto_of_countably_generated jA).add_const
      (∫ xx in Metric.ball (0 : E3) rr, ‖smG ww xx‖ ^ 2)
    refine le_of_tendsto h1 ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop rr)] with nn hn
    refine le_trans ?_ (hball _ (hpos nn))
    refine add_le_add le_rfl ?_
    have hsub : Metric.ball (0 : E3) rr ⊆ Metric.ball 0 ((nn : ℝ) + 1) :=
      Metric.ball_subset_ball (by linarith)
    exact setIntegral_mono_set (iG _) (ae_of_all _ fun xx => sq_nonneg _) (ae_of_all _ hsub)
  -- the part of zero mean
  have htr : RadialTrial aa (∇ aa) :=
    { locallyIntegrable := ha.continuous.locallyIntegrable
      gradient_mem := (memLp_two_iff_integrable_sq_norm cA.aestronglyMeasurable).2 jA
      weak_gradient := fun ph hp hs ii => weak_gradient_of_contDiff ha (hp.of_le (by exact_mod_cast le_top)) hs ii
      zero_mean := ae_of_all _ hmean }
  have h1 := radialEigenvalue_le (ri := 0) (ro := RR) htr
    (by rw [shell_eq_ball]; exact integrableOn_ball (ha.continuous.pow 2) RR)
  rw [radialEigenvalue_scale le_rfl hR, zero_div, radialEigenvalue_ball, shell_eq_ball] at h1
  -- the radial part
  have hu : Continuous fun xx => (mm xx - sm ww RR) ^ 2 := (hm.continuous.sub continuous_const).pow 2
  have hG2 : Continuous fun xx => ‖smG ww xx‖ ^ 2 := cG.norm.pow 2
  have ha2 : Continuous fun xx => aa xx ^ 2 := ha.continuous.pow 2
  have ham : Continuous fun xx => aa xx * (mm xx - sm ww RR) :=
    ha.continuous.mul (hm.continuous.sub continuous_const)
  have h2 : Real.pi ^ 2 * ∫ xx in Metric.ball (0 : E3) RR, (mm xx - sm ww RR) ^ 2
      ≤ RR ^ 2 * ∫ xx in Metric.ball (0 : E3) RR, ‖smG ww xx‖ ^ 2 := by
    have h3 := radial_dirichlet (ff := fun rr => sm ww rr - sm ww RR) (df := dsm ww)
      (fun rr => (hasDerivAt_sm hw rr).sub_const _) (continuous_dsm hw) hR (sub_self _)
    have h4 : ∫ xx in Metric.ball (0 : E3) RR, (mm xx - sm ww RR) ^ 2
        = 4 * Real.pi * ∫ rr in (0 : ℝ)..RR, rr ^ 2 * (sm ww rr - sm ww RR) ^ 2 := by
      rw [integral_ball_polar hR hu, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun rr hr => ?_
      simp only [hmm, norm_ray hr.1.le, sphere_const]
      ring
    have h5 : ∫ xx in Metric.ball (0 : E3) RR, ‖smG ww xx‖ ^ 2
        = 4 * Real.pi * ∫ rr in (0 : ℝ)..RR, rr ^ 2 * dsm ww rr ^ 2 := by
      rw [integral_ball_polar hR hG2, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun rr hr => ?_
      simp only [norm_smG, norm_ray hr.1.le, sphere_const, sq_abs]
      ring
    rw [h4, h5]
    have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * Real.pi by positivity)
    linarith
  -- both parts together
  refine ⟨sm ww RR, ?_⟩
  have h3 : ∫ xx in Metric.ball (0 : E3) RR, aa xx * (mm xx - sm ww RR) = 0 := by
    refine integral_ball_zero hR ham fun rr hr => ?_
    have h4 : ∀ om : S2, mm (rr • (om : E3)) = sm ww rr := fun om => by rw [hmm]; simp only [norm_ray hr.le]
    simp only [h4]
    rw [integral_mul_const, hmean rr hr, zero_mul]
  have h4 : ∫ xx in Metric.ball (0 : E3) RR, (ww xx - sm ww RR) ^ 2
      = (∫ xx in Metric.ball (0 : E3) RR, aa xx ^ 2)
        + ∫ xx in Metric.ball (0 : E3) RR, (mm xx - sm ww RR) ^ 2 := by
    have h5 : ∀ xx, (ww xx - sm ww RR) ^ 2
        = aa xx ^ 2 + (mm xx - sm ww RR) ^ 2 + 2 * (aa xx * (mm xx - sm ww RR)) := fun xx => by
      simp only [haa]; ring
    simp only [h5]
    rw [integral_add ((integrableOn_ball ha2 RR).fun_add (integrableOn_ball hu RR))
        ((integrableOn_ball ham RR).const_mul 2),
      integral_add (integrableOn_ball ha2 RR) (integrableOn_ball hu RR),
      integral_const_mul, h3]
    ring
  have h5 := mul_le_mul_of_nonneg_left (htot RR hR) (show 0 ≤ RR ^ 2 by positivity)
  rw [h4]
  linarith

/-! ### The bound -/

private lemma memLp_of_decay_sq {AA : E3 → E3} (hA : Continuous AA)
    (hd : ∃ CC : ℝ, ∀ xx, ‖AA xx‖ ≤ CC / (1 + ‖xx‖) ^ 2) : MemLp AA 2 volume := by
  obtain ⟨CC, hC⟩ := hd
  rw [memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable]
  have h1 : Integrable (fun xx : E3 => (1 + ‖xx‖) ^ (-(4 : ℝ))) volume :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine (h1.const_mul (CC ^ 2)).mono' (hA.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun xx => ?_)
  have h2 : (0 : ℝ) < 1 + ‖xx‖ := by positivity
  have h3 : (1 + ‖xx‖) ^ (-(4 : ℝ)) = ((1 + ‖xx‖) ^ 4)⁻¹ := by
    rw [Real.rpow_neg h2.le]; norm_cast
  rw [h3, Real.norm_of_nonneg (by positivity)]
  calc ‖AA xx‖ ^ 2 ≤ (CC / (1 + ‖xx‖) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC xx) 2
    _ = CC ^ 2 * ((1 + ‖xx‖) ^ 4)⁻¹ := by field_simp

private lemma norm_sq_sum (vv : E3) : ‖vv‖ ^ 2 = ∑ ii, vv ii ^ 2 := by
  rw [norm_sq_E3, Fin.sum_univ_three]

/-- The integral of the field against a curl. -/
private lemma curl_bound {RR : ℝ} (hR : 0 < RR) {KK bb : E3 → E3}
    (hK : MemLp KK 2 (volume.restrict (Metric.ball 0 RR))) (hF : IsFieldOf 1 (Metric.ball 0 RR) KK bb)
    (hb : MemLp bb 2 volume) {MM : E3 → E3} (hM : ContDiff ℝ ∞ MM) (hs : HasCompactSupport MM) :
    ∫ xx, ⟪bb xx, curl MM xx⟫ ≤ RR / Real.pi * Real.sqrt (∫ xx in Metric.ball 0 RR, ‖KK xx‖ ^ 2)
      * Real.sqrt (∫ xx, ‖curl MM xx‖ ^ 2) := by
  have hL := contDiff_curl hM
  have hLs := hasCompactSupport_curl hs
  set AA : E3 → E3 := biotSavart (curl MM) with hAA
  have hA : ContDiff ℝ 1 AA := contDiff_biotSavart hL hLs
  have hA2 : MemLp AA 2 volume := memLp_of_decay_sq hA.continuous (exists_biotSavart_decay hL.continuous hLs)
  have hcA : curl AA = curl MM := funext fun xx => curl_biotSavart_curl hM hs xx
  have h1 : ∫ xx, ⟪bb xx, curl MM xx⟫ = ∫ xx in Metric.ball 0 RR, ⟪KK xx, AA xx⟫ := by
    rw [← ampere_decay hF hb hA hA2 (by rw [hcA]; exact hLs), hcA]
  have hAi : ∀ ii : Fin 3, ContDiff ℝ 1 fun yy => AA yy ii := fun ii => contDiff_euclidean.1 hA ii
  have hGi : ∀ ii : Fin 3, Integrable fun xx => ‖∇ (fun yy => AA yy ii) xx‖ ^ 2 := fun ii =>
    (memLp_two_iff_integrable_sq_norm (memLp_two_gradient_biotSavart hL hLs ii).aestronglyMeasurable).1
      (memLp_two_gradient_biotSavart hL hLs ii)
  choose cc hcc using fun ii => radial_split (hAi ii) (hGi ii) hR
  let cv : E3 := !₂[cc 0, cc 1, cc 2]
  have hcv : ∀ ii, cv ii = cc ii := fun ii => by fin_cases ii <;> rfl
  let DD : E3 → E3 := fun xx => AA xx - cv
  have hD : Continuous DD := hA.continuous.sub continuous_const
  have hfin : IsFiniteMeasure ((volume : Measure E3).restrict (Metric.ball 0 RR)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have mA : MemLp AA 2 (volume.restrict (Metric.ball 0 RR)) := hA2.restrict _
  have mC : MemLp (fun _ : E3 => cv) 2 (volume.restrict (Metric.ball 0 RR)) := memLp_const cv
  have mD : MemLp DD 2 (volume.restrict (Metric.ball 0 RR)) := mA.sub mC
  -- constants do not contribute
  have h2 : ∫ xx in Metric.ball 0 RR, ⟪KK xx, cv⟫ = 0 := by
    have hKi : ∀ ii : Fin 3, Integrable (fun xx => KK xx ii) (volume.restrict (Metric.ball 0 RR)) := fun ii =>
      (coordCLM ii).integrable_comp (hK.integrable (by norm_num))
    simp only [inner_E3]
    rw [integral_add (((hKi 0).mul_const _).fun_add ((hKi 1).mul_const _)) ((hKi 2).mul_const _),
      integral_add ((hKi 0).mul_const _) ((hKi 1).mul_const _), integral_mul_const, integral_mul_const,
      integral_mul_const, mean_current hR hF, mean_current hR hF, mean_current hR hF]
    simp
  have h3 : ∫ xx in Metric.ball 0 RR, ⟪KK xx, AA xx⟫ = ∫ xx in Metric.ball 0 RR, ⟪KK xx, DD xx⟫ := by
    simp only [DD, inner_sub_right]
    rw [integral_sub (integrable_inner_of hK mA) (integrable_inner_of hK mC), h2, sub_zero]
  -- the inequality for `A - c`
  have h4 : Real.pi ^ 2 * ∫ xx in Metric.ball 0 RR, ‖DD xx‖ ^ 2 ≤ RR ^ 2 * ∫ xx, ‖curl MM xx‖ ^ 2 := by
    have h5 : ∫ xx in Metric.ball 0 RR, ‖DD xx‖ ^ 2
        = ∑ ii, ∫ xx in Metric.ball (0 : E3) RR, (AA xx ii - cc ii) ^ 2 := by
      rw [← integral_finsetSum _ fun ii _ =>
        integrableOn_ball (ff := fun xx => (AA xx ii - cc ii) ^ 2) (((hAi ii).continuous.sub continuous_const).pow 2) RR]
      refine integral_congr_ae (ae_of_all _ fun xx => ?_)
      simp only [norm_sq_sum, DD, PiLp.sub_apply, hcv]
    rw [h5, Finset.mul_sum]
    calc ∑ ii, Real.pi ^ 2 * ∫ xx in Metric.ball (0 : E3) RR, (AA xx ii - cc ii) ^ 2
        ≤ ∑ ii, RR ^ 2 * ∫ xx, ‖∇ (fun yy => AA yy ii) xx‖ ^ 2 := Finset.sum_le_sum fun ii _ => hcc ii
      _ = RR ^ 2 * ∑ ii, ∫ xx, ‖∇ (fun yy => AA yy ii) xx‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ _ := by gcongr; exact gradient_biotSavart_le hL hLs
  have h6 : ∫ xx in Metric.ball 0 RR, ⟪KK xx, DD xx⟫
      ≤ Real.sqrt (∫ xx in Metric.ball 0 RR, ‖KK xx‖ ^ 2) * Real.sqrt (∫ xx in Metric.ball 0 RR, ‖DD xx‖ ^ 2) := by
    refine le_trans ?_ (integral_mul_le_sqrt (fun xx => norm_nonneg (KK xx)) (fun xx => norm_nonneg (DD xx))
      hK.aestronglyMeasurable.norm mD.aestronglyMeasurable.norm
      ((memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).1 hK)
      ((memLp_two_iff_integrable_sq_norm mD.aestronglyMeasurable).1 mD))
    exact integral_mono (integrable_inner_of hK mD) (hK.norm.integrable_mul mD.norm)
      fun xx => real_inner_le_norm _ _
  have h7 : Real.sqrt (∫ xx in Metric.ball 0 RR, ‖DD xx‖ ^ 2)
      ≤ RR / Real.pi * Real.sqrt (∫ xx, ‖curl MM xx‖ ^ 2) := by
    rw [← Real.sqrt_sq (show 0 ≤ RR / Real.pi by positivity), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  rw [h1, h3]
  calc _ ≤ _ := h6
    _ ≤ Real.sqrt (∫ xx in Metric.ball 0 RR, ‖KK xx‖ ^ 2) * (RR / Real.pi * Real.sqrt (∫ xx, ‖curl MM xx‖ ^ 2)) := by
        gcongr
    _ = _ := by ring

/-- A magnetic field `b ∈ L²(ℝ³)` whose curl `K ∈ L²` vanishes outside the ball of radius `R` satisfies
`(π²/R²) ∫_{ℝ³} |b|² ≤ ∫_{B_R} |K|²`. -/
theorem decay_ball_lower {RR : ℝ} (hR : 0 < RR) {KK bb : E3 → E3}
    (hK : MemLp KK 2 (volume.restrict (Metric.ball 0 RR))) (hF : IsFieldOf 1 (Metric.ball 0 RR) KK bb)
    (hb : MemLp bb 2 volume) :
    Real.pi ^ 2 / RR ^ 2 * ∫ xx, ‖bb xx‖ ^ 2 ≤ ∫ xx in Metric.ball 0 RR, ‖KK xx‖ ^ 2 := by
  have h0 : 0 ≤ ∫ xx in Metric.ball 0 RR, ‖KK xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  have h1 := bound_of_curls hb (fun ph hp hs => hF.gauss ph (contDiff_one hp) hs)
    (CC := RR / Real.pi * Real.sqrt (∫ xx in Metric.ball 0 RR, ‖KK xx‖ ^ 2))
    fun MM hM hs => curl_bound hR hK hF hb hM hs
  rw [mul_pow, Real.sq_sqrt h0, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end DynamoLaws
