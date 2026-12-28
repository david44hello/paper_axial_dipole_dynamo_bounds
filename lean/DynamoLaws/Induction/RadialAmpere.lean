-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Basic

/-!
# The radial component of Ampère's law
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient

/-! ## Elementary vector calculus on `E3` -/

private lemma basisVec_apply (i j : Fin 3) : basisVec i j = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [basisVec]

private lemma basisVec_00 : basisVec 0 0 = 1 := by simp [basisVec]
private lemma basisVec_01 : basisVec 0 1 = 0 := by simp [basisVec]
private lemma basisVec_02 : basisVec 0 2 = 0 := by simp [basisVec]
private lemma basisVec_10 : basisVec 1 0 = 0 := by simp [basisVec]
private lemma basisVec_11 : basisVec 1 1 = 1 := by simp [basisVec]
private lemma basisVec_12 : basisVec 1 2 = 0 := by simp [basisVec]
private lemma basisVec_20 : basisVec 2 0 = 0 := by simp [basisVec]
private lemma basisVec_21 : basisVec 2 1 = 0 := by simp [basisVec]
private lemma basisVec_22 : basisVec 2 2 = 1 := by simp [basisVec]

private lemma inner_E3_eq (a b : E3) :
    ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  have hreal : ∀ x y : ℝ, ⟪x, y⟫ = x * y := by
    intro x y
    calc ⟪x, y⟫ = ⟪x • (1 : ℝ), y • (1 : ℝ)⟫ := by simp
      _ = x * (y * ⟪(1 : ℝ), (1 : ℝ)⟫) := by
        rw [real_inner_smul_left, real_inner_comm, real_inner_smul_left]
      _ = x * y := by rw [real_inner_self_eq_norm_sq]; simp
  rw [PiLp.inner_apply, Fin.sum_univ_three, hreal, hreal, hreal]

private lemma norm_sq_E3 (a : E3) : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E3_eq]
  ring

private lemma inner_basisVec_right (y : E3) (i : Fin 3) : ⟪y, basisVec i⟫ = y i := by
  rw [inner_E3_eq]
  fin_cases i <;> simp [basisVec_apply]

private lemma eq_sum_basisVec (x : E3) :
    x = x 0 • basisVec 0 + x 1 • basisVec 1 + x 2 • basisVec 2 := by
  ext i
  fin_cases i <;> simp [basisVec_apply]

private lemma ext_E3 {a b : E3} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  rw [eq_sum_basisVec a, eq_sum_basisVec b, h0, h1, h2]

private lemma cross_apply_0 (a b : E3) : cross a b 0 = a 1 * b 2 - a 2 * b 1 := by simp [cross]
private lemma cross_apply_1 (a b : E3) : cross a b 1 = a 2 * b 0 - a 0 * b 2 := by simp [cross]
private lemma cross_apply_2 (a b : E3) : cross a b 2 = a 0 * b 1 - a 1 * b 0 := by simp [cross]

private lemma curl_apply_0 (F : E3 → E3) (x : E3) :
    curl F x 0 = fderiv ℝ F x (basisVec 1) 2 - fderiv ℝ F x (basisVec 2) 1 := by simp [curl]
private lemma curl_apply_1 (F : E3 → E3) (x : E3) :
    curl F x 1 = fderiv ℝ F x (basisVec 2) 0 - fderiv ℝ F x (basisVec 0) 2 := by simp [curl]
private lemma curl_apply_2 (F : E3 → E3) (x : E3) :
    curl F x 2 = fderiv ℝ F x (basisVec 0) 1 - fderiv ℝ F x (basisVec 1) 0 := by simp [curl]

private lemma cross_zero_left (b : E3) : cross 0 b = 0 := by
  ext i; fin_cases i <;> simp [cross]

private lemma cross_self (a : E3) : cross a a = 0 := by
  ext i; fin_cases i <;> simp [cross] <;> ring

private lemma cross_add_left (a b c : E3) : cross (a + b) c = cross a c + cross b c := by
  ext i; fin_cases i <;> simp [cross] <;> ring

private lemma cross_smul_left (t : ℝ) (a b : E3) : cross (t • a) b = t • cross a b := by
  ext i; fin_cases i <;> simp [cross] <;> ring

private lemma norm_cross_le (a b : E3) : ‖cross a b‖ ≤ ‖a‖ * ‖b‖ := by
  have h : ‖cross a b‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, norm_sq_E3, norm_sq_E3, norm_sq_E3, cross_apply_0, cross_apply_1, cross_apply_2]
    nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]
  set u := ‖cross a b‖
  set v := ‖a‖ * ‖b‖
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := mul_nonneg (norm_nonneg a) (norm_nonneg b)
  nlinarith

private def coordCLM (i : Fin 3) : E3 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma coordCLM_apply (i : Fin 3) (x : E3) : coordCLM i x = x i := by
  simp [coordCLM]

private lemma coordCLM_eq (i : Fin 3) : (fun y : E3 => y i) = ⇑(coordCLM i) :=
  funext fun y => (coordCLM_apply i y).symm

private lemma inner_gradient_eq_fderiv (f : E3 → ℝ) (x v : E3) :
    ⟪∇ f x, v⟫ = fderiv ℝ f x v := by
  have h : (InnerProductSpace.toDual ℝ E3) (∇ f x) = fderiv ℝ f x := by
    rw [gradient, LinearIsometryEquiv.apply_symm_apply]
  have hv := congr_arg (fun L : E3 →L[ℝ] ℝ => L v) h
  simpa using hv

private lemma gradient_apply (f : E3 → ℝ) (x : E3) (i : Fin 3) :
    (∇ f x) i = fderiv ℝ f x (basisVec i) := by
  rw [← inner_basisVec_right, inner_gradient_eq_fderiv]

private lemma contDiff_coord {n : WithTop ℕ∞} {f : E3 → E3} (hf : ContDiff ℝ n f) (i : Fin 3) :
    ContDiff ℝ n (fun x => f x i) := by
  simpa [Function.comp_def, coordCLM_apply] using (coordCLM i).contDiff.comp hf

private lemma contDiff_of_coords {n : WithTop ℕ∞} {f : E3 → E3}
    (h0 : ContDiff ℝ n (fun x => f x 0)) (h1 : ContDiff ℝ n (fun x => f x 1))
    (h2 : ContDiff ℝ n (fun x => f x 2)) : ContDiff ℝ n f := by
  have heq : f = fun x => f x 0 • basisVec 0 + f x 1 • basisVec 1 + f x 2 • basisVec 2 :=
    funext fun x => eq_sum_basisVec (f x)
  rw [heq]
  exact ((h0.smul contDiff_const).add (h1.smul contDiff_const)).add (h2.smul contDiff_const)

private lemma contDiff_cross {n : WithTop ℕ∞} {f g : E3 → E3}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x => cross (f x) (g x)) := by
  refine contDiff_of_coords ?_ ?_ ?_
  · simp only [cross_apply_0]
    exact ((contDiff_coord hf 1).mul (contDiff_coord hg 2)).sub
      ((contDiff_coord hf 2).mul (contDiff_coord hg 1))
  · simp only [cross_apply_1]
    exact ((contDiff_coord hf 2).mul (contDiff_coord hg 0)).sub
      ((contDiff_coord hf 0).mul (contDiff_coord hg 2))
  · simp only [cross_apply_2]
    exact ((contDiff_coord hf 0).mul (contDiff_coord hg 1)).sub
      ((contDiff_coord hf 1).mul (contDiff_coord hg 0))

private lemma continuous_cross {X : Type*} [TopologicalSpace X] {f g : X → E3}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => cross (f x) (g x)) := by
  have hcoord : ∀ (h : X → E3) (i : Fin 3), Continuous h → Continuous (fun x => h x i) :=
    fun h i hh => by simpa [Function.comp_def, coordCLM_apply] using (coordCLM i).continuous.comp hh
  have heq : (fun x => cross (f x) (g x)) = fun x =>
      cross (f x) (g x) 0 • basisVec 0 + cross (f x) (g x) 1 • basisVec 1 +
        cross (f x) (g x) 2 • basisVec 2 :=
    funext fun x => eq_sum_basisVec _
  rw [heq]
  have h0 : Continuous (fun x => cross (f x) (g x) 0) := by
    simp only [cross_apply_0]
    exact ((hcoord f 1 hf).mul (hcoord g 2 hg)).sub ((hcoord f 2 hf).mul (hcoord g 1 hg))
  have h1 : Continuous (fun x => cross (f x) (g x) 1) := by
    simp only [cross_apply_1]
    exact ((hcoord f 2 hf).mul (hcoord g 0 hg)).sub ((hcoord f 0 hf).mul (hcoord g 2 hg))
  have h2 : Continuous (fun x => cross (f x) (g x) 2) := by
    simp only [cross_apply_2]
    exact ((hcoord f 0 hf).mul (hcoord g 1 hg)).sub ((hcoord f 1 hf).mul (hcoord g 0 hg))
  exact ((h0.smul continuous_const).add (h1.smul continuous_const)).add (h2.smul continuous_const)

private lemma contDiff_gradient_smooth {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (∇ f) := by
  change ContDiff ℝ ∞ (fun x => (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ f x))
  exact (InnerProductSpace.toDual ℝ E3).symm.contDiff.comp (hf.fderiv_right (by simp))

private lemma hasCompactSupport_of_vanish {α : Type*} [Zero α] {f : E3 → α} {K : Set E3}
    (hK : IsCompact K) (hf : ∀ x, x ∉ K → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact hK fun x hx =>
    Classical.byContradiction fun h => hx (hf x h)

private lemma fderiv_eq_zero_of_notMem_tsupport {f : E3 → ℝ} {x : E3} (hx : x ∉ tsupport f) :
    fderiv ℝ f x = 0 := by
  have h0 : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (isClosed_tsupport f |>.isOpen_compl.mem_nhds hx) fun y hy =>
      Classical.byContradiction fun hfy => hy (subset_tsupport f hfy)
  rw [h0.fderiv_eq]
  exact (hasFDerivAt_const (0 : ℝ) x).fderiv

private lemma gradient_eq_zero_of_notMem_tsupport {f : E3 → ℝ} {x : E3} (hx : x ∉ tsupport f) :
    ∇ f x = 0 := by
  rw [gradient, fderiv_eq_zero_of_notMem_tsupport hx, map_zero]

private lemma hasCompactSupport_gradient {f : E3 → ℝ} (hs : HasCompactSupport f) :
    HasCompactSupport (∇ f) :=
  hasCompactSupport_of_vanish hs.isCompact fun _ hx => gradient_eq_zero_of_notMem_tsupport hx

private lemma fderiv_coord {f : E3 → E3} {x : E3} (hf : DifferentiableAt ℝ f x)
    (i : Fin 3) (v : E3) :
    fderiv ℝ (fun y => f y i) x v = fderiv ℝ f x v i := by
  have h : HasFDerivAt (fun y => coordCLM i (f y)) ((coordCLM i).comp (fderiv ℝ f x)) x :=
    (coordCLM i).hasFDerivAt.comp x hf.hasFDerivAt
  have h' : fderiv ℝ (fun y => f y i) x = (coordCLM i).comp (fderiv ℝ f x) := by
    simpa [Function.comp_def, coordCLM_apply] using h.fderiv
  rw [h', ContinuousLinearMap.comp_apply, coordCLM_apply]

private lemma fderiv_mul_coord {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (j k : Fin 3) :
    fderiv ℝ (fun y => f y * y j) x (basisVec k) =
      fderiv ℝ f x (basisVec k) * x j + f x * basisVec k j := by
  have h1 : HasFDerivAt (fun y : E3 => y j) (coordCLM j) x := by
    rw [coordCLM_eq]; exact (coordCLM j).hasFDerivAt
  rw [(hf.hasFDerivAt.fun_mul h1).fderiv]
  simp [coordCLM_apply] <;> ring

private lemma fderiv_mul_coord_sub {f g : E3 → ℝ} {x : E3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j l k : Fin 3) :
    fderiv ℝ (fun y => f y * y j - g y * y l) x (basisVec k) =
      (fderiv ℝ f x (basisVec k) * x j + f x * basisVec k j) -
      (fderiv ℝ g x (basisVec k) * x l + g x * basisVec k l) := by
  have hfj : DifferentiableAt ℝ (fun y : E3 => y j) x := by
    rw [coordCLM_eq]; exact (coordCLM j).differentiableAt
  have hgl : DifferentiableAt ℝ (fun y : E3 => y l) x := by
    rw [coordCLM_eq]; exact (coordCLM l).differentiableAt
  have h1 : DifferentiableAt ℝ (fun y => f y * y j) x := hf.fun_mul hfj
  have h2 : DifferentiableAt ℝ (fun y => g y * y l) x := hg.fun_mul hgl
  have h3 : fderiv ℝ (fun y => f y * y j - g y * y l) x (basisVec k) =
      fderiv ℝ (fun y => f y * y j) x (basisVec k) -
      fderiv ℝ (fun y => g y * y l) x (basisVec k) := by
    rw [(h1.hasFDerivAt.fun_sub h2.hasFDerivAt).fderiv]
    simp
  rw [h3, fderiv_mul_coord hf j k, fderiv_mul_coord hg l k]

private lemma fderiv_gradient_coord_symm {ch : E3 → ℝ} (hc : ContDiff ℝ ∞ ch) (x : E3)
    (i j : Fin 3) :
    fderiv ℝ (fun y => ∇ ch y i) x (basisVec j) =
      fderiv ℝ (fun y => ∇ ch y j) x (basisVec i) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ ch) := hc.fderiv_right (by simp)
  have hD_diff : DifferentiableAt ℝ (fderiv ℝ ch) x := hD.differentiable (by simp) x
  have heval : ∀ (a b : Fin 3),
      fderiv ℝ (fun y => ∇ ch y a) x (basisVec b) =
        fderiv ℝ (fderiv ℝ ch) x (basisVec b) (basisVec a) := by
    intro a b
    have hfun : (fun y => ∇ ch y a) =
        fun y => (ContinuousLinearMap.apply ℝ ℝ (basisVec a)) (fderiv ℝ ch y) :=
      funext fun y => gradient_apply ch y a
    rw [hfun]
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (basisVec a)).hasFDerivAt.comp x
      hD_diff.hasFDerivAt
    have h3 := congr_arg (fun L : E3 →L[ℝ] ℝ => L (basisVec b)) hcomp.fderiv
    simpa [Function.comp_def] using h3
  rw [heval i j, heval j i]
  exact second_derivative_symmetric
    (fun y => (hc.differentiable (by simp) y).hasFDerivAt)
    hD_diff.hasFDerivAt (basisVec j) (basisVec i)

/-- The scalar Laplacian `Δf = ∑_i ∂_i ∂_i f`. -/
private def laplacian (f : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => ∇ f y i) x (basisVec i)

private lemma gradient_inner_id_grad {ch : E3 → ℝ} (hc : ContDiff ℝ ∞ ch) (x : E3) (k : Fin 3) :
    ∇ (fun y => ⟪y, ∇ ch y⟫) x k =
      (fderiv ℝ (fun y => ∇ ch y 0) x (basisVec k) * x 0 + ∇ ch x 0 * basisVec k 0) +
      (fderiv ℝ (fun y => ∇ ch y 1) x (basisVec k) * x 1 + ∇ ch x 1 * basisVec k 1) +
      (fderiv ℝ (fun y => ∇ ch y 2) x (basisVec k) * x 2 + ∇ ch x 2 * basisVec k 2) := by
  have hgc : ContDiff ℝ ∞ (∇ ch) := contDiff_gradient_smooth hc
  have hg : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => ∇ ch y i) x :=
    fun i => (contDiff_coord hgc i).differentiable (by simp) x
  have hp : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : E3 => y i) x := fun i => by
    rw [coordCLM_eq]; exact (coordCLM i).differentiableAt
  have hfun : (fun y : E3 => ⟪y, ∇ ch y⟫) =
      fun y => (∇ ch y 0 * y 0 + ∇ ch y 1 * y 1) + ∇ ch y 2 * y 2 := by
    funext y; rw [inner_E3_eq]; ring
  rw [gradient_apply, hfun]
  have h01 : DifferentiableAt ℝ (fun y => ∇ ch y 0 * y 0 + ∇ ch y 1 * y 1) x :=
    ((hg 0).fun_mul (hp 0)).fun_add ((hg 1).fun_mul (hp 1))
  have h2 : DifferentiableAt ℝ (fun y => ∇ ch y 2 * y 2) x := (hg 2).fun_mul (hp 2)
  have ha : fderiv ℝ (fun y => (∇ ch y 0 * y 0 + ∇ ch y 1 * y 1) + ∇ ch y 2 * y 2) x (basisVec k) =
      fderiv ℝ (fun y => ∇ ch y 0 * y 0 + ∇ ch y 1 * y 1) x (basisVec k) +
      fderiv ℝ (fun y => ∇ ch y 2 * y 2) x (basisVec k) := by
    rw [(h01.hasFDerivAt.fun_add h2.hasFDerivAt).fderiv]; simp
  have hb : fderiv ℝ (fun y => ∇ ch y 0 * y 0 + ∇ ch y 1 * y 1) x (basisVec k) =
      fderiv ℝ (fun y => ∇ ch y 0 * y 0) x (basisVec k) +
      fderiv ℝ (fun y => ∇ ch y 1 * y 1) x (basisVec k) := by
    rw [(((hg 0).fun_mul (hp 0)).hasFDerivAt.fun_add ((hg 1).fun_mul (hp 1)).hasFDerivAt).fderiv]
    simp
  rw [ha, hb, fderiv_mul_coord (hg 0) 0 k, fderiv_mul_coord (hg 1) 1 k,
    fderiv_mul_coord (hg 2) 2 k]

private lemma curl_cross_grad {ch : E3 → ℝ} (hc : ContDiff ℝ ∞ ch) (x : E3) :
    curl (fun y => cross (∇ ch y) y) x =
      ∇ ch x + ∇ (fun y => ⟪y, ∇ ch y⟫) x - laplacian ch x • x := by
  have hgc : ContDiff ℝ ∞ (∇ ch) := contDiff_gradient_smooth hc
  have hg : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => ∇ ch y i) x :=
    fun i => (contDiff_coord hgc i).differentiable (by simp) x
  have hΦ : DifferentiableAt ℝ (fun y => cross (∇ ch y) y) x :=
    (contDiff_cross hgc contDiff_id).differentiable (by simp) x
  have s01 := fderiv_gradient_coord_symm hc x 0 1
  have s02 := fderiv_gradient_coord_symm hc x 0 2
  have s12 := fderiv_gradient_coord_symm hc x 1 2
  refine ext_E3 ?_ ?_ ?_
  · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      curl_apply_0, ← fderiv_coord hΦ, cross_apply_1, cross_apply_2,
      fderiv_mul_coord_sub (hg 0) (hg 1) 1 0 1, fderiv_mul_coord_sub (hg 2) (hg 0) 0 2 2,
      gradient_inner_id_grad hc x 0, laplacian, Fin.sum_univ_three,
      basisVec_00, basisVec_01, basisVec_02, basisVec_10, basisVec_11, basisVec_12,
      basisVec_20, basisVec_21, basisVec_22]
    rw [s01, s02]
    ring
  · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      curl_apply_1, ← fderiv_coord hΦ, cross_apply_0, cross_apply_2,
      fderiv_mul_coord_sub (hg 1) (hg 2) 2 1 2, fderiv_mul_coord_sub (hg 0) (hg 1) 1 0 0,
      gradient_inner_id_grad hc x 1, laplacian, Fin.sum_univ_three,
      basisVec_00, basisVec_01, basisVec_02, basisVec_10, basisVec_11, basisVec_12,
      basisVec_20, basisVec_21, basisVec_22]
    rw [s01, s12]
    ring
  · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      curl_apply_2, ← fderiv_coord hΦ, cross_apply_0, cross_apply_1,
      fderiv_mul_coord_sub (hg 2) (hg 0) 0 2 0, fderiv_mul_coord_sub (hg 1) (hg 2) 2 1 1,
      gradient_inner_id_grad hc x 2, laplacian, Fin.sum_univ_three,
      basisVec_00, basisVec_01, basisVec_02, basisVec_10, basisVec_11, basisVec_12,
      basisVec_20, basisVec_21, basisVec_22]
    rw [s02, s12]
    ring

/-! ## Integration by parts on `E3` -/

private lemma integral_fderiv_eq_zero {h : E3 → ℝ} (hh : ContDiff ℝ 1 h)
    (hs : HasCompactSupport h) (v : E3) :
    ∫ x, fderiv ℝ h x v = 0 := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : E3)
  set R' : ℝ := max R 0 + ‖v‖
  have hfc : Continuous (fun x => fderiv ℝ h x v) :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := hs.isCompact.exists_bound_of_continuousOn hfc.continuousOn
  set M' : ℝ := max M 0
  have hbound_df : ∀ x : E3, ‖fderiv ℝ h x v‖ ≤ M' := fun x => by
    by_cases hx : x ∈ tsupport h
    · exact le_trans (hM x hx) (le_max_left _ _)
    · rw [fderiv_eq_zero_of_notMem_tsupport hx]
      simp [M']
  let t : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have ht_pos : ∀ n, 0 < t n := fun n => by positivity
  have ht_le : ∀ n, t n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ht_tendsto : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let F : ℕ → E3 → ℝ := fun n x => (t n)⁻¹ * (h (x + t n • v) - h x)
  have h_int : Integrable h volume := hh.continuous.integrable_of_hasCompactSupport hs
  have hF_int_zero : ∀ n, ∫ x, F n x = 0 := fun n => by
    dsimp [F]
    rw [integral_const_mul, integral_sub (h_int.comp_add_right (t n • v)) h_int,
      integral_add_right_eq_self h (t n • v), sub_self, mul_zero]
  let bound : E3 → ℝ := (Metric.closedBall (0 : E3) R').indicator (fun _ => M')
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : E3) R'))
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n =>
    (continuous_const.mul
      ((hh.continuous.comp (continuous_id.add continuous_const)).sub hh.continuous)).aestronglyMeasurable
  have hF_bound : ∀ n, ∀ᵐ x, ‖F n x‖ ≤ bound x := fun n => Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : E3) R'
    · dsimp only [bound]
      rw [Set.indicator_of_mem hx]
      let g : ℝ → ℝ := fun s => h (x + s • v)
      have hg : ∀ s : ℝ, HasDerivAt g (fderiv ℝ h (x + s • v) v) s := fun s => by
        have h1 : HasDerivAt (fun u : ℝ => x + u • v) v s := by
          simpa using ((hasDerivAt_id s).smul_const v).const_add x
        exact (hh.differentiable one_ne_zero (x + s • v)).hasFDerivAt.comp_hasDerivAt s h1
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun s => fderiv ℝ h (x + s • v) v)
        (ht_pos n) (fun s _ => (hg s).continuousAt.continuousWithinAt) (fun s _ => hg s)
      have hFn : F n x = fderiv ℝ h (x + c • v) v := by
        rw [hc]
        simp [F, g, div_eq_inv_mul]
      rw [hFn]
      exact hbound_df (x + c • v)
    · dsimp only [bound]
      rw [Set.indicator_of_notMem hx]
      have hxnorm : R' < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hx1 : x ∉ tsupport h := fun hmem => by
        have := hR hmem
        simp only [Metric.mem_closedBall, dist_zero_right] at this
        linarith [le_max_left R 0, norm_nonneg v]
      have hx2 : x + t n • v ∉ tsupport h := fun hmem => by
        have hle := hR hmem
        simp only [Metric.mem_closedBall, dist_zero_right] at hle
        have htri : ‖x‖ ≤ ‖x + t n • v‖ + ‖t n • v‖ := by
          simpa using norm_add_le (x + t n • v) (-(t n • v))
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt (ht_pos n))] at htri
        have htv : t n * ‖v‖ ≤ ‖v‖ := by nlinarith [ht_le n, norm_nonneg v]
        linarith [le_max_left R 0]
      have h0a : h x = 0 := Classical.byContradiction fun hne => hx1 (subset_tsupport h hne)
      have h0b : h (x + t n • v) = 0 :=
        Classical.byContradiction fun hne => hx2 (subset_tsupport h hne)
      simp [F, h0a, h0b]
  have hF_lim : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (fderiv ℝ h x v)) :=
    Filter.Eventually.of_forall fun x => by
      have h1 : HasDerivAt (fun u : ℝ => x + u • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hg0 : HasDerivAt (fun s : ℝ => h (x + s • v)) (fderiv ℝ h x v) 0 := by
        have h0 := (hh.differentiable one_ne_zero (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 h1
        rw [zero_smul, add_zero] at h0
        exact h0
      have hsl := hasDerivAt_iff_tendsto_slope_zero.1 hg0
      have ht' : Tendsto t atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht_tendsto
          (Filter.Eventually.of_forall fun n => ne_of_gt (ht_pos n))
      simpa [F, Function.comp_def, smul_eq_mul] using hsl.comp ht'
  have hlim := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  have hzero : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 0) := by
    simpa [hF_int_zero] using tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)
  exact tendsto_nhds_unique hlim hzero

private lemma integral_mul_fderiv_eq_neg {w g : E3 → ℝ} (hw : ContDiff ℝ 1 w)
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (v : E3) :
    ∫ x, w x * fderiv ℝ g x v = -∫ x, fderiv ℝ w x v * g x := by
  have hwg : ContDiff ℝ 1 (fun x => w x * g x) := hw.mul hg
  have hwgs : HasCompactSupport (fun x => w x * g x) :=
    hasCompactSupport_of_vanish hgs.isCompact fun x hx => by
      have : g x = 0 := Classical.byContradiction fun hne => hx (subset_tsupport g hne)
      simp [this]
  have hzero := integral_fderiv_eq_zero hwg hwgs v
  have hprod : ∀ x, fderiv ℝ (fun y => w y * g y) x v =
      fderiv ℝ w x v * g x + w x * fderiv ℝ g x v := fun x => by
    rw [((hw.differentiable one_ne_zero x).hasFDerivAt.fun_mul
      (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    simp <;> ring
  have hi1 : Integrable (fun x => fderiv ℝ w x v * g x) volume :=
    (((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hg.continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish hgs.isCompact fun x hx => by
          have : g x = 0 := Classical.byContradiction fun hne => hx (subset_tsupport g hne)
          simp [this])
  have hi2 : Integrable (fun x => w x * fderiv ℝ g x v) volume :=
    (hw.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish hgs.isCompact fun x hx => by
        simp [fderiv_eq_zero_of_notMem_tsupport hx])
  have hsum : (∫ x, fderiv ℝ w x v * g x) + ∫ x, w x * fderiv ℝ g x v = 0 := by
    rw [← integral_add hi1 hi2]
    simpa only [hprod] using hzero
  linarith

/-- `∫ ∇w·∇χ = μ₀ ∫_Ω J·(∇χ × x)` for `w = x·B`: the weak form of `-Δw = μ₀ x·(∇ × J)`. -/
theorem integral_gradient_radialField {mu0 : ℝ} {Om : Set E3} {JJ BB : E3 → E3} (hB : Continuous BB)
    (hF : IsFieldOf mu0 Om JJ BB) (hw : ContDiff ℝ 1 (radialField BB)) {ch : E3 → ℝ}
    (hc : ContDiff ℝ ∞ ch) (hs : HasCompactSupport ch) :
    ∫ xx, ⟪∇ (radialField BB) xx, ∇ ch xx⟫ = mu0 * ∫ xx in Om, ⟪JJ xx, cross (∇ ch xx) xx⟫ := by
  have hgc : ContDiff ℝ ∞ (∇ ch) := contDiff_gradient_smooth hc
  have hΦ_smooth : ContDiff ℝ ∞ (fun x => cross (∇ ch x) x) := contDiff_cross hgc contDiff_id
  have hΦ_cs : HasCompactSupport (fun x => cross (∇ ch x) x) :=
    hasCompactSupport_of_vanish hs.isCompact fun x hx => by
      rw [gradient_eq_zero_of_notMem_tsupport hx, cross_zero_left]
  have hamp := hF.ampere (fun x => cross (∇ ch x) x) (hΦ_smooth.of_le (by simp)) hΦ_cs
  let ψ : E3 → ℝ := fun x => ⟪x, ∇ ch x⟫
  have hψ_eq : ψ = fun x => x 0 * ∇ ch x 0 + x 1 * ∇ ch x 1 + x 2 * ∇ ch x 2 :=
    funext fun x => inner_E3_eq x (∇ ch x)
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    rw [hψ_eq]
    exact (((contDiff_coord contDiff_id 0).mul (contDiff_coord hgc 0)).add
      ((contDiff_coord contDiff_id 1).mul (contDiff_coord hgc 1))).add
      ((contDiff_coord contDiff_id 2).mul (contDiff_coord hgc 2))
  have hψ_cs : HasCompactSupport ψ :=
    hasCompactSupport_of_vanish hs.isCompact fun x hx => by
      change ⟪x, ∇ ch x⟫ = 0
      rw [gradient_eq_zero_of_notMem_tsupport hx, inner_zero_right]
  have hlap_cont : Continuous (laplacian ch) := by
    have hsum : laplacian ch = fun x =>
        fderiv ℝ (fun y => ∇ ch y 0) x (basisVec 0) +
        fderiv ℝ (fun y => ∇ ch y 1) x (basisVec 1) +
        fderiv ℝ (fun y => ∇ ch y 2) x (basisVec 2) :=
      funext fun x => by simp [laplacian, Fin.sum_univ_three]
    rw [hsum]
    have hc0 : Continuous (fun x => fderiv ℝ (fun y => ∇ ch y 0) x (basisVec 0)) :=
      ((contDiff_coord hgc 0).continuous_fderiv (by simp)).clm_apply continuous_const
    have hc1 : Continuous (fun x => fderiv ℝ (fun y => ∇ ch y 1) x (basisVec 1)) :=
      ((contDiff_coord hgc 1).continuous_fderiv (by simp)).clm_apply continuous_const
    have hc2 : Continuous (fun x => fderiv ℝ (fun y => ∇ ch y 2) x (basisVec 2)) :=
      ((contDiff_coord hgc 2).continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc0.add hc1).add hc2
  have hlap_cs : HasCompactSupport (laplacian ch) :=
    hasCompactSupport_of_vanish hs.isCompact fun x hx => by
      have hcoord0 : ∀ i : Fin 3, fderiv ℝ (fun y => ∇ ch y i) x = 0 := fun i => by
        refine fderiv_eq_zero_of_notMem_tsupport fun hmem => hx ?_
        have hsub : tsupport (fun y => ∇ ch y i) ⊆ tsupport ch :=
          closure_minimal (fun y hy => Classical.byContradiction fun hnt =>
            hy (by
              change (∇ ch y) i = 0
              rw [gradient_eq_zero_of_notMem_tsupport hnt]; rfl)) (isClosed_tsupport ch)
        exact hsub hmem
      simp [laplacian, hcoord0]
  have h1 : Integrable (fun x => ⟪BB x, ∇ ch x⟫) volume :=
    (hB.inner hgc.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish hs.isCompact fun x hx => by
        simp [gradient_eq_zero_of_notMem_tsupport hx])
  have h2 : Integrable (fun x => ⟪BB x, ∇ ψ x⟫) volume :=
    (hB.inner (contDiff_gradient_smooth hψ_smooth).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish hψ_cs.isCompact fun x hx => by
        simp [gradient_eq_zero_of_notMem_tsupport hx])
  have h3 : Integrable (fun x => laplacian ch x * radialField BB x) volume :=
    (hlap_cont.mul hw.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish hlap_cs.isCompact fun x hx => by
        have : laplacian ch x = 0 :=
          Classical.byContradiction fun hne => hx (subset_tsupport (laplacian ch) hne)
        simp [this])
  have hpoint : ∀ x, ⟪BB x, curl (fun y => cross (∇ ch y) y) x⟫ =
      (⟪BB x, ∇ ch x⟫ + ⟪BB x, ∇ ψ x⟫) - laplacian ch x * radialField BB x := fun x => by
    rw [curl_cross_grad hc x, inner_sub_right, inner_add_right, inner_smul_right,
      real_inner_comm x (BB x)]
    rfl
  have hrhs : mu0 * ∫ x in Om, ⟪JJ x, cross (∇ ch x) x⟫ =
      -∫ x, laplacian ch x * radialField BB x := by
    rw [← hamp]
    simp_rw [hpoint]
    rw [integral_sub (h1.fun_add h2) h3, integral_add h1 h2,
      hF.gauss ch (hc.of_le (by simp)) hs, hF.gauss ψ (hψ_smooth.of_le (by simp)) hψ_cs]
    ring
  rw [hrhs]
  have hcoord_cs : ∀ i : Fin 3, HasCompactSupport (fun y => ∇ ch y i) := fun i =>
    hasCompactSupport_of_vanish hs.isCompact fun x hx => by
      simp [gradient_eq_zero_of_notMem_tsupport hx]
  have hterm_int : ∀ i : Fin 3,
      Integrable (fun x => radialField BB x * fderiv ℝ (fun y => ∇ ch y i) x (basisVec i)) volume :=
    fun i =>
      (hw.continuous.mul (((contDiff_coord hgc i).continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish (hcoord_cs i).isCompact fun x hx => by
          simp [fderiv_eq_zero_of_notMem_tsupport hx])
  have hprod_int : ∀ i : Fin 3,
      Integrable (fun x => ∇ (radialField BB) x i * ∇ ch x i) volume := fun i =>
    (((coordCLM i).continuous.comp (continuous_gradient hw)).mul
      ((coordCLM i).continuous.comp hgc.continuous)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish hs.isCompact fun x hx => by
        simp [gradient_eq_zero_of_notMem_tsupport hx])
  have hibp : ∀ i : Fin 3,
      ∫ x, radialField BB x * fderiv ℝ (fun y => ∇ ch y i) x (basisVec i) =
        -∫ x, ∇ (radialField BB) x i * ∇ ch x i := fun i => by
    have h := integral_mul_fderiv_eq_neg hw ((contDiff_coord hgc i).of_le (by simp)) (hcoord_cs i)
      (basisVec i)
    simp_rw [gradient_apply (radialField BB)]
    exact h
  have hlap_exp : (fun x => laplacian ch x * radialField BB x) = fun x =>
      (radialField BB x * fderiv ℝ (fun y => ∇ ch y 0) x (basisVec 0) +
        radialField BB x * fderiv ℝ (fun y => ∇ ch y 1) x (basisVec 1)) +
        radialField BB x * fderiv ℝ (fun y => ∇ ch y 2) x (basisVec 2) := by
    funext x
    simp only [laplacian, Fin.sum_univ_three]
    ring
  have hgrad_exp : (fun x => ⟪∇ (radialField BB) x, ∇ ch x⟫) = fun x =>
      (∇ (radialField BB) x 0 * ∇ ch x 0 + ∇ (radialField BB) x 1 * ∇ ch x 1) +
        ∇ (radialField BB) x 2 * ∇ ch x 2 := by
    funext x; exact inner_E3_eq _ _
  rw [hlap_exp, hgrad_exp,
    integral_add ((hterm_int 0).fun_add (hterm_int 1)) (hterm_int 2),
    integral_add (hterm_int 0) (hterm_int 1),
    integral_add ((hprod_int 0).fun_add (hprod_int 1)) (hprod_int 2),
    integral_add (hprod_int 0) (hprod_int 1),
    hibp 0, hibp 1, hibp 2]
  ring

/-! ## Mollification and extension to `C¹_c` test functions -/

private lemma contDiff_mollify (b : ContDiffBump (0 : E3)) {ch : E3 → ℝ} (hc : Continuous ch) :
    ContDiff ℝ ∞ (fun x => ∫ y, b.normed volume y * ch (x - y)) := by
  change ContDiff ℝ ∞ (convolution (b.normed volume) ch (ContinuousLinearMap.mul ℝ ℝ) volume)
  exact (b.hasCompactSupport_normed).contDiff_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) b.contDiff_normed hc.locallyIntegrable

private lemma normed_bump_eq_zero_of_le_norm (b : ContDiffBump (0 : E3)) {y : E3}
    (hy : b.rOut ≤ ‖y‖) : b.normed volume y = 0 := by
  refine Function.notMem_support.1 ?_
  rw [b.support_normed_eq]
  simpa [Metric.mem_ball, dist_zero_right] using not_lt.2 hy

private lemma gradient_mollify (b : ContDiffBump (0 : E3)) {ch : E3 → ℝ} (hc : ContDiff ℝ 1 ch)
    (hs : HasCompactSupport ch) (x : E3) :
    ∇ (fun z => ∫ y, b.normed volume y * ch (z - y)) x =
      ∫ y, b.normed volume y • ∇ ch (x - y) := by
  have hfc : Continuous (fderiv ℝ ch) := hc.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := hs.isCompact.exists_bound_of_continuousOn hfc.continuousOn
  set M' : ℝ := max M 0
  have hbound_df : ∀ z : E3, ‖fderiv ℝ ch z‖ ≤ M' := fun z => by
    by_cases hz : z ∈ tsupport ch
    · exact le_trans (hM z hz) (le_max_left _ _)
    · rw [fderiv_eq_zero_of_notMem_tsupport hz]; simp [M']
  let F : E3 → E3 → ℝ := fun z y => b.normed volume y * ch (z - y)
  let F' : E3 → E3 → E3 →L[ℝ] ℝ := fun z y => b.normed volume y • fderiv ℝ ch (z - y)
  let bound : E3 → ℝ := fun y => b.normed volume y * M'
  have hb_int : Integrable (b.normed volume) volume :=
    b.continuous_normed.integrable_of_hasCompactSupport b.hasCompactSupport_normed
  have hF_meas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (F z) volume :=
    Filter.Eventually.of_forall fun z =>
      (b.continuous_normed.mul (hc.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (F x) volume :=
    (b.continuous_normed.mul (hc.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish b.hasCompactSupport_normed.isCompact fun y hy => by
        have : b.normed volume y = 0 :=
          Classical.byContradiction fun hne => hy (subset_tsupport (b.normed volume) hne)
        simp [F, this])
  have hF'_meas : AEStronglyMeasurable (F' x) volume :=
    (b.continuous_normed.smul (hfc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have h_bound : ∀ᵐ y, ∀ z ∈ (univ : Set E3), ‖F' z y‖ ≤ bound y :=
    Filter.Eventually.of_forall fun y z _ => by
      dsimp [F', bound]
      rw [norm_smul, Real.norm_of_nonneg (b.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left (hbound_df (z - y)) (b.nonneg_normed y)
  have h_diff : ∀ᵐ y, ∀ z ∈ (univ : Set E3), HasFDerivAt (fun w => F w y) (F' z y) z :=
    Filter.Eventually.of_forall fun y z _ => by
      have hsub : HasFDerivAt (fun w : E3 => w - y) (ContinuousLinearMap.id ℝ E3) z :=
        (hasFDerivAt_id z).sub_const y
      have hcomp := (hc.differentiable one_ne_zero (z - y)).hasFDerivAt.comp z hsub
      simpa [F, F'] using hcomp.const_mul (b.normed volume y)
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le univ_mem hF_meas hF_int hF'_meas
    h_bound (hb_int.mul_const M') h_diff
  have hF'_int : Integrable (F' x) volume :=
    (hb_int.mul_const M').mono' hF'_meas
      (Filter.Eventually.of_forall fun y => by
        dsimp [F', bound]
        rw [norm_smul, Real.norm_of_nonneg (b.nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (hbound_df (x - y)) (b.nonneg_normed y))
  have hG_int : Integrable (fun y => b.normed volume y • ∇ ch (x - y)) volume :=
    (b.continuous_normed.smul
      ((continuous_gradient hc).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish b.hasCompactSupport_normed.isCompact fun y hy => by
        have : b.normed volume y = 0 :=
          Classical.byContradiction fun hne => hy (subset_tsupport (b.normed volume) hne)
        simp [this])
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient_eq_fderiv, hderiv.fderiv, ContinuousLinearMap.integral_apply hF'_int v]
  have hL : ∫ y, ⟪v, b.normed volume y • ∇ ch (x - y)⟫ =
      ⟪v, ∫ y, b.normed volume y • ∇ ch (x - y)⟫ :=
    integral_inner hG_int v
  rw [real_inner_comm v, ← hL]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have h1 : F' x y v = b.normed volume y * fderiv ℝ ch (x - y) v := by
    dsimp only [F']; simp
  change F' x y v = ⟪v, b.normed volume y • ∇ ch (x - y)⟫
  rw [h1, inner_smul_right, real_inner_comm (∇ ch (x - y)) v, inner_gradient_eq_fderiv]

private lemma mollify_tendsto_of_continuous_cs {G : E3 → E3} (hGc : Continuous G)
    (hsG : HasCompactSupport G) (b : ℕ → ContDiffBump (0 : E3))
    (hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0)) (x : E3) :
    Tendsto (fun n => ∫ y, (b n).normed volume y • G (x - y)) atTop (𝓝 (G x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1 (hsG.uniformContinuous_of_continuous hGc)
    (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hb) δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have hrOut : (b n).rOut < δ := by
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (b n).rOut_pos] at h1
    exact h1
  have hint1 : Integrable (fun y => (b n).normed volume y • G (x - y)) volume :=
    ((b n).continuous_normed.smul
      (hGc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish (b n).hasCompactSupport_normed.isCompact fun y hy => by
        have : (b n).normed volume y = 0 :=
          Classical.byContradiction fun hne => hy (subset_tsupport ((b n).normed volume) hne)
        simp [this])
  have hb_int : Integrable ((b n).normed volume) volume :=
    (b n).continuous_normed.integrable_of_hasCompactSupport (b n).hasCompactSupport_normed
  have hint2 : Integrable (fun y => (b n).normed volume y • G x) volume := hb_int.smul_const (G x)
  have hGx : G x = ∫ y, (b n).normed volume y • G x := by
    rw [integral_smul_const, (b n).integral_normed, one_smul]
  rw [dist_eq_norm, hGx, ← integral_sub hint1 hint2]
  have hsub : (fun y => (b n).normed volume y • G (x - y) - (b n).normed volume y • G x) =
      fun y => (b n).normed volume y • (G (x - y) - G x) :=
    funext fun y => (smul_sub _ _ _).symm
  rw [hsub]
  have hle1 : ‖∫ y, (b n).normed volume y • (G (x - y) - G x)‖ ≤
      ∫ y, ‖(b n).normed volume y • (G (x - y) - G x)‖ :=
    norm_integral_le_integral_norm _
  have hle2 : ∫ y, ‖(b n).normed volume y • (G (x - y) - G x)‖ ≤
      ∫ y, (b n).normed volume y * (ε / 2) := by
    refine integral_mono (hint1.sub hint2 |>.norm.congr (Filter.Eventually.of_forall fun y => by
      simp [smul_sub])) (hb_int.mul_const (ε / 2)) fun y => ?_
    rw [norm_smul, Real.norm_of_nonneg ((b n).nonneg_normed y)]
    by_cases hy : ‖y‖ < (b n).rOut
    · have hd : dist (x - y) x < δ := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact lt_trans hy hrOut
      have hG : ‖G (x - y) - G x‖ ≤ ε / 2 := le_of_lt (by simpa [dist_eq_norm] using huc hd)
      exact mul_le_mul_of_nonneg_left hG ((b n).nonneg_normed y)
    · rw [normed_bump_eq_zero_of_le_norm (b n) (not_lt.1 hy)]
      simp
  have hval : ∫ y, (b n).normed volume y * (ε / 2) = ε / 2 := by
    rw [integral_mul_const, (b n).integral_normed, one_mul]
  linarith

private lemma aestronglyMeasurable_inner {μ : Measure E3} {f g : E3 → E3}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x => ⟪f x, g x⟫) μ := by
  have heq : (fun x => ⟪f x, g x⟫) = fun x =>
      (coordCLM 0 (f x) * coordCLM 0 (g x) + coordCLM 1 (f x) * coordCLM 1 (g x)) +
        coordCLM 2 (f x) * coordCLM 2 (g x) := by
    funext x; simp only [coordCLM_apply, inner_E3_eq]
  rw [heq]
  have hc : ∀ (h : E3 → E3) (i : Fin 3), AEStronglyMeasurable h μ →
      AEStronglyMeasurable (fun x => coordCLM i (h x)) μ :=
    fun h i hh => (coordCLM i).continuous.comp_aestronglyMeasurable hh
  exact (((hc f 0 hf).mul (hc g 0 hg)).add ((hc f 1 hf).mul (hc g 1 hg))).add
    ((hc f 2 hf).mul (hc g 2 hg))

private lemma integral_gradient_radialField_c1 {mu0 : ℝ} {Om : Set E3} {JJ BB : E3 → E3}
    (hB : Continuous BB) (hF : IsFieldOf mu0 Om JJ BB) (hO : MeasurableSet Om)
    (hb : Bornology.IsBounded Om) (hJ : IntegrableOn JJ Om) (hw : ContDiff ℝ 1 (radialField BB))
    {ch : E3 → ℝ} (hc : ContDiff ℝ 1 ch) (hs : HasCompactSupport ch) :
    ∫ xx, ⟪∇ (radialField BB) xx, ∇ ch xx⟫ = mu0 * ∫ xx in Om, ⟪JJ xx, cross (∇ ch xx) xx⟫ := by
  obtain ⟨Rch, hRch⟩ := hs.isCompact.isBounded.subset_closedBall (0 : E3)
  obtain ⟨ROm, hROm⟩ := hb.subset_closedBall (0 : E3)
  let bump : ℕ → ContDiffBump (0 : E3) := fun n =>
    ⟨(2 * ((n : ℝ) + 1))⁻¹, ((n : ℝ) + 1)⁻¹, by positivity, by
      have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      have hmul1 : (2 * ((n : ℝ) + 1))⁻¹ * (2 * ((n : ℝ) + 1)) = 1 :=
        inv_mul_cancel₀ (ne_of_gt hpos2)
      have hmul2 : ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) = 1 :=
        inv_mul_cancel₀ (ne_of_gt hpos1)
      have hinvpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      nlinarith⟩
  have hb_rOut_le : ∀ n, (bump n).rOut ≤ 1 := fun n =>
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hb_tendsto : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let chn : ℕ → E3 → ℝ := fun n x => ∫ y, (bump n).normed volume y * ch (x - y)
  have hchn_smooth : ∀ n, ContDiff ℝ ∞ (chn n) := fun n => contDiff_mollify (bump n) hc.continuous
  set Rsup : ℝ := max Rch 0 + 1
  have hchn_vanish : ∀ n x, x ∉ Metric.closedBall (0 : E3) Rsup → chn n x = 0 := fun n x hx => by
    have hxnorm : Rsup < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : ‖y‖ < (bump n).rOut
    · have hxy : x - y ∉ tsupport ch := fun hmem => by
        have hle := hRch hmem
        simp only [Metric.mem_closedBall, dist_zero_right] at hle
        have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
        linarith [hb_rOut_le n, le_max_left Rch 0]
      have h0 : ch (x - y) = 0 :=
        Classical.byContradiction fun hne => hxy (subset_tsupport ch hne)
      simp [h0]
    · change (bump n).normed volume y * ch (x - y) = 0
      rw [normed_bump_eq_zero_of_le_norm (bump n) (not_lt.1 hy), zero_mul]
  have hchn_cs : ∀ n, HasCompactSupport (chn n) := fun n =>
    hasCompactSupport_of_vanish (isCompact_closedBall (0 : E3) Rsup) (hchn_vanish n)
  have hgrad_chn : ∀ n x, ∇ (chn n) x = ∫ y, (bump n).normed volume y • ∇ ch (x - y) :=
    fun n x => gradient_mollify (bump n) hc hs x
  have hgrad_chn_vanish : ∀ n x, x ∉ Metric.closedBall (0 : E3) Rsup → ∇ (chn n) x = 0 :=
    fun n x hx => by
      have h0 : chn n =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx)
          fun y hy => hchn_vanish n y hy
      rw [gradient, h0.fderiv_eq, (hasFDerivAt_const (0 : ℝ) x).fderiv, map_zero]
  obtain ⟨Mg, hMg⟩ := hs.isCompact.exists_bound_of_continuousOn (continuous_gradient hc).continuousOn
  set Mg' : ℝ := max Mg 0
  have hgrad_ch_bound : ∀ z : E3, ‖∇ ch z‖ ≤ Mg' := fun z => by
    by_cases hz : z ∈ tsupport ch
    · exact le_trans (hMg z hz) (le_max_left _ _)
    · rw [gradient_eq_zero_of_notMem_tsupport hz]; simp [Mg']
  have hgrad_chn_bound : ∀ n x, ‖∇ (chn n) x‖ ≤ Mg' := fun n x => by
    rw [hgrad_chn n x]
    have hb_int : Integrable ((bump n).normed volume) volume :=
      (bump n).continuous_normed.integrable_of_hasCompactSupport (bump n).hasCompactSupport_normed
    have hint : Integrable (fun y => (bump n).normed volume y • ∇ ch (x - y)) volume :=
      ((bump n).continuous_normed.smul
        ((continuous_gradient hc).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish (bump n).hasCompactSupport_normed.isCompact fun y hy => by
          have : (bump n).normed volume y = 0 :=
            Classical.byContradiction fun hne => hy (subset_tsupport ((bump n).normed volume) hne)
          simp [this])
    calc ‖∫ y, (bump n).normed volume y • ∇ ch (x - y)‖
        ≤ ∫ y, ‖(bump n).normed volume y • ∇ ch (x - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (bump n).normed volume y * Mg' := by
          refine integral_mono hint.norm (hb_int.mul_const Mg') fun y => ?_
          rw [norm_smul, Real.norm_of_nonneg ((bump n).nonneg_normed y)]
          exact mul_le_mul_of_nonneg_left (hgrad_ch_bound (x - y)) ((bump n).nonneg_normed y)
      _ = Mg' := by rw [integral_mul_const, (bump n).integral_normed, one_mul]
  have hgrad_tendsto : ∀ x, Tendsto (fun n => ∇ (chn n) x) atTop (𝓝 (∇ ch x)) := fun x => by
    simpa only [hgrad_chn] using
      mollify_tendsto_of_continuous_cs (continuous_gradient hc) (hasCompactSupport_gradient hs)
        bump hb_tendsto x
  have heq_n : ∀ n, ∫ x, ⟪∇ (radialField BB) x, ∇ (chn n) x⟫ =
      mu0 * ∫ x in Om, ⟪JJ x, cross (∇ (chn n) x) x⟫ :=
    fun n => integral_gradient_radialField hB hF hw (hchn_smooth n) (hchn_cs n)
  -- LHS convergence
  let boundL : E3 → ℝ := (Metric.closedBall (0 : E3) Rsup).indicator
    (fun x => ‖∇ (radialField BB) x‖ * Mg')
  have hboundL_int : Integrable boundL volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (((continuous_gradient hw).norm.mul continuous_const).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E3) Rsup))
  have hLHS : Tendsto (fun n => ∫ x, ⟪∇ (radialField BB) x, ∇ (chn n) x⟫) atTop
      (𝓝 (∫ x, ⟪∇ (radialField BB) x, ∇ ch x⟫)) := by
    refine tendsto_integral_of_dominated_convergence boundL ?_ hboundL_int ?_ ?_
    · exact fun n =>
        ((continuous_gradient hw).inner (contDiff_gradient_smooth (hchn_smooth n)).continuous).aestronglyMeasurable
    · exact fun n => Filter.Eventually.of_forall fun x => by
        dsimp only [boundL]
        by_cases hx : x ∈ Metric.closedBall (0 : E3) Rsup
        · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
          exact le_trans (abs_real_inner_le_norm _ _)
            (mul_le_mul_of_nonneg_left (hgrad_chn_bound n x) (norm_nonneg _))
        · rw [Set.indicator_of_notMem hx, hgrad_chn_vanish n x hx, inner_zero_right, norm_zero]
    · exact Filter.Eventually.of_forall fun x =>
        (continuous_const.inner continuous_id).continuousAt.tendsto.comp (hgrad_tendsto x)
  -- RHS convergence
  set ROm' : ℝ := max ROm 0
  let boundR : E3 → ℝ := fun x => ‖JJ x‖ * (Mg' * ROm')
  have hboundR_int : Integrable boundR (volume.restrict Om) :=
    hJ.norm.mul_const (Mg' * ROm')
  have hRHS_inner : Tendsto (fun n => ∫ x in Om, ⟪JJ x, cross (∇ (chn n) x) x⟫) atTop
      (𝓝 (∫ x in Om, ⟪JJ x, cross (∇ ch x) x⟫)) := by
    refine tendsto_integral_of_dominated_convergence boundR ?_ hboundR_int ?_ ?_
    · exact fun n => aestronglyMeasurable_inner hJ.aestronglyMeasurable
        (continuous_cross (contDiff_gradient_smooth (hchn_smooth n)).continuous
          continuous_id).aestronglyMeasurable
    · intro n
      refine (ae_restrict_mem hO).mono fun x hx => ?_
      have hxle : ‖x‖ ≤ ROm' := by
        have : ‖x‖ ≤ ROm := by simpa [Metric.mem_closedBall, dist_zero_right] using hROm hx
        exact le_trans this (le_max_left _ _)
      dsimp only [boundR]
      rw [Real.norm_eq_abs]
      calc |⟪JJ x, cross (∇ (chn n) x) x⟫|
          ≤ ‖JJ x‖ * ‖cross (∇ (chn n) x) x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖JJ x‖ * (‖∇ (chn n) x‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (norm_cross_le _ _) (norm_nonneg _)
        _ ≤ ‖JJ x‖ * (Mg' * ROm') :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hgrad_chn_bound n x) hxle (norm_nonneg _) (le_max_right _ _))
              (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun x => by
        have hcr : Tendsto (fun n => cross (∇ (chn n) x) x) atTop (𝓝 (cross (∇ ch x) x)) :=
          (continuous_cross continuous_id continuous_const).continuousAt.tendsto.comp
            (hgrad_tendsto x)
        exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp hcr
  have hRHS : Tendsto (fun n => mu0 * ∫ x in Om, ⟪JJ x, cross (∇ (chn n) x) x⟫) atTop
      (𝓝 (mu0 * ∫ x in Om, ⟪JJ x, cross (∇ ch x) x⟫)) :=
    hRHS_inner.const_mul mu0
  have hLHS' : Tendsto (fun n => mu0 * ∫ x in Om, ⟪JJ x, cross (∇ (chn n) x) x⟫) atTop
      (𝓝 (∫ x, ⟪∇ (radialField BB) x, ∇ ch x⟫)) := by
    simpa only [← heq_n] using hLHS
  exact tendsto_nhds_unique hLHS' hRHS

/-! ## Dirichlet energy of `radialField BB` -/

private def cutoffTheta (t : ℝ) : ℝ := Real.smoothTransition ((4 - t) / 3)

private lemma contDiff_cutoffTheta : ContDiff ℝ ∞ cutoffTheta :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 3)

private lemma cutoffTheta_nonneg (t : ℝ) : 0 ≤ cutoffTheta t :=
  Real.smoothTransition.nonneg _

private lemma cutoffTheta_le_one (t : ℝ) : cutoffTheta t ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma cutoffTheta_eq_one {t : ℝ} (ht : t ≤ 1) : cutoffTheta t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma cutoffTheta_eq_zero {t : ℝ} (ht : 4 ≤ t) : cutoffTheta t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma deriv_cutoffTheta_eq_zero_of_lt_one {t : ℝ} (ht : t < 1) :
    deriv cutoffTheta t = 0 := by
  have h : cutoffTheta =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs => cutoffTheta_eq_one (le_of_lt hs)
  rw [h.deriv_eq]
  exact (hasDerivAt_const t (1 : ℝ)).deriv

private lemma deriv_cutoffTheta_eq_zero_of_four_lt {t : ℝ} (ht : 4 < t) :
    deriv cutoffTheta t = 0 := by
  have h : cutoffTheta =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => cutoffTheta_eq_zero (le_of_lt hs)
  rw [h.deriv_eq]
  exact (hasDerivAt_const t (0 : ℝ)).deriv

private lemma exists_bound_deriv_cutoffTheta :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |deriv cutoffTheta t| ≤ C := by
  have hcont : Continuous (deriv cutoffTheta) := contDiff_cutoffTheta.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases h1 : t < 1
  · rw [deriv_cutoffTheta_eq_zero_of_lt_one h1, abs_zero]; exact le_max_right _ _
  · by_cases h4 : 4 < t
    · rw [deriv_cutoffTheta_eq_zero_of_four_lt h4, abs_zero]; exact le_max_right _ _
    · have hmem : t ∈ Icc (1 : ℝ) 4 := ⟨not_lt.1 h1, not_lt.1 h4⟩
      exact le_trans (by simpa [Real.norm_eq_abs] using hM t hmem) (le_max_left _ _)

private lemma hasFDerivAt_norm_sq_E3 (x : E3) :
    HasFDerivAt (fun y : E3 => ‖y‖ ^ 2) ((2 : ℝ) • InnerProductSpace.toDual ℝ E3 x) x := by
  have hsq : (fun y : E3 => ‖y‖ ^ 2) =
      fun y => (y 0 * y 0 + y 1 * y 1) + y 2 * y 2 := by
    funext y; rw [norm_sq_E3]; ring
  rw [hsq]
  have hc : ∀ i : Fin 3, HasFDerivAt (fun y : E3 => y i) (coordCLM i) x := fun i => by
    rw [coordCLM_eq]; exact (coordCLM i).hasFDerivAt
  have hsum := (((hc 0).fun_mul (hc 0)).fun_add ((hc 1).fun_mul (hc 1))).fun_add
    ((hc 2).fun_mul (hc 2))
  convert hsum using 1
  ext v
  simp [coordCLM_apply, inner_E3_eq] <;> ring

private lemma contDiff_norm_sq_E3 : ContDiff ℝ ∞ (fun y : E3 => ‖y‖ ^ 2) := by
  have hsq : (fun y : E3 => ‖y‖ ^ 2) =
      fun y => (y 0 * y 0 + y 1 * y 1) + y 2 * y 2 := by
    funext y; rw [norm_sq_E3]; ring
  rw [hsq]
  exact (((contDiff_coord contDiff_id 0).mul (contDiff_coord contDiff_id 0)).add
    ((contDiff_coord contDiff_id 1).mul (contDiff_coord contDiff_id 1))).add
    ((contDiff_coord contDiff_id 2).mul (contDiff_coord contDiff_id 2))

private lemma volume_real_closedBall_E3 {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall (0 : E3) r) =
      r ^ 3 * volume.real (Metric.closedBall (0 : E3) 1) := by
  rw [Measure.real, Measure.real, Measure.addHaar_closedBall' volume (0 : E3) hr]
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  rw [hdim, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr 3)]

/-- The Dirichlet energy of `w = x·B`: `∫_{ℝ³} |∇w|² = μ₀ ∫_Ω J·(∇w × x)`. -/
theorem integral_gradient_radialField_sq {mu0 : ℝ} {Om : Set E3} {JJ BB : E3 → E3}
    (hB : Continuous BB) (hdec : ∃ CC R0 : ℝ, 0 < R0 ∧ ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3)
    (hF : IsFieldOf mu0 Om JJ BB) (hO : MeasurableSet Om) (hb : Bornology.IsBounded Om)
    (hJ : IntegrableOn JJ Om) (hw : ContDiff ℝ 1 (radialField BB)) :
    Integrable (fun xx => ‖∇ (radialField BB) xx‖ ^ 2) ∧
      ∫ xx, ‖∇ (radialField BB) xx‖ ^ 2
        = mu0 * ∫ xx in Om, ⟪JJ xx, cross (∇ (radialField BB) xx) xx⟫ := by
  obtain ⟨CC, R0, hR0, hBB_dec⟩ := hdec
  obtain ⟨ROm, hROm⟩ := hb.subset_closedBall (0 : E3)
  obtain ⟨Cθ, hCθ_nonneg, hCθ⟩ := exists_bound_deriv_cutoffTheta
  set w : E3 → ℝ := radialField BB
  set I0 : ℝ := mu0 * ∫ xx in Om, ⟪JJ xx, cross (∇ w xx) xx⟫
  set M0 : ℝ := |I0|
  set V1 : ℝ := volume.real (Metric.closedBall (0 : E3) 1)
  have hV1_nonneg : 0 ≤ V1 := measureReal_nonneg
  let η : ℝ → E3 → ℝ := fun R x => cutoffTheta (‖x‖ ^ 2 / R ^ 2)
  let ρ : ℝ → E3 → ℝ := fun R x => (η R x) ^ 2
  have hη_nonneg : ∀ R x, 0 ≤ η R x := fun R x => cutoffTheta_nonneg _
  have hη_le_one : ∀ R x, η R x ≤ 1 := fun R x => cutoffTheta_le_one _
  have hρ_nonneg : ∀ R x, 0 ≤ ρ R x := fun R x => sq_nonneg _
  have hρ_le_one : ∀ R x, ρ R x ≤ 1 := fun R x => by
    dsimp [ρ]; nlinarith [hη_nonneg R x, hη_le_one R x]
  have hρ_eq_one : ∀ {R : ℝ} {x : E3}, 0 < R → ‖x‖ ≤ R → ρ R x = 1 := fun {R} {x} hR hx => by
    have hdiv : ‖x‖ ^ 2 / R ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hR)]
      nlinarith [norm_nonneg x]
    simp [ρ, η, cutoffTheta_eq_one hdiv]
  have hρ_eq_zero : ∀ {R : ℝ} {x : E3}, 0 < R → 2 * R ≤ ‖x‖ → ρ R x = 0 := fun {R} {x} hR hx => by
    have hdiv : 4 ≤ ‖x‖ ^ 2 / R ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hR)]
      nlinarith [norm_nonneg x]
    simp [ρ, η, cutoffTheta_eq_zero hdiv]
  have hρ_smooth : ∀ R : ℝ, ContDiff ℝ ∞ (ρ R) := fun R =>
    (contDiff_cutoffTheta.comp (contDiff_norm_sq_E3.div_const (R ^ 2))).pow 2
  have hρ_cs : ∀ {R : ℝ}, 0 < R → HasCompactSupport (ρ R) := fun {R} hR =>
    hasCompactSupport_of_vanish (isCompact_closedBall (0 : E3) (2 * R)) fun x hx => by
      have : 2 * R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      exact hρ_eq_zero hR (le_of_lt this)
  have hgrad_ρ : ∀ {R : ℝ}, 0 < R → ∀ x,
      ∇ (ρ R) x = (4 * η R x * deriv cutoffTheta (‖x‖ ^ 2 / R ^ 2) / R ^ 2) • x := by
    intro R hR x
    have hdiv : HasFDerivAt (fun y : E3 => ‖y‖ ^ 2 / R ^ 2)
        ((R ^ 2)⁻¹ • ((2 : ℝ) • InnerProductSpace.toDual ℝ E3 x)) x := by
      simpa [div_eq_inv_mul] using (hasFDerivAt_norm_sq_E3 x).const_mul (R ^ 2)⁻¹
    have hdθ : HasDerivAt cutoffTheta (deriv cutoffTheta (‖x‖ ^ 2 / R ^ 2)) (‖x‖ ^ 2 / R ^ 2) :=
      (contDiff_cutoffTheta.differentiable (by simp) (‖x‖ ^ 2 / R ^ 2)).hasDerivAt
    have hsq : HasDerivAt (fun t : ℝ => (cutoffTheta t) ^ 2)
        (2 * cutoffTheta (‖x‖ ^ 2 / R ^ 2) * deriv cutoffTheta (‖x‖ ^ 2 / R ^ 2))
        (‖x‖ ^ 2 / R ^ 2) := by
      have h1 : (fun t : ℝ => (cutoffTheta t) ^ 2) = fun t => cutoffTheta t * cutoffTheta t := by
        funext t; ring
      rw [h1]
      convert hdθ.fun_mul hdθ using 1
      ring
    have hcomp : HasFDerivAt (ρ R)
        ((2 * cutoffTheta (‖x‖ ^ 2 / R ^ 2) * deriv cutoffTheta (‖x‖ ^ 2 / R ^ 2)) •
          ((R ^ 2)⁻¹ • ((2 : ℝ) • InnerProductSpace.toDual ℝ E3 x))) x := by
      have h := HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ => (cutoffTheta t) ^ 2) x hsq hdiv
      exact h
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_eq_fderiv, hcomp.fderiv]
    simp [η, inner_smul_left] <;> ring
  have hgrad_ρ_zero_lt : ∀ {R : ℝ} {x : E3}, 0 < R → ‖x‖ < R → ∇ (ρ R) x = 0 := fun {R} {x} hR hx => by
    have hlt : ‖x‖ ^ 2 / R ^ 2 < 1 := by
      rw [div_lt_one (sq_pos_of_pos hR)]
      nlinarith [norm_nonneg x]
    rw [hgrad_ρ hR x, deriv_cutoffTheta_eq_zero_of_lt_one hlt]
    simp
  have hgrad_ρ_zero_gt : ∀ {R : ℝ} {x : E3}, 0 < R → 2 * R < ‖x‖ → ∇ (ρ R) x = 0 :=
    fun {R} {x} hR hx => by
      have hgt : 4 < ‖x‖ ^ 2 / R ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos hR)]
        nlinarith [norm_nonneg x]
      rw [hgrad_ρ hR x, deriv_cutoffTheta_eq_zero_of_four_lt hgt]
      simp
  -- Energy identity for any R ≥ R_min
  set R_min : ℝ := max R0 (max ROm 1)
  have hR_min_pos : 0 < R_min := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  have hR_min_ge_one : 1 ≤ R_min := le_trans (le_max_right _ _) (le_max_right _ _)
  have hR_min_ge_R0 : R0 ≤ R_min := le_max_left _ _
  have hR_min_ge_ROm : ROm ≤ R_min := le_trans (le_max_left _ _) (le_max_right _ _)
  let A : ℝ → ℝ := fun R => ∫ x, ρ R x * ‖∇ w x‖ ^ 2
  let E : ℝ → ℝ := fun R => ∫ x, w x * ⟪∇ w x, ∇ (ρ R) x⟫
  have hA_nonneg : ∀ R, 0 ≤ A R := fun R =>
    integral_nonneg fun x => mul_nonneg (hρ_nonneg R x) (sq_nonneg _)
  have hAE : ∀ {R : ℝ}, R_min ≤ R → A R + E R = I0 := by
    intro R hR
    have hRpos : 0 < R := lt_of_lt_of_le hR_min_pos hR
    let ch : E3 → ℝ := fun x => ρ R x * w x
    have hch_c1 : ContDiff ℝ 1 ch := ((hρ_smooth R).of_le (by simp)).mul hw
    have hch_cs : HasCompactSupport ch :=
      hasCompactSupport_of_vanish (hρ_cs hRpos).isCompact fun x hx => by
        have : ρ R x = 0 :=
          Classical.byContradiction fun hne => hx (subset_tsupport (ρ R) hne)
        simp [ch, this]
    have hgrad_ch : ∀ x, ∇ ch x = ρ R x • ∇ w x + w x • ∇ (ρ R) x := fun x => by
      refine ext_inner_right ℝ fun v => ?_
      rw [inner_gradient_eq_fderiv]
      have hprod : fderiv ℝ ch x = ρ R x • fderiv ℝ w x + w x • fderiv ℝ (ρ R) x :=
        (((hρ_smooth R).differentiable (by simp) x).hasFDerivAt.fun_mul
          (hw.differentiable one_ne_zero x).hasFDerivAt).fderiv
      rw [hprod]
      simp [inner_add_left, inner_smul_left, inner_gradient_eq_fderiv] <;> ring
    have hid := integral_gradient_radialField_c1 hB hF hO hb hJ hw hch_c1 hch_cs
    have hcross_eq : ∀ x ∈ Om, cross (∇ ch x) x = cross (∇ w x) x := fun x hx => by
      have hxnorm : ‖x‖ ≤ R := by
        have hle := hROm hx
        simp only [Metric.mem_closedBall, dist_zero_right] at hle
        linarith
      rw [hgrad_ch x, cross_add_left, cross_smul_left, hgrad_ρ hRpos x, smul_smul,
        cross_smul_left, cross_self, smul_zero, add_zero, hρ_eq_one hRpos hxnorm, one_smul]
    have hRHS_eq : mu0 * ∫ x in Om, ⟪JJ x, cross (∇ ch x) x⟫ = I0 := by
      congr 1
      refine setIntegral_congr_fun hO fun x hx => ?_
      rw [hcross_eq x hx]
    have hiA : Integrable (fun x => ρ R x * ‖∇ w x‖ ^ 2) volume :=
      (((hρ_smooth R).continuous).mul ((continuous_gradient hw).norm.pow 2)).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish (hρ_cs hRpos).isCompact fun x hx => by
          have : ρ R x = 0 :=
            Classical.byContradiction fun hne => hx (subset_tsupport (ρ R) hne)
          simp [this])
    have hiE : Integrable (fun x => w x * ⟪∇ w x, ∇ (ρ R) x⟫) volume :=
      (hw.continuous.mul ((continuous_gradient hw).inner
        (contDiff_gradient_smooth (hρ_smooth R)).continuous)).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish (hρ_cs hRpos).isCompact fun x hx => by
          change w x * ⟪∇ w x, ∇ (ρ R) x⟫ = 0
          rw [gradient_eq_zero_of_notMem_tsupport hx, inner_zero_right, mul_zero])
    have hLHS_eq : ∫ x, ⟪∇ w x, ∇ ch x⟫ = A R + E R := by
      have hpt : ∀ x, ⟪∇ w x, ∇ ch x⟫ = ρ R x * ‖∇ w x‖ ^ 2 + w x * ⟪∇ w x, ∇ (ρ R) x⟫ := fun x => by
        rw [hgrad_ch x, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq]
      simp_rw [hpt]
      exact integral_add hiA hiE
    linarith
  -- Pointwise AM-GM bound on |E R| for any R ≥ R_min and t > 0
  set K : ℝ := 512 * |CC| ^ 2 * Cθ ^ 2 * V1
  have hK_nonneg : 0 ≤ K := by positivity
  have hE_bound : ∀ {R t : ℝ}, R_min ≤ R → 0 < t →
      |E R| ≤ (t / 2) * A R + K / (2 * t * R ^ 3) := by
    intro R t hR ht
    have hRpos : 0 < R := lt_of_lt_of_le hR_min_pos hR
    set b : ℝ := 8 * |CC| * Cθ / R ^ 3
    have hb_nonneg : 0 ≤ b := by positivity
    have hiA : Integrable (fun x => ρ R x * ‖∇ w x‖ ^ 2) volume :=
      (((hρ_smooth R).continuous).mul ((continuous_gradient hw).norm.pow 2)).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish (hρ_cs hRpos).isCompact fun x hx => by
          have : ρ R x = 0 :=
            Classical.byContradiction fun hne => hx (subset_tsupport (ρ R) hne)
          simp [this])
    have hiE : Integrable (fun x => w x * ⟪∇ w x, ∇ (ρ R) x⟫) volume :=
      (hw.continuous.mul ((continuous_gradient hw).inner
        (contDiff_gradient_smooth (hρ_smooth R)).continuous)).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish (hρ_cs hRpos).isCompact fun x hx => by
          change w x * ⟪∇ w x, ∇ (ρ R) x⟫ = 0
          rw [gradient_eq_zero_of_notMem_tsupport hx, inner_zero_right, mul_zero])
    let ind : E3 → ℝ := (Metric.closedBall (0 : E3) (2 * R)).indicator (fun _ => b ^ 2 / (2 * t))
    have hind_int : Integrable ind volume :=
      (integrable_indicator_iff measurableSet_closedBall).2
        (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : E3) (2 * R)))
    have hpt : ∀ x, |w x * ⟪∇ w x, ∇ (ρ R) x⟫| ≤
        (t / 2) * (ρ R x * ‖∇ w x‖ ^ 2) + ind x := fun x => by
      by_cases hlt : ‖x‖ < R
      · rw [hgrad_ρ_zero_lt hRpos hlt, inner_zero_right, mul_zero, abs_zero]
        have h1 : 0 ≤ (t / 2) * (ρ R x * ‖∇ w x‖ ^ 2) := by positivity
        have h2 : 0 ≤ ind x := Set.indicator_nonneg (fun _ _ => by positivity) x
        linarith
      · by_cases hgt : 2 * R < ‖x‖
        · rw [hgrad_ρ_zero_gt hRpos hgt, inner_zero_right, mul_zero, abs_zero]
          have h1 : 0 ≤ (t / 2) * (ρ R x * ‖∇ w x‖ ^ 2) := by positivity
          have h2 : 0 ≤ ind x := Set.indicator_nonneg (fun _ _ => by positivity) x
          linarith
        · have hx_ge : R ≤ ‖x‖ := not_lt.1 hlt
          have hx_le : ‖x‖ ≤ 2 * R := not_lt.1 hgt
          have hx_mem : x ∈ Metric.closedBall (0 : E3) (2 * R) := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hx_le
          dsimp only [ind]
          rw [Set.indicator_of_mem hx_mem]
          have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hRpos hx_ge
          have hBBx : ‖BB x‖ ≤ |CC| / ‖x‖ ^ 3 :=
            le_trans (hBB_dec x (le_trans hR_min_ge_R0 (le_trans hR hx_ge)))
              (div_le_div_of_nonneg_right (le_abs_self CC) (by positivity))
          have hwx : |w x| ≤ |CC| / R ^ 2 := by
            have h1 : |w x| ≤ ‖x‖ * ‖BB x‖ := abs_real_inner_le_norm x (BB x)
            have h2 : ‖x‖ * ‖BB x‖ ≤ |CC| / ‖x‖ ^ 2 := by
              have hmul := mul_le_mul_of_nonneg_left hBBx (le_of_lt hx_pos)
              have hsimp : ‖x‖ * (|CC| / ‖x‖ ^ 3) = |CC| / ‖x‖ ^ 2 := by
                field_simp [ne_of_gt hx_pos] <;> ring
              linarith
            have h3 : |CC| / ‖x‖ ^ 2 ≤ |CC| / R ^ 2 :=
              div_le_div_of_nonneg_left (abs_nonneg CC) (sq_pos_of_pos hRpos)
                (by nlinarith)
            linarith
          have hgρ : ‖∇ (ρ R) x‖ ≤ (8 * Cθ / R) * η R x := by
            rw [hgrad_ρ hRpos x, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < 4), abs_of_nonneg (hη_nonneg R x),
              abs_of_pos (sq_pos_of_pos hRpos)]
            have h1 : 4 * η R x * |deriv cutoffTheta (‖x‖ ^ 2 / R ^ 2)| / R ^ 2 * ‖x‖ ≤
                4 * η R x * Cθ / R ^ 2 * (2 * R) := by
              refine mul_le_mul ?_ hx_le (norm_nonneg x) (div_nonneg (mul_nonneg
                (mul_nonneg (by norm_num) (hη_nonneg R x)) hCθ_nonneg) (sq_nonneg R))
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hCθ _) (by linarith [hη_nonneg R x]))
                (sq_nonneg R)
            have h2 : 4 * η R x * Cθ / R ^ 2 * (2 * R) = (8 * Cθ / R) * η R x := by
              field_simp [ne_of_gt hRpos] <;> ring
            linarith
          set a : ℝ := η R x * ‖∇ w x‖
          have hab : |w x * ⟪∇ w x, ∇ (ρ R) x⟫| ≤ a * b := by
            rw [abs_mul]
            have h1 : |w x| * |⟪∇ w x, ∇ (ρ R) x⟫| ≤ |w x| * (‖∇ w x‖ * ‖∇ (ρ R) x‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
            have h2 : |w x| * (‖∇ w x‖ * ‖∇ (ρ R) x‖) ≤
                (|CC| / R ^ 2) * (‖∇ w x‖ * ((8 * Cθ / R) * η R x)) :=
              mul_le_mul hwx
                (mul_le_mul_of_nonneg_left hgρ (norm_nonneg _))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (by positivity)
            have h3 : (|CC| / R ^ 2) * (‖∇ w x‖ * ((8 * Cθ / R) * η R x)) = a * b := by
              dsimp [a, b]; field_simp [ne_of_gt hRpos] <;> ring
            linarith
          have hamgm : a * b ≤ (t / 2) * a ^ 2 + b ^ 2 / (2 * t) := by
            have hsq : 0 ≤ (t * a - b) ^ 2 / (2 * t) := by positivity
            have hexp : (t * a - b) ^ 2 / (2 * t) = (t / 2) * a ^ 2 - a * b + b ^ 2 / (2 * t) := by
              field_simp [ne_of_gt ht] <;> ring
            linarith
          have ha2 : a ^ 2 = ρ R x * ‖∇ w x‖ ^ 2 := by dsimp [a, ρ]; ring
          rw [ha2] at hamgm
          linarith
    have hint_le : |E R| ≤ ∫ x, ((t / 2) * (ρ R x * ‖∇ w x‖ ^ 2) + ind x) := by
      have h1 : |E R| ≤ ∫ x, |w x * ⟪∇ w x, ∇ (ρ R) x⟫| := by
        dsimp only [E]
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => w x * ⟪∇ w x, ∇ (ρ R) x⟫)
      have hiE_abs : Integrable (fun x => |w x * ⟪∇ w x, ∇ (ρ R) x⟫|) volume := by
        simpa [Real.norm_eq_abs] using hiE.norm
      exact le_trans h1 (integral_mono hiE_abs ((hiA.const_mul (t / 2)).add hind_int) hpt)
    have hind_eval : ∫ x, ind x = (b ^ 2 / (2 * t)) * ((2 * R) ^ 3 * V1) := by
      dsimp [ind]
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
        volume_real_closedBall_E3 (by positivity : (0 : ℝ) ≤ 2 * R), mul_comm]
    have hK_eq : (b ^ 2 / (2 * t)) * ((2 * R) ^ 3 * V1) = K / (2 * t * R ^ 3) := by
      dsimp [b, K]; field_simp [ne_of_gt ht, ne_of_gt hRpos] <;> ring
    rw [integral_add (hiA.const_mul (t / 2)) hind_int, integral_const_mul, hind_eval, hK_eq] at hint_le
    exact hint_le
  -- Uniform bound on A R for R ≥ R_min
  set B_bound : ℝ := 2 * M0 + K
  have hA_bound : ∀ {R : ℝ}, R_min ≤ R → A R ≤ B_bound := by
    intro R hR
    have hR1 : 1 ≤ R := le_trans hR_min_ge_one hR
    have hE1 := hE_bound hR zero_lt_one
    have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ hR1
    have hKdiv : K / (2 * 1 * R ^ 3) ≤ K / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hAM : A R ≤ M0 + |E R| := by
      have := hAE hR
      dsimp only [M0]
      linarith [le_abs_self I0, neg_abs_le (E R)]
    linarith
  -- Monotone convergence for integrability of ‖∇ w‖²
  let Rn : ℕ → ℝ := fun n => R_min + (n : ℝ)
  have hRn_ge : ∀ n, R_min ≤ Rn n := fun n => by
    dsimp [Rn]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hRn_pos : ∀ n, 0 < Rn n := fun n => lt_of_lt_of_le hR_min_pos (hRn_ge n)
  let f : E3 → ℝ := fun x => ‖∇ w x‖ ^ 2
  have hf_cont : Continuous f := (continuous_gradient hw).norm.pow 2
  have hf_int : Integrable f volume := by
    refine ⟨hf_cont.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun x => sq_nonneg _)).2 ?_⟩
    let gn : ℕ → E3 → ℝ := fun n => (Metric.closedBall (0 : E3) (Rn n)).indicator f
    have hgn_meas : ∀ n, Measurable (fun x => ENNReal.ofReal (gn n x)) := fun n =>
      ENNReal.continuous_ofReal.measurable.comp (hf_cont.measurable.indicator measurableSet_closedBall)
    have hgn_mono : Monotone (fun n x => ENNReal.ofReal (gn n x)) := fun m n hmn x => by
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [gn]
      by_cases hx : x ∈ Metric.closedBall (0 : E3) (Rn m)
      · have hx' : x ∈ Metric.closedBall (0 : E3) (Rn n) :=
          Metric.closedBall_subset_closedBall
            (by
              have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
              dsimp only [Rn]; linarith) hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      · rw [Set.indicator_of_notMem hx]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
    have hsup : (fun x => ENNReal.ofReal (f x)) = fun x => ⨆ n, ENNReal.ofReal (gn n x) := by
      funext x
      refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (by
        dsimp only [gn]
        by_cases hx : x ∈ Metric.closedBall (0 : E3) (Rn n)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]; exact sq_nonneg _))
      obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
      have hxmem : x ∈ Metric.closedBall (0 : E3) (Rn n) := by
        simp only [Metric.mem_closedBall, dist_zero_right, Rn]
        linarith
      have hgn_eq : gn n x = f x := Set.indicator_of_mem hxmem f
      rw [← hgn_eq]
      exact le_iSup (fun k => ENNReal.ofReal (gn k x)) n
    have hle_B : ∀ n, ∫⁻ x, ENNReal.ofReal (gn n x) ≤ ENNReal.ofReal B_bound := fun n => by
      have hpt : ∀ x, ENNReal.ofReal (gn n x) ≤ ENNReal.ofReal (ρ (Rn n) x * f x) := fun x => by
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [gn]
        by_cases hx : x ∈ Metric.closedBall (0 : E3) (Rn n)
        · rw [Set.indicator_of_mem hx,
            hρ_eq_one (hRn_pos n) (by simpa [Metric.mem_closedBall, dist_zero_right] using hx),
            one_mul]
        · rw [Set.indicator_of_notMem hx]
          exact mul_nonneg (hρ_nonneg _ _) (sq_nonneg _)
      have hiAn : Integrable (fun x => ρ (Rn n) x * f x) volume :=
        (((hρ_smooth (Rn n)).continuous).mul hf_cont).integrable_of_hasCompactSupport
          (hasCompactSupport_of_vanish (hρ_cs (hRn_pos n)).isCompact fun x hx => by
            have : ρ (Rn n) x = 0 :=
              Classical.byContradiction fun hne => hx (subset_tsupport (ρ (Rn n)) hne)
            simp [this])
      calc ∫⁻ x, ENNReal.ofReal (gn n x)
          ≤ ∫⁻ x, ENNReal.ofReal (ρ (Rn n) x * f x) := lintegral_mono hpt
        _ = ENNReal.ofReal (A (Rn n)) :=
            (ofReal_integral_eq_lintegral_ofReal hiAn
              (Filter.Eventually.of_forall fun x => mul_nonneg (hρ_nonneg _ _) (sq_nonneg _))).symm
        _ ≤ ENNReal.ofReal B_bound := ENNReal.ofReal_le_ofReal (hA_bound (hRn_ge n))
    have hlt : ∫⁻ x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal B_bound := by
      rw [hsup, lintegral_iSup hgn_meas hgn_mono]
      exact iSup_le hle_B
    exact lt_of_le_of_lt hlt ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  -- Dominated convergence: A (Rn n) → ∫ f and E (Rn n) → 0
  have hA_lim : Tendsto (fun n => A (Rn n)) atTop (𝓝 (∫ x, f x)) := by
    refine tendsto_integral_of_dominated_convergence f ?_ hf_int ?_ ?_
    · exact fun n => (((hρ_smooth (Rn n)).continuous).mul hf_cont).aestronglyMeasurable
    · exact fun n => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hρ_nonneg _ _) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (hρ_le_one _ _)
    · exact Filter.Eventually.of_forall fun x => by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hx : ‖x‖ ≤ Rn n := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
          dsimp [Rn]; linarith
        rw [hρ_eq_one (hRn_pos n) hx, one_mul]
  have hE_lim : Tendsto (fun n => E (Rn n)) atTop (𝓝 0) := by
    have hRn_atTop : Tendsto Rn atTop atTop := by
      have h : Rn = fun n : ℕ => (n : ℝ) + R_min := funext fun n => add_comm _ _
      rw [h]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun n => (Rn n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hRn_atTop
    have hupper : Tendsto (fun n => B_bound / 2 * (Rn n)⁻¹ + K / 2 * ((Rn n)⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (hinv.const_mul (B_bound / 2)).add ((hinv.pow 2).const_mul (K / 2))
    refine squeeze_zero_norm (a := fun n => B_bound / 2 * (Rn n)⁻¹ + K / 2 * ((Rn n)⁻¹) ^ 2)
      (fun n => ?_) hupper
    rw [Real.norm_eq_abs]
    have hEn := hE_bound (hRn_ge n) (inv_pos.2 (hRn_pos n))
    have hAn := hA_bound (hRn_ge n)
    have hRn_ne : Rn n ≠ 0 := ne_of_gt (hRn_pos n)
    have hterm1 : (Rn n)⁻¹ / 2 * A (Rn n) ≤ B_bound / 2 * (Rn n)⁻¹ := by
      have : (Rn n)⁻¹ / 2 * A (Rn n) ≤ (Rn n)⁻¹ / 2 * B_bound :=
        mul_le_mul_of_nonneg_left hAn (by positivity)
      linarith
    have hterm2 : K / (2 * (Rn n)⁻¹ * (Rn n) ^ 3) = K / 2 * ((Rn n)⁻¹) ^ 2 := by
      field_simp [hRn_ne] <;> ring
    linarith
  have hsum_lim : Tendsto (fun n => A (Rn n) + E (Rn n)) atTop (𝓝 ((∫ x, f x) + 0)) :=
    hA_lim.add hE_lim
  have hconst_lim : Tendsto (fun n => A (Rn n) + E (Rn n)) atTop (𝓝 I0) := by
    have heq : (fun n => A (Rn n) + E (Rn n)) = fun _ => I0 := funext fun n => hAE (hRn_ge n)
    rw [heq]; exact tendsto_const_nhds
  have hfin := tendsto_nhds_unique hsum_lim hconst_lim
  dsimp only [f, w, I0] at hfin
  linarith

/-! ## Spherical mean of `radialField BB` -/

private lemma contDiff_one_of_hasFDerivAt {f : E3 → ℝ} {f' : E3 → E3 →L[ℝ] ℝ}
    (hf : ∀ x, HasFDerivAt f (f' x) x) (hfc : Continuous f') : ContDiff ℝ 1 f := by
  have heq : fderiv ℝ f = f' := funext fun x => (hf x).fderiv
  exact contDiff_one_iff_fderiv.2 ⟨fun x => (hf x).differentiableAt, by rwa [heq]⟩

private lemma hasFDerivAt_norm_E3 {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E3 => ‖y‖) (‖x‖⁻¹ • InnerProductSpace.toDual ℝ E3 x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hsq : (fun y : E3 => ‖y‖) = fun y => Real.sqrt (‖y‖ ^ 2) :=
    funext fun y => (Real.sqrt_sq (norm_nonneg y)).symm
  rw [hsq]
  have hsqrt : HasDerivAt Real.sqrt (2 * Real.sqrt (‖x‖ ^ 2))⁻¹ (‖x‖ ^ 2) := by
    rw [← one_div]
    exact Real.hasDerivAt_sqrt (ne_of_gt (sq_pos_of_pos hpos))
  have hcomp := hsqrt.comp_hasFDerivAt x (hasFDerivAt_norm_sq_E3 x)
  have he : ‖x‖⁻¹ • InnerProductSpace.toDual ℝ E3 x =
      (2 * Real.sqrt (‖x‖ ^ 2))⁻¹ • ((2 : ℝ) • InnerProductSpace.toDual ℝ E3 x) := by
    rw [Real.sqrt_sq (le_of_lt hpos), smul_smul]
    congr 1
    field_simp
  rw [he]
  exact hcomp

private lemma polar_integral {F : E3 → ℝ} (hF : Integrable F volume) :
    ∫ x : E3, F x =
      ∫ r in Ioi (0 : ℝ), r ^ 2 * ∫ om : S2, F (r • (om : E3)) ∂sphereMeasure := by
  have hmeas0 : (volume : Measure E3).restrict ({0}ᶜ : Set E3) = volume :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)
  have h1 : ∫ x : E3, F x = ∫ x : ({0}ᶜ : Set E3), F x ∂(volume.comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton 0).compl F, hmeas0]
  have hmp : MeasurePreserving (homeomorphUnitSphereProd E3)
      (volume.comap Subtype.val)
      (sphereMeasure.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) :=
    Measure.measurePreserving_homeomorphUnitSphereProd volume
  have hemb : MeasurableEmbedding (homeomorphUnitSphereProd E3) :=
    (homeomorphUnitSphereProd E3).measurableEmbedding
  have hinv : ∀ x : ({0}ᶜ : Set E3),
      (homeomorphUnitSphereProd E3 x).2.1 • ((homeomorphUnitSphereProd E3 x).1 : E3) = (x : E3) :=
    fun x => congr_arg Subtype.val ((homeomorphUnitSphereProd E3).symm_apply_apply x)
  have hemb0 : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E3) → E3) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E3)).compl
  have hF_compl : Integrable (fun x : ({0}ᶜ : Set E3) => F x) (volume.comap Subtype.val) := by
    have hmap : Measure.map (Subtype.val : ({0}ᶜ : Set E3) → E3) (volume.comap Subtype.val) =
        volume.restrict ({0}ᶜ : Set E3) := by
      rw [hemb0.map_comap, Subtype.range_coe]
    refine (hemb0.integrable_map_iff (g := F)).1 ?_
    rw [hmap]
    exact hF.integrableOn
  have hF_prod : Integrable (fun p : S2 × Ioi (0 : ℝ) => F (p.2.1 • (p.1 : E3)))
      (sphereMeasure.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    rw [← hmp.integrable_comp_emb hemb]
    simpa only [Function.comp_def, hinv] using hF_compl
  have h2 : ∫ x : ({0}ᶜ : Set E3), F x ∂(volume.comap Subtype.val) =
      ∫ p : S2 × Ioi (0 : ℝ), F (p.2.1 • (p.1 : E3))
        ∂(sphereMeasure.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    rw [← hmp.integral_comp hemb (fun p : S2 × Ioi (0 : ℝ) => F (p.2.1 • (p.1 : E3)))]
    simp only [hinv]
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by simp [E3]
  rw [h1, h2, integral_prod_symm _ hF_prod, hdim]
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => by finiteness)]
  rw [← integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => r ^ 2 * ∫ om : S2, F (r • (om : E3)) ∂sphereMeasure)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  have hr0 : 0 ≤ (r : ℝ) := le_of_lt r.2
  simp [hr0, sq_nonneg (r : ℝ), smul_eq_mul]

private lemma continuous_sphere_mean {BB : E3 → E3} (hB : Continuous BB) :
    Continuous (fun r : ℝ => ∫ om : S2, radialField BB (r • (om : E3)) ∂sphereMeasure) := by
  haveI : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  have hw_cont : Continuous (radialField BB) := continuous_id.inner hB
  have hF_cont : Continuous (fun p : ℝ × S2 => radialField BB (p.1 • (p.2 : E3))) :=
    hw_cont.comp (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))
  refine continuous_iff_continuousAt.2 fun r0 => ?_
  have hK : IsCompact (Metric.closedBall r0 1 ×ˢ (univ : Set S2)) :=
    (isCompact_closedBall r0 1).prod isCompact_univ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF_cont.continuousOn
  refine continuousAt_of_dominated (bound := fun _ : S2 => max M 0) ?_ ?_
    (integrable_const (max M 0)) ?_
  · exact Filter.Eventually.of_forall fun r =>
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Filter.eventually_of_mem (Metric.closedBall_mem_nhds r0 zero_lt_one) fun r hr =>
      Filter.Eventually.of_forall fun om =>
        le_trans (hM (r, om) ⟨hr, mem_univ om⟩) (le_max_left _ _)
  · exact Filter.Eventually.of_forall fun om =>
      (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- A radial test function `φ(x) = Θ(|x|)` with `∇φ = θ(|x|) x/|x|`. -/
private lemma exists_radial_potential {θ : ℝ → ℝ} (hθ_cont : Continuous θ) {rr δ : ℝ}
    (hδ_pos : 0 < δ) (hrm_pos : 0 < rr - δ) (hθ_zero : ∀ r, δ ≤ |r - rr| → θ r = 0) :
    ∃ φ : E3 → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      ∀ x, ∇ φ x = (θ ‖x‖ * ‖x‖⁻¹) • x := by
  have hI : ∀ a b : ℝ, IntervalIntegrable θ volume a b := fun a b =>
    hθ_cont.intervalIntegrable a b
  let Θ : ℝ → ℝ := fun r => ∫ t in (rr + δ)..r, θ t
  have hΘ_deriv : ∀ r, HasDerivAt Θ (θ r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hI _ _)
      (hθ_cont.stronglyMeasurableAtFilter _ _) hθ_cont.continuousAt
  have hΘ_zero_ge : ∀ r, rr + δ ≤ r → Θ r = 0 := fun r hrle => by
    dsimp [Θ]
    have hcongr : ∀ t ∈ uIcc (rr + δ) r, θ t = 0 := fun t ht => by
      rw [Set.uIcc_of_le hrle] at ht
      have ht1 : rr + δ ≤ t := ht.1
      have hpos : 0 ≤ t - rr := by linarith
      refine hθ_zero t ?_
      rw [abs_of_nonneg hpos]
      linarith
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hΘ_const_le : ∀ r, 0 ≤ r → r ≤ rr - δ → Θ r = Θ 0 := fun r hr0 hrle => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hI (rr + δ) 0) (hI 0 r)
    have h0r : ∫ t in (0 : ℝ)..r, θ t = 0 := by
      have hcongr : ∀ t ∈ uIcc (0 : ℝ) r, θ t = 0 := fun t ht => by
        rw [Set.uIcc_of_le hr0] at ht
        have ht2 : t ≤ r := ht.2
        have hneg : t - rr ≤ 0 := by linarith
        refine hθ_zero t ?_
        rw [abs_of_nonpos hneg]
        linarith
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    dsimp [Θ]
    linarith
  let φ : E3 → ℝ := fun x => Θ ‖x‖
  let φ' : E3 → E3 →L[ℝ] ℝ := fun x => (θ ‖x‖ * ‖x‖⁻¹) • InnerProductSpace.toDual ℝ E3 x
  have hball : ∀ x : E3, ‖x‖ < rr - δ → Metric.ball (0 : E3) (rr - δ) ∈ 𝓝 x := fun x hx =>
    Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)
  have hφ_deriv : ∀ x, HasFDerivAt φ (φ' x) x := fun x => by
    by_cases hx : ‖x‖ < rr - δ
    · have h0 : φ =ᶠ[𝓝 x] fun _ => Θ 0 :=
        Filter.eventually_of_mem (hball x hx) fun y hy => by
            have hy' : ‖y‖ < rr - δ := mem_ball_zero_iff.1 hy
            exact hΘ_const_le ‖y‖ (norm_nonneg y) (le_of_lt hy')
      have hθx : θ ‖x‖ = 0 := hθ_zero ‖x‖ (by
        have hneg : ‖x‖ - rr ≤ 0 := by linarith
        rw [abs_of_nonpos hneg]; linarith)
      have hφ'0 : φ' x = 0 := by simp [φ', hθx]
      rw [hφ'0]
      exact (hasFDerivAt_const (Θ 0) x).congr_of_eventuallyEq h0
    · have hx_ge : rr - δ ≤ ‖x‖ := not_lt.1 hx
      have hx_ne : x ≠ 0 := norm_ne_zero_iff.1 (ne_of_gt (lt_of_lt_of_le hrm_pos hx_ge))
      have hcomp := (hΘ_deriv ‖x‖).comp_hasFDerivAt x (hasFDerivAt_norm_E3 hx_ne)
      have hderiv_eq : θ ‖x‖ • (‖x‖⁻¹ • InnerProductSpace.toDual ℝ E3 x) = φ' x := by
        dsimp only [φ']; rw [smul_smul]
      rw [hderiv_eq] at hcomp
      exact hcomp
  have hφ'_cont : Continuous φ' := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : ‖x‖ < rr - δ
    · have h0 : φ' =ᶠ[𝓝 x] fun _ => (0 : E3 →L[ℝ] ℝ) :=
        Filter.eventually_of_mem (hball x hx) fun y hy => by
            have hy' : ‖y‖ < rr - δ := mem_ball_zero_iff.1 hy
            have hθy : θ ‖y‖ = 0 := hθ_zero ‖y‖ (by
              have hneg : ‖y‖ - rr ≤ 0 := by linarith
              rw [abs_of_nonpos hneg]; linarith)
            simp [φ', hθy]
      exact continuousAt_const.congr h0.symm
    · have hx_ne : ‖x‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le hrm_pos (not_lt.1 hx))
      have h1 : ContinuousAt (fun y : E3 => θ ‖y‖ * ‖y‖⁻¹) x :=
        (hθ_cont.comp continuous_norm).continuousAt.mul
          (continuous_norm.continuousAt.inv₀ hx_ne)
      exact h1.smul (InnerProductSpace.toDual ℝ E3).continuous.continuousAt
  have hφ_c1 : ContDiff ℝ 1 φ := contDiff_one_of_hasFDerivAt hφ_deriv hφ'_cont
  have hφ_cs : HasCompactSupport φ :=
    hasCompactSupport_of_vanish (isCompact_closedBall (0 : E3) (rr + δ)) fun x hx => by
      have : rr + δ < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      exact hΘ_zero_ge ‖x‖ (le_of_lt this)
  have hgrad_φ : ∀ x, ∇ φ x = (θ ‖x‖ * ‖x‖⁻¹) • x := fun x => by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_eq_fderiv, (hφ_deriv x).fderiv]
    simp [φ', inner_smul_left]
  exact ⟨φ, hφ_c1, hφ_cs, hgrad_φ⟩

private lemma radial_moment_eq_zero {BB : E3 → E3} (hB : Continuous BB)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪BB xx, ∇ ph xx⟫ = 0)
    {θ : ℝ → ℝ} (hθ_cont : Continuous θ) {rr δ : ℝ}
    (hδ_pos : 0 < δ) (hrm_pos : 0 < rr - δ) (hθ_zero : ∀ r, δ ≤ |r - rr| → θ r = 0) :
    ∫ r in Ioi (0 : ℝ), θ r * r * ∫ om : S2, radialField BB (r • (om : E3)) ∂sphereMeasure = 0 := by
  obtain ⟨φ, hφ_c1, hφ_cs, hgrad_φ⟩ := exists_radial_potential hθ_cont hδ_pos hrm_pos hθ_zero
  let F : E3 → ℝ := fun x => ⟪BB x, ∇ φ x⟫
  have hF_zero : ∫ x, F x = 0 := hg φ hφ_c1 hφ_cs
  have hF_eq : ∀ x, F x = (θ ‖x‖ * ‖x‖⁻¹) * radialField BB x := fun x => by
    dsimp [F, radialField]
    rw [hgrad_φ x, inner_smul_right, real_inner_comm]
  have hF_cont : Continuous F := hB.inner (continuous_gradient hφ_c1)
  have hF_cs : HasCompactSupport F :=
    hasCompactSupport_of_vanish (hasCompactSupport_gradient hφ_cs).isCompact fun x hx => by
      have : ∇ φ x = 0 :=
        Classical.byContradiction fun hne => hx (subset_tsupport (∇ φ) hne)
      change ⟪BB x, ∇ φ x⟫ = 0
      rw [this, inner_zero_right]
  have hpol := polar_integral (hF_cont.integrable_of_hasCompactSupport hF_cs)
  refine Eq.trans ?_ (hpol.symm.trans hF_zero)
  refine setIntegral_congr_fun measurableSet_Ioi fun r hrpos => ?_
  have hinner : (fun om : S2 => F (r • (om : E3))) =
      fun om : S2 => (θ r * r⁻¹) * radialField BB (r • (om : E3)) := by
    funext om
    rw [hF_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hrpos), norm_eq_of_mem_sphere om, mul_one]
  rw [hinner, integral_const_mul]
  have hne : r ≠ 0 := ne_of_gt hrpos
  field_simp [hne] <;> ring

/-- The flux of a continuous divergence-free field through every sphere about the origin
vanishes. -/
theorem sphere_mean_radialField {BB : E3 → E3} (hB : Continuous BB)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪BB xx, ∇ ph xx⟫ = 0)
    {rr : ℝ} (hr : 0 < rr) :
    ∫ om : S2, radialField BB (rr • (om : E3)) ∂sphereMeasure = 0 := by
  let m : ℝ → ℝ := fun r => ∫ om : S2, radialField BB (r • (om : E3)) ∂sphereMeasure
  change m rr = 0
  have hm_cont : Continuous m := continuous_sphere_mean hB
  by_contra hm_ne
  have hm_abs_pos : 0 < |m rr| := abs_pos.2 hm_ne
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousAt_iff.1 hm_cont.continuousAt (|m rr| / 2)
    (half_pos hm_abs_pos)
  set δ : ℝ := min δ' (rr / 2)
  have hδ_pos : 0 < δ := lt_min hδ'_pos (half_pos hr)
  have hδ_le_rr : δ ≤ rr / 2 := min_le_right _ _
  have hδ_le_δ' : δ ≤ δ' := min_le_left _ _
  have hrm_pos : 0 < rr - δ := by linarith
  have hsign : ∀ r, |r - rr| < δ → 0 < m rr * m r := fun r hr_dist => by
    have h1 : |m r - m rr| < |m rr| / 2 := by
      simpa [Real.dist_eq] using hδ' (lt_of_lt_of_le (by simpa [Real.dist_eq] using hr_dist) hδ_le_δ')
    have h2 : |m rr * (m r - m rr)| ≤ |m rr| * (|m rr| / 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_of_lt h1) (abs_nonneg _)
    have h3 : m rr * m r = |m rr| ^ 2 + m rr * (m r - m rr) := by rw [sq_abs]; ring
    have h4 : -(|m rr| * (|m rr| / 2)) ≤ m rr * (m r - m rr) := by linarith [neg_abs_le (m rr * (m r - m rr))]
    nlinarith
  let b : ContDiffBump rr := ⟨δ / 2, δ, half_pos hδ_pos, by linarith⟩
  let θ : ℝ → ℝ := b
  have hθ_cont : Continuous θ := b.continuous
  have hθ_nonneg : ∀ r, 0 ≤ θ r := fun r => b.nonneg
  have hθ_rr : θ rr = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt (half_pos hδ_pos)))
  have hθ_zero : ∀ r, δ ≤ |r - rr| → θ r = 0 := fun r h =>
    b.zero_of_le_dist (by simpa [Real.dist_eq] using h)
  have hrad_eq : ∫ r in Ioi (0 : ℝ), θ r * r * m r = 0 :=
    radial_moment_eq_zero hB hg hθ_cont hδ_pos hrm_pos hθ_zero
  -- Contradict by multiplying by m rr and bounding below on a small interval around rr
  let q : ℝ → ℝ := fun r => m rr * (θ r * r * m r)
  have hq_int0 : ∫ r in Ioi (0 : ℝ), q r = 0 := by
    dsimp [q]; rw [integral_const_mul, hrad_eq, mul_zero]
  have hq_cont : Continuous q :=
    continuous_const.mul ((hθ_cont.mul continuous_id).mul hm_cont)
  have hq_int : IntegrableOn q (Ioi (0 : ℝ)) volume := by
    have hq_cs : HasCompactSupport q :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := rr - δ) (b := rr + δ))
        fun r hr => Classical.byContradiction fun hnot => by
          have hge : δ ≤ |r - rr| := by
            by_cases h1 : r < rr - δ
            · rw [abs_of_nonpos (by linarith)]; linarith
            · have h2 : rr + δ < r := by
                by_contra hle
                exact hnot ⟨not_lt.1 h1, not_lt.1 hle⟩
              rw [abs_of_nonneg (by linarith)]; linarith
          exact hr (by simp [q, hθ_zero r hge])
    exact (hq_cont.integrable_of_hasCompactSupport hq_cs).integrableOn
  have hq_nonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ q r := fun r hrpos => by
    dsimp [q]
    by_cases hlt : |r - rr| < δ
    · have h1 : 0 < m rr * m r := hsign r hlt
      have h2 : 0 ≤ θ r * r := mul_nonneg (hθ_nonneg r) (le_of_lt hrpos)
      have : m rr * (θ r * r * m r) = (θ r * r) * (m rr * m r) := by ring
      rw [this]; exact mul_nonneg h2 (le_of_lt h1)
    · rw [hθ_zero r (not_lt.1 hlt)]; simp
  have hq_rr_pos : 0 < q rr := by
    dsimp [q]; rw [hθ_rr, one_mul]
    have : m rr * (rr * m rr) = rr * (m rr) ^ 2 := by ring
    rw [this]; exact mul_pos hr (sq_pos_of_ne_zero hm_ne)
  obtain ⟨ε', hε'_pos, hε'⟩ := Metric.continuousAt_iff.1 (hq_cont.continuousAt (x := rr)) (q rr / 2)
    (half_pos hq_rr_pos)
  set ε : ℝ := min (ε' / 2) (rr / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε'_pos) (half_pos hr)
  have hIcc_sub : Icc (rr - ε) (rr + ε) ⊆ Ioi (0 : ℝ) := fun r hrIcc => by
    have : ε ≤ rr / 2 := min_le_right _ _
    exact lt_of_lt_of_le (by linarith) hrIcc.1
  have hq_ge : ∀ r ∈ Icc (rr - ε) (rr + ε), q rr / 2 ≤ q r := fun r hrIcc => by
    have hdist : dist r rr < ε' := by
      rw [Real.dist_eq, abs_lt]
      have : ε ≤ ε' / 2 := min_le_left _ _
      constructor <;> linarith [hrIcc.1, hrIcc.2]
    have h1 := hε' hdist
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.1]
  have hlow1 : ∫ r in Icc (rr - ε) (rr + ε), (q rr / 2) ≤ ∫ r in Icc (rr - ε) (rr + ε), q r :=
    setIntegral_mono_on (continuousOn_const.integrableOn_compact isCompact_Icc)
      (hq_cont.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc hq_ge
  have hlow2 : ∫ r in Icc (rr - ε) (rr + ε), q r ≤ ∫ r in Ioi (0 : ℝ), q r :=
    setIntegral_mono_set hq_int ((ae_restrict_mem measurableSet_Ioi).mono hq_nonneg)
      (Filter.Eventually.of_forall fun _ h => hIcc_sub h)
  have hlow0 : ∫ r in Icc (rr - ε) (rr + ε), (q rr / 2) = ε * q rr := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hpos : 0 < ε * q rr := mul_pos hε_pos hq_rr_pos
  linarith

end DynamoLaws
