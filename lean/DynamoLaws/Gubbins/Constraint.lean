-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Defs

/-!
# The multipole constraint

The external Gauss coefficient of a magnetic field is a moment of its current.
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient

/-! ### Basic Euclidean and vector-calculus helpers on `ℝ³` -/

private lemma basisVec_apply (j i : Fin 3) : basisVec j i = if i = j then 1 else 0 := by
  first
  | simp [basisVec, Pi.single_apply]
  | simp [basisVec, EuclideanSpace.single, Pi.single_apply]

private lemma inner_E3 (x y : E3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three]
  ring

private lemma norm_sq_E3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E3]
  ring

private lemma cross_smul_left (c : ℝ) (a b : E3) : cross (c • a) b = c • cross a b := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private lemma cross_cross_right (x y : E3) :
    cross x (cross y x) = ‖x‖ ^ 2 • y - ⟪x, y⟫ • x := by
  ext i
  fin_cases i <;> simp [cross, inner_E3, norm_sq_E3] <;> ring

private def divE3 (F : E3 → E3) (x : E3) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ F x (basisVec i)) i

private def coordLM (i : Fin 3) : E3 →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private def coordCLM (i : Fin 3) : E3 →L[ℝ] ℝ :=
  (coordLM i).mkContinuous 1 fun x => by
    have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [norm_sq_E3]
      fin_cases i
      · change (x 0) ^ 2 ≤ _; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
      · change (x 1) ^ 2 ≤ _; nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
      · change (x 2) ^ 2 ≤ _; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : |x i| ≤ ‖x‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg x)]
      exact Real.sqrt_le_sqrt hsq
    have h2 : coordLM i x = x i := rfl
    rw [h2, one_mul, Real.norm_eq_abs]
    exact h1

private lemma coordCLM_apply (i : Fin 3) (x : E3) : coordCLM i x = x i := by
  simp [coordCLM, coordLM]
  rfl

private lemma fderiv_comp_proj {F : E3 → E3} {x : E3} (hF : DifferentiableAt ℝ F x)
    (k : Fin 3) (v : E3) :
    (fderiv ℝ F x v) k = fderiv ℝ (fun y => F y k) x v := by
  have h1 : HasFDerivAt (fun y => coordCLM k (F y))
      ((coordCLM k).comp (fderiv ℝ F x)) x :=
    (coordCLM k).hasFDerivAt.comp x hF.hasFDerivAt
  simpa [coordCLM_apply] using (congrArg (fun L => L v) h1.fderiv).symm

private lemma fderiv_eq_inner_gradient {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (v : E3) :
    fderiv ℝ f x v = ⟪∇ f x, v⟫ := by
  have h := hasGradientAt_iff_hasFDerivAt.1 hf.hasGradientAt
  simpa using congrArg (fun L => L v) h.fderiv

private lemma gradient_apply {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    (∇ f x) i = fderiv ℝ f x (basisVec i) := by
  rw [fderiv_eq_inner_gradient hf, inner_E3]
  fin_cases i <;> simp [basisVec_apply]

private lemma continuous_gradient_of_contDiff {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (∇ f) :=
  (InnerProductSpace.toDual ℝ E3).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private lemma gradient_mul {s f : E3 → ℝ} {x : E3}
    (hs : DifferentiableAt ℝ s x) (hf : DifferentiableAt ℝ f x) :
    ∇ (fun y => s y * f y) x = s x • ∇ f x + f x • ∇ s x := by
  have hmul := hs.hasFDerivAt.fun_mul hf.hasFDerivAt
  ext i
  rw [gradient_apply hmul.differentiableAt i, hmul.fderiv]
  simp [gradient_apply hs i, gradient_apply hf i]

private lemma fderiv_smul_apply {s : E3 → ℝ} {F : E3 → E3} {x : E3}
    (hs : DifferentiableAt ℝ s x) (hF : DifferentiableAt ℝ F x) (j k : Fin 3) :
    (fderiv ℝ (fun y => s y • F y) x (basisVec j)) k =
      s x * (fderiv ℝ F x (basisVec j)) k + (∇ s x) j * F x k := by
  have hsF : DifferentiableAt ℝ (fun y => s y • F y) x := hs.smul hF
  rw [fderiv_comp_proj hsF k (basisVec j)]
  have hFk : DifferentiableAt ℝ (fun y => F y k) x := by
    simpa [Function.comp_def, coordCLM_apply] using (coordCLM k).differentiableAt.comp x hF
  have hmul := hs.hasFDerivAt.fun_mul hFk.hasFDerivAt
  have h1 := congrArg (fun L => L (basisVec j)) hmul.fderiv
  simp at h1
  rw [show (fun y => (s y • F y) k) = (fun y => s y * F y k) from rfl, h1,
    ← fderiv_comp_proj hF k (basisVec j), ← gradient_apply hs j]
  ring

private lemma curl_smul {s : E3 → ℝ} {F : E3 → E3} {x : E3}
    (hs : DifferentiableAt ℝ s x) (hF : DifferentiableAt ℝ F x) :
    curl (fun y => s y • F y) x = cross (∇ s x) (F x) + s x • curl F x := by
  ext i
  fin_cases i <;>
    simp [curl, cross, fderiv_smul_apply hs hF] <;> ring

private lemma divE3_smul {s : E3 → ℝ} {F : E3 → E3} {x : E3}
    (hs : DifferentiableAt ℝ s x) (hF : DifferentiableAt ℝ F x) :
    divE3 (fun y => s y • F y) x = s x * divE3 F x + ⟪∇ s x, F x⟫ := by
  simp only [divE3, fderiv_smul_apply hs hF, Fin.sum_univ_three, inner_E3]
  ring

private lemma divE3_sub {F G : E3 → E3} {x : E3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divE3 (fun y => F y - G y) x = divE3 F x - divE3 G x := by
  have hsub := hF.hasFDerivAt.fun_sub hG.hasFDerivAt
  simp [divE3, hsub.fderiv, Fin.sum_univ_three]

private lemma divE3_id (x : E3) : divE3 (fun y : E3 => y) x = 3 := by
  have hid : fderiv ℝ (fun y : E3 => y) x = ContinuousLinearMap.id ℝ E3 :=
    (ContinuousLinearMap.id ℝ E3).hasFDerivAt.fderiv
  simp [divE3, hid, Fin.sum_univ_three, basisVec_apply]

private lemma contDiff_norm_sq_E3 : ContDiff ℝ ∞ (fun x : E3 => ‖x‖ ^ 2) := by
  have heq : (fun x : E3 => ‖x‖ ^ 2) = fun x =>
      coordCLM 0 x * coordCLM 0 x +
      coordCLM 1 x * coordCLM 1 x +
      coordCLM 2 x * coordCLM 2 x := by
    ext x
    rw [norm_sq_E3]
    simp [sq, coordCLM_apply]
  rw [heq]
  exact (((coordCLM 0).contDiff.mul (coordCLM 0).contDiff).add
    ((coordCLM 1).contDiff.mul (coordCLM 1).contDiff)).add
    ((coordCLM 2).contDiff.mul (coordCLM 2).contDiff)

private lemma hasFDerivAt_norm_sq_E3 (x : E3) :
    HasFDerivAt (fun y : E3 => ‖y‖ ^ 2)
      ((2 * x 0) • coordCLM 0 + (2 * x 1) • coordCLM 1 +
        (2 * x 2) • coordCLM 2) x := by
  have hsq : ∀ i : Fin 3, HasFDerivAt (fun y : E3 => coordCLM i y *
      coordCLM i y) ((2 * x i) • coordCLM i) x := fun i => by
    have h := ((coordCLM i).hasFDerivAt (x := x)).fun_mul ((coordCLM i).hasFDerivAt (x := x))
    have heq : coordCLM i x • coordCLM i + coordCLM i x • coordCLM i = (2 * x i) • coordCLM i := by
      ext v
      simp [coordCLM_apply]
      ring
    rwa [heq] at h
  have hsum := ((hsq 0).fun_add (hsq 1)).fun_add (hsq 2)
  have heq : (fun y : E3 =>
      coordCLM 0 y * coordCLM 0 y +
      coordCLM 1 y * coordCLM 1 y +
      coordCLM 2 y * coordCLM 2 y) = fun y : E3 => ‖y‖ ^ 2 := by
    ext y
    rw [norm_sq_E3]
    simp [sq, coordCLM_apply]
  rwa [heq] at hsum

private lemma gradient_norm_sq_E3 (x : E3) :
    ∇ (fun y : E3 => ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  have hd := hasFDerivAt_norm_sq_E3 x
  ext i
  rw [gradient_apply hd.differentiableAt i, hd.fderiv]
  fin_cases i <;> simp [coordCLM_apply, basisVec_apply]

private lemma gradient_comp_norm_sq {f : ℝ → ℝ} {x : E3}
    (hf : DifferentiableAt ℝ f (‖x‖ ^ 2)) :
    ∇ (fun y : E3 => f (‖y‖ ^ 2)) x = (2 * deriv f (‖x‖ ^ 2)) • x := by
  have hcomp : HasFDerivAt (fun y : E3 => f (‖y‖ ^ 2)) _ x :=
    hf.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_norm_sq_E3 x)
  ext i
  rw [gradient_apply hcomp.differentiableAt i, hcomp.fderiv]
  fin_cases i <;> simp [coordCLM_apply, basisVec_apply] <;> ring

/-! ### Polynomials, Euler identities and `curl_toroidal` -/

private lemma realPoly_add (p q : MvPolynomial (Fin 3) ℝ) (x : E3) :
    realPoly (p + q) x = realPoly p x + realPoly q x := by
  simp [realPoly]

private lemma realPoly_sub (p q : MvPolynomial (Fin 3) ℝ) (x : E3) :
    realPoly (p - q) x = realPoly p x - realPoly q x := by
  simp [realPoly]

private lemma realPoly_mul (p q : MvPolynomial (Fin 3) ℝ) (x : E3) :
    realPoly (p * q) x = realPoly p x * realPoly q x := by
  simp [realPoly]

private lemma realPoly_zero (x : E3) : realPoly 0 x = 0 := by
  simp [realPoly]

private lemma realPoly_one (x : E3) : realPoly 1 x = 1 := by
  simp [realPoly]

private lemma realPoly_X (i : Fin 3) (x : E3) : realPoly (MvPolynomial.X i) x = x i := by
  simp [realPoly]

private lemma realPoly_pderiv_X (i j : Fin 3) (x : E3) :
    realPoly (MvPolynomial.pderiv i (MvPolynomial.X j)) x = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [realPoly, MvPolynomial.pderiv_X, Pi.single_apply]

private lemma hasFDerivAt_realPoly (p : MvPolynomial (Fin 3) ℝ) (x : E3) :
    HasFDerivAt (realPoly p)
      (∑ i : Fin 3, realPoly (MvPolynomial.pderiv i p) x • coordCLM i) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h0 : (∑ i : Fin 3, realPoly (MvPolynomial.pderiv i (MvPolynomial.C a)) x •
        coordCLM i) = 0 := by
      simp [realPoly, MvPolynomial.pderiv_C]
    have hfun : realPoly (MvPolynomial.C a) = fun _ : E3 => a := by
      ext y; simp [realPoly]
    rw [h0, hfun]
    exact hasFDerivAt_const a x
  | add p q ihp ihq =>
    have hsum : (∑ i : Fin 3, realPoly (MvPolynomial.pderiv i (p + q)) x •
        coordCLM i) =
        (∑ i : Fin 3, realPoly (MvPolynomial.pderiv i p) x • coordCLM i) +
        (∑ i : Fin 3, realPoly (MvPolynomial.pderiv i q) x • coordCLM i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_add, realPoly_add, add_smul]
    have hfun : realPoly (p + q) = fun y : E3 => realPoly p y + realPoly q y := by
      ext y; simp [realPoly]
    rw [hsum, hfun]
    exact ihp.fun_add ihq
  | mul_X p j ihp =>
    have hmul := ihp.fun_mul (coordCLM j).hasFDerivAt
    have hfun : (fun y : E3 => realPoly p y * coordCLM j y) =
        realPoly (p * MvPolynomial.X j) := by
      ext y; simp [realPoly, coordCLM_apply]
    rw [hfun] at hmul
    convert hmul using 1
    ext v
    simp [coordCLM_apply, Derivation.leibniz, realPoly_add, realPoly_mul, realPoly_X,
      realPoly_pderiv_X, realPoly_zero, realPoly_one, Fin.sum_univ_three]
    fin_cases j <;> simp [realPoly_zero, realPoly_one] <;> ring

private lemma contDiff_realPoly (p : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ ∞ (realPoly p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hfun : realPoly (MvPolynomial.C a) = fun _ : E3 => a := by
      ext y; simp [realPoly]
    rw [hfun]
    exact contDiff_const
  | add p q ihp ihq =>
    have hfun : realPoly (p + q) = fun y : E3 => realPoly p y + realPoly q y := by
      ext y; simp [realPoly]
    rw [hfun]
    exact ihp.add ihq
  | mul_X p j ihp =>
    have hfun : realPoly (p * MvPolynomial.X j) = fun y : E3 => realPoly p y * coordCLM j y := by
      ext y; simp [realPoly, coordCLM_apply]
    rw [hfun]
    exact ihp.mul (coordCLM j).contDiff

private lemma fderiv_realPoly_basisVec (p : MvPolynomial (Fin 3) ℝ) (x : E3) (j : Fin 3) :
    fderiv ℝ (realPoly p) x (basisVec j) = realPoly (MvPolynomial.pderiv j p) x := by
  rw [(hasFDerivAt_realPoly p x).fderiv]
  fin_cases j <;> simp [coordCLM_apply, Fin.sum_univ_three, basisVec_apply]

private lemma gradient_realPoly_apply (p : MvPolynomial (Fin 3) ℝ) (x : E3) (i : Fin 3) :
    (∇ (realPoly p) x) i = realPoly (MvPolynomial.pderiv i p) x := by
  rw [gradient_apply (hasFDerivAt_realPoly p x).differentiableAt i, fderiv_realPoly_basisVec]

private lemma gradient_realPoly_eq_sum (p : MvPolynomial (Fin 3) ℝ) :
    ∇ (realPoly p) = fun x =>
      realPoly (MvPolynomial.pderiv 0 p) x • basisVec 0 +
      realPoly (MvPolynomial.pderiv 1 p) x • basisVec 1 +
      realPoly (MvPolynomial.pderiv 2 p) x • basisVec 2 := by
  ext x i
  fin_cases i <;> simp [basisVec_apply, gradient_realPoly_apply]

private lemma contDiff_gradient_realPoly (p : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ ∞ (∇ (realPoly p)) := by
  rw [gradient_realPoly_eq_sum]
  exact (((contDiff_realPoly _).smul contDiff_const).add
    ((contDiff_realPoly _).smul contDiff_const)).add
    ((contDiff_realPoly _).smul contDiff_const)

private lemma divE3_gradient_realPoly (p : MvPolynomial (Fin 3) ℝ) (x : E3) :
    divE3 (∇ (realPoly p)) x = realPoly (polyLaplacian p) x := by
  have hdiff : DifferentiableAt ℝ (∇ (realPoly p)) x :=
    (contDiff_gradient_realPoly p).differentiable (by simp) x
  have hcoord : ∀ i : Fin 3,
      (fderiv ℝ (∇ (realPoly p)) x (basisVec i)) i =
        realPoly (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) x := fun i => by
    rw [fderiv_comp_proj hdiff i (basisVec i)]
    have hfun : (fun y => (∇ (realPoly p) y) i) = realPoly (MvPolynomial.pderiv i p) := by
      ext y; exact gradient_realPoly_apply p y i
    rw [hfun, fderiv_realPoly_basisVec]
  simp only [divE3, hcoord, polyLaplacian, realPoly, map_sum]

private lemma realPoly_smul {ll : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p.IsHomogeneous ll) (r : ℝ) (x : E3) :
    realPoly p (r • x) = r ^ ll * realPoly p x := by
  simp only [realPoly, MvPolynomial.eval_eq']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg0 : ∑ i ∈ d.support, d i = ll := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.1 hd) (hp.coeff_eq_zero (d := d) hne)
  have hdeg : ∑ i : Fin 3, d i = ll := by
    rw [← hdeg0]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      simpa [Finsupp.mem_support_iff] using hi).symm
  have hprod : (∏ i : Fin 3, (r • x) i ^ d i) =
      r ^ ll * ∏ i : Fin 3, x i ^ d i := by
    calc ∏ i : Fin 3, (r • x) i ^ d i
        = ∏ i : Fin 3, (r ^ d i * x i ^ d i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [PiLp.smul_apply, smul_eq_mul, mul_pow]
      _ = (∏ i : Fin 3, r ^ d i) * ∏ i : Fin 3, x i ^ d i :=
          Finset.prod_mul_distrib
      _ = r ^ (∑ i : Fin 3, d i) * ∏ i : Fin 3, x i ^ d i := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = r ^ ll * ∏ i : Fin 3, x i ^ d i := by rw [hdeg]
  rw [hprod]
  ring

private lemma euler_realPoly {ll : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p.IsHomogeneous ll) (x : E3) :
    ⟪x, ∇ (realPoly p) x⟫ = (ll : ℝ) * realPoly p x := by
  have hlin : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasDerivAt (fun t : ℝ => realPoly p (t • x))
      (fderiv ℝ (realPoly p) x x) 1 := by
    have hf := (hasFDerivAt_realPoly p ((1 : ℝ) • x)).comp_hasDerivAt 1 hlin
    rw [one_smul, ← (hasFDerivAt_realPoly p x).fderiv] at hf
    exact hf
  have h2 : HasDerivAt (fun t : ℝ => realPoly p (t • x))
      ((ll : ℝ) * realPoly p x) 1 := by
    have heq : (fun t : ℝ => realPoly p (t • x)) = fun t : ℝ => t ^ ll * realPoly p x := by
      ext t; exact realPoly_smul hp t x
    rw [heq]
    simpa using (hasDerivAt_pow ll (1 : ℝ)).mul_const (realPoly p x)
  have huniq := h1.unique h2
  rw [fderiv_eq_inner_gradient (hasFDerivAt_realPoly p x).differentiableAt,
    real_inner_comm] at huniq
  exact huniq

private lemma realPoly_pderiv_smul {ll : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p.IsHomogeneous ll) (i : Fin 3) (t : ℝ) (x : E3) :
    t * realPoly (MvPolynomial.pderiv i p) (t • x) =
      t ^ ll * realPoly (MvPolynomial.pderiv i p) x := by
  have hscale : HasFDerivAt (fun y : E3 => t • y) (t • ContinuousLinearMap.id ℝ E3) x :=
    (t • ContinuousLinearMap.id ℝ E3).hasFDerivAt
  have h1 : HasFDerivAt (fun y : E3 => realPoly p (t • y))
      ((fderiv ℝ (realPoly p) (t • x)).comp (t • ContinuousLinearMap.id ℝ E3)) x :=
    (hasFDerivAt_realPoly p (t • x)).differentiableAt.hasFDerivAt.comp x hscale
  have h2 : HasFDerivAt (fun y : E3 => realPoly p (t • y))
      (t ^ ll • fderiv ℝ (realPoly p) x) x := by
    have heq : (fun y : E3 => realPoly p (t • y)) = fun y : E3 => t ^ ll * realPoly p y := by
      ext y; exact realPoly_smul hp t y
    rw [heq]
    exact (hasFDerivAt_realPoly p x).differentiableAt.hasFDerivAt.const_mul (t ^ ll)
  have huniq := congrArg (fun L => L (basisVec i)) (h1.unique h2)
  simpa [fderiv_realPoly_basisVec] using huniq

private lemma euler_pderiv_realPoly {ll : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p.IsHomogeneous ll) (i : Fin 3) (x : E3) :
    realPoly (MvPolynomial.pderiv i p) x +
      (realPoly (MvPolynomial.pderiv 0 (MvPolynomial.pderiv i p)) x * x 0 +
       realPoly (MvPolynomial.pderiv 1 (MvPolynomial.pderiv i p)) x * x 1 +
       realPoly (MvPolynomial.pderiv 2 (MvPolynomial.pderiv i p)) x * x 2) =
      (ll : ℝ) * realPoly (MvPolynomial.pderiv i p) x := by
  have hlin : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hcomp : HasDerivAt (fun t : ℝ => realPoly (MvPolynomial.pderiv i p) (t • x))
      (fderiv ℝ (realPoly (MvPolynomial.pderiv i p)) x x) 1 := by
    have hf := (hasFDerivAt_realPoly (MvPolynomial.pderiv i p) ((1 : ℝ) • x)).comp_hasDerivAt 1 hlin
    rw [one_smul, ← (hasFDerivAt_realPoly (MvPolynomial.pderiv i p) x).fderiv] at hf
    exact hf
  have h1 := (hasDerivAt_id (1 : ℝ)).fun_mul hcomp
  have h2 : HasDerivAt (fun t : ℝ => t * realPoly (MvPolynomial.pderiv i p) (t • x))
      ((ll : ℝ) * realPoly (MvPolynomial.pderiv i p) x) 1 := by
    have heq : (fun t : ℝ => t * realPoly (MvPolynomial.pderiv i p) (t • x)) =
        fun t : ℝ => t ^ ll * realPoly (MvPolynomial.pderiv i p) x := by
      ext t; exact realPoly_pderiv_smul hp i t x
    rw [heq]
    simpa using (hasDerivAt_pow ll (1 : ℝ)).mul_const (realPoly (MvPolynomial.pderiv i p) x)
  have huniq := h1.unique h2
  simp only [id_eq, one_smul, one_mul] at huniq
  rw [(hasFDerivAt_realPoly (MvPolynomial.pderiv i p) x).fderiv] at huniq
  simp [coordCLM_apply, Fin.sum_univ_three] at huniq
  linarith

private def toroidalPoly (p : MvPolynomial (Fin 3) ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ
  | 0 => MvPolynomial.pderiv 1 p * MvPolynomial.X 2 - MvPolynomial.pderiv 2 p * MvPolynomial.X 1
  | 1 => MvPolynomial.pderiv 2 p * MvPolynomial.X 0 - MvPolynomial.pderiv 0 p * MvPolynomial.X 2
  | 2 => MvPolynomial.pderiv 0 p * MvPolynomial.X 1 - MvPolynomial.pderiv 1 p * MvPolynomial.X 0

private lemma toroidal_apply (p : MvPolynomial (Fin 3) ℝ) (x : E3) (k : Fin 3) :
    toroidal p x k = realPoly (toroidalPoly p k) x := by
  fin_cases k <;>
    simp [toroidal, toroidalPoly, cross, gradient_realPoly_apply,
      realPoly_sub, realPoly_mul, realPoly_X]

private lemma toroidal_eq_sum (p : MvPolynomial (Fin 3) ℝ) :
    toroidal p = fun x =>
      realPoly (toroidalPoly p 0) x • basisVec 0 +
      realPoly (toroidalPoly p 1) x • basisVec 1 +
      realPoly (toroidalPoly p 2) x • basisVec 2 := by
  ext x k
  fin_cases k <;> simp [toroidal_apply, basisVec_apply]

private lemma contDiff_toroidal (p : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ ∞ (toroidal p) := by
  rw [toroidal_eq_sum]
  exact (((contDiff_realPoly _).smul contDiff_const).add
    ((contDiff_realPoly _).smul contDiff_const)).add
    ((contDiff_realPoly _).smul contDiff_const)

private lemma fderiv_toroidal_basisVec (p : MvPolynomial (Fin 3) ℝ) (x : E3) (j k : Fin 3) :
    (fderiv ℝ (toroidal p) x (basisVec j)) k =
      realPoly (MvPolynomial.pderiv j (toroidalPoly p k)) x := by
  rw [fderiv_comp_proj ((contDiff_toroidal p).differentiable (by simp) x) k (basisVec j)]
  have hfun : (fun y => toroidal p y k) = realPoly (toroidalPoly p k) := by
    ext y; exact toroidal_apply p y k
  rw [hfun, fderiv_realPoly_basisVec]

/-- The curl of the toroidal field `w = ∇H × x` of a harmonic homogeneous polynomial of degree
`l` is `(l + 1) ∇H`. -/
theorem curl_toroidal {ll : ℕ} {pp : MvPolynomial (Fin 3) ℝ} (hp : pp.IsHomogeneous ll)
    (hh : polyLaplacian pp = 0) (xx : E3) :
    curl (toroidal pp) xx = ((ll : ℝ) + 1) • ∇ (realPoly pp) xx := by
  have hlap : realPoly (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 pp)) xx +
      realPoly (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 pp)) xx +
      realPoly (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 pp)) xx = 0 := by
    have h0 := congrArg (fun q => realPoly q xx) hh
    rw [polyLaplacian, Fin.sum_univ_three, realPoly_add, realPoly_add] at h0
    simpa [realPoly] using h0
  ext k
  fin_cases k
  · change (curl (toroidal pp) xx) 0 = (((ll : ℝ) + 1) • ∇ (realPoly pp) xx) 0
    have heul := euler_pderiv_realPoly hp 0 xx
    have hlap0 : xx 0 * (realPoly (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 pp)) xx +
        realPoly (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 pp)) xx +
        realPoly (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 pp)) xx) = 0 := by
      rw [hlap, mul_zero]
    simp [curl, gradient_realPoly_apply, fderiv_toroidal_basisVec, toroidalPoly,
      Derivation.leibniz, realPoly_sub, realPoly_add, realPoly_mul, realPoly_X, realPoly_pderiv_X]
    linarith
  · change (curl (toroidal pp) xx) 1 = (((ll : ℝ) + 1) • ∇ (realPoly pp) xx) 1
    have heul := euler_pderiv_realPoly hp 1 xx
    have hlap1 : xx 1 * (realPoly (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 pp)) xx +
        realPoly (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 pp)) xx +
        realPoly (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 pp)) xx) = 0 := by
      rw [hlap, mul_zero]
    simp [curl, gradient_realPoly_apply, fderiv_toroidal_basisVec, toroidalPoly,
      Derivation.leibniz, realPoly_sub, realPoly_add, realPoly_mul, realPoly_X, realPoly_pderiv_X]
    linarith
  · change (curl (toroidal pp) xx) 2 = (((ll : ℝ) + 1) • ∇ (realPoly pp) xx) 2
    have heul := euler_pderiv_realPoly hp 2 xx
    have hlap2 : xx 2 * (realPoly (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 pp)) xx +
        realPoly (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 pp)) xx +
        realPoly (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 pp)) xx) = 0 := by
      rw [hlap, mul_zero]
    simp [curl, gradient_realPoly_apply, fderiv_toroidal_basisVec, toroidalPoly,
      Derivation.leibniz, realPoly_sub, realPoly_add, realPoly_mul, realPoly_X, realPoly_pderiv_X]
    linarith

/-! ### Compact support, integration by parts and polar coordinates on `ℝ³` -/

private lemma hasCompactSupport_of_eq_zero_of_norm_ge {α : Type*} [Zero α] {f : E3 → α} {R : ℝ}
    (hf : ∀ x : E3, R ≤ ‖x‖ → f x = 0) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hx (hf x (le_of_not_ge h))

private lemma integrable_inner_of_locallyIntegrable {B V : E3 → E3}
    (hB : LocallyIntegrable B volume) (hVc : Continuous V) (hVcs : HasCompactSupport V) :
    Integrable (fun x => ⟪B x, V x⟫) volume := by
  let K : Set E3 := tsupport V
  have hKc : IsCompact K := hVcs.isCompact
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hVc.continuousOn
  let M : ℝ := max C 0
  have hBK : IntegrableOn B K volume := hB.integrableOn_isCompact hKc
  have hmeas : AEStronglyMeasurable (fun x => ⟪B x, V x⟫) (volume.restrict K) :=
    continuous_inner.comp_aestronglyMeasurable
      (hBK.aestronglyMeasurable.prodMk hVc.aestronglyMeasurable.restrict)
  have hIntOn : IntegrableOn (fun x => ⟪B x, V x⟫) K volume := by
    refine (hBK.norm.const_mul M).mono' hmeas ?_
    filter_upwards [ae_restrict_mem hKc.measurableSet] with x hx
    have h1 : ‖⟪B x, V x⟫‖ ≤ ‖B x‖ * ‖V x‖ := by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm (B x) (V x)
    calc ‖⟪B x, V x⟫‖
        ≤ ‖B x‖ * ‖V x‖ := h1
      _ ≤ ‖B x‖ * M :=
          mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left C 0)) (norm_nonneg _)
      _ = M * ‖B x‖ := mul_comm _ _
  have hind : Integrable (K.indicator fun x => ⟪B x, V x⟫) volume :=
    (integrable_indicator_iff hKc.measurableSet).2 hIntOn
  refine hind.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · simp [hx]
  · have hVx : V x = 0 := by
      by_contra h
      exact hx (subset_closure h)
    simp [hx, hVx]

private lemma integral_fderiv_eq_zero {g : E3 → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (v : E3) :
    ∫ x, fderiv ℝ g x v = 0 := by
  obtain ⟨C, hC⟩ := hgc.isCompact.exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  let M : ℝ := max C 0
  have hM_nonneg : 0 ≤ M := le_max_right C 0
  have hM : ∀ y : E3, ‖fderiv ℝ g y‖ ≤ M := by
    intro y
    by_cases hy : y ∈ tsupport g
    · exact (hC y hy).trans (le_max_left C 0)
    · have hzero : g =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_compl_iff.2 isClosed_closure).mem_nhds hy] with z hz
        by_contra hgz
        exact hz (subset_closure hgz)
      rw [hzero.fderiv_eq, (hasFDerivAt_const (0 : ℝ) y).fderiv]
      simp [hM_nonneg]
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : E3)
  have hg_zero : ∀ y : E3, R < ‖y‖ → g y = 0 := by
    intro y hy
    by_contra hgy
    have hy_ball : y ∈ Metric.closedBall (0 : E3) R := hR (subset_closure hgy)
    rw [Metric.mem_closedBall, dist_zero_right] at hy_ball
    linarith
  let t : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have ht_pos : ∀ n, 0 < t n := fun n => by positivity
  have ht_le : ∀ n, t n ≤ 1 := fun n =>
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let F : ℕ → E3 → ℝ := fun n x => (t n)⁻¹ * (g (x + t n • v) - g x)
  let bound : E3 → ℝ :=
    (Metric.closedBall (0 : E3) (R + ‖v‖)).indicator (fun _ => M * ‖v‖)
  have hF_int_zero : ∀ n, ∫ x, F n x = 0 := by
    intro n
    have hg_int : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hgc
    have h1 : ∫ x, g (x + t n • v) = ∫ x, g x := integral_add_right_eq_self g (t n • v)
    have h2 : Integrable (fun x => g (x + t n • v)) volume := hg_int.comp_add_right (t n • v)
    calc ∫ x, F n x
        = (t n)⁻¹ * ∫ x, (g (x + t n • v) - g x) := integral_const_mul _ _
      _ = (t n)⁻¹ * ((∫ x, g (x + t n • v)) - ∫ x, g x) := by rw [integral_sub h2 hg_int]
      _ = 0 := by rw [h1, sub_self, mul_zero]
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n =>
    (continuous_const.mul ((hg.continuous.comp (continuous_id.add continuous_const)).sub
      hg.continuous)).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (continuous_const.locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall (0 : E3) (R + ‖v‖)))
  have hF_bound : ∀ n, ∀ᵐ x ∂volume, ‖F n x‖ ≤ bound x := by
    intro n
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : E3) (R + ‖v‖)
    · simp only [bound, Set.indicator_of_mem hx]
      let φ : ℝ → ℝ := fun s => g (x + s • v)
      have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (fderiv ℝ g (x + s • v) v) s := fun s => by
        have hlin : HasDerivAt (fun u : ℝ => x + u • v) v s := by
          simpa using ((hasDerivAt_id s).smul_const v).const_add x
        exact (hg.differentiable one_ne_zero (x + s • v)).hasFDerivAt.comp_hasDerivAt s hlin
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun s _ => (hφ_deriv s).differentiableAt)
        (fun s _ => by
          rw [(hφ_deriv s).deriv]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)))
        convex_univ (mem_univ (0 : ℝ)) (mem_univ (t n))
      simp only [φ, zero_smul, add_zero, sub_zero, Real.norm_eq_abs,
        abs_of_pos (ht_pos n)] at hmvt
      rw [show F n x = (t n)⁻¹ * (g (x + t n • v) - g x) from rfl, norm_mul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 (ht_pos n)), Real.norm_eq_abs]
      calc (t n)⁻¹ * |g (x + t n • v) - g x|
          ≤ (t n)⁻¹ * (M * ‖v‖ * t n) :=
            mul_le_mul_of_nonneg_left hmvt (le_of_lt (inv_pos.2 (ht_pos n)))
        _ = M * ‖v‖ := by field_simp [ne_of_gt (ht_pos n)]
    · simp only [bound, hx, Set.indicator, ↓reduceIte]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hx1 : R < ‖x‖ := by linarith [norm_nonneg v]
      have htv : ‖t n • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos n)]
        exact mul_le_of_le_one_left (norm_nonneg v) (ht_le n)
      have htri : ‖x‖ ≤ ‖x + t n • v‖ + ‖t n • v‖ := by
        calc ‖x‖ = ‖(x + t n • v) + -(t n • v)‖ := by rw [add_neg_cancel_right]
          _ ≤ ‖x + t n • v‖ + ‖-(t n • v)‖ := norm_add_le _ _
          _ = ‖x + t n • v‖ + ‖t n • v‖ := by rw [norm_neg]
      have hx2 : R < ‖x + t n • v‖ := by linarith
      simp [F, hg_zero x hx1, hg_zero (x + t n • v) hx2]
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (fderiv ℝ g x v)) := by
    refine Eventually.of_forall fun x => ?_
    have hlin : HasDerivAt (fun u : ℝ => x + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hd : HasDerivAt (fun u : ℝ => g (x + u • v)) (fderiv ℝ g x v) 0 := by
      have hf := (hg.differentiable one_ne_zero (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hlin
      simpa [Function.comp_def] using hf
    have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hd
    have ht_tend : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n => ne_of_gt (ht_pos n))
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos n)]
      have h1 : ε⁻¹ < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
        linarith
      exact (inv_lt_comm₀ (by positivity) hε).2 h1
    simpa [F, Function.comp_def, smul_eq_mul, zero_add, zero_smul, add_zero] using
      hslope.comp ht_tend
  have hlim := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  simp_rw [hF_int_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma integral_inner_gradient_eq_neg_integral_div
    {f : E3 → ℝ} {U : E3 → E3}
    (hf : ContDiff ℝ 1 f) (hU : ContDiff ℝ 1 U) (hUc : HasCompactSupport U) :
    ∫ x, ⟪∇ f x, U x⟫ = - ∫ x, f x * divE3 U x := by
  have hUi_cd : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => U x i) := fun i => by
    have heq : (fun x => U x i) = ⇑(coordCLM i) ∘ U := by ext x; simp [coordCLM_apply]
    rw [heq]
    exact (coordCLM i).contDiff.comp hU
  have hint1 : ∀ i : Fin 3, Integrable (fun x => (∇ f x) i * U x i) volume := fun i => by
    have hcont : Continuous (fun x => (∇ f x) i * U x i) := by
      have h1 : Continuous (fun x => (∇ f x) i) := by
        have heq : (fun x => (∇ f x) i) = ⇑(coordCLM i) ∘ ∇ f := by ext x; simp [coordCLM_apply]
        rw [heq]
        exact (coordCLM i).continuous.comp (continuous_gradient_of_contDiff hf)
      exact h1.mul (hUi_cd i).continuous
    have hcs : HasCompactSupport (fun x => (∇ f x) i * U x i) := by
      refine HasCompactSupport.of_support_subset_isCompact hUc.isCompact ?_
      intro x hx
      apply subset_closure
      intro hUx
      exact hx (by simp [hUx])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint2 : ∀ i : Fin 3, Integrable (fun x => f x * (fderiv ℝ U x (basisVec i)) i) volume :=
    fun i => by
      have hcont : Continuous (fun x => f x * (fderiv ℝ U x (basisVec i)) i) := by
        have h2 : Continuous (fun x => (fderiv ℝ U x (basisVec i)) i) := by
          have heq : (fun x => (fderiv ℝ U x (basisVec i)) i) =
              ⇑(coordCLM i) ∘ fun x => fderiv ℝ U x (basisVec i) := by
            ext x; simp [coordCLM_apply]
          rw [heq]
          exact (coordCLM i).continuous.comp
            ((hU.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        exact hf.continuous.mul h2
      have hcs : HasCompactSupport (fun x => f x * (fderiv ℝ U x (basisVec i)) i) := by
        refine HasCompactSupport.of_support_subset_isCompact hUc.isCompact ?_
        intro x hx
        by_contra hxK
        have hU0 : U =ᶠ[𝓝 x] fun _ => (0 : E3) := by
          filter_upwards [(isOpen_compl_iff.2 isClosed_closure).mem_nhds hxK] with z hz
          by_contra hUz
          exact hz (subset_closure hUz)
        exact hx (by simp [hU0.fderiv_eq, fderiv_const])
      exact hcont.integrable_of_hasCompactSupport hcs
  have hcoord : ∀ i : Fin 3,
      ∫ x, (∇ f x) i * U x i = - ∫ x, f x * (fderiv ℝ U x (basisVec i)) i := by
    intro i
    let g : E3 → ℝ := fun x => f x * U x i
    have hg_cd : ContDiff ℝ 1 g := hf.mul (hUi_cd i)
    have hg_cs : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact hUc.isCompact ?_
      intro x hx
      apply subset_closure
      intro hUx
      exact hx (by simp [g, hUx])
    have hzero : ∫ x, fderiv ℝ g x (basisVec i) = 0 :=
      integral_fderiv_eq_zero hg_cd hg_cs (basisVec i)
    have hderiv : ∀ x : E3, fderiv ℝ g x (basisVec i) =
        (∇ f x) i * U x i + f x * (fderiv ℝ U x (basisVec i)) i := fun x => by
      have hfx := hf.differentiable one_ne_zero x
      have hUx := hU.differentiable one_ne_zero x
      have hUix := (hUi_cd i).differentiable one_ne_zero x
      have hmul := hfx.hasFDerivAt.fun_mul hUix.hasFDerivAt
      have h1 := congrArg (fun L => L (basisVec i)) hmul.fderiv
      simp at h1
      rw [show g = fun y => f y * U y i from rfl, h1,
        ← fderiv_comp_proj hUx i (basisVec i), ← gradient_apply hfx i]
      ring
    simp_rw [hderiv] at hzero
    rw [integral_add (hint1 i) (hint2 i)] at hzero
    linarith
  have hL : ∫ x, ⟪∇ f x, U x⟫ =
      (∫ x, (∇ f x) 0 * U x 0) + (∫ x, (∇ f x) 1 * U x 1) + (∫ x, (∇ f x) 2 * U x 2) := by
    have hint01 : Integrable (fun x => (∇ f x) 0 * U x 0 + (∇ f x) 1 * U x 1) volume :=
      (hint1 0).add (hint1 1)
    simp_rw [inner_E3]
    rw [integral_add hint01 (hint1 2), integral_add (hint1 0) (hint1 1)]
  have hR : ∫ x, f x * divE3 U x =
      (∫ x, f x * (fderiv ℝ U x (basisVec 0)) 0) +
      (∫ x, f x * (fderiv ℝ U x (basisVec 1)) 1) +
      (∫ x, f x * (fderiv ℝ U x (basisVec 2)) 2) := by
    have hint01 : Integrable (fun x =>
        f x * (fderiv ℝ U x (basisVec 0)) 0 + f x * (fderiv ℝ U x (basisVec 1)) 1) volume :=
      (hint2 0).add (hint2 1)
    have hfun : (fun x => f x * divE3 U x) = fun x =>
        f x * (fderiv ℝ U x (basisVec 0)) 0 +
        f x * (fderiv ℝ U x (basisVec 1)) 1 +
        f x * (fderiv ℝ U x (basisVec 2)) 2 := by
      ext x; simp only [divE3, Fin.sum_univ_three]; ring
    rw [hfun, integral_add hint01 (hint2 2), integral_add (hint2 0) (hint2 1)]
  rw [hL, hR, hcoord 0, hcoord 1, hcoord 2]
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

private lemma integral_polar_E3 {F : E3 → ℝ} (hF0 : F 0 = 0) (hFint : Integrable F volume) :
    ∫ x : E3, F x =
      ∫ r in Ioi (0 : ℝ), r ^ 2 * (∫ ww : S2, F (r • (ww : E3)) ∂sphereMeasure) := by
  have hmeas0 : MeasurableSet ({0}ᶜ : Set E3) := (measurableSet_singleton (0 : E3)).compl
  have h1 : ∫ x : E3, F x = ∫ x in ({0}ᶜ : Set E3), F x := by
    rw [← integral_indicator hmeas0]
    congr 1; ext x
    by_cases hx : x = 0
    · subst hx; simp [hF0]
    · simp [hx]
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

/-! ### Main theorem: the multipole constraint -/

/-- **The multipole constraint**: `∫_Ω J·w = κ g`. -/
theorem multipole_constraint {mu0 aa : ℝ} (hmu : 0 < mu0) (ha : 0 < aa) {Om : Set E3}
    (hOm : IsOpen Om) {JJ BB : E3 → E3} (hJ : IntegrableOn JJ Om) (hB : IsFieldOf mu0 Om JJ BB)
    {ll : ℕ} (hl : 1 ≤ ll) {pp : MvPolynomial (Fin 3) ℝ} (hp : pp.IsHomogeneous ll)
    (hh : polyLaplacian pp = 0) {gg : ℝ} (hg : HasGaussCoefficient Om BB aa ll pp gg) :
    ∫ xx in Om, ⟪JJ xx, toroidal pp xx⟫ = kappa mu0 aa ll * gg := by
  obtain ⟨Ps, R0, hR0, hOm_sub, hPs_cd, hBB_eq, hPs_int⟩ := hg
  let H : E3 → ℝ := realPoly pp
  let w : E3 → E3 := toroidal pp
  -- Radii: 0 < R0 < Ra < Rb < R1 < R1i < R2i < R2
  let Ra : ℝ := R0 + 1 / 4
  let Rb : ℝ := R0 + 1 / 2
  let R1 : ℝ := R0 + 1
  let R1i : ℝ := R0 + 5 / 4
  let R2i : ℝ := R0 + 7 / 4
  let R2 : ℝ := R0 + 2
  have hR0_Ra : R0 < Ra := by dsimp [Ra]; linarith
  have hRa_Rb : Ra < Rb := by dsimp [Ra, Rb]; linarith
  have hRb_R1 : Rb < R1 := by dsimp [Rb, R1]; linarith
  have hR1_R1i : R1 < R1i := by dsimp [R1, R1i]; linarith
  have hR1i_R2i : R1i < R2i := by dsimp [R1i, R2i]; linarith
  have hR2i_R2 : R2i < R2 := by dsimp [R2i, R2]; linarith
  have hR1_pos : 0 < R1 := by linarith
  have hRa_pos : 0 < Ra := by linarith
  have hRb_sq : Ra ^ 2 < Rb ^ 2 := by nlinarith
  have hR1i_sq : R1 ^ 2 < R1i ^ 2 := by nlinarith
  have hR2i_sq : R1i ^ 2 < R2i ^ 2 := by nlinarith
  have hR2_sq : R2i ^ 2 < R2 ^ 2 := by nlinarith
  -- Smooth radial cutoff q(s), with φ(s) = 2 q'(s), t(x) = q(‖x‖²)
  let q : ℝ → ℝ := fun s => Real.smoothTransition ((R2i ^ 2 - s) / (R2i ^ 2 - R1i ^ 2))
  let φ : ℝ → ℝ := fun s => 2 * deriv q s
  let t : E3 → ℝ := fun x => q (‖x‖ ^ 2)
  have hq_cd : ContDiff ℝ ∞ q :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hq_diff : Differentiable ℝ q := hq_cd.differentiable (by simp)
  have h11_le : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
    change ((1 : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.2 le_top
  have hq_cd2 : ContDiff ℝ (1 + 1) q := hq_cd.of_le h11_le
  have hφ_cd1 : ContDiff ℝ 1 φ := contDiff_const.mul (ContDiff.deriv' hq_cd2)
  have hφ_cd01 : ContDiff ℝ (0 + 1) φ := by rwa [zero_add]
  have hφ_diff : Differentiable ℝ φ := hφ_cd1.differentiable one_ne_zero
  have hφ'_cont : Continuous (deriv φ) := (ContDiff.deriv' hφ_cd01).continuous
  have ht_cd : ContDiff ℝ ∞ t := hq_cd.comp contDiff_norm_sq_E3
  have ht_cd1 : ContDiff ℝ 1 t := ht_cd.of_le (by simp)
  have hH_cd : ContDiff ℝ ∞ H := contDiff_realPoly pp
  have hw_cd : ContDiff ℝ ∞ w := contDiff_toroidal pp
  -- Constant / vanishing regions of q, φ, deriv φ
  have hq_one : ∀ s : ℝ, s ≤ R1i ^ 2 → q s = 1 := fun s hs => by
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div (by linarith)]
    linarith
  have hq_zero : ∀ s : ℝ, R2i ^ 2 ≤ s → q s = 0 := fun s hs => by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hφ_zero_lo : ∀ s : ℝ, s < R1i ^ 2 → φ s = 0 := fun s hs => by
    have hev : q =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with u hu
      exact hq_one u (le_of_lt hu)
    simp [φ, hev.deriv_eq]
  have hφ_zero_hi : ∀ s : ℝ, R2i ^ 2 < s → φ s = 0 := fun s hs => by
    have hev : q =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
      exact hq_zero u (le_of_lt hu)
    simp [φ, hev.deriv_eq]
  have hφ'_zero_lo : ∀ s : ℝ, s < R1i ^ 2 → deriv φ s = 0 := fun s hs => by
    have hev : φ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with u hu
      exact hφ_zero_lo u hu
    simp [hev.deriv_eq]
  have hφ'_zero_hi : ∀ s : ℝ, R2i ^ 2 < s → deriv φ s = 0 := fun s hs => by
    have hev : φ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
      exact hφ_zero_hi u hu
    simp [hev.deriv_eq]
  -- Smooth cutoff η and global C¹ extension Ps_ext of Ps
  let η : E3 → ℝ := fun x => Real.smoothTransition ((‖x‖ ^ 2 - Ra ^ 2) / (Rb ^ 2 - Ra ^ 2))
  let Ps_ext : E3 → ℝ := fun x => η x * Ps x
  have hη_cd : ContDiff ℝ ∞ η :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_norm_sq_E3.sub contDiff_const).div_const _)
  have hη_zero : ∀ x : E3, ‖x‖ ≤ Ra → η x = 0 := fun x hx => by
    apply Real.smoothTransition.zero_of_nonpos
    have hx2 : ‖x‖ ^ 2 ≤ Ra ^ 2 := by nlinarith [norm_nonneg x]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hη_one : ∀ x : E3, Rb ≤ ‖x‖ → η x = 1 := fun x hx => by
    apply Real.smoothTransition.one_of_one_le
    have hx2 : Rb ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    rw [one_le_div (by linarith)]
    linarith
  have hPs_ext_cd : ContDiff ℝ 1 Ps_ext := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : R0 < ‖x‖
    · have hPs_at : ContDiffAt ℝ 1 Ps x :=
        hPs_cd.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
      exact ((hη_cd.of_le (by simp)).contDiffAt).mul hPs_at
    · push_neg at hx
      have hball : x ∈ Metric.ball (0 : E3) Ra := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      have hev : Ps_ext =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        simp [Ps_ext, hη_zero y (le_of_lt hy)]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hPs_ext_ev : ∀ x : E3, Rb < ‖x‖ → Ps_ext =ᶠ[𝓝 x] Ps := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    simp [Ps_ext, hη_one y (le_of_lt hy)]
  have hPs_ext_eq : ∀ x : E3, Rb < ‖x‖ → Ps_ext x = Ps x := fun x hx =>
    (hPs_ext_ev x hx).self_of_nhds
  have hPs_ext_grad : ∀ x : E3, Rb < ‖x‖ → ∇ Ps_ext x = ∇ Ps x := fun x hx =>
    congrArg (InnerProductSpace.toDual ℝ E3).symm (hPs_ext_ev x hx).fderiv_eq
  -- Test field Φ = t • w and exterior field U
  let Φ : E3 → E3 := fun x => t x • w x
  let A : E3 → E3 := fun x => ‖x‖ ^ 2 • ∇ H x - ((2 * (ll : ℝ) + 1) * H x) • x
  let U : E3 → E3 := fun x => φ (‖x‖ ^ 2) • A x
  have hΦ_cd1 : ContDiff ℝ 1 Φ := ht_cd1.smul (hw_cd.of_le (by simp))
  have hΦ_cs : HasCompactSupport Φ := hasCompactSupport_of_eq_zero_of_norm_ge (R := R2) fun x hx => by
    have hx2 : R2i ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    simp [Φ, t, hq_zero (‖x‖ ^ 2) hx2]
  have htH_cd1 : ContDiff ℝ 1 (fun x => t x * H x) := ht_cd1.mul (hH_cd.of_le (by simp))
  have htH_cs : HasCompactSupport (fun x => t x * H x) :=
    hasCompactSupport_of_eq_zero_of_norm_ge (R := R2) fun x hx => by
      have hx2 : R2i ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      simp [t, hq_zero (‖x‖ ^ 2) hx2]
  have hA_cd : ContDiff ℝ ∞ A :=
    (contDiff_norm_sq_E3.smul (contDiff_gradient_realPoly pp)).sub
      ((contDiff_const.mul hH_cd).smul contDiff_id)
  have hφsq_cd1 : ContDiff ℝ 1 (fun y : E3 => φ (‖y‖ ^ 2)) :=
    hφ_cd1.comp (contDiff_norm_sq_E3.of_le (by simp))
  have hU_cd1 : ContDiff ℝ 1 U := hφsq_cd1.smul (hA_cd.of_le (by simp))
  have hU_zero_lo : ∀ x : E3, ‖x‖ ≤ R1 → U x = 0 := fun x hx => by
    have hx2 : ‖x‖ ^ 2 < R1i ^ 2 := by nlinarith [norm_nonneg x]
    simp [U, hφ_zero_lo (‖x‖ ^ 2) hx2]
  have hU_zero_hi : ∀ x : E3, R2 ≤ ‖x‖ → U x = 0 := fun x hx => by
    have hx2 : R2i ^ 2 < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    simp [U, hφ_zero_hi (‖x‖ ^ 2) hx2]
  have hU_cs : HasCompactSupport U :=
    hasCompactSupport_of_eq_zero_of_norm_ge (R := R2) hU_zero_hi
  -- Step 1: Ampère's law on Φ
  have hΦ_Om : ∀ x ∈ Om, Φ x = w x := fun x hx => by
    have hball := hOm_sub hx
    rw [Metric.mem_ball, dist_zero_right] at hball
    have hx2 : ‖x‖ ^ 2 ≤ R1i ^ 2 := by nlinarith [norm_nonneg x]
    simp [Φ, t, hq_one (‖x‖ ^ 2) hx2]
  have hamp : mu0 * ∫ x in Om, ⟪JJ x, w x⟫ = ∫ x, ⟪BB x, curl Φ x⟫ := by
    have h1 := hB.ampere Φ hΦ_cd1 hΦ_cs
    have h2 : ∫ x in Om, ⟪JJ x, Φ x⟫ = ∫ x in Om, ⟪JJ x, w x⟫ :=
      setIntegral_congr_fun hOm.measurableSet fun x hx => by rw [hΦ_Om x hx]
    rw [h2] at h1
    exact h1.symm
  -- Step 2: Decompose curl Φ = (l + 1) ∇(t H) + U
  have heul : ∀ x : E3, ⟪x, ∇ H x⟫ = (ll : ℝ) * H x := fun x => euler_realPoly hp x
  have hgrad_t : ∀ x : E3, ∇ t x = φ (‖x‖ ^ 2) • x := fun x =>
    gradient_comp_norm_sq (hq_diff (‖x‖ ^ 2))
  have hcurl_Φ : ∀ x : E3,
      curl Φ x = ((ll : ℝ) + 1) • ∇ (fun y => t y * H y) x + U x := fun x => by
    have h1 := curl_smul (ht_cd1.differentiable one_ne_zero x)
      ((hw_cd.of_le (by simp)).differentiable one_ne_zero x)
    have h2 : curl w x = ((ll : ℝ) + 1) • ∇ H x := curl_toroidal hp hh x
    have h3 := gradient_mul (ht_cd1.differentiable one_ne_zero x)
      ((hH_cd.of_le (by simp)).differentiable one_ne_zero x)
    have h4 : cross (∇ t x) (w x) =
        φ (‖x‖ ^ 2) • (‖x‖ ^ 2 • ∇ H x - ((ll : ℝ) * H x) • x) := by
      rw [hgrad_t x, cross_smul_left, show w x = cross (∇ H x) x from rfl,
        cross_cross_right, heul x]
    rw [show curl Φ x = curl (fun y => t y • w y) x from rfl, h1, h2, h3, h4,
      hgrad_t x]
    ext i
    simp only [U, A, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  -- Step 3: Gauss's law kills the ∇(t H) term
  have hgrad_tH_cs : HasCompactSupport (∇ (fun y => t y * H y)) :=
    hasCompactSupport_of_eq_zero_of_norm_ge (R := R2) fun x hx => by
      have hx2 : R2i < ‖x‖ := by linarith
      have hev : (fun y => t y * H y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx2] with y hy
        have hy2 : R2i ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
        simp [t, hq_zero (‖y‖ ^ 2) hy2]
      have hf0 : fderiv ℝ (fun y => t y * H y) x = 0 := by
        rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) x).fderiv]
      simp only [gradient, hf0, map_zero]
  have hint_tH : Integrable (fun x => ⟪BB x, ∇ (fun y => t y * H y) x⟫) volume :=
    integrable_inner_of_locallyIntegrable hB.locallyIntegrable
      (continuous_gradient_of_contDiff htH_cd1) hgrad_tH_cs
  have hint_U : Integrable (fun x => ⟪BB x, U x⟫) volume :=
    integrable_inner_of_locallyIntegrable hB.locallyIntegrable hU_cd1.continuous hU_cs
  have hstep3 : ∫ x, ⟪BB x, curl Φ x⟫ = ∫ x, ⟪BB x, U x⟫ := by
    have hfun : (fun x => ⟪BB x, curl Φ x⟫) = fun x =>
        ((ll : ℝ) + 1) * ⟪BB x, ∇ (fun y => t y * H y) x⟫ + ⟪BB x, U x⟫ := by
      ext x
      rw [hcurl_Φ x, inner_add_right, inner_smul_right]
    rw [hfun, integral_add (hint_tH.const_mul _) hint_U, integral_const_mul,
      hB.gauss (fun y => t y * H y) htH_cd1 htH_cs, mul_zero, zero_add]
  -- Step 4: Replace BB by -∇ Ps_ext on support of U and integrate by parts
  have hBU_eq : ∀ x : E3, ⟪BB x, U x⟫ = -⟪∇ Ps_ext x, U x⟫ := fun x => by
    by_cases hx : Rb < ‖x‖
    · rw [hBB_eq x (lt_trans (lt_trans hR0_Ra hRa_Rb) hx), ← hPs_ext_grad x hx, inner_neg_left]
    · push_neg at hx
      rw [hU_zero_lo x (le_trans hx (le_of_lt hRb_R1)), inner_zero_right, inner_zero_right, neg_zero]
  have hstep4 : ∫ x, ⟪BB x, U x⟫ = ∫ x, Ps_ext x * divE3 U x := by
    simp_rw [hBU_eq]
    rw [integral_neg, integral_inner_gradient_eq_neg_integral_div hPs_ext_cd hU_cd1 hU_cs, neg_neg]
  -- Step 5: Compute divE3 U explicitly
  let psiRad : ℝ → ℝ := fun r =>
    -((ll : ℝ) + 1) * (2 * r ^ 2 * deriv φ (r ^ 2) + (2 * (ll : ℝ) + 3) * φ (r ^ 2))
  have hgradH_cd : ContDiff ℝ ∞ (∇ H) := contDiff_gradient_realPoly pp
  have hdivA : ∀ x : E3, divE3 A x = -((ll : ℝ) + 1) * (2 * (ll : ℝ) + 3) * H x := fun x => by
    have hdivH : divE3 (∇ H) x = 0 := by
      rw [show divE3 (∇ H) x = divE3 (∇ (realPoly pp)) x from rfl,
        divE3_gradient_realPoly pp x, hh, realPoly_zero]
    have h1 : divE3 (fun y => ‖y‖ ^ 2 • ∇ H y) x = 2 * (ll : ℝ) * H x := by
      rw [divE3_smul (contDiff_norm_sq_E3.differentiable (by simp) x)
        (hgradH_cd.differentiable (by simp) x),
        hdivH, mul_zero, zero_add, gradient_norm_sq_E3 x, real_inner_smul_left, heul x]
      ring
    have h2 : divE3 (fun y => ((2 * (ll : ℝ) + 1) * H y) • y) x =
        (2 * (ll : ℝ) + 1) * ((ll : ℝ) + 3) * H x := by
      have hsc : DifferentiableAt ℝ (fun y => (2 * (ll : ℝ) + 1) * H y) x :=
        (contDiff_const.mul hH_cd).differentiable (by simp) x
      have hid : DifferentiableAt ℝ (fun y : E3 => y) x := differentiableAt_id
      rw [divE3_smul hsc hid, divE3_id x]
      have hgrad_c : ∇ (fun _ : E3 => (2 * (ll : ℝ) + 1)) x = 0 := by
        simp only [gradient, (hasFDerivAt_const (2 * (ll : ℝ) + 1) x).fderiv, map_zero]
      have hgrad_sc : ∇ (fun y => (2 * (ll : ℝ) + 1) * H y) x =
          (2 * (ll : ℝ) + 1) • ∇ H x := by
        rw [gradient_mul (hasFDerivAt_const (2 * (ll : ℝ) + 1) x).differentiableAt
          (hH_cd.differentiable (by simp) x), hgrad_c, smul_zero, add_zero]
      rw [hgrad_sc, real_inner_smul_left, real_inner_comm, heul x]
      ring
    have hA1 : DifferentiableAt ℝ (fun y : E3 => ‖y‖ ^ 2 • ∇ H y) x :=
      (contDiff_norm_sq_E3.smul hgradH_cd).differentiable (by simp) x
    have hA2 : DifferentiableAt ℝ (fun y : E3 => ((2 * (ll : ℝ) + 1) * H y) • y) x :=
      ((contDiff_const.mul hH_cd).smul contDiff_id).differentiable (by simp) x
    have hsub := divE3_sub hA1 hA2
    rw [show divE3 A x = divE3 (fun y => ‖y‖ ^ 2 • ∇ H y - ((2 * (ll : ℝ) + 1) * H y) • y) x
      from rfl, hsub, h1, h2]
    ring
  have hinner_xA : ∀ x : E3, ⟪x, A x⟫ = -((ll : ℝ) + 1) * ‖x‖ ^ 2 * H x := fun x => by
    simp only [A, inner_sub_right, inner_smul_right, heul x, real_inner_self_eq_norm_sq]
    ring
  have hdivU : ∀ x : E3, divE3 U x = psiRad ‖x‖ * H x := fun x => by
    rw [show divE3 U x = divE3 (fun y => φ (‖y‖ ^ 2) • A y) x from rfl,
      divE3_smul (hφsq_cd1.differentiable one_ne_zero x)
        (hA_cd.differentiable (by simp) x),
      hdivA x, gradient_comp_norm_sq (hφ_diff (‖x‖ ^ 2)), real_inner_smul_left, hinner_xA x]
    dsimp only [psiRad]
    ring
  -- Step 6: Convert to polar coordinates
  have hpsiRad_cont : Continuous psiRad :=
    continuous_const.mul
      (((continuous_const.mul (continuous_pow 2)).mul (hφ'_cont.comp (continuous_pow 2))).add
        (continuous_const.mul (hφ_cd1.continuous.comp (continuous_pow 2))))
  have hF_zero_lo : ∀ x : E3, ‖x‖ ≤ R1 → Ps_ext x * divE3 U x = 0 := fun x hx => by
    have hx2 : ‖x‖ ^ 2 < R1i ^ 2 := by nlinarith [norm_nonneg x]
    simp [hdivU x, psiRad, hφ_zero_lo (‖x‖ ^ 2) hx2, hφ'_zero_lo (‖x‖ ^ 2) hx2]
  have hF_zero_hi : ∀ x : E3, R2 ≤ ‖x‖ → Ps_ext x * divE3 U x = 0 := fun x hx => by
    have hx2 : R2i ^ 2 < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    simp [hdivU x, psiRad, hφ_zero_hi (‖x‖ ^ 2) hx2, hφ'_zero_hi (‖x‖ ^ 2) hx2]
  have hF_int : Integrable (fun x => Ps_ext x * divE3 U x) volume := by
    have hcont : Continuous (fun x => Ps_ext x * divE3 U x) := by
      have heq : (fun x => Ps_ext x * divE3 U x) = fun x => Ps_ext x * (psiRad ‖x‖ * H x) := by
        ext x; rw [hdivU x]
      rw [heq]
      exact hPs_ext_cd.continuous.mul ((hpsiRad_cont.comp continuous_norm).mul hH_cd.continuous)
    exact hcont.integrable_of_hasCompactSupport
      (hasCompactSupport_of_eq_zero_of_norm_ge (R := R2) hF_zero_hi)
  have hpolar : ∫ x, Ps_ext x * divE3 U x =
      ∫ r in Ioi (0 : ℝ), r ^ 2 *
        (∫ ww : S2, Ps_ext (r • (ww : E3)) * divE3 U (r • (ww : E3)) ∂sphereMeasure) :=
    integral_polar_E3 (hF_zero_lo 0 (by simp; linarith)) hF_int
  -- Step 7: Evaluate the spherical integral and reduce to a 1D interval integral over [R1, R2]
  let C : ℝ := 4 * Real.pi / (2 * (ll : ℝ) + 1) * aa ^ (ll + 2) * gg
  let G_rad : ℝ → ℝ := fun r => r ^ 2 * φ (r ^ 2) + (2 * (ll : ℝ) + 1) * q (r ^ 2)
  let G_rad' : ℝ → ℝ := fun r =>
    2 * r ^ 3 * deriv φ (r ^ 2) + (2 * (ll : ℝ) + 3) * r * φ (r ^ 2)
  have hrad_eq :
      (∫ r in Ioi (0 : ℝ), r ^ 2 *
          (∫ ww : S2, Ps_ext (r • (ww : E3)) * divE3 U (r • (ww : E3)) ∂sphereMeasure)) =
        ∫ r in R1..R2, (-((ll : ℝ) + 1) * C) * G_rad' r := by
    rw [intervalIntegral.integral_of_le (by linarith : R1 ≤ R2),
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext r
    by_cases hr : r ∈ Ioc R1 R2
    · have hr0 : r ∈ Ioi (0 : ℝ) := lt_trans hR1_pos hr.1
      simp only [Set.indicator_of_mem hr0, Set.indicator_of_mem hr]
      have hr_pos : 0 < r := hr0
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hr_Rb : Rb < r := lt_trans hRb_R1 hr.1
      have hr_R0 : R0 < r := lt_trans (lt_trans hR0_Ra hRa_Rb) hr_Rb
      have hinteg : ∀ ww : S2, Ps_ext (r • (ww : E3)) * divE3 U (r • (ww : E3)) =
          (psiRad r * r ^ ll) * (Ps (r • (ww : E3)) * realPoly pp (ww : E3)) := fun ww => by
        have hnorm : ‖r • (ww : E3)‖ = r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, norm_eq_of_mem_sphere ww, mul_one]
        rw [hPs_ext_eq (r • (ww : E3)) (by rwa [hnorm]), hdivU (r • (ww : E3)), hnorm,
          show H (r • (ww : E3)) = r ^ ll * realPoly pp (ww : E3) from realPoly_smul hp r (ww : E3)]
        ring
      simp_rw [hinteg, integral_const_mul, hPs_int r hr_R0]
      have hpow : r ^ 2 * r ^ ll * (aa * (aa / r) ^ (ll + 1)) = r * aa ^ (ll + 2) := by
        have hrpow : r ^ (ll + 1) ≠ 0 := pow_ne_zero (ll + 1) hr_ne
        have hr2 : r ^ 2 * r ^ ll = r * r ^ (ll + 1) := by
          rw [← pow_add, show 2 + ll = (ll + 1) + 1 from by omega, pow_succ']
        have ha2 : aa * aa ^ (ll + 1) = aa ^ (ll + 2) := by
          rw [show ll + 2 = (ll + 1) + 1 from rfl, pow_succ' aa (ll + 1)]
        rw [div_pow, hr2, ← ha2]
        calc r * r ^ (ll + 1) * (aa * (aa ^ (ll + 1) / r ^ (ll + 1)))
            = r * (aa * aa ^ (ll + 1)) * (r ^ (ll + 1) / r ^ (ll + 1)) := by ring
          _ = r * (aa * aa ^ (ll + 1)) := by rw [div_self hrpow, mul_one]
      dsimp only [psiRad, C, G_rad']
      calc r ^ 2 * (-(↑ll + 1) * (2 * r ^ 2 * deriv φ (r ^ 2) + (2 * ↑ll + 3) * φ (r ^ 2)) *
              r ^ ll * (4 * Real.pi / (2 * ↑ll + 1) * (aa * (aa / r) ^ (ll + 1)) * gg))
          = -(↑ll + 1) * (4 * Real.pi / (2 * ↑ll + 1) * gg) *
              (2 * r ^ 2 * deriv φ (r ^ 2) + (2 * ↑ll + 3) * φ (r ^ 2)) *
              (r ^ 2 * r ^ ll * (aa * (aa / r) ^ (ll + 1))) := by ring
        _ = -(↑ll + 1) * (4 * Real.pi / (2 * ↑ll + 1) * gg) *
              (2 * r ^ 2 * deriv φ (r ^ 2) + (2 * ↑ll + 3) * φ (r ^ 2)) *
              (r * aa ^ (ll + 2)) := by rw [hpow]
        _ = -(↑ll + 1) * (4 * Real.pi / (2 * ↑ll + 1) * aa ^ (ll + 2) * gg) *
              (2 * r ^ 3 * deriv φ (r ^ 2) + (2 * ↑ll + 3) * r * φ (r ^ 2)) := by ring
    · by_cases hr0 : r ∈ Ioi (0 : ℝ)
      · simp only [Set.indicator_of_mem hr0, Set.indicator, hr, ↓reduceIte]
        have hr_pos : 0 < r := hr0
        have hpsi0 : psiRad r = 0 := by
          rcases not_and_or.1 hr with hle | hgt
          · push_neg at hle
            have hr2 : r ^ 2 < R1i ^ 2 := by nlinarith
            simp [psiRad, hφ_zero_lo (r ^ 2) hr2, hφ'_zero_lo (r ^ 2) hr2]
          · push_neg at hgt
            have hr2 : R2i ^ 2 < r ^ 2 := by nlinarith
            simp [psiRad, hφ_zero_hi (r ^ 2) hr2, hφ'_zero_hi (r ^ 2) hr2]
        have hzero_int : ∀ ww : S2, Ps_ext (r • (ww : E3)) * divE3 U (r • (ww : E3)) = 0 := fun ww => by
          have hnorm : ‖r • (ww : E3)‖ = r := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, norm_eq_of_mem_sphere ww, mul_one]
          simp [hdivU (r • (ww : E3)), hnorm, hpsi0]
        simp [hzero_int]
      · simp [hr, hr0]
  -- Step 8: Evaluate the 1D integral by the Fundamental Theorem of Calculus
  have hG_deriv : ∀ r : ℝ, HasDerivAt G_rad (G_rad' r) r := fun r => by
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hφ_sq_raw := (hφ_diff (r ^ 2)).hasDerivAt.comp r hsq
    have hφ_sq : HasDerivAt (fun u : ℝ => φ (u ^ 2)) (deriv φ (r ^ 2) * (2 * r)) r := hφ_sq_raw
    have hq_sq_raw := (hq_diff (r ^ 2)).hasDerivAt.comp r hsq
    have hq_sq : HasDerivAt (fun u : ℝ => q (u ^ 2)) (deriv q (r ^ 2) * (2 * r)) r := hq_sq_raw
    have hsum := (hsq.fun_mul hφ_sq).fun_add (hq_sq.const_mul (2 * (ll : ℝ) + 1))
    convert hsum using 1
    dsimp only [G_rad', φ]
    ring
  have hG'_cont : Continuous G_rad' :=
    ((continuous_const.mul (continuous_pow 3)).mul (hφ'_cont.comp (continuous_pow 2))).add
      ((continuous_const.mul continuous_id).mul (hφ_cd1.continuous.comp (continuous_pow 2)))
  have hFTC : ∫ r in R1..R2, G_rad' r = -(2 * (ll : ℝ) + 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hG_deriv r)
      (hG'_cont.intervalIntegrable R1 R2)]
    dsimp only [G_rad]
    rw [hφ_zero_hi (R2 ^ 2) hR2_sq, hq_zero (R2 ^ 2) (le_of_lt hR2_sq),
      hφ_zero_lo (R1 ^ 2) hR1i_sq, hq_one (R1 ^ 2) (le_of_lt hR1i_sq)]
    ring
  -- Step 9: Combine all equalities and divide by mu0 > 0
  have htotal : mu0 * ∫ x in Om, ⟪JJ x, w x⟫ = mu0 * (kappa mu0 aa ll * gg) := by
    calc mu0 * ∫ x in Om, ⟪JJ x, w x⟫
        = ∫ x, ⟪BB x, curl Φ x⟫ := hamp
      _ = ∫ x, ⟪BB x, U x⟫ := hstep3
      _ = ∫ x, Ps_ext x * divE3 U x := hstep4
      _ = ∫ r in Ioi (0 : ℝ), r ^ 2 *
            (∫ ww : S2, Ps_ext (r • (ww : E3)) * divE3 U (r • (ww : E3)) ∂sphereMeasure) := hpolar
      _ = ∫ r in R1..R2, (-((ll : ℝ) + 1) * C) * G_rad' r := hrad_eq
      _ = (-((ll : ℝ) + 1) * C) * ∫ r in R1..R2, G_rad' r := intervalIntegral.integral_const_mul _ _
      _ = (-((ll : ℝ) + 1) * C) * -(2 * (ll : ℝ) + 1) := by rw [hFTC]
      _ = mu0 * (kappa mu0 aa ll * gg) := by
          dsimp only [C, kappa]
          have h2l : (2 * (ll : ℝ) + 1) ≠ 0 := by positivity
          have hmu_ne : mu0 ≠ 0 := ne_of_gt hmu
          calc (-((ll : ℝ) + 1) * (4 * Real.pi / (2 * (ll : ℝ) + 1) * aa ^ (ll + 2) * gg)) *
                -(2 * (ll : ℝ) + 1)
              = 4 * Real.pi * ((ll : ℝ) + 1) * aa ^ (ll + 2) * gg *
                  ((2 * (ll : ℝ) + 1) / (2 * (ll : ℝ) + 1)) := by ring
            _ = 4 * Real.pi * ((ll : ℝ) + 1) * aa ^ (ll + 2) * gg * (mu0 / mu0) := by
                rw [div_self h2l, div_self hmu_ne]
            _ = mu0 * (4 * Real.pi * ((ll : ℝ) + 1) * aa ^ (ll + 2) / mu0 * gg) := by ring
  exact mul_left_cancel₀ (ne_of_gt hmu) htotal

end DynamoLaws
