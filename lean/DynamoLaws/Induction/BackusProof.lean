-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Basic
public import DynamoLaws.Gubbins.Radial
public import DynamoLaws.Sphere.ZeroMean
public import DynamoLaws.Induction.ShellOrthogonal

/-!
# Backus's inequality for poloidal fields
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient ENNReal NNReal

private lemma vec3_zero (a b c : ℝ) : (!₂[a, b, c] : E3) 0 = a := rfl
private lemma vec3_one (a b c : ℝ) : (!₂[a, b, c] : E3) 1 = b := rfl
private lemma vec3_two (a b c : ℝ) : (!₂[a, b, c] : E3) 2 = c := rfl

private lemma ext_E3 {xx yy : E3} (h0 : xx 0 = yy 0) (h1 : xx 1 = yy 1) (h2 : xx 2 = yy 2) :
    xx = yy := by
  ext jj
  fin_cases jj
  · exact h0
  · exact h1
  · exact h2

private lemma inner_e3 (aa bb : E3) :
    ⟪aa, bb⟫ = aa 0 * bb 0 + aa 1 * bb 1 + aa 2 * bb 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three] <;> ring

private lemma sphere_sq (ww : S2) :
    (ww : E3) 0 ^ 2 + (ww : E3) 1 ^ 2 + (ww : E3) 2 ^ 2 = 1 := by
  have h1 : ⟪(ww : E3), (ww : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ww, one_pow]
  rw [inner_e3] at h1
  linarith

/-! ### Polynomials with real coefficients -/

private lemma realPoly_add (pp qq : MvPolynomial (Fin 3) ℝ) (xx : E3) :
    realPoly (pp + qq) xx = realPoly pp xx + realPoly qq xx := by simp [realPoly]
private lemma realPoly_sub (pp qq : MvPolynomial (Fin 3) ℝ) (xx : E3) :
    realPoly (pp - qq) xx = realPoly pp xx - realPoly qq xx := by simp [realPoly]
private lemma realPoly_mul (pp qq : MvPolynomial (Fin 3) ℝ) (xx : E3) :
    realPoly (pp * qq) xx = realPoly pp xx * realPoly qq xx := by simp [realPoly]
private lemma realPoly_X (ii : Fin 3) (xx : E3) :
    realPoly (MvPolynomial.X ii) xx = xx ii := by simp [realPoly]
private lemma realPoly_C (aa : ℝ) (xx : E3) :
    realPoly (MvPolynomial.C aa) xx = aa := by simp [realPoly]
private lemma realPoly_one (xx : E3) : realPoly 1 xx = 1 := by simp [realPoly]
private lemma realPoly_zero (xx : E3) : realPoly 0 xx = 0 := by simp [realPoly]

private lemma contDiff_realPoly (pp : MvPolynomial (Fin 3) ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (realPoly pp) := by
  induction pp using MvPolynomial.induction_on
  · rename_i a
    have h : realPoly (MvPolynomial.C a) = fun _ => a := by ext y; simp [realPoly]
    rw [h]; exact contDiff_const
  · rename_i p q hp hq
    have h : realPoly (p + q) = fun y => realPoly p y + realPoly q y := by ext y; simp [realPoly]
    rw [h]; exact hp.add hq
  · rename_i p k hp
    have h : realPoly (p * MvPolynomial.X k) =
        fun y => realPoly p y * (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) y := by
      ext y; simp [realPoly]
    rw [h]
    exact hp.mul (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff

private lemma hasFDerivAt_realPoly (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) :
    HasFDerivAt (realPoly pp)
      (∑ ii : Fin 3, realPoly (MvPolynomial.pderiv ii pp) xx •
        (EuclideanSpace.proj ii : E3 →L[ℝ] ℝ)) xx := by
  induction pp using MvPolynomial.induction_on
  · rename_i a
    have hc : realPoly (MvPolynomial.C a) = fun _ => a := by ext y; simp [realPoly]
    have h0 : (∑ ii : Fin 3, realPoly (MvPolynomial.pderiv ii (MvPolynomial.C a)) xx •
        (EuclideanSpace.proj ii : E3 →L[ℝ] ℝ)) = 0 := by
      simp [MvPolynomial.pderiv_C, realPoly]
    rw [hc, h0]
    exact hasFDerivAt_const a xx
  · rename_i p q hp hq
    have hadd : realPoly (p + q) = fun y => realPoly p y + realPoly q y := by
      ext y; simp [realPoly]
    rw [hadd]
    convert hp.fun_add hq using 1
    ext v
    simp [Fin.sum_univ_three, realPoly]
    ring
  · rename_i p k hp
    have hmul : realPoly (p * MvPolynomial.X k) =
        fun y => realPoly p y * realPoly (MvPolynomial.X k) y := by
      ext y; simp [realPoly]
    have hX : HasFDerivAt (realPoly (MvPolynomial.X k))
        (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) xx := by
      have h : realPoly (MvPolynomial.X k) = ⇑(EuclideanSpace.proj k : E3 →L[ℝ] ℝ) := by
        ext y; simp [realPoly]
      rw [h]
      exact (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt
    rw [hmul]
    convert hp.fun_mul hX using 1
    ext v
    fin_cases k <;>
      simp [Fin.sum_univ_three, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply,
        realPoly] <;>
      ring

private lemma fderiv_eq_inner_gradient {ph : E3 → ℝ} {xx : E3} (hd : DifferentiableAt ℝ ph xx)
    (vv : E3) : fderiv ℝ ph xx vv = ⟪vv, ∇ ph xx⟫ := by
  have hf : HasFDerivAt ph (InnerProductSpace.toDual ℝ E3 (∇ ph xx)) xx :=
    hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt
  rw [hf.fderiv, real_inner_comm]
  simp

private lemma gradient_realPoly_apply (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) (ii : Fin 3) :
    (∇ (realPoly pp) xx) ii = realPoly (MvPolynomial.pderiv ii pp) xx := by
  have hd : DifferentiableAt ℝ (realPoly pp) xx :=
    (hasFDerivAt_realPoly pp xx).differentiableAt
  have h1 : fderiv ℝ (realPoly pp) xx (basisVec ii) = ⟪basisVec ii, ∇ (realPoly pp) xx⟫ :=
    fderiv_eq_inner_gradient hd (basisVec ii)
  have h2 : ⟪basisVec ii, ∇ (realPoly pp) xx⟫ = (∇ (realPoly pp) xx) ii := by
    rw [inner_e3]
    fin_cases ii <;> simp [basisVec]
  rw [← h2, ← h1, (hasFDerivAt_realPoly pp xx).fderiv]
  fin_cases ii <;> simp [Fin.sum_univ_three, basisVec]

private lemma pderiv_X_eq (jj kk : Fin 3) :
    MvPolynomial.pderiv jj (MvPolynomial.X kk : MvPolynomial (Fin 3) ℝ)
      = if jj = kk then 1 else 0 := by
  by_cases h : kk = jj
  · subst h; simp [MvPolynomial.pderiv_X, Pi.single_apply]
  · simp [MvPolynomial.pderiv_X, Pi.single_apply, h, Ne.symm h]

private lemma pderiv_mul' (jj : Fin 3) (pp qq : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.pderiv jj (pp * qq)
      = pp * MvPolynomial.pderiv jj qq + qq * MvPolynomial.pderiv jj pp := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private lemma pderiv_comm_e3 (ii jj : Fin 3) (pp : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.pderiv ii (MvPolynomial.pderiv jj pp) =
      MvPolynomial.pderiv jj (MvPolynomial.pderiv ii pp) := by
  induction pp using MvPolynomial.induction_on
  · rename_i a; simp [MvPolynomial.pderiv_C]
  · rename_i p q hp hq; simp only [map_add, hp, hq]
  · rename_i p k hp
    simp only [pderiv_mul', map_add, pderiv_X_eq, hp]
    split_ifs <;> simp <;> ring

/-- The components of `x × ∇Y`. -/
private def rotP (pp : MvPolynomial (Fin 3) ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![MvPolynomial.X 1 * MvPolynomial.pderiv 2 pp - MvPolynomial.X 2 * MvPolynomial.pderiv 1 pp,
    MvPolynomial.X 2 * MvPolynomial.pderiv 0 pp - MvPolynomial.X 0 * MvPolynomial.pderiv 2 pp,
    MvPolynomial.X 0 * MvPolynomial.pderiv 1 pp - MvPolynomial.X 1 * MvPolynomial.pderiv 0 pp]

private def gradP (pp : MvPolynomial (Fin 3) ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  fun jj => MvPolynomial.pderiv jj pp

private def radP (pp : MvPolynomial (Fin 3) ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  fun jj => MvPolynomial.X jj * pp

/-- The Laplacian of the sphere on polynomials. -/
private def lapP (pp : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  rotP (rotP pp 0) 0 + rotP (rotP pp 1) 1 + rotP (rotP pp 2) 2

/-- The vector field with polynomial components. -/
private def polyField (qq : Fin 3 → MvPolynomial (Fin 3) ℝ) (xx : E3) : E3 :=
  !₂[realPoly (qq 0) xx, realPoly (qq 1) xx, realPoly (qq 2) xx]

private lemma inner_polyField (vv : E3) (qq : Fin 3 → MvPolynomial (Fin 3) ℝ) (xx : E3) :
    ⟪vv, polyField qq xx⟫
      = vv 0 * realPoly (qq 0) xx + vv 1 * realPoly (qq 1) xx + vv 2 * realPoly (qq 2) xx := by
  rw [inner_e3]; rfl

private lemma polyField_gradP (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) :
    polyField (gradP pp) xx = ∇ (realPoly pp) xx := by
  apply ext_E3 <;> rw [gradient_realPoly_apply] <;> rfl

private lemma polyField_rotP (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) :
    polyField (rotP pp) xx = -cross (∇ (realPoly pp) xx) xx := by
  apply ext_E3 <;>
    simp [polyField, rotP, cross, gradient_realPoly_apply, realPoly_sub, realPoly_mul,
      realPoly_X] <;> ring

private lemma polyField_radP (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) :
    polyField (radP pp) xx = realPoly pp xx • xx := by
  apply ext_E3 <;> simp [polyField, radP, realPoly_mul, realPoly_X] <;> ring

private def aP (ii : Fin 3) (ff : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.pderiv ii ff - MvPolynomial.X ii * (MvPolynomial.X 0 * MvPolynomial.pderiv 0 ff
    + MvPolynomial.X 1 * MvPolynomial.pderiv 1 ff + MvPolynomial.X 2 * MvPolynomial.pderiv 2 ff)

private def cP (ii : Fin 3) (ff : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  (MvPolynomial.X 0 * MvPolynomial.pderiv 0 (MvPolynomial.pderiv ii ff)
    + MvPolynomial.X 1 * MvPolynomial.pderiv 1 (MvPolynomial.pderiv ii ff)
    + MvPolynomial.X 2 * MvPolynomial.pderiv 2 (MvPolynomial.pderiv ii ff))
  - MvPolynomial.X ii * (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 ff)
    + MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 ff)
    + MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 ff))

/-- On the unit sphere `(Δ f) e_i = ∇ a_i + x × ∇ (x × ∇ f)_i - c_i x`. -/
private lemma key_identity (ii : Fin 3) (ff : MvPolynomial (Fin 3) ℝ) (vv : E3) (ww : S2) :
    vv ii * realPoly (lapP ff) ww
      = ⟪vv, polyField (gradP (aP ii ff)) ww⟫ + ⟪vv, polyField (rotP (rotP ff ii)) ww⟫
        - ⟪vv, polyField (radP (cP ii ff)) ww⟫ := by
  have hw := sphere_sq ww
  simp only [inner_polyField]
  have c10 := pderiv_comm_e3 1 0 ff
  have c20 := pderiv_comm_e3 2 0 ff
  have c21 := pderiv_comm_e3 2 1 ff
  fin_cases ii
  · simp [lapP, aP, cP, rotP, gradP, radP, pderiv_mul', pderiv_X_eq, c10, c20, c21,
      realPoly_add, realPoly_sub, realPoly_mul, realPoly_X, realPoly_zero, realPoly_one]
    linear_combination (vv 0 * realPoly (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 ff)) ww
      + vv 1 * realPoly (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 ff)) ww
      + vv 2 * realPoly (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 2 ff)) ww) * hw
  · simp [lapP, aP, cP, rotP, gradP, radP, pderiv_mul', pderiv_X_eq, c10, c20, c21,
      realPoly_add, realPoly_sub, realPoly_mul, realPoly_X, realPoly_zero, realPoly_one]
    linear_combination (vv 0 * realPoly (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 ff)) ww
      + vv 1 * realPoly (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 ff)) ww
      + vv 2 * realPoly (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 ff)) ww) * hw
  · simp [lapP, aP, cP, rotP, gradP, radP, pderiv_mul', pderiv_X_eq, c10, c20, c21,
      realPoly_add, realPoly_sub, realPoly_mul, realPoly_X, realPoly_zero, realPoly_one]
    linear_combination (vv 0 * realPoly (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 2 ff)) ww
      + vv 1 * realPoly (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 ff)) ww
      + vv 2 * realPoly (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 ff)) ww) * hw

/-! ### Complex polynomials -/

private lemma exists_re_im (pp : MvPolynomial (Fin 3) ℂ) : ∃ aa bb : MvPolynomial (Fin 3) ℝ,
    polyFun pp = fun xx => ((realPoly aa xx : ℝ) : ℂ) + Complex.I * ((realPoly bb xx : ℝ) : ℂ) := by
  induction pp using MvPolynomial.induction_on
  next cc =>
    refine ⟨MvPolynomial.C cc.re, MvPolynomial.C cc.im, funext fun xx => ?_⟩
    simp only [polyFun, MvPolynomial.eval_C, realPoly_C]
    rw [mul_comm]; exact (Complex.re_add_im cc).symm
  next p q hp hq =>
    obtain ⟨a1, b1, h1⟩ := hp
    obtain ⟨a2, b2, h2⟩ := hq
    refine ⟨a1 + a2, b1 + b2, funext fun xx => ?_⟩
    have e1 := congrFun h1 xx
    have e2 := congrFun h2 xx
    simp only [polyFun, map_add, realPoly_add] at e1 e2 ⊢
    rw [e1, e2]; push_cast; ring
  next p ii hp =>
    obtain ⟨a1, b1, h1⟩ := hp
    refine ⟨a1 * MvPolynomial.X ii, b1 * MvPolynomial.X ii, funext fun xx => ?_⟩
    have e1 := congrFun h1 xx
    simp only [polyFun, map_mul, MvPolynomial.eval_X, realPoly_mul, realPoly_X] at e1 ⊢
    rw [e1]; push_cast; ring

private lemma rotD_re_im (ii : Fin 3) (aa bb : MvPolynomial (Fin 3) ℝ) :
    rotD ii (fun xx => ((realPoly aa xx : ℝ) : ℂ) + Complex.I * ((realPoly bb xx : ℝ) : ℂ))
      = fun xx => ((realPoly (rotP aa ii) xx : ℝ) : ℂ)
        + Complex.I * ((realPoly (rotP bb ii) xx : ℝ) : ℂ) := by
  funext xx
  have h1 := (Complex.ofRealCLM.hasFDerivAt (x := realPoly aa xx)).comp xx
    (hasFDerivAt_realPoly aa xx)
  have h2 := ((Complex.ofRealCLM.hasFDerivAt (x := realPoly bb xx)).comp xx
    (hasFDerivAt_realPoly bb xx)).const_mul Complex.I
  have h3 : HasFDerivAt (fun xx => ((realPoly aa xx : ℝ) : ℂ)
      + Complex.I * ((realPoly bb xx : ℝ) : ℂ)) _ xx := h1.fun_add h2
  rw [rotD, h3.fderiv]
  fin_cases ii <;>
    simp [Fin.sum_univ_three, cross, basisVec, rotP, realPoly_sub, realPoly_mul, realPoly_X] <;>
    ring

private lemma sphereLaplacian_re_im (aa bb : MvPolynomial (Fin 3) ℝ) :
    sphereLaplacian (fun xx => ((realPoly aa xx : ℝ) : ℂ) + Complex.I * ((realPoly bb xx : ℝ) : ℂ))
      = fun xx => ((realPoly (lapP aa) xx : ℝ) : ℂ)
        + Complex.I * ((realPoly (lapP bb) xx : ℝ) : ℂ) := by
  funext xx
  simp only [sphereLaplacian, rotD_re_im, Fin.sum_univ_three, lapP, realPoly_add]
  push_cast; ring

/-! ### Fields on the sphere -/

private lemma continuous_polyField (qq : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    Continuous (polyField qq) := by
  have heq : polyField qq = fun xx => realPoly (qq 0) xx • basisVec 0
      + realPoly (qq 1) xx • basisVec 1 + realPoly (qq 2) xx • basisVec 2 := by
    funext xx
    apply ext_E3 <;> simp [polyField, basisVec]
  have hc : ∀ jj, Continuous (realPoly (qq jj)) := fun jj => (contDiff_realPoly (qq jj) 0).continuous
  rw [heq]
  exact (((hc 0).smul continuous_const).add ((hc 1).smul continuous_const)).add
    ((hc 2).smul continuous_const)

private lemma memLp_sphere {FF : Type*} [NormedAddCommGroup FF] {ff : S2 → FF} (hf : Continuous ff) :
    MemLp ff 2 sphereMeasure := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  obtain ⟨CC, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable CC (ae_of_all _ fun ww => hC ww (mem_univ ww))

private lemma memLp_polyField (qq : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    MemLp (fun ww : S2 => polyField qq ww) 2 sphereMeasure :=
  memLp_sphere ((continuous_polyField qq).comp continuous_subtypeVal)

private lemma inner_toLp {uu vv : S2 → E3} (hu : MemLp uu 2 sphereMeasure)
    (hv : MemLp vv 2 sphereMeasure) :
    ⟪hu.toLp uu, hv.toLp vv⟫ = ∫ ww, ⟪uu ww, vv ww⟫ ∂sphereMeasure := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with ww h1 h2
  rw [h1, h2]

private lemma integrable_inner_sphere {uu vv : S2 → E3} (hu : MemLp uu 2 sphereMeasure)
    (hv : MemLp vv 2 sphereMeasure) :
    Integrable (fun ww => ⟪uu ww, vv ww⟫) sphereMeasure := by
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hu.toLp uu) (hv.toLp vv)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with ww h1 h2
  rw [h1, h2]

private lemma eq_zero_of_integral_zero {ff : S2 → ℝ} (hf : Continuous ff) (h0 : ∀ ww, 0 ≤ ff ww)
    (hi : ∫ ww, ff ww ∂sphereMeasure = 0) (ww : S2) : ff ww = 0 := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  have hint : Integrable ff sphereMeasure :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 := (integral_eq_zero_iff_of_nonneg h0 hint).1 hi
  exact congrFun ((Continuous.ae_eq_iff_eq (μ := sphereMeasure) hf continuous_const).1 h1) ww

/-! ### Weakly harmonic functions on the sphere are constant -/

private lemma fderiv_tangent {FF : E3 → ℂ} {ww uu : E3} (h1 : ⟪ww, ww⟫ = 1) (h0 : ⟪ww, uu⟫ = 0)
    (hr : ∀ ii, rotD ii FF ww = 0) : fderiv ℝ FF ww uu = 0 := by
  have hu : uu = (cross ww uu) 0 • cross (basisVec 0) ww + (cross ww uu) 1 • cross (basisVec 1) ww
      + (cross ww uu) 2 • cross (basisVec 2) ww := by
    rw [inner_e3] at h1 h0
    apply ext_E3
    · simp [cross, basisVec]
      linear_combination (-(uu 0)) * h1 + (ww 0) * h0
    · simp [cross, basisVec]
      linear_combination (-(uu 1)) * h1 + (ww 1) * h0
    · simp [cross, basisVec]
      linear_combination (-(uu 2)) * h1 + (ww 2) * h0
  have e0 := hr 0
  have e1 := hr 1
  have e2 := hr 2
  unfold rotD at e0 e1 e2
  rw [hu, map_add, map_add, map_smul, map_smul, map_smul, e0, e1, e2]
  simp

private lemma const_on_sphere {FF : E3 → ℂ} (hF : ContDiff ℝ ∞ FF)
    (hr : ∀ ii, ∀ ww : S2, rotD ii FF ww = 0) (w1 w2 : S2) : FF w1 = FF w2 := by
  set NN : E3 → E3 := fun xx => ‖xx‖⁻¹ • xx with hNN
  have hd : ∀ xx : E3, xx ≠ 0 → DifferentiableAt ℝ NN xx := fun xx hx =>
    ((differentiableAt_id.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul differentiableAt_id
  have hn : ∀ xx : E3, xx ≠ 0 → ‖NN xx‖ = 1 := fun xx hx => by
    rw [hNN, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hFd : Differentiable ℝ FF := hF.differentiable (by simp)
  have hz : ({0}ᶜ : Set E3).EqOn (fderiv ℝ (fun xx => FF (NN xx))) 0 := by
    intro xx hx
    have hx0 : xx ≠ 0 := hx
    have h1 : HasFDerivAt (fun yy => FF (NN yy)) ((fderiv ℝ FF (NN xx)).comp (fderiv ℝ NN xx)) xx :=
      (hFd (NN xx)).hasFDerivAt.comp xx (hd xx hx0).hasFDerivAt
    rw [h1.fderiv]
    ext vv
    have h2 := (hd xx hx0).hasFDerivAt.inner ℝ (hd xx hx0).hasFDerivAt
    have h3 : (fun yy => ⟪NN yy, NN yy⟫) =ᶠ[𝓝 xx] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with yy hy
      rw [real_inner_self_eq_norm_sq, hn yy hy, one_pow]
    have h4 := (h2.congr_of_eventuallyEq h3.symm).unique (hasFDerivAt_const (1 : ℝ) xx)
    have h5 := congrArg (fun LL : E3 →L[ℝ] ℝ => LL vv) h4
    simp [fderivInnerCLM_apply] at h5
    rw [real_inner_comm] at h5
    have h6 : ⟪NN xx, fderiv ℝ NN xx vv⟫ = 0 := by
      first
        | linarith
        | (rw [real_inner_comm]; linarith)
    exact fderiv_tangent (by rw [real_inner_self_eq_norm_sq, hn xx hx0, one_pow]) h6
      fun ii => hr ii ⟨NN xx, by rw [mem_sphere_zero_iff_norm]; exact hn xx hx0⟩
  have hdiff : DifferentiableOn ℝ (fun xx => FF (NN xx)) ({0}ᶜ : Set E3) := fun xx hx =>
    ((hFd (NN xx)).comp xx (hd xx hx)).differentiableWithinAt
  have hrank : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by norm_num : 1 < 3)
  have hconn : IsPreconnected ({0}ᶜ : Set E3) :=
    (isPathConnected_compl_singleton_of_one_lt_rank hrank 0).isConnected.isPreconnected
  have hne : ∀ ww : S2, (ww : E3) ≠ 0 := fun ww => by
    rw [← norm_ne_zero_iff, norm_eq_of_mem_sphere ww]; exact one_ne_zero
  have hNw : ∀ ww : S2, NN ww = ww := fun ww => by
    rw [hNN]; simp only [norm_eq_of_mem_sphere ww, inv_one, one_smul]
  have h := isOpen_compl_singleton.is_const_of_fderiv_eq_zero hconn hdiff hz (hne w1) (hne w2)
  simpa only [hNw] using h

open scoped ComplexConjugate InnerProductSpace in
private lemma ae_const_of_harmonic {wf : L2S}
    (hh : ∀ pp : MvPolynomial (Fin 3) ℂ,
      ∫ ww : S2, wf ww * conj (sphereLaplacian (polyFun pp) ww) ∂sphereMeasure = 0) :
    ∃ cc : ℂ, wf =ᵐ[sphereMeasure] fun _ => cc := by
  have hmem : ∀ NN, (polySpace NN).starProjection wf ∈ Submodule.span ℂ {polyL2 1} := by
    intro NN
    obtain ⟨pp, hp, hpf⟩ := exists_of_mem_polySpace
      (Submodule.starProjection_apply_mem (polySpace NN) wf)
    obtain ⟨qq, hq1, hq2⟩ := exists_laplacian_polyFun pp
    have hq : polyL2 qq ∈ polySpace NN := mem_polySpace (hq1.trans hp)
    have e1 : ⟪polyL2 qq, wf⟫_ℂ = 0 := by
      rw [inner_polyL2_left, ← hq2]; exact hh pp
    have e2 : ⟪polyL2 qq, polyL2 pp⟫_ℂ = 0 := by
      have h1 := Submodule.inner_starProjection_left_eq_right (polySpace NN) (polyL2 qq) wf
      rw [Submodule.starProjection_eq_self_iff.2 hq, e1] at h1
      rw [hpf]; exact h1.symm
    rw [inner_polyL2, ← hq2, spherePair_laplacian (contDiff_polyFun pp) (contDiff_polyFun pp),
      neg_eq_zero] at e2
    simp only [spherePair_self] at e2
    have e3 : ∑ ii, ∫ ww : S2, ‖rotD ii (polyFun pp) ww‖ ^ 2 ∂sphereMeasure = 0 := by
      exact_mod_cast e2
    have e4 : ∀ ii, ∫ ww : S2, ‖rotD ii (polyFun pp) ww‖ ^ 2 ∂sphereMeasure = 0 := fun ii =>
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => integral_nonneg fun _ => by positivity)).1 e3 ii (Finset.mem_univ ii)
    have e5 : ∀ ii, ∀ ww : S2, rotD ii (polyFun pp) ww = 0 := by
      intro ii ww
      have hc : Continuous fun ww : S2 => ‖rotD ii (polyFun pp) ww‖ ^ 2 :=
        (((contDiff_rotD ii (contDiff_polyFun pp)).continuous.comp continuous_subtypeVal).norm).pow 2
      have h1 := eq_zero_of_integral_zero hc (fun _ => by positivity) (e4 ii) ww
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    let w0 : S2 := ⟨basisVec 0, by rw [mem_sphere_zero_iff_norm]; simp [basisVec]⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨polyFun pp w0, ?_⟩
    rw [← hpf]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (polyFun pp w0) (polyL2 1), polyL2_coe 1, polyL2_coe pp]
      with ww h1 h2 h3
    rw [h1, Pi.smul_apply, h2, h3, const_on_sphere (contDiff_polyFun pp) e5 ww w0]
    simp [polyFun]
  have hlim : wf ∈ Submodule.span ℂ {polyL2 1} :=
    (Submodule.closed_of_finiteDimensional _).mem_of_tendsto (tendsto_proj wf)
      (Eventually.of_forall hmem)
  obtain ⟨cc, hc⟩ := Submodule.mem_span_singleton.1 hlim
  refine ⟨cc, ?_⟩
  filter_upwards [Lp.coeFn_smul cc (polyL2 1), polyL2_coe 1] with ww h1 h2
  rw [← hc, h1, Pi.smul_apply, h2]
  simp [polyFun]

/-! ### Hodge decomposition on the sphere -/

private lemma sphere_zero {vv : S2 → E3} (hv : MemLp vv 2 sphereMeasure)
    (h1 : ∀ YY, ∫ ww : S2, ⟪vv ww, polyField (gradP YY) ww⟫ ∂sphereMeasure = 0)
    (h2 : ∀ YY, ∫ ww : S2, ⟪vv ww, polyField (rotP YY) ww⟫ ∂sphereMeasure = 0)
    (h3 : ∀ YY, ∫ ww : S2, ⟪vv ww, polyField (radP YY) ww⟫ ∂sphereMeasure = 0) :
    ∀ᵐ ww ∂sphereMeasure, vv ww = 0 := by
  have hint : ∀ qq, Integrable (fun ww : S2 => ⟪vv ww, polyField qq ww⟫) sphereMeasure :=
    fun qq => integrable_inner_sphere hv (memLp_polyField qq)
  have hlapi : ∀ ii YY, Integrable (fun ww : S2 => vv ww ii * realPoly (lapP YY) ww)
      sphereMeasure := by
    intro ii YY
    simp_rw [key_identity]
    exact ((hint _).add (hint _)).sub (hint _)
  have hlap : ∀ ii YY, ∫ ww : S2, vv ww ii * realPoly (lapP YY) ww ∂sphereMeasure = 0 := by
    intro ii YY
    simp_rw [key_identity]
    have e1 := integral_sub ((hint (gradP (aP ii YY))).fun_add (hint (rotP (rotP YY ii))))
      (hint (radP (cP ii YY)))
    rw [e1, integral_add (hint _) (hint _), h1, h2, h3]
    simp
  have hcoord : ∀ ii : Fin 3, MemLp (fun ww => ((vv ww ii : ℝ) : ℂ)) 2 sphereMeasure := fun ii =>
    (Complex.ofRealCLM.comp (EuclideanSpace.proj ii : E3 →L[ℝ] ℝ)).comp_memLp' hv
  have hconst : ∀ ii : Fin 3, ∃ cc : ℝ, ∀ᵐ ww ∂sphereMeasure, vv ww ii = cc := by
    intro ii
    have hw := (hcoord ii).coeFn_toLp
    obtain ⟨cc, hc⟩ := ae_const_of_harmonic (wf := (hcoord ii).toLp _) (by
      intro pp
      obtain ⟨aa, bb, hab⟩ := exists_re_im pp
      rw [hab, sphereLaplacian_re_im]
      have e1 : ∫ ww : S2, ((hcoord ii).toLp _ : L2S) ww * (starRingEnd ℂ)
            (((realPoly (lapP aa) ww : ℝ) : ℂ) + Complex.I * ((realPoly (lapP bb) ww : ℝ) : ℂ))
            ∂sphereMeasure
          = ∫ ww : S2, (((vv ww ii * realPoly (lapP aa) ww : ℝ) : ℂ)
            - Complex.I * ((vv ww ii * realPoly (lapP bb) ww : ℝ) : ℂ)) ∂sphereMeasure := by
        apply integral_congr_ae
        filter_upwards [hw] with ww h
        rw [h]
        simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      have i1 : Integrable (fun ww : S2 => ((vv ww ii * realPoly (lapP aa) ww : ℝ) : ℂ))
        sphereMeasure := (hlapi ii aa).ofReal
      have i2 : Integrable (fun ww : S2 =>
          Complex.I * ((vv ww ii * realPoly (lapP bb) ww : ℝ) : ℂ)) sphereMeasure :=
        ((hlapi ii bb).ofReal (𝕜 := ℂ)).const_mul Complex.I
      rw [e1, integral_sub i1 i2, integral_const_mul, integral_complex_ofReal,
        integral_complex_ofReal, hlap, hlap]
      simp)
    refine ⟨cc.re, ?_⟩
    filter_upwards [hw, hc] with ww e1 e2
    rw [e1] at e2
    rw [← e2, Complex.ofReal_re]
  choose cc hc using hconst
  have hY := h3 (MvPolynomial.C (cc 0) * MvPolynomial.X 0 + MvPolynomial.C (cc 1) * MvPolynomial.X 1
    + MvPolynomial.C (cc 2) * MvPolynomial.X 2)
  have hsq : ∫ ww : S2, (cc 0 * (ww : E3) 0 + cc 1 * (ww : E3) 1 + cc 2 * (ww : E3) 2) ^ 2
      ∂sphereMeasure = 0 := by
    rw [← hY]
    apply integral_congr_ae
    filter_upwards [hc 0, hc 1, hc 2] with ww e0 e1 e2
    rw [inner_polyField, e0, e1, e2]
    simp only [radP, realPoly_add, realPoly_mul, realPoly_X, realPoly_C]
    ring
  have hco : ∀ jj : Fin 3, Continuous fun ww : S2 => (ww : E3) jj := fun jj =>
    (EuclideanSpace.proj jj : E3 →L[ℝ] ℝ).continuous.comp continuous_subtypeVal
  have hz := eq_zero_of_integral_zero
    ((((continuous_const.mul (hco 0)).add (continuous_const.mul (hco 1))).add
      (continuous_const.mul (hco 2))).pow 2) (fun _ => sq_nonneg _) hsq
  have hb : ∀ jj : Fin 3, basisVec jj ∈ Metric.sphere (0 : E3) 1 := fun jj => by
    rw [mem_sphere_zero_iff_norm]; simp [basisVec]
  have z0 := hz ⟨basisVec 0, hb 0⟩
  have z1 := hz ⟨basisVec 1, hb 1⟩
  have z2 := hz ⟨basisVec 2, hb 2⟩
  simp [basisVec] at z0 z1 z2
  filter_upwards [hc 0, hc 1, hc 2] with ww e0 e1 e2
  apply ext_E3
  · rw [e0, z0]; rfl
  · rw [e1, z1]; rfl
  · rw [e2, z2]; rfl

private lemma mem_span_orthogonal {HH : Type*} [NormedAddCommGroup HH] [InnerProductSpace ℝ HH]
    {SS : Set HH} {xx : HH} (hx : ∀ ss ∈ SS, ⟪ss, xx⟫ = 0) : xx ∈ (Submodule.span ℝ SS)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro uu hu
  induction hu using Submodule.span_induction with
  | mem yy hy => exact hx yy hy
  | zero => exact inner_zero_left _
  | add aa bb _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul rr aa _ ha => rw [real_inner_smul_left, ha, mul_zero]

private lemma integral_rot_grad (YY ZZ : MvPolynomial (Fin 3) ℝ) :
    ∫ ww : S2, ⟪polyField (rotP YY) ww, polyField (gradP ZZ) ww⟫ ∂sphereMeasure = 0 := by
  have h := integral_sphere_toroidal_gradient YY (contDiff_realPoly ZZ 1) one_pos
  simp only [one_smul, toroidal] at h
  simp only [polyField_rotP, polyField_gradP, inner_neg_left, integral_neg, h, neg_zero]

/-- A tangential field without surface divergence is orthogonal to a field without surface curl. -/
private lemma sphere_orth {tt pp : S2 → E3} (ht : MemLp tt 2 sphereMeasure)
    (hp : MemLp pp 2 sphereMeasure)
    (h1 : ∀ YY, ∫ ww : S2, ⟪tt ww, polyField (gradP YY) ww⟫ ∂sphereMeasure = 0)
    (h3 : ∀ YY, ∫ ww : S2, ⟪tt ww, polyField (radP YY) ww⟫ ∂sphereMeasure = 0)
    (h2 : ∀ YY, ∫ ww : S2, ⟪pp ww, polyField (rotP YY) ww⟫ ∂sphereMeasure = 0) :
    ∫ ww, ⟪pp ww, tt ww⟫ ∂sphereMeasure = 0 := by
  set WW : Submodule ℝ (Lp E3 2 sphereMeasure) :=
    Submodule.span ℝ (range fun YY => (memLp_polyField (rotP YY)).toLp _) with hWW
  have hpW : hp.toLp pp ∈ WWᗮ := by
    apply mem_span_orthogonal
    rintro _ ⟨YY, rfl⟩
    rw [real_inner_comm, inner_toLp, h2]
  have hgW : ∀ ZZ, (memLp_polyField (gradP ZZ)).toLp _ ∈ WWᗮ := by
    intro ZZ
    apply mem_span_orthogonal
    rintro _ ⟨YY, rfl⟩
    rw [inner_toLp, integral_rot_grad]
  have hrW : ∀ ZZ, (memLp_polyField (radP ZZ)).toLp _ ∈ WWᗮ := by
    intro ZZ
    apply mem_span_orthogonal
    rintro _ ⟨YY, rfl⟩
    rw [inner_toLp]
    refine integral_eq_zero_of_ae (ae_of_all _ fun ww => ?_)
    change ⟪polyField (rotP YY) ww, polyField (radP ZZ) ww⟫ = 0
    rw [inner_polyField]
    simp [polyField, rotP, radP, realPoly_sub, realPoly_mul, realPoly_X]
    ring
  set vL := WWᗮ.starProjection (ht.toLp tt) with hvL
  have hvm : vL ∈ WWᗮ := Submodule.starProjection_apply_mem _ _
  have hsub : ht.toLp tt - vL ∈ WWᗮᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hvv : (Lp.memLp vL).toLp vL = vL := Lp.toLp_coeFn vL (Lp.memLp vL)
  have hcond : ∀ qq, (memLp_polyField qq).toLp _ ∈ WWᗮ →
      (∫ ww : S2, ⟪tt ww, polyField qq ww⟫ ∂sphereMeasure = 0) →
      ∫ ww : S2, ⟪vL ww, polyField qq ww⟫ ∂sphereMeasure = 0 := by
    intro qq hq h0
    rw [← inner_toLp ht (memLp_polyField qq)] at h0
    rw [← inner_toLp (Lp.memLp vL) (memLp_polyField qq), hvv]
    have h4 := (Submodule.mem_orthogonal _ _).1 hsub _ hq
    rw [inner_sub_right, real_inner_comm, h0, real_inner_comm] at h4
    linarith
  have hv0 := sphere_zero (Lp.memLp vL) (fun YY => hcond _ (hgW YY) (h1 YY))
    (fun YY => by
      rw [← inner_toLp (Lp.memLp vL) (memLp_polyField (rotP YY)), hvv, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 hvm _ (Submodule.subset_span ⟨YY, rfl⟩))
    (fun YY => hcond _ (hrW YY) (h3 YY))
  have hvz : vL = 0 := by
    apply Lp.ext
    filter_upwards [hv0, Lp.coeFn_zero E3 2 sphereMeasure] with ww e1 e2
    rw [e1, e2]; rfl
  rw [hvz, sub_zero] at hsub
  rw [← inner_toLp hp ht]
  exact (Submodule.mem_orthogonal _ _).1 hsub _ hpW

/-! ### Slices of a shell -/

private lemma isOpen_shell' (ri ro : ℝ) : IsOpen (shell ri ro) := by
  have h1 : IsOpen {xx : E3 | ‖xx‖ < ro} := isOpen_lt continuous_norm continuous_const
  have h2 : IsOpen {xx : E3 | ri < ‖xx‖ ∨ ri = 0} :=
    (isOpen_lt continuous_const continuous_norm).union isOpen_const
  exact h1.inter h2

private lemma shell_subset_closedBall (ri ro : ℝ) : shell ri ro ⊆ Metric.closedBall (0 : E3) ro :=
  fun _ hx => mem_closedBall_zero_iff.mpr hx.1.le

private lemma norm_smul_sphere {rr : ℝ} (hr : 0 < rr) (ww : S2) : ‖rr • (ww : E3)‖ = rr := by
  rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere ww, mul_one]

private lemma smul_mem_shell {ri ro rr : ℝ} (hi : 0 ≤ ri) (hr : rr ∈ Ioo ri ro) (ww : S2) :
    rr • (ww : E3) ∈ shell ri ro := by
  have hn := norm_smul_sphere (hi.trans_lt hr.1) ww
  exact ⟨by rw [hn]; exact hr.2, Or.inl (by rw [hn]; exact hr.1)⟩

private lemma polar_map :
    MeasurePreserving (fun pp : Ioi (0 : ℝ) × S2 => (pp.1 : ℝ) • (pp.2 : E3))
      ((Measure.volumeIoiPow 2).prod sphereMeasure) volume ∧
    MeasurableEmbedding (fun pp : Ioi (0 : ℝ) × S2 => (pp.1 : ℝ) • (pp.2 : E3)) := by
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by
    rw [finrank_euclideanSpace_fin]
  have hmp_sphere : MeasurePreserving (homeomorphUnitSphereProd E3)
      ((volume : Measure E3).comap Subtype.val)
      (sphereMeasure.prod (Measure.volumeIoiPow 2)) := by
    simpa only [hdim] using (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hmp_inv : MeasurePreserving (homeomorphUnitSphereProd E3).symm
      (sphereMeasure.prod (Measure.volumeIoiPow 2))
      ((volume : Measure E3).comap Subtype.val) :=
    MeasurePreserving.symm (homeomorphUnitSphereProd E3).toMeasurableEquiv hmp_sphere
  have hcompl_meas : MeasurableSet ({(0 : E3)}ᶜ : Set E3) :=
    (measurableSet_singleton (0 : E3)).compl
  have hmp_coe : MeasurePreserving (Subtype.val : ({(0 : E3)}ᶜ : Set E3) → E3)
      ((volume : Measure E3).comap Subtype.val) volume := by
    refine ⟨measurable_subtype_coe, ?_⟩
    ext t ht
    rw [Measure.map_apply measurable_subtype_coe ht,
      (MeasurableEmbedding.subtype_coe hcompl_meas).comap_apply]
    have himg : (Subtype.val : ({(0 : E3)}ᶜ : Set E3) → E3) ''
        ((Subtype.val : ({(0 : E3)}ᶜ : Set E3) → E3) ⁻¹' t) = t \ {(0 : E3)} := by
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
      · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
    rw [himg, measure_sdiff_null (measure_singleton (0 : E3))]
  have hmp_polar : MeasurePreserving
      (fun p : S2 × Ioi (0 : ℝ) => (p.2 : ℝ) • (p.1 : E3))
      (sphereMeasure.prod (Measure.volumeIoiPow 2)) volume :=
    hmp_coe.comp hmp_inv
  have hemb_polar : MeasurableEmbedding (fun p : S2 × Ioi (0 : ℝ) => (p.2 : ℝ) • (p.1 : E3)) :=
    (MeasurableEmbedding.subtype_coe hcompl_meas).comp
      (homeomorphUnitSphereProd E3).toMeasurableEquiv.symm.measurableEmbedding
  exact ⟨hmp_polar.comp (Measure.measurePreserving_swap (μ := Measure.volumeIoiPow 2)
      (ν := sphereMeasure)),
    hemb_polar.comp (MeasurableEquiv.prodComm (α := Ioi (0 : ℝ)) (β := S2)).measurableEmbedding⟩

private lemma ae_radius {PP : ℝ → Prop}
    (hP : ∀ᵐ rr : Ioi (0 : ℝ) ∂(Measure.volumeIoiPow 2), PP rr) : ∀ᵐ rr : ℝ, 0 < rr → PP rr := by
  have hm : Measurable fun rr : Ioi (0 : ℝ) => ENNReal.ofReal ((rr : ℝ) ^ 2) :=
    ENNReal.measurable_ofReal.comp (continuous_subtypeVal.pow 2).measurable
  rw [Measure.volumeIoiPow, ae_withDensity_iff hm] at hP
  have h1 : ∀ᵐ rr : Ioi (0 : ℝ) ∂((volume : Measure ℝ).comap Subtype.val), PP rr := by
    filter_upwards [hP] with rr hr
    exact hr (ne_of_gt (ENNReal.ofReal_pos.2 (pow_pos rr.2 2)))
  have h2 := (ae_restrict_iff_subtype (μ := (volume : Measure ℝ)) measurableSet_Ioi (p := PP)).2 h1
  exact (ae_restrict_iff' measurableSet_Ioi).1 h2

private lemma ae_slices {PP : E3 → Prop} (hP : ∀ᵐ xx, PP xx) :
    ∀ᵐ rr : ℝ, 0 < rr → ∀ᵐ ww : S2 ∂sphereMeasure, PP (rr • (ww : E3)) :=
  ae_radius (PP := fun rr => ∀ᵐ ww : S2 ∂sphereMeasure, PP (rr • (ww : E3)))
    (Measure.ae_ae_of_ae_prod (polar_map.1.quasiMeasurePreserving.ae hP))

private lemma integrable_slices {FF : Type*} [NormedAddCommGroup FF] [NormedSpace ℝ FF]
    {ri ro : ℝ} (hi : 0 ≤ ri) {ff : E3 → FF} (hf : IntegrableOn ff (shell ri ro)) :
    ∀ᵐ rr : ℝ, rr ∈ Ioo ri ro → Integrable (fun ww : S2 => ff (rr • (ww : E3))) sphereMeasure := by
  have hind : Integrable ((shell ri ro).indicator ff) volume :=
    (integrable_indicator_iff (isOpen_shell' ri ro).measurableSet).2 hf
  have hG := (polar_map.1.integrable_comp_emb polar_map.2).2 hind
  have h1 := ae_radius (PP := fun rr => Integrable
    (fun ww : S2 => (shell ri ro).indicator ff (rr • (ww : E3))) sphereMeasure) hG.prod_right_ae
  filter_upwards [h1] with rr hr hrr
  refine (hr (hi.trans_lt hrr.1)).congr (ae_of_all _ fun ww => ?_)
  exact indicator_of_mem (smul_mem_shell hi hrr ww) ff

private lemma integrableOn_radial {ri ro : ℝ} (hi : 0 ≤ ri) {ff : E3 → ℝ}
    (hf : IntegrableOn ff (shell ri ro)) :
    IntegrableOn (fun rr : ℝ => rr ^ 2 * ∫ ww : S2, ff (rr • (ww : E3)) ∂sphereMeasure)
      (Ioo ri ro) := by
  have hind : Integrable ((shell ri ro).indicator ff) volume :=
    (integrable_indicator_iff (isOpen_shell' ri ro).measurableSet).2 hf
  have hG := (polar_map.1.integrable_comp_emb polar_map.2).2 hind
  have h1 := hG.integral_prod_left
  have hm : Measurable fun rr : Ioi (0 : ℝ) => ENNReal.ofReal ((rr : ℝ) ^ 2) :=
    ENNReal.measurable_ofReal.comp (continuous_subtypeVal.pow 2).measurable
  rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul' hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
  have h2 : IntegrableOn (fun rr : ℝ => rr ^ 2 *
      ∫ ww : S2, (shell ri ro).indicator ff (rr • (ww : E3)) ∂sphereMeasure) (Ioi 0) := by
    rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
    refine h1.congr (ae_of_all _ fun rr => ?_)
    simp only [Function.comp_apply, smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg (rr : ℝ))]
  refine (h2.mono_set fun rr (hr : rr ∈ Ioo ri ro) => hi.trans_lt hr.1).congr_fun (fun rr hr => ?_) measurableSet_Ioo
  change rr ^ 2 * _ = rr ^ 2 * _
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ww => ?_)
  exact indicator_of_mem (smul_mem_shell hi hr ww) ff

/-- A function whose integrals against all radial weights vanish has vanishing sphere means. -/
private lemma slice_zero {ri ro : ℝ} (hi : 0 ≤ ri) (hio : ri < ro) {gg : E3 → ℝ}
    (hg : IntegrableOn gg (shell ri ro))
    (h0 : ∀ th : ℝ → ℝ, ContDiff ℝ ∞ th → HasCompactSupport th → tsupport th ⊆ Ioo ri ro →
      ∫ xx in shell ri ro, th ‖xx‖ * gg xx = 0) :
    ∀ᵐ rr : ℝ, rr ∈ Ioo ri ro → ∫ ww : S2, gg (rr • (ww : E3)) ∂sphereMeasure = 0 := by
  have h1 := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (integrableOn_radial hi hg).locallyIntegrableOn (fun th hth hc hs => by
      have hzero : ∀ rr, rr ∉ Ioo ri ro → th rr = 0 := fun rr hr =>
        image_eq_zero_of_notMem_tsupport fun h => hr (hs h)
      have hcn : Continuous fun xx : E3 => th ‖xx‖ := hth.continuous.comp continuous_norm
      obtain ⟨CC, hC⟩ := hc.exists_bound_of_continuous hth.continuous
      have hint : IntegrableOn (fun xx => th ‖xx‖ * gg xx) (shell ri ro) :=
        Integrable.bdd_mul hg hcn.aestronglyMeasurable (ae_of_all _ fun xx => hC ‖xx‖)
      have h2 := h0 th hth hc hs
      rw [integral_shell hi hio hint, intervalIntegral.integral_of_le hio.le,
        ← integral_Ioc_eq_integral_Ioo.symm] at h2
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo ri ro)
        (fun rr hr => by rw [hzero rr hr, zero_smul]), ← h2]
      refine setIntegral_congr_fun measurableSet_Ioo fun rr hr => ?_
      have hr0 : 0 < rr := hi.trans_lt hr.1
      simp only [norm_smul_sphere hr0, integral_const_mul, smul_eq_mul]
      ring)
  filter_upwards [h1] with rr hr hrr
  have h3 := hr hrr
  have hr0 : 0 < rr := hi.trans_lt hrr.1
  exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero 2 hr0.ne')

/-! ### Test functions with a radial weight -/

private lemma hasFDerivAt_norm_sq (xx : E3) :
    HasFDerivAt (fun yy : E3 => ‖yy‖ ^ 2) (InnerProductSpace.toDual ℝ E3 ((2 : ℝ) • xx)) xx := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) xx).norm_sq
  refine HasFDerivAt.congr_fderiv h ?_
  ext vv
  simp [real_inner_smul_left]

private lemma gradient_radial_mul {th : ℝ → ℝ} (hth : ContDiff ℝ ∞ th) {ri ro : ℝ} (hi : 0 ≤ ri)
    (hs : tsupport th ⊆ Ioo ri ro) {WW : E3 → ℝ} (hW : ContDiff ℝ 1 WW) :
    ContDiff ℝ 1 (fun xx : E3 => th ‖xx‖ * WW xx) ∧
      ∀ xx : E3, ∃ cc : ℝ, ∇ (fun yy : E3 => th ‖yy‖ * WW yy) xx = th ‖xx‖ • ∇ WW xx + cc • xx := by
  have h0 : ∀ᶠ xx : E3 in 𝓝 0, th ‖xx‖ = 0 := by
    have h1 : (0 : ℝ) ∉ tsupport th := fun h => absurd (hs h).1 (not_lt.2 hi)
    have h2 : ∀ᶠ rr in 𝓝 (0 : ℝ), th rr = 0 := notMem_tsupport_iff_eventuallyEq.1 h1
    have h3 : Tendsto (fun xx : E3 => ‖xx‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm (E := E3)).tendsto 0
    exact h3.eventually h2
  have hcd : ContDiff ℝ 1 (fun xx : E3 => th ‖xx‖) := by
    rw [contDiff_iff_contDiffAt]
    intro xx
    by_cases hx : xx = 0
    · subst hx
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0
    · exact ((hth.of_le (by exact_mod_cast le_top)).contDiffAt).comp xx (contDiffAt_norm ℝ hx)
  have hrad : ∀ xx : E3, ∃ cc : ℝ,
      HasFDerivAt (fun yy : E3 => th ‖yy‖) (InnerProductSpace.toDual ℝ E3 (cc • xx)) xx := by
    intro xx
    by_cases hx : xx = 0
    · subst hx
      refine ⟨0, ?_⟩
      rw [zero_smul, map_zero]
      exact (hasFDerivAt_const (0 : ℝ) (0 : E3)).congr_of_eventuallyEq h0
    · have hsq_ne : ‖xx‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
      have h1 := (Real.hasDerivAt_sqrt hsq_ne).comp_hasFDerivAt xx (hasFDerivAt_norm_sq xx)
      have hfun : (Real.sqrt ∘ fun yy : E3 => ‖yy‖ ^ 2) = (norm : E3 → ℝ) := by
        funext yy
        exact Real.sqrt_sq (norm_nonneg yy)
      rw [hfun] at h1
      have h2 := ((hth.differentiable (by simp) ‖xx‖).hasDerivAt).comp_hasFDerivAt xx h1
      refine ⟨deriv th ‖xx‖ * (1 / (2 * Real.sqrt (‖xx‖ ^ 2))) * 2, ?_⟩
      refine HasFDerivAt.congr_fderiv h2 ?_
      ext vv
      simp [real_inner_smul_left]
      ring
  refine ⟨hcd.mul hW, fun xx => ?_⟩
  obtain ⟨cc, hc⟩ := hrad xx
  refine ⟨WW xx * cc, ?_⟩
  have h2 := hasGradientAt_iff_hasFDerivAt.1 (hW.differentiable one_ne_zero xx).hasGradientAt
  have h3 := hc.fun_mul h2
  refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  refine HasFDerivAt.congr_fderiv h3 ?_
  ext vv
  simp [real_inner_smul_left, inner_add_left]
  ring

/-- Weak conditions with radially weighted test functions, on the slices. -/
private lemma slice_gradient {ri ro : ℝ} (hi : 0 ≤ ri) (hio : ri < ro) {UU : E3 → E3}
    (hU : IntegrableOn UU (shell ri ro)) (LL : E3 → E3 →L[ℝ] E3) (hL : Continuous LL)
    (hx : ∀ᵐ xx, ⟪UU xx, LL xx xx⟫ = 0)
    (h0 : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph →
      ∫ xx, ⟪UU xx, LL xx (∇ ph xx)⟫ = 0)
    {WW : E3 → ℝ} (hW : ContDiff ℝ 1 WW) :
    ∀ᵐ rr : ℝ, rr ∈ Ioo ri ro →
      ∫ ww : S2, ⟪UU (rr • (ww : E3)), LL (rr • (ww : E3)) (∇ WW (rr • (ww : E3)))⟫ ∂sphereMeasure
        = 0 := by
  have hc : Continuous fun xx => LL xx (∇ WW xx) := hL.clm_apply (continuous_gradient hW)
  obtain ⟨CC, hC⟩ := (isCompact_closedBall (0 : E3) ro).exists_bound_of_continuousOn hc.continuousOn
  have hint : IntegrableOn (fun xx => ⟪UU xx, LL xx (∇ WW xx)⟫) (shell ri ro) := by
    refine (hU.norm.const_mul CC).mono' (hU.aestronglyMeasurable.inner hc.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (isOpen_shell' ri ro).measurableSet] with xx hxx
    calc ‖⟪UU xx, LL xx (∇ WW xx)⟫‖ ≤ ‖UU xx‖ * ‖LL xx (∇ WW xx)‖ := norm_inner_le_norm _ _
      _ ≤ ‖UU xx‖ * CC := mul_le_mul_of_nonneg_left
          (hC xx (shell_subset_closedBall ri ro hxx)) (norm_nonneg _)
      _ = CC * ‖UU xx‖ := mul_comm _ _
  refine slice_zero hi hio hint fun th hth hcs hs => ?_
  obtain ⟨h1, h2⟩ := gradient_radial_mul hth hi hs hW
  have hzero : ∀ rr, rr ∉ Ioo ri ro → th rr = 0 := fun rr hr =>
    image_eq_zero_of_notMem_tsupport fun h => hr (hs h)
  have hsupp : HasCompactSupport fun xx : E3 => th ‖xx‖ * WW xx := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) ro) fun xx hxx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hxx
    rw [hzero ‖xx‖ (fun h => absurd h.2 (not_lt.2 hxx.le)), zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, ← h0 _ h1 hsupp]
  · apply integral_congr_ae
    filter_upwards [hx] with xx hxx
    obtain ⟨cc, hcc⟩ := h2 xx
    rw [hcc, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hxx, mul_zero, add_zero]
  · intro xx hxx
    rw [hzero ‖xx‖ (fun h => hxx ⟨h.2, Or.inl h.1⟩), zero_mul]

/-! ### From monomials on the sphere of radius `r` to polynomials on the unit sphere -/

private lemma realPoly_monomial_smul (se : Fin 3 →₀ ℕ) (rr : ℝ) (xx : E3) :
    realPoly (MvPolynomial.monomial se 1) (rr • xx)
      = rr ^ (se 0 + se 1 + se 2) * realPoly (MvPolynomial.monomial se 1) xx := by
  simp only [realPoly, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma gradient_monomial_smul (se : Fin 3 →₀ ℕ) (rr : ℝ) (xx : E3) :
    rr • ∇ (realPoly (MvPolynomial.monomial se 1)) (rr • xx)
      = rr ^ (se 0 + se 1 + se 2) • ∇ (realPoly (MvPolynomial.monomial se 1)) xx := by
  set mm : MvPolynomial (Fin 3) ℝ := MvPolynomial.monomial se 1 with hmm
  have h1 := (hasFDerivAt_realPoly mm (rr • xx)).comp xx
    ((rr • ContinuousLinearMap.id ℝ E3).hasFDerivAt)
  have h2 := (hasFDerivAt_realPoly mm xx).const_mul (rr ^ (se 0 + se 1 + se 2))
  have h3 : (realPoly mm ∘ fun yy : E3 => (rr • ContinuousLinearMap.id ℝ E3) yy)
      = fun yy => rr ^ (se 0 + se 1 + se 2) * realPoly mm yy := by
    funext yy
    exact realPoly_monomial_smul se rr yy
  have h4 := (h3 ▸ h1 : HasFDerivAt _ _ xx).unique h2
  have h5 : ∀ jj : Fin 3, rr * realPoly (MvPolynomial.pderiv jj mm) (rr • xx)
      = rr ^ (se 0 + se 1 + se 2) * realPoly (MvPolynomial.pderiv jj mm) xx := by
    intro jj
    have h6 := congrArg (fun LL : E3 →L[ℝ] ℝ => LL (basisVec jj)) h4
    fin_cases jj <;> simp [Fin.sum_univ_three, basisVec] at h6 <;> simp <;> linarith
  ext jj
  simp only [PiLp.smul_apply, gradient_realPoly_apply, smul_eq_mul]
  exact h5 jj

private lemma all_of_monomial {uu : S2 → E3} (hu : MemLp uu 2 sphereMeasure)
    (Ph : MvPolynomial (Fin 3) ℝ → Fin 3 → MvPolynomial (Fin 3) ℝ)
    (hadd : ∀ pp qq xx, polyField (Ph (pp + qq)) xx = polyField (Ph pp) xx + polyField (Ph qq) xx)
    (hsmul : ∀ aa pp xx, polyField (Ph (MvPolynomial.C aa * pp)) xx = aa • polyField (Ph pp) xx)
    (hm : ∀ se : Fin 3 →₀ ℕ, ∫ ww : S2,
      ⟪uu ww, polyField (Ph (MvPolynomial.monomial se 1)) ww⟫ ∂sphereMeasure = 0)
    (YY : MvPolynomial (Fin 3) ℝ) :
    ∫ ww : S2, ⟪uu ww, polyField (Ph YY) ww⟫ ∂sphereMeasure = 0 := by
  induction YY using MvPolynomial.induction_on' with
  | monomial se aa =>
    have h1 : (MvPolynomial.monomial se aa : MvPolynomial (Fin 3) ℝ)
        = MvPolynomial.C aa * MvPolynomial.monomial se 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [h1]
    simp only [hsmul, real_inner_smul_right, integral_const_mul, hm, mul_zero]
  | add pp qq hp hq =>
    simp only [hadd, inner_add_right]
    rw [integral_add (integrable_inner_sphere hu (memLp_polyField _))
      (integrable_inner_sphere hu (memLp_polyField _)), hp, hq, add_zero]

private lemma cross_smul_smul (rr : ℝ) (aa bb : E3) : cross aa (rr • bb) = cross (rr • aa) bb := by
  apply ext_E3 <;> simp [cross] <;> ring

private lemma cross_smul_left (rr : ℝ) (aa bb : E3) : cross (rr • aa) bb = rr • cross aa bb := by
  apply ext_E3 <;> simp [cross] <;> ring

private lemma rot_all {uu : S2 → E3} (hu : MemLp uu 2 sphereMeasure) {rr : ℝ} (hr : 0 < rr)
    (hm : ∀ se : Fin 3 →₀ ℕ, ∫ ww : S2,
      ⟪uu ww, cross (∇ (realPoly (MvPolynomial.monomial se 1)) (rr • (ww : E3))) (rr • (ww : E3))⟫
        ∂sphereMeasure = 0)
    (YY : MvPolynomial (Fin 3) ℝ) :
    ∫ ww : S2, ⟪uu ww, polyField (rotP YY) ww⟫ ∂sphereMeasure = 0 := by
  refine all_of_monomial hu rotP (fun pp qq xx => ?_) (fun aa pp xx => ?_) (fun se => ?_) YY
  · apply ext_E3 <;> simp [polyField, rotP, realPoly_add, realPoly_sub, realPoly_mul] <;> ring
  · apply ext_E3 <;> simp [polyField, rotP, realPoly_mul, realPoly_C, realPoly_sub, pderiv_mul',
      realPoly_add, realPoly_zero] <;> ring
  · have h1 : rr ^ (se 0 + se 1 + se 2) * ∫ ww : S2,
        ⟪uu ww, polyField (rotP (MvPolynomial.monomial se 1)) ww⟫ ∂sphereMeasure = 0 := by
      rw [← integral_const_mul]
      simp_rw [polyField_rotP, ← real_inner_smul_right, smul_neg, ← cross_smul_left,
        ← gradient_monomial_smul, ← cross_smul_smul, inner_neg_right]
      rw [integral_neg, hm, neg_zero]
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hr.ne')

/-! ### Square-integrable fields on slices -/

private lemma integrable_inner_two {XX : Type*} [MeasurableSpace XX] {mm : Measure XX}
    {uu vv : XX → E3} (hu : MemLp uu 2 mm) (hv : MemLp vv 2 mm) :
    Integrable (fun xx => ⟪uu xx, vv xx⟫) mm := by
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hu.toLp uu) (hv.toLp vv)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with ww h1 h2
  rw [h1, h2]

private lemma isFinite_shell (ri ro : ℝ) : IsFiniteMeasure ((volume : Measure E3).restrict (shell ri ro)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (shell_subset_closedBall ri ro)).trans_lt
      (isCompact_closedBall (0 : E3) ro).measure_lt_top⟩

private lemma memLp_slices {ri ro : ℝ} (hi : 0 ≤ ri) {UU : E3 → E3}
    (hU : MemLp UU 2 (volume.restrict (shell ri ro))) :
    ∀ᵐ rr : ℝ, rr ∈ Ioo ri ro → MemLp (fun ww : S2 => UU (rr • (ww : E3))) 2 sphereMeasure := by
  have := isFinite_shell ri ro
  have h1 : IntegrableOn UU (shell ri ro) := hU.integrable one_le_two
  have h2 : IntegrableOn (fun xx => ‖UU xx‖ ^ 2) (shell ri ro) :=
    (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).1 hU
  filter_upwards [integrable_slices hi h1, integrable_slices hi h2] with rr e1 e2 hr
  exact (memLp_two_iff_integrable_sq_norm (e1 hr).aestronglyMeasurable).2 (e2 hr)

private def crossR : E3 →ₗ[ℝ] E3 →ₗ[ℝ] E3 :=
  LinearMap.mk₂ ℝ (fun xx vv => cross vv xx)
    (fun _ _ _ => by apply ext_E3 <;> simp [cross] <;> ring)
    (fun _ _ _ => by apply ext_E3 <;> simp [cross] <;> ring)
    (fun _ _ _ => by apply ext_E3 <;> simp [cross] <;> ring)
    (fun _ _ _ => by apply ext_E3 <;> simp [cross] <;> ring)

private lemma exists_crossL : ∃ LL : E3 → E3 →L[ℝ] E3, Continuous LL ∧
    ∀ xx vv, LL xx vv = cross vv xx := by
  let LM : E3 →ₗ[ℝ] (E3 →L[ℝ] E3) :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E3) (F' := E3)).toLinearMap ∘ₗ crossR
  exact ⟨LM, LM.continuous_of_finiteDimensional, fun xx vv => rfl⟩

private lemma cross_self (aa : E3) : cross aa aa = 0 := by
  apply ext_E3 <;> simp [cross] <;> ring

private lemma memLp_gradient {ph : E3 → ℝ} (h1 : ContDiff ℝ 1 ph) (hc : HasCompactSupport ph) :
    MemLp (∇ ph) 2 (volume : Measure E3) := by
  have h2 : HasCompactSupport (∇ ph) :=
    (hc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E3).symm) (map_zero _)
  exact (continuous_gradient h1).memLp_of_hasCompactSupport h2

/-! ### Means over spheres as functions of the radius -/

private lemma integrable_sphere_cont {ff : S2 → ℝ} (hf : Continuous ff) :
    Integrable ff sphereMeasure := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace ff)

private lemma continuous_sphere_mean {ff : ℝ × S2 → ℝ} (hf : Continuous ff) :
    Continuous fun rr : ℝ => ∫ om : S2, ff (rr, om) ∂sphereMeasure := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  have h := continuous_parametric_integral_of_continuous (μ := sphereMeasure)
    (f := fun (rr : ℝ) (om : S2) => ff (rr, om)) hf (s := univ) isCompact_univ
  simpa only [Measure.restrict_univ] using h

private lemma continuous_polar : Continuous fun pp : ℝ × S2 => pp.1 • (pp.2 : E3) :=
  continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)

private lemma continuous_dirder {FF : E3 → ℝ} (hF : ContDiff ℝ 1 FF) :
    Continuous fun pp : ℝ × S2 => ⟪∇ FF (pp.1 • (pp.2 : E3)), (pp.2 : E3)⟫ :=
  ((continuous_gradient hF).comp continuous_polar).inner (continuous_subtypeVal.comp continuous_snd)

private lemma hasDerivAt_ray {FF : E3 → ℝ} (hF : ContDiff ℝ 1 FF) (om : S2) (rr : ℝ) :
    HasDerivAt (fun ss : ℝ => FF (ss • (om : E3))) ⟪∇ FF (rr • (om : E3)), (om : E3)⟫ rr := by
  have h1 := (hF.differentiable one_ne_zero (rr • (om : E3)))
  have h2 : HasDerivAt (fun ss : ℝ => ss • (om : E3)) ((1 : ℝ) • (om : E3)) rr :=
    (hasDerivAt_id rr).smul_const (om : E3)
  have h3 := h1.hasFDerivAt.comp_hasDerivAt rr h2
  rw [one_smul, fderiv_eq_inner_gradient h1, real_inner_comm] at h3
  exact h3

private lemma hasDerivAt_sphere_mean {FF : E3 → ℝ} (hF : ContDiff ℝ 1 FF) (rr : ℝ) :
    HasDerivAt (fun ss : ℝ => ∫ om : S2, FF (ss • (om : E3)) ∂sphereMeasure)
      (∫ om : S2, ⟪∇ FF (rr • (om : E3)), (om : E3)⟫ ∂sphereMeasure) rr := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  obtain ⟨CC, hC⟩ := ((isCompact_Icc (a := rr - 1) (b := rr + 1)).prod
    (isCompact_univ (X := S2))).exists_bound_of_continuousOn (continuous_dirder hF).continuousOn
  have hs : ∀ ss : ℝ, Continuous fun om : S2 => FF (ss • (om : E3)) := fun ss =>
    hF.continuous.comp (continuous_subtypeVal.const_smul ss)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := sphereMeasure)
    (F := fun ss om => FF (ss • (om : E3)))
    (F' := fun ss om => ⟪∇ FF (ss • (om : E3)), (om : E3)⟫) (bound := fun _ => CC)
    (s := Icc (rr - 1) (rr + 1)) (Icc_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun ss => (hs ss).aestronglyMeasurable
  · exact integrable_sphere_cont (hs rr)
  · exact ((continuous_dirder hF).comp (Continuous.prodMk_right rr)).aestronglyMeasurable
  · exact ae_of_all _ fun om ss hss => hC (ss, om) ⟨hss, mem_univ _⟩
  · exact integrable_const _
  · exact ae_of_all _ fun om ss _ => hasDerivAt_ray hF om ss

/-- `gradient` of a product. -/
private lemma gradient_mul' {FF GG : E3 → ℝ} (hF : ContDiff ℝ 1 FF) (hG : ContDiff ℝ 1 GG) (xx : E3) :
    ∇ (fun yy => FF yy * GG yy) xx = FF xx • ∇ GG xx + GG xx • ∇ FF xx := by
  have h1 := hasGradientAt_iff_hasFDerivAt.1 (hF.differentiable one_ne_zero xx).hasGradientAt
  have h2 := hasGradientAt_iff_hasFDerivAt.1 (hG.differentiable one_ne_zero xx).hasGradientAt
  refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  refine HasFDerivAt.congr_fderiv (h1.fun_mul h2) ?_
  ext vv
  simp

/-! ### Radial integrals over the whole space -/

private lemma integrableOn_polar {ff : E3 → ℝ} (hf : Integrable ff volume) :
    IntegrableOn (fun rr : ℝ => rr ^ 2 * ∫ ww : S2, ff (rr • (ww : E3)) ∂sphereMeasure) (Ioi 0) := by
  have hG := (polar_map.1.integrable_comp_emb polar_map.2).2 hf
  have h1 := hG.integral_prod_left
  have hm : Measurable fun rr : Ioi (0 : ℝ) => ENNReal.ofReal ((rr : ℝ) ^ 2) :=
    ENNReal.measurable_ofReal.comp (continuous_subtypeVal.pow 2).measurable
  rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul' hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  refine h1.congr (ae_of_all _ fun rr => ?_)
  simp only [Function.comp_apply, smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg (rr : ℝ))]

private lemma integral_polar {ff : E3 → ℝ} (hf : Integrable ff volume) :
    ∫ xx, ff xx = ∫ rr in Ioi (0 : ℝ), rr ^ 2 * ∫ ww : S2, ff (rr • (ww : E3)) ∂sphereMeasure := by
  have hG := (polar_map.1.integrable_comp_emb polar_map.2).2 hf
  have hm : Measurable fun rr : Ioi (0 : ℝ) => ENNReal.ofReal ((rr : ℝ) ^ 2) :=
    ENNReal.measurable_ofReal.comp (continuous_subtypeVal.pow 2).measurable
  have hP := integral_prod _ hG
  simp only [Function.comp_apply] at hP
  rw [← polar_map.1.integral_comp polar_map.2, hP, Measure.volumeIoiPow,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_subtype_comap measurableSet_Ioi
      (fun rr : ℝ => rr ^ 2 * ∫ ww : S2, ff (rr • (ww : E3)) ∂sphereMeasure)]
  refine integral_congr_ae (ae_of_all _ fun rr => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg (rr : ℝ))]

/-! ### Algebra of tangential parts -/

private def tanP (pp : MvPolynomial (Fin 3) ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ := fun jj => aP jj pp

private lemma polyField_tanP (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) :
    polyField (tanP pp) xx = ∇ (realPoly pp) xx - ⟪∇ (realPoly pp) xx, xx⟫ • xx := by
  rw [inner_e3]
  apply ext_E3 <;>
    simp [polyField, tanP, aP, gradient_realPoly_apply, realPoly_sub, realPoly_mul, realPoly_add,
      realPoly_X] <;> ring

private lemma norm_sq_e3' (aa : E3) : ‖aa‖ ^ 2 = aa 0 ^ 2 + aa 1 ^ 2 + aa 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e3]; ring

private lemma norm_sq_cross (vv : E3) (om : S2) :
    ‖vv‖ ^ 2 = ⟪vv, (om : E3)⟫ ^ 2 + ‖cross vv om‖ ^ 2 := by
  have h := sphere_sq om
  rw [norm_sq_e3', norm_sq_e3', inner_e3]
  simp only [cross, vec3_zero, vec3_one, vec3_two]
  linear_combination (-(vv 0 ^ 2 + vv 1 ^ 2 + vv 2 ^ 2)) * h

private lemma norm_sq_tan (vv : E3) (om : S2) :
    ‖vv - ⟪vv, (om : E3)⟫ • (om : E3)‖ ^ 2 = ‖cross vv om‖ ^ 2 := by
  have h := norm_sq_cross vv om
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_eq_of_mem_sphere om, mul_one,
    Real.norm_eq_abs, sq_abs]
  linarith

/-! ### The estimate on one sphere -/

private lemma cauchy_sphere {ff gg : S2 → ℝ} (hf : Continuous ff) (hg : Continuous gg) :
    (∫ om, ff om * gg om ∂sphereMeasure) ^ 2
      ≤ (∫ om, ff om ^ 2 ∂sphereMeasure) * ∫ om, gg om ^ 2 ∂sphereMeasure := by
  have hq : ∀ ss : ℝ, 0 ≤ (∫ om, gg om ^ 2 ∂sphereMeasure) * (ss * ss)
      + (2 * ∫ om, ff om * gg om ∂sphereMeasure) * ss + ∫ om, ff om ^ 2 ∂sphereMeasure := by
    intro ss
    have h1 : 0 ≤ ∫ om, (ff om + ss * gg om) ^ 2 ∂sphereMeasure :=
      integral_nonneg fun om => sq_nonneg _
    have h2 : ∀ om, (ff om + ss * gg om) ^ 2
        = (ss * ss * gg om ^ 2 + 2 * ss * (ff om * gg om)) + ff om ^ 2 := fun om => by ring
    simp_rw [h2] at h1
    have i1 := (integrable_sphere_cont (hg.fun_pow 2)).const_mul (ss * ss)
    have i2 := (integrable_sphere_cont (hf.fun_mul hg)).const_mul (2 * ss)
    rw [integral_add (i1.fun_add i2) (integrable_sphere_cont (hf.fun_pow 2)), integral_add i1 i2,
      integral_const_mul, integral_const_mul] at h1
    linarith
  have h := discrim_le_zero hq
  rw [discrim] at h
  nlinarith

private lemma sphere_one_pos : 0 < ∫ _om : S2, (1 : ℝ) ∂sphereMeasure := by
  rw [integral_const, smul_eq_mul, mul_one]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [Ne, Measure.measure_univ_eq_zero]
  exact Measure.toSphere_ne_zero _

private lemma polyField_tanP_add (pp qq : MvPolynomial (Fin 3) ℝ) (xx : E3) :
    polyField (tanP (pp + qq)) xx = polyField (tanP pp) xx + polyField (tanP qq) xx := by
  apply ext_E3 <;> simp [polyField, tanP, aP, realPoly_add, realPoly_sub, realPoly_mul] <;> ring

private lemma polyField_tanP_C_mul (aa : ℝ) (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) :
    polyField (tanP (MvPolynomial.C aa * pp)) xx = aa • polyField (tanP pp) xx := by
  apply ext_E3 <;> simp [polyField, tanP, aP, realPoly_add, realPoly_sub, realPoly_mul, realPoly_C]
    <;> ring

private lemma polyField_tanP_C (aa : ℝ) (xx : E3) :
    polyField (tanP (MvPolynomial.C aa)) xx = 0 := by
  apply ext_E3 <;> simp [polyField, tanP, aP, realPoly_zero]

/-- The tangential gradients of polynomials, as a linear map into `L²(S²; ℝ³)`. -/
private def tanL : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] Lp E3 2 sphereMeasure where
  toFun YY := (memLp_polyField (tanP YY)).toLp _
  map_add' pp qq := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun ww => polyField_tanP_add pp qq ww)
  map_smul' aa pp := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun ww => ?_)
    rw [MvPolynomial.smul_eq_C_mul]
    exact polyField_tanP_C_mul aa pp ww

private lemma inner_tanP_self (YY : MvPolynomial (Fin 3) ℝ) (om : S2) :
    ⟪(om : E3), polyField (tanP YY) om⟫ = 0 := by
  rw [polyField_tanP, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere om, real_inner_comm]
  ring

private lemma inner_rotP_self (YY : MvPolynomial (Fin 3) ℝ) (om : S2) :
    ⟪(om : E3), polyField (rotP YY) om⟫ = 0 := by
  rw [inner_polyField]
  simp [rotP, realPoly_sub, realPoly_mul, realPoly_X]
  ring

/-- The gap on the sphere for polynomials, against a function `v` of zero mean. -/
private lemma tan_bound {v0 : S2 → ℝ} (hv : Continuous v0) (h0 : ∫ om, v0 om ∂sphereMeasure = 0)
    (YY : MvPolynomial (Fin 3) ℝ) :
    (∫ om : S2, realPoly YY om * v0 om ∂sphereMeasure) ^ 2
      ≤ (1 / 2 * ∫ om, v0 om ^ 2 ∂sphereMeasure)
        * ∫ om : S2, ‖polyField (tanP YY) om‖ ^ 2 ∂sphereMeasure := by
  have hY : ∀ pp, Continuous fun om : S2 => realPoly pp om := fun pp =>
    (contDiff_realPoly pp 0).continuous.comp continuous_subtypeVal
  set cc : ℝ := (∫ om : S2, realPoly YY om ∂sphereMeasure) / ∫ _om : S2, (1 : ℝ) ∂sphereMeasure
    with hcc
  set ZZ : MvPolynomial (Fin 3) ℝ := YY + MvPolynomial.C (-cc) with hZZ
  have hZ : ∀ xx, realPoly ZZ xx = realPoly YY xx + -cc := fun xx => by
    rw [hZZ, realPoly_add, realPoly_C]
  have hZt : ∀ xx, polyField (tanP ZZ) xx = polyField (tanP YY) xx := fun xx => by
    rw [hZZ, polyField_tanP_add, polyField_tanP_C, add_zero]
  have e0 : ∫ om : S2, realPoly ZZ om ∂sphereMeasure = 0 := by
    simp_rw [hZ]
    rw [integral_add (integrable_sphere_cont (hY YY)) (integrable_const _)]
    have h1 : ∫ _om : S2, -cc ∂sphereMeasure = -cc * ∫ _om : S2, (1 : ℝ) ∂sphereMeasure := by
      rw [← integral_const_mul, mul_one]
    rw [h1, hcc, neg_mul, div_mul_cancel₀ _ sphere_one_pos.ne']
    ring
  have e1 : ∫ om : S2, realPoly YY om * v0 om ∂sphereMeasure
      = ∫ om : S2, realPoly ZZ om * v0 om ∂sphereMeasure := by
    simp_rw [hZ, add_mul]
    rw [integral_add (integrable_sphere_cont ((hY YY).fun_mul hv))
      ((integrable_sphere_cont hv).const_mul _), integral_const_mul, h0]
    ring
  have e2 := sphere_zero_mean_gap (contDiff_realPoly ZZ 1) e0
  have e3 : ∀ om : S2, ‖cross (∇ (realPoly ZZ) (om : E3)) om‖ ^ 2 = ‖polyField (tanP YY) om‖ ^ 2 := by
    intro om
    rw [← hZt, polyField_tanP, norm_sq_tan]
  simp_rw [e3] at e2
  have e4 := cauchy_sphere (hY ZZ) hv
  have e5 : 0 ≤ ∫ om, v0 om ^ 2 ∂sphereMeasure := integral_nonneg fun om => sq_nonneg _
  rw [e1]
  nlinarith

/-- A tangential field without surface curl lies in the closure of the tangential gradients. -/
private lemma mem_closure_tan {tt : S2 → E3} (ht : MemLp tt 2 sphereMeasure)
    (hr : ∀ YY, ∫ ww : S2, ⟪tt ww, polyField (radP YY) ww⟫ ∂sphereMeasure = 0)
    (hc : ∀ YY, ∫ ww : S2, ⟪tt ww, polyField (rotP YY) ww⟫ ∂sphereMeasure = 0) :
    ht.toLp tt ∈ (LinearMap.range tanL).topologicalClosure := by
  set KK := (LinearMap.range tanL).topologicalClosure with hKK
  have : CompleteSpace KK := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set RR : Submodule ℝ (Lp E3 2 sphereMeasure) :=
    Submodule.span ℝ (range fun YY => (memLp_polyField (radP YY)).toLp _) with hRR
  have hKR : KK ≤ RRᗮ := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    rintro _ ⟨YY, rfl⟩
    apply mem_span_orthogonal
    rintro _ ⟨ZZ, rfl⟩
    change ⟪(memLp_polyField (radP ZZ)).toLp _, (memLp_polyField (tanP YY)).toLp _⟫ = 0
    rw [inner_toLp]
    refine integral_eq_zero_of_ae (ae_of_all _ fun ww => ?_)
    change ⟪polyField (radP ZZ) ww, polyField (tanP YY) ww⟫ = 0
    rw [polyField_radP, real_inner_smul_left, inner_tanP_self, mul_zero]
  set vL := KK.starProjection (ht.toLp tt) with hvL
  have hvm : vL ∈ KK := Submodule.starProjection_apply_mem _ _
  set sL := ht.toLp tt - vL with hsL
  have hsub : sL ∈ KKᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hss : (Lp.memLp sL).toLp sL = sL := Lp.toLp_coeFn sL (Lp.memLp sL)
  have g1 : ∀ YY, ∫ ww : S2, ⟪sL ww, polyField (tanP YY) ww⟫ ∂sphereMeasure = 0 := by
    intro YY
    rw [← inner_toLp (Lp.memLp sL) (memLp_polyField (tanP YY)), hss, real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hsub _
      (Submodule.le_topologicalClosure _ ⟨YY, rfl⟩)
  have g2 : ∀ YY, ∫ ww : S2, ⟪sL ww, polyField (radP YY) ww⟫ ∂sphereMeasure = 0 := by
    intro YY
    rw [← inner_toLp (Lp.memLp sL) (memLp_polyField (radP YY)), hss, hsL, inner_sub_left,
      inner_toLp, hr, real_inner_comm,
      (Submodule.mem_orthogonal _ _).1 (hKR hvm) _ (Submodule.subset_span ⟨YY, rfl⟩), sub_zero]
  have g3 : ∀ YY, ∫ ww : S2, ⟪sL ww, polyField (gradP YY) ww⟫ ∂sphereMeasure = 0 := by
    intro YY
    set eP : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 * MvPolynomial.pderiv 0 YY
      + MvPolynomial.X 1 * MvPolynomial.pderiv 1 YY + MvPolynomial.X 2 * MvPolynomial.pderiv 2 YY
      with heP
    have h1 : ∀ xx, polyField (gradP YY) xx = polyField (tanP YY) xx + polyField (radP eP) xx := by
      intro xx
      apply ext_E3 <;> simp [polyField, gradP, tanP, aP, radP, heP, realPoly_sub]
    simp_rw [h1, inner_add_right]
    rw [integral_add (integrable_inner_sphere (Lp.memLp sL) (memLp_polyField _))
      (integrable_inner_sphere (Lp.memLp sL) (memLp_polyField _)), g1, g2, add_zero]
  have h5 := sphere_orth (Lp.memLp sL) ht g3 g2 hc
  rw [← inner_toLp ht (Lp.memLp sL), hss] at h5
  have h6 : ⟪vL, sL⟫ = 0 := (Submodule.mem_orthogonal _ _).1 hsub _ hvm
  have h7 : ⟪sL, sL⟫ = 0 := by
    nth_rewrite 1 [hsL]
    rw [inner_sub_left, h5, h6, sub_zero]
  have h8 : ht.toLp tt = vL := sub_eq_zero.1 (inner_self_eq_zero.1 h7)
  rw [h8]
  exact hvm

private lemma slice_bound {uu : S2 → E3} (hu : MemLp uu 2 sphereMeasure) {rr : ℝ} (hr : 0 < rr)
    {w0 v0 : S2 → ℝ} (hw : Continuous w0) (hv : Continuous v0)
    (h1 : ∀ᵐ om : S2 ∂sphereMeasure, rr * ⟪uu om, (om : E3)⟫ = w0 om)
    (h2 : ∀ YY, ∫ om : S2, ⟪uu om, polyField (rotP YY) om⟫ ∂sphereMeasure = 0)
    (h3 : ∀ YY, rr * ∫ om : S2, ⟪uu om, polyField (tanP YY) om⟫ ∂sphereMeasure
      = ∫ om : S2, realPoly YY om * v0 om ∂sphereMeasure) :
    rr ^ 2 * ∫ om, ‖uu om‖ ^ 2 ∂sphereMeasure
      ≤ ∫ om, w0 om ^ 2 ∂sphereMeasure + 1 / 2 * ∫ om, v0 om ^ 2 ∂sphereMeasure := by
  have hRc : Continuous fun om : S2 => (rr⁻¹ * w0 om) • (om : E3) :=
    (continuous_const.mul hw).smul continuous_subtypeVal
  set tt : S2 → E3 := fun om => uu om - (rr⁻¹ * w0 om) • (om : E3) with htt
  have ht : MemLp tt 2 sphereMeasure := hu.sub (memLp_sphere hRc)
  have a1 : ∀ᵐ om : S2 ∂sphereMeasure, ⟪tt om, (om : E3)⟫ = 0 := by
    filter_upwards [h1] with om hom
    rw [htt]
    simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere om, ← hom]
    field_simp
    ring
  have a2 : ∀ᵐ om : S2 ∂sphereMeasure,
      rr ^ 2 * ‖uu om‖ ^ 2 = rr ^ 2 * ‖tt om‖ ^ 2 + w0 om ^ 2 := by
    filter_upwards [a1] with om hom
    have e1 : uu om = tt om + (rr⁻¹ * w0 om) • (om : E3) := by rw [htt]; simp
    rw [e1, norm_add_sq_real, real_inner_smul_right, hom, norm_smul, norm_eq_of_mem_sphere om,
      Real.norm_eq_abs, mul_one, sq_abs]
    field_simp
    ring
  have b1 : ∀ YY, ∫ ww : S2, ⟪tt ww, polyField (radP YY) ww⟫ ∂sphereMeasure = 0 := by
    intro YY
    refine integral_eq_zero_of_ae ?_
    filter_upwards [a1] with ww hww
    rw [polyField_radP, real_inner_smul_right, hww, mul_zero]
    rfl
  have b2 : ∀ YY, ∫ ww : S2, ⟪tt ww, polyField (rotP YY) ww⟫ ∂sphereMeasure = 0 := by
    intro YY
    rw [← h2 YY]
    refine integral_congr_ae (ae_of_all _ fun ww => ?_)
    simp only [htt, inner_sub_left, real_inner_smul_left, inner_rotP_self, mul_zero, sub_zero]
  have b3 : ∀ YY, ∫ ww : S2, ⟪tt ww, polyField (tanP YY) ww⟫ ∂sphereMeasure
      = ∫ ww : S2, ⟪uu ww, polyField (tanP YY) ww⟫ ∂sphereMeasure := by
    intro YY
    refine integral_congr_ae (ae_of_all _ fun ww => ?_)
    simp only [htt, inner_sub_left, real_inner_smul_left, inner_tanP_self, mul_zero, sub_zero]
  have hv0 : ∫ om, v0 om ∂sphereMeasure = 0 := by
    have e1 := h3 (MvPolynomial.C 1)
    simp only [polyField_tanP_C, inner_zero_right, integral_zero, mul_zero, realPoly_C, one_mul] at e1
    exact e1.symm
  set CC : ℝ := 1 / 2 * ∫ om, v0 om ^ 2 ∂sphereMeasure with hCC
  have hcl : IsClosed {xL : Lp E3 2 sphereMeasure | (rr * ⟪ht.toLp tt, xL⟫) ^ 2 ≤ CC * ‖xL‖ ^ 2} :=
    isClosed_le ((continuous_const.mul (continuous_const.inner continuous_id)).pow 2)
      (continuous_const.mul (continuous_norm.pow 2))
  have hsq : ∀ {ff : S2 → E3} (hf : MemLp ff 2 sphereMeasure),
      ‖hf.toLp ff‖ ^ 2 = ∫ om, ‖ff om‖ ^ 2 ∂sphereMeasure := by
    intro ff hf
    rw [← real_inner_self_eq_norm_sq, inner_toLp]
    simp only [real_inner_self_eq_norm_sq]
  have hrange : ((LinearMap.range tanL : Submodule ℝ (Lp E3 2 sphereMeasure)) :
      Set (Lp E3 2 sphereMeasure))
      ⊆ {xL : Lp E3 2 sphereMeasure | (rr * ⟪ht.toLp tt, xL⟫) ^ 2 ≤ CC * ‖xL‖ ^ 2} := by
    rintro _ ⟨YY, rfl⟩
    change (rr * ⟪ht.toLp tt, (memLp_polyField (tanP YY)).toLp _⟫) ^ 2
      ≤ CC * ‖(memLp_polyField (tanP YY)).toLp _‖ ^ 2
    rw [inner_toLp, b3, h3, hsq]
    exact tan_bound hv hv0 YY
  have hmem := closure_minimal hrange hcl (mem_closure_tan ht b1 b2)
  have hfin : (rr * ⟪ht.toLp tt, ht.toLp tt⟫) ^ 2 ≤ CC * ‖ht.toLp tt‖ ^ 2 := hmem
  rw [real_inner_self_eq_norm_sq, hsq] at hfin
  have hCC0 : 0 ≤ CC := mul_nonneg (by norm_num) (integral_nonneg fun om => sq_nonneg _)
  have hTT0 : 0 ≤ ∫ om, ‖tt om‖ ^ 2 ∂sphereMeasure := integral_nonneg fun om => sq_nonneg _
  have hmain : rr ^ 2 * ∫ om, ‖tt om‖ ^ 2 ∂sphereMeasure ≤ CC := by
    rcases hTT0.eq_or_lt with h | h
    · rw [← h, mul_zero]; exact hCC0
    · refine le_of_mul_le_mul_right ?_ h
      linarith
  have hiT := ((memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).1 ht).const_mul (rr ^ 2)
  rw [← integral_const_mul, integral_congr_ae a2,
    integral_add hiT (integrable_sphere_cont (hw.fun_pow 2)), integral_const_mul]
  linarith

/-! ### The weak conditions on almost every sphere -/

private lemma gradient_radial_weight {th : ℝ → ℝ} (hth : ContDiff ℝ ∞ th) {ro : ℝ}
    (hs : tsupport th ⊆ Ioo 0 ro) {WW : E3 → ℝ} (hW : ContDiff ℝ 1 WW) (xx : E3) :
    ∇ (fun yy : E3 => th ‖yy‖ * WW yy) xx
      = th ‖xx‖ • ∇ WW xx + (deriv th ‖xx‖ / ‖xx‖ * WW xx) • xx := by
  have h0 : ∀ᶠ xx : E3 in 𝓝 0, th ‖xx‖ = 0 := by
    have h1 : (0 : ℝ) ∉ tsupport th := fun h => lt_irrefl _ (hs h).1
    have h2 : ∀ᶠ rr in 𝓝 (0 : ℝ), th rr = 0 := notMem_tsupport_iff_eventuallyEq.1 h1
    have h3 : Tendsto (fun xx : E3 => ‖xx‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm (E := E3)).tendsto 0
    exact h3.eventually h2
  have hrad : HasFDerivAt (fun yy : E3 => th ‖yy‖)
      (InnerProductSpace.toDual ℝ E3 ((deriv th ‖xx‖ / ‖xx‖) • xx)) xx := by
    by_cases hx : xx = 0
    · subst hx
      rw [smul_zero, map_zero]
      exact (hasFDerivAt_const (0 : ℝ) (0 : E3)).congr_of_eventuallyEq h0
    · have hsq_ne : ‖xx‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
      have h1 := (Real.hasDerivAt_sqrt hsq_ne).comp_hasFDerivAt xx (hasFDerivAt_norm_sq xx)
      have hfun : (Real.sqrt ∘ fun yy : E3 => ‖yy‖ ^ 2) = (norm : E3 → ℝ) := by
        funext yy
        exact Real.sqrt_sq (norm_nonneg yy)
      rw [hfun, Real.sqrt_sq (norm_nonneg xx)] at h1
      have h2 := ((hth.differentiable (by simp) ‖xx‖).hasDerivAt).comp_hasFDerivAt xx h1
      refine HasFDerivAt.congr_fderiv h2 ?_
      ext vv
      simp
      field_simp
  have h2 := hasGradientAt_iff_hasFDerivAt.1 (hW.differentiable one_ne_zero xx).hasGradientAt
  refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  refine HasFDerivAt.congr_fderiv (hrad.fun_mul h2) ?_
  ext vv
  simp
  ring

private lemma mem_shell_zero {ro : ℝ} {xx : E3} : xx ∈ shell 0 ro ↔ ‖xx‖ < ro :=
  ⟨fun h => h.1, fun h => ⟨h, Or.inr rfl⟩⟩

private lemma weak_slice {bb : E3 → E3} (hb : MemLp bb 2 volume) {wf : E3 → ℝ}
    (hw : ContDiff ℝ 1 wf) (hx : ∀ᵐ xx, ⟪xx, bb xx⟫ = wf xx)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪bb xx, ∇ ph xx⟫ = 0)
    {WW : E3 → ℝ} (hW : ContDiff ℝ 1 WW) {ro : ℝ} (ho : 0 < ro) :
    ∀ᵐ rr : ℝ, rr ∈ Ioo 0 ro →
      rr ^ 2 * ∫ om : S2, ⟪bb (rr • (om : E3)), ∇ WW (rr • (om : E3))⟫ ∂sphereMeasure
        = (∫ om : S2, WW (rr • (om : E3)) * wf (rr • (om : E3)) ∂sphereMeasure)
          + rr * ∫ om : S2, ⟪∇ (fun yy => WW yy * wf yy) (rr • (om : E3)), (om : E3)⟫
            ∂sphereMeasure := by
  have := isFinite_shell 0 ro
  set FF : E3 → ℝ := fun yy => WW yy * wf yy with hFF
  have hF : ContDiff ℝ 1 FF := hW.mul hw
  set hh : ℝ → ℝ := fun rr => ∫ om : S2, FF (rr • (om : E3)) ∂sphereMeasure with hhh
  set dh : ℝ → ℝ := fun rr => ∫ om : S2, ⟪∇ FF (rr • (om : E3)), (om : E3)⟫ ∂sphereMeasure with hdh
  have hd : ∀ rr, HasDerivAt hh (dh rr) rr := hasDerivAt_sphere_mean hF
  have hdc : Continuous dh := continuous_sphere_mean (continuous_dirder hF)
  have hhc : Continuous hh := continuous_iff_continuousAt.2 fun rr => (hd rr).continuousAt
  set pp : ℝ → ℝ := fun rr => hh rr + rr * dh rr with hpp
  have hpc : Continuous pp := hhc.add (continuous_id.mul hdc)
  have hpd : ∀ rr, HasDerivAt (fun ss => ss * hh ss) (pp rr) rr := fun rr => by
    have h := (hasDerivAt_id rr).fun_mul (hd rr)
    simpa only [id, one_mul] using h
  set gg : E3 → ℝ := fun xx => ⟪bb xx, ∇ WW xx⟫ with hgg
  have hgi : IntegrableOn gg (shell 0 ro) := by
    obtain ⟨CC, hC⟩ := (isCompact_closedBall (0 : E3) ro).exists_bound_of_continuousOn
      (continuous_gradient hW).continuousOn
    refine integrable_inner_two (hb.restrict _)
      (MemLp.of_bound (continuous_gradient hW).aestronglyMeasurable CC ?_)
    filter_upwards [ae_restrict_mem (isOpen_shell' 0 ro).measurableSet] with xx hxx
    exact hC xx (shell_subset_closedBall 0 ro hxx)
  have key := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (U := Ioo 0 ro)
    (f := fun rr : ℝ => rr ^ 2 * (∫ om : S2, gg (rr • (om : E3)) ∂sphereMeasure) - pp rr)
    (((integrableOn_radial le_rfl hgi).fun_sub
      (hpc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).locallyIntegrableOn)
    (fun th hth hc hs => by
      have hzero : ∀ rr, rr ∉ Ioo 0 ro → th rr = 0 := fun rr hr =>
        image_eq_zero_of_notMem_tsupport fun h => hr (hs h)
      have hdzero : ∀ rr, rr ∉ Ioo 0 ro → deriv th rr = 0 := fun rr hr =>
        image_eq_zero_of_notMem_tsupport fun h => hr (hs (tsupport_deriv_subset h))
      have hcn : Continuous fun xx : E3 => th ‖xx‖ := hth.continuous.comp continuous_norm
      obtain ⟨CC, hC⟩ := hc.exists_bound_of_continuous hth.continuous
      have hint : IntegrableOn (fun xx => th ‖xx‖ * gg xx) (shell 0 ro) :=
        Integrable.bdd_mul hgi hcn.aestronglyMeasurable (ae_of_all _ fun xx => hC ‖xx‖)
      have h1 := (gradient_radial_mul hth le_rfl hs hW).1
      have hsupp : HasCompactSupport fun xx : E3 => th ‖xx‖ * WW xx := by
        refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) ro) fun xx hxx => ?_
        rw [mem_closedBall_zero_iff, not_le] at hxx
        rw [hzero ‖xx‖ (fun h => absurd h.2 (not_lt.2 hxx.le)), zero_mul]
      have hae : ∀ᵐ xx, ⟪bb xx, ∇ (fun yy : E3 => th ‖yy‖ * WW yy) xx⟫
          = th ‖xx‖ * gg xx + deriv th ‖xx‖ / ‖xx‖ * FF xx := by
        filter_upwards [hx] with xx hxx
        rw [gradient_radial_weight hth hs hW, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_comm xx, hxx]
        ring
      have hout : ∀ xx, xx ∉ shell 0 ro → th ‖xx‖ * gg xx + deriv th ‖xx‖ / ‖xx‖ * FF xx = 0 := by
        intro xx hxx
        have hn : ‖xx‖ ∉ Ioo 0 ro := fun h => hxx (mem_shell_zero.2 h.2)
        rw [hzero _ hn, hdzero _ hn]; ring
      have hall : ∫ xx in shell 0 ro, (th ‖xx‖ * gg xx + deriv th ‖xx‖ / ‖xx‖ * FF xx) = 0 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout, ← integral_congr_ae hae]
        exact hg _ h1 hsupp
      have hi2 : IntegrableOn (fun xx => deriv th ‖xx‖ / ‖xx‖ * FF xx) (shell 0 ro) := by
        have h3 : Integrable (fun xx => th ‖xx‖ * gg xx + deriv th ‖xx‖ / ‖xx‖ * FF xx) volume :=
          (integrable_inner_two hb (memLp_gradient h1 hsupp)).congr hae
        refine (h3.integrableOn.fun_sub hint).congr (ae_of_all _ fun xx => ?_)
        change th ‖xx‖ * gg xx + deriv th ‖xx‖ / ‖xx‖ * FF xx - th ‖xx‖ * gg xx = _
        ring
      rw [integral_add hint hi2, integral_shell le_rfl ho hint, integral_shell le_rfl ho hi2] at hall
      have e1 : ∫ rr in (0 : ℝ)..ro, rr ^ 2 * ∫ om : S2, th ‖rr • (om : E3)‖ * gg (rr • (om : E3))
            ∂sphereMeasure
          = ∫ rr in (0 : ℝ)..ro, th rr * (rr ^ 2 * ∫ om : S2, gg (rr • (om : E3)) ∂sphereMeasure) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun rr hr => ?_)
        rw [uIoc_of_le ho.le] at hr
        simp only [norm_smul_sphere hr.1, integral_const_mul]
        ring
      have e2 : ∫ rr in (0 : ℝ)..ro, rr ^ 2 * ∫ om : S2, deriv th ‖rr • (om : E3)‖ / ‖rr • (om : E3)‖
            * FF (rr • (om : E3)) ∂sphereMeasure
          = ∫ rr in (0 : ℝ)..ro, deriv th rr * (rr * hh rr) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun rr hr => ?_)
        rw [uIoc_of_le ho.le] at hr
        have hr0 : rr ≠ 0 := hr.1.ne'
        simp only [norm_smul_sphere hr.1, integral_const_mul, hhh]
        field_simp
      have hdthc : Continuous (deriv th) := hth.continuous_deriv (by simp)
      have e3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := ro)
        (u := th) (v := fun ss => ss * hh ss) (u' := deriv th) (v' := pp)
        (fun rr _ => (hth.differentiable (by simp) rr).hasDerivAt) (fun rr _ => hpd rr)
        (hdthc.intervalIntegrable _ _) (hpc.intervalIntegrable _ _)
      rw [hzero ro (fun h => lt_irrefl _ h.2), hzero 0 (fun h => lt_irrefl _ h.1)] at e3
      have i1 : IntervalIntegrable (fun rr => th rr *
          (rr ^ 2 * ∫ om : S2, gg (rr • (om : E3)) ∂sphereMeasure)) volume 0 ro := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ho.le]
        exact Integrable.bdd_mul (integrableOn_radial le_rfl hgi) hth.continuous.aestronglyMeasurable
          (ae_of_all _ fun rr => hC rr)
      have i2 : IntervalIntegrable (fun rr => th rr * pp rr) volume 0 ro :=
        (hth.continuous.mul hpc).intervalIntegrable _ _
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 ro)
        (fun rr hr => by rw [hzero rr hr, zero_smul]), ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ho.le]
      simp only [smul_eq_mul, mul_sub]
      rw [intervalIntegral.integral_sub i1 i2, e3, ← e1, ← e2]
      linarith)
  filter_upwards [key] with rr hr hrr
  have h := hr hrr
  exact sub_eq_zero.1 h

private lemma poly_slice {uu : S2 → E3} (hu : MemLp uu 2 sphereMeasure) {rr : ℝ} (hr : 0 < rr)
    {wf : E3 → ℝ} (hw : ContDiff ℝ 1 wf)
    (h1 : ∀ᵐ om : S2 ∂sphereMeasure, rr * ⟪uu om, (om : E3)⟫ = wf (rr • (om : E3)))
    (hm : ∀ se : Fin 3 →₀ ℕ,
      rr ^ 2 * ∫ om : S2, ⟪uu om, ∇ (realPoly (MvPolynomial.monomial se 1)) (rr • (om : E3))⟫
          ∂sphereMeasure
        = (∫ om : S2, realPoly (MvPolynomial.monomial se 1) (rr • (om : E3)) * wf (rr • (om : E3))
            ∂sphereMeasure)
          + rr * ∫ om : S2, ⟪∇ (fun yy => realPoly (MvPolynomial.monomial se 1) yy * wf yy)
            (rr • (om : E3)), (om : E3)⟫ ∂sphereMeasure)
    (YY : MvPolynomial (Fin 3) ℝ) :
    rr * ∫ om : S2, ⟪uu om, polyField (tanP YY) om⟫ ∂sphereMeasure
      = ∫ om : S2, realPoly YY om
          * (wf (rr • (om : E3)) + rr * ⟪∇ wf (rr • (om : E3)), (om : E3)⟫) ∂sphereMeasure := by
  have hY : ∀ pp, Continuous fun om : S2 => realPoly pp om := fun pp =>
    (contDiff_realPoly pp 0).continuous.comp continuous_subtypeVal
  have hsm : Continuous fun om : S2 => rr • (om : E3) := continuous_subtypeVal.const_smul rr
  have hwc : Continuous fun om : S2 => wf (rr • (om : E3)) := hw.continuous.comp hsm
  have hgc : ∀ {FF : E3 → ℝ}, ContDiff ℝ 1 FF →
      Continuous fun om : S2 => ⟪∇ FF (rr • (om : E3)), (om : E3)⟫ := fun hF =>
    ((continuous_gradient hF).comp hsm).inner continuous_subtypeVal
  have hvc : Continuous fun om : S2 =>
      wf (rr • (om : E3)) + rr * ⟪∇ wf (rr • (om : E3)), (om : E3)⟫ :=
    hwc.add (continuous_const.mul (hgc hw))
  induction YY using MvPolynomial.induction_on' with
  | monomial se aa =>
    have h2 : (MvPolynomial.monomial se aa : MvPolynomial (Fin 3) ℝ)
        = MvPolynomial.C aa * MvPolynomial.monomial se 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [h2]
    simp only [polyField_tanP_C_mul, real_inner_smul_right, realPoly_mul, realPoly_C, mul_assoc,
      integral_const_mul]
    rw [mul_left_comm]
    congr 1
    have hW := contDiff_realPoly (MvPolynomial.monomial se 1 : MvPolynomial (Fin 3) ℝ) 1
    have hscale := realPoly_monomial_smul se rr
    have hgrad := gradient_monomial_smul se rr
    have hms := hm se
    set WW : E3 → ℝ := realPoly (MvPolynomial.monomial se 1) with hWW
    set dd : ℕ := se 0 + se 1 + se 2 with hdd
    refine mul_left_cancel₀ (pow_ne_zero dd hr.ne') ?_
    have e1 : ∀ᵐ om : S2 ∂sphereMeasure,
        rr ^ dd * (rr * ⟪uu om, polyField (tanP (MvPolynomial.monomial se 1)) om⟫)
          = rr ^ 2 * ⟪uu om, ∇ WW (rr • (om : E3))⟫
            - rr * wf (rr • (om : E3)) * ⟪∇ WW (rr • (om : E3)), (om : E3)⟫ := by
      filter_upwards [h1] with om hom
      have g1 : rr ^ dd * ⟪uu om, ∇ WW (om : E3)⟫ = rr * ⟪uu om, ∇ WW (rr • (om : E3))⟫ := by
        rw [← real_inner_smul_right, ← hgrad, real_inner_smul_right]
      have g2 : rr ^ dd * ⟪∇ WW (om : E3), (om : E3)⟫
          = rr * ⟪∇ WW (rr • (om : E3)), (om : E3)⟫ := by
        rw [← real_inner_smul_left, ← hgrad, real_inner_smul_left]
      rw [polyField_tanP, inner_sub_right, real_inner_smul_right, ← hom]
      linear_combination rr * g1 - rr * ⟪uu om, (om : E3)⟫ * g2
    have i1 : Integrable (fun om : S2 => ⟪uu om, ∇ WW (rr • (om : E3))⟫) sphereMeasure :=
      integrable_inner_sphere hu (memLp_sphere ((continuous_gradient hW).comp hsm))
    have i2 : Integrable (fun om : S2 =>
        rr * wf (rr • (om : E3)) * ⟪∇ WW (rr • (om : E3)), (om : E3)⟫) sphereMeasure :=
      integrable_sphere_cont ((continuous_const.mul hwc).mul (hgc hW))
    have i3 : Integrable (fun om : S2 => WW (rr • (om : E3)) * wf (rr • (om : E3))) sphereMeasure :=
      integrable_sphere_cont ((hW.continuous.comp hsm).mul hwc)
    have i4 : Integrable (fun om : S2 => ⟪∇ (fun yy => WW yy * wf yy) (rr • (om : E3)), (om : E3)⟫)
        sphereMeasure := integrable_sphere_cont (hgc (hW.mul hw))
    rw [← integral_const_mul, ← integral_const_mul, integral_congr_ae e1,
      integral_sub (i1.const_mul _) i2, integral_const_mul, hms, ← integral_const_mul,
      ← integral_add i3 (i4.const_mul _), ← integral_sub (i3.fun_add (i4.const_mul _)) i2,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun om => ?_)
    simp only [gradient_mul' hW hw, inner_add_left, real_inner_smul_left]
    rw [hscale]
    ring
  | add pp qq hp hq =>
    simp only [polyField_tanP_add, inner_add_right, realPoly_add, add_mul]
    rw [integral_add (integrable_inner_sphere hu (memLp_polyField _))
      (integrable_inner_sphere hu (memLp_polyField _)), mul_add, hp, hq,
      integral_add (integrable_sphere_cont ((hY pp).fun_mul hvc))
        (integrable_sphere_cont ((hY qq).fun_mul hvc))]

/-! ### One-dimensional assembly -/

/-- The estimates on almost every sphere. -/
private lemma ae_sphere_bounds {bb : E3 → E3} (hb : MemLp bb 2 volume) {wf : E3 → ℝ}
    (hw : ContDiff ℝ 1 wf) (hx : ∀ᵐ xx, ⟪xx, bb xx⟫ = wf xx)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪bb xx, ∇ ph xx⟫ = 0)
    (hp : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph →
      ∫ xx, ⟪bb xx, cross (∇ ph xx) xx⟫ = 0) :
    ∀ᵐ rr : ℝ, 0 < rr →
      (∫ om : S2, (wf (rr • (om : E3)) + rr * ⟪∇ wf (rr • (om : E3)), (om : E3)⟫) ∂sphereMeasure = 0)
      ∧ (∫ om : S2, wf (rr • (om : E3)) ^ 2 ∂sphereMeasure
          ≤ rr ^ 2 * ∫ om : S2, ‖bb (rr • (om : E3))‖ ^ 2 ∂sphereMeasure)
      ∧ rr ^ 2 * ∫ om : S2, ‖bb (rr • (om : E3))‖ ^ 2 ∂sphereMeasure
          ≤ ∫ om : S2, wf (rr • (om : E3)) ^ 2 ∂sphereMeasure
            + 1 / 2 * ∫ om : S2, (wf (rr • (om : E3)) + rr * ⟪∇ wf (rr • (om : E3)), (om : E3)⟫) ^ 2
              ∂sphereMeasure := by
  obtain ⟨LL, hLc, hL⟩ := exists_crossL
  have hpos : ∀ nn : ℕ, (0 : ℝ) < (nn : ℝ) + 1 := fun nn => by positivity
  have a1 : ∀ᵐ rr : ℝ, ∀ nn : ℕ, ∀ se : Fin 3 →₀ ℕ, rr ∈ Ioo 0 ((nn : ℝ) + 1) → _ :=
    ae_all_iff.2 fun nn => ae_all_iff.2 fun se =>
      weak_slice hb hw hx hg (contDiff_realPoly (MvPolynomial.monomial se 1) 1) (hpos nn)
  have a2 : ∀ᵐ rr : ℝ, ∀ nn : ℕ, ∀ se : Fin 3 →₀ ℕ, rr ∈ Ioo 0 ((nn : ℝ) + 1) →
      ∫ ww : S2, ⟪bb (rr • (ww : E3)),
        cross (∇ (realPoly (MvPolynomial.monomial se 1)) (rr • (ww : E3))) (rr • (ww : E3))⟫
          ∂sphereMeasure = 0 := by
    refine ae_all_iff.2 fun nn => ae_all_iff.2 fun se => ?_
    have := isFinite_shell 0 ((nn : ℝ) + 1)
    have h := slice_gradient le_rfl (hpos nn) ((hb.restrict _).integrable one_le_two) LL hLc
      (ae_of_all _ fun xx => by rw [hL, cross_self, inner_zero_right])
      (fun ph h1 h2 => by simp only [hL]; exact hp ph h1 h2)
      (contDiff_realPoly (MvPolynomial.monomial se 1) 1)
    simpa only [hL] using h
  have a3 : ∀ᵐ rr : ℝ, ∀ nn : ℕ, rr ∈ Ioo 0 ((nn : ℝ) + 1) →
      MemLp (fun ww : S2 => bb (rr • (ww : E3))) 2 sphereMeasure :=
    ae_all_iff.2 fun nn => memLp_slices le_rfl (hb.restrict _)
  filter_upwards [a1, a2, a3, ae_slices hx] with rr h1 h2 h3 h4 hr
  obtain ⟨nn, hn⟩ := exists_nat_gt rr
  have hrn : rr ∈ Ioo 0 ((nn : ℝ) + 1) := ⟨hr, by linarith⟩
  have hu := h3 nn hrn
  have hsm : Continuous fun om : S2 => rr • (om : E3) := continuous_subtypeVal.const_smul rr
  have hwc : Continuous fun om : S2 => wf (rr • (om : E3)) := hw.continuous.comp hsm
  have hvc : Continuous fun om : S2 =>
      wf (rr • (om : E3)) + rr * ⟪∇ wf (rr • (om : E3)), (om : E3)⟫ :=
    hwc.add (continuous_const.mul (((continuous_gradient hw).comp hsm).inner continuous_subtypeVal))
  have h5 : ∀ᵐ om : S2 ∂sphereMeasure,
      rr * ⟪bb (rr • (om : E3)), (om : E3)⟫ = wf (rr • (om : E3)) := by
    filter_upwards [h4 hr] with om hom
    rw [← hom, real_inner_smul_left, real_inner_comm]
  have h6 := poly_slice hu hr hw h5 fun se => h1 nn se hrn
  refine ⟨?_, ?_, slice_bound hu hr hwc hvc h5 (rot_all hu hr fun se => h2 nn se hrn) h6⟩
  · have h7 := h6 (MvPolynomial.C 1)
    simp only [polyField_tanP_C, inner_zero_right, integral_zero, mul_zero, realPoly_C, one_mul] at h7
    exact h7.symm
  · rw [← integral_const_mul]
    refine integral_mono_ae (integrable_sphere_cont (hwc.fun_pow 2))
      (((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu).const_mul _) ?_
    filter_upwards [h5] with om hom
    have h8 := abs_real_inner_le_norm (bb (rr • (om : E3))) (om : E3)
    rw [norm_eq_of_mem_sphere om, mul_one] at h8
    change wf (rr • (om : E3)) ^ 2 ≤ rr ^ 2 * ‖bb (rr • (om : E3))‖ ^ 2
    rw [← hom, mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 h8).1 (abs_le.1 h8).2) (sq_nonneg _)

private lemma gradient_comp_smul' {WW : E3 → ℝ} (hW : ContDiff ℝ 1 WW) (rr : ℝ) (xx : E3) :
    ∇ (fun yy => WW (rr • yy)) xx = rr • ∇ WW (rr • xx) := by
  have h1 := hasGradientAt_iff_hasFDerivAt.1 (hW.differentiable one_ne_zero (rr • xx)).hasGradientAt
  have h2 := h1.comp xx ((rr • ContinuousLinearMap.id ℝ E3).hasFDerivAt)
  refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  refine HasFDerivAt.congr_fderiv h2 ?_
  ext vv
  simp

/-- The gap on the sphere of radius `r`. -/
private lemma gap_radius {wf : E3 → ℝ} (hw : ContDiff ℝ 1 wf) {rr : ℝ}
    (h0 : ∫ om : S2, wf (rr • (om : E3)) ∂sphereMeasure = 0) :
    2 * ∫ om : S2, wf (rr • (om : E3)) ^ 2 ∂sphereMeasure
      ≤ rr ^ 2 * (∫ om : S2, ‖∇ wf (rr • (om : E3))‖ ^ 2 ∂sphereMeasure)
        - rr ^ 2 * ∫ om : S2, ⟪∇ wf (rr • (om : E3)), (om : E3)⟫ ^ 2 ∂sphereMeasure := by
  have hsm : Continuous fun om : S2 => rr • (om : E3) := continuous_subtypeVal.const_smul rr
  have hgc : Continuous fun om : S2 => ∇ wf (rr • (om : E3)) := (continuous_gradient hw).comp hsm
  have h1 := sphere_zero_mean_gap (WW := fun yy => wf (rr • yy))
    (hw.comp (contDiff_const_smul rr)) h0
  refine h1.trans (le_of_eq ?_)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_sphere_cont (hgc.norm.fun_pow 2)).const_mul _)
      ((integrable_sphere_cont ((hgc.inner continuous_subtypeVal).fun_pow 2)).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun om => ?_)
  simp only [gradient_comp_smul' hw, cross_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [norm_sq_cross (∇ wf (rr • (om : E3))) om]
  ring

private lemma frequently_small {AA : ℝ → ℝ} (hA : IntegrableOn AA (Ioi 0)) {eps : ℝ} (he : 0 < eps) :
    ∃ᶠ ss in atTop, ss * AA ss ≤ eps := by
  by_contra h
  rw [not_frequently] at h
  obtain ⟨s0, hs⟩ := (h.and (eventually_gt_atTop (0 : ℝ))).exists_forall_of_atTop
  have h0 : 0 < s0 := (hs s0 le_rfl).2
  refine not_integrableOn_Ioi_inv (a := s0) ?_
  refine ((hA.mono_set (Ioi_subset_Ioi h0.le)).const_mul eps⁻¹).mono'
    measurable_inv.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine ae_of_all _ fun ss hss => ?_
  obtain ⟨h1, h2⟩ := hs ss (le_of_lt hss)
  rw [not_le] at h1
  rw [Real.norm_of_nonneg (inv_nonneg.2 h2.le), inv_mul_eq_div, le_div_iff₀ he, inv_mul_eq_div,
    div_le_iff₀ h2]
  linarith

/-- **Backus's inequality** `2 ∫_{ℝ³} |B_P|² ≤ ∫_{ℝ³} |∇(x·B_P)|²`, in the form used as `BackusInequality`. -/
theorem backusInequality : BackusInequality := by
  intro BB BP _ hw hi hP
  set wf : E3 → ℝ := radialField BB with hwf
  set AA : ℝ → ℝ := fun rr => ∫ om : S2, wf (rr • (om : E3)) ^ 2 ∂sphereMeasure with hAA
  set DD : ℝ → ℝ := fun rr => ∫ om : S2, ⟪∇ wf (rr • (om : E3)), (om : E3)⟫ ^ 2 ∂sphereMeasure
    with hDD
  set NN : ℝ → ℝ := fun rr => ∫ om : S2, ‖∇ wf (rr • (om : E3))‖ ^ 2 ∂sphereMeasure with hNN
  set VV : ℝ → ℝ := fun rr => ∫ om : S2,
    (wf (rr • (om : E3)) + rr * ⟪∇ wf (rr • (om : E3)), (om : E3)⟫) ^ 2 ∂sphereMeasure with hVV
  set PP : ℝ → ℝ := fun rr => ∫ om : S2, ‖BP (rr • (om : E3))‖ ^ 2 ∂sphereMeasure with hPP
  have cw : Continuous fun pp : ℝ × S2 => wf (pp.1 • (pp.2 : E3)) := hw.continuous.comp continuous_polar
  have cg := continuous_dirder hw
  have hAc : Continuous AA := continuous_sphere_mean (cw.fun_pow 2)
  have hDc : Continuous DD := continuous_sphere_mean (cg.fun_pow 2)
  have hNc : Continuous NN :=
    continuous_sphere_mean (((continuous_gradient hw).comp continuous_polar).norm.fun_pow 2)
  have hVc : Continuous VV :=
    continuous_sphere_mean ((cw.fun_add (continuous_fst.fun_mul cg)).fun_pow 2)
  have hbd := ae_sphere_bounds hP.memLp hw hP.radial hP.gauss hP.poloidal
  -- zero mean on every sphere
  have hmean : ∀ ss : ℝ, 0 < ss → ∫ om : S2, wf (ss • (om : E3)) ∂sphereMeasure = 0 := by
    intro ss hss
    have hd : ∀ rr : ℝ, HasDerivAt (fun ss : ℝ => ss * ∫ om : S2, wf (ss • (om : E3)) ∂sphereMeasure)
        (∫ om : S2, (wf (rr • (om : E3)) + rr * ⟪∇ wf (rr • (om : E3)), (om : E3)⟫) ∂sphereMeasure)
        rr := by
      intro rr
      have h := (hasDerivAt_id rr).fun_mul (hasDerivAt_sphere_mean hw rr)
      have i1 := integrable_sphere_cont (cw.comp (Continuous.prodMk_right rr))
      have i2 := integrable_sphere_cont (cg.comp (Continuous.prodMk_right rr))
      have e1 := integral_add i1 (i2.const_mul rr)
      rw [integral_const_mul] at e1
      simp only [Function.comp_apply] at e1
      rw [e1]
      simpa only [id, one_mul] using h
    have hc := continuous_sphere_mean (cw.fun_add (continuous_fst.fun_mul cg))
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ss) (fun rr _ => hd rr)
      (hc.intervalIntegrable _ _)
    have h2 : ∫ rr in (0 : ℝ)..ss, (∫ om : S2, (wf (rr • (om : E3))
        + rr * ⟪∇ wf (rr • (om : E3)), (om : E3)⟫) ∂sphereMeasure) = 0 := by
      refine intervalIntegral.integral_zero_ae ?_
      filter_upwards [hbd] with rr hrr hr
      rw [uIoc_of_le hss.le] at hr
      exact (hrr hr.1).1
    rw [h2, zero_mul, sub_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hss.ne'
  have hgap : ∀ rr : ℝ, 0 < rr → 2 * AA rr ≤ rr ^ 2 * NN rr - rr ^ 2 * DD rr := fun rr hr =>
    gap_radius hw (hmean rr hr)
  -- the energy identity
  have hen : ∀ rr : ℝ, HasDerivAt (fun ss : ℝ => ss * AA ss) (VV rr - rr ^ 2 * DD rr) rr := by
    intro rr
    have h := (hasDerivAt_id rr).fun_mul (hasDerivAt_sphere_mean (hw.mul hw) rr)
    have i1 := integrable_sphere_cont ((cw.comp (Continuous.prodMk_right rr)).pow 2)
    have i2 := integrable_sphere_cont
      ((cw.comp (Continuous.prodMk_right rr)).mul (cg.comp (Continuous.prodMk_right rr)))
    have i3 := integrable_sphere_cont ((cg.comp (Continuous.prodMk_right rr)).pow 2)
    have e1 : VV rr = AA rr + 2 * rr * (∫ om : S2, wf (rr • (om : E3))
        * ⟪∇ wf (rr • (om : E3)), (om : E3)⟫ ∂sphereMeasure) + rr ^ 2 * DD rr := by
      have e2 := integral_add (i1.add (i2.const_mul (2 * rr))) (i3.const_mul (rr ^ 2))
      have e3 := integral_add i1 (i2.const_mul (2 * rr))
      rw [integral_const_mul] at e2 e3
      simp only [Pi.add_apply] at e2
      rw [e3] at e2
      refine Eq.trans ?_ e2
      refine integral_congr_ae (ae_of_all _ fun om => ?_)
      simp only [Pi.pow_apply, Pi.mul_apply, Function.comp_apply]
      ring
    have e4 : ∫ om : S2, ⟪∇ (fun yy => wf yy * wf yy) (rr • (om : E3)), (om : E3)⟫ ∂sphereMeasure
        = 2 * ∫ om : S2, wf (rr • (om : E3)) * ⟪∇ wf (rr • (om : E3)), (om : E3)⟫
          ∂sphereMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun om => ?_)
      simp only [gradient_mul' hw hw, inner_add_left, real_inner_smul_left]
      ring
    have e5 : (fun ss : ℝ => ss * AA ss)
        = fun ss : ℝ => id ss * ∫ om : S2, wf (ss • (om : E3)) * wf (ss • (om : E3)) ∂sphereMeasure := by
      funext ss
      simp only [hAA, id, pow_two]
    rw [e5]
    refine h.congr_deriv ?_
    rw [e4, e1]
    simp only [hAA, id, pow_two]
    ring
  have hiP := integrableOn_polar ((memLp_two_iff_integrable_sq_norm hP.memLp.aestronglyMeasurable).1
    hP.memLp)
  have hiN := integrableOn_polar hi
  have hAint : IntegrableOn AA (Ioi 0) := by
    refine Integrable.mono' hiP hAc.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hbd] with rr hrr hr
    rw [Real.norm_of_nonneg (integral_nonneg fun om => sq_nonneg _)]
    exact (hrr hr).2.1
  -- the estimate on balls
  have hball : ∀ ss : ℝ, 0 < ss → 2 * ∫ rr in (0 : ℝ)..ss, rr ^ 2 * PP rr
      ≤ (∫ xx, ‖∇ wf xx‖ ^ 2) + ss * AA ss := by
    intro ss hss
    have c1 : Continuous fun rr : ℝ => rr ^ 2 * NN rr := (continuous_id.pow 2).mul hNc
    have c2 : Continuous fun rr : ℝ => VV rr - rr ^ 2 * DD rr :=
      hVc.sub ((continuous_id.pow 2).mul hDc)
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ss) (fun rr _ => hen rr)
      (c2.intervalIntegrable _ _)
    rw [zero_mul, sub_zero] at h1
    have h2 : ∫ rr in (0 : ℝ)..ss, rr ^ 2 * NN rr ≤ ∫ xx, ‖∇ wf xx‖ ^ 2 := by
      rw [integral_polar hi, intervalIntegral.integral_of_le hss.le]
      refine setIntegral_mono_set hiN ?_ Ioc_subset_Ioi_self.eventuallySubset
      exact ae_of_all _ fun rr => mul_nonneg (sq_nonneg _) (integral_nonneg fun om => sq_nonneg _)
    rw [← h1, ← intervalIntegral.integral_const_mul]
    refine le_trans ?_ (add_le_add_left h2 _)
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_of_le hss.le, intervalIntegral.integral_of_le hss.le]
    refine integral_mono_ae ((hiP.mono_set Ioc_subset_Ioi_self).const_mul 2)
      ((c1.add c2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hbd] with rr hrr hr
    have h3 := (hrr hr.1).2.2
    have h4 := hgap rr hr.1
    change 2 * (rr ^ 2 * PP rr) ≤ rr ^ 2 * NN rr + (VV rr - rr ^ 2 * DD rr)
    change rr ^ 2 * PP rr ≤ AA rr + 1 / 2 * VV rr at h3
    linarith
  -- the limit
  refine le_of_forall_pos_le_add fun eps he => ?_
  have hlim : Tendsto (fun ss : ℝ => 2 * ∫ rr in (0 : ℝ)..ss, rr ^ 2 * PP rr) atTop
      (𝓝 (2 * ∫ xx, ‖BP xx‖ ^ 2)) := by
    rw [integral_polar ((memLp_two_iff_integrable_sq_norm hP.memLp.aestronglyMeasurable).1 hP.memLp)]
    exact (intervalIntegral_tendsto_integral_Ioi 0 hiP tendsto_id).const_mul 2
  refine le_of_tendsto_of_frequently hlim ?_
  refine ((frequently_small hAint he).and_eventually (eventually_gt_atTop (0 : ℝ))).mono ?_
  rintro ss ⟨h1, h2⟩
  exact (hball ss h2).trans (by linarith)

end DynamoLaws
