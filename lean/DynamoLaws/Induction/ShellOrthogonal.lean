-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Sphere.Gap
public import DynamoLaws.Gubbins.Radial
public import DynamoLaws.Basic

/-!
# Poloidal and toroidal parts are orthogonal on concentric shells
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient ENNReal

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
  haveI : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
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
  haveI : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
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

private lemma grad_all {uu : S2 → E3} (hu : MemLp uu 2 sphereMeasure) {rr : ℝ} (hr : 0 < rr)
    (hm : ∀ se : Fin 3 →₀ ℕ, ∫ ww : S2,
      ⟪uu ww, ∇ (realPoly (MvPolynomial.monomial se 1)) (rr • (ww : E3))⟫ ∂sphereMeasure = 0)
    (YY : MvPolynomial (Fin 3) ℝ) :
    ∫ ww : S2, ⟪uu ww, polyField (gradP YY) ww⟫ ∂sphereMeasure = 0 := by
  refine all_of_monomial hu gradP (fun pp qq xx => ?_) (fun aa pp xx => ?_) (fun se => ?_) YY
  · apply ext_E3 <;> simp [polyField, gradP, realPoly_add]
  · apply ext_E3 <;> simp [polyField, gradP, realPoly_mul, realPoly_C, pderiv_mul',
      realPoly_add, realPoly_zero]
  · have h1 : rr ^ (se 0 + se 1 + se 2) * ∫ ww : S2,
        ⟪uu ww, polyField (gradP (MvPolynomial.monomial se 1)) ww⟫ ∂sphereMeasure = 0 := by
      rw [← integral_const_mul]
      simp_rw [polyField_gradP, ← real_inner_smul_right, ← gradient_monomial_smul,
        real_inner_smul_right]
      rw [integral_const_mul, hm, mul_zero]
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hr.ne')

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

/-! ### Orthogonality on the shell -/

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
  haveI := isFinite_shell ri ro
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

private lemma shell_orth {ri ro : ℝ} (hi : 0 ≤ ri) (hio : ri < ro) {PP TT : E3 → E3}
    (hPm : MemLp PP 2 (volume.restrict (shell ri ro)))
    (hTm : MemLp TT 2 (volume.restrict (shell ri ro)))
    (hTr : ∀ᵐ xx, ⟪TT xx, xx⟫ = 0)
    (hTg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪TT xx, ∇ ph xx⟫ = 0)
    (hPp : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph →
      ∫ xx, ⟪PP xx, cross (∇ ph xx) xx⟫ = 0) :
    ∫ xx in shell ri ro, ⟪PP xx, TT xx⟫ = 0 := by
  haveI := isFinite_shell ri ro
  obtain ⟨LL, hLc, hL⟩ := exists_crossL
  have a1 : ∀ᵐ rr : ℝ, ∀ se : Fin 3 →₀ ℕ, rr ∈ Ioo ri ro → ∫ ww : S2, ⟪TT (rr • (ww : E3)),
      ∇ (realPoly (MvPolynomial.monomial se 1)) (rr • (ww : E3))⟫ ∂sphereMeasure = 0 :=
    ae_all_iff.2 fun se => slice_gradient hi hio (hTm.integrable one_le_two)
      (fun _ => ContinuousLinearMap.id ℝ E3) continuous_const hTr hTg (contDiff_realPoly _ 1)
  have a2 : ∀ᵐ rr : ℝ, ∀ se : Fin 3 →₀ ℕ, rr ∈ Ioo ri ro → ∫ ww : S2, ⟪PP (rr • (ww : E3)),
      cross (∇ (realPoly (MvPolynomial.monomial se 1)) (rr • (ww : E3))) (rr • (ww : E3))⟫
        ∂sphereMeasure = 0 := by
    refine ae_all_iff.2 fun se => ?_
    have h := slice_gradient hi hio (hPm.integrable one_le_two) LL hLc
      (ae_of_all _ fun xx => by rw [hL, cross_self, inner_zero_right])
      (fun ph h1 h2 => by simp only [hL]; exact hPp ph h1 h2)
      (contDiff_realPoly (MvPolynomial.monomial se 1) 1)
    simpa only [hL] using h
  rw [integral_shell hi hio (integrable_inner_two hPm hTm)]
  rw [intervalIntegral.integral_of_le hio.le, integral_Ioc_eq_integral_Ioo]
  refine integral_eq_zero_of_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [a1, a2, memLp_slices hi hPm, memLp_slices hi hTm, ae_slices hTr]
    with rr h1 h2 mP mT h3 hr
  have hr0 : 0 < rr := hi.trans_lt hr.1
  have h4 : ∀ YY, ∫ ww : S2, ⟪TT (rr • (ww : E3)), polyField (radP YY) ww⟫ ∂sphereMeasure = 0 := by
    intro YY
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h3 hr0] with ww hw
    rw [real_inner_smul_right] at hw
    rw [polyField_radP, real_inner_smul_right, (mul_eq_zero.1 hw).resolve_left hr0.ne', mul_zero]
    rfl
  have h5 := sphere_orth (mT hr) (mP hr) (grad_all (mT hr) hr0 fun se => h1 se hr) h4
    (rot_all (mP hr) hr0 fun se => h2 se hr)
  simp only [Pi.zero_apply]
  rw [h5, mul_zero]

private lemma memLp_gradient {ph : E3 → ℝ} (h1 : ContDiff ℝ 1 ph) (hc : HasCompactSupport ph) :
    MemLp (∇ ph) 2 (volume : Measure E3) := by
  have h2 : HasCompactSupport (∇ ph) :=
    (hc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E3).symm) (map_zero _)
  exact (continuous_gradient h1).memLp_of_hasCompactSupport h2

/-- On every concentric shell the energies of the poloidal part `B_P` and of the toroidal part
`B_T = B - B_P` add up. -/
theorem shell_energy_split {BB BP : E3 → E3} (hB : Continuous BB)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪BB xx, ∇ ph xx⟫ = 0)
    (hP : IsPoloidalPart BB BP) (ri ro : ℝ) (hi : 0 ≤ ri) (hio : ri < ro) :
    ∫ xx in shell ri ro, ‖BB xx‖ ^ 2
      = (∫ xx in shell ri ro, ‖BP xx‖ ^ 2) + ∫ xx in shell ri ro, ‖BB xx - BP xx‖ ^ 2 := by
  haveI := isFinite_shell ri ro
  have hPm : MemLp BP 2 (volume.restrict (shell ri ro)) := hP.memLp.restrict _
  have hBm : MemLp BB 2 (volume.restrict (shell ri ro)) := by
    obtain ⟨CC, hC⟩ := (isCompact_closedBall (0 : E3) ro).exists_bound_of_continuousOn
      hB.continuousOn
    refine MemLp.of_bound hB.aestronglyMeasurable CC ?_
    filter_upwards [ae_restrict_mem (isOpen_shell' ri ro).measurableSet] with xx hxx
    exact hC xx (shell_subset_closedBall ri ro hxx)
  have hTm : MemLp (fun xx => BB xx - BP xx) 2 (volume.restrict (shell ri ro)) := hBm.sub hPm
  have hTr : ∀ᵐ xx, ⟪BB xx - BP xx, xx⟫ = 0 := by
    filter_upwards [hP.radial] with xx hx
    rw [radialField] at hx
    rw [real_inner_comm, inner_sub_right, hx, sub_self]
  have hTg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph →
      ∫ xx, ⟪BB xx - BP xx, ∇ ph xx⟫ = 0 := by
    intro ph h1 hc
    have h2 : HasCompactSupport (∇ ph) :=
      (hc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E3).symm) (map_zero _)
    have i1 : Integrable fun xx => ⟪BB xx, ∇ ph xx⟫ := by
      refine (hB.inner (continuous_gradient h1)).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro h2 fun xx hx => ?_
      rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_right]
    have i2 : Integrable fun xx => ⟪BP xx, ∇ ph xx⟫ :=
      integrable_inner_two hP.memLp (memLp_gradient h1 hc)
    simp only [inner_sub_left]
    rw [integral_sub i1 i2, hg ph h1 hc, hP.gauss ph h1 hc, sub_zero]
  have horth := shell_orth hi hio hPm hTm hTr hTg hP.poloidal
  have hiP := (memLp_two_iff_integrable_sq_norm hPm.aestronglyMeasurable).1 hPm
  have hiT := (memLp_two_iff_integrable_sq_norm hTm.aestronglyMeasurable).1 hTm
  have hiO := (integrable_inner_two hPm hTm).const_mul 2
  have hexp : ∀ xx, ‖BB xx‖ ^ 2 = (‖BP xx‖ ^ 2 + ‖BB xx - BP xx‖ ^ 2)
      + 2 * ⟪BP xx, BB xx - BP xx⟫ := by
    intro xx
    have h := norm_add_sq_real (BP xx) (BB xx - BP xx)
    rw [add_sub_cancel] at h
    rw [h]; ring
  simp_rw [hexp]
  rw [integral_add (hiP.fun_add hiT) hiO, integral_add hiP hiT, integral_const_mul, horth]
  ring

end DynamoLaws
