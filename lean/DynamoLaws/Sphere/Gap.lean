-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Sphere.Rotation
public import DynamoLaws.Sphere.Poly

/-!
# The weak Laplace–Beltrami operator on azimuthal modes

For `f ∈ L²(S²; ℂ)` with weak Laplacian `g ∈ L²(S²; ℂ)` the pairing `⟪f, g⟫` is real and
nonpositive, and on the `m`-th azimuthal subspace `-⟪f, g⟫ ≥ |m| (|m| + 1) ‖f‖²`. The proof
projects onto polynomials, where the ladder operators give the bound by completing a square.
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology MvPolynomial
open scoped ContDiff ComplexConjugate InnerProductSpace

/-- The Hermitian pairing of two functions on the sphere. -/
def spherePair (FF GG : E3 → ℂ) : ℂ := ∫ ww : S2, conj (FF ww) * GG ww ∂sphereMeasure

theorem integrable_sphere {FF : E3 → ℂ} (hF : Continuous FF) :
    Integrable (fun ww : S2 => FF ww) sphereMeasure :=
  (hF.comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem contDiff_conj {FF : E3 → ℂ} (hF : ContDiff ℝ ∞ FF) :
    ContDiff ℝ ∞ (fun xx => conj (FF xx)) :=
  Complex.conjCLE.contDiff.comp hF

theorem spherePair_rotD (ii : Fin 3) {FF GG : E3 → ℂ} (hF : ContDiff ℝ ∞ FF)
    (hG : ContDiff ℝ ∞ GG) : spherePair (rotD ii FF) GG = -spherePair FF (rotD ii GG) := by
  unfold spherePair
  rw [← integral_rotD_mul ii (contDiff_conj hF) hG]
  simp only [rotD_conj ii hF]

theorem spherePair_self (FF : E3 → ℂ) :
    spherePair FF FF = ((∫ ww : S2, ‖FF ww‖ ^ 2 ∂sphereMeasure : ℝ) : ℂ) := by
  unfold spherePair
  rw [← integral_complex_ofReal]
  congr 1; ext ww
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

theorem spherePair_add_right {FF GG HH : E3 → ℂ} (hF : Continuous FF) (hG : Continuous GG)
    (hH : Continuous HH) :
    spherePair FF (fun xx => GG xx + HH xx) = spherePair FF GG + spherePair FF HH := by
  unfold spherePair
  rw [← integral_add]
  · congr 1; ext ww; ring
  · exact integrable_sphere (FF := fun xx => conj (FF xx) * GG xx)
      ((Complex.continuous_conj.comp hF).mul hG)
  · exact integrable_sphere (FF := fun xx => conj (FF xx) * HH xx)
      ((Complex.continuous_conj.comp hF).mul hH)

theorem spherePair_const_right (cc : ℂ) (FF GG : E3 → ℂ) :
    spherePair FF (fun xx => cc * GG xx) = cc * spherePair FF GG := by
  unfold spherePair
  rw [← integral_const_mul]; congr 1; ext ww; ring

theorem spherePair_conj (FF GG : E3 → ℂ) : conj (spherePair FF GG) = spherePair GG FF := by
  unfold spherePair
  rw [← integral_conj]; congr 1; ext ww; simp [mul_comm]

/-- Green's identity for smooth functions on the sphere. -/
theorem spherePair_laplacian {FF GG : E3 → ℂ} (hF : ContDiff ℝ ∞ FF) (hG : ContDiff ℝ ∞ GG) :
    spherePair (sphereLaplacian FF) GG = -∑ ii, spherePair (rotD ii FF) (rotD ii GG) := by
  have hc : ∀ ii, Continuous (rotD ii (rotD ii FF)) := fun ii =>
    (contDiff_rotD ii (contDiff_rotD ii hF)).continuous
  have : spherePair (sphereLaplacian FF) GG = ∑ ii, spherePair (rotD ii (rotD ii FF)) GG := by
    unfold spherePair sphereLaplacian
    rw [← integral_finsetSum]
    · congr 1; ext ww; rw [map_sum, Finset.sum_mul]
    · intro ii _
      exact integrable_sphere (FF := fun xx => conj (rotD ii (rotD ii FF) xx) * GG xx)
        ((Complex.continuous_conj.comp (hc ii)).mul hG.continuous)
  rw [this, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ii _ => spherePair_rotD ii (contDiff_rotD ii hF) hG

/-- The ladder-operator lower bound for smooth functions in the `m`-th azimuthal mode. -/
theorem ladder_bound {FF : E3 → ℂ} (hF : ContDiff ℝ ∞ FF) (mm : ℤ)
    (hm : ∀ ww : S2, rotD 2 FF ww = Complex.I * mm * FF ww) :
    |(mm : ℝ)| * (|(mm : ℝ)| + 1) * ∫ ww : S2, ‖FF ww‖ ^ 2 ∂sphereMeasure
      ≤ ∑ ii, ∫ ww : S2, ‖rotD ii FF ww‖ ^ 2 ∂sphereMeasure := by
  set NN := ∫ ww : S2, ‖FF ww‖ ^ 2 ∂sphereMeasure with hN
  have hs : ∀ ii, ContDiff ℝ ∞ (rotD ii FF) := fun ii => contDiff_rotD ii hF
  -- the third component
  have h2 : ∫ ww : S2, ‖rotD 2 FF ww‖ ^ 2 ∂sphereMeasure = (mm : ℝ) ^ 2 * NN := by
    rw [hN, ← integral_const_mul]
    congr 1; ext ww
    rw [hm ww, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
  -- the cross term
  have hcross : spherePair (rotD 0 FF) (rotD 1 FF) - spherePair (rotD 1 FF) (rotD 0 FF)
      = Complex.I * mm * NN := by
    rw [spherePair_rotD 0 hF (hs 1), spherePair_rotD 1 hF (hs 0)]
    have h3 : spherePair FF (rotD 1 (rotD 0 FF)) - spherePair FF (rotD 0 (rotD 1 FF))
        = Complex.I * mm * NN := by
      rw [hN, ← spherePair_self]
      have hc1 : Continuous (rotD 1 (rotD 0 FF)) := (contDiff_rotD 1 (hs 0)).continuous
      have hc0 : Continuous (rotD 0 (rotD 1 FF)) := (contDiff_rotD 0 (hs 1)).continuous
      unfold spherePair
      rw [← integral_const_mul, ← integral_sub]
      · congr 1; ext ww
        have hcm := rotD_commutator hF (ww : E3)
        have : rotD 1 (rotD 0 FF) ww = rotD 0 (rotD 1 FF) ww + rotD 2 FF ww := by
          linear_combination -hcm
        rw [this, hm ww]; ring
      · exact integrable_sphere (FF := fun xx => conj (FF xx) * _)
          ((Complex.continuous_conj.comp hF.continuous).mul hc1)
      · exact integrable_sphere (FF := fun xx => conj (FF xx) * _)
          ((Complex.continuous_conj.comp hF.continuous).mul hc0)
    linear_combination h3
  have hkey : ∀ ee : ℝ, ee ^ 2 = 1 →
      ee * mm * NN ≤ ∫ ww : S2, ‖rotD 0 FF ww‖ ^ 2 ∂sphereMeasure
        + ∫ ww : S2, ‖rotD 1 FF ww‖ ^ 2 ∂sphereMeasure := by
    intro ee hee
    set GG : E3 → ℂ := fun xx => rotD 0 FF xx + (Complex.I * ee) * rotD 1 FF xx with hGdef
    have hnn : 0 ≤ (spherePair GG GG).re := by
      rw [spherePair_self, Complex.ofReal_re]
      exact integral_nonneg fun ww => by positivity
    have hexp : spherePair GG GG = spherePair (rotD 0 FF) (rotD 0 FF)
        + spherePair (rotD 1 FF) (rotD 1 FF)
        + Complex.I * ee * (spherePair (rotD 0 FF) (rotD 1 FF)
          - spherePair (rotD 1 FF) (rotD 0 FF)) := by
      have c0 := (hs 0).continuous
      have c1 := (hs 1).continuous
      have hint : ∀ aa bb : Fin 3, Integrable
          (fun ww : S2 => conj (rotD aa FF ww) * rotD bb FF ww) sphereMeasure := fun aa bb =>
        integrable_sphere (FF := fun xx => conj (rotD aa FF xx) * rotD bb FF xx)
          ((Complex.continuous_conj.comp (hs aa).continuous).mul (hs bb).continuous)
      unfold spherePair
      have e1 := integral_add ((hint 0 0).add (hint 1 1))
        (((hint 0 1).sub (hint 1 0)).const_mul (Complex.I * ee))
      simp only [Pi.add_apply, Pi.sub_apply] at e1
      rw [← integral_sub (hint 0 1) (hint 1 0), ← integral_const_mul, ← integral_add (hint 0 0)
        (hint 1 1), ← e1]
      congr 1; ext ww
      simp only [hGdef, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hee' : (ee : ℂ) ^ 2 = 1 := by exact_mod_cast hee
      linear_combination (-(ee : ℂ) ^ 2 * conj (rotD 1 FF ww) * rotD 1 FF ww) * Complex.I_sq
        + (conj (rotD 1 FF ww) * rotD 1 FF ww) * hee'
    rw [hexp, hcross, spherePair_self, spherePair_self] at hnn
    have : Complex.I * ee * (Complex.I * mm * NN) = ((-(ee * mm * NN) : ℝ) : ℂ) := by
      push_cast; linear_combination (ee * mm * NN : ℂ) * Complex.I_sq
    rw [this, ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.ofReal_re] at hnn
    linarith
  rw [Fin.sum_univ_three, h2]
  have habs : |(mm : ℝ)| * NN ≤ ∫ ww : S2, ‖rotD 0 FF ww‖ ^ 2 ∂sphereMeasure
        + ∫ ww : S2, ‖rotD 1 FF ww‖ ^ 2 ∂sphereMeasure := by
    rcases abs_cases (mm : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; simpa using hkey 1 (by norm_num)
    · rw [h]; simpa using hkey (-1) (by norm_num)
  have hsq : |(mm : ℝ)| * |(mm : ℝ)| = (mm : ℝ) ^ 2 := by rw [abs_mul_abs_self, sq]
  have hfin : (|(mm : ℝ)|) * (|(mm : ℝ)| + 1) * NN = (mm : ℝ) ^ 2 * NN + |(mm : ℝ)| * NN := by
    rw [← hsq]; ring
  rw [hfin]
  linarith

theorem polyL2_coe (pp : MvPolynomial (Fin 3) ℂ) :
    polyL2 pp =ᵐ[sphereMeasure] fun ww => polyFun pp ww := (memLp_polyFun pp).coeFn_toLp

theorem inner_polyL2_left (pp : MvPolynomial (Fin 3) ℂ) (gg : L2S) :
    ⟪polyL2 pp, gg⟫_ℂ = ∫ ww : S2, gg ww * conj (polyFun pp ww) ∂sphereMeasure := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [polyL2_coe pp] with ww h
  rw [h, RCLike.inner_apply]

theorem inner_polyL2 (pp qq : MvPolynomial (Fin 3) ℂ) :
    ⟪polyL2 pp, polyL2 qq⟫_ℂ = spherePair (polyFun pp) (polyFun qq) := by
  rw [inner_polyL2_left]
  apply integral_congr_ae
  filter_upwards [polyL2_coe qq] with ww h
  rw [h, mul_comm]

theorem norm_polyL2_sq (pp : MvPolynomial (Fin 3) ℂ) :
    ‖polyL2 pp‖ ^ 2 = ∫ ww : S2, ‖polyFun pp ww‖ ^ 2 ∂sphereMeasure := by
  have h := inner_polyL2 pp pp
  rw [spherePair_self, inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_pow]
  exact h

/-- The spherical Laplacian of a polynomial is a polynomial of no larger degree. -/
theorem exists_laplacian_polyFun (pp : MvPolynomial (Fin 3) ℂ) :
    ∃ qq : MvPolynomial (Fin 3) ℂ, qq.totalDegree ≤ pp.totalDegree ∧
      sphereLaplacian (polyFun pp) = polyFun qq := by
  choose q1 hq1 hr1 using fun ii => exists_rotD_polyFun ii pp
  choose q2 hq2 hr2 using fun ii => exists_rotD_polyFun ii (q1 ii)
  refine ⟨∑ ii, q2 ii, ?_, ?_⟩
  · exact totalDegree_finsetSum_le fun ii _ => (hq2 ii).trans (hq1 ii)
  · ext xx
    simp only [sphereLaplacian, hr1, hr2, polyFun, map_sum]

theorem mem_polySpace {NN : ℕ} {pp : MvPolynomial (Fin 3) ℂ} (hp : pp.totalDegree ≤ NN) :
    polyL2 pp ∈ polySpace NN :=
  Submodule.mem_map_of_mem ((mem_restrictTotalDegree _ _ _).2 hp)

theorem exists_of_mem_polySpace {NN : ℕ} {ff : L2S} (hf : ff ∈ polySpace NN) :
    ∃ pp : MvPolynomial (Fin 3) ℂ, pp.totalDegree ≤ NN ∧ polyL2 pp = ff := by
  obtain ⟨pp, h1, h2⟩ := hf
  exact ⟨pp, (mem_restrictTotalDegree _ _ _).1 h1, h2⟩

/-- Moving the weak Laplacian onto a polynomial. -/
theorem inner_polyL2_weak {ff gg : L2S} (hfg : IsWeakSphereLaplacian ff gg)
    {pp qq : MvPolynomial (Fin 3) ℂ} (hq : sphereLaplacian (polyFun pp) = polyFun qq) :
    ⟪polyL2 pp, gg⟫_ℂ = ⟪polyL2 qq, ff⟫_ℂ := by
  rw [inner_polyL2_left, inner_polyL2_left, hfg _ (contDiff_conj (contDiff_polyFun pp))]
  congr 1; ext ww
  rw [← hq]
  simp only [sphereLaplacian, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun ii _ => ?_
  have : rotD ii (fun xx => conj (polyFun pp xx)) = fun xx => conj (rotD ii (polyFun pp) xx) :=
    funext fun xx => rotD_conj ii (contDiff_polyFun pp) xx
  rw [this, rotD_conj ii (contDiff_rotD ii (contDiff_polyFun pp))]

/-- The pairing of a projection onto polynomials with the weak Laplacian. -/
theorem inner_proj_weak {ff gg : L2S} (hfg : IsWeakSphereLaplacian ff gg) {NN : ℕ}
    {pp : MvPolynomial (Fin 3) ℂ} (hp : pp.totalDegree ≤ NN)
    (hpf : polyL2 pp = (polySpace NN).starProjection ff) :
    ⟪(polySpace NN).starProjection ff, gg⟫_ℂ
      = ((-∑ ii, ∫ ww : S2, ‖rotD ii (polyFun pp) ww‖ ^ 2 ∂sphereMeasure : ℝ) : ℂ) := by
  obtain ⟨qq, hq1, hq2⟩ := exists_laplacian_polyFun pp
  have hmem : polyL2 qq ∈ polySpace NN := mem_polySpace (hq1.trans hp)
  rw [← hpf, inner_polyL2_weak hfg hq2]
  have h1 : ⟪polyL2 qq, ff⟫_ℂ = ⟪polyL2 qq, polyL2 pp⟫_ℂ := by
    rw [hpf]
    have := Submodule.inner_starProjection_left_eq_right (polySpace NN) (polyL2 qq) ff
    rw [Submodule.starProjection_eq_self_iff.2 hmem] at this
    exact this
  rw [h1, inner_polyL2, ← hq2, spherePair_laplacian (contDiff_polyFun pp) (contDiff_polyFun pp)]
  simp only [spherePair_self]
  push_cast; rfl

theorem tendsto_proj (ff : L2S) :
    Tendsto (fun NN => (polySpace NN).starProjection ff) atTop (𝓝 ff) :=
  Submodule.starProjection_tendsto_self polySpace polySpace_mono ff polySpace_dense.ge

/-- The pairing of `f` with its weak Laplacian is real and nonpositive. -/
theorem weakLaplacian_inner {ff gg : L2S} (hfg : IsWeakSphereLaplacian ff gg) :
    (⟪ff, gg⟫_ℂ).im = 0 ∧ (⟪ff, gg⟫_ℂ).re ≤ 0 := by
  have hlim : Tendsto (fun NN => ⟪(polySpace NN).starProjection ff, gg⟫_ℂ) atTop
      (𝓝 ⟪ff, gg⟫_ℂ) := (tendsto_proj ff).inner tendsto_const_nhds
  have hform : ∀ NN, ∃ rr : ℝ, 0 ≤ rr ∧
      ⟪(polySpace NN).starProjection ff, gg⟫_ℂ = ((-rr : ℝ) : ℂ) := by
    intro NN
    obtain ⟨pp, hp, hpf⟩ := exists_of_mem_polySpace
      (Submodule.starProjection_apply_mem (polySpace NN) ff)
    exact ⟨_, Finset.sum_nonneg fun ii _ => integral_nonneg fun ww => by positivity,
      inner_proj_weak hfg hp hpf⟩
  constructor
  · refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim) ?_
    refine tendsto_const_nhds.congr fun NN => ?_
    obtain ⟨rr, _, h⟩ := hform NN
    simp only [Function.comp_apply, h, Complex.ofReal_im]
  · refine le_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim) (.of_forall fun NN => ?_)
    obtain ⟨rr, h0, h⟩ := hform NN
    simp only [Function.comp_apply, h, Complex.ofReal_re]; linarith

/-- The projection of an azimuthal mode onto polynomials is an azimuthal mode, pointwise. -/
theorem proj_mode {mm : ℤ} {ff : L2S} (hm : IsAzimuthalMode mm ff) {NN : ℕ}
    {pp : MvPolynomial (Fin 3) ℂ}
    (hpf : polyL2 pp = (polySpace NN).starProjection ff) (tt : ℝ) (ww : S2) :
    polyFun pp (rotS tt ww) = Complex.exp (Complex.I * mm * tt) * polyFun pp ww := by
  have hmp := measurePreserving_rotS tt
  set UU := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) (rotS tt) hmp with hU
  have hUco : ∀ hh : L2S, UU hh =ᵐ[sphereMeasure] fun vv => hh (rotS tt vv) := fun hh =>
    Lp.coeFn_compMeasurePreserving hh hmp
  set cc : ℂ := Complex.exp (Complex.I * mm * tt) with hcc
  have hc0 : cc ≠ 0 := Complex.exp_ne_zero _
  have hUf : UU ff = cc • ff := by
    apply Lp.ext
    filter_upwards [hUco ff, hm tt, Lp.coeFn_smul cc ff] with vv h1 h2 h3
    rw [h1, h2, h3]; rfl
  -- `UU` maps the polynomial space onto itself
  have hmaps : ∀ hh ∈ polySpace NN, UU hh ∈ polySpace NN := by
    intro hh hh1
    obtain ⟨qq, hq, rfl⟩ := exists_of_mem_polySpace hh1
    obtain ⟨q', hq', he⟩ := exists_polyFun_rotZ tt qq
    have : UU (polyL2 qq) = polyL2 q' := by
      apply Lp.ext
      filter_upwards [hUco (polyL2 qq), hmp.quasiMeasurePreserving.ae (polyL2_coe qq),
        polyL2_coe q'] with vv h1 h2 h3
      rw [h1, h2, h3]
      exact he vv
    rw [this]; exact mem_polySpace (hq'.trans hq)
  have hsurj : ∀ hh ∈ polySpace NN, ∃ kk ∈ polySpace NN, UU kk = hh := by
    have hinj : Function.Injective (UU.toLinearMap.restrict hmaps) := by
      intro aa bb hab
      exact Subtype.ext (UU.injective (congrArg Subtype.val hab))
    have := LinearMap.injective_iff_surjective.1 hinj
    intro hh hh1
    obtain ⟨kk, hk⟩ := this ⟨hh, hh1⟩
    exact ⟨kk, kk.2, congrArg Subtype.val hk⟩
  have hproj : (polySpace NN).starProjection ff = cc⁻¹ • UU ((polySpace NN).starProjection ff) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact Submodule.smul_mem _ _ (hmaps _ (Submodule.starProjection_apply_mem _ _))
    · intro hh hh1
      obtain ⟨kk, hk1, rfl⟩ := hsurj hh hh1
      have h1 : ff - cc⁻¹ • UU ((polySpace NN).starProjection ff)
          = cc⁻¹ • UU (ff - (polySpace NN).starProjection ff) := by
        rw [map_sub, smul_sub, hUf, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [h1, inner_smul_left, UU.inner_map_map,
        Submodule.starProjection_inner_eq_zero _ _ hk1, mul_zero]
  have hUp : UU (polyL2 pp) = cc • polyL2 pp := by
    rw [hpf]
    conv_rhs => rw [hproj]
    rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
  have hae : (fun vv : S2 => polyFun pp (rotS tt vv)) =ᵐ[sphereMeasure]
      fun vv => cc * polyFun pp vv := by
    have h1 := hUco (polyL2 pp)
    rw [hUp] at h1
    filter_upwards [h1, hmp.quasiMeasurePreserving.ae (polyL2_coe pp), polyL2_coe pp,
      Lp.coeFn_smul cc (polyL2 pp)] with vv h2 h3 h4 h5
    rw [← h3, ← h2, h5, Pi.smul_apply, h4, smul_eq_mul]
  have hcp := (contDiff_polyFun pp).continuous
  have hcr : Continuous (rotS tt) := by
    apply Continuous.subtype_mk
    unfold rotZ
    fun_prop
  exact congrFun (Continuous.ae_eq_iff_eq (μ := sphereMeasure)
    (hcp.comp (continuous_subtypeVal.comp hcr))
    (continuous_const.mul (hcp.comp continuous_subtypeVal)) |>.1 hae) ww

/-- A smooth function that is an azimuthal mode pointwise is an eigenfunction of `rotD 2`. -/
theorem rotD_two_of_mode {FF : E3 → ℂ} (hF : ContDiff ℝ ∞ FF) {mm : ℤ} (ww : S2)
    (hm : ∀ tt : ℝ, FF (rotS tt ww) = Complex.exp (Complex.I * mm * tt) * FF ww) :
    rotD 2 FF ww = Complex.I * mm * FF ww := by
  have h1 : HasDerivAt (fun tt : ℝ => rotZ tt ww) (cross (basisVec 2) ww) 0 := by
    have hd : HasDerivAt (fun tt : ℝ => ![Real.cos tt * (ww : E3) 0 - Real.sin tt * (ww : E3) 1,
        Real.sin tt * (ww : E3) 0 + Real.cos tt * (ww : E3) 1, (ww : E3) 2])
        ![-(ww : E3) 1, (ww : E3) 0, 0] 0 := by
      rw [hasDerivAt_pi]
      intro ii
      fin_cases ii
      · have := ((Real.hasDerivAt_cos 0).mul_const ((ww : E3) 0)).fun_sub
          ((Real.hasDerivAt_sin 0).mul_const ((ww : E3) 1))
        simpa using this
      · have := ((Real.hasDerivAt_sin 0).mul_const ((ww : E3) 0)).fun_add
          ((Real.hasDerivAt_cos 0).mul_const ((ww : E3) 1))
        simpa using this
      · simpa using hasDerivAt_const (0 : ℝ) ((ww : E3) 2)
    have h2 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hd
    convert h2 using 1
    · ext tt jj; fin_cases jj <;> simp [rotZ]
    · ext jj; fin_cases jj <;> simp [cross, basisVec]
  have h0 : rotZ 0 ww = (ww : E3) := by
    ext jj; fin_cases jj <;> simp [rotZ]
  have h2 : HasDerivAt (fun tt : ℝ => FF (rotZ tt ww)) (rotD 2 FF ww) 0 := by
    have hd := (hF.differentiable (by simp)).differentiableAt (x := rotZ 0 ww) |>.hasFDerivAt
    have := hd.comp_hasDerivAt (0 : ℝ) h1
    rw [h0] at this
    exact this
  have h3 : HasDerivAt (fun tt : ℝ => Complex.exp (Complex.I * mm * tt) * FF ww)
      (Complex.I * mm * FF ww) 0 := by
    have hl : HasDerivAt (fun tt : ℝ => Complex.I * mm * (tt : ℂ)) (Complex.I * mm) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (Complex.I * mm)
    have := (hl.cexp).mul_const (FF ww)
    simpa using this
  have : (fun tt : ℝ => FF (rotZ tt ww)) = fun tt : ℝ => Complex.exp (Complex.I * mm * tt) * FF ww :=
    funext fun tt => hm tt
  rw [this] at h2
  exact h2.unique h3

/-- **Spectral gap of the azimuthal modes**: `-⟪f, Δ_{S²} f⟫ ≥ |m| (|m| + 1) ‖f‖²`. -/
theorem weakLaplacian_mode_gap {mm : ℤ} {ff gg : L2S} (hm : IsAzimuthalMode mm ff)
    (hfg : IsWeakSphereLaplacian ff gg) :
    (⟪ff, gg⟫_ℂ).re ≤ -(|(mm : ℝ)| * (|(mm : ℝ)| + 1) * ‖ff‖ ^ 2) := by
  have hlim : Tendsto (fun NN => (⟪(polySpace NN).starProjection ff, gg⟫_ℂ).re) atTop
      (𝓝 (⟪ff, gg⟫_ℂ).re) := (Complex.continuous_re.tendsto _).comp
        ((tendsto_proj ff).inner tendsto_const_nhds)
  have hlim2 : Tendsto (fun NN => -(|(mm : ℝ)| * (|(mm : ℝ)| + 1)
      * ‖(polySpace NN).starProjection ff‖ ^ 2)) atTop
      (𝓝 (-(|(mm : ℝ)| * (|(mm : ℝ)| + 1) * ‖ff‖ ^ 2))) :=
    (((tendsto_proj ff).norm.pow 2).const_mul _).neg
  refine le_of_tendsto_of_tendsto' hlim hlim2 fun NN => ?_
  obtain ⟨pp, hp, hpf⟩ := exists_of_mem_polySpace
    (Submodule.starProjection_apply_mem (polySpace NN) ff)
  rw [inner_proj_weak hfg hp hpf, Complex.ofReal_re, ← hpf, norm_polyL2_sq]
  exact neg_le_neg (ladder_bound (contDiff_polyFun pp) mm fun ww =>
    rotD_two_of_mode (contDiff_polyFun pp) ww fun tt => proj_mode hm hpf tt ww)

/-- The weak Laplacian is symmetric. -/
theorem weakLaplacian_symm {f1 g1 f2 g2 : L2S} (h1 : IsWeakSphereLaplacian f1 g1)
    (h2 : IsWeakSphereLaplacian f2 g2) : ⟪f1, g2⟫_ℂ = ⟪g1, f2⟫_ℂ := by
  have hl : Tendsto (fun NN => ⟪(polySpace NN).starProjection f1, g2⟫_ℂ) atTop (𝓝 ⟪f1, g2⟫_ℂ) :=
    (tendsto_proj f1).inner tendsto_const_nhds
  have hr : Tendsto (fun NN => ⟪g1, (polySpace NN).starProjection f2⟫_ℂ) atTop (𝓝 ⟪g1, f2⟫_ℂ) :=
    tendsto_const_nhds.inner (tendsto_proj f2)
  refine tendsto_nhds_unique hl (hr.congr fun NN => ?_)
  obtain ⟨p1, hp1, hpf1⟩ := exists_of_mem_polySpace
    (Submodule.starProjection_apply_mem (polySpace NN) f1)
  obtain ⟨p2, hp2, hpf2⟩ := exists_of_mem_polySpace
    (Submodule.starProjection_apply_mem (polySpace NN) f2)
  obtain ⟨q1, hq1, hl1⟩ := exists_laplacian_polyFun p1
  obtain ⟨q2, hq2, hl2⟩ := exists_laplacian_polyFun p2
  have hP : ∀ {qq : MvPolynomial (Fin 3) ℂ} (_ : qq.totalDegree ≤ NN) (hh : L2S),
      ⟪polyL2 qq, hh⟫_ℂ = ⟪polyL2 qq, (polySpace NN).starProjection hh⟫_ℂ := by
    intro qq hqq hh
    have := Submodule.inner_starProjection_left_eq_right (polySpace NN) (polyL2 qq) hh
    rwa [Submodule.starProjection_eq_self_iff.2 (mem_polySpace hqq)] at this
  have e1 : ⟪(polySpace NN).starProjection f1, g2⟫_ℂ = spherePair (polyFun q1) (polyFun p2) := by
    rw [← hpf1, inner_polyL2_weak h2 hl1, hP (hq1.trans hp1) f2, ← hpf2, inner_polyL2]
  have e2 : ⟪g1, (polySpace NN).starProjection f2⟫_ℂ = spherePair (polyFun p1) (polyFun q2) := by
    rw [← hpf2, ← inner_conj_symm, inner_polyL2_weak h1 hl2, hP (hq2.trans hp2) f1, ← hpf1,
      inner_polyL2, spherePair_conj]
  rw [e1, e2, ← hl1, ← hl2, spherePair_laplacian (contDiff_polyFun p1) (contDiff_polyFun p2),
    ← spherePair_conj, spherePair_laplacian (contDiff_polyFun p2) (contDiff_polyFun p1)]
  simp only [map_neg, map_sum, spherePair_conj]

end DynamoLaws
