-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Sphere.Gap

/-!
# Sharpness of the exponential rate in Theorem 5(b)

For a constant detuning `q` of either sign and `m = 1` the profile
`f(r) = cosh (k (Ro - r)) + sinh (k (Ro - r)) / (k r)` with `k² = i q` times the spherical harmonic
`x + i y` of degree one solves the mode equation, and its traces grow at the rate `√(2|q|)`.
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace

/-- The radial profile of the explicit mode. -/
def sharpProfile (kk : ℂ) (Ro rr : ℝ) : ℂ :=
  Complex.cosh (kk * (Ro - rr)) + Complex.sinh (kk * (Ro - rr)) / (kk * rr)

/-- The class of the degree-one harmonic `x + i y` in `L²(S²; ℂ)`. -/
def harmonicOne : L2S :=
  polyL2 (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1)

/-! ### Explicit radial profile derivatives -/

private def sharpProfile' (kk : ℂ) (Ro rr : ℝ) : ℂ :=
  -kk * Complex.sinh (kk * (Ro - rr))
    - Complex.cosh (kk * (Ro - rr)) / (rr : ℂ)
    - Complex.sinh (kk * (Ro - rr)) / (kk * (rr : ℂ) ^ 2)

private def sharpProfile'' (kk : ℂ) (Ro rr : ℝ) : ℂ :=
  (kk ^ 2 + 2 / (rr : ℂ) ^ 2) * sharpProfile kk Ro rr

private lemma sharpProfile_Ro (kk : ℂ) (Ro : ℝ) : sharpProfile kk Ro Ro = 1 := by
  simp [sharpProfile]

private lemma hasDerivAt_sharpArg (kk : ℂ) (Ro rr : ℝ) :
    HasDerivAt (fun ss : ℝ => kk * (Ro - ss)) (-kk) rr := by
  have h0 : HasDerivAt (fun ss : ℝ => (ss : ℂ)) 1 rr := by
    simpa using (hasDerivAt_id rr).ofReal_comp
  have h1 : HasDerivAt (fun ss : ℝ => (Ro : ℂ) - (ss : ℂ)) (-1 : ℂ) rr := by
    simpa using (hasDerivAt_const rr (Ro : ℂ)).fun_sub h0
  simpa [Complex.ofReal_sub] using h1.const_mul kk

private lemma hasDerivAt_sharpCosh (kk : ℂ) (Ro rr : ℝ) :
    HasDerivAt (fun ss : ℝ => Complex.cosh (kk * (Ro - ss)))
      (-kk * Complex.sinh (kk * (Ro - rr))) rr := by
  have h := (Complex.hasDerivAt_cosh (kk * (Ro - rr))).scomp rr (hasDerivAt_sharpArg kk Ro rr)
  simpa [Function.comp_def, smul_eq_mul] using h

private lemma hasDerivAt_sharpSinh (kk : ℂ) (Ro rr : ℝ) :
    HasDerivAt (fun ss : ℝ => Complex.sinh (kk * (Ro - ss)))
      (-kk * Complex.cosh (kk * (Ro - rr))) rr := by
  have h := (Complex.hasDerivAt_sinh (kk * (Ro - rr))).scomp rr (hasDerivAt_sharpArg kk Ro rr)
  simpa [Function.comp_def, smul_eq_mul] using h

private lemma hasDerivAt_sharpProfile {kk : ℂ} (hk0 : kk ≠ 0) (Ro : ℝ) {rr : ℝ} (hr : rr ≠ 0) :
    HasDerivAt (fun ss : ℝ => sharpProfile kk Ro ss) (sharpProfile' kk Ro rr) rr := by
  have hof : HasDerivAt (fun ss : ℝ => (ss : ℂ)) 1 rr := by
    simpa using (hasDerivAt_id rr).ofReal_comp
  have hden : HasDerivAt (fun ss : ℝ => kk * (ss : ℂ)) kk rr := by
    simpa using hof.const_mul kk
  have hrC : (rr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hden_ne : kk * (rr : ℂ) ≠ 0 := mul_ne_zero hk0 hrC
  have hsum := (hasDerivAt_sharpCosh kk Ro rr).fun_add
    ((hasDerivAt_sharpSinh kk Ro rr).fun_div hden hden_ne)
  refine hsum.congr_deriv ?_
  simp only [sharpProfile']
  field_simp
  ring

private lemma deriv_sharpProfile {kk : ℂ} (hk0 : kk ≠ 0) (Ro : ℝ) {rr : ℝ} (hr : rr ≠ 0) :
    deriv (fun ss : ℝ => sharpProfile kk Ro ss) rr = sharpProfile' kk Ro rr :=
  (hasDerivAt_sharpProfile hk0 Ro hr).deriv

private lemma hasDerivAt_sharpProfile' {kk : ℂ} (hk0 : kk ≠ 0) (Ro : ℝ) {rr : ℝ} (hr : rr ≠ 0) :
    HasDerivAt (fun ss : ℝ => sharpProfile' kk Ro ss) (sharpProfile'' kk Ro rr) rr := by
  have hof : HasDerivAt (fun ss : ℝ => (ss : ℂ)) 1 rr := by
    simpa using (hasDerivAt_id rr).ofReal_comp
  have hsq : HasDerivAt (fun ss : ℝ => (ss : ℂ) ^ 2) (2 * (rr : ℂ)) rr := by
    have h := hof.fun_mul hof
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ss => sq (ss : ℂ))).congr_deriv
      (by ring)
  have hden2 : HasDerivAt (fun ss : ℝ => kk * (ss : ℂ) ^ 2) (kk * (2 * (rr : ℂ))) rr :=
    hsq.const_mul kk
  have hrC : (rr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hden2_ne : kk * (rr : ℂ) ^ 2 ≠ 0 := mul_ne_zero hk0 (pow_ne_zero 2 hrC)
  have ht1 : HasDerivAt (fun ss : ℝ => -kk * Complex.sinh (kk * (Ro - ss)))
      (-kk * (-kk * Complex.cosh (kk * (Ro - rr)))) rr :=
    (hasDerivAt_sharpSinh kk Ro rr).const_mul (-kk)
  have ht2 := (hasDerivAt_sharpCosh kk Ro rr).fun_div hof hrC
  have ht3 := (hasDerivAt_sharpSinh kk Ro rr).fun_div hden2 hden2_ne
  have h := (ht1.fun_sub ht2).fun_sub ht3
  refine h.congr_deriv ?_
  simp only [sharpProfile'', sharpProfile]
  field_simp
  ring

private lemma continuousOn_sharpProfile'' {kk : ℂ} (hk0 : kk ≠ 0) {rd Ro : ℝ} (hd : 0 < rd) :
    ContinuousOn (fun rr : ℝ => sharpProfile'' kk Ro rr) (Icc rd Ro) := by
  have hne : ∀ rr ∈ Icc rd Ro, (rr : ℂ) ≠ 0 :=
    fun rr hrr => Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hd hrr.1))
  have hne2 : ∀ rr ∈ Icc rd Ro, (rr : ℂ) ^ 2 ≠ 0 :=
    fun rr hrr => pow_ne_zero 2 (hne rr hrr)
  have hnek : ∀ rr ∈ Icc rd Ro, kk * (rr : ℂ) ≠ 0 :=
    fun rr hrr => mul_ne_zero hk0 (hne rr hrr)
  have harg : Continuous (fun rr : ℝ => kk * (Ro - rr)) :=
    continuous_iff_continuousAt.mpr fun rr => (hasDerivAt_sharpArg kk Ro rr).continuousAt
  unfold sharpProfile'' sharpProfile
  refine ContinuousOn.mul ?_ ?_
  · exact continuousOn_const.add
      (continuousOn_const.div (Complex.continuous_ofReal.pow 2).continuousOn hne2)
  · exact (Complex.continuous_cosh.comp harg).continuousOn.add
      ((Complex.continuous_sinh.comp harg).continuousOn.div
        (continuous_const.mul Complex.continuous_ofReal).continuousOn hnek)

/-! ### The degree-one spherical harmonic `x + i y` -/

private def polyH : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1

private lemma polyFun_polyH (xx : E3) :
    polyFun polyH xx = (xx 0 : ℂ) + Complex.I * (xx 1 : ℂ) := by
  simp [polyFun, polyH]

private lemma basisVec_apply (ii jj : Fin 3) :
    basisVec ii jj = if jj = ii then (1 : ℝ) else 0 := by
  simp [basisVec, Pi.single_apply]

private def linComb (aa bb cc : ℂ) : E3 →L[ℝ] ℂ :=
  (EuclideanSpace.proj 0).smulRight aa + (EuclideanSpace.proj 1).smulRight bb +
    (EuclideanSpace.proj 2).smulRight cc

private lemma linComb_apply (aa bb cc : ℂ) (xx : E3) :
    linComb aa bb cc xx = (xx 0 : ℂ) * aa + (xx 1 : ℂ) * bb + (xx 2 : ℂ) * cc := by
  simp [linComb, Complex.real_smul]

private lemma rotD_linComb_zero (aa bb cc : ℂ) :
    rotD 0 (linComb aa bb cc) = linComb 0 cc (-bb) := by
  ext xx
  rw [rotD, (linComb aa bb cc).hasFDerivAt.fderiv]
  simp [linComb_apply, cross, basisVec_apply]
  ring

private lemma rotD_linComb_one (aa bb cc : ℂ) :
    rotD 1 (linComb aa bb cc) = linComb (-cc) 0 aa := by
  ext xx
  rw [rotD, (linComb aa bb cc).hasFDerivAt.fderiv]
  simp [linComb_apply, cross, basisVec_apply]
  ring

private lemma rotD_linComb_two (aa bb cc : ℂ) :
    rotD 2 (linComb aa bb cc) = linComb bb (-aa) 0 := by
  ext xx
  rw [rotD, (linComb aa bb cc).hasFDerivAt.fderiv]
  simp [linComb_apply, cross, basisVec_apply]
  ring

private lemma sphereLaplacian_polyH (xx : E3) :
    sphereLaplacian (polyFun polyH) xx = -(2 : ℂ) * polyFun polyH xx := by
  have hH : polyFun polyH = ⇑(linComb 1 Complex.I 0) := by
    ext yy
    simp [polyFun_polyH, linComb_apply]
    ring
  rw [hH, sphereLaplacian, Fin.sum_univ_three,
    rotD_linComb_zero, rotD_linComb_zero,
    rotD_linComb_one, rotD_linComb_one,
    rotD_linComb_two, rotD_linComb_two]
  simp only [linComb_apply]
  ring

private lemma isWeakSphereLaplacian_zero : IsWeakSphereLaplacian 0 0 := by
  intro FF _
  have h0 : (0 : L2S) =ᵐ[sphereMeasure] 0 := Lp.coeFn_zero ℂ 2 sphereMeasure
  have h1 : ∀ᵐ ww ∂sphereMeasure, (0 : L2S) ww * FF ww = 0 := by
    filter_upwards [h0] with ww hww
    rw [hww, Pi.zero_apply, zero_mul]
  have h2 : ∀ᵐ ww ∂sphereMeasure, (0 : L2S) ww * sphereLaplacian FF ww = 0 := by
    filter_upwards [h0] with ww hww
    rw [hww, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae h1, integral_congr_ae h2, integral_zero]

private lemma isWeakSphereLaplacian_smul {ff gg : L2S} (h : IsWeakSphereLaplacian ff gg)
    (cc : ℂ) : IsWeakSphereLaplacian (cc • ff) (cc • gg) := by
  intro FF hFF
  have h1 : ∀ᵐ ww ∂sphereMeasure, (cc • gg) ww * FF ww = cc * (gg ww * FF ww) := by
    filter_upwards [Lp.coeFn_smul cc gg] with ww hww
    rw [hww, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have h2 : ∀ᵐ ww ∂sphereMeasure, (cc • ff) ww * sphereLaplacian FF ww =
      cc * (ff ww * sphereLaplacian FF ww) := by
    filter_upwards [Lp.coeFn_smul cc ff] with ww hww
    rw [hww, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_congr_ae h1, integral_congr_ae h2, integral_const_mul, integral_const_mul, h FF hFF]

private lemma isWeakSphereLaplacian_harmonicOne :
    IsWeakSphereLaplacian harmonicOne (-(2 : ℂ) • harmonicOne) := by
  intro FF hFF
  have hG : ContDiff ℝ ∞ (polyFun polyH) := contDiff_polyFun polyH
  have hL : ∫ ww : S2, (-(2 : ℂ) • harmonicOne) ww * FF ww ∂sphereMeasure =
      ∫ ww : S2, sphereLaplacian (polyFun polyH) ww * FF ww ∂sphereMeasure := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (-(2 : ℂ)) harmonicOne, polyL2_coe polyH] with ww h1 h2
    change (-(2 : ℂ) • harmonicOne) ww * FF ww = sphereLaplacian (polyFun polyH) ww * FF ww
    rw [h1, Pi.smul_apply, smul_eq_mul, show harmonicOne ww = polyFun polyH ww from h2,
      sphereLaplacian_polyH]
  have hR : ∫ ww : S2, harmonicOne ww * sphereLaplacian FF ww ∂sphereMeasure =
      ∫ ww : S2, polyFun polyH ww * sphereLaplacian FF ww ∂sphereMeasure := by
    apply integral_congr_ae
    filter_upwards [polyL2_coe polyH] with ww h2
    rw [show harmonicOne ww = polyFun polyH ww from h2]
  rw [hL, hR]
  let Hc : E3 → ℂ := fun xx => conj (polyFun polyH xx)
  have hGc : ContDiff ℝ ∞ Hc := contDiff_conj hG
  have hlap_conj : ∀ xx, sphereLaplacian Hc xx = conj (sphereLaplacian (polyFun polyH) xx) := by
    intro xx
    simp only [sphereLaplacian, map_sum]
    refine Finset.sum_congr rfl fun ii _ => ?_
    have h1 : rotD ii Hc = fun yy => conj (rotD ii (polyFun polyH) yy) := by
      ext yy; exact rotD_conj ii hG yy
    rw [h1, rotD_conj ii (contDiff_rotD ii hG)]
  have hL' : ∫ ww : S2, sphereLaplacian (polyFun polyH) ww * FF ww ∂sphereMeasure =
      spherePair (sphereLaplacian Hc) FF := by
    simp only [spherePair]
    congr 1; ext ww
    rw [hlap_conj]
    simp
  have hR' : ∫ ww : S2, polyFun polyH ww * sphereLaplacian FF ww ∂sphereMeasure =
      spherePair Hc (sphereLaplacian FF) := by
    simp only [spherePair, Hc]
    congr 1; ext ww
    simp
  rw [hL', hR']
  calc spherePair (sphereLaplacian Hc) FF
      = -∑ ii, spherePair (rotD ii Hc) (rotD ii FF) := spherePair_laplacian hGc hFF
    _ = -∑ ii, conj (spherePair (rotD ii FF) (rotD ii Hc)) := by
        simp_rw [spherePair_conj]
    _ = conj (-∑ ii, spherePair (rotD ii FF) (rotD ii Hc)) := by
        rw [map_neg, map_sum]
    _ = conj (spherePair (sphereLaplacian FF) Hc) := by
        rw [spherePair_laplacian hFF hGc]
    _ = spherePair Hc (sphereLaplacian FF) := spherePair_conj _ _

private lemma polyFun_polyH_rotZ (tt : ℝ) (xx : E3) :
    polyFun polyH (rotZ tt xx) = Complex.exp (Complex.I * (tt : ℂ)) * polyFun polyH xx := by
  have h0 : (rotZ tt xx) 0 = Real.cos tt * xx 0 - Real.sin tt * xx 1 := by simp [rotZ]
  have h1 : (rotZ tt xx) 1 = Real.sin tt * xx 0 + Real.cos tt * xx 1 := by simp [rotZ]
  rw [polyFun_polyH, polyFun_polyH, h0, h1, mul_comm Complex.I (tt : ℂ), Complex.exp_mul_I]
  push_cast
  linear_combination -(Complex.sin (tt : ℂ) * (xx 1 : ℂ)) * Complex.I_sq

private lemma isAzimuthalMode_zero (mm : ℤ) : IsAzimuthalMode mm 0 := by
  intro tt
  have h0 : (0 : L2S) =ᵐ[sphereMeasure] 0 := Lp.coeFn_zero ℂ 2 sphereMeasure
  have h0' := (measurePreserving_rotS tt).quasiMeasurePreserving.ae_eq_comp h0
  filter_upwards [h0, h0'] with ww h1 h2
  simp only [Function.comp_apply, Pi.zero_apply] at h1 h2
  rw [h2, h1, mul_zero]

private lemma isAzimuthalMode_smul {mm : ℤ} {ff : L2S} (h : IsAzimuthalMode mm ff) (cc : ℂ) :
    IsAzimuthalMode mm (cc • ff) := by
  intro tt
  have h1 := Lp.coeFn_smul cc ff
  have h2 := (measurePreserving_rotS tt).quasiMeasurePreserving.ae_eq_comp h1
  filter_upwards [h tt, h1, h2] with ww hww h1w h2w
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h1w h2w
  rw [h2w, h1w, hww]
  ring

private lemma isAzimuthalMode_harmonicOne : IsAzimuthalMode 1 harmonicOne := by
  intro tt
  have hcoe : harmonicOne =ᵐ[sphereMeasure] fun ww : S2 => polyFun polyH ww := polyL2_coe polyH
  have hrot := (measurePreserving_rotS tt).quasiMeasurePreserving.ae_eq_comp hcoe
  filter_upwards [hcoe, hrot] with ww hww hww'
  dsimp only [Function.comp_apply] at hww'
  rw [hww', hww]
  simp only [Int.cast_one, mul_one]
  exact polyFun_polyH_rotZ tt ww

/-- The explicit solution is a mode in the sense of Theorem 5 with `m = 1` and constant `q`. -/
theorem sharp_isSkinMode {rd Ro : ℝ} (hd : 0 < rd) (hR : rd < Ro) {q0 : ℝ} {kk : ℂ}
    (hk : kk ^ 2 = Complex.I * q0) (hk0 : kk ≠ 0) :
    ∃ Y2 Lap ext : ℝ → L2S, ∃ Yh : ℕ → L2S,
      SkinMode rd Ro 1 (fun _ _ => q0) (fun rr => sharpProfile kk Ro rr • harmonicOne)
        (fun rr => deriv (fun ss : ℝ => sharpProfile kk Ro ss) rr • harmonicOne) Y2 Lap Yh ext := by
  let Y1 : ℝ → L2S := fun rr => deriv (fun ss : ℝ => sharpProfile kk Ro ss) rr • harmonicOne
  let Y2 : ℝ → L2S := fun rr => sharpProfile'' kk Ro rr • harmonicOne
  let Lap : ℝ → L2S := fun rr => sharpProfile kk Ro rr • (-(2 : ℂ) • harmonicOne)
  let Yh : ℕ → L2S := fun ll => if ll = 1 then harmonicOne else 0
  let ext : ℝ → L2S := fun rr => ((Ro / rr : ℝ) : ℂ) • harmonicOne
  have hY1_deriv : ∀ rr : ℝ, 0 < rr → HasDerivAt Y1 (Y2 rr) rr := by
    intro rr hrr
    have heq : Y1 =ᶠ[𝓝 rr] (fun ss => sharpProfile' kk Ro ss • harmonicOne) := by
      filter_upwards [Ioi_mem_nhds hrr] with ss hss
      simp only [Y1, deriv_sharpProfile hk0 Ro hss.ne']
    exact ((hasDerivAt_sharpProfile' hk0 Ro hrr.ne').smul_const harmonicOne).congr_of_eventuallyEq
      heq
  have hRo_pos : 0 < Ro := lt_trans hd hR
  refine ⟨Y2, Lap, ext, Yh, ?_⟩
  refine
    { rd_pos := hd
      rd_lt := hR
      mode_ne := one_ne_zero
      q_meas := fun _ => aestronglyMeasurable_const
      q_bdd := ⟨|q0|, Filter.Eventually.of_forall fun _ _ =>
        Filter.Eventually.of_forall fun _ => le_rfl⟩
      deriv1 := ?_
      ac := ?_
      deriv2 := Filter.Eventually.of_forall fun rr hrr => hY1_deriv rr (lt_trans hd hrr.1)
      laplacian := Filter.Eventually.of_forall fun rr _ =>
        isWeakSphereLaplacian_smul isWeakSphereLaplacian_harmonicOne (sharpProfile kk Ro rr)
      equation := ?_
      mode := fun rr _ => isAzimuthalMode_smul isAzimuthalMode_harmonicOne (sharpProfile kk Ro rr)
      harmonic := ?_
      harmonic_mode := ?_
      exterior := ?_
      matching := ?_
      matching_deriv := ?_ }
  · intro rr hrr
    have hr : rr ≠ 0 := (lt_of_lt_of_le hd hrr.1).ne'
    change HasDerivWithinAt (fun ss => sharpProfile kk Ro ss • harmonicOne) (Y1 rr) (Icc rd Ro) rr
    simp only [Y1, deriv_sharpProfile hk0 Ro hr]
    exact ((hasDerivAt_sharpProfile hk0 Ro hr).smul_const harmonicOne).hasDerivWithinAt
  · have hderiv : ∀ rr ∈ Icc rd Ro, HasDerivWithinAt Y1 (Y2 rr) (Icc rd Ro) rr :=
      fun rr hrr => (hY1_deriv rr (lt_of_lt_of_le hd hrr.1)).hasDerivWithinAt
    have hcont : ContinuousOn Y2 (Icc rd Ro) :=
      (continuousOn_sharpProfile'' hk0 hd).smul continuousOn_const
    obtain ⟨CC, hCC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    let KK : NNReal := ⟨max CC 0, le_max_right CC 0⟩
    have hlip : LipschitzOnWith KK Y1 (Icc rd Ro) :=
      (convex_Icc rd Ro).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hderiv
        (fun x hx => (hCC x hx).trans (le_max_left CC 0))
    rw [← Set.uIcc_of_le hR.le] at hlip
    exact hlip.absolutelyContinuousOnInterval
  · refine Filter.Eventually.of_forall fun rr _ => ?_
    have h1 := Lp.coeFn_smul (sharpProfile'' kk Ro rr) harmonicOne
    have h2 := Lp.coeFn_smul (sharpProfile kk Ro rr) (-(2 : ℂ) • harmonicOne)
    have h3 := Lp.coeFn_smul (-(2 : ℂ)) harmonicOne
    have h4 := Lp.coeFn_smul (sharpProfile kk Ro rr) harmonicOne
    filter_upwards [h1, h2, h3, h4] with ww h1w h2w h3w h4w
    simp only [Pi.smul_apply, smul_eq_mul] at h1w h2w h3w h4w
    change Y2 rr ww + ((rr ^ 2)⁻¹ : ℝ) * Lap rr ww =
      Complex.I * (q0 : ℂ) * (sharpProfile kk Ro rr • harmonicOne) ww
    simp only [Y2, Lap]
    rw [h1w, h2w, h3w, h4w]
    simp only [sharpProfile'', Complex.ofReal_inv, Complex.ofReal_pow, div_eq_mul_inv, hk]
    ring
  · intro ll
    by_cases hll : ll = 1
    · subst hll
      simp only [Yh, if_pos rfl]
      rw [show -(((1 : ℕ) : ℂ) * (((1 : ℕ) : ℂ) + 1)) = -(2 : ℂ) by norm_num]
      exact isWeakSphereLaplacian_harmonicOne
    · simp [Yh, hll, isWeakSphereLaplacian_zero]
  · intro ll
    by_cases hll : ll = 1
    · subst hll; simpa [Yh] using isAzimuthalMode_harmonicOne
    · simp [Yh, hll, isAzimuthalMode_zero]
  · intro rr _
    have hsum := hasSum_single (1 : ℕ)
      (f := fun ll => (((Ro / rr) ^ ll : ℝ) : ℂ) • Yh ll)
      (fun ll hll => by simp [Yh, hll])
    simpa [Yh, ext] using hsum
  · simp [ext, sharpProfile_Ro, hRo_pos.ne']
  · have hdiv : HasDerivAt (fun rr : ℝ => Ro / rr) (-(Ro⁻¹)) Ro := by
      have h := (hasDerivAt_const Ro Ro).fun_div (hasDerivAt_id Ro) hRo_pos.ne'
      refine h.congr_deriv ?_
      simp only [id_eq, zero_mul, zero_sub, mul_one, neg_div]
      rw [sq, ← div_div, div_self hRo_pos.ne', one_div]
    have hval : ((-(Ro⁻¹) : ℝ) : ℂ) = sharpProfile' kk Ro Ro := by
      simp [sharpProfile', div_eq_mul_inv]
    change HasDerivWithinAt ext (Y1 Ro) (Ici Ro) Ro
    simp only [Y1, deriv_sharpProfile hk0 Ro hRo_pos.ne', ← hval]
    exact (hdiv.ofReal_comp.smul_const harmonicOne).hasDerivWithinAt

/-! ### Nonvanishing of `harmonicOne` and sharpness of the exponential rate -/

private lemma norm_polyFun_polyH_sq (xx : E3) :
    ‖polyFun polyH xx‖ ^ 2 = (xx 0) ^ 2 + (xx 1) ^ 2 := by
  rw [Complex.sq_norm, polyFun_polyH, Complex.normSq_apply]
  simp
  ring

private lemma norm_polyFun_polyH_rotAxis0 (ww : S2) :
    ‖polyFun polyH (rotAxisS 0 (Real.pi / 2) ww)‖ ^ 2 =
      ((ww : E3) 0) ^ 2 + ((ww : E3) 2) ^ 2 := by
  rw [norm_polyFun_polyH_sq]
  simp [rotAxisS, rotAxis, Real.sin_pi_div_two, Real.cos_pi_div_two, cross, basisVec_apply]

private lemma norm_polyFun_polyH_rotAxis1 (ww : S2) :
    ‖polyFun polyH (rotAxisS 1 (Real.pi / 2) ww)‖ ^ 2 =
      ((ww : E3) 2) ^ 2 + ((ww : E3) 1) ^ 2 := by
  rw [norm_polyFun_polyH_sq]
  simp [rotAxisS, rotAxis, Real.sin_pi_div_two, Real.cos_pi_div_two, cross, basisVec_apply]

private lemma sphere_coord_sq_sum (ww : S2) :
    ((ww : E3) 0) ^ 2 + ((ww : E3) 1) ^ 2 + ((ww : E3) 2) ^ 2 = 1 := by
  have h1 : ‖(ww : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp ww.2
  have h2 : ‖(ww : E3)‖ ^ 2 = ∑ ii : Fin 3, ‖(ww : E3) ii‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq (ww : E3)
  rw [h1, one_pow, Fin.sum_univ_three] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  linarith

private lemma sphereMeasure_univ_pos : 0 < sphereMeasure Set.univ := by
  have hmem : basisVec 0 ∈ Metric.sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have h : ‖basisVec 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [basisVec_apply]
    nlinarith [norm_nonneg (basisVec 0)]
  exact isOpen_univ.measure_pos sphereMeasure ⟨⟨basisVec 0, hmem⟩, trivial⟩

private lemma harmonicOne_norm_pos : 0 < ‖harmonicOne‖ := by
  have hcont : Continuous (fun ww : S2 => ‖polyFun polyH ww‖ ^ 2) :=
    ((contDiff_polyFun polyH).continuous.comp continuous_subtype_val).norm.pow 2
  have hle1 : ∀ ww : S2, ‖‖polyFun polyH ww‖ ^ 2‖ ≤ (1 : ℝ) := by
    intro ww
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_polyFun_polyH_sq]
    nlinarith [sphere_coord_sq_sum ww, sq_nonneg ((ww : E3) 2)]
  have hint0 : Integrable (fun ww : S2 => ‖polyFun polyH ww‖ ^ 2) sphereMeasure :=
    (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hle1)
  have hcomp (ii : Fin 3) :
      ∫ ww : S2, ‖polyFun polyH (rotAxisS ii (Real.pi / 2) ww)‖ ^ 2 ∂sphereMeasure =
        ∫ ww : S2, ‖polyFun polyH ww‖ ^ 2 ∂sphereMeasure := by
    have hmp := measurePreserving_rotAxisS ii (Real.pi / 2)
    have h := integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hcont.aestronglyMeasurable)
    rw [hmp.map_eq] at h
    exact h.symm
  have hint_rot (ii : Fin 3) :
      Integrable (fun ww : S2 => ‖polyFun polyH (rotAxisS ii (Real.pi / 2) ww)‖ ^ 2)
        sphereMeasure := by
    have hmp := measurePreserving_rotAxisS ii (Real.pi / 2)
    exact (integrable_const (1 : ℝ)).mono'
      (hcont.aestronglyMeasurable.comp_measurable hmp.measurable)
      (Filter.Eventually.of_forall fun ww => hle1 _)
  have hsum :
      3 * ∫ ww : S2, ‖polyFun polyH ww‖ ^ 2 ∂sphereMeasure =
        ∫ _ : S2, (2 : ℝ) ∂sphereMeasure := by
    have h1 : (∫ ww : S2, ‖polyFun polyH ww‖ ^ 2 ∂sphereMeasure) +
        (∫ ww : S2, ‖polyFun polyH (rotAxisS 0 (Real.pi / 2) ww)‖ ^ 2 ∂sphereMeasure) +
        (∫ ww : S2, ‖polyFun polyH (rotAxisS 1 (Real.pi / 2) ww)‖ ^ 2 ∂sphereMeasure) =
        ∫ ww : S2, (2 : ℝ) ∂sphereMeasure := by
      have hint01 : Integrable
          (fun ww : S2 => ‖polyFun polyH ww‖ ^ 2 +
            ‖polyFun polyH (rotAxisS 0 (Real.pi / 2) ww)‖ ^ 2) sphereMeasure :=
        (hint0.add (hint_rot 0)).congr (Filter.Eventually.of_forall fun ww => Pi.add_apply _ _ ww)
      rw [← integral_add hint0 (hint_rot 0), ← integral_add hint01 (hint_rot 1)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ww => ?_)
      dsimp only
      rw [norm_polyFun_polyH_rotAxis0, norm_polyFun_polyH_rotAxis1, norm_polyFun_polyH_sq]
      linarith [sphere_coord_sq_sum ww]
    rw [hcomp 0, hcomp 1] at h1
    linarith
  have hsq : ‖harmonicOne‖ ^ 2 = ∫ ww : S2, ‖polyFun polyH ww‖ ^ 2 ∂sphereMeasure :=
    norm_polyL2_sq polyH
  have hreal_pos : 0 < sphereMeasure.real Set.univ :=
    ENNReal.toReal_pos sphereMeasure_univ_pos.ne' (measure_ne_top sphereMeasure Set.univ)
  rw [integral_const, smul_eq_mul] at hsum
  have hsq_pos : 0 < ‖harmonicOne‖ ^ 2 := by linarith
  by_contra h
  push_neg at h
  nlinarith [norm_nonneg harmonicOne]

private lemma norm_kk_sq {ee : ℝ} (hee : ee = 1 ∨ ee = -1) {kk : ℂ} {QQ : ℝ}
    (hQ : 0 < QQ) (hk : kk ^ 2 = Complex.I * (ee * QQ)) :
    ‖kk‖ ^ 2 = QQ := by
  have h2 := congr_arg norm hk
  rw [norm_pow, norm_mul, Complex.norm_I, one_mul] at h2
  rcases hee with rfl | rfl <;>
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ] at h2 <;>
    exact h2

private lemma norm_kk {ee : ℝ} (hee : ee = 1 ∨ ee = -1) {kk : ℂ} {QQ : ℝ}
    (hQ : 0 < QQ) (hk : kk ^ 2 = Complex.I * (ee * QQ)) :
    ‖kk‖ = Real.sqrt QQ := by
  rw [← norm_kk_sq hee hQ hk, Real.sqrt_sq (norm_nonneg _)]

private lemma two_mul_re_kk {ee : ℝ} (hee : ee = 1 ∨ ee = -1) {kk : ℂ} {QQ : ℝ}
    (hQ : 0 < QQ) (hk : kk ^ 2 = Complex.I * (ee * QQ) ∧ 0 < kk.re) :
    2 * kk.re = Real.sqrt (2 * QQ) := by
  have hnorm : ‖kk‖ ^ 2 = QQ := norm_kk_sq hee hQ hk.1
  have hre : kk.re ^ 2 - kk.im ^ 2 = 0 := by
    have h := congr_arg Complex.re hk.1
    rw [sq, Complex.mul_re] at h
    rcases hee with rfl | rfl <;> simp at h <;> nlinarith
  have hns : kk.re ^ 2 + kk.im ^ 2 = QQ := by
    have h := Complex.sq_norm kk
    rw [Complex.normSq_apply] at h
    nlinarith
  have hsq : (2 * kk.re) ^ 2 = 2 * QQ := by linarith
  rw [← hsq, Real.sqrt_sq (by linarith [hk.2])]

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun x hx =>
    le_trans (le_max_left b 0) (by
      rw [← Real.sqrt_sq (le_max_right b 0)]
      exact Real.sqrt_le_sqrt hx)⟩

private lemma sharpProfile_eq_exp_mul {kk : ℂ} (hk0 : kk ≠ 0) {rd : ℝ} (hr : rd ≠ 0) (Ro : ℝ) :
    sharpProfile kk Ro rd =
      (Complex.exp (kk * (Ro - rd)) / 2) *
        ((1 + Complex.exp (-2 * (kk * (Ro - rd)))) +
          (1 - Complex.exp (-2 * (kk * (Ro - rd)))) * kk⁻¹ / (rd : ℂ)) := by
  set z : ℂ := kk * (Ro - rd)
  have hexp : Complex.exp (-z) = Complex.exp z * Complex.exp (-2 * z) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hrC : (rd : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [sharpProfile, Complex.cosh, Complex.sinh]
  change (Complex.exp z + Complex.exp (-z)) / 2 +
      (Complex.exp z - Complex.exp (-z)) / 2 / (kk * (rd : ℂ)) = _
  rw [hexp]
  field_simp

private lemma sharpProfile'_eq_exp_mul {kk : ℂ} (hk0 : kk ≠ 0) {rd : ℝ} (hr : rd ≠ 0) (Ro : ℝ) :
    sharpProfile' kk Ro rd =
      (-kk) * (Complex.exp (kk * (Ro - rd)) / 2) *
        ((1 - Complex.exp (-2 * (kk * (Ro - rd)))) +
          (1 + Complex.exp (-2 * (kk * (Ro - rd)))) * kk⁻¹ / (rd : ℂ) +
          (1 - Complex.exp (-2 * (kk * (Ro - rd)))) * (kk⁻¹) ^ 2 / (rd : ℂ) ^ 2) := by
  set z : ℂ := kk * (Ro - rd)
  have hexp : Complex.exp (-z) = Complex.exp z * Complex.exp (-2 * z) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hrC : (rd : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [sharpProfile', Complex.cosh, Complex.sinh]
  change -kk * ((Complex.exp z - Complex.exp (-z)) / 2) -
      (Complex.exp z + Complex.exp (-z)) / 2 / (rd : ℂ) -
      (Complex.exp z - Complex.exp (-z)) / 2 / (kk * (rd : ℂ) ^ 2) = _
  rw [hexp]
  field_simp
  ring

/-- **Sharpness of the rate.** Along constant detunings `ε Q`, `Q → ∞`, the logarithm of the trace
product `‖y(rd)‖ ‖y'(rd)‖ / ‖y(Ro)‖²` divided by `√(2Q) (Ro - rd)` tends to `1`. -/
theorem sharp_rate {rd Ro : ℝ} (hd : 0 < rd) (hR : rd < Ro) {ee : ℝ} (hee : ee = 1 ∨ ee = -1)
    (kk : ℝ → ℂ) (hk : ∀ QQ, 0 < QQ → kk QQ ^ 2 = Complex.I * (ee * QQ) ∧ 0 < (kk QQ).re) :
    Tendsto (fun QQ : ℝ => Real.log (‖sharpProfile (kk QQ) Ro rd • harmonicOne‖
        * ‖deriv (fun ss : ℝ => sharpProfile (kk QQ) Ro ss) rd • harmonicOne‖
        / ‖sharpProfile (kk QQ) Ro Ro • harmonicOne‖ ^ 2)
      / (Real.sqrt (2 * QQ) * (Ro - rd))) atTop (𝓝 1) := by
  have hL_pos : 0 < Ro - rd := sub_pos.mpr hR
  have hY_ne : ‖harmonicOne‖ ≠ 0 := harmonicOne_norm_pos.ne'
  have h2Q : Tendsto (fun QQ : ℝ => 2 * QQ) atTop atTop :=
    tendsto_id.const_mul_atTop zero_lt_two
  have hD_atTop : Tendsto (fun QQ : ℝ => Real.sqrt (2 * QQ) * (Ro - rd)) atTop atTop :=
    (tendsto_sqrt_atTop.comp h2Q).atTop_mul_const hL_pos
  have hD_inv : Tendsto (fun QQ : ℝ => (Real.sqrt (2 * QQ) * (Ro - rd))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hD_atTop
  let ww : ℝ → ℂ := fun QQ => Complex.exp (-2 * (kk QQ * (Ro - rd)))
  let AA : ℝ → ℂ := fun QQ => (1 + ww QQ) + (1 - ww QQ) * (kk QQ)⁻¹ / (rd : ℂ)
  let BB : ℝ → ℂ := fun QQ =>
    (1 - ww QQ) + (1 + ww QQ) * (kk QQ)⁻¹ / (rd : ℂ) +
      (1 - ww QQ) * ((kk QQ)⁻¹) ^ 2 / (rd : ℂ) ^ 2
  have hww : Tendsto ww atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun QQ : ℝ => Real.exp (-(Real.sqrt (2 * QQ) * (Ro - rd))))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hD_atTop)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with QQ hQ
    simp only [ww, Complex.norm_exp]
    congr 1
    have hz : kk QQ * (Ro - rd) = kk QQ * ((Ro - rd : ℝ) : ℂ) := by simp [Complex.ofReal_sub]
    rw [hz]
    have h1 : (-2 * (kk QQ * ((Ro - rd : ℝ) : ℂ))).re = -(2 * (kk QQ).re * (Ro - rd)) := by
      simp [Complex.mul_re]
      ring
    rw [h1, two_mul_re_kk hee hQ (hk QQ hQ)]
  have hkinv : Tendsto (fun QQ : ℝ => (kk QQ)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun QQ : ℝ => (Real.sqrt QQ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with QQ hQ
    rw [norm_inv, norm_kk hee hQ (hk QQ hQ).1]
  have hAA : Tendsto AA atTop (𝓝 1) := by
    have h1 : Tendsto (fun QQ => 1 + ww QQ) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hww
    have h2 : Tendsto (fun QQ => (1 - ww QQ) * (kk QQ)⁻¹ / (rd : ℂ)) atTop
        (𝓝 ((1 - 0) * 0 / (rd : ℂ))) :=
      ((tendsto_const_nhds.sub hww).mul hkinv).div_const (rd : ℂ)
    simpa [AA] using h1.add h2
  have hBB : Tendsto BB atTop (𝓝 1) := by
    have h1 : Tendsto (fun QQ => 1 - ww QQ) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hww
    have h2 : Tendsto (fun QQ => (1 + ww QQ) * (kk QQ)⁻¹ / (rd : ℂ)) atTop
        (𝓝 ((1 + 0) * 0 / (rd : ℂ))) :=
      ((tendsto_const_nhds.add hww).mul hkinv).div_const (rd : ℂ)
    have h3 : Tendsto (fun QQ => (1 - ww QQ) * ((kk QQ)⁻¹) ^ 2 / (rd : ℂ) ^ 2) atTop
        (𝓝 ((1 - 0) * (0 : ℂ) ^ 2 / (rd : ℂ) ^ 2)) :=
      ((tendsto_const_nhds.sub hww).mul (hkinv.pow 2)).div_const ((rd : ℂ) ^ 2)
    simpa [BB] using (h1.add h2).add h3
  have hAB_norm : Tendsto (fun QQ : ℝ => ‖AA QQ‖ * ‖BB QQ‖) atTop (𝓝 1) := by
    simpa using hAA.norm.mul hBB.norm
  have hAB_log : Tendsto (fun QQ : ℝ => Real.log (‖AA QQ‖ * ‖BB QQ‖)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hAB_norm
  have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hTerm2a : Tendsto
      (fun QQ : ℝ => (Real.log (Real.sqrt QQ) / Real.sqrt QQ) / (Real.sqrt 2 * (Ro - rd)))
      atTop (𝓝 0) := by
    simpa using (hlog_div.comp tendsto_sqrt_atTop).div_const (Real.sqrt 2 * (Ro - rd))
  have hTerm2b : Tendsto (fun QQ : ℝ => Real.log 4 / (Real.sqrt (2 * QQ) * (Ro - rd)))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hD_inv.const_mul (Real.log 4)
  have hTerm3 : Tendsto (fun QQ : ℝ => Real.log (‖AA QQ‖ * ‖BB QQ‖) /
      (Real.sqrt (2 * QQ) * (Ro - rd))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hAB_log.mul hD_inv
  have hlim : Tendsto (fun QQ : ℝ =>
      1 + (Real.log (Real.sqrt QQ) / Real.sqrt QQ) / (Real.sqrt 2 * (Ro - rd))
        - Real.log 4 / (Real.sqrt (2 * QQ) * (Ro - rd))
        + Real.log (‖AA QQ‖ * ‖BB QQ‖) / (Real.sqrt (2 * QQ) * (Ro - rd)))
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds.add hTerm2a).sub hTerm2b).add hTerm3
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    hAB_norm.eventually (Ioi_mem_nhds zero_lt_one)] with QQ hQ hAB_pos
  have hkQ := hk QQ hQ
  have hk0 : kk QQ ≠ 0 := fun h => by rw [h] at hkQ; simp at hkQ
  have hnormk : ‖kk QQ‖ = Real.sqrt QQ := norm_kk hee hQ hkQ.1
  have h2re : 2 * (kk QQ).re = Real.sqrt (2 * QQ) := two_mul_re_kk hee hQ hkQ
  have hre_z : (kk QQ * (Ro - rd)).re = (kk QQ).re * (Ro - rd) := by
    have hz : kk QQ * (Ro - rd) = kk QQ * ((Ro - rd : ℝ) : ℂ) := by simp [Complex.ofReal_sub]
    rw [hz, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnorm_p : ‖sharpProfile (kk QQ) Ro rd‖ =
      Real.exp ((kk QQ).re * (Ro - rd)) / 2 * ‖AA QQ‖ := by
    rw [sharpProfile_eq_exp_mul hk0 hd.ne' Ro, norm_mul, norm_div, Complex.norm_exp, hre_z]
    simp [AA, ww]
  have hnorm_p' : ‖sharpProfile' (kk QQ) Ro rd‖ =
      Real.sqrt QQ * (Real.exp ((kk QQ).re * (Ro - rd)) / 2) * ‖BB QQ‖ := by
    rw [sharpProfile'_eq_exp_mul hk0 hd.ne' Ro, norm_mul, norm_mul, norm_neg, hnormk,
      norm_div, Complex.norm_exp, hre_z]
    simp [BB, ww]
  have hprod : ‖sharpProfile (kk QQ) Ro rd‖ * ‖sharpProfile' (kk QQ) Ro rd‖ =
      Real.exp (Real.sqrt (2 * QQ) * (Ro - rd)) * (Real.sqrt QQ / 4 * (‖AA QQ‖ * ‖BB QQ‖)) := by
    rw [hnorm_p, hnorm_p']
    have hexp2 : Real.exp ((kk QQ).re * (Ro - rd)) * Real.exp ((kk QQ).re * (Ro - rd)) =
        Real.exp (Real.sqrt (2 * QQ) * (Ro - rd)) := by
      rw [← Real.exp_add, ← add_mul, ← two_mul, h2re]
    calc (Real.exp ((kk QQ).re * (Ro - rd)) / 2 * ‖AA QQ‖) *
          (Real.sqrt QQ * (Real.exp ((kk QQ).re * (Ro - rd)) / 2) * ‖BB QQ‖)
        = (Real.exp ((kk QQ).re * (Ro - rd)) * Real.exp ((kk QQ).re * (Ro - rd))) *
            (Real.sqrt QQ / 4 * (‖AA QQ‖ * ‖BB QQ‖)) := by ring
      _ = Real.exp (Real.sqrt (2 * QQ) * (Ro - rd)) *
            (Real.sqrt QQ / 4 * (‖AA QQ‖ * ‖BB QQ‖)) := by rw [hexp2]
  rw [deriv_sharpProfile hk0 Ro hd.ne', sharpProfile_Ro, one_smul, norm_smul, norm_smul]
  have hquot : ‖sharpProfile (kk QQ) Ro rd‖ * ‖harmonicOne‖ *
      (‖sharpProfile' (kk QQ) Ro rd‖ * ‖harmonicOne‖) / ‖harmonicOne‖ ^ 2 =
      ‖sharpProfile (kk QQ) Ro rd‖ * ‖sharpProfile' (kk QQ) Ro rd‖ := by
    field_simp
  rw [hquot, hprod]
  have hsqrtQ_pos : 0 < Real.sqrt QQ := Real.sqrt_pos.mpr hQ
  have hlog : Real.log (Real.exp (Real.sqrt (2 * QQ) * (Ro - rd)) *
        (Real.sqrt QQ / 4 * (‖AA QQ‖ * ‖BB QQ‖))) =
      Real.sqrt (2 * QQ) * (Ro - rd) + Real.log (Real.sqrt QQ) - Real.log 4 +
        Real.log (‖AA QQ‖ * ‖BB QQ‖) := by
    rw [Real.log_mul (Real.exp_pos _).ne'
          (mul_ne_zero (div_ne_zero hsqrtQ_pos.ne' (by norm_num)) hAB_pos.ne'),
      Real.log_exp,
      Real.log_mul (div_ne_zero hsqrtQ_pos.ne' (by norm_num)) hAB_pos.ne',
      Real.log_div hsqrtQ_pos.ne' (by norm_num)]
    ring
  rw [hlog]
  have hL_ne : Ro - rd ≠ 0 := hL_pos.ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqrtQ_ne : Real.sqrt QQ ≠ 0 := hsqrtQ_pos.ne'
  have hsqrt2Q : Real.sqrt (2 * QQ) = Real.sqrt 2 * Real.sqrt QQ := Real.sqrt_mul zero_le_two QQ
  rw [hsqrt2Q]
  field_simp

end DynamoLaws
