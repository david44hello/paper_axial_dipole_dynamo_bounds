-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Sphere.Gap
public import DynamoLaws.Skin.ODE

/-!
# Theorem 5: no amplification and exponential skin attenuation in a sheared shell
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace

/-! ### Pairings of absolutely continuous curves -/

theorem ac_norm_sq {HH : Type*} [NormedAddCommGroup HH] {ff : ℝ → HH} {aa bb : ℝ}
    (hf : AbsolutelyContinuousOnInterval ff aa bb) :
    AbsolutelyContinuousOnInterval (fun xx => ‖ff xx‖ ^ 2) aa bb := by
  have h1 : AbsolutelyContinuousOnInterval (fun xx => ‖ff xx‖) aa bb :=
    LipschitzWith.comp_absolutelyContinuousOnInterval lipschitzWith_one_norm hf
  simpa [sq] using h1.fun_mul h1

variable {HH : Type*} [NormedAddCommGroup HH] [InnerProductSpace ℂ HH]

theorem ac_re_inner {ff gg : ℝ → HH} {aa bb : ℝ} (hf : AbsolutelyContinuousOnInterval ff aa bb)
    (hg : AbsolutelyContinuousOnInterval gg aa bb) :
    AbsolutelyContinuousOnInterval (fun xx => (⟪ff xx, gg xx⟫_ℂ).re) aa bb := by
  have h1 := (ac_norm_sq (hf.fun_add hg)).fun_sub (ac_norm_sq (hf.fun_sub hg))
  have h2 := h1.const_mul (1 / 4 : ℝ)
  convert h2 using 2 with xx
  have e1 := norm_add_sq (𝕜 := ℂ) (ff xx) (gg xx)
  have e2 := norm_sub_sq (𝕜 := ℂ) (ff xx) (gg xx)
  simp only [RCLike.re_eq_complex_re] at e1 e2
  rw [e1, e2]; ring

theorem ac_im_inner {ff gg : ℝ → HH} {aa bb : ℝ} (hf : AbsolutelyContinuousOnInterval ff aa bb)
    (hg : AbsolutelyContinuousOnInterval gg aa bb) :
    AbsolutelyContinuousOnInterval (fun xx => (⟪ff xx, gg xx⟫_ℂ).im) aa bb := by
  have h1 := ac_re_inner (hf.const_smul Complex.I) hg
  convert h1 using 2 with xx
  rw [inner_smul_left]; simp

theorem inner_eq_integral (ff gg : L2S) :
    ⟪ff, gg⟫_ℂ = ∫ ww, conj (ff ww) * gg ww ∂sphereMeasure := by
  rw [MeasureTheory.L2.inner_def]
  congr 1; ext ww; rw [RCLike.inner_apply, mul_comm]

theorem skinJ_eq (YY Y1 : ℝ → L2S) (rr : ℝ) : skinJ YY Y1 rr = (⟪YY rr, Y1 rr⟫_ℂ).im := by
  rw [skinJ, inner_eq_integral]

theorem skinA_eq (YY : ℝ → L2S) (rr : ℝ) : skinA YY rr = ‖YY rr‖ := by
  rw [skinA, skinE, Real.sqrt_sq (norm_nonneg _)]

namespace SkinMode

variable {rd Ro : ℝ} {mm : ℤ} {qq : ℝ → S2 → ℝ} {YY Y1 Y2 Lap : ℝ → L2S} {Yh : ℕ → L2S}
  {ext : ℝ → L2S}

/-! ### The outer boundary -/

theorem harmonic_orthogonal (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) {l1 l2 : ℕ}
    (hne : l1 ≠ l2) : ⟪Yh l1, Yh l2⟫_ℂ = 0 := by
  have h := weakLaplacian_symm (hS.harmonic l1) (hS.harmonic l2)
  rw [inner_smul_right, inner_smul_left] at h
  have hc : conj (-((l1 : ℂ) * (l1 + 1))) = -((l1 : ℂ) * (l1 + 1)) := by simp
  rw [hc] at h
  have h2 : ((l1 : ℂ) * (l1 + 1) - (l2 : ℂ) * (l2 + 1)) * ⟪Yh l1, Yh l2⟫_ℂ = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exfalso
    have h4 : (l1 : ℤ) * (l1 + 1) = (l2 : ℤ) * (l2 + 1) := by
      have : ((l1 : ℂ) * (l1 + 1)) = (l2 : ℂ) * (l2 + 1) := by linear_combination h3
      exact_mod_cast this
    apply hne
    rcases lt_trichotomy l1 l2 with h5 | h5 | h5
    · exfalso; have : (l1 : ℤ) + 1 ≤ l2 := by exact_mod_cast h5
      nlinarith [Int.natCast_nonneg l1]
    · exact h5
    · exfalso; have : (l2 : ℤ) + 1 ≤ l1 := by exact_mod_cast h5
      nlinarith [Int.natCast_nonneg l2]
  · exact h3

theorem le_degree (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) {ll : ℕ} (hl : Yh ll ≠ 0) :
    |(mm : ℝ)| ≤ ll := by
  have h := weakLaplacian_mode_gap (hS.harmonic_mode ll) (hS.harmonic ll)
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K] at h
  have hpos : 0 < ‖Yh ll‖ ^ 2 := by positivity
  have e1 : (-((ll : ℂ) * (ll + 1)) * ((‖Yh ll‖ : ℂ)) ^ 2).re
      = -((ll : ℝ) * (ll + 1) * ‖Yh ll‖ ^ 2) := by
    have : -((ll : ℂ) * (ll + 1)) * ((‖Yh ll‖ : ℂ)) ^ 2
        = ((-((ll : ℝ) * (ll + 1) * ‖Yh ll‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have h1 : -((ll : ℝ) * (ll + 1) * ‖Yh ll‖ ^ 2)
      ≤ -(|(mm : ℝ)| * (|(mm : ℝ)| + 1) * ‖Yh ll‖ ^ 2) := by rw [← e1]; exact h
  have h2 : |(mm : ℝ)| * (|(mm : ℝ)| + 1) ≤ (ll : ℝ) * (ll + 1) := by
    have := neg_le_neg_iff.1 h1
    exact le_of_mul_le_mul_right this hpos
  by_contra hcon
  push Not at hcon
  nlinarith [abs_nonneg (mm : ℝ), (Nat.cast_nonneg ll : (0 : ℝ) ≤ ll)]

theorem inner_ext (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) (ll : ℕ) {rr : ℝ}
    (hr : Ro ≤ rr) :
    ⟪Yh ll, ext rr⟫_ℂ = (((Ro / rr) ^ ll * ‖Yh ll‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := (hS.exterior rr hr).mapL (innerSL ℂ (Yh ll))
  have h2 : HasSum (fun kk => innerSL ℂ (Yh ll) ((((Ro / rr) ^ kk : ℝ) : ℂ) • Yh kk))
      (innerSL ℂ (Yh ll) ((((Ro / rr) ^ ll : ℝ) : ℂ) • Yh ll)) := by
    apply hasSum_single
    intro kk hk
    simp only [innerSL_apply_apply, inner_smul_right, hS.harmonic_orthogonal hk.symm, mul_zero]
  have h3 := h1.unique h2
  simp only [innerSL_apply_apply, inner_smul_right, inner_self_eq_norm_sq_to_K] at h3
  rw [h3]; push_cast; rfl

theorem inner_Yh_Y1 (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) (ll : ℕ) :
    ⟪Yh ll, Y1 Ro⟫_ℂ = ((-(ll / Ro) * ‖Yh ll‖ ^ 2 : ℝ) : ℂ) := by
  have hR : 0 < Ro := hS.rd_pos.trans hS.rd_lt
  have h1 : HasDerivWithinAt (fun rr => innerSL ℂ (Yh ll) (ext rr)) (innerSL ℂ (Yh ll) (Y1 Ro))
      (Ici Ro) Ro :=
    ((innerSL ℂ (Yh ll)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt Ro hS.matching_deriv
  have h2 : HasDerivWithinAt (fun rr : ℝ => (((Ro / rr) ^ ll * ‖Yh ll‖ ^ 2 : ℝ) : ℂ))
      ((-(ll / Ro) * ‖Yh ll‖ ^ 2 : ℝ) : ℂ) (Ici Ro) Ro := by
    apply HasDerivWithinAt.ofReal_comp
    apply HasDerivWithinAt.mul_const
    have h3 := ((hasDerivAt_const Ro Ro).div (hasDerivAt_id Ro) hR.ne').pow ll
    refine (h3.congr_deriv ?_).hasDerivWithinAt
    simp only [Pi.div_apply, id_eq, div_self hR.ne', one_pow, mul_one, zero_mul, zero_sub]
    field_simp
  have h4 := h2.congr (f₁ := fun rr => innerSL ℂ (Yh ll) (ext rr))
    (fun rr hr => hS.inner_ext ll hr) (hS.inner_ext ll le_rfl)
  exact (uniqueDiffWithinAt_Ici Ro).eq_deriv _ h1 h4

/-- The trace of the exterior field: `⟪y(R), y'(R)⟫` is real and at most `-(|m|/R) ‖y(R)‖²`. -/
theorem boundary (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) :
    (⟪YY Ro, Y1 Ro⟫_ℂ).im = 0 ∧
      (⟪YY Ro, Y1 Ro⟫_ℂ).re ≤ -(|(mm : ℝ)| / Ro) * ‖YY Ro‖ ^ 2 := by
  have hR : 0 < Ro := hS.rd_pos.trans hS.rd_lt
  have hsum : HasSum Yh (YY Ro) := by
    have := hS.exterior Ro le_rfl
    simpa [div_self hR.ne', hS.matching] using this
  have hconj : ∀ hh : L2S, HasSum (fun ll => ⟪Yh ll, hh⟫_ℂ) ⟪YY Ro, hh⟫_ℂ := by
    intro hh
    have h1 := hsum.mapL (innerSL ℂ hh)
    have h2 := h1.mapL (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    simpa only [innerSL_apply_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      inner_conj_symm] using h2
  have hY1 := hconj (Y1 Ro)
  simp only [hS.inner_Yh_Y1] at hY1
  have hY0 := hconj (YY Ro)
  have e0 : ∀ ll, ⟪Yh ll, YY Ro⟫_ℂ = ((‖Yh ll‖ ^ 2 : ℝ) : ℂ) := by
    intro ll
    rw [← hS.matching, hS.inner_ext ll le_rfl, div_self hR.ne', one_pow, one_mul]
  simp only [e0, inner_self_eq_norm_sq_to_K] at hY0
  have r1 := Complex.hasSum_re hY1
  have i1 := Complex.hasSum_im hY1
  have r0 := Complex.hasSum_re hY0
  simp only [Complex.ofReal_re, Complex.ofReal_im] at r1 i1 r0
  have e2 : (((‖YY Ro‖ : ℂ)) ^ 2).re = ‖YY Ro‖ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have r0' : HasSum (fun ll => ‖Yh ll‖ ^ 2) (‖YY Ro‖ ^ 2) := by
    rw [← e2]; exact r0
  refine ⟨i1.unique hasSum_zero, hasSum_le (fun ll => ?_) r1 (r0'.mul_left _)⟩
  by_cases hz : Yh ll = 0
  · simp [hz]
  · have := hS.le_degree hz
    have h3 : |(mm : ℝ)| / Ro ≤ ll / Ro := by gcongr
    nlinarith [sq_nonneg ‖Yh ll‖]

/-! ### The radial ordinary differential inequalities -/

theorem ac_YY (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) :
    AbsolutelyContinuousOnInterval YY rd Ro :=
  ac_of_hasDerivWithinAt hS.rd_lt.le hS.deriv1
    (by simpa [uIcc_of_le hS.rd_lt.le] using hS.ac.continuousOn)

/-- For almost every radius: the derivative of `⟪y, y'⟫`, with real part at least
`‖y'‖² + |m|(|m|+1) r⁻² ‖y‖²` and imaginary part `∮ q |y|²`. -/
theorem deriv_inner (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) :
    ∀ᵐ rr, rr ∈ Ioo rd Ro → ∃ zz : ℂ,
      HasDerivAt (fun ss => ⟪YY ss, Y1 ss⟫_ℂ) zz rr ∧
      ‖Y1 rr‖ ^ 2 + |(mm : ℝ)| * (|(mm : ℝ)| + 1) / rr ^ 2 * ‖YY rr‖ ^ 2 ≤ zz.re ∧
      zz.im = ∫ ww, qq rr ww * ‖YY rr ww‖ ^ 2 ∂sphereMeasure := by
  filter_upwards [hS.deriv2, hS.laplacian, hS.equation] with rr h1 h2 h3 h4
  have h4' := Ioo_subset_Icc_self h4
  have hr0 : 0 < rr := hS.rd_pos.trans h4.1
  have d0 : HasDerivAt YY (Y1 rr) rr := (hS.deriv1 rr h4').hasDerivAt (Icc_mem_nhds h4.1 h4.2)
  have hL := weakLaplacian_mode_gap (hS.mode rr h4') (h2 h4)
  have hL0 := (weakLaplacian_inner (h2 h4)).1
  have hinv : 0 < (rr ^ 2)⁻¹ := by positivity
  -- the pairing with the equation
  have hq : ⟪YY rr, Y2 rr⟫_ℂ = -(((rr ^ 2)⁻¹ : ℝ) : ℂ) * ⟪YY rr, Lap rr⟫_ℂ
      + Complex.I * ((∫ ww, qq rr ww * ‖YY rr ww‖ ^ 2 ∂sphereMeasure : ℝ) : ℂ) := by
    have e1 : ⟪YY rr, Y2 rr + (((rr ^ 2)⁻¹ : ℝ) : ℂ) • Lap rr⟫_ℂ
        = Complex.I * ((∫ ww, qq rr ww * ‖YY rr ww‖ ^ 2 ∂sphereMeasure : ℝ) : ℂ) := by
      rw [inner_eq_integral, ← integral_complex_ofReal, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [h3 h4, Lp.coeFn_add (Y2 rr) ((((rr ^ 2)⁻¹ : ℝ) : ℂ) • Lap rr),
        Lp.coeFn_smul (((rr ^ 2)⁻¹ : ℝ) : ℂ) (Lap rr)] with ww a1 a2 a3
      rw [a2, Pi.add_apply, a3, Pi.smul_apply, smul_eq_mul, a1]
      have : conj (YY rr ww) * YY rr ww = ((‖YY rr ww‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      push_cast at this ⊢
      linear_combination (Complex.I * (qq rr ww : ℂ)) * this
    rw [inner_add_right, inner_smul_right] at e1
    linear_combination e1
  have haux : ∀ (cc kk nn : ℝ) (LL : ℂ),
      (-(cc : ℂ) * LL + Complex.I * (kk : ℂ) + (nn : ℂ)).re = -cc * LL.re + nn ∧
      (-(cc : ℂ) * LL + Complex.I * (kk : ℂ) + (nn : ℂ)).im = -cc * LL.im + kk := by
    intro cc kk nn LL; constructor <;> simp
  have hzz : ⟪YY rr, Y2 rr⟫_ℂ + ⟪Y1 rr, Y1 rr⟫_ℂ = -(((rr ^ 2)⁻¹ : ℝ) : ℂ) * ⟪YY rr, Lap rr⟫_ℂ
      + Complex.I * ((∫ ww, qq rr ww * ‖YY rr ww‖ ^ 2 ∂sphereMeasure : ℝ) : ℂ)
      + ((‖Y1 rr‖ ^ 2 : ℝ) : ℂ) := by
    rw [hq, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  refine ⟨_, d0.inner ℂ (h1 h4), ?_, ?_⟩
  · rw [hzz, (haux _ _ _ _).1, div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left hL hinv.le]
  · rw [hzz, (haux _ _ _ _).2, hL0]; ring

theorem ac_YY1 (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) :
    AbsolutelyContinuousOnInterval (fun rr => (⟪YY rr, Y1 rr⟫_ℂ).re) rd Ro :=
  ac_re_inner hS.ac_YY hS.ac

theorem mem_Icc_left (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) : rd ∈ Icc rd Ro :=
  left_mem_Icc.2 hS.rd_lt.le

theorem mem_Icc_right (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) : Ro ∈ Icc rd Ro :=
  right_mem_Icc.2 hS.rd_lt.le

/-- `Re ⟪y, y'⟫` is monotone in the radius and nonpositive. -/
theorem re_inner_mono (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) :
    MonotoneOn (fun rr => (⟪YY rr, Y1 rr⟫_ℂ).re) (Icc rd Ro) := by
  apply monotoneOn_of_ac_deriv_nonneg hS.rd_lt.le hS.ac_YY1
  filter_upwards [hS.deriv_inner] with rr h1 h2
  obtain ⟨zz, hz, hz1, -⟩ := h1 h2
  have h3 : HasDerivAt (fun ss => (⟪YY ss, Y1 ss⟫_ℂ).re) zz.re rr :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt rr hz
  rw [h3.deriv]
  have : 0 < rr := hS.rd_pos.trans h2.1
  exact le_trans (by positivity) hz1

theorem re_inner_nonpos (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) {rr : ℝ}
    (hr : rr ∈ Icc rd Ro) : (⟪YY rr, Y1 rr⟫_ℂ).re ≤ 0 := by
  have hR : 0 < Ro := hS.rd_pos.trans hS.rd_lt
  refine (hS.re_inner_mono hr hS.mem_Icc_right hr.2).trans (hS.boundary.2.trans ?_)
  have : 0 ≤ |(mm : ℝ)| / Ro * ‖YY Ro‖ ^ 2 := by positivity
  linarith

theorem hasDeriv_E (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) {rr : ℝ}
    (hr : rr ∈ Icc rd Ro) :
    HasDerivWithinAt (skinE YY) (2 * (⟪YY rr, Y1 rr⟫_ℂ).re) (Icc rd Ro) rr := by
  have h1 := (hS.deriv1 rr hr).inner ℂ (hS.deriv1 rr hr)
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt rr h1
  have e1 : skinE YY = Complex.reCLM ∘ fun ss => ⟪YY ss, YY ss⟫_ℂ := by
    ext ss
    have := inner_self_eq_norm_sq (𝕜 := ℂ) (YY ss)
    simpa [skinE] using this.symm
  rw [e1]
  refine h2.congr_deriv ?_
  have : (⟪Y1 rr, YY rr⟫_ℂ).re = (⟪YY rr, Y1 rr⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  simp only [Complex.reCLM_apply, Complex.add_re, this]; ring

theorem E_antitone (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) :
    AntitoneOn (skinE YY) (Icc rd Ro) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc rd Ro)
  · exact fun rr h => (hS.hasDeriv_E h).continuousWithinAt
  · intro rr h
    rw [interior_Icc] at h
    exact ((hS.hasDeriv_E (Ioo_subset_Icc_self h)).hasDerivAt
      (Icc_mem_nhds h.1 h.2)).differentiableAt.differentiableWithinAt
  · intro rr h
    rw [interior_Icc] at h
    have h' := Ioo_subset_Icc_self h
    rw [((hS.hasDeriv_E h').hasDerivAt (Icc_mem_nhds h.1 h.2)).deriv]
    linarith [hS.re_inner_nonpos h']

/-- Cauchy–Schwarz: `(Re ⟪y,y'⟫)² + (Im ⟪y,y'⟫)² ≤ ‖y‖² ‖y'‖²`. -/
theorem _root_.DynamoLaws.sq_add_sq_inner_le {VV : Type*} [NormedAddCommGroup VV]
    [InnerProductSpace ℂ VV] (uu vv : VV) :
    (⟪uu, vv⟫_ℂ).re ^ 2 + (⟪uu, vv⟫_ℂ).im ^ 2 ≤ ‖uu‖ ^ 2 * ‖vv‖ ^ 2 := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) uu vv
  have h2 : (⟪uu, vv⟫_ℂ).re ^ 2 + (⟪uu, vv⟫_ℂ).im ^ 2 = ‖⟪uu, vv⟫_ℂ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

theorem hasDeriv_A (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) {rr : ℝ}
    (hr : rr ∈ Icc rd Ro) (hA : 0 < skinA YY rr) :
    HasDerivWithinAt (skinA YY) ((⟪YY rr, Y1 rr⟫_ℂ).re / skinA YY rr) (Icc rd Ro) rr := by
  have hE : skinE YY rr ≠ 0 := by
    intro h; rw [skinA, h, Real.sqrt_zero] at hA; exact lt_irrefl _ hA
  have h1 := (hS.hasDeriv_E hr).sqrt hE
  refine h1.congr_deriv ?_
  rw [skinA] at *
  field_simp

/-- The pointwise second-derivative inequality for the amplitude. -/
theorem deriv2_A (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) :
    ∀ᵐ rr, rr ∈ Ioo rd Ro → 0 < skinA YY rr → ∃ dd : ℝ,
      HasDerivAt (fun ss => (⟪YY ss, Y1 ss⟫_ℂ).re / skinA YY ss) dd rr ∧
      |(mm : ℝ)| * (|(mm : ℝ)| + 1) / rr ^ 2 * skinA YY rr
        + skinJ YY Y1 rr ^ 2 / skinA YY rr ^ 3 ≤ dd := by
  filter_upwards [hS.deriv_inner] with rr h1 h2 hA
  obtain ⟨zz, hz, hz1, -⟩ := h1 h2
  have h2' := Ioo_subset_Icc_self h2
  have h3 : HasDerivAt (fun ss => (⟪YY ss, Y1 ss⟫_ℂ).re) zz.re rr :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt rr hz
  have h4 := (hS.hasDeriv_A h2' hA).hasDerivAt (Icc_mem_nhds h2.1 h2.2)
  refine ⟨_, h3.fun_div h4 hA.ne', ?_⟩
  have hcs := sq_add_sq_inner_le (YY rr) (Y1 rr)
  rw [skinJ_eq]
  have hAn := skinA_eq YY rr
  rw [← hAn] at hz1 hcs
  set AA := skinA YY rr
  set ee := (⟪YY rr, Y1 rr⟫_ℂ).re
  set jj := (⟪YY rr, Y1 rr⟫_ℂ).im
  set KK := |(mm : ℝ)| * (|(mm : ℝ)| + 1) / rr ^ 2
  have hN : (ee ^ 2 + jj ^ 2) / AA ^ 2 ≤ ‖Y1 rr‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have e1 : (zz.re * AA - ee * (ee / AA)) / AA ^ 2 = (zz.re - ee ^ 2 / AA ^ 2) / AA := by
    field_simp
  have e2 : KK * AA + jj ^ 2 / AA ^ 3 = (KK * AA ^ 2 + jj ^ 2 / AA ^ 2) / AA := by
    field_simp
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ hA.le
  rw [add_div] at hN
  linarith

theorem _root_.DynamoLaws.ac_inv {ff : ℝ → ℝ} {aa bb cc : ℝ}
    (hf : AbsolutelyContinuousOnInterval ff aa bb) (hc : 0 < cc)
    (hb : ∀ xx ∈ uIcc aa bb, cc ≤ ff xx) :
    AbsolutelyContinuousOnInterval (fun xx => (ff xx)⁻¹) aa bb := by
  have hL : LipschitzOnWith (Real.toNNReal ((cc ^ 2)⁻¹)) (fun xx : ℝ => xx⁻¹) (Ici cc) := by
    apply (convex_Ici cc).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun xx => -(xx ^ 2)⁻¹)
    · intro xx hx
      exact (hasDerivAt_inv (hc.trans_le hx).ne').hasDerivWithinAt
    · intro xx hx
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      simp only [coe_nnNorm, norm_neg, Real.norm_eq_abs]
      have hx0 : 0 < xx := hc.trans_le hx
      rw [abs_of_pos (by positivity)]
      have : cc ≤ xx := hx
      gcongr
  exact LipschitzOnWith.comp_absolutelyContinuousOnInterval hL (fun xx hx => hb xx hx) hf

/-- **No amplification.** -/
theorem no_amplification (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) :
    (Ro / rd) ^ mm.natAbs * skinA YY Ro ≤ skinA YY rd := by
  have hR : 0 < Ro := hS.rd_pos.trans hS.rd_lt
  have hnn : ((mm.natAbs : ℕ) : ℝ) = |(mm : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  rcases (Real.sqrt_nonneg (skinE YY Ro)).eq_or_lt with h0 | h0
  · have : skinA YY Ro = 0 := h0.symm
    rw [this, mul_zero]; exact Real.sqrt_nonneg _
  have hpos : ∀ rr ∈ Icc rd Ro, skinA YY Ro ≤ skinA YY rr := fun rr hr =>
    Real.sqrt_le_sqrt (hS.E_antitone hr hS.mem_Icc_right hr.2)
  have hAac : AbsolutelyContinuousOnInterval (skinA YY) rd Ro := by
    have h1 : AbsolutelyContinuousOnInterval (fun xx => ‖YY xx‖) rd Ro :=
      LipschitzWith.comp_absolutelyContinuousOnInterval lipschitzWith_one_norm hS.ac_YY
    rwa [show skinA YY = fun xx => ‖YY xx‖ from funext (skinA_eq YY)]
  have hA1 : AbsolutelyContinuousOnInterval
      (fun ss => (⟪YY ss, Y1 ss⟫_ℂ).re / skinA YY ss) rd Ro := by
    simp only [div_eq_mul_inv]
    exact hS.ac_YY1.fun_mul (ac_inv hAac h0 (by rw [uIcc_of_le hS.rd_lt.le]; exact hpos))
  have hanti := antitoneOn_pow_mul mm.natAbs hS.rd_pos hS.rd_lt.le
    (fun rr hr => hS.hasDeriv_A hr (h0.trans_le (hpos rr hr))) hA1 (by
      filter_upwards [hS.deriv2_A] with rr h1 h2
      have hAr := h0.trans_le (hpos rr (Ioo_subset_Icc_self h2))
      obtain ⟨dd, hd, hd1⟩ := h1 h2 hAr
      rw [hd.deriv, hnn]
      have : 0 ≤ skinJ YY Y1 rr ^ 2 / skinA YY rr ^ 3 := by
        have := hAr.le; positivity
      linarith) (by
      have hb := hS.boundary.2
      rw [← skinA_eq] at hb
      rw [hnn]
      have hA0 : 0 < skinA YY Ro := h0
      rw [← mul_div_assoc, div_le_iff₀ hA0]
      have := mul_le_mul_of_nonneg_left hb hR.le
      calc Ro * (⟪YY Ro, Y1 Ro⟫_ℂ).re ≤ Ro * (-(|(mm : ℝ)| / Ro) * skinA YY Ro ^ 2) := this
        _ = -|(mm : ℝ)| * skinA YY Ro * skinA YY Ro := by field_simp)
  have h1 := hanti hS.mem_Icc_left hS.mem_Icc_right hS.rd_lt.le
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hS.rd_pos _)]
  linarith

end SkinMode

end DynamoLaws
