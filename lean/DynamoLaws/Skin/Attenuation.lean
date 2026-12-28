-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Skin.Main

/-!
# Theorem 5(b): exponential skin attenuation, and the packaged statements of Theorem 5
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace

/-- The sum-of-squares inequality behind the exponential rate. -/
theorem sum_of_squares (pp ss qm : ℝ) (hq : 0 ≤ qm) :
    Real.sqrt (2 * qm) * (2 * (pp + ss)) ≤ 2 * (pp ^ 2 + ss ^ 2 + qm) := by
  have h2 : Real.sqrt (2 * qm) = Real.sqrt 2 * Real.sqrt qm := Real.sqrt_mul (by norm_num) _
  have h3 := Real.sq_sqrt hq
  have h4 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [h2]
  nlinarith [sq_nonneg (Real.sqrt 2 * pp - Real.sqrt qm), sq_nonneg (Real.sqrt 2 * ss - Real.sqrt qm)]

namespace SkinMode

variable {rd Ro : ℝ} {mm : ℤ} {qq : ℝ → S2 → ℝ} {YY Y1 Y2 Lap : ℝ → L2S} {Yh : ℕ → L2S}
  {ext : ℝ → L2S}

/-- Lower bound for the flux production under a one-signed detuning. -/
theorem flux_production (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) {ee : ℝ}
    {qmin : ℝ → ℝ} (hq : ∀ᵐ rr, rr ∈ Ioo rd Ro → ∀ᵐ ww ∂sphereMeasure, qmin rr ≤ ee * qq rr ww) :
    ∀ᵐ rr, rr ∈ Ioo rd Ro →
      qmin rr * skinE YY rr ≤ ee * ∫ ww, qq rr ww * ‖YY rr ww‖ ^ 2 ∂sphereMeasure := by
  obtain ⟨CC, hC⟩ := hS.q_bdd
  filter_upwards [hq, hC] with rr h1 h2 h3
  have hL2 : Integrable (fun ww => ‖YY rr ww‖ ^ 2) sphereMeasure :=
    (Lp.memLp (YY rr)).integrable_norm_pow (by norm_num)
  have hI : Integrable (fun ww => qq rr ww * ‖YY rr ww‖ ^ 2) sphereMeasure :=
    hL2.bdd_mul (hS.q_meas rr) (by
      filter_upwards [h2 h3] with ww h; simpa [Real.norm_eq_abs] using h)
  have hE : skinE YY rr = ∫ ww, ‖YY rr ww‖ ^ 2 ∂sphereMeasure := by
    have h4 : ((skinE YY rr : ℝ) : ℂ) = ((∫ ww, ‖YY rr ww‖ ^ 2 ∂sphereMeasure : ℝ) : ℂ) := by
      have h5 := inner_eq_integral (YY rr) (YY rr)
      rw [inner_self_eq_norm_sq_to_K] at h5
      rw [skinE, Complex.ofReal_pow, ← integral_complex_ofReal]
      refine h5.trans ?_
      congr 1; ext ww
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    exact_mod_cast h4
  rw [hE, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae (hL2.const_mul _) (hI.const_mul _)
  filter_upwards [h1 h3] with ww h
  have := mul_le_mul_of_nonneg_right h (sq_nonneg ‖YY rr ww‖)
  simpa [mul_assoc] using this

/-- **Exponential attenuation in terms of the traces at the inner boundary.** -/
theorem attenuation (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) {ee : ℝ}
    {qmin : ℝ → ℝ} (hee : ee = 1 ∨ ee = -1) (hq0 : ∀ rr ∈ Ioo rd Ro, 0 ≤ qmin rr)
    (hqm : AEStronglyMeasurable qmin (volume.restrict (Ioo rd Ro)))
    (hqb : ∃ CC : ℝ, ∀ᵐ rr, rr ∈ Ioo rd Ro → qmin rr ≤ CC)
    (hq : ∀ᵐ rr, rr ∈ Ioo rd Ro → ∀ᵐ ww ∂sphereMeasure, qmin rr ≤ ee * qq rr ww) :
    skinJ YY Y1 rd * ee = -|skinJ YY Y1 rd| ∧
    2 * |(mm : ℝ)| / Ro * skinE YY Ro * Real.exp (∫ rr in rd..Ro, Real.sqrt (2 * qmin rr))
      ≤ -(2 * (⟪YY rd, Y1 rd⟫_ℂ).re) + 2 * |skinJ YY Y1 rd| := by
  have hR : 0 < Ro := hS.rd_pos.trans hS.rd_lt
  have hle := hS.rd_lt.le
  have hflux := hS.flux_production hq
  have hee2 : ee ^ 2 = 1 := by rcases hee with h | h <;> rw [h] <;> norm_num
  set jj : ℝ → ℝ := fun rr => (⟪YY rr, Y1 rr⟫_ℂ).im with hjj
  have hjac : AbsolutelyContinuousOnInterval jj rd Ro := ac_im_inner hS.ac_YY hS.ac
  have hjd : ∀ᵐ rr, rr ∈ Ioo rd Ro → ∃ zz : ℂ, HasDerivAt jj zz.im rr ∧
      HasDerivAt (fun ss => (⟪YY ss, Y1 ss⟫_ℂ).re) zz.re rr ∧
      ‖Y1 rr‖ ^ 2 ≤ zz.re ∧ qmin rr * skinE YY rr ≤ ee * zz.im := by
    filter_upwards [hS.deriv_inner, hflux] with rr h1 h2 h3
    obtain ⟨zz, hz, hz1, hz2⟩ := h1 h3
    have hr0 : 0 < rr := hS.rd_pos.trans h3.1
    refine ⟨zz, Complex.imCLM.hasFDerivAt.comp_hasDerivAt rr hz,
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt rr hz, ?_, by rw [hz2]; exact h2 h3⟩
    have : 0 ≤ |(mm : ℝ)| * (|(mm : ℝ)| + 1) / rr ^ 2 * ‖YY rr‖ ^ 2 := by positivity
    linarith
  -- the sign of `J`
  have hjmono : MonotoneOn (fun rr => ee * jj rr) (Icc rd Ro) := by
    apply monotoneOn_of_ac_deriv_nonneg hle (hjac.const_mul ee)
    filter_upwards [hjd] with rr h1 h2
    obtain ⟨zz, hz, -, -, hz2⟩ := h1 h2
    rw [(hz.const_mul ee).deriv]
    exact le_trans (mul_nonneg (hq0 rr h2) (sq_nonneg _)) hz2
  have hjR : jj Ro = 0 := hS.boundary.1
  have hjneg : ee * jj rd ≤ 0 := by
    have := hjmono hS.mem_Icc_left hS.mem_Icc_right hle
    simpa [hjR] using this
  have habs : ee * jj rd = -|jj rd| := by
    rcases hee with h | h <;> rw [h] at hjneg ⊢
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith)]; ring
  have hJ : skinJ YY Y1 rd = jj rd := skinJ_eq _ _ _
  refine ⟨by rw [hJ, mul_comm]; exact habs, ?_⟩
  rw [hJ]
  rcases (sq_nonneg ‖YY Ro‖).eq_or_lt with h0 | h0
  · have hE0 : skinE YY Ro = 0 := h0.symm
    rw [hE0, mul_zero, zero_mul]
    have := hS.re_inner_nonpos hS.mem_Icc_left
    have := abs_nonneg (jj rd)
    linarith
  -- the Grönwall quantity
  set WW : ℝ → ℝ := fun rr => 2 * (⟪YY rr, Y1 rr⟫_ℂ).re + 2 * (ee * jj rr) with hWW
  have hWac : AbsolutelyContinuousOnInterval WW rd Ro :=
    (hS.ac_YY1.const_mul 2).add ((hjac.const_mul ee).const_mul 2)
  have hkint : IntervalIntegrable (fun rr => -Real.sqrt (2 * qmin rr)) volume rd Ro := by
    apply IntervalIntegrable.neg
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
    obtain ⟨CC, hC⟩ := hqb
    refine Integrable.of_bound ((Real.continuous_sqrt.comp_aestronglyMeasurable
      (hqm.const_mul 2))) (Real.sqrt (2 * CC)) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hC] with rr h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith [h1 h2])
  have hgr := gronwall_lower hle hWac hkint (by
    filter_upwards [hjd] with rr h1 h2
    obtain ⟨zz, hz, hz0, hz1, hz2⟩ := h1 h2
    have hd : HasDerivAt WW (2 * zz.re + 2 * (ee * zz.im)) rr :=
      (hz0.const_mul 2).add ((hz.const_mul ee).const_mul 2)
    rw [hd.deriv]
    have hEpos : 0 < skinE YY rr := h0.trans_le
      (hS.E_antitone (Ioo_subset_Icc_self h2) hS.mem_Icc_right h2.2.le)
    have hcs := sq_add_sq_inner_le (YY rr) (Y1 rr)
    have hsos := sum_of_squares (-(⟪YY rr, Y1 rr⟫_ℂ).re / skinE YY rr)
      (-(ee * jj rr) / skinE YY rr) (qmin rr) (hq0 rr h2)
    have hY : ((⟪YY rr, Y1 rr⟫_ℂ).re ^ 2 + (jj rr) ^ 2) / skinE YY rr ≤ ‖Y1 rr‖ ^ 2 := by
      rw [div_le_iff₀ hEpos, skinE]; linarith
    have hm := mul_le_mul_of_nonneg_right hsos hEpos.le
    have e1 : Real.sqrt (2 * qmin rr) * (2 * (-(⟪YY rr, Y1 rr⟫_ℂ).re / skinE YY rr
        + -(ee * jj rr) / skinE YY rr)) * skinE YY rr = -Real.sqrt (2 * qmin rr) * WW rr := by
      simp only [hWW]; field_simp; ring
    have e2 : 2 * ((-(⟪YY rr, Y1 rr⟫_ℂ).re / skinE YY rr) ^ 2
        + (-(ee * jj rr) / skinE YY rr) ^ 2 + qmin rr) * skinE YY rr
        = 2 * (((⟪YY rr, Y1 rr⟫_ℂ).re ^ 2 + (jj rr) ^ 2) / skinE YY rr)
          + 2 * (qmin rr * skinE YY rr) := by
      field_simp
      rw [hee2, one_mul]
    rw [e1, e2] at hm
    linarith)
  rw [intervalIntegral.integral_neg, Real.exp_neg] at hgr
  have hWR : WW Ro ≤ -(2 * |(mm : ℝ)| / Ro * skinE YY Ro) := by
    have := hS.boundary.2
    simp only [hWW, hjR, mul_zero, add_zero]
    have e3 : -(2 * |(mm : ℝ)| / Ro * skinE YY Ro) = 2 * (-(|(mm : ℝ)| / Ro) * ‖YY Ro‖ ^ 2) := by
      rw [skinE]; ring
    rw [e3]; linarith
  have hWd : WW rd = 2 * (⟪YY rd, Y1 rd⟫_ℂ).re - 2 * |jj rd| := by
    simp only [hWW, habs]; ring
  have hpos := Real.exp_pos (∫ rr in rd..Ro, Real.sqrt (2 * qmin rr))
  rw [← div_eq_mul_inv, div_le_iff₀ hpos] at hgr
  have := mul_le_mul_of_nonneg_right hWR hpos.le
  rw [hWd] at hgr
  linarith

end SkinMode

/-- **Theorem 5(a), universal no-amplification.** For every bounded real detuning, `J(Ro) = 0`,
`E'(Ro) ≤ -(2|m|/Ro) E(Ro)`, for almost every `r` with `A(r) > 0` the second derivative satisfies
`A'' ≥ |m|(|m|+1)/r² A + J²/A³`, and the amplitude satisfies `A(rd) ≥ (Ro/rd)^|m| A(Ro)`. For the
radial field `B_r = r⁻² y_m` the exponent is `|m| + 2`. -/
theorem theorem_5a {rd Ro : ℝ} {mm : ℤ} {qq : ℝ → S2 → ℝ} {YY Y1 Y2 Lap : ℝ → L2S}
    {Yh : ℕ → L2S} {ext : ℝ → L2S} (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) :
    skinJ YY Y1 Ro = 0 ∧
    derivWithin (skinE YY) (Icc rd Ro) Ro ≤ -(2 * |(mm : ℝ)| / Ro) * skinE YY Ro ∧
    (∀ᵐ rr, rr ∈ Ioo rd Ro → 0 < skinA YY rr →
      |(mm : ℝ)| * (|(mm : ℝ)| + 1) / rr ^ 2 * skinA YY rr
        + skinJ YY Y1 rr ^ 2 / skinA YY rr ^ 3 ≤ deriv (deriv (skinA YY)) rr) ∧
    (Ro / rd) ^ mm.natAbs * skinA YY Ro ≤ skinA YY rd ∧
    (Ro / rd) ^ (mm.natAbs + 2) * ‖(((Ro ^ 2)⁻¹ : ℝ) : ℂ) • YY Ro‖
      ≤ ‖(((rd ^ 2)⁻¹ : ℝ) : ℂ) • YY rd‖ := by
  have hR : 0 < Ro := hS.rd_pos.trans hS.rd_lt
  have hd := hS.rd_pos
  refine ⟨by rw [skinJ_eq]; exact hS.boundary.1, ?_, ?_, hS.no_amplification, ?_⟩
  · rw [(hS.hasDeriv_E hS.mem_Icc_right).derivWithin
      (uniqueDiffOn_Icc hS.rd_lt Ro hS.mem_Icc_right)]
    have := hS.boundary.2
    have e3 : -(2 * |(mm : ℝ)| / Ro) * skinE YY Ro = 2 * (-(|(mm : ℝ)| / Ro) * ‖YY Ro‖ ^ 2) := by
      rw [skinE]; ring
    rw [e3]; linarith
  · filter_upwards [hS.deriv2_A] with rr h1 h2 h3
    obtain ⟨dd, hdd, hle⟩ := h1 h2 h3
    have hcont : ContinuousAt (skinA YY) rr :=
      ((hS.hasDeriv_A (Ioo_subset_Icc_self h2) h3).hasDerivAt
        (Icc_mem_nhds h2.1 h2.2)).continuousAt
    have hev : deriv (skinA YY) =ᶠ[𝓝 rr] fun ss => (⟪YY ss, Y1 ss⟫_ℂ).re / skinA YY ss := by
      filter_upwards [hcont.eventually (lt_mem_nhds h3), Ioo_mem_nhds h2.1 h2.2] with ss h4 h5
      exact ((hS.hasDeriv_A (Ioo_subset_Icc_self h5) h4).hasDerivAt
        (Icc_mem_nhds h5.1 h5.2)).deriv
    rw [hev.deriv_eq, hdd.deriv]; exact hle
  · have h1 := hS.no_amplification
    rw [skinA_eq, skinA_eq] at h1
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have e1 : (Ro / rd) ^ (mm.natAbs + 2) * ((Ro ^ 2)⁻¹ * ‖YY Ro‖)
        = (rd ^ 2)⁻¹ * ((Ro / rd) ^ mm.natAbs * ‖YY Ro‖) := by
      rw [pow_add]; field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Theorem 5(b), exponential skin attenuation.** If `ε q ≥ qmin ≥ 0` with `ε = ±1`, then
`-E'(rd) + 2 |J(rd)| ≥ (2|m|/Ro) E(Ro) exp (∫ √(2 qmin))`, and the product of the norms of the
traces of `y_m` and `∂_r y_m` at the inner boundary has the corresponding lower bound. -/
theorem theorem_5b {rd Ro : ℝ} {mm : ℤ} {qq : ℝ → S2 → ℝ} {YY Y1 Y2 Lap : ℝ → L2S}
    {Yh : ℕ → L2S} {ext : ℝ → L2S} (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) {ee : ℝ}
    {qmin : ℝ → ℝ} (hee : ee = 1 ∨ ee = -1) (hq0 : ∀ rr ∈ Ioo rd Ro, 0 ≤ qmin rr)
    (hqm : AEStronglyMeasurable qmin (volume.restrict (Ioo rd Ro)))
    (hqb : ∃ CC : ℝ, ∀ᵐ rr, rr ∈ Ioo rd Ro → qmin rr ≤ CC)
    (hq : ∀ᵐ rr, rr ∈ Ioo rd Ro → ∀ᵐ ww ∂sphereMeasure, qmin rr ≤ ee * qq rr ww) :
    |skinJ YY Y1 rd| = -ee * skinJ YY Y1 rd ∧
    2 * |(mm : ℝ)| / Ro * skinE YY Ro * Real.exp (∫ rr in rd..Ro, Real.sqrt (2 * qmin rr))
      ≤ -derivWithin (skinE YY) (Icc rd Ro) rd + 2 * |skinJ YY Y1 rd| ∧
    |(mm : ℝ)| / (Real.sqrt 2 * Ro) * ‖YY Ro‖ ^ 2
        * Real.exp (∫ rr in rd..Ro, Real.sqrt (2 * qmin rr))
      ≤ ‖YY rd‖ * ‖Y1 rd‖ := by
  have hR : 0 < Ro := hS.rd_pos.trans hS.rd_lt
  obtain ⟨h1, h2⟩ := hS.attenuation hee hq0 hqm hqb hq
  refine ⟨by linarith, ?_, ?_⟩
  · rw [(hS.hasDeriv_E hS.mem_Icc_left).derivWithin
      (uniqueDiffOn_Icc hS.rd_lt rd hS.mem_Icc_left)]
    exact h2
  · have hcs := sq_add_sq_inner_le (YY rd) (Y1 rd)
    rw [skinJ_eq] at h2
    set aa := (⟪YY rd, Y1 rd⟫_ℂ).re
    set bb := (⟪YY rd, Y1 rd⟫_ℂ).im
    have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hs0 : 0 < Real.sqrt 2 := by positivity
    have hP : 0 ≤ ‖YY rd‖ * ‖Y1 rd‖ := by positivity
    have h3 : -aa + |bb| ≤ Real.sqrt 2 * (‖YY rd‖ * ‖Y1 rd‖) := by
      apply le_of_sq_le_sq _ (by positivity)
      have : (Real.sqrt 2 * (‖YY rd‖ * ‖Y1 rd‖)) ^ 2 = 2 * (‖YY rd‖ ^ 2 * ‖Y1 rd‖ ^ 2) := by
        rw [mul_pow, hs2]; ring
      rw [this]
      nlinarith [sq_nonneg (aa + |bb|), sq_abs bb]
    have e4 : |(mm : ℝ)| / (Real.sqrt 2 * Ro) * ‖YY Ro‖ ^ 2
        * Real.exp (∫ rr in rd..Ro, Real.sqrt (2 * qmin rr))
        = (2 * |(mm : ℝ)| / Ro * skinE YY Ro
          * Real.exp (∫ rr in rd..Ro, Real.sqrt (2 * qmin rr))) / (2 * Real.sqrt 2) := by
      rw [skinE]; field_simp
    rw [e4, div_le_iff₀ (by positivity)]
    calc _ ≤ -(2 * aa) + 2 * |bb| := h2
      _ ≤ 2 * (Real.sqrt 2 * (‖YY rd‖ * ‖Y1 rd‖)) := by linarith
      _ = _ := by ring

end DynamoLaws
