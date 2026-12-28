-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# One-dimensional comparison lemmas for absolutely continuous functions

Monotonicity from an almost-everywhere sign of the derivative, the comparison
behind the no-amplification bound, and an integrating-factor form of Grönwall's inequality.
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology

/-- An absolutely continuous function with almost everywhere nonnegative derivative is monotone. -/
theorem monotoneOn_of_ac_deriv_nonneg {ff : ℝ → ℝ} {aa bb : ℝ} (hab : aa ≤ bb)
    (hf : AbsolutelyContinuousOnInterval ff aa bb)
    (hd : ∀ᵐ xx, xx ∈ Ioo aa bb → 0 ≤ deriv ff xx) : MonotoneOn ff (Icc aa bb) := by
  intro xx hx yy hy hxy
  have hsub : uIcc xx yy ⊆ uIcc aa bb := by
    rw [uIcc_of_le hxy, uIcc_of_le hab]; exact Icc_subset_Icc hx.1 hy.2
  have hint := (hf.mono hsub).integral_deriv_eq_sub
  have hnn : 0 ≤ ∫ tt in xx..yy, deriv ff tt := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hxy
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have h1 : ∀ᵐ tt : ℝ, tt ≠ aa := by simp [ae_iff, measure_singleton]
    have h2 : ∀ᵐ tt : ℝ, tt ≠ bb := by simp [ae_iff, measure_singleton]
    filter_upwards [hd, h1, h2] with tt h3 h4 h5 h6
    exact h3 ⟨lt_of_le_of_ne (hx.1.trans h6.1) (Ne.symm h4), lt_of_le_of_ne (h6.2.trans hy.2) h5⟩
  linarith

/-- Continuously differentiable functions on a compact interval, given by a derivative within
the interval, are absolutely continuous. -/
theorem ac_of_hasDerivWithinAt {FF : Type*} [NormedAddCommGroup FF] [NormedSpace ℝ FF]
    {ff gg : ℝ → FF} {aa bb : ℝ} (hab : aa ≤ bb)
    (hd : ∀ xx ∈ Icc aa bb, HasDerivWithinAt ff (gg xx) (Icc aa bb) xx)
    (hg : ContinuousOn gg (Icc aa bb)) : AbsolutelyContinuousOnInterval ff aa bb := by
  obtain ⟨CC, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hC0 : 0 ≤ CC := (norm_nonneg _).trans (hC aa (left_mem_Icc.2 hab))
  have hL : LipschitzOnWith (Real.toNNReal CC) ff (Icc aa bb) :=
    (convex_Icc aa bb).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hd
      (fun xx hx => by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC0]; exact hC xx hx)
  exact LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hab])

/-- **Integrating-factor Grönwall inequality.** If `ZZ' ≥ kk ZZ` almost everywhere then
`ZZ bb ≥ ZZ aa * exp (∫ kk)`. -/
theorem gronwall_lower {ZZ kk : ℝ → ℝ} {aa bb : ℝ} (hab : aa ≤ bb)
    (hZ : AbsolutelyContinuousOnInterval ZZ aa bb) (hk : IntervalIntegrable kk volume aa bb)
    (hd : ∀ᵐ tt, tt ∈ Ioo aa bb → kk tt * ZZ tt ≤ deriv ZZ tt) :
    ZZ aa * Real.exp (∫ tt in aa..bb, kk tt) ≤ ZZ bb := by
  set KK : ℝ → ℝ := fun tt => ∫ ss in aa..tt, kk ss with hKdef
  have hK : AbsolutelyContinuousOnInterval KK aa bb :=
    hk.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  obtain ⟨CC, hC⟩ := hK.exists_bound
  have hexp : AbsolutelyContinuousOnInterval (fun tt => Real.exp (-KK tt)) aa bb := by
    have hL : LipschitzOnWith (Real.toNNReal (Real.exp CC)) (fun xx : ℝ => Real.exp (-xx))
        (Icc (-CC) CC) := by
      apply (convex_Icc (-CC) CC).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun xx => -Real.exp (-xx))
      · intro xx _
        simpa using ((hasDerivAt_neg xx).exp).hasDerivWithinAt
      · intro xx hx
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.exp_pos _).le]
        simp only [coe_nnNorm, norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (by linarith [hx.1])
    refine LipschitzOnWith.comp_absolutelyContinuousOnInterval hL ?_ hK
    intro xx hx
    have := hC xx hx
    rw [Real.norm_eq_abs, abs_le] at this
    exact this
  have hW := hZ.fun_mul hexp
  have hmono := monotoneOn_of_ac_deriv_nonneg hab hW (by
    filter_upwards [hd, hZ.ae_differentiableAt, hk.ae_hasDerivAt_integral] with tt h1 h2 h3 h4
    have h4' : tt ∈ uIcc aa bb := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self h4
    have hKd : HasDerivAt KK (kk tt) tt := h3 h4' aa (by simp)
    have hZd := (h2 h4').hasDerivAt
    have := (hZd.mul (hKd.neg.exp)).deriv
    rw [show deriv (fun ss => ZZ ss * Real.exp (-KK ss)) tt
        = deriv ZZ tt * Real.exp (-KK tt) + ZZ tt * (Real.exp (-KK tt) * -kk tt) from this]
    have hpos := Real.exp_pos (-KK tt)
    nlinarith [mul_nonneg hpos.le (sub_nonneg.2 (h1 h4))])
  have := hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  simp only [hKdef, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at this
  rw [Real.exp_neg] at this
  rwa [← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv]

/-- **No-amplification comparison.** Let `AA` be `C¹` on `[rd, Ro]` with derivative `A1`, `A1`
absolutely continuous, `A1' ≥ n(n+1)/r² AA` almost everywhere, and `Ro A1(Ro) ≤ -n AA(Ro)`.
Then `r^n AA(r)` is antitone on `[rd, Ro]`. -/
theorem antitoneOn_pow_mul {AA A1 : ℝ → ℝ} {rd Ro : ℝ} (nn : ℕ) (hr : 0 < rd) (hR : rd ≤ Ro)
    (hA : ∀ rr ∈ Icc rd Ro, HasDerivWithinAt AA (A1 rr) (Icc rd Ro) rr)
    (hA1 : AbsolutelyContinuousOnInterval A1 rd Ro)
    (hA2 : ∀ᵐ rr, rr ∈ Ioo rd Ro → (nn : ℝ) * (nn + 1) / rr ^ 2 * AA rr ≤ deriv A1 rr)
    (hbc : Ro * A1 Ro ≤ -(nn : ℝ) * AA Ro) :
    AntitoneOn (fun rr => rr ^ nn * AA rr) (Icc rd Ro) := by
  have hpos : ∀ rr ∈ Icc rd Ro, 0 < rr := fun rr h => hr.trans_le h.1
  have hc1 : ContinuousOn A1 (Icc rd Ro) := by
    simpa [uIcc_of_le hR] using hA1.continuousOn
  have hAac := ac_of_hasDerivWithinAt hR hA hc1
  -- `GG = r^{-n} A' + n r^{-n-1} A = r^{-2n} (r^n A)'` is monotone
  set GG : ℝ → ℝ := fun rr => (rr ^ nn)⁻¹ * A1 rr + (nn * (rr ^ (nn + 1))⁻¹) * AA rr with hG
  have hinv : ∀ kk : ℕ, AbsolutelyContinuousOnInterval (fun rr : ℝ => (rr ^ kk)⁻¹) rd Ro := by
    intro kk
    have hcd : ContDiffOn ℝ 1 (fun rr : ℝ => (rr ^ kk)⁻¹) (Icc rd Ro) := by
      apply ContDiffOn.inv (contDiff_id.pow kk).contDiffOn
      intro xx hx; exact pow_ne_zero _ (hpos xx hx).ne'
    exact ContDiffOn.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hR])
  have hGac : AbsolutelyContinuousOnInterval GG rd Ro :=
    ((hinv nn).fun_mul hA1).add (((hinv (nn + 1)).const_mul (nn : ℝ)).fun_mul hAac)
  have hGm := monotoneOn_of_ac_deriv_nonneg hR hGac (by
    filter_upwards [hA2, hA1.ae_differentiableAt] with rr h1 h2 h3
    have h3' := Ioo_subset_Icc_self h3
    have hr0 := hpos rr h3'
    have d1 := (h2 (by rwa [uIcc_of_le hR])).hasDerivAt
    have d0 : HasDerivAt AA (A1 rr) rr := (hA rr h3').hasDerivAt (Icc_mem_nhds h3.1 h3.2)
    have p1 := (hasDerivAt_pow nn rr).inv (pow_ne_zero nn hr0.ne')
    have p2 := (hasDerivAt_pow (nn + 1) rr).inv (pow_ne_zero (nn + 1) hr0.ne')
    have := ((p1.mul d1).add ((p2.const_mul (nn : ℝ)).mul d0)).deriv
    have hval : deriv GG rr = (rr ^ nn)⁻¹ * (deriv A1 rr - (nn : ℝ) * (nn + 1) / rr ^ 2 * AA rr) := by
      refine Eq.trans this ?_
      simp only [Pi.inv_apply]
      rcases nn with _ | kk
      · simp
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
    rw [hval]
    exact mul_nonneg (inv_nonneg.2 (pow_pos hr0 _).le) (sub_nonneg.2 (h1 h3)))
  have hGR : GG Ro ≤ 0 := by
    have hR0 := hpos Ro (right_mem_Icc.2 hR)
    have : GG Ro = (Ro ^ (nn + 1))⁻¹ * (Ro * A1 Ro + nn * AA Ro) := by
      simp only [hG]; field_simp
      ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (pow_pos hR0 _).le) (by linarith)
  have hGneg : ∀ rr ∈ Icc rd Ro, GG rr ≤ 0 := fun rr h =>
    (hGm h (right_mem_Icc.2 hR) h.2).trans hGR
  -- conclude for `r^n A`
  have hder : ∀ rr ∈ Icc rd Ro, HasDerivWithinAt (fun ss => ss ^ nn * AA ss)
      (rr ^ (2 * nn) * GG rr) (Icc rd Ro) rr := by
    intro rr h
    have hr0 := hpos rr h
    have := ((hasDerivAt_pow nn rr).hasDerivWithinAt (s := Icc rd Ro)).mul (hA rr h)
    refine this.congr_deriv ?_
    simp only [hG]
    rcases nn with _ | kk
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
  apply antitoneOn_of_deriv_nonpos (convex_Icc rd Ro)
  · exact fun rr h => (hder rr h).continuousWithinAt
  · intro rr h
    rw [interior_Icc] at h
    exact ((hder rr (Ioo_subset_Icc_self h)).hasDerivAt
      (Icc_mem_nhds h.1 h.2)).differentiableAt.differentiableWithinAt
  · intro rr h
    rw [interior_Icc] at h
    rw [((hder rr (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)).deriv]
    have h' := Ioo_subset_Icc_self h
    exact mul_nonpos_of_nonneg_of_nonpos (pow_pos (hpos rr h') _).le (hGneg rr h')

end DynamoLaws
