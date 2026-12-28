-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.FluxGradient

/-!
# Ampère's law for the poloidal flux: the Grad–Shafranov energy identity
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient

/-! ### Elementary geometry on `E3` -/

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

private lemma azimuthal_0 (xx : E3) : azimuthal xx 0 = -xx 1 := by
  simp [azimuthal, cross_0, basisVec]

private lemma azimuthal_1 (xx : E3) : azimuthal xx 1 = xx 0 := by
  simp [azimuthal, cross_1, basisVec]

private lemma azimuthal_2 (xx : E3) : azimuthal xx 2 = 0 := by
  simp [azimuthal, cross_2, basisVec]

private lemma norm_azimuthal_le (xx : E3) : ‖azimuthal xx‖ ≤ ‖xx‖ := by
  have hsq : ‖azimuthal xx‖ ^ 2 ≤ ‖xx‖ ^ 2 := by
    rw [norm_sq_E3, norm_sq_E3, azimuthal_0, azimuthal_1, azimuthal_2]
    nlinarith [sq_nonneg (xx 2)]
  nlinarith [norm_nonneg (azimuthal xx), norm_nonneg xx]

private def azimuthalCLM : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := azimuthal
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [azimuthal_0, azimuthal_1, azimuthal_2] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [azimuthal_0, azimuthal_1, azimuthal_2] <;> ring }

private lemma rotZ_0 (tt : ℝ) (xx : E3) :
    rotZ tt xx 0 = Real.cos tt * xx 0 - Real.sin tt * xx 1 := rfl
private lemma rotZ_1 (tt : ℝ) (xx : E3) :
    rotZ tt xx 1 = Real.sin tt * xx 0 + Real.cos tt * xx 1 := rfl
private lemma rotZ_2 (tt : ℝ) (xx : E3) : rotZ tt xx 2 = xx 2 := rfl

private lemma rotZ_add (tt : ℝ) (aa bb : E3) : rotZ tt (aa + bb) = rotZ tt aa + rotZ tt bb := by
  ext i; fin_cases i <;> simp [rotZ_0, rotZ_1, rotZ_2] <;> ring

private lemma rotZ_smul (tt cc : ℝ) (aa : E3) : rotZ tt (cc • aa) = cc • rotZ tt aa := by
  ext i; fin_cases i <;> simp [rotZ_0, rotZ_1, rotZ_2] <;> ring

private lemma rotZ_neg_rotZ (tt : ℝ) (xx : E3) : rotZ (-tt) (rotZ tt xx) = xx := by
  apply ext_E3
  · simp only [rotZ_0, rotZ_1, Real.cos_neg, Real.sin_neg]
    linear_combination xx 0 * Real.cos_sq_add_sin_sq tt
  · simp only [rotZ_0, rotZ_1, Real.cos_neg, Real.sin_neg]
    linear_combination xx 1 * Real.cos_sq_add_sin_sq tt
  · rfl

private lemma rotZ_rotZ_neg (tt : ℝ) (xx : E3) : rotZ tt (rotZ (-tt) xx) = xx := by
  simpa using rotZ_neg_rotZ (-tt) xx

private lemma rotZ_basisVec2 (tt : ℝ) : rotZ tt (basisVec 2) = basisVec 2 := by
  ext i; fin_cases i <;> simp [rotZ_0, rotZ_1, rotZ_2, basisVec]

private lemma rotZ_cross (tt : ℝ) (aa bb : E3) :
    rotZ tt (cross aa bb) = cross (rotZ tt aa) (rotZ tt bb) := by
  apply ext_E3
  · simp only [rotZ_0, rotZ_1, rotZ_2, cross_0, cross_1]; ring
  · simp only [rotZ_0, rotZ_1, rotZ_2, cross_0, cross_1]; ring
  · simp only [rotZ_0, rotZ_1, rotZ_2, cross_2]
    linear_combination (aa 0 * bb 1 - aa 1 * bb 0) * (Real.cos_sq_add_sin_sq tt).symm

private lemma azimuthal_rotZ (tt : ℝ) (xx : E3) :
    azimuthal (rotZ tt xx) = rotZ tt (azimuthal xx) := by
  rw [azimuthal, ← rotZ_basisVec2 tt, ← rotZ_cross, azimuthal]

private def rotZEquiv (tt : ℝ) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := rotZ tt
  invFun := rotZ (-tt)
  map_add' := rotZ_add tt
  map_smul' := fun c x => rotZ_smul tt c x
  left_inv := rotZ_neg_rotZ tt
  right_inv := rotZ_rotZ_neg tt
  norm_map' := norm_rotZ tt

private lemma continuous_rotZ_uncurry : Continuous (fun p : ℝ × E3 => rotZ p.1 p.2) := by
  have heq : (fun p : ℝ × E3 => rotZ p.1 p.2) = fun p =>
      (Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1) • basisVec 0 +
      (Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1) • basisVec 1 +
      p.2 2 • basisVec 2 := by
    funext p
    exact vec_eq_sum_basis _ _ _
  rw [heq]
  have hp0 : Continuous (fun p : ℝ × E3 => p.2 0) :=
    (coordCLM 0).continuous.comp continuous_snd
  have hp1 : Continuous (fun p : ℝ × E3 => p.2 1) :=
    (coordCLM 1).continuous.comp continuous_snd
  have hp2 : Continuous (fun p : ℝ × E3 => p.2 2) :=
    (coordCLM 2).continuous.comp continuous_snd
  have hcos : Continuous (fun p : ℝ × E3 => Real.cos p.1) := Real.continuous_cos.comp continuous_fst
  have hsin : Continuous (fun p : ℝ × E3 => Real.sin p.1) := Real.continuous_sin.comp continuous_fst
  exact ((((hcos.mul hp0).sub (hsin.mul hp1)).smul continuous_const).add
    (((hsin.mul hp0).add (hcos.mul hp1)).smul continuous_const)).add
    (hp2.smul continuous_const)

private lemma norm_axMeanField_le {BB : E3 → E3} {xx : E3} {MM : ℝ}
    (h : ∀ tt : ℝ, ‖BB (rotZ tt xx)‖ ≤ MM) : ‖axMeanField BB xx‖ ≤ MM := by
  unfold axMeanField
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hle : ‖∫ tt in (0 : ℝ)..2 * Real.pi, rotZ (-tt) (BB (rotZ tt xx))‖ ≤
      MM * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun tt _ => by
      rw [norm_rotZ]
      exact h tt
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [sub_zero, abs_of_pos hpi] at hle
  calc (2 * Real.pi)⁻¹ * ‖∫ tt in (0 : ℝ)..2 * Real.pi, rotZ (-tt) (BB (rotZ tt xx))‖
      ≤ (2 * Real.pi)⁻¹ * (MM * (2 * Real.pi)) := by gcongr
    _ = MM := by field_simp

private lemma hasCompactSupport_of_zero_outside {E : Type*} [Zero E]
    {ff : E3 → E} {RR : ℝ} (h : ∀ xx, RR < ‖xx‖ → ff xx = 0) :
    HasCompactSupport ff := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) RR) ?_
  intro xx hxx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push_neg at hlt
  exact hxx (h xx hlt)

/-! ### Decay of the poloidal flux and its gradient -/

/-- `ψ = O(r⁻¹)` for the flux function of a continuous divergence-free field that is `O(r⁻³)`. -/
theorem poloidalFlux_decay {BB : E3 → E3} (hB : Continuous BB)
    (hdec : ∃ CC R0 : ℝ, 0 < R0 ∧ ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪BB xx, ∇ ph xx⟫ = 0) :
    ∃ CC : ℝ, 0 ≤ CC ∧ ∀ xx, |poloidalFlux BB xx| ≤ CC / (1 + ‖xx‖) ∧
      ‖∇ (poloidalFlux BB) xx‖ ≤ CC / (1 + ‖xx‖) ^ 2 := by
  rcases hdec with ⟨C0, R0, hR0, hBdec⟩
  have hC0 : 0 ≤ C0 := by
    have hnorm : ‖R0 • basisVec 0‖ = R0 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0, norm_basisVec, mul_one]
    have h0 := hBdec (R0 • basisVec 0) (by rw [hnorm])
    rw [hnorm] at h0
    have hnn : 0 ≤ C0 / R0 ^ 3 := le_trans (norm_nonneg _) h0
    have hpow : 0 < R0 ^ 3 := pow_pos hR0 3
    have hmul := mul_nonneg hnn hpow.le
    rwa [div_mul_cancel₀ _ hpow.ne'] at hmul
  have hgrad : ∀ xx, HasGradientAt (poloidalFlux BB) (cross (azimuthal xx) (axMeanField BB xx)) xx :=
    hasGradientAt_poloidalFlux hB hg
  have hgrad_eq : ∀ xx, ∇ (poloidalFlux BB) xx = cross (azimuthal xx) (axMeanField BB xx) :=
    fun xx => (hgrad xx).gradient
  have hgrad_dec : ∀ xx, R0 ≤ ‖xx‖ → ‖∇ (poloidalFlux BB) xx‖ ≤ C0 / ‖xx‖ ^ 2 := by
    intro xx hxx
    have hr_pos : 0 < ‖xx‖ := lt_of_lt_of_le hR0 hxx
    rw [hgrad_eq xx]
    have hM : ‖axMeanField BB xx‖ ≤ C0 / ‖xx‖ ^ 3 :=
      norm_axMeanField_le fun tt => by
        rw [← norm_rotZ tt xx]
        exact hBdec (rotZ tt xx) (by rwa [norm_rotZ])
    calc ‖cross (azimuthal xx) (axMeanField BB xx)‖
        ≤ ‖azimuthal xx‖ * ‖axMeanField BB xx‖ := norm_cross_le _ _
      _ ≤ ‖xx‖ * (C0 / ‖xx‖ ^ 3) := by
          gcongr
          exact norm_azimuthal_le xx
      _ = C0 / ‖xx‖ ^ 2 := by field_simp
  have hpsi_dec : ∀ xx, R0 ≤ ‖xx‖ → |poloidalFlux BB xx| ≤ (Real.pi * C0) / ‖xx‖ := by
    intro xx hxx
    set rr := ‖xx‖ with hrr_def
    have hr_pos : 0 < rr := lt_of_lt_of_le hR0 hxx
    set ss := Real.sqrt (xx 0 ^ 2 + xx 1 ^ 2) with hss_def
    by_cases hs : ss = 0
    · have hs0 : xx 0 ^ 2 + xx 1 ^ 2 = 0 := by
        have := Real.sq_sqrt (show 0 ≤ xx 0 ^ 2 + xx 1 ^ 2 by positivity)
        rw [← hss_def, hs] at this
        linarith
      have hpsi0 : poloidalFlux BB xx = 0 := by
        simp [poloidalFlux, hs0]
      rw [hpsi0, abs_zero]
      positivity
    · have hs_pos : 0 < ss := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
      have hs_sq : ss ^ 2 = xx 0 ^ 2 + xx 1 ^ 2 := Real.sq_sqrt (by positivity)
      set ee : E3 := !₂[xx 0 / ss, xx 1 / ss, 0]
      have hee0 : ee 0 ^ 2 + ee 1 ^ 2 = 1 := by
        change (xx 0 / ss) ^ 2 + (xx 1 / ss) ^ 2 = 1
        have hsn : ss ≠ 0 := hs_pos.ne'
        field_simp
        linarith
      have hx2_le : |xx 2 / rr| ≤ 1 := by
        rw [abs_le]
        have h2sq : xx 2 ^ 2 ≤ rr ^ 2 := by
          rw [hrr_def, norm_sq_E3]
          nlinarith [sq_nonneg (xx 0), sq_nonneg (xx 1)]
        have h1 : (xx 2 / rr) ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (pow_pos hr_pos 2)]
          exact h2sq
        constructor <;> nlinarith
      set th0 := Real.arccos (xx 2 / rr)
      have hcos_th0 : Real.cos th0 = xx 2 / rr :=
        Real.cos_arccos (abs_le.mp hx2_le).1 (abs_le.mp hx2_le).2
      have hsin_th0 : Real.sin th0 = ss / rr := by
        rw [Real.sin_arccos]
        have h1 : 1 - (xx 2 / rr) ^ 2 = (ss / rr) ^ 2 := by
          have hrn : rr ≠ 0 := hr_pos.ne'
          have hnsq : rr ^ 2 = xx 0 ^ 2 + xx 1 ^ 2 + xx 2 ^ 2 := norm_sq_E3 xx
          field_simp
          linarith
        rw [h1, Real.sqrt_sq (by positivity)]
      have hee_0 : ee 0 = xx 0 / ss := rfl
      have hee_1 : ee 1 = xx 1 / ss := rfl
      have hee_2 : ee 2 = 0 := rfl
      let gam : ℝ → E3 := fun th => (rr * Real.sin th) • ee + (rr * Real.cos th) • basisVec 2
      let gam' : ℝ → E3 := fun th => (rr * Real.cos th) • ee + (rr * (-Real.sin th)) • basisVec 2
      have hgam_norm : ∀ th : ℝ, ‖gam th‖ = rr := by
        intro th
        have hsq : ‖gam th‖ ^ 2 = rr ^ 2 := by
          rw [norm_sq_E3]
          simp only [gam, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            hee_0, hee_1, hee_2, basisVec_2_0, basisVec_2_1, basisVec_2_2]
          have htrig := Real.sin_sq_add_cos_sq th
          have htmp : (rr * Real.sin th * (xx 0 / ss) + rr * Real.cos th * 0) ^ 2 +
              (rr * Real.sin th * (xx 1 / ss) + rr * Real.cos th * 0) ^ 2 +
              (rr * Real.sin th * 0 + rr * Real.cos th * 1) ^ 2 =
              rr ^ 2 * (Real.sin th ^ 2 * ((xx 0 / ss) ^ 2 + (xx 1 / ss) ^ 2) +
                Real.cos th ^ 2) := by ring
          rw [htmp]
          have : (xx 0 / ss) ^ 2 + (xx 1 / ss) ^ 2 = 1 := hee0
          rw [this, mul_one, htrig, mul_one]
        nlinarith [norm_nonneg (gam th)]
      have hgam'_norm : ∀ th : ℝ, ‖gam' th‖ = rr := by
        intro th
        have hsq : ‖gam' th‖ ^ 2 = rr ^ 2 := by
          rw [norm_sq_E3]
          simp only [gam', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            hee_0, hee_1, hee_2, basisVec_2_0, basisVec_2_1, basisVec_2_2]
          have htrig := Real.sin_sq_add_cos_sq th
          have htmp : (rr * Real.cos th * (xx 0 / ss) + rr * -Real.sin th * 0) ^ 2 +
              (rr * Real.cos th * (xx 1 / ss) + rr * -Real.sin th * 0) ^ 2 +
              (rr * Real.cos th * 0 + rr * -Real.sin th * 1) ^ 2 =
              rr ^ 2 * (Real.cos th ^ 2 * ((xx 0 / ss) ^ 2 + (xx 1 / ss) ^ 2) +
                Real.sin th ^ 2) := by ring
          rw [htmp]
          have : (xx 0 / ss) ^ 2 + (xx 1 / ss) ^ 2 = 1 := hee0
          rw [this, mul_one]
          nlinarith [htrig]
        nlinarith [norm_nonneg (gam' th)]
      have hgam0 : poloidalFlux BB (gam 0) = 0 := by
        simp [poloidalFlux, gam, basisVec]
      have hgam_th0 : gam th0 = xx := by
        apply ext_E3
        · simp only [gam, hsin_th0, hcos_th0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            hee_0, basisVec_2_0]
          have hrn : rr ≠ 0 := hr_pos.ne'
          have hsn : ss ≠ 0 := hs_pos.ne'
          field_simp
          ring
        · simp only [gam, hsin_th0, hcos_th0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            hee_1, basisVec_2_1]
          have hrn : rr ≠ 0 := hr_pos.ne'
          have hsn : ss ≠ 0 := hs_pos.ne'
          field_simp
          ring
        · simp only [gam, hsin_th0, hcos_th0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            hee_2, basisVec_2_2]
          have hrn : rr ≠ 0 := hr_pos.ne'
          field_simp
          ring
      have hgam_deriv : ∀ th : ℝ, HasDerivAt gam (gam' th) th := by
        intro th
        have h1 : HasDerivAt (fun t => (rr * Real.sin t) • ee) ((rr * Real.cos th) • ee) th :=
          ((Real.hasDerivAt_sin th).const_mul rr).smul_const ee
        have h2 : HasDerivAt (fun t => (rr * Real.cos t) • basisVec 2)
            ((rr * (-Real.sin th)) • basisVec 2) th :=
          ((Real.hasDerivAt_cos th).const_mul rr).smul_const (basisVec 2)
        exact h1.fun_add h2
      have hcomp_deriv : ∀ th : ℝ,
          HasDerivAt (fun t => poloidalFlux BB (gam t))
            ⟪∇ (poloidalFlux BB) (gam th), gam' th⟫ th := by
        intro th
        have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hgrad (gam th))).comp_hasDerivAt th
          (hgam_deriv th)
        simpa [Function.comp_def, ← hgrad_eq, toDual_apply_eq] using h1
      by_cases hth0 : th0 = 0
      · have hxx0 : xx = gam 0 := by rw [← hgam_th0, hth0]
        rw [hxx0, hgam0, abs_zero]
        positivity
      · have hth0_pos : 0 < th0 :=
          lt_of_le_of_ne (Real.arccos_nonneg _) (Ne.symm hth0)
        have hcont : ContinuousOn (fun t => poloidalFlux BB (gam t)) (Icc 0 th0) :=
          (continuous_iff_continuousAt.mpr fun t => (hcomp_deriv t).continuousAt).continuousOn
        rcases exists_hasDerivAt_eq_slope (fun t => poloidalFlux BB (gam t))
            (fun t => ⟪∇ (poloidalFlux BB) (gam t), gam' t⟫) hth0_pos hcont
            (fun t _ => hcomp_deriv t) with ⟨cc, _, hslope⟩
        rw [hgam_th0, hgam0, sub_zero, sub_zero] at hslope
        have hval : poloidalFlux BB xx = ⟪∇ (poloidalFlux BB) (gam cc), gam' cc⟫ * th0 := by
          rw [hslope, div_mul_cancel₀ _ hth0_pos.ne']
        rw [hval, abs_mul, abs_of_pos hth0_pos]
        have hgd : ‖∇ (poloidalFlux BB) (gam cc)‖ ≤ C0 / rr ^ 2 := by
          have := hgrad_dec (gam cc) (by rw [hgam_norm cc]; exact hxx)
          rwa [hgam_norm cc] at this
        have hinner : |⟪∇ (poloidalFlux BB) (gam cc), gam' cc⟫| ≤ C0 / rr := by
          calc |⟪∇ (poloidalFlux BB) (gam cc), gam' cc⟫|
              ≤ ‖∇ (poloidalFlux BB) (gam cc)‖ * ‖gam' cc‖ := abs_real_inner_le_norm _ _
            _ ≤ (C0 / rr ^ 2) * rr := by
                rw [hgam'_norm cc]
                gcongr
            _ = C0 / rr := by field_simp
        calc |⟪∇ (poloidalFlux BB) (gam cc), gam' cc⟫| * th0
            ≤ (C0 / rr) * Real.pi := by
              gcongr
              exact Real.arccos_le_pi _
          _ = Real.pi * C0 / rr := by ring
  have hpsi_cont : Continuous (poloidalFlux BB) :=
    continuous_iff_continuousAt.mpr fun xx => (hgrad xx).differentiableAt.continuousAt
  have hgrad_cont : Continuous (∇ (poloidalFlux BB)) := by
    have heq : (∇ (poloidalFlux BB)) = fun xx => cross (azimuthal xx) (axMeanField BB xx) :=
      funext hgrad_eq
    rw [heq]
    exact continuous_cross azimuthalCLM.continuous (continuous_axMeanField hB)
  rcases (isCompact_closedBall (0 : E3) R0).exists_bound_of_continuousOn hpsi_cont.continuousOn
    with ⟨M1, hM1⟩
  rcases (isCompact_closedBall (0 : E3) R0).exists_bound_of_continuousOn hgrad_cont.continuousOn
    with ⟨M2, hM2⟩
  set K1 := max M1 0 * (1 + R0)
  set K2 := max M2 0 * (1 + R0) ^ 2
  set K3 := Real.pi * C0 * ((1 + R0) / R0)
  set K4 := C0 * ((1 + R0) / R0) ^ 2
  refine ⟨max (max K1 K2) (max K3 K4), ?_, ?_⟩
  · have : 0 ≤ K1 := by positivity
    exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
  · intro xx
    have hpos1 : 0 < 1 + ‖xx‖ := by positivity
    by_cases hx : ‖xx‖ ≤ R0
    · have hmem : xx ∈ Metric.closedBall (0 : E3) R0 := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hx
      have hb1 : |poloidalFlux BB xx| ≤ max M1 0 := by
        have := hM1 xx hmem
        rw [Real.norm_eq_abs] at this
        exact le_trans this (le_max_left _ _)
      have hb2 : ‖∇ (poloidalFlux BB) xx‖ ≤ max M2 0 :=
        le_trans (hM2 xx hmem) (le_max_left _ _)
      constructor
      · rw [le_div_iff₀ hpos1]
        calc |poloidalFlux BB xx| * (1 + ‖xx‖)
            ≤ max M1 0 * (1 + R0) := by gcongr
          _ ≤ max (max K1 K2) (max K3 K4) := le_trans (le_max_left _ _) (le_max_left _ _)
      · rw [le_div_iff₀ (pow_pos hpos1 2)]
        calc ‖∇ (poloidalFlux BB) xx‖ * (1 + ‖xx‖) ^ 2
            ≤ max M2 0 * (1 + R0) ^ 2 := by gcongr
          _ ≤ max (max K1 K2) (max K3 K4) := le_trans (le_max_right _ _) (le_max_left _ _)
    · push_neg at hx
      have hxle : R0 ≤ ‖xx‖ := hx.le
      have hr_pos : 0 < ‖xx‖ := lt_of_lt_of_le hR0 hxle
      have hrat : 1 + ‖xx‖ ≤ ((1 + R0) / R0) * ‖xx‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hR0]
        nlinarith
      constructor
      · rw [le_div_iff₀ hpos1]
        calc |poloidalFlux BB xx| * (1 + ‖xx‖)
            ≤ (Real.pi * C0 / ‖xx‖) * (((1 + R0) / R0) * ‖xx‖) := by
              gcongr
              exact hpsi_dec xx hxle
          _ = K3 := by dsimp only [K3]; field_simp <;> ring
          _ ≤ max (max K1 K2) (max K3 K4) := le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [le_div_iff₀ (pow_pos hpos1 2)]
        calc ‖∇ (poloidalFlux BB) xx‖ * (1 + ‖xx‖) ^ 2
            ≤ (C0 / ‖xx‖ ^ 2) * (((1 + R0) / R0) * ‖xx‖) ^ 2 := by
              gcongr
              exact hgrad_dec xx hxle
          _ = K4 := by dsimp only [K4]; field_simp <;> ring
          _ ≤ max (max K1 K2) (max K3 K4) := le_trans (le_max_right _ _) (le_max_right _ _)

/-! ### Smooth radial cutoff and vector calculus identities -/

private lemma contDiff_poloidalFlux {BB : E3 → E3} (hB : Continuous BB)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪BB xx, ∇ ph xx⟫ = 0) :
    ContDiff ℝ 1 (poloidalFlux BB) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun xx => (hasGradientAt_poloidalFlux hB hg xx).differentiableAt, ?_⟩
  have hf : fderiv ℝ (poloidalFlux BB) = fun xx =>
      InnerProductSpace.toDual ℝ E3 (cross (azimuthal xx) (axMeanField BB xx)) := by
    funext xx
    exact (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_poloidalFlux hB hg xx)).fderiv
  rw [hf]
  exact (InnerProductSpace.toDual ℝ E3).continuous.comp
    (continuous_cross azimuthalCLM.continuous (continuous_axMeanField hB))

private lemma hasGradientAt_mul {ff gg : E3 → ℝ} {vf vg : E3} {xx : E3}
    (hf : HasGradientAt ff vf xx) (hg : HasGradientAt gg vg xx) :
    HasGradientAt (fun yy => ff yy * gg yy) (gg xx • vf + ff xx • vg) xx := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  convert hf.fun_mul hg using 1
  ext vv
  simp [toDual_apply_eq, inner_add_left, real_inner_smul_left] <;> ring

private lemma curl_smul_azimuthal {ch : E3 → ℝ} (hch : ContDiff ℝ 1 ch) (xx : E3) :
    curl (fun yy => ch yy • azimuthal yy) xx =
      cross (∇ ch xx) (azimuthal xx) + (2 * ch xx) • basisVec 2 := by
  have hdch : HasFDerivAt ch (InnerProductSpace.toDual ℝ E3 (∇ ch xx)) xx :=
    hasGradientAt_iff_hasFDerivAt.1 (hch.differentiable one_ne_zero xx).hasGradientAt
  have hdPhi : HasFDerivAt (fun yy => ch yy • azimuthal yy)
      (ch xx • azimuthalCLM +
        (InnerProductSpace.toDual ℝ E3 (∇ ch xx)).smulRight (azimuthal xx)) xx :=
    hdch.smul (azimuthalCLM.hasFDerivAt (x := xx))
  have hfderiv : ∀ vv : E3, fderiv ℝ (fun yy => ch yy • azimuthal yy) xx vv =
      ch xx • azimuthal vv + ⟪∇ ch xx, vv⟫ • azimuthal xx := by
    intro vv
    rw [hdPhi.fderiv]
    simp [azimuthalCLM, toDual_apply_eq]
  apply ext_E3
  · simp only [curl, vec_apply_0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hfderiv, inner_basisVec, azimuthal_0, azimuthal_1, azimuthal_2, cross_0,
      basisVec_2_0, basisVec_2_1, basisVec_2_2]
    ring
  · simp only [curl, vec_apply_1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hfderiv, inner_basisVec, azimuthal_0, azimuthal_1, azimuthal_2, cross_1,
      basisVec_2_0, basisVec_2_1, basisVec_2_2]
    ring
  · simp only [curl, vec_apply_2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hfderiv, inner_basisVec, azimuthal_0, azimuthal_1, azimuthal_2, cross_2,
      basisVec_0_0, basisVec_1_1, basisVec_2_2]
    ring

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

private lemma cutoff_rotZ (RR tt : ℝ) (xx : E3) : cutoff RR (rotZ tt xx) = cutoff RR xx := by
  simp [cutoff, norm_rotZ]

private lemma cutoffCoeff_rotZ (RR tt : ℝ) (xx : E3) :
    cutoffCoeff RR (rotZ tt xx) = cutoffCoeff RR xx := by
  simp [cutoffCoeff, norm_rotZ]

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

/-! ### Azimuthal averaging inside an integral -/

private lemma integral_inner_eq_integral_axMeanField {BB WW : E3 → E3}
    (hB : Continuous BB) (hW : Continuous WW) (hW_supp : HasCompactSupport WW)
    (hW_rot : ∀ tt xx, WW (rotZ tt xx) = rotZ tt (WW xx)) :
    ∫ xx, ⟪BB xx, WW xx⟫ = ∫ xx, ⟪axMeanField BB xx, WW xx⟫ := by
  rcases hW_supp.isCompact.isBounded.subset_closedBall (0 : E3) with ⟨RW, hRW⟩
  set K := Metric.closedBall (0 : E3) RW
  have hW_zero : ∀ xx, xx ∉ K → WW xx = 0 := by
    intro xx hx
    by_contra hne
    exact hx (hRW (subset_tsupport WW hne))
  set II := Set.Ioc (0 : ℝ) (2 * Real.pi)
  set μI : Measure ℝ := volume.restrict II
  let GG : ℝ → E3 → ℝ := fun tt xx => ⟪rotZ (-tt) (BB (rotZ tt xx)), WW xx⟫
  have hG_cont : Continuous (Function.uncurry GG) := by
    have h1 : Continuous (fun p : ℝ × E3 => rotZ p.1 p.2) := continuous_rotZ_uncurry
    have h2 : Continuous (fun p : ℝ × E3 => (-p.1, BB (rotZ p.1 p.2))) :=
      (continuous_fst.neg).prodMk (hB.comp h1)
    exact (continuous_rotZ_uncurry.comp h2).inner (hW.comp continuous_snd)
  rcases ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
      (isCompact_closedBall (0 : E3) RW)).exists_bound_of_continuousOn
      hG_cont.continuousOn with ⟨MG, hMG⟩
  set MM := max MG 0
  have hG_int : Integrable (Function.uncurry GG) (μI.prod volume) := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μI :=
      (continuousOn_const.integrableOn_compact
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).mono_set Set.Ioc_subset_Icc_self
    have h2 : Integrable (K.indicator (fun _ => MM)) volume :=
      (continuousOn_const.integrableOn_compact
        (isCompact_closedBall (0 : E3) RW)).integrable_indicator measurableSet_closedBall
    have hdom : Integrable (fun p : ℝ × E3 => (1 : ℝ) * K.indicator (fun _ => MM) p.2)
        (μI.prod volume) := h1.mul_prod h2
    have hae : ∀ᵐ p : ℝ × E3 ∂(μI.prod volume), p.1 ∈ II :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    refine hdom.mono' hG_cont.aestronglyMeasurable (hae.mono fun p hp => ?_)
    by_cases hpK : p.2 ∈ K
    · simp only [Function.uncurry, one_mul, Set.indicator_of_mem hpK]
      exact le_trans (hMG p ⟨Set.Ioc_subset_Icc_self hp, hpK⟩) (le_max_left _ _)
    · simp only [Function.uncurry, GG, hW_zero p.2 hpK, inner_zero_right, norm_zero,
        one_mul, Set.indicator_of_notMem hpK, le_refl]
  have hrot : ∀ tt : ℝ, ∫ xx, GG tt xx = ∫ xx, ⟪BB xx, WW xx⟫ := by
    intro tt
    have hpt : ∀ xx, GG tt xx = ⟪BB (rotZ tt xx), WW (rotZ tt xx)⟫ := by
      intro xx
      simp only [GG, hW_rot tt xx]
      have := (rotZEquiv (-tt)).inner_map_map (BB (rotZ tt xx)) (rotZ tt (WW xx))
      simpa [rotZEquiv, rotZ_neg_rotZ] using this
    simp_rw [hpt]
    exact (rotZEquiv tt).measurePreserving.integral_comp
      (rotZEquiv tt).toHomeomorph.measurableEmbedding (fun xx => ⟪BB xx, WW xx⟫)
  have hswap := MeasureTheory.integral_integral_swap hG_int
  have hpi : 0 < 2 * Real.pi := by positivity
  have hlhs : ∫ tt, (∫ xx, GG tt xx) ∂μI = (2 * Real.pi) * ∫ xx, ⟪BB xx, WW xx⟫ := by
    simp_rw [hrot]
    dsimp only [μI, II]
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal hpi.le]
  have hrhs : ∫ xx, (∫ tt, GG tt xx ∂μI) =
      (2 * Real.pi) * ∫ xx, ⟪axMeanField BB xx, WW xx⟫ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun xx => ?_)
    dsimp only [μI, II]
    rw [← intervalIntegral.integral_of_le hpi.le]
    have hcont_t : Continuous (fun tt : ℝ => rotZ (-tt) (BB (rotZ tt xx))) := by
      have h1 : Continuous (fun tt : ℝ => (tt, xx)) := continuous_id.prodMk continuous_const
      have h2 : Continuous (fun tt : ℝ => (-tt, BB (rotZ tt xx))) :=
        continuous_neg.prodMk (hB.comp (continuous_rotZ_uncurry.comp h1))
      exact continuous_rotZ_uncurry.comp h2
    have hcomm := (InnerProductSpace.toDual ℝ E3 (WW xx)).intervalIntegral_comp_comm
      (hcont_t.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    have heqG : (∫ tt in (0 : ℝ)..2 * Real.pi, GG tt xx) =
        ⟪∫ tt in (0 : ℝ)..2 * Real.pi, rotZ (-tt) (BB (rotZ tt xx)), WW xx⟫ := by
      have : (∫ tt in (0 : ℝ)..2 * Real.pi, GG tt xx) =
          ∫ tt in (0 : ℝ)..2 * Real.pi,
            InnerProductSpace.toDual ℝ E3 (WW xx) (rotZ (-tt) (BB (rotZ tt xx))) := by
        refine intervalIntegral.integral_congr fun tt _ => ?_
        simp only [GG, toDual_apply_eq, real_inner_comm]
      rw [this, hcomm, toDual_apply_eq, real_inner_comm]
    rw [heqG, axMeanField, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
  have heq : (2 * Real.pi) * ∫ xx, ⟪BB xx, WW xx⟫ =
      (2 * Real.pi) * ∫ xx, ⟪axMeanField BB xx, WW xx⟫ := by
    rw [← hlhs, hswap, hrhs]
  exact mul_left_cancel₀ hpi.ne' heq

/-! ### Integration by parts for the `2 ρ_R ψ M_z` term -/

private lemma axMean_two_eq_axMeanField_two {BB : E3 → E3} (hB : Continuous BB) (xx : E3) :
    axMean (fun yy => BB yy 2) xx = axMeanField BB xx 2 := by
  unfold axMean axMeanField
  have hcont_t : Continuous (fun tt : ℝ => rotZ (-tt) (BB (rotZ tt xx))) := by
    have h1 : Continuous (fun tt : ℝ => (tt, xx)) := continuous_id.prodMk continuous_const
    have h2 : Continuous (fun tt : ℝ => (-tt, BB (rotZ tt xx))) :=
      continuous_neg.prodMk (hB.comp (continuous_rotZ_uncurry.comp h1))
    exact continuous_rotZ_uncurry.comp h2
  have hcomm := (coordCLM 2).intervalIntegral_comp_comm
    (hcont_t.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  simp only [PiLp.smul_apply, smul_eq_mul]
  congr 1

private def fluxAux (BB : E3 → E3) (xx : E3) : ℝ :=
  ∫ ta in (0 : ℝ)..1, ta * axMeanField BB !₂[ta * xx 0, ta * xx 1, xx 2] 2

private lemma poloidalFlux_eq_mul_fluxAux {BB : E3 → E3} (hB : Continuous BB) (xx : E3) :
    poloidalFlux BB xx = (xx 0 ^ 2 + xx 1 ^ 2) * fluxAux BB xx := by
  unfold poloidalFlux fluxAux
  congr 1
  refine intervalIntegral.integral_congr fun ta _ => ?_
  rw [axMean_two_eq_axMeanField_two hB]

private lemma continuous_fluxAux {BB : E3 → E3} (hB : Continuous BB) :
    Continuous (fluxAux BB) := by
  have hmap : Continuous (fun p : E3 × ℝ => (!₂[p.2 * p.1 0, p.2 * p.1 1, p.1 2] : E3)) := by
    have heq : (fun p : E3 × ℝ => (!₂[p.2 * p.1 0, p.2 * p.1 1, p.1 2] : E3)) = fun p =>
        (p.2 * p.1 0) • basisVec 0 + (p.2 * p.1 1) • basisVec 1 + p.1 2 • basisVec 2 := by
      funext p
      exact vec_eq_sum_basis _ _ _
    rw [heq]
    have h0 : Continuous (fun p : E3 × ℝ => p.1 0) := (coordCLM 0).continuous.comp continuous_fst
    have h1 : Continuous (fun p : E3 × ℝ => p.1 1) := (coordCLM 1).continuous.comp continuous_fst
    have h2 : Continuous (fun p : E3 × ℝ => p.1 2) := (coordCLM 2).continuous.comp continuous_fst
    exact (((continuous_snd.mul h0).smul continuous_const).add
      ((continuous_snd.mul h1).smul continuous_const)).add (h2.smul continuous_const)
  have hunc : Continuous (Function.uncurry fun (xx : E3) (ta : ℝ) =>
      ta * axMeanField BB !₂[ta * xx 0, ta * xx 1, xx 2] 2) :=
    continuous_snd.mul (((coordCLM 2).continuous.comp (continuous_axMeanField hB)).comp hmap)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc 0 1

private def e3ToProd0 : E3 ≃L[ℝ] ℝ × (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun xx => (xx 0, (xx 1, xx 2))
      invFun := fun p => !₂[p.1, p.2.1, p.2.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun xx => by apply ext_E3 <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

private def e3ToProd1 : E3 ≃L[ℝ] ℝ × (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun xx => (xx 1, (xx 0, xx 2))
      invFun := fun p => !₂[p.2.1, p.1, p.2.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun xx => by apply ext_E3 <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

private lemma integral_E3_eq_zero_of_equiv (ee : E3 ≃L[ℝ] ℝ × (ℝ × ℝ))
    {FF : E3 → ℝ} (hF_cont : Continuous FF) (hF_supp : HasCompactSupport FF)
    (hline : ∀ y z : ℝ, y ≠ 0 → ∫ t : ℝ, FF (ee.symm (t, (y, z))) = 0) :
    ∫ xx : E3, FF xx = 0 := by
  set μ : Measure (ℝ × (ℝ × ℝ)) := Measure.map ee (volume : Measure E3)
  have hhaar : μ.IsAddHaarMeasure := ee.isAddHaarMeasure_map volume
  have hμ : μ = Measure.addHaarScalarFactor μ
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) •
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
    Measure.isAddLeftInvariant_eq_smul μ _
  have hmap : ∫ y : ℝ × (ℝ × ℝ), FF (ee.symm y) ∂μ = ∫ x : E3, FF x := by
    have h1 := ee.toHomeomorph.measurableEmbedding.integral_map (μ := (volume : Measure E3))
      (fun y => FF (ee.symm y))
    refine h1.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    exact congrArg FF (ee.symm_apply_apply x)
  have hint : Integrable (fun y : ℝ × (ℝ × ℝ) => FF (ee.symm y))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
    have h1 : Integrable (fun y : ℝ × (ℝ × ℝ) => FF (ee.symm y)) volume :=
      (hF_cont.comp ee.symm.continuous).integrable_of_hasCompactSupport
        (hF_supp.comp_homeomorph ee.symm.toHomeomorph)
    rwa [Measure.volume_eq_prod, Measure.volume_eq_prod] at h1
  have hzero : ∫ y : ℝ × (ℝ × ℝ), FF (ee.symm y)
      ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) = 0 := by
    rw [MeasureTheory.integral_prod_symm _ hint]
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), p.1 ≠ 0 := by
      rw [ae_iff]
      have hset : {p : ℝ × ℝ | ¬ p.1 ≠ 0} = ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
        ext ⟨y, z⟩; simp
      rw [hset, Measure.prod_prod, measure_singleton, zero_mul]
    exact integral_eq_zero_of_ae (hae.mono fun p hp => hline p.1 p.2 hp)
  rw [← hmap, hμ, integral_smul_nnreal_measure, hzero, smul_zero]

private lemma integral_real_eq_intervalIntegral_of_zero {ff : ℝ → ℝ} {aa : ℝ} (ha : 0 < aa)
    (hzero : ∀ t : ℝ, aa ≤ |t| → ff t = 0) :
    ∫ t : ℝ, ff t = ∫ t in (-aa)..aa, ff t := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  apply hzero
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
  rcases ht with h1 | h2
  · exact le_trans (by linarith) (neg_le_abs t)
  · exact le_trans (le_of_lt h2) (le_abs_self t)

private lemma integral_two_cutoff_flux_axMean_two {BB : E3 → E3} (hB : Continuous BB)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪BB xx, ∇ ph xx⟫ = 0)
    {RR : ℝ} (hR : 0 < RR) :
    ∫ xx, 2 * cutoff RR xx * poloidalFlux BB xx * axMeanField BB xx 2 =
      -∫ xx, cutoffCoeff RR xx * poloidalFlux BB xx ^ 2 := by
  set hh := fluxAux BB
  set MM := axMeanField BB
  set psi := poloidalFlux BB
  let D0 : E3 → ℝ := fun xx =>
    cutoffCoeff RR xx * (xx 0 ^ 2 * (xx 0 ^ 2 + xx 1 ^ 2) * hh xx ^ 2) +
      2 * cutoff RR xx * (xx 0 ^ 2 * hh xx * MM xx 2) +
      cutoff RR xx * hh xx ^ 2 * (xx 1 ^ 2 - xx 0 ^ 2)
  let D1 : E3 → ℝ := fun xx =>
    cutoffCoeff RR xx * (xx 1 ^ 2 * (xx 0 ^ 2 + xx 1 ^ 2) * hh xx ^ 2) +
      2 * cutoff RR xx * (xx 1 ^ 2 * hh xx * MM xx 2) +
      cutoff RR xx * hh xx ^ 2 * (xx 0 ^ 2 - xx 1 ^ 2)
  have hrho_cont : Continuous (cutoff RR) := (contDiff_cutoff RR).continuous
  have hgR_cont : Continuous (cutoffCoeff RR) := continuous_cutoffCoeff RR
  have hh_cont : Continuous hh := continuous_fluxAux hB
  have hM2_cont : Continuous (fun xx => MM xx 2) :=
    (coordCLM 2).continuous.comp (continuous_axMeanField hB)
  have hx0_cont : Continuous (fun xx : E3 => xx 0) := (coordCLM 0).continuous
  have hx1_cont : Continuous (fun xx : E3 => xx 1) := (coordCLM 1).continuous
  have hD0_cont : Continuous D0 :=
    ((hgR_cont.mul ((((hx0_cont.pow 2).mul ((hx0_cont.pow 2).add (hx1_cont.pow 2))).mul
      (hh_cont.pow 2)))).add
      ((continuous_const.mul hrho_cont).mul (((hx0_cont.pow 2).mul hh_cont).mul hM2_cont))).add
      ((hrho_cont.mul (hh_cont.pow 2)).mul ((hx1_cont.pow 2).sub (hx0_cont.pow 2)))
  have hD1_cont : Continuous D1 :=
    ((hgR_cont.mul ((((hx1_cont.pow 2).mul ((hx0_cont.pow 2).add (hx1_cont.pow 2))).mul
      (hh_cont.pow 2)))).add
      ((continuous_const.mul hrho_cont).mul (((hx1_cont.pow 2).mul hh_cont).mul hM2_cont))).add
      ((hrho_cont.mul (hh_cont.pow 2)).mul ((hx0_cont.pow 2).sub (hx1_cont.pow 2)))
  have hD0_supp : HasCompactSupport D0 :=
    hasCompactSupport_of_zero_outside (RR := 2 * RR) fun xx hx => by
      simp only [D0, cutoff_eq_zero hR hx.le, cutoffCoeff_eq_zero_of_gt hR hx]
      ring
  have hD1_supp : HasCompactSupport D1 :=
    hasCompactSupport_of_zero_outside (RR := 2 * RR) fun xx hx => by
      simp only [D1, cutoff_eq_zero hR hx.le, cutoffCoeff_eq_zero_of_gt hR hx]
      ring
  have hgrad := hasGradientAt_poloidalFlux hB hg
  have hD0_int_zero : ∫ xx : E3, D0 xx = 0 := by
    refine integral_E3_eq_zero_of_equiv e3ToProd0 hD0_cont hD0_supp fun y z hy => ?_
    let gam : ℝ → E3 := fun t => !₂[t, y, z]
    have hgam_eq : gam = fun t => t • basisVec 0 + y • basisVec 1 + z • basisVec 2 := by
      funext t; exact vec_eq_sum_basis t y z
    have hgam_deriv : ∀ t : ℝ, HasDerivAt gam (basisVec 0) t := by
      intro t
      rw [hgam_eq]
      have h1 : HasDerivAt (fun s : ℝ => s • basisVec 0) ((1 : ℝ) • basisVec 0) t :=
        (hasDerivAt_id t).smul_const (basisVec 0)
      rw [one_smul] at h1
      exact (h1.add_const (y • basisVec 1)).add_const (z • basisVec 2)
    have hgam_cont : Continuous gam :=
      continuous_iff_continuousAt.mpr fun t => (hgam_deriv t).continuousAt
    let F0 : ℝ → ℝ := fun t => cutoff RR (gam t) * psi (gam t) ^ 2 * (t / (t ^ 2 + y ^ 2))
    have hF0_deriv : ∀ t : ℝ, HasDerivAt F0 (D0 (gam t)) t := by
      intro t
      have hs2_ne : t ^ 2 + y ^ 2 ≠ 0 := by positivity
      have hrho_d : HasDerivAt (fun s => cutoff RR (gam s)) (cutoffCoeff RR (gam t) * t) t := by
        have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_cutoff RR (gam t))).comp_hasDerivAt
          t (hgam_deriv t)
        simpa [Function.comp_def, toDual_apply_eq, real_inner_smul_left,
          inner_basisVec, gam, vec_apply_0] using h1
      have hpsi_d : HasDerivAt (fun s => psi (gam s)) (t * MM (gam t) 2) t := by
        have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hgrad (gam t))).comp_hasDerivAt
          t (hgam_deriv t)
        simpa [Function.comp_def, toDual_apply_eq, inner_basisVec,
          cross_0, azimuthal_1, azimuthal_2, gam, vec_apply_0] using h1
      have hpsi2_d : HasDerivAt (fun s => psi (gam s) ^ 2)
          (2 * psi (gam t) * (t * MM (gam t) 2)) t := by
        have h1 := hpsi_d.fun_mul hpsi_d
        convert h1 using 1
        · funext s; ring
        · ring
      have hrat_d : HasDerivAt (fun s => s / (s ^ 2 + y ^ 2))
          ((y ^ 2 - t ^ 2) / (t ^ 2 + y ^ 2) ^ 2) t := by
        have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
        have hden : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * t) t := by
          have h1 := hid.fun_mul hid
          convert h1.add_const (y ^ 2) using 1
          · funext s; ring
          · ring
        have h1 := hid.fun_div hden hs2_ne
        convert h1 using 1
        ring
      have hprod := (hrho_d.fun_mul hpsi2_d).fun_mul hrat_d
      convert hprod using 1
      have hpsih : psi (gam t) = (t ^ 2 + y ^ 2) * hh (gam t) := by
        simpa [gam, vec_apply_0, vec_apply_1] using poloidalFlux_eq_mul_fluxAux hB (gam t)
      rw [hpsih]
      change cutoffCoeff RR (gam t) * (t ^ 2 * (t ^ 2 + y ^ 2) * hh (gam t) ^ 2) +
        2 * cutoff RR (gam t) * (t ^ 2 * hh (gam t) * MM (gam t) 2) +
        cutoff RR (gam t) * hh (gam t) ^ 2 * (y ^ 2 - t ^ 2) = _
      field_simp
    have hzero : ∀ t : ℝ, 2 * RR ≤ |t| → D0 (gam t) = 0 := by
      intro t ht
      have hnorm : 2 * RR ≤ ‖gam t‖ := by
        have hsq : t ^ 2 ≤ ‖gam t‖ ^ 2 := by
          rw [norm_sq_E3]
          change t ^ 2 ≤ t ^ 2 + y ^ 2 + z ^ 2
          nlinarith [sq_nonneg y, sq_nonneg z]
        have habs : (2 * RR) ^ 2 ≤ t ^ 2 := by
          rw [← sq_abs t]
          exact pow_le_pow_left₀ (by positivity) ht 2
        nlinarith [norm_nonneg (gam t)]
      simp only [D0, cutoff_eq_zero hR hnorm, cutoffCoeff_eq_zero_of_ge hR hnorm]
      ring
    change ∫ t : ℝ, D0 (gam t) = 0
    rw [integral_real_eq_intervalIntegral_of_zero (by positivity : 0 < 2 * RR) hzero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF0_deriv t)
      ((hD0_cont.comp hgam_cont).intervalIntegrable _ _)]
    have hF_pos : F0 (2 * RR) = 0 := by
      have hn : 2 * RR ≤ ‖gam (2 * RR)‖ := by
        have hsq : (2 * RR) ^ 2 ≤ ‖gam (2 * RR)‖ ^ 2 := by
          rw [norm_sq_E3]
          change (2 * RR) ^ 2 ≤ (2 * RR) ^ 2 + y ^ 2 + z ^ 2
          nlinarith [sq_nonneg y, sq_nonneg z]
        nlinarith [norm_nonneg (gam (2 * RR))]
      simp [F0, cutoff_eq_zero hR hn]
    have hF_neg : F0 (-(2 * RR)) = 0 := by
      have hn : 2 * RR ≤ ‖gam (-(2 * RR))‖ := by
        have hsq : (2 * RR) ^ 2 ≤ ‖gam (-(2 * RR))‖ ^ 2 := by
          rw [norm_sq_E3]
          change (2 * RR) ^ 2 ≤ (-(2 * RR)) ^ 2 + y ^ 2 + z ^ 2
          nlinarith [sq_nonneg y, sq_nonneg z]
        nlinarith [norm_nonneg (gam (-(2 * RR)))]
      simp [F0, cutoff_eq_zero hR hn]
    rw [hF_pos, hF_neg, sub_self]
  have hD1_int_zero : ∫ xx : E3, D1 xx = 0 := by
    refine integral_E3_eq_zero_of_equiv e3ToProd1 hD1_cont hD1_supp fun x z hx => ?_
    let gam : ℝ → E3 := fun t => !₂[x, t, z]
    have hgam_eq : gam = fun t => x • basisVec 0 + t • basisVec 1 + z • basisVec 2 := by
      funext t; exact vec_eq_sum_basis x t z
    have hgam_deriv : ∀ t : ℝ, HasDerivAt gam (basisVec 1) t := by
      intro t
      rw [hgam_eq]
      have h1 : HasDerivAt (fun s : ℝ => s • basisVec 1) ((1 : ℝ) • basisVec 1) t :=
        (hasDerivAt_id t).smul_const (basisVec 1)
      rw [one_smul] at h1
      exact (h1.const_add (x • basisVec 0)).add_const (z • basisVec 2)
    have hgam_cont : Continuous gam :=
      continuous_iff_continuousAt.mpr fun t => (hgam_deriv t).continuousAt
    let F1 : ℝ → ℝ := fun t => cutoff RR (gam t) * psi (gam t) ^ 2 * (t / (x ^ 2 + t ^ 2))
    have hF1_deriv : ∀ t : ℝ, HasDerivAt F1 (D1 (gam t)) t := by
      intro t
      have hs2_ne : x ^ 2 + t ^ 2 ≠ 0 := by positivity
      have hrho_d : HasDerivAt (fun s => cutoff RR (gam s)) (cutoffCoeff RR (gam t) * t) t := by
        have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_cutoff RR (gam t))).comp_hasDerivAt
          t (hgam_deriv t)
        simpa [Function.comp_def, toDual_apply_eq, real_inner_smul_left,
          inner_basisVec, gam, vec_apply_1] using h1
      have hpsi_d : HasDerivAt (fun s => psi (gam s)) (t * MM (gam t) 2) t := by
        have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hgrad (gam t))).comp_hasDerivAt
          t (hgam_deriv t)
        simpa [Function.comp_def, toDual_apply_eq, inner_basisVec,
          cross_1, azimuthal_0, azimuthal_2, gam, vec_apply_1] using h1
      have hpsi2_d : HasDerivAt (fun s => psi (gam s) ^ 2)
          (2 * psi (gam t) * (t * MM (gam t) 2)) t := by
        have h1 := hpsi_d.fun_mul hpsi_d
        convert h1 using 1
        · funext s; ring
        · ring
      have hrat_d : HasDerivAt (fun s => s / (x ^ 2 + s ^ 2))
          ((x ^ 2 - t ^ 2) / (x ^ 2 + t ^ 2) ^ 2) t := by
        have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
        have hden : HasDerivAt (fun s : ℝ => x ^ 2 + s ^ 2) (2 * t) t := by
          have h1 := hid.fun_mul hid
          convert h1.const_add (x ^ 2) using 1
          · funext s; ring
          · ring
        have h1 := hid.fun_div hden hs2_ne
        convert h1 using 1
        ring
      have hprod := (hrho_d.fun_mul hpsi2_d).fun_mul hrat_d
      convert hprod using 1
      have hpsih : psi (gam t) = (x ^ 2 + t ^ 2) * hh (gam t) := by
        simpa [gam, vec_apply_0, vec_apply_1] using poloidalFlux_eq_mul_fluxAux hB (gam t)
      rw [hpsih]
      change cutoffCoeff RR (gam t) * (t ^ 2 * (x ^ 2 + t ^ 2) * hh (gam t) ^ 2) +
        2 * cutoff RR (gam t) * (t ^ 2 * hh (gam t) * MM (gam t) 2) +
        cutoff RR (gam t) * hh (gam t) ^ 2 * (x ^ 2 - t ^ 2) = _
      field_simp
    have hzero : ∀ t : ℝ, 2 * RR ≤ |t| → D1 (gam t) = 0 := by
      intro t ht
      have hnorm : 2 * RR ≤ ‖gam t‖ := by
        have hsq : t ^ 2 ≤ ‖gam t‖ ^ 2 := by
          rw [norm_sq_E3]
          change t ^ 2 ≤ x ^ 2 + t ^ 2 + z ^ 2
          nlinarith [sq_nonneg x, sq_nonneg z]
        have habs : (2 * RR) ^ 2 ≤ t ^ 2 := by
          rw [← sq_abs t]
          exact pow_le_pow_left₀ (by positivity) ht 2
        nlinarith [norm_nonneg (gam t)]
      simp only [D1, cutoff_eq_zero hR hnorm, cutoffCoeff_eq_zero_of_ge hR hnorm]
      ring
    change ∫ t : ℝ, D1 (gam t) = 0
    rw [integral_real_eq_intervalIntegral_of_zero (by positivity : 0 < 2 * RR) hzero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF1_deriv t)
      ((hD1_cont.comp hgam_cont).intervalIntegrable _ _)]
    have hF_pos : F1 (2 * RR) = 0 := by
      have hn : 2 * RR ≤ ‖gam (2 * RR)‖ := by
        have hsq : (2 * RR) ^ 2 ≤ ‖gam (2 * RR)‖ ^ 2 := by
          rw [norm_sq_E3]
          change (2 * RR) ^ 2 ≤ x ^ 2 + (2 * RR) ^ 2 + z ^ 2
          nlinarith [sq_nonneg x, sq_nonneg z]
        nlinarith [norm_nonneg (gam (2 * RR))]
      simp [F1, cutoff_eq_zero hR hn]
    have hF_neg : F1 (-(2 * RR)) = 0 := by
      have hn : 2 * RR ≤ ‖gam (-(2 * RR))‖ := by
        have hsq : (2 * RR) ^ 2 ≤ ‖gam (-(2 * RR))‖ ^ 2 := by
          rw [norm_sq_E3]
          change (2 * RR) ^ 2 ≤ x ^ 2 + (-(2 * RR)) ^ 2 + z ^ 2
          nlinarith [sq_nonneg x, sq_nonneg z]
        nlinarith [norm_nonneg (gam (-(2 * RR)))]
      simp [F1, cutoff_eq_zero hR hn]
    rw [hF_pos, hF_neg, sub_self]
  have hsum : ∀ xx, D0 xx + D1 xx =
      cutoffCoeff RR xx * psi xx ^ 2 + 2 * cutoff RR xx * psi xx * MM xx 2 := by
    intro xx
    simp only [D0, D1, psi, hh]
    rw [poloidalFlux_eq_mul_fluxAux hB xx]
    ring
  have hpsi_cont : Continuous psi :=
    continuous_iff_continuousAt.mpr fun xx => (hgrad xx).differentiableAt.continuousAt
  have hint1 : Integrable (fun xx => cutoffCoeff RR xx * psi xx ^ 2) volume :=
    (hgR_cont.mul (hpsi_cont.pow 2)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_outside (RR := 2 * RR) fun xx hx => by
        change cutoffCoeff RR xx * psi xx ^ 2 = 0
        rw [cutoffCoeff_eq_zero_of_gt hR hx, zero_mul])
  have hint2 : Integrable (fun xx => 2 * cutoff RR xx * psi xx * MM xx 2) volume :=
    (((continuous_const.mul hrho_cont).mul hpsi_cont).mul hM2_cont).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_outside (RR := 2 * RR) fun xx hx => by
        change 2 * cutoff RR xx * psi xx * MM xx 2 = 0
        rw [cutoff_eq_zero hR hx.le]; ring)
  have htot : (∫ xx, cutoffCoeff RR xx * psi xx ^ 2) +
      (∫ xx, 2 * cutoff RR xx * psi xx * MM xx 2) = 0 := by
    rw [← integral_add hint1 hint2]
    have : (fun xx => cutoffCoeff RR xx * psi xx ^ 2 +
        2 * cutoff RR xx * psi xx * MM xx 2) = fun xx => D0 xx + D1 xx :=
      funext fun xx => (hsum xx).symm
    rw [this, integral_add (hD0_cont.integrable_of_hasCompactSupport hD0_supp)
      (hD1_cont.integrable_of_hasCompactSupport hD1_supp), hD0_int_zero, hD1_int_zero, add_zero]
  linarith

private lemma volume_real_closedBall_E3 {rr : ℝ} (hr : 0 < rr) :
    volume.real (Metric.closedBall (0 : E3) rr) =
      rr ^ 3 * volume.real (Metric.closedBall (0 : E3) 1) := by
  rw [Measure.addHaar_real_closedBall' volume (0 : E3) hr.le, finrank_euclideanSpace_fin]

private lemma norm_integral_le_of_support_closedBall {ff : E3 → ℝ} {rr MM : ℝ}
    (hr : 0 < rr) (hf_cont : Continuous ff)
    (hzero : ∀ xx, rr < ‖xx‖ → ff xx = 0)
    (hbdd : ∀ xx, ‖xx‖ ≤ rr → ‖ff xx‖ ≤ MM) :
    ‖∫ xx, ff xx‖ ≤ MM * (rr ^ 3 * volume.real (Metric.closedBall (0 : E3) 1)) := by
  set K := Metric.closedBall (0 : E3) rr
  have heq : ∫ xx, ff xx = ∫ xx in K, ff xx := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun xx hx => hzero xx ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx
  have hf_int : Integrable ff volume :=
    hf_cont.integrable_of_hasCompactSupport (hasCompactSupport_of_zero_outside hzero)
  rw [heq, ← volume_real_closedBall_E3 hr]
  calc ‖∫ xx in K, ff xx‖
      ≤ ∫ xx in K, ‖ff xx‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in K, MM := by
        refine setIntegral_mono_on hf_int.norm.integrableOn
          (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : E3) rr))
          measurableSet_closedBall ?_
        intro xx hx
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        exact hbdd xx hx
    _ = MM * volume.real K := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

/-! ### The Grad–Shafranov energy identity -/

/-- `∫_{ℝ³} |∇ψ|² = μ₀ ∫_Ω ψ J·k`, the weak form of
`s (ψ Δ*ψ + |∇ψ|²) = ∂_s (s ψ ∂_s ψ - ψ²) + ∂_z (s ψ ∂_z ψ)`. -/
theorem integral_gradient_poloidalFlux_sq {mu0 : ℝ} {Om : Set E3} {JJ BB : E3 → E3}
    (hB : Continuous BB) (hdec : ∃ CC R0 : ℝ, 0 < R0 ∧ ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3)
    (hF : IsFieldOf mu0 Om JJ BB) (hO : MeasurableSet Om) (hb : Bornology.IsBounded Om)
    (hJ : IntegrableOn JJ Om) :
    Integrable (fun xx => ‖∇ (poloidalFlux BB) xx‖ ^ 2) ∧
      ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2
        = mu0 * ∫ xx in Om, poloidalFlux BB xx * ⟪JJ xx, azimuthal xx⟫ := by
  have _ := hJ
  set psi := poloidalFlux BB
  set MM := axMeanField BB
  have hgrad : ∀ xx, HasGradientAt psi (cross (azimuthal xx) (MM xx)) xx :=
    hasGradientAt_poloidalFlux hB hF.gauss
  have hgrad_eq : ∀ xx, ∇ psi xx = cross (azimuthal xx) (MM xx) :=
    fun xx => (hgrad xx).gradient
  have hpsi_cd : ContDiff ℝ 1 psi := contDiff_poloidalFlux hB hF.gauss
  have hpsi_cont : Continuous psi := hpsi_cd.continuous
  have hgrad_cont : Continuous (∇ psi) := by
    have : ∇ psi = fun xx => cross (azimuthal xx) (MM xx) := funext hgrad_eq
    rw [this]
    exact continuous_cross azimuthalCLM.continuous (continuous_axMeanField hB)
  rcases poloidalFlux_decay hB hdec hF.gauss with ⟨Cpsi, hCpsi_nn, hCpsi⟩
  have hInt : Integrable (fun xx => ‖∇ psi xx‖ ^ 2) volume := by
    have hpow : Integrable (fun xx : E3 => (1 + ‖xx‖) ^ (-(4 : ℝ))) volume :=
      integrable_one_add_norm (r := 4) (by rw [finrank_euclideanSpace_fin]; norm_num)
    refine (hpow.const_mul (Cpsi ^ 2)).mono' (hgrad_cont.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun xx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hpos : 0 < 1 + ‖xx‖ := by positivity
    have h2 : ‖∇ psi xx‖ ^ 2 ≤ (Cpsi / (1 + ‖xx‖) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hCpsi xx).2 2
    have hrpow : (1 + ‖xx‖) ^ (-(4 : ℝ)) = ((1 + ‖xx‖) ^ 4)⁻¹ := by
      rw [Real.rpow_neg hpos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrpow]
    calc ‖∇ psi xx‖ ^ 2 ≤ (Cpsi / (1 + ‖xx‖) ^ 2) ^ 2 := h2
      _ = Cpsi ^ 2 * ((1 + ‖xx‖) ^ 4)⁻¹ := by field_simp <;> ring
  refine ⟨hInt, ?_⟩
  rcases hdec with ⟨C0, R0, hR0, hBdec⟩
  have hC0 : 0 ≤ C0 := by
    have hnorm : ‖R0 • basisVec 0‖ = R0 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0, norm_basisVec, mul_one]
    have h0 := hBdec (R0 • basisVec 0) (by rw [hnorm])
    rw [hnorm] at h0
    have hnn : 0 ≤ C0 / R0 ^ 3 := le_trans (norm_nonneg _) h0
    have hpow : 0 < R0 ^ 3 := pow_pos hR0 3
    have hmul := mul_nonneg hnn hpow.le
    rwa [div_mul_cancel₀ _ hpow.ne'] at hmul
  rcases exists_bound_deriv_bump14 with ⟨Cb, hCb_nn, hCb⟩
  rcases hb.subset_closedBall (0 : E3) with ⟨ROm, hROm⟩
  let Rn : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hRn_pos : ∀ n, 0 < Rn n := fun n => by positivity
  let T1 : ℕ → ℝ := fun n => ∫ xx, cutoff (Rn n) xx * ‖∇ psi xx‖ ^ 2
  let T2 : ℕ → ℝ := fun n =>
    ∫ xx, psi xx * ⟪MM xx, cross (cutoffCoeff (Rn n) xx • xx) (azimuthal xx)⟫
  let T3 : ℕ → ℝ := fun n =>
    ∫ xx, 2 * cutoff (Rn n) xx * psi xx * MM xx 2
  have hsplit : ∀ n : ℕ, ROm ≤ Rn n →
      mu0 * ∫ xx in Om, psi xx * ⟪JJ xx, azimuthal xx⟫ = T1 n + T2 n + T3 n := by
    intro n hn
    set RR := Rn n
    have hR : 0 < RR := hRn_pos n
    let ch : E3 → ℝ := fun xx => cutoff RR xx * psi xx
    let Phi : E3 → E3 := fun xx => ch xx • azimuthal xx
    have hch_cd : ContDiff ℝ 1 ch := (contDiff_cutoff RR).mul hpsi_cd
    have hPhi_cd : ContDiff ℝ 1 Phi := hch_cd.smul azimuthalCLM.contDiff
    have hPhi_supp : HasCompactSupport Phi :=
      hasCompactSupport_of_zero_outside (RR := 2 * RR) fun xx hx => by
        simp [Phi, ch, cutoff_eq_zero hR hx.le]
    have hamp := hF.ampere Phi hPhi_cd hPhi_supp
    have hOm_eq : ∫ xx in Om, ⟪JJ xx, Phi xx⟫ =
        ∫ xx in Om, psi xx * ⟪JJ xx, azimuthal xx⟫ := by
      refine setIntegral_congr_fun hO fun xx hx => ?_
      have hxle : ‖xx‖ ≤ RR := by
        have hmem := hROm hx
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact le_trans hmem hn
      simp only [Phi, ch, cutoff_eq_one hR hxle, one_mul, real_inner_smul_right]
    rw [hOm_eq] at hamp
    rw [← hamp]
    have hgrad_ch : ∀ xx, ∇ ch xx =
        psi xx • (cutoffCoeff RR xx • xx) + cutoff RR xx • ∇ psi xx := by
      intro xx
      have h1 := hasGradientAt_mul (hasGradientAt_cutoff RR xx) (hgrad xx)
      rw [h1.gradient, hgrad_eq xx]
    let WW : E3 → E3 := fun xx => curl Phi xx
    have hW_eq : ∀ xx, WW xx = cross (∇ ch xx) (azimuthal xx) + (2 * ch xx) • basisVec 2 :=
      fun xx => curl_smul_azimuthal hch_cd xx
    have hW_cont : Continuous WW := by
      have : WW = fun xx => cross (∇ ch xx) (azimuthal xx) + (2 * ch xx) • basisVec 2 :=
        funext hW_eq
      rw [this]
      exact (continuous_cross (continuous_gradient hch_cd) azimuthalCLM.continuous).add
        ((continuous_const.mul hch_cd.continuous).smul continuous_const)
    have hW_supp : HasCompactSupport WW :=
      hasCompactSupport_of_zero_outside (RR := 2 * RR) fun xx hx => by
        rw [hW_eq xx, hgrad_ch xx]
        simp [ch, cutoff_eq_zero hR hx.le, cutoffCoeff_eq_zero_of_gt hR hx, cross_zero_left]
    have hW_rot : ∀ tt xx, WW (rotZ tt xx) = rotZ tt (WW xx) := by
      intro tt xx
      have hpsi_rot : psi (rotZ tt xx) = psi xx := poloidalFlux_rotZ BB tt xx
      have hMM_rot : MM (rotZ tt xx) = rotZ tt (MM xx) := axMeanField_rotZ BB tt xx
      rw [hW_eq (rotZ tt xx), hW_eq xx, hgrad_ch (rotZ tt xx), hgrad_ch xx]
      have hch_rot : ch (rotZ tt xx) = ch xx := by
        simp only [ch, cutoff_rotZ, hpsi_rot]
      have hgrad_psi_rot : ∇ psi (rotZ tt xx) = rotZ tt (∇ psi xx) := by
        rw [hgrad_eq, hgrad_eq, azimuthal_rotZ, hMM_rot, ← rotZ_cross]
      have hgrad_ch_rot :
          psi (rotZ tt xx) • (cutoffCoeff RR (rotZ tt xx) • rotZ tt xx) +
            cutoff RR (rotZ tt xx) • ∇ psi (rotZ tt xx) =
          rotZ tt (psi xx • (cutoffCoeff RR xx • xx) + cutoff RR xx • ∇ psi xx) := by
        rw [hpsi_rot, cutoffCoeff_rotZ, cutoff_rotZ, hgrad_psi_rot,
          rotZ_add, rotZ_smul, rotZ_smul, rotZ_smul]
      rw [hgrad_ch_rot, azimuthal_rotZ, ← rotZ_cross, hch_rot, rotZ_add, rotZ_smul,
        rotZ_basisVec2]
    rw [integral_inner_eq_integral_axMeanField hB hW_cont hW_supp hW_rot]
    have hpt : ∀ xx, ⟪MM xx, WW xx⟫ =
        (cutoff RR xx * ‖∇ psi xx‖ ^ 2 +
          psi xx * ⟪MM xx, cross (cutoffCoeff RR xx • xx) (azimuthal xx)⟫) +
        2 * cutoff RR xx * psi xx * MM xx 2 := by
      intro xx
      rw [hW_eq xx, hgrad_ch xx, cross_add_left,
        cross_smul_left (psi xx) (cutoffCoeff RR xx • xx),
        cross_smul_left (cutoff RR xx) (∇ psi xx),
        inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, inner_basisVec]
      have hsq : ⟪MM xx, cross (∇ psi xx) (azimuthal xx)⟫ = ‖∇ psi xx‖ ^ 2 := by
        rw [inner_cross_cyclic, ← hgrad_eq xx, real_inner_self_eq_norm_sq]
      rw [hsq]
      simp only [ch]
      ring
    refine (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans ?_
    have hf1_int : Integrable (fun xx => cutoff RR xx * ‖∇ psi xx‖ ^ 2) volume :=
      ((contDiff_cutoff RR).continuous.mul (hgrad_cont.norm.pow 2)).integrable_of_hasCompactSupport
        (hasCompactSupport_of_zero_outside (RR := 2 * RR) fun xx hx => by
          change cutoff RR xx * ‖∇ psi xx‖ ^ 2 = 0
          rw [cutoff_eq_zero hR hx.le, zero_mul])
    have hf2_int : Integrable
        (fun xx => psi xx * ⟪MM xx, cross (cutoffCoeff RR xx • xx) (azimuthal xx)⟫) volume :=
      (hpsi_cont.mul ((continuous_axMeanField hB).inner
        (continuous_cross ((continuous_cutoffCoeff RR).smul continuous_id)
          azimuthalCLM.continuous))).integrable_of_hasCompactSupport
        (hasCompactSupport_of_zero_outside (RR := 2 * RR) fun xx hx => by
          change psi xx * ⟪MM xx, cross (cutoffCoeff RR xx • xx) (azimuthal xx)⟫ = 0
          rw [cutoffCoeff_eq_zero_of_gt hR hx, zero_smul, cross_zero_left, inner_zero_right,
            mul_zero])
    have hf3_int : Integrable (fun xx => 2 * cutoff RR xx * psi xx * MM xx 2) volume :=
      (((continuous_const.mul (contDiff_cutoff RR).continuous).mul hpsi_cont).mul
        ((coordCLM 2).continuous.comp (continuous_axMeanField hB))).integrable_of_hasCompactSupport
        (hasCompactSupport_of_zero_outside (RR := 2 * RR) fun xx hx => by
          change 2 * cutoff RR xx * psi xx * MM xx 2 = 0
          rw [cutoff_eq_zero hR hx.le]; ring)
    rw [integral_add (hf1_int.fun_add hf2_int) hf3_int, integral_add hf1_int hf2_int]
  have hT1 : Tendsto T1 atTop (𝓝 (∫ xx, ‖∇ psi xx‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun xx => ‖∇ psi xx‖ ^ 2) ?_ hInt ?_ ?_
    · intro n
      exact ((contDiff_cutoff (Rn n)).continuous.mul
        (hgrad_cont.norm.pow 2)).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun xx => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (cutoff_nonneg _ _) (sq_nonneg _))]
      calc cutoff (Rn n) xx * ‖∇ psi xx‖ ^ 2
          ≤ 1 * ‖∇ psi xx‖ ^ 2 := by gcongr; exact cutoff_le_one _ _
        _ = ‖∇ psi xx‖ ^ 2 := one_mul _
    · refine Filter.Eventually.of_forall fun xx => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge ‖xx‖
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
      have hle : ‖xx‖ ≤ Rn n := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        dsimp only [Rn]
        linarith
      change ‖∇ psi xx‖ ^ 2 = cutoff (Rn n) xx * ‖∇ psi xx‖ ^ 2
      rw [cutoff_eq_one (hRn_pos n) hle, one_mul]
  have hT2 : Tendsto T2 atTop (𝓝 0) := by
    obtain ⟨N0, hN0⟩ := exists_nat_ge R0
    set V1 := volume.real (Metric.closedBall (0 : E3) 1)
    set K2 := 64 * Cpsi * C0 * Cb * V1
    have hlim : Tendsto (fun n : ℕ => K2 / Rn n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_nat_add_one_atTop
    refine squeeze_zero_norm' (eventually_atTop.2 ⟨N0, fun n hn => ?_⟩) hlim
    set RR := Rn n
    have hR : 0 < RR := hRn_pos n
    have hR0_le : R0 ≤ RR := by
      have : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      dsimp only [RR, Rn]
      linarith
    have hf_cont : Continuous
        (fun xx => psi xx * ⟪MM xx, cross (cutoffCoeff RR xx • xx) (azimuthal xx)⟫) :=
      hpsi_cont.mul ((continuous_axMeanField hB).inner
        (continuous_cross ((continuous_cutoffCoeff RR).smul continuous_id) azimuthalCLM.continuous))
    have hzero : ∀ xx, 2 * RR < ‖xx‖ →
        psi xx * ⟪MM xx, cross (cutoffCoeff RR xx • xx) (azimuthal xx)⟫ = 0 := by
      intro xx hx
      rw [cutoffCoeff_eq_zero_of_gt hR hx, zero_smul, cross_zero_left, inner_zero_right, mul_zero]
    have hbdd : ∀ xx, ‖xx‖ ≤ 2 * RR →
        ‖psi xx * ⟪MM xx, cross (cutoffCoeff RR xx • xx) (azimuthal xx)⟫‖ ≤
          8 * Cpsi * C0 * Cb / RR ^ 4 := by
      intro xx hxle
      by_cases hlt : ‖xx‖ < RR
      · rw [cutoffCoeff_eq_zero_of_lt hR hlt, zero_smul, cross_zero_left, inner_zero_right,
          mul_zero, norm_zero]
        positivity
      · push_neg at hlt
        have hpsi_b : |psi xx| ≤ Cpsi / RR :=
          le_trans (hCpsi xx).1 (by gcongr; linarith)
        have hM_b : ‖MM xx‖ ≤ C0 / RR ^ 3 := by
          refine norm_axMeanField_le fun tt => ?_
          have hrx : R0 ≤ ‖rotZ tt xx‖ := by rw [norm_rotZ]; exact le_trans hR0_le hlt
          calc ‖BB (rotZ tt xx)‖ ≤ C0 / ‖rotZ tt xx‖ ^ 3 := hBdec _ hrx
            _ = C0 / ‖xx‖ ^ 3 := by rw [norm_rotZ]
            _ ≤ C0 / RR ^ 3 := by gcongr
        have hcoeff_b : ‖cutoffCoeff RR xx • xx‖ ≤ 4 * Cb / RR := by
          rw [norm_smul, cutoffCoeff, Real.norm_eq_abs, abs_mul,
            abs_of_pos (show 0 < 2 / RR ^ 2 by positivity)]
          calc |deriv bump14 (‖xx‖ ^ 2 / RR ^ 2)| * (2 / RR ^ 2) * ‖xx‖
              ≤ Cb * (2 / RR ^ 2) * (2 * RR) := by gcongr; exact hCb _
            _ = 4 * Cb / RR := by field_simp <;> ring
        have hk_b : ‖azimuthal xx‖ ≤ 2 * RR := le_trans (norm_azimuthal_le xx) hxle
        rw [norm_mul, Real.norm_eq_abs]
        calc |psi xx| * ‖⟪MM xx, cross (cutoffCoeff RR xx • xx) (azimuthal xx)⟫‖
            ≤ |psi xx| * (‖MM xx‖ * ‖cross (cutoffCoeff RR xx • xx) (azimuthal xx)‖) := by
              gcongr
              rw [Real.norm_eq_abs]
              exact abs_real_inner_le_norm _ _
          _ ≤ |psi xx| * (‖MM xx‖ * (‖cutoffCoeff RR xx • xx‖ * ‖azimuthal xx‖)) := by
              gcongr
              exact norm_cross_le _ _
          _ ≤ (Cpsi / RR) * ((C0 / RR ^ 3) * ((4 * Cb / RR) * (2 * RR))) := by gcongr
          _ = 8 * Cpsi * C0 * Cb / RR ^ 4 := by field_simp <;> ring
    calc ‖T2 n‖
        ≤ (8 * Cpsi * C0 * Cb / RR ^ 4) * ((2 * RR) ^ 3 * V1) :=
          norm_integral_le_of_support_closedBall (by positivity) hf_cont hzero hbdd
      _ = K2 / RR := by dsimp only [K2]; field_simp <;> ring
  have hT3 : Tendsto T3 atTop (𝓝 0) := by
    set V1 := volume.real (Metric.closedBall (0 : E3) 1)
    set K3 := 16 * Cb * Cpsi ^ 2 * V1
    have hlim : Tendsto (fun n : ℕ => K3 / Rn n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_nat_add_one_atTop
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun n => ?_) hlim
    set RR := Rn n
    have hR : 0 < RR := hRn_pos n
    have hT3_eq : T3 n = -∫ xx, cutoffCoeff RR xx * psi xx ^ 2 :=
      integral_two_cutoff_flux_axMean_two hB hF.gauss hR
    rw [hT3_eq, norm_neg]
    have hf_cont : Continuous (fun xx => cutoffCoeff RR xx * psi xx ^ 2) :=
      (continuous_cutoffCoeff RR).mul (hpsi_cont.pow 2)
    have hzero : ∀ xx, 2 * RR < ‖xx‖ → cutoffCoeff RR xx * psi xx ^ 2 = 0 := by
      intro xx hx
      rw [cutoffCoeff_eq_zero_of_gt hR hx, zero_mul]
    have hbdd : ∀ xx, ‖xx‖ ≤ 2 * RR →
        ‖cutoffCoeff RR xx * psi xx ^ 2‖ ≤ 2 * Cb * Cpsi ^ 2 / RR ^ 4 := by
      intro xx _
      by_cases hlt : ‖xx‖ < RR
      · rw [cutoffCoeff_eq_zero_of_lt hR hlt, zero_mul, norm_zero]
        positivity
      · push_neg at hlt
        have hpsi_b : psi xx ^ 2 ≤ (Cpsi / RR) ^ 2 := by
          rw [← sq_abs (psi xx)]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (le_trans (hCpsi xx).1 (by gcongr; linarith)) 2
        have hcoeff_b : |cutoffCoeff RR xx| ≤ 2 * Cb / RR ^ 2 := by
          rw [cutoffCoeff, abs_mul, abs_of_pos (show 0 < 2 / RR ^ 2 by positivity)]
          calc |deriv bump14 (‖xx‖ ^ 2 / RR ^ 2)| * (2 / RR ^ 2)
              ≤ Cb * (2 / RR ^ 2) := by gcongr; exact hCb _
            _ = 2 * Cb / RR ^ 2 := by ring
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
        calc |cutoffCoeff RR xx| * psi xx ^ 2
            ≤ (2 * Cb / RR ^ 2) * (Cpsi / RR) ^ 2 := by gcongr
          _ = 2 * Cb * Cpsi ^ 2 / RR ^ 4 := by field_simp <;> ring
    calc ‖∫ xx, cutoffCoeff RR xx * psi xx ^ 2‖
        ≤ (2 * Cb * Cpsi ^ 2 / RR ^ 4) * ((2 * RR) ^ 3 * V1) :=
          norm_integral_le_of_support_closedBall (by positivity) hf_cont hzero hbdd
      _ = K3 / RR := by dsimp only [K3]; field_simp <;> ring
  have hRHS : Tendsto (fun n => T1 n + T2 n + T3 n) atTop (𝓝 (∫ xx, ‖∇ psi xx‖ ^ 2)) := by
    simpa [add_zero] using (hT1.add hT2).add hT3
  obtain ⟨NOm, hNOm⟩ := exists_nat_ge ROm
  have hLHS : Tendsto (fun n => T1 n + T2 n + T3 n) atTop
      (𝓝 (mu0 * ∫ xx in Om, psi xx * ⟪JJ xx, azimuthal xx⟫)) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨NOm, fun n hn => ?_⟩)
    exact hsplit n (by
      have : (NOm : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      dsimp only [Rn]
      linarith)
  exact tendsto_nhds_unique hRHS hLHS

end DynamoLaws
