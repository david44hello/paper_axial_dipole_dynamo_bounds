-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Complex interpolation of a bilinear form between two symmetric endpoints

The Riesz–Thorin argument for a bilinear form on step functions with values in `ℂ³`, between the
endpoint exponents `(2, 6/5)` and `(6/5, 2)`.
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open Set Filter Topology

/-- Complex three-dimensional Hilbert space. -/
abbrev C3 := EuclideanSpace ℂ (Fin 3)

private lemma differentiable_finset_sum {α : Type*} (s : Finset α)
    {g : α → ℂ → ℂ} (hg : ∀ i ∈ s, Differentiable ℂ (g i)) :
    Differentiable ℂ (fun z => ∑ i ∈ s, g i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using differentiable_const (0 : ℂ)
  | @insert a s ha ih =>
    have hfun : (fun z => ∑ i ∈ insert a s, g i z) = fun z => g a z + ∑ i ∈ s, g i z := by
      funext z
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma strip_norm_le {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    {B M : ℝ} (hM : 0 < M)
    (hB : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖F z‖ ≤ B)
    (h0 : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ M)
    (h1 : ∀ z : ℂ, z.re = 1 → ‖F z‖ ≤ M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖F (t : ℂ)‖ ≤ M := by
  rcases ht0.eq_or_lt with rfl | ht0'
  · exact h0 _ (by simp)
  rcases ht1.eq_or_lt with rfl | ht1'
  · exact h1 _ (by simp)
  have hB0 : 0 ≤ B := le_trans (norm_nonneg (F 0)) (hB 0 (by simp) (by simp))
  have h_eps : ∀ ε : ℝ, 0 < ε → ‖F (t : ℂ)‖ ≤ Real.exp ε * M := by
    intro ε hε
    let Y : ℝ := max 1 (B / (M * ε) + 1)
    have hY1 : 1 ≤ Y := le_max_left _ _
    have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
    have hY_bound : B / (M * ε) + 1 ≤ Y := le_max_right _ _
    let G : ℂ → ℂ := fun z => Complex.exp ((ε : ℂ) * z ^ 2) * F z
    have hG_diff : Differentiable ℂ G :=
      (Complex.differentiable_exp.comp ((differentiable_id.pow 2).const_mul (ε : ℂ))).mul hF_diff
    have hG_norm : ∀ z : ℂ, ‖G z‖ = Real.exp (ε * (z.re ^ 2 - z.im ^ 2)) * ‖F z‖ := by
      intro z
      simp only [G, norm_mul, Complex.norm_exp]
      have hre : ((ε : ℂ) * z ^ 2).re = ε * (z.re ^ 2 - z.im ^ 2) := by
        simp [sq, Complex.mul_re]
      rw [hre]
    let U : Set ℂ := (Complex.re ⁻¹' Ioo (0 : ℝ) 1) ∩ (Complex.im ⁻¹' Ioo (-Y) Y)
    have hU_open : IsOpen U :=
      (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
    have hU_bdd : Bornology.IsBounded U := by
      have hball : Bornology.IsBounded (Metric.closedBall (0 : ℂ) (1 + Y)) :=
        Metric.isBounded_closedBall
      refine hball.subset fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have hre : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1.1], le_of_lt hz.1.2⟩
      have him : |z.im| ≤ Y := abs_le.mpr ⟨le_of_lt hz.2.1, le_of_lt hz.2.2⟩
      have htri : ‖z‖ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := by
        simpa [Complex.re_add_im z] using norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
      simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs] at htri
      linarith
    have hU_cl : closure U ⊆ (Complex.re ⁻¹' Icc (0 : ℝ) 1) ∩ (Complex.im ⁻¹' Icc (-Y) Y) := by
      refine closure_minimal (fun z hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩) ?_
      exact (isClosed_Icc.preimage Complex.continuous_re).inter
        (isClosed_Icc.preimage Complex.continuous_im)
    have h_frontier : ∀ z ∈ frontier U, ‖G z‖ ≤ Real.exp ε * M := by
      intro z hz
      have hz_cl : z ∈ (Complex.re ⁻¹' Icc (0 : ℝ) 1) ∩ (Complex.im ⁻¹' Icc (-Y) Y) :=
        hU_cl hz.1
      have hz_not : z ∉ U := by
        simpa [hU_open.interior_eq] using hz.2
      have hre0 : 0 ≤ z.re := hz_cl.1.1
      have hre1 : z.re ≤ 1 := hz_cl.1.2
      have him0 : -Y ≤ z.im := hz_cl.2.1
      have him1 : z.im ≤ Y := hz_cl.2.2
      rw [hG_norm]
      have hcases : z.re = 0 ∨ z.re = 1 ∨ z.im = -Y ∨ z.im = Y := by
        by_contra h
        push_neg at h
        apply hz_not
        exact ⟨⟨lt_of_le_of_ne hre0 (Ne.symm h.1), lt_of_le_of_ne hre1 h.2.1⟩,
               ⟨lt_of_le_of_ne him0 (Ne.symm h.2.2.1), lt_of_le_of_ne him1 h.2.2.2⟩⟩
      have hzre_sq : z.re ^ 2 ≤ 1 := by
        simpa [sq] using mul_le_mul hre1 hre1 hre0 zero_le_one
      have him_case : z.im ^ 2 = Y ^ 2 →
          Real.exp (ε * (z.re ^ 2 - z.im ^ 2)) * ‖F z‖ ≤ Real.exp ε * M := by
        intro him_sq
        have hY_sq : B / (M * ε) ≤ Y ^ 2 := by nlinarith
        have hB_le : B ≤ M * (ε * Y ^ 2) := by
          have hMe : 0 < M * ε := mul_pos hM hε
          calc B ≤ Y ^ 2 * (M * ε) := (div_le_iff₀ hMe).mp hY_sq
            _ = M * (ε * Y ^ 2) := by ring
        have hB_exp : B ≤ M * Real.exp (ε * Y ^ 2) := by
          have hexp_ge : ε * Y ^ 2 + 1 ≤ Real.exp (ε * Y ^ 2) := Real.add_one_le_exp _
          nlinarith
        have hexp_le :
            Real.exp (ε * (z.re ^ 2 - z.im ^ 2)) ≤ Real.exp ε * (Real.exp (ε * Y ^ 2))⁻¹ := by
          rw [← Real.exp_neg, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          rw [him_sq]
          have hmul : ε * (z.re ^ 2 - Y ^ 2) ≤ ε * (1 - Y ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hε.le
          linarith [show ε * (1 - Y ^ 2) = ε + -(ε * Y ^ 2) by ring]
        have hFz : ‖F z‖ ≤ B := hB z hre0 hre1
        have hne : Real.exp (ε * Y ^ 2) ≠ 0 := (Real.exp_pos _).ne'
        calc Real.exp (ε * (z.re ^ 2 - z.im ^ 2)) * ‖F z‖
            ≤ (Real.exp ε * (Real.exp (ε * Y ^ 2))⁻¹) * B :=
              mul_le_mul hexp_le hFz (norm_nonneg _) (by positivity)
          _ ≤ (Real.exp ε * (Real.exp (ε * Y ^ 2))⁻¹) * (M * Real.exp (ε * Y ^ 2)) :=
              mul_le_mul_of_nonneg_left hB_exp (by positivity)
          _ = Real.exp ε * M * ((Real.exp (ε * Y ^ 2))⁻¹ * Real.exp (ε * Y ^ 2)) := by ring
          _ = Real.exp ε * M := by rw [inv_mul_cancel₀ hne, mul_one]
      have hexp_le1 : Real.exp (ε * (z.re ^ 2 - z.im ^ 2)) ≤ Real.exp ε := by
        apply Real.exp_le_exp.mpr
        have hle : z.re ^ 2 - z.im ^ 2 ≤ 1 := by linarith [sq_nonneg z.im]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hε.le
      rcases hcases with hre_eq | hre_eq | him_eq | him_eq
      · exact mul_le_mul hexp_le1 (h0 z hre_eq) (norm_nonneg _) (Real.exp_pos _).le
      · exact mul_le_mul hexp_le1 (h1 z hre_eq) (norm_nonneg _) (Real.exp_pos _).le
      · exact him_case (by rw [him_eq]; ring)
      · exact him_case (by rw [him_eq])
    have ht_mem : (t : ℂ) ∈ closure U :=
      subset_closure ⟨⟨by simpa using ht0', by simpa using ht1'⟩,
                      ⟨by simp; linarith, by simp; linarith⟩⟩
    have hGt : ‖G (t : ℂ)‖ ≤ Real.exp ε * M :=
      Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hG_diff.diffContOnCl h_frontier ht_mem
    rw [hG_norm] at hGt
    have hre_t : ((t : ℂ).re ^ 2 - (t : ℂ).im ^ 2) = t ^ 2 := by simp
    rw [hre_t] at hGt
    have hexp_ge1 : 1 ≤ Real.exp (ε * t ^ 2) := Real.one_le_exp (by positivity)
    calc ‖F (t : ℂ)‖ = 1 * ‖F (t : ℂ)‖ := (one_mul _).symm
      _ ≤ Real.exp (ε * t ^ 2) * ‖F (t : ℂ)‖ :=
        mul_le_mul_of_nonneg_right hexp_ge1 (norm_nonneg _)
      _ ≤ Real.exp ε * M := hGt
  by_contra hlt
  push_neg at hlt
  have hFt_pos : 0 < ‖F (t : ℂ)‖ := lt_trans hM hlt
  let ε : ℝ := min (1 / 2) ((‖F (t : ℂ)‖ - M) / (2 * ‖F (t : ℂ)‖))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hε_le1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le2 : ε ≤ (‖F (t : ℂ)‖ - M) / (2 * ‖F (t : ℂ)‖) := min_le_right _ _
  have h1_le : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have h2_le : (1 - ε) * Real.exp ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1_le (Real.exp_pos ε).le
    rwa [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos ε).ne'] at this
  have h3_le : (1 - ε) * ‖F (t : ℂ)‖ ≤ M := by
    calc (1 - ε) * ‖F (t : ℂ)‖
        ≤ (1 - ε) * (Real.exp ε * M) :=
          mul_le_mul_of_nonneg_left (h_eps ε hε_pos) (by linarith)
      _ = ((1 - ε) * Real.exp ε) * M := by ring
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right h2_le hM.le
      _ = M := one_mul M
  have h3' : ‖F (t : ℂ)‖ - ε * ‖F (t : ℂ)‖ ≤ M := by
    linarith [show (1 - ε) * ‖F (t : ℂ)‖ = ‖F (t : ℂ)‖ - ε * ‖F (t : ℂ)‖ by ring]
  have h4_le : ε * (2 * ‖F (t : ℂ)‖) ≤ ‖F (t : ℂ)‖ - M :=
    (le_div_iff₀ (by linarith)).mp hε_le2
  have h4' : 2 * (ε * ‖F (t : ℂ)‖) ≤ ‖F (t : ℂ)‖ - M := by
    linarith [show ε * (2 * ‖F (t : ℂ)‖) = 2 * (ε * ‖F (t : ℂ)‖) by ring]
  linarith

private lemma bilinear_interpolation_unit {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ww : ι → ℝ) (vv : κ → ℝ)
    (bb : (ι → C3) →ₗ[ℂ] (κ → C3) →ₗ[ℂ] ℂ) {MM : ℝ} (hM : 0 < MM)
    (h0 : ∀ kk ll, ‖bb kk ll‖ ≤ MM * (∑ ii, ww ii * ‖kk ii‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      * (∑ jj, vv jj * ‖ll jj‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ))
    (h1 : ∀ kk ll, ‖bb kk ll‖ ≤ MM * (∑ ii, ww ii * ‖kk ii‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ)
      * (∑ jj, vv jj * ‖ll jj‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    {aa cc : ℝ} (ha : 1 / 2 ≤ aa) (hc : 1 / 2 ≤ cc) (hac : aa + cc = 4 / 3)
    (kk : ι → C3) (ll : κ → C3)
    (hT1 : ∑ ii, ww ii * ‖kk ii‖ ^ (1 / aa) = 1)
    (hU1 : ∑ jj, vv jj * ‖ll jj‖ ^ (1 / cc) = 1) :
    ‖bb kk ll‖ ≤ MM := by
  classical
  have ha_pos : 0 < aa := by linarith
  have hc_pos : 0 < cc := by linarith
  let tt : ℝ := 3 * aa - 3 / 2
  have htt0 : 0 ≤ tt := by dsimp only [tt]; linarith
  have htt1 : tt ≤ 1 := by dsimp only [tt]; linarith
  let A : ℂ → ℂ := fun z => ((1 / 2 : ℝ) : ℂ) * (1 - z) + ((5 / 6 : ℝ) : ℂ) * z
  let C : ℂ → ℂ := fun z => ((5 / 6 : ℝ) : ℂ) * (1 - z) + ((1 / 2 : ℝ) : ℂ) * z
  have hA_re : ∀ z : ℂ, (A z).re = (1 / 2 : ℝ) * (1 - z.re) + (5 / 6 : ℝ) * z.re := by
    intro z
    simp [A, Complex.mul_re]
  have hC_re : ∀ z : ℂ, (C z).re = (5 / 6 : ℝ) * (1 - z.re) + (1 / 2 : ℝ) * z.re := by
    intro z
    simp [C, Complex.mul_re]
  have hA_t : A (tt : ℂ) = (aa : ℂ) := by
    simp only [A, tt]
    push_cast
    ring
  have hC_t : C (tt : ℂ) = (cc : ℂ) := by
    have hcc : cc = 4 / 3 - aa := by linarith
    rw [hcc]
    simp only [C, tt]
    push_cast
    ring
  have hA_diff : Differentiable ℂ A :=
    (((differentiable_const (1 : ℂ)).sub differentiable_id).const_mul _).add
      (differentiable_id.const_mul _)
  have hC_diff : Differentiable ℂ C :=
    (((differentiable_const (1 : ℂ)).sub differentiable_id).const_mul _).add
      (differentiable_id.const_mul _)
  let alpha : ι → ℂ → ℂ := fun ii z =>
    if kk ii = 0 then 0
    else ((‖kk ii‖ : ℝ) : ℂ) ^ (((aa⁻¹ : ℝ) : ℂ) * A z) * ((‖kk ii‖⁻¹ : ℝ) : ℂ)
  let beta : κ → ℂ → ℂ := fun jj z =>
    if ll jj = 0 then 0
    else ((‖ll jj‖ : ℝ) : ℂ) ^ (((cc⁻¹ : ℝ) : ℂ) * C z) * ((‖ll jj‖⁻¹ : ℝ) : ℂ)
  let K : ℂ → ι → C3 := fun z ii => alpha ii z • kk ii
  let L : ℂ → κ → C3 := fun z jj => beta jj z • ll jj
  let F : ℂ → ℂ := fun z => bb (K z) (L z)
  have hK_t : K (tt : ℂ) = kk := by
    funext ii
    by_cases h : kk ii = 0
    · simp [K, alpha, h]
    · have hpos : 0 < ‖kk ii‖ := norm_pos_iff.mpr h
      have hexp : ((aa⁻¹ : ℝ) : ℂ) * A (tt : ℂ) = 1 := by
        rw [hA_t, ← Complex.ofReal_mul, inv_mul_cancel₀ ha_pos.ne', Complex.ofReal_one]
      have hval : alpha ii (tt : ℂ) = 1 := by
        simp only [alpha, if_neg h, hexp, Complex.cpow_one]
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
      simp [K, hval]
  have hL_t : L (tt : ℂ) = ll := by
    funext jj
    by_cases h : ll jj = 0
    · simp [L, beta, h]
    · have hpos : 0 < ‖ll jj‖ := norm_pos_iff.mpr h
      have hexp : ((cc⁻¹ : ℝ) : ℂ) * C (tt : ℂ) = 1 := by
        rw [hC_t, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one]
      have hval : beta jj (tt : ℂ) = 1 := by
        simp only [beta, if_neg h, hexp, Complex.cpow_one]
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
      simp [L, hval]
  have hF_t : F (tt : ℂ) = bb kk ll := by
    simp only [F, hK_t, hL_t]
  have hK_eq : ∀ z, K z = ∑ ii : ι, alpha ii z • Pi.single ii (kk ii) := by
    intro z
    funext ii₀
    rw [Finset.sum_apply, Finset.sum_eq_single ii₀]
    · simp [K, Pi.single_eq_same]
    · intro ii _ hne
      simp [Pi.single_apply, hne, Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ ii₀) h
  have hL_eq : ∀ z, L z = ∑ jj : κ, beta jj z • Pi.single jj (ll jj) := by
    intro z
    funext jj₀
    rw [Finset.sum_apply, Finset.sum_eq_single jj₀]
    · simp [L, Pi.single_eq_same]
    · intro jj _ hne
      simp [Pi.single_apply, hne, Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ jj₀) h
  have hF_eq : ∀ z, F z =
      ∑ ii : ι, ∑ jj : κ,
        (alpha ii z * beta jj z) * bb (Pi.single ii (kk ii)) (Pi.single jj (ll jj)) := by
    intro z
    simp only [F]
    rw [hK_eq z, hL_eq z]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ii _ => Finset.sum_congr rfl fun jj _ => ?_
    ring
  have h_alpha_diff : ∀ ii, Differentiable ℂ (alpha ii) := by
    intro ii
    by_cases h : kk ii = 0
    · simp only [alpha, if_pos h]
      exact differentiable_const 0
    · have hne : ((‖kk ii‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h).ne'
      have heq : alpha ii = fun z =>
          Complex.exp (Complex.log ((‖kk ii‖ : ℝ) : ℂ) * (((aa⁻¹ : ℝ) : ℂ) * A z)) *
            ((‖kk ii‖⁻¹ : ℝ) : ℂ) := by
        funext z
        simp only [alpha, if_neg h, Complex.cpow_def_of_ne_zero hne]
      rw [heq]
      exact (Complex.differentiable_exp.comp
        ((hA_diff.const_mul _).const_mul _)).mul (differentiable_const _)
  have h_beta_diff : ∀ jj, Differentiable ℂ (beta jj) := by
    intro jj
    by_cases h : ll jj = 0
    · simp only [beta, if_pos h]
      exact differentiable_const 0
    · have hne : ((‖ll jj‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h).ne'
      have heq : beta jj = fun z =>
          Complex.exp (Complex.log ((‖ll jj‖ : ℝ) : ℂ) * (((cc⁻¹ : ℝ) : ℂ) * C z)) *
            ((‖ll jj‖⁻¹ : ℝ) : ℂ) := by
        funext z
        simp only [beta, if_neg h, Complex.cpow_def_of_ne_zero hne]
      rw [heq]
      exact (Complex.differentiable_exp.comp
        ((hC_diff.const_mul _).const_mul _)).mul (differentiable_const _)
  have hF_diff : Differentiable ℂ F := by
    have hF_fun : F = fun z =>
        ∑ ii : ι, ∑ jj : κ,
          (alpha ii z * beta jj z) * bb (Pi.single ii (kk ii)) (Pi.single jj (ll jj)) :=
      funext hF_eq
    rw [hF_fun]
    refine differentiable_finset_sum Finset.univ fun ii _ => ?_
    refine differentiable_finset_sum Finset.univ fun jj _ => ?_
    exact ((h_alpha_diff ii).mul (h_beta_diff jj)).mul (differentiable_const _)
  have hK_norm : ∀ z ii, 0 < (A z).re → ‖K z ii‖ = ‖kk ii‖ ^ (aa⁻¹ * (A z).re) := by
    intro z ii hAz
    by_cases h : kk ii = 0
    · have hpow_ne : aa⁻¹ * (A z).re ≠ 0 := (mul_pos (inv_pos.mpr ha_pos) hAz).ne'
      simp [K, alpha, h, Real.zero_rpow hpow_ne]
    · have hpos : 0 < ‖kk ii‖ := norm_pos_iff.mpr h
      have hre_exp : (((aa⁻¹ : ℝ) : ℂ) * A z).re = aa⁻¹ * (A z).re := by
        simp [Complex.mul_re]
      simp only [K, alpha, if_neg h, norm_smul, norm_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, hre_exp,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  have hL_norm : ∀ z jj, 0 < (C z).re → ‖L z jj‖ = ‖ll jj‖ ^ (cc⁻¹ * (C z).re) := by
    intro z jj hCz
    by_cases h : ll jj = 0
    · have hpow_ne : cc⁻¹ * (C z).re ≠ 0 := (mul_pos (inv_pos.mpr hc_pos) hCz).ne'
      simp [L, beta, h, Real.zero_rpow hpow_ne]
    · have hpos : 0 < ‖ll jj‖ := norm_pos_iff.mpr h
      have hre_exp : (((cc⁻¹ : ℝ) : ℂ) * C z).re = cc⁻¹ * (C z).re := by
        simp [Complex.mul_re]
      simp only [L, beta, if_neg h, norm_smul, norm_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, hre_exp,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  have hF0 : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ MM := by
    intro z hz
    have hAz : (A z).re = 1 / 2 := by rw [hA_re, hz]; norm_num
    have hCz : (C z).re = 5 / 6 := by rw [hC_re, hz]; norm_num
    have hsumK : ∑ ii, ww ii * ‖K z ii‖ ^ (2 : ℝ) = 1 := by
      rw [← hT1]
      refine Finset.sum_congr rfl fun ii _ => ?_
      rw [hK_norm z ii (by linarith), hAz, ← Real.rpow_mul (norm_nonneg _)]
      have he : aa⁻¹ * (1 / 2 : ℝ) * 2 = 1 / aa := by rw [one_div]; ring
      rw [he]
    have hsumL : ∑ jj, vv jj * ‖L z jj‖ ^ (6 / 5 : ℝ) = 1 := by
      rw [← hU1]
      refine Finset.sum_congr rfl fun jj _ => ?_
      rw [hL_norm z jj (by linarith), hCz, ← Real.rpow_mul (norm_nonneg _)]
      have he : cc⁻¹ * (5 / 6 : ℝ) * (6 / 5) = 1 / cc := by rw [one_div]; ring
      rw [he]
    have h := h0 (K z) (L z)
    rw [hsumK, hsumL, Real.one_rpow, Real.one_rpow, mul_one, mul_one] at h
    exact h
  have hF1 : ∀ z : ℂ, z.re = 1 → ‖F z‖ ≤ MM := by
    intro z hz
    have hAz : (A z).re = 5 / 6 := by rw [hA_re, hz]; norm_num
    have hCz : (C z).re = 1 / 2 := by rw [hC_re, hz]; norm_num
    have hsumK : ∑ ii, ww ii * ‖K z ii‖ ^ (6 / 5 : ℝ) = 1 := by
      rw [← hT1]
      refine Finset.sum_congr rfl fun ii _ => ?_
      rw [hK_norm z ii (by linarith), hAz, ← Real.rpow_mul (norm_nonneg _)]
      have he : aa⁻¹ * (5 / 6 : ℝ) * (6 / 5) = 1 / aa := by rw [one_div]; ring
      rw [he]
    have hsumL : ∑ jj, vv jj * ‖L z jj‖ ^ (2 : ℝ) = 1 := by
      rw [← hU1]
      refine Finset.sum_congr rfl fun jj _ => ?_
      rw [hL_norm z jj (by linarith), hCz, ← Real.rpow_mul (norm_nonneg _)]
      have he : cc⁻¹ * (1 / 2 : ℝ) * 2 = 1 / cc := by rw [one_div]; ring
      rw [he]
    have h := h1 (K z) (L z)
    rw [hsumK, hsumL, Real.one_rpow, Real.one_rpow, mul_one, mul_one] at h
    exact h
  let MA : ι → ℝ := fun ii => max 1 (‖kk ii‖ ^ (aa⁻¹ * (5 / 6 : ℝ))) * ‖kk ii‖⁻¹
  let MB : κ → ℝ := fun jj => max 1 (‖ll jj‖ ^ (cc⁻¹ * (5 / 6 : ℝ))) * ‖ll jj‖⁻¹
  let B : ℝ := ∑ ii : ι, ∑ jj : κ,
    (MA ii * MB jj) * ‖bb (Pi.single ii (kk ii)) (Pi.single jj (ll jj))‖
  have h_alpha_bdd : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ∀ ii, ‖alpha ii z‖ ≤ MA ii := by
    intro z hz0 hz1 ii
    by_cases h : kk ii = 0
    · simp only [alpha, if_pos h, norm_zero, MA]
      exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (inv_nonneg.mpr (norm_nonneg _))
    · have hpos : 0 < ‖kk ii‖ := norm_pos_iff.mpr h
      have hre_exp : (((aa⁻¹ : ℝ) : ℂ) * A z).re = aa⁻¹ * (A z).re := by
        simp [Complex.mul_re]
      have hAz_ge : 0 ≤ (A z).re := by rw [hA_re]; linarith
      have hAz_le : (A z).re ≤ 5 / 6 := by rw [hA_re]; linarith
      have hp0 : 0 ≤ aa⁻¹ * (A z).re := mul_nonneg (inv_nonneg.mpr ha_pos.le) hAz_ge
      have hp1 : aa⁻¹ * (A z).re ≤ aa⁻¹ * (5 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_left hAz_le (inv_nonneg.mpr ha_pos.le)
      have hpow_le : ‖kk ii‖ ^ (aa⁻¹ * (A z).re) ≤ max 1 (‖kk ii‖ ^ (aa⁻¹ * (5 / 6 : ℝ))) := by
        rcases le_total ‖kk ii‖ 1 with hle | hge
        · exact le_trans (Real.rpow_le_one (norm_nonneg _) hle hp0) (le_max_left _ _)
        · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge hp1) (le_max_right _ _)
      simp only [alpha, if_neg h, norm_mul, MA]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, hre_exp,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr hpos.le)
  have h_beta_bdd : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ∀ jj, ‖beta jj z‖ ≤ MB jj := by
    intro z hz0 hz1 jj
    by_cases h : ll jj = 0
    · simp only [beta, if_pos h, norm_zero, MB]
      exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (inv_nonneg.mpr (norm_nonneg _))
    · have hpos : 0 < ‖ll jj‖ := norm_pos_iff.mpr h
      have hre_exp : (((cc⁻¹ : ℝ) : ℂ) * C z).re = cc⁻¹ * (C z).re := by
        simp [Complex.mul_re]
      have hCz_ge : 0 ≤ (C z).re := by rw [hC_re]; linarith
      have hCz_le : (C z).re ≤ 5 / 6 := by rw [hC_re]; linarith
      have hp0 : 0 ≤ cc⁻¹ * (C z).re := mul_nonneg (inv_nonneg.mpr hc_pos.le) hCz_ge
      have hp1 : cc⁻¹ * (C z).re ≤ cc⁻¹ * (5 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_left hCz_le (inv_nonneg.mpr hc_pos.le)
      have hpow_le : ‖ll jj‖ ^ (cc⁻¹ * (C z).re) ≤ max 1 (‖ll jj‖ ^ (cc⁻¹ * (5 / 6 : ℝ))) := by
        rcases le_total ‖ll jj‖ 1 with hle | hge
        · exact le_trans (Real.rpow_le_one (norm_nonneg _) hle hp0) (le_max_left _ _)
        · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge hp1) (le_max_right _ _)
      simp only [beta, if_neg h, norm_mul, MB]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, hre_exp,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr hpos.le)
  have hF_bdd : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖F z‖ ≤ B := by
    intro z hz0 hz1
    rw [hF_eq z]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun ii _ => ?_)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun jj _ => ?_)
    rw [norm_mul, norm_mul]
    have hprod : ‖alpha ii z‖ * ‖beta jj z‖ ≤ MA ii * MB jj :=
      mul_le_mul (h_alpha_bdd z hz0 hz1 ii) (h_beta_bdd z hz0 hz1 jj)
        (norm_nonneg _) (le_trans (norm_nonneg _) (h_alpha_bdd z hz0 hz1 ii))
    exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
  rw [← hF_t]
  exact strip_norm_le hF_diff hM hF_bdd hF0 hF1 htt0 htt1

/-- **Bilinear Riesz–Thorin interpolation** for step functions with weights `ww`, `vv`. -/
theorem bilinear_interpolation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ww : ι → ℝ) (vv : κ → ℝ) (hw : ∀ ii, 0 < ww ii) (hv : ∀ jj, 0 < vv jj)
    (bb : (ι → C3) →ₗ[ℂ] (κ → C3) →ₗ[ℂ] ℂ) {MM : ℝ} (hM : 0 ≤ MM)
    (h0 : ∀ kk ll, ‖bb kk ll‖ ≤ MM * (∑ ii, ww ii * ‖kk ii‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      * (∑ jj, vv jj * ‖ll jj‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ))
    (h1 : ∀ kk ll, ‖bb kk ll‖ ≤ MM * (∑ ii, ww ii * ‖kk ii‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ)
      * (∑ jj, vv jj * ‖ll jj‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    {aa cc : ℝ} (ha : 1 / 2 ≤ aa) (hc : 1 / 2 ≤ cc) (hac : aa + cc = 4 / 3)
    (kk : ι → C3) (ll : κ → C3) :
    ‖bb kk ll‖ ≤ MM * (∑ ii, ww ii * ‖kk ii‖ ^ (1 / aa)) ^ aa
      * (∑ jj, vv jj * ‖ll jj‖ ^ (1 / cc)) ^ cc := by
  rcases hM.eq_or_lt with rfl | hM_pos
  · have h := h0 kk ll
    simp only [zero_mul] at h ⊢
    exact h
  have ha_pos : 0 < aa := by linarith
  have hc_pos : 0 < cc := by linarith
  let T : ℝ := ∑ ii, ww ii * ‖kk ii‖ ^ (1 / aa)
  let U : ℝ := ∑ jj, vv jj * ‖ll jj‖ ^ (1 / cc)
  have hT_nonneg : 0 ≤ T :=
    Finset.sum_nonneg fun ii _ => mul_nonneg (hw ii).le (Real.rpow_nonneg (norm_nonneg _) _)
  have hU_nonneg : 0 ≤ U :=
    Finset.sum_nonneg fun jj _ => mul_nonneg (hv jj).le (Real.rpow_nonneg (norm_nonneg _) _)
  have hRHS_nonneg : 0 ≤ MM * T ^ aa * U ^ cc :=
    mul_nonneg (mul_nonneg hM_pos.le (Real.rpow_nonneg hT_nonneg _)) (Real.rpow_nonneg hU_nonneg _)
  rcases hT_nonneg.eq_or_lt with hT0 | hT_pos
  · have hkk : kk = 0 := by
      funext ii
      have hterm : ww ii * ‖kk ii‖ ^ (1 / aa) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          mul_nonneg (hw i).le (Real.rpow_nonneg (norm_nonneg _) _)).mp hT0.symm
          ii (Finset.mem_univ ii)
      have hpow : ‖kk ii‖ ^ (1 / aa) = 0 :=
        (mul_eq_zero.mp hterm).resolve_left (hw ii).ne'
      have hnorm : ‖kk ii‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖kk ii‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos (1 / aa)).ne' hpow
      exact norm_eq_zero.mp hnorm
    have hzero : bb kk ll = 0 := by rw [hkk, map_zero, LinearMap.zero_apply]
    rw [hzero, norm_zero]
    exact hRHS_nonneg
  rcases hU_nonneg.eq_or_lt with hU0 | hU_pos
  · have hll : ll = 0 := by
      funext jj
      have hterm : vv jj * ‖ll jj‖ ^ (1 / cc) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          mul_nonneg (hv j).le (Real.rpow_nonneg (norm_nonneg _) _)).mp hU0.symm
          jj (Finset.mem_univ jj)
      have hpow : ‖ll jj‖ ^ (1 / cc) = 0 :=
        (mul_eq_zero.mp hterm).resolve_left (hv jj).ne'
      have hnorm : ‖ll jj‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖ll jj‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos (1 / cc)).ne' hpow
      exact norm_eq_zero.mp hnorm
    have hzero : bb kk ll = 0 := by rw [hll, map_zero]
    rw [hzero, norm_zero]
    exact hRHS_nonneg
  let s : ℝ := T ^ aa
  let r : ℝ := U ^ cc
  have hs : 0 < s := Real.rpow_pos_of_pos hT_pos aa
  have hr : 0 < r := Real.rpow_pos_of_pos hU_pos cc
  let kk' : ι → C3 := ((s⁻¹ : ℝ) : ℂ) • kk
  let ll' : κ → C3 := ((r⁻¹ : ℝ) : ℂ) • ll
  have hT1 : ∑ ii, ww ii * ‖kk' ii‖ ^ (1 / aa) = 1 := by
    have hterm : ∀ ii, ww ii * ‖kk' ii‖ ^ (1 / aa) = T⁻¹ * (ww ii * ‖kk ii‖ ^ (1 / aa)) := by
      intro ii
      have hnorm : ‖kk' ii‖ = s⁻¹ * ‖kk ii‖ := by
        simp only [kk', Pi.smul_apply, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      rw [hnorm, Real.mul_rpow (inv_nonneg.mpr hs.le) (norm_nonneg _), Real.inv_rpow hs.le]
      have hs_pow : s ^ (1 / aa) = T := by
        simp only [s]
        rw [← Real.rpow_mul hT_pos.le, mul_one_div_cancel ha_pos.ne', Real.rpow_one]
      rw [hs_pow]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hT_pos.ne'
  have hU1 : ∑ jj, vv jj * ‖ll' jj‖ ^ (1 / cc) = 1 := by
    have hterm : ∀ jj, vv jj * ‖ll' jj‖ ^ (1 / cc) = U⁻¹ * (vv jj * ‖ll jj‖ ^ (1 / cc)) := by
      intro jj
      have hnorm : ‖ll' jj‖ = r⁻¹ * ‖ll jj‖ := by
        simp only [ll', Pi.smul_apply, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      rw [hnorm, Real.mul_rpow (inv_nonneg.mpr hr.le) (norm_nonneg _), Real.inv_rpow hr.le]
      have hr_pow : r ^ (1 / cc) = U := by
        simp only [r]
        rw [← Real.rpow_mul hU_pos.le, mul_one_div_cancel hc_pos.ne', Real.rpow_one]
      rw [hr_pow]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hU_pos.ne'
  have hmain : ‖bb kk' ll'‖ ≤ MM :=
    bilinear_interpolation_unit ww vv bb hM_pos h0 h1 ha hc hac kk' ll' hT1 hU1
  have hscale : ‖bb kk' ll'‖ = s⁻¹ * r⁻¹ * ‖bb kk ll‖ := by
    simp only [kk', ll', map_smul, LinearMap.smul_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    ring
  rw [hscale] at hmain
  have hsr : 0 < s * r := mul_pos hs hr
  calc ‖bb kk ll‖
      = (s * r) * (s⁻¹ * r⁻¹ * ‖bb kk ll‖) := by
        calc ‖bb kk ll‖ = 1 * 1 * ‖bb kk ll‖ := by ring
          _ = (s * s⁻¹) * (r * r⁻¹) * ‖bb kk ll‖ := by
            rw [mul_inv_cancel₀ hs.ne', mul_inv_cancel₀ hr.ne']
          _ = (s * r) * (s⁻¹ * r⁻¹ * ‖bb kk ll‖) := by ring
    _ ≤ (s * r) * MM := mul_le_mul_of_nonneg_left hmain hsr.le
    _ = MM * T ^ aa * U ^ cc := by simp only [s, r]; ring

end DynamoLaws
