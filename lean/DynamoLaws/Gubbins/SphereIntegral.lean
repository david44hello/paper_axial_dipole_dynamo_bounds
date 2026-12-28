-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Sphere.Defs

/-!
# Surface integrals of homogeneous harmonic polynomials and of their toroidal fields
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology MvPolynomial
open scoped ContDiff RealInnerProductSpace Gradient

private lemma inner_gradient_eq_fderiv (f : E3 → ℝ) (x v : E3) :
    ⟪∇ f x, v⟫ = fderiv ℝ f x v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

private lemma gradient_apply_eq_fderiv (f : E3 → ℝ) (x : E3) (ii : Fin 3) :
    (∇ f x) ii = fderiv ℝ f x (EuclideanSpace.single ii 1) := by
  have h := inner_gradient_eq_fderiv f x (EuclideanSpace.single ii 1)
  rw [EuclideanSpace.inner_single_right] at h
  simpa [RCLike.inner_apply] using h

private lemma single_apply (ii j : Fin 3) :
    (EuclideanSpace.single ii (1 : ℝ) : E3) j = if j = ii then 1 else 0 := by
  let e : Fin 3 → E3 := fun k =>
    if k = 0 then !₂[(1 : ℝ), 0, 0]
    else if k = 1 then !₂[0, (1 : ℝ), 0]
    else !₂[0, 0, (1 : ℝ)]
  have h : ⟪e j, EuclideanSpace.single ii (1 : ℝ)⟫ = ⟪e j, EuclideanSpace.single ii (1 : ℝ)⟫ := rfl
  conv_lhs at h => rw [PiLp.inner_apply, Fin.sum_univ_three]
  conv_rhs at h => rw [EuclideanSpace.inner_single_right]
  fin_cases j <;> fin_cases ii <;>
    simp [e, RCLike.inner_apply] at h ⊢ <;>
    exact h

private lemma pderiv_X_fin3 (ii j : Fin 3) :
    MvPolynomial.pderiv ii (X j : MvPolynomial (Fin 3) ℝ) = if j = ii then 1 else 0 := by
  by_cases h : j = ii
  · subst h; simp [MvPolynomial.pderiv_X_self]
  · simp [h, MvPolynomial.pderiv_X_of_ne h]

private def coordCLM (j : Fin 3) : E3 →L[ℝ] ℝ where
  toFun x := x j
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  cont := (EuclideanSpace.proj j).continuous

private lemma coordCLM_apply (j : Fin 3) (x : E3) : coordCLM j x = x j := rfl

theorem contDiff_realPoly (pp : MvPolynomial (Fin 3) ℝ) : ContDiff ℝ ∞ (realPoly pp) := by
  induction pp using MvPolynomial.induction_on
  · next a =>
    have h : realPoly (C a) = fun _ : E3 => a := by
      funext xx
      simp [realPoly]
    rw [h]
    exact contDiff_const
  · next p q hp hq =>
    have h : realPoly (p + q) = fun xx : E3 => realPoly p xx + realPoly q xx := by
      funext xx
      simp [realPoly]
    rw [h]
    exact hp.add hq
  · next p j hp =>
    have h : realPoly (p * X j) = fun xx : E3 => realPoly p xx * coordCLM j xx := by
      funext xx
      simp [realPoly, coordCLM_apply]
    rw [h]
    exact hp.mul (coordCLM j).contDiff

theorem gradient_realPoly (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) (ii : Fin 3) :
    (∇ (realPoly pp) xx) ii = realPoly (MvPolynomial.pderiv ii pp) xx := by
  rw [gradient_apply_eq_fderiv]
  induction pp using MvPolynomial.induction_on
  · next a =>
    have hconst : HasFDerivAt (realPoly (C a)) (0 : E3 →L[ℝ] ℝ) xx :=
      (hasFDerivAt_const a xx).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp [realPoly])
    rw [hconst.fderiv]
    simp [realPoly, MvPolynomial.pderiv_C]
  · next p q hp hq =>
    have hdp := ((contDiff_realPoly p).differentiable (by simp) xx).hasFDerivAt
    have hdq := ((contDiff_realPoly q).differentiable (by simp) xx).hasFDerivAt
    have hadd : HasFDerivAt (realPoly (p + q))
        (fderiv ℝ (realPoly p) xx + fderiv ℝ (realPoly q) xx) xx :=
      (hdp.add hdq).congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [realPoly])
    rw [hadd.fderiv]
    simp [hp, hq, realPoly]
  · next p j hp =>
    have hdp := ((contDiff_realPoly p).differentiable (by simp) xx).hasFDerivAt
    have hdj := (coordCLM j).hasFDerivAt (x := xx)
    have hmul : HasFDerivAt (realPoly (p * X j)) _ xx :=
      (hdp.mul hdj).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp [realPoly, coordCLM_apply])
    rw [hmul.fderiv]
    have hleib : MvPolynomial.pderiv ii (p * X j)
        = p * MvPolynomial.pderiv ii (X j) + X j * MvPolynomial.pderiv ii p := by
      simpa [smul_eq_mul] using (MvPolynomial.pderiv ii).leibniz p (X j)
    rw [hleib]
    by_cases hji : j = ii
    · subst hji
      simp [hp, coordCLM_apply, single_apply, pderiv_X_fin3, realPoly] <;> ring
    · simp [hp, coordCLM_apply, single_apply, pderiv_X_fin3, realPoly, hji] <;> ring

private lemma finsupp_weight_one_eq_sum (d : Fin 3 →₀ ℕ) :
    Finsupp.weight (1 : Fin 3 → ℕ) d = ∑ i : Fin 3, d i := by
  simp [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    by_contra h
    exact hi (Finsupp.mem_support_iff.mpr h)

private lemma realPoly_smul_vec {NN : ℕ} {pp : MvPolynomial (Fin 3) ℝ} (hp : pp.IsHomogeneous NN)
    (t : ℝ) (xx : E3) :
    realPoly pp (t • xx) = t ^ NN * realPoly pp xx := by
  simp only [realPoly, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin 3, d i = NN := by
    have h := hp (MvPolynomial.mem_support_iff.mp hd)
    rw [finsupp_weight_one_eq_sum] at h
    exact h
  have hprod : (∏ i : Fin 3, (t • xx) i ^ d i) = t ^ NN * ∏ i : Fin 3, xx i ^ d i := by
    simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

private lemma hasDerivAt_realPoly_line (Q : MvPolynomial (Fin 3) ℝ) (x v : E3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => realPoly Q (x + s • v))
      (∑ ii : Fin 3, v ii * realPoly (pderiv ii Q) (x + t • v)) t := by
  induction Q using MvPolynomial.induction_on
  · next a =>
    have hfun : (fun s : ℝ => realPoly (C a) (x + s • v)) = fun _ => a := by
      funext s; simp [realPoly]
    rw [hfun]
    simpa [realPoly, MvPolynomial.pderiv_C] using hasDerivAt_const t a
  · next p q hp hq =>
    have hfun : (fun s : ℝ => realPoly (p + q) (x + s • v))
        = fun s => realPoly p (x + s • v) + realPoly q (x + s • v) := by
      funext s; simp [realPoly]
    rw [hfun]
    convert hp.add hq using 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ii _ => ?_
    simp only [realPoly, map_add]
    ring
  · next p j hp =>
    have hfun : (fun s : ℝ => realPoly (p * X j) (x + s • v))
        = fun s => realPoly p (x + s • v) * (x j + s * v j) := by
      funext s
      simp [realPoly, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hX : HasDerivAt (fun s : ℝ => x j + s * v j) (v j) t := by
      simpa using ((hasDerivAt_id t).mul_const (v j)).const_add (x j)
    rw [hfun]
    convert hp.mul hX using 1
    have hleib : ∀ ii : Fin 3, pderiv ii (p * X j) = p * pderiv ii (X j) + X j * pderiv ii p := by
      intro ii
      simpa [smul_eq_mul] using (pderiv ii).leibniz p (X j)
    simp_rw [hleib]
    have hsum_X : ∑ ii : Fin 3, v ii * realPoly (p * pderiv ii (X j)) (x + t • v)
        = realPoly p (x + t • v) * v j := by
      have hterm : ∀ ii : Fin 3,
          v ii * realPoly (p * pderiv ii (X j)) (x + t • v)
            = if ii = j then realPoly p (x + t • v) * v j else 0 := by
        intro ii
        by_cases h : ii = j
        · subst h; simp [realPoly, pderiv_X_fin3, mul_comm]
        · simp [realPoly, pderiv_X_fin3, h, Ne.symm h]
      simp_rw [hterm]
      simp
    have hsum_p : ∑ ii : Fin 3, v ii * realPoly (X j * pderiv ii p) (x + t • v)
        = (∑ ii : Fin 3, v ii * realPoly (pderiv ii p) (x + t • v)) * (x j + t * v j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ii _ => ?_
      simp only [realPoly, map_mul, eval_X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    calc
      ∑ ii : Fin 3, v ii * realPoly (p * pderiv ii (X j) + X j * pderiv ii p) (x + t • v)
        = ∑ ii : Fin 3, v ii * realPoly (X j * pderiv ii p) (x + t • v)
          + ∑ ii : Fin 3, v ii * realPoly (p * pderiv ii (X j)) (x + t • v) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ii _ => ?_
          simp only [realPoly, map_add]
          ring
      _ = (∑ ii : Fin 3, v ii * realPoly (pderiv ii p) (x + t • v)) * (x j + t * v j)
          + realPoly p (x + t • v) * v j := by
          rw [hsum_p, hsum_X]

private lemma euler_realPoly_of_scale {NN : ℕ} {pp : MvPolynomial (Fin 3) ℝ}
    (hscale : ∀ (t : ℝ) (x : E3), realPoly pp (t • x) = t ^ NN * realPoly pp x) (xx : E3) :
    ∑ ii : Fin 3, xx ii * realPoly (pderiv ii pp) xx = (NN : ℝ) * realPoly pp xx := by
  have h1 : HasDerivAt (fun t : ℝ => realPoly pp (t • xx))
      (∑ ii : Fin 3, xx ii * realPoly (pderiv ii pp) xx) 1 := by
    simpa using hasDerivAt_realPoly_line pp 0 xx 1
  have h2 : HasDerivAt (fun t : ℝ => realPoly pp (t • xx)) ((NN : ℝ) * realPoly pp xx) 1 := by
    have hfun : (fun t : ℝ => realPoly pp (t • xx)) = fun t => t ^ NN * realPoly pp xx :=
      funext fun t => hscale t xx
    rw [hfun]
    simpa using (hasDerivAt_pow NN (1 : ℝ)).mul_const (realPoly pp xx)
  exact h1.unique h2

private lemma inner_grad_self_of_scale {NN : ℕ} {pp : MvPolynomial (Fin 3) ℝ}
    (hscale : ∀ (t : ℝ) (x : E3), realPoly pp (t • x) = t ^ NN * realPoly pp x) (xx : E3) :
    ⟪∇ (realPoly pp) xx, xx⟫ = (NN : ℝ) * realPoly pp xx := by
  rw [PiLp.inner_apply, ← euler_realPoly_of_scale hscale xx]
  refine Finset.sum_congr rfl fun ii _ => ?_
  rw [RCLike.inner_apply, gradient_realPoly]
  simp

private lemma monomial_eq_C_mul_prod (d : Fin 3 →₀ ℕ) (c : ℝ) :
    (monomial d c : MvPolynomial (Fin 3) ℝ) = C c * ∏ j : Fin 3, X j ^ d j := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod]
  congr 1
  exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
    have h0 : d j = 0 := by
      by_contra h
      exact hj (Finsupp.mem_support_iff.mpr h)
    rw [h0, pow_zero]

private lemma pderiv_X_pow (ii k : Fin 3) (n : ℕ) :
    pderiv ii ((X k : MvPolynomial (Fin 3) ℝ) ^ n) =
      if k = ii then C (n : ℝ) * X k ^ (n - 1) else 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← map_one (C : ℝ →+* MvPolynomial (Fin 3) ℝ), MvPolynomial.pderiv_C]
    simp
  | succ n ih =>
    rw [pow_succ, (pderiv ii).leibniz]
    simp only [smul_eq_mul, ih, pderiv_X_fin3]
    by_cases h : k = ii
    · subst h
      cases n with
      | zero => simp
      | succ m =>
        rw [if_pos (rfl : k = k), if_pos (rfl : k = k), if_pos (rfl : k = k)]
        simp only [mul_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
        rw [pow_succ]
        ring
    · simp [h]

private lemma pderiv_C_mul_monomial3_0 (c : ℝ) (a b k : ℕ) :
    pderiv (0 : Fin 3) (C c * (X 0 ^ a * X 1 ^ b * X 2 ^ k) : MvPolynomial (Fin 3) ℝ) =
      C (c * a) * (X 0 ^ (a - 1) * X 1 ^ b * X 2 ^ k) := by
  have hL : ∀ p q : MvPolynomial (Fin 3) ℝ,
      pderiv (0 : Fin 3) (p * q) = p * pderiv 0 q + q * pderiv 0 p := fun p q => by
    simpa [smul_eq_mul] using (pderiv (0 : Fin 3)).leibniz p q
  rw [hL, hL, hL, MvPolynomial.pderiv_C, pderiv_X_pow, pderiv_X_pow, pderiv_X_pow]
  simp [map_mul]
  ring

private lemma pderiv_C_mul_monomial3_1 (c : ℝ) (a b k : ℕ) :
    pderiv (1 : Fin 3) (C c * (X 0 ^ a * X 1 ^ b * X 2 ^ k) : MvPolynomial (Fin 3) ℝ) =
      C (c * b) * (X 0 ^ a * X 1 ^ (b - 1) * X 2 ^ k) := by
  have hL : ∀ p q : MvPolynomial (Fin 3) ℝ,
      pderiv (1 : Fin 3) (p * q) = p * pderiv 1 q + q * pderiv 1 p := fun p q => by
    simpa [smul_eq_mul] using (pderiv (1 : Fin 3)).leibniz p q
  rw [hL, hL, hL, MvPolynomial.pderiv_C, pderiv_X_pow, pderiv_X_pow, pderiv_X_pow]
  simp [map_mul]
  ring

private lemma pderiv_C_mul_monomial3_2 (c : ℝ) (a b k : ℕ) :
    pderiv (2 : Fin 3) (C c * (X 0 ^ a * X 1 ^ b * X 2 ^ k) : MvPolynomial (Fin 3) ℝ) =
      C (c * k) * (X 0 ^ a * X 1 ^ b * X 2 ^ (k - 1)) := by
  have hL : ∀ p q : MvPolynomial (Fin 3) ℝ,
      pderiv (2 : Fin 3) (p * q) = p * pderiv 2 q + q * pderiv 2 p := fun p q => by
    simpa [smul_eq_mul] using (pderiv (2 : Fin 3)).leibniz p q
  rw [hL, hL, hL, MvPolynomial.pderiv_C, pderiv_X_pow, pderiv_X_pow, pderiv_X_pow]
  simp [map_mul]
  ring

private lemma realPoly_C_mul_monomial3_smul (c : ℝ) (a b k : ℕ) (r : ℝ) (xx : E3) :
    realPoly (C c * (X 0 ^ a * X 1 ^ b * X 2 ^ k)) (r • xx)
      = r ^ (a + b + k) * realPoly (C c * (X 0 ^ a * X 1 ^ b * X 2 ^ k)) xx := by
  simp only [realPoly, map_mul, eval_C, map_pow, eval_X, PiLp.smul_apply, smul_eq_mul,
    mul_pow, pow_add]
  ring

private lemma pderiv_sq_monomial3_eq_zero_of_le_one (ii : Fin 3) (c : ℝ) (a b k : ℕ)
    (hdeg : a + b + k ≤ 1) :
    pderiv ii (pderiv ii (C c * (X 0 ^ a * X 1 ^ b * X 2 ^ k) : MvPolynomial (Fin 3) ℝ)) = 0 := by
  have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
  rcases hii with rfl | rfl | rfl
  · rw [pderiv_C_mul_monomial3_0, pderiv_C_mul_monomial3_0]
    have hz : (a : ℝ) * ((a - 1 : ℕ) : ℝ) = 0 := by
      have : a = 0 ∨ a = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [mul_assoc, hz, mul_zero, map_zero, zero_mul]
  · rw [pderiv_C_mul_monomial3_1, pderiv_C_mul_monomial3_1]
    have hz : (b : ℝ) * ((b - 1 : ℕ) : ℝ) = 0 := by
      have : b = 0 ∨ b = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [mul_assoc, hz, mul_zero, map_zero, zero_mul]
  · rw [pderiv_C_mul_monomial3_2, pderiv_C_mul_monomial3_2]
    have hz : (k : ℝ) * ((k - 1 : ℕ) : ℝ) = 0 := by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [mul_assoc, hz, mul_zero, map_zero, zero_mul]

private lemma realPoly_pderiv_sq_monomial3_smul (ii : Fin 3) (c : ℝ) (a b k NN : ℕ)
    (hdeg : a + b + k = NN) (r : ℝ) (xx : E3) :
    realPoly (pderiv ii (pderiv ii (C c * (X 0 ^ a * X 1 ^ b * X 2 ^ k)))) (r • xx)
      = r ^ (NN - 2) * realPoly (pderiv ii (pderiv ii (C c * (X 0 ^ a * X 1 ^ b * X 2 ^ k)))) xx := by
  have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
  rcases hii with rfl | rfl | rfl
  · rw [pderiv_C_mul_monomial3_0, pderiv_C_mul_monomial3_0]
    by_cases h0 : a ≤ 1
    · have hz : (a : ℝ) * ((a - 1 : ℕ) : ℝ) = 0 := by
        have : a = 0 ∨ a = 1 := by omega
        rcases this with h | h <;> simp [h]
      rw [mul_assoc, hz, mul_zero, map_zero, zero_mul]
      simp [realPoly]
    · rw [realPoly_C_mul_monomial3_smul]
      have hexp : a - 1 - 1 + b + k = NN - 2 := by omega
      rw [hexp]
  · rw [pderiv_C_mul_monomial3_1, pderiv_C_mul_monomial3_1]
    by_cases h1 : b ≤ 1
    · have hz : (b : ℝ) * ((b - 1 : ℕ) : ℝ) = 0 := by
        have : b = 0 ∨ b = 1 := by omega
        rcases this with h | h <;> simp [h]
      rw [mul_assoc, hz, mul_zero, map_zero, zero_mul]
      simp [realPoly]
    · rw [realPoly_C_mul_monomial3_smul]
      have hexp : a + (b - 1 - 1) + k = NN - 2 := by omega
      rw [hexp]
  · rw [pderiv_C_mul_monomial3_2, pderiv_C_mul_monomial3_2]
    by_cases h2 : k ≤ 1
    · have hz : (k : ℝ) * ((k - 1 : ℕ) : ℝ) = 0 := by
        have : k = 0 ∨ k = 1 := by omega
        rcases this with h | h <;> simp [h]
      rw [mul_assoc, hz, mul_zero, map_zero, zero_mul]
      simp [realPoly]
    · rw [realPoly_C_mul_monomial3_smul]
      have hexp : a + b + (k - 1 - 1) = NN - 2 := by omega
      rw [hexp]

private lemma realPoly_polyLaplacian_eq_zero_of_le_one {NN : ℕ} {pp : MvPolynomial (Fin 3) ℝ}
    (hp : pp.IsHomogeneous NN) (hN : NN ≤ 1) (xx : E3) :
    realPoly (polyLaplacian pp) xx = 0 := by
  have hlap : polyLaplacian pp = 0 := by
    rw [polyLaplacian]
    refine Finset.sum_eq_zero fun ii _ => ?_
    rw [pp.as_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdeg : d 0 + d 1 + d 2 ≤ 1 := by
      have h := hp (MvPolynomial.mem_support_iff.mp hd)
      rw [finsupp_weight_one_eq_sum, Fin.sum_univ_three] at h
      omega
    rw [monomial_eq_C_mul_prod, Fin.prod_univ_three]
    exact pderiv_sq_monomial3_eq_zero_of_le_one ii _ (d 0) (d 1) (d 2) hdeg
  rw [hlap]
  simp [realPoly]

private lemma realPoly_polyLaplacian_smul {NN : ℕ} {pp : MvPolynomial (Fin 3) ℝ}
    (hp : pp.IsHomogeneous NN) (_hN : 2 ≤ NN) {r : ℝ} (_hr : r ≠ 0) (xx : E3) :
    realPoly (polyLaplacian pp) (r • xx) = r ^ (NN - 2) * realPoly (polyLaplacian pp) xx := by
  simp only [polyLaplacian, realPoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ii _ => ?_
  rw [pp.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d 0 + d 1 + d 2 = NN := by
    have h := hp (MvPolynomial.mem_support_iff.mp hd)
    rw [finsupp_weight_one_eq_sum, Fin.sum_univ_three] at h
    exact h
  rw [monomial_eq_C_mul_prod, Fin.prod_univ_three]
  exact realPoly_pderiv_sq_monomial3_smul ii _ (d 0) (d 1) (d 2) NN hdeg r xx

private lemma realPoly_polyLaplacian_mul (p q : MvPolynomial (Fin 3) ℝ) (xx : E3) :
    realPoly (polyLaplacian (p * q)) xx
      = realPoly p xx * realPoly (polyLaplacian q) xx
        + realPoly q xx * realPoly (polyLaplacian p) xx
        + 2 * ∑ ii : Fin 3, realPoly (pderiv ii p) xx * realPoly (pderiv ii q) xx := by
  simp only [polyLaplacian, realPoly, map_sum]
  have hterm : ∀ ii : Fin 3,
      MvPolynomial.eval (fun j => xx j) (pderiv ii (pderiv ii (p * q)))
        = MvPolynomial.eval (fun j => xx j) p
            * MvPolynomial.eval (fun j => xx j) (pderiv ii (pderiv ii q))
          + MvPolynomial.eval (fun j => xx j) q
            * MvPolynomial.eval (fun j => xx j) (pderiv ii (pderiv ii p))
          + 2 * (MvPolynomial.eval (fun j => xx j) (pderiv ii p)
            * MvPolynomial.eval (fun j => xx j) (pderiv ii q)) := by
    intro ii
    have h1 : pderiv ii (p * q) = p * pderiv ii q + q * pderiv ii p := by
      simpa [smul_eq_mul] using (pderiv ii).leibniz p q
    have h2 : pderiv ii (pderiv ii (p * q))
        = p * pderiv ii (pderiv ii q) + pderiv ii q * pderiv ii p
          + (q * pderiv ii (pderiv ii p) + pderiv ii p * pderiv ii q) := by
      rw [h1, map_add, (pderiv ii).leibniz, (pderiv ii).leibniz]
      simp only [smul_eq_mul]
    rw [h2]
    simp only [map_add, map_mul]
    ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

private def nextIdx (ii : Fin 3) : Fin 3 :=
  match ii with
  | 0 => 1
  | 1 => 2
  | 2 => 0

private def prevIdx (ii : Fin 3) : Fin 3 :=
  match ii with
  | 0 => 2
  | 1 => 0
  | 2 => 1

private def coordLinearEquiv (ii : Fin 3) : E3 ≃ₗ[ℝ] (ℝ × (ℝ × ℝ)) where
  toFun x := (x ii, (x (nextIdx ii), x (prevIdx ii)))
  map_add' x y := by simp
  map_smul' c x := by simp
  invFun p := p.1 • basisVec ii + p.2.1 • basisVec (nextIdx ii) + p.2.2 • basisVec (prevIdx ii)
  left_inv x := by
    ext m
    fin_cases ii <;> fin_cases m <;>
      simp [nextIdx, prevIdx, basisVec, single_apply]
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    fin_cases ii <;>
      simp [nextIdx, prevIdx, basisVec, single_apply]

private def coordEquiv (ii : Fin 3) : E3 ≃L[ℝ] (ℝ × (ℝ × ℝ)) :=
  { coordLinearEquiv ii with
    continuous_toFun := by
      change Continuous fun x : E3 => (x ii, (x (nextIdx ii), x (prevIdx ii)))
      exact (EuclideanSpace.proj ii).continuous.prodMk
        ((EuclideanSpace.proj (nextIdx ii)).continuous.prodMk
          (EuclideanSpace.proj (prevIdx ii)).continuous)
    continuous_invFun := by
      change Continuous fun p : ℝ × (ℝ × ℝ) =>
        p.1 • basisVec ii + p.2.1 • basisVec (nextIdx ii) + p.2.2 • basisVec (prevIdx ii)
      exact ((continuous_fst.smul continuous_const).add
        ((continuous_fst.comp continuous_snd).smul continuous_const)).add
        ((continuous_snd.comp continuous_snd).smul continuous_const) }

private lemma norm_sq_coordEquiv_symm (ii : Fin 3) (t u v : ℝ) :
    ‖(coordEquiv ii).symm (t, (u, v))‖ ^ 2 = t ^ 2 + u ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  change ‖(t • basisVec ii + u • basisVec (nextIdx ii) + v • basisVec (prevIdx ii)) 0‖ ^ 2
    + ‖(t • basisVec ii + u • basisVec (nextIdx ii) + v • basisVec (prevIdx ii)) 1‖ ^ 2
    + ‖(t • basisVec ii + u • basisVec (nextIdx ii) + v • basisVec (prevIdx ii)) 2‖ ^ 2
    = t ^ 2 + u ^ 2 + v ^ 2
  fin_cases ii <;>
    simp [nextIdx, prevIdx, basisVec, single_apply, Real.norm_eq_abs, sq_abs] <;>
    ring

private lemma coordEquiv_apply_fst (ii : Fin 3) (x : E3) :
    (coordEquiv ii x).1 = x ii := rfl

private lemma coordEquiv_symm_apply_self (ii : Fin 3) (p : ℝ × (ℝ × ℝ)) :
    ((coordEquiv ii).symm p) ii = p.1 :=
  congrArg Prod.fst ((coordEquiv ii).apply_symm_apply p)

private lemma hasDerivAt_coordEquiv_symm (ii : Fin 3) (u v t : ℝ) :
    HasDerivAt (fun s : ℝ => (coordEquiv ii).symm (s, (u, v))) (basisVec ii) t := by
  have h : (fun s : ℝ => (coordEquiv ii).symm (s, (u, v)))
      = fun s : ℝ => s • basisVec ii + (u • basisVec (nextIdx ii) + v • basisVec (prevIdx ii)) := by
    funext s
    change s • basisVec ii + u • basisVec (nextIdx ii) + v • basisVec (prevIdx ii) = _
    rw [add_assoc]
  rw [h]
  simpa using ((hasDerivAt_id t).smul_const (basisVec ii)).add_const
    (u • basisVec (nextIdx ii) + v • basisVec (prevIdx ii))

private lemma volume_map_coordEquiv_eq_smul (ii : Fin 3) :
    ∃ c : NNReal, (volume : Measure E3).map (coordEquiv ii) = (c : ENNReal) • volume := by
  let L := coordEquiv ii
  let ν : Measure (ℝ × (ℝ × ℝ)) :=
    (volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))
  have hν : (volume : Measure (ℝ × (ℝ × ℝ))) = ν := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  let μ : Measure E3 := ν.map L.symm
  haveI : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => by
    rw [Measure.map_apply L.symm.continuous.measurable hK.measurableSet]
    let K' : Set (ℝ × (ℝ × ℝ)) := L.symm ⁻¹' K
    have hK' : IsCompact K' := L.symm.toHomeomorph.isCompact_preimage.mpr hK
    have h1 : (volume : Measure ℝ) (Prod.fst '' K') ≠ ⊤ :=
      (hK'.image continuous_fst).measure_lt_top.ne
    have h2 : (volume : Measure ℝ) (Prod.fst '' (Prod.snd '' K')) ≠ ⊤ :=
      ((hK'.image continuous_snd).image continuous_fst).measure_lt_top.ne
    have h3 : (volume : Measure ℝ) (Prod.snd '' (Prod.snd '' K')) ≠ ⊤ :=
      ((hK'.image continuous_snd).image continuous_snd).measure_lt_top.ne
    have hsub : K' ⊆ (Prod.fst '' K') ×ˢ
        ((Prod.fst '' (Prod.snd '' K')) ×ˢ (Prod.snd '' (Prod.snd '' K'))) := by
      intro ⟨a, b, c⟩ hp
      exact ⟨⟨(a, (b, c)), hp, rfl⟩,
        ⟨(b, c), ⟨(a, (b, c)), hp, rfl⟩, rfl⟩,
        ⟨(b, c), ⟨(a, (b, c)), hp, rfl⟩, rfl⟩⟩
    have hlt : ν ((Prod.fst '' K') ×ˢ
        ((Prod.fst '' (Prod.snd '' K')) ×ˢ (Prod.snd '' (Prod.snd '' K')))) < ⊤ := by
      simp only [ν, Measure.prod_prod]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top h1 (ENNReal.mul_ne_top h2 h3))
    exact lt_of_le_of_lt (measure_mono hsub) hlt⟩
  haveI : Measure.IsAddLeftInvariant μ := ⟨fun g => by
    have hcomp : (g + ·) ∘ (L.symm : ℝ × (ℝ × ℝ) → E3)
        = (L.symm : ℝ × (ℝ × ℝ) → E3) ∘ (L g + ·) := by
      funext p
      simp [L]
    have hν_shift : ν.map (L g + ·) = ν := by
      have hmp := (measurePreserving_add_left (volume : Measure ℝ) (L g).1).prod
        ((measurePreserving_add_left (volume : Measure ℝ) (L g).2.1).prod
          (measurePreserving_add_left (volume : Measure ℝ) (L g).2.2))
      have hfun : Prod.map ((L g).1 + ·) (Prod.map ((L g).2.1 + ·) ((L g).2.2 + ·))
          = (L g + ·) := by
        funext ⟨x, y, z⟩
        rfl
      simpa [ν, hfun] using hmp.map_eq
    have hmeas1 : Measurable (fun x : E3 => g + x) :=
      (continuous_const.add continuous_id : Continuous (fun x : E3 => g + x)).measurable
    have hmeas2 : Measurable (fun p : ℝ × (ℝ × ℝ) => L g + p) :=
      (continuous_const.add continuous_id : Continuous (fun p : ℝ × (ℝ × ℝ) => L g + p)).measurable
    change (Measure.map L.symm ν).map (fun x => g + x) = Measure.map L.symm ν
    rw [Measure.map_map hmeas1 L.symm.continuous.measurable,
      hcomp, ← Measure.map_map L.symm.continuous.measurable hmeas2, hν_shift]⟩
  let d : NNReal := Measure.addHaarScalarFactor μ (volume : Measure E3)
  have h := Measure.isAddLeftInvariant_eq_smul μ (volume : Measure E3)
  have hmap : ν = (d : ENNReal) • ((volume : Measure E3).map L) := by
    have h1 : μ.map L = ν := by
      rw [Measure.map_map L.continuous.measurable L.symm.continuous.measurable]
      have hid : (L : E3 → ℝ × (ℝ × ℝ)) ∘ (L.symm : ℝ × (ℝ × ℝ) → E3) = id := by
        funext p
        exact L.apply_symm_apply p
      rw [hid, Measure.map_id]
    rw [← h1, h]
    ext s hs
    rw [Measure.map_apply L.continuous.measurable hs, Measure.smul_apply,
      Measure.smul_apply, Measure.map_apply L.continuous.measurable hs]
    change d • volume (L ⁻¹' s) = (d : ENNReal) • volume (L ⁻¹' s)
    rw [← smul_one_smul ENNReal d (volume (L ⁻¹' s)), ← ENNReal.coe_one, ← ENNReal.coe_smul]
    have hd1 : d • (1 : NNReal) = d := by rw [smul_eq_mul, mul_one]
    rw [hd1]
  have hd : d ≠ 0 := by
    intro hd0
    have hν0 : ν (Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) = 0 := by
      rw [hmap, hd0]
      simp
    have hν1 : ν (Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) = 1 := by
      simp [ν, Measure.prod_prod, Real.volume_Ioo]
    rw [hν1] at hν0
    exact one_ne_zero hν0
  refine ⟨d⁻¹, ?_⟩
  rw [hν]
  ext s _
  have hms := congrArg (fun m : Measure (ℝ × (ℝ × ℝ)) => m s) hmap
  simp only [Measure.smul_apply, smul_eq_mul] at hms ⊢
  have hne0 : (d : ENNReal) ≠ 0 := ENNReal.coe_ne_zero.mpr hd
  have hnetop : (d : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
  calc
    ((volume : Measure E3).map L) s
        = ((d : ENNReal)⁻¹ * (d : ENNReal)) * ((volume : Measure E3).map L) s := by
          rw [ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    _ = (d : ENNReal)⁻¹ * ((d : ENNReal) * ((volume : Measure E3).map L) s) := by
          rw [mul_assoc]
    _ = ((d⁻¹ : NNReal) : ENNReal) * ν s := by
          rw [← hms, ENNReal.coe_inv hd]

private lemma norm_pow_mul_exp_bound (N : ℕ) (x : E3) :
    ‖x‖ ^ N * Real.exp (-‖x‖ ^ 2 / 2)
      ≤ (1 + 4 ^ N * (N.factorial : ℝ)) * Real.exp (-‖x‖ ^ 2 / 4) := by
  set r : ℝ := ‖x‖
  have hr : 0 ≤ r := norm_nonneg x
  have h1 : r ^ N ≤ 1 + r ^ (2 * N) := by
    by_cases hle : r ≤ 1
    · have : r ^ N ≤ 1 := pow_le_one₀ hr hle
      have : 0 ≤ r ^ (2 * N) := by positivity
      linarith
    · push_neg at hle
      have : r ^ N ≤ r ^ (2 * N) := pow_le_pow_right₀ hle.le (by omega)
      linarith
  have h2 : r ^ (2 * N) ≤ 4 ^ N * (N.factorial : ℝ) * Real.exp (r ^ 2 / 4) := by
    have hfac : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hexp := Real.pow_div_factorial_le_exp (r ^ 2 / 4) (by positivity) N
    have hmul : (r ^ 2 / 4) ^ N ≤ (N.factorial : ℝ) * Real.exp (r ^ 2 / 4) := by
      have := (div_le_iff₀ hfac).mp hexp
      linarith [mul_comm (Real.exp (r ^ 2 / 4)) (N.factorial : ℝ)]
    have h4 : (0 : ℝ) ≤ 4 ^ N := by positivity
    have hmul4 := mul_le_mul_of_nonneg_left hmul h4
    have hlhs : 4 ^ N * (r ^ 2 / 4) ^ N = r ^ (2 * N) := by
      rw [← mul_pow]
      have : (4 : ℝ) * (r ^ 2 / 4) = r ^ 2 := by ring
      rw [this, ← pow_mul]
    rw [hlhs] at hmul4
    linarith
  have h3 : 1 ≤ Real.exp (r ^ 2 / 4) := Real.one_le_exp (by positivity)
  have hsum : r ^ N ≤ (1 + 4 ^ N * (N.factorial : ℝ)) * Real.exp (r ^ 2 / 4) := by
    linarith
  have hexp_pos : 0 < Real.exp (-r ^ 2 / 2) := Real.exp_pos _
  have hfinal := mul_le_mul_of_nonneg_right hsum hexp_pos.le
  have hexp_eq : Real.exp (r ^ 2 / 4) * Real.exp (-r ^ 2 / 2) = Real.exp (-r ^ 2 / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_assoc, hexp_eq] at hfinal
  exact hfinal

private lemma realPoly_growth_bound (pp : MvPolynomial (Fin 3) ℝ) :
    ∃ K ≥ 0, ∃ d : ℕ, ∀ x : E3, |realPoly pp x| ≤ K * (1 + ‖x‖) ^ d := by
  induction pp using MvPolynomial.induction_on
  · next a =>
    exact ⟨|a|, abs_nonneg a, 0, fun x => by simp [realPoly]⟩
  · next p q hp hq =>
    rcases hp with ⟨K1, hK1, d1, hp⟩
    rcases hq with ⟨K2, hK2, d2, hq⟩
    refine ⟨K1 + K2, add_nonneg hK1 hK2, max d1 d2, fun x => ?_⟩
    have h1 : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
    have hd1 : (1 + ‖x‖) ^ d1 ≤ (1 + ‖x‖) ^ max d1 d2 := pow_le_pow_right₀ h1 (le_max_left _ _)
    have hd2 : (1 + ‖x‖) ^ d2 ≤ (1 + ‖x‖) ^ max d1 d2 := pow_le_pow_right₀ h1 (le_max_right _ _)
    calc
      |realPoly (p + q) x| = |realPoly p x + realPoly q x| := by simp [realPoly]
      _ ≤ |realPoly p x| + |realPoly q x| := abs_add_le _ _
      _ ≤ K1 * (1 + ‖x‖) ^ d1 + K2 * (1 + ‖x‖) ^ d2 := add_le_add (hp x) (hq x)
      _ ≤ K1 * (1 + ‖x‖) ^ max d1 d2 + K2 * (1 + ‖x‖) ^ max d1 d2 :=
          add_le_add (mul_le_mul_of_nonneg_left hd1 hK1) (mul_le_mul_of_nonneg_left hd2 hK2)
      _ = (K1 + K2) * (1 + ‖x‖) ^ max d1 d2 := by ring
  · next p j hp =>
    rcases hp with ⟨K1, hK1, d1, hp⟩
    refine ⟨K1, hK1, d1 + 1, fun x => ?_⟩
    have hj : |x j| ≤ 1 + ‖x‖ := by
      have hle : ‖x j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
      rw [Real.norm_eq_abs] at hle
      linarith
    calc
      |realPoly (p * X j) x| = |realPoly p x| * |x j| := by simp [realPoly, abs_mul]
      _ ≤ (K1 * (1 + ‖x‖) ^ d1) * (1 + ‖x‖) :=
          mul_le_mul (hp x) hj (abs_nonneg _) (by positivity)
      _ = K1 * (1 + ‖x‖) ^ (d1 + 1) := by rw [pow_succ]; ring

private lemma realPoly_gaussian_bound (pp : MvPolynomial (Fin 3) ℝ) :
    ∃ K ≥ 0, ∀ x : E3, |realPoly pp x| * Real.exp (-‖x‖ ^ 2 / 2) ≤ K * Real.exp (-‖x‖ ^ 2 / 4) := by
  rcases realPoly_growth_bound pp with ⟨K0, hK0, d, hbound⟩
  refine ⟨K0 * 2 ^ d * (2 + 4 ^ d * (d.factorial : ℝ)), by positivity, fun x => ?_⟩
  have hr : 0 ≤ ‖x‖ := norm_nonneg x
  have h1r : (1 + ‖x‖) ^ d ≤ 2 ^ d * (1 + ‖x‖ ^ d) := by
    have hmax : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
      have := le_max_left (1 : ℝ) ‖x‖
      have := le_max_right (1 : ℝ) ‖x‖
      linarith
    have hpow : (1 + ‖x‖) ^ d ≤ (2 * max 1 ‖x‖) ^ d :=
      pow_le_pow_left₀ (by positivity) hmax d
    rw [mul_pow] at hpow
    have hm : (max (1 : ℝ) ‖x‖) ^ d ≤ 1 + ‖x‖ ^ d := by
      by_cases h : ‖x‖ ≤ 1
      · rw [max_eq_left h, one_pow]
        have : 0 ≤ ‖x‖ ^ d := by positivity
        linarith
      · push_neg at h
        rw [max_eq_right h.le]
        linarith
    calc
      (1 + ‖x‖) ^ d ≤ 2 ^ d * (max (1 : ℝ) ‖x‖) ^ d := hpow
      _ ≤ 2 ^ d * (1 + ‖x‖ ^ d) := mul_le_mul_of_nonneg_left hm (by positivity)
  have hexp0 : Real.exp (-‖x‖ ^ 2 / 2) ≤ Real.exp (-‖x‖ ^ 2 / 4) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖x‖])
  have hexpd := norm_pow_mul_exp_bound d x
  have hmain : (1 + ‖x‖ ^ d) * Real.exp (-‖x‖ ^ 2 / 2)
      ≤ (2 + 4 ^ d * (d.factorial : ℝ)) * Real.exp (-‖x‖ ^ 2 / 4) := by
    rw [add_mul, one_mul]
    linarith
  calc
    |realPoly pp x| * Real.exp (-‖x‖ ^ 2 / 2)
        ≤ (K0 * (1 + ‖x‖) ^ d) * Real.exp (-‖x‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (hbound x) (Real.exp_pos _).le
    _ ≤ (K0 * (2 ^ d * (1 + ‖x‖ ^ d))) * Real.exp (-‖x‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1r hK0) (Real.exp_pos _).le
    _ = K0 * 2 ^ d * ((1 + ‖x‖ ^ d) * Real.exp (-‖x‖ ^ 2 / 2)) := by ring
    _ ≤ K0 * 2 ^ d * ((2 + 4 ^ d * (d.factorial : ℝ)) * Real.exp (-‖x‖ ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = K0 * 2 ^ d * (2 + 4 ^ d * (d.factorial : ℝ)) * Real.exp (-‖x‖ ^ 2 / 4) := by ring

private lemma integrable_exp_neg_div_four_R :
    Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 4)) volume := by
  have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  convert h using 1
  funext t
  congr 1
  ring

private lemma integrable_exp_neg_div_four_prod :
    Integrable (fun p : ℝ × (ℝ × ℝ) => Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 4))
      volume := by
  have h1 := integrable_exp_neg_div_four_R
  have hprod : Integrable
      (fun p : ℝ × (ℝ × ℝ) =>
        Real.exp (-p.1 ^ 2 / 4) * (Real.exp (-p.2.1 ^ 2 / 4) * Real.exp (-p.2.2 ^ 2 / 4)))
      volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact h1.mul_prod (h1.mul_prod h1)
  convert hprod using 1
  funext ⟨t, u, v⟩
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma integrable_exp_neg_div_four_E3 :
    Integrable (fun x : E3 => Real.exp (-‖x‖ ^ 2 / 4)) volume := by
  rcases volume_map_coordEquiv_eq_smul 0 with ⟨c, hc⟩
  let L := coordEquiv 0
  let g : ℝ × (ℝ × ℝ) → ℝ := fun p => Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 4)
  have hg_cont : Continuous g := by fun_prop
  have hg_int : Integrable g ((volume : Measure E3).map L) := by
    rw [hc]
    exact integrable_exp_neg_div_four_prod.smul_measure ENNReal.coe_ne_top
  have hcomp : Integrable (g ∘ L) volume :=
    (integrable_map_measure hg_cont.aestronglyMeasurable
      L.continuous.measurable.aemeasurable).mp hg_int
  convert hcomp using 1
  funext x
  have hnorm : ‖x‖ ^ 2 = (L x).1 ^ 2 + (L x).2.1 ^ 2 + (L x).2.2 ^ 2 := by
    have := norm_sq_coordEquiv_symm 0 (L x).1 (L x).2.1 (L x).2.2
    simpa [L] using this
  simp [g, hnorm]

private lemma integrable_norm_pow_gaussian (N : ℕ) :
    Integrable (fun x : E3 => ‖x‖ ^ N * Real.exp (-‖x‖ ^ 2 / 2)) volume := by
  have hcont : Continuous (fun x : E3 => ‖x‖ ^ N * Real.exp (-‖x‖ ^ 2 / 2)) := by fun_prop
  refine (integrable_exp_neg_div_four_E3.const_mul (1 + 4 ^ N * (N.factorial : ℝ))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_pow_mul_exp_bound N x

private lemma integrable_realPoly_gaussian (pp : MvPolynomial (Fin 3) ℝ) :
    Integrable (fun x : E3 => realPoly pp x * Real.exp (-‖x‖ ^ 2 / 2)) volume := by
  rcases realPoly_gaussian_bound pp with ⟨K, _, hbound⟩
  have hcont : Continuous (fun x : E3 => realPoly pp x * Real.exp (-‖x‖ ^ 2 / 2)) :=
    (contDiff_realPoly pp).continuous.mul (by fun_prop)
  refine (integrable_exp_neg_div_four_E3.const_mul K).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact hbound x

private lemma tendsto_exp_neg_sq_div_four_atTop :
    Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 4)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hdiv : Tendsto (fun t : ℝ => t ^ 2 / 4) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4) hsq
  have hneg : Tendsto (fun t : ℝ => -(t ^ 2 / 4)) atTop atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hdiv
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(t ^ 2 / 4))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  convert hexp using 1
  funext t
  congr 1
  ring

private lemma tendsto_exp_neg_sq_div_four_atBot :
    Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 4)) atBot (𝓝 0) := by
  have h := tendsto_exp_neg_sq_div_four_atTop.comp Filter.tendsto_neg_atBot_atTop
  convert h using 1
  funext t
  simp

private lemma gaussian_ibp_E3 (Q : MvPolynomial (Fin 3) ℝ) (ii : Fin 3) :
    ∫ x : E3, realPoly (pderiv ii Q) x * Real.exp (-‖x‖ ^ 2 / 2)
      = ∫ x : E3, x ii * realPoly Q x * Real.exp (-‖x‖ ^ 2 / 2) := by
  let L := coordEquiv ii
  let F1 : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    realPoly (pderiv ii Q) (L.symm p) * Real.exp (-‖L.symm p‖ ^ 2 / 2)
  let F2 : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    p.1 * realPoly Q (L.symm p) * Real.exp (-‖L.symm p‖ ^ 2 / 2)
  have hF1_cont : Continuous F1 :=
    ((contDiff_realPoly (pderiv ii Q)).continuous.comp L.symm.continuous).mul (by fun_prop)
  have hF2_cont : Continuous F2 :=
    (continuous_fst.mul ((contDiff_realPoly Q).continuous.comp L.symm.continuous)).mul (by fun_prop)
  have hF2_eq : ∀ p : ℝ × (ℝ × ℝ),
      F2 p = realPoly (X ii * Q) (L.symm p) * Real.exp (-‖L.symm p‖ ^ 2 / 2) := by
    intro p
    simp [F2, realPoly, L, coordEquiv_symm_apply_self]
  have hF1_int : Integrable F1 volume := by
    rcases realPoly_gaussian_bound (pderiv ii Q) with ⟨K, _, hK⟩
    refine (integrable_exp_neg_div_four_prod.const_mul K).mono' hF1_cont.aestronglyMeasurable
      (Eventually.of_forall fun ⟨t, u, v⟩ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa [L, norm_sq_coordEquiv_symm] using hK (L.symm (t, (u, v)))
  have hF2_int : Integrable F2 volume := by
    rcases realPoly_gaussian_bound (X ii * Q) with ⟨K, _, hK⟩
    refine (integrable_exp_neg_div_four_prod.const_mul K).mono' hF2_cont.aestronglyMeasurable
      (Eventually.of_forall fun ⟨t, u, v⟩ => ?_)
    rw [hF2_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa [L, norm_sq_coordEquiv_symm] using hK (L.symm (t, (u, v)))
  have hprod_eq : ∫ p : ℝ × (ℝ × ℝ), F1 p = ∫ p : ℝ × (ℝ × ℝ), F2 p := by
    rw [Measure.volume_eq_prod, integral_prod_symm F1 (by rwa [← Measure.volume_eq_prod]),
      integral_prod_symm F2 (by rwa [← Measure.volume_eq_prod])]
    refine integral_congr_ae (Eventually.of_forall fun ⟨u, v⟩ => ?_)
    let g : ℝ → ℝ := fun t => realPoly Q (L.symm (t, (u, v))) * Real.exp (-‖L.symm (t, (u, v))‖ ^ 2 / 2)
    have hderiv : ∀ t : ℝ, HasDerivAt g (F1 (t, (u, v)) - F2 (t, (u, v))) t := by
      intro t
      have hQ : HasDerivAt (fun s : ℝ => realPoly Q (L.symm (s, (u, v))))
          (realPoly (pderiv ii Q) (L.symm (t, (u, v)))) t := by
        have hline := hasDerivAt_realPoly_line Q
          (u • basisVec (nextIdx ii) + v • basisVec (prevIdx ii)) (basisVec ii) t
        have hpt : ∀ s : ℝ,
            (u • basisVec (nextIdx ii) + v • basisVec (prevIdx ii)) + s • basisVec ii
              = L.symm (s, (u, v)) := by
          intro s
          change (u • basisVec (nextIdx ii) + v • basisVec (prevIdx ii)) + s • basisVec ii
            = s • basisVec ii + u • basisVec (nextIdx ii) + v • basisVec (prevIdx ii)
          abel
        have hfun : (fun s : ℝ => realPoly Q
            ((u • basisVec (nextIdx ii) + v • basisVec (prevIdx ii)) + s • basisVec ii))
            = fun s : ℝ => realPoly Q (L.symm (s, (u, v))) := by
          funext s
          rw [hpt s]
        rw [hfun, hpt t] at hline
        have hsum : ∑ j : Fin 3, (basisVec ii) j * realPoly (pderiv j Q) (L.symm (t, (u, v)))
            = realPoly (pderiv ii Q) (L.symm (t, (u, v))) := by
          have hterm : ∀ j : Fin 3,
              (basisVec ii) j * realPoly (pderiv j Q) (L.symm (t, (u, v)))
                = if j = ii then realPoly (pderiv ii Q) (L.symm (t, (u, v))) else 0 := by
            intro j
            by_cases hj : j = ii
            · subst hj; simp [basisVec, single_apply]
            · simp [basisVec, single_apply, hj]
          simp [hterm]
        rw [hsum] at hline
        exact hline
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-‖L.symm (s, (u, v))‖ ^ 2 / 2))
          (Real.exp (-‖L.symm (t, (u, v))‖ ^ 2 / 2) * (-t)) t := by
        have hfun : (fun s : ℝ => Real.exp (-‖L.symm (s, (u, v))‖ ^ 2 / 2))
            = fun s : ℝ => Real.exp (-(s ^ 2 + u ^ 2 + v ^ 2) / 2) := by
          funext s
          rw [norm_sq_coordEquiv_symm]
        rw [hfun]
        have harg : HasDerivAt (fun s : ℝ => -(s ^ 2 + u ^ 2 + v ^ 2) / 2) (-t) t := by
          have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
            simpa using hasDerivAt_pow 2 t
          have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + u ^ 2 + v ^ 2) (2 * t) t :=
            (hsq.add_const (u ^ 2)).add_const (v ^ 2)
          have h2 : HasDerivAt (fun s : ℝ => -(s ^ 2 + u ^ 2 + v ^ 2) / 2) (-(2 * t) / 2) t :=
            h1.neg.div_const 2
          convert h2 using 1
          ring
        have hexp' := harg.exp
        rw [← norm_sq_coordEquiv_symm ii t u v] at hexp'
        exact hexp'
      have hmul := hQ.mul hexp
      convert hmul using 1
      simp only [F1, F2]
      ring
    have hslice_int : ∀ (P : MvPolynomial (Fin 3) ℝ),
        Integrable (fun t : ℝ => realPoly P (L.symm (t, (u, v)))
          * Real.exp (-‖L.symm (t, (u, v))‖ ^ 2 / 2)) volume := by
      intro P
      rcases realPoly_gaussian_bound P with ⟨K, _, hK⟩
      have hcont : Continuous (fun t : ℝ => realPoly P (L.symm (t, (u, v)))
          * Real.exp (-‖L.symm (t, (u, v))‖ ^ 2 / 2)) :=
        ((contDiff_realPoly P).continuous.comp
          (L.symm.continuous.comp (continuous_id.prodMk continuous_const))).mul (by fun_prop)
      refine (integrable_exp_neg_div_four_R.const_mul
        (K * Real.exp (-(u ^ 2 + v ^ 2) / 4))).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hb := hK (L.symm (t, (u, v)))
      rw [norm_sq_coordEquiv_symm] at hb ⊢
      have hexp_split : Real.exp (-(t ^ 2 + u ^ 2 + v ^ 2) / 4)
          = Real.exp (-(u ^ 2 + v ^ 2) / 4) * Real.exp (-t ^ 2 / 4) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_split] at hb
      linarith
    have h1_int : Integrable (fun t : ℝ => F1 (t, (u, v))) volume := hslice_int (pderiv ii Q)
    have h2_int : Integrable (fun t : ℝ => F2 (t, (u, v))) volume := by
      simpa [hF2_eq] using hslice_int (X ii * Q)
    have hlim : ∀ l : Filter ℝ, Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 4)) l (𝓝 0) →
        Tendsto g l (𝓝 0) := by
      intro l hl
      rcases realPoly_gaussian_bound Q with ⟨K, _, hK⟩
      refine squeeze_zero_norm (fun t => ?_)
        (by simpa using hl.const_mul (K * Real.exp (-(u ^ 2 + v ^ 2) / 4)))
      simp only [g, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hb := hK (L.symm (t, (u, v)))
      rw [norm_sq_coordEquiv_symm] at hb ⊢
      have hexp_split : Real.exp (-(t ^ 2 + u ^ 2 + v ^ 2) / 4)
          = Real.exp (-(u ^ 2 + v ^ 2) / 4) * Real.exp (-t ^ 2 / 4) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_split] at hb
      linarith
    have hsub := integral_of_hasDerivAt_of_tendsto hderiv (h1_int.sub h2_int)
      (hlim atBot tendsto_exp_neg_sq_div_four_atBot)
      (hlim atTop tendsto_exp_neg_sq_div_four_atTop)
    rw [sub_self, integral_sub h1_int h2_int] at hsub
    exact sub_eq_zero.mp hsub
  rcases volume_map_coordEquiv_eq_smul ii with ⟨c, hc⟩
  have hpull1 : ∫ x : E3, F1 (L x) ∂volume = (c : ENNReal).toReal • ∫ p, F1 p ∂volume := by
    rw [← integral_map L.continuous.measurable.aemeasurable hF1_cont.aestronglyMeasurable,
      hc, integral_smul_measure]
  have hpull2 : ∫ x : E3, F2 (L x) ∂volume = (c : ENNReal).toReal • ∫ p, F2 p ∂volume := by
    rw [← integral_map L.continuous.measurable.aemeasurable hF2_cont.aestronglyMeasurable,
      hc, integral_smul_measure]
  have heq : ∫ x : E3, F1 (L x) ∂volume = ∫ x : E3, F2 (L x) ∂volume := by
    rw [hpull1, hpull2, hprod_eq]
  simpa [F1, F2, L, coordEquiv_apply_fst] using heq

private def radialMoment (N : ℕ) : ℝ :=
  ∫ r : Ioi (0 : ℝ), (r : ℝ) ^ N * Real.exp (-(r : ℝ) ^ 2 / 2) ∂(Measure.volumeIoiPow 2)

private lemma integral_E3_radial (N : ℕ) (f : E3 → ℝ)
    (hscale : ∀ (r : ℝ), 0 < r → ∀ w : S2, f (r • (w : E3)) = r ^ N * f w) :
    ∫ x : E3, f x * Real.exp (-‖x‖ ^ 2 / 2)
      = radialMoment N * ∫ w : S2, f w ∂sphereMeasure := by
  let g : E3 → ℝ := fun x => f x * Real.exp (-‖x‖ ^ 2 / 2)
  have hcompl : (volume : Measure E3).restrict ({0} : Set E3)ᶜ = volume :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]
      simpa using (measure_singleton (0 : E3) : (volume : Measure E3) {0} = 0))
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by
    rw [finrank_euclideanSpace_fin]
  have hmp : MeasurePreserving (homeomorphUnitSphereProd E3)
      ((volume : Measure E3).comap Subtype.val)
      (sphereMeasure.prod (Measure.volumeIoiPow 2)) := by
    simpa [hdim, sphereMeasure] using
      Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E3)
  have h1 : ∫ x : E3, g x
      = ∫ x : ↥(({0} : Set E3)ᶜ), g x ∂((volume : Measure E3).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton (0 : E3)).compl g, hcompl]
  have h2 : ∫ x : ↥(({0} : Set E3)ᶜ), g x ∂((volume : Measure E3).comap Subtype.val)
      = ∫ p : S2 × Ioi (0 : ℝ), g ((homeomorphUnitSphereProd E3).symm p)
          ∂(sphereMeasure.prod (Measure.volumeIoiPow 2)) := by
    have hc := hmp.integral_comp (homeomorphUnitSphereProd E3).measurableEmbedding
      (fun p : S2 × Ioi (0 : ℝ) => g ((homeomorphUnitSphereProd E3).symm p))
    simpa using hc
  have h3 : (fun p : S2 × Ioi (0 : ℝ) => g ((homeomorphUnitSphereProd E3).symm p))
      = fun p : S2 × Ioi (0 : ℝ) =>
          f p.1 * ((p.2 : ℝ) ^ N * Real.exp (-(p.2 : ℝ) ^ 2 / 2)) := by
    funext ⟨w, r⟩
    simp only [g, homeomorphUnitSphereProd_symm_apply_coe]
    have hnorm : ‖(r : ℝ) • (w : E3)‖ = (r : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg r.2.le, norm_eq_of_mem_sphere w, mul_one]
    rw [hnorm, hscale r r.2 w]
    ring
  have hprod :
      ∫ p : S2 × Ioi (0 : ℝ), f p.1 * ((p.2 : ℝ) ^ N * Real.exp (-(p.2 : ℝ) ^ 2 / 2))
          ∂(sphereMeasure.prod (Measure.volumeIoiPow 2))
        = (∫ w : S2, f w ∂sphereMeasure) * radialMoment N :=
    integral_prod_mul (f := fun w : S2 => f w)
      (g := fun r : Ioi (0 : ℝ) => (r : ℝ) ^ N * Real.exp (-(r : ℝ) ^ 2 / 2))
  rw [show (∫ x : E3, f x * Real.exp (-‖x‖ ^ 2 / 2)) = ∫ x : E3, g x from rfl, h1, h2, h3,
    hprod, mul_comm]

private lemma integral_norm_pow_gaussian_pos (N : ℕ) :
    0 < ∫ x : E3, ‖x‖ ^ N * Real.exp (-‖x‖ ^ 2 / 2) := by
  let F : E3 → ℝ := fun x => ‖x‖ ^ N * Real.exp (-‖x‖ ^ 2 / 2)
  let B : Set E3 := Metric.ball (basisVec 0) (1 / 2)
  let m : ℝ := (1 / 2 : ℝ) ^ N * Real.exp (-(3 / 2 : ℝ) ^ 2 / 2)
  have hm_pos : 0 < m := by positivity
  have hB_lt : volume B < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (basisVec 0) (1 / 2)).measure_lt_top
  have hB_pos : 0 < volume B := Metric.measure_ball_pos volume (basisVec 0) (by norm_num)
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hB_lt⟩
  have hbasis_norm : ‖basisVec 0‖ = 1 := by
    have hsq : ‖basisVec 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [basisVec, single_apply]
    nlinarith [norm_nonneg (basisVec 0)]
  have hF_ge : ∀ x ∈ B, m ≤ F x := by
    intro x hx
    have hdist : ‖x - basisVec 0‖ < 1 / 2 := by
      simpa [B, Metric.mem_ball, dist_eq_norm] using hx
    have hlow : 1 / 2 ≤ ‖x‖ := by
      have htri : ‖basisVec 0‖ ≤ ‖basisVec 0 - x‖ + ‖x‖ := norm_le_norm_sub_add (basisVec 0) x
      rw [norm_sub_rev] at htri
      linarith
    have hhigh : ‖x‖ ≤ 3 / 2 := by
      have htri : ‖x‖ ≤ ‖x - basisVec 0‖ + ‖basisVec 0‖ := norm_le_norm_sub_add x (basisVec 0)
      linarith
    have hpow : (1 / 2 : ℝ) ^ N ≤ ‖x‖ ^ N := pow_le_pow_left₀ (by norm_num) hlow N
    have hexp : Real.exp (-(3 / 2 : ℝ) ^ 2 / 2) ≤ Real.exp (-‖x‖ ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [norm_nonneg x])
    exact mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
  have hF_int : Integrable F volume := integrable_norm_pow_gaussian N
  have h1 : (volume B).toReal * m = ∫ _ in B, m := by
    rw [setIntegral_const, Measure.real_def, smul_eq_mul]
  have h2 : ∫ _ in B, m ≤ ∫ x in B, F x :=
    setIntegral_mono_on (integrable_const m) hF_int.integrableOn
      Metric.isOpen_ball.measurableSet hF_ge
  have h3 : ∫ x in B, F x ≤ ∫ x : E3, F x :=
    setIntegral_le_integral hF_int (Eventually.of_forall fun x => by positivity)
  have hvol_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hB_pos.ne' hB_lt.ne
  have hprod_pos : 0 < (volume B).toReal * m := mul_pos hvol_pos hm_pos
  linarith

private lemma radialMoment_ne_zero (N : ℕ) : radialMoment N ≠ 0 := by
  have hrad := integral_E3_radial N (fun x : E3 => ‖x‖ ^ N) (fun r hr w => by
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere w, mul_one, one_pow, mul_one])
  have hpos := integral_norm_pow_gaussian_pos N
  rw [hrad] at hpos
  exact left_ne_zero_of_mul hpos.ne'

private lemma integral_sphere_one_ne_zero : ∫ _w : S2, (1 : ℝ) ∂sphereMeasure ≠ 0 := by
  have hrad := integral_E3_radial 0 (fun x : E3 => ‖x‖ ^ 0) (fun r hr w => by simp)
  have hpos := integral_norm_pow_gaussian_pos 0
  rw [hrad] at hpos
  have hne : radialMoment 0 * ∫ _w : S2, (1 : ℝ) ∂sphereMeasure ≠ 0 := by
    simpa using hpos.ne'
  exact right_ne_zero_of_mul hne

private lemma integral_fin3_sum (f : Fin 3 → E3 → ℝ)
    (hf : ∀ ii : Fin 3, Integrable (f ii) volume) :
    ∫ x : E3, ∑ ii : Fin 3, f ii x = ∑ ii : Fin 3, ∫ x : E3, f ii x := by
  simp only [Fin.sum_univ_three]
  have h01 : Integrable (fun x : E3 => f 0 x + f 1 x) volume :=
    ((hf 0).add (hf 1)).congr (Eventually.of_forall fun x => Pi.add_apply (f 0) (f 1) x)
  rw [integral_add h01 (hf 2), integral_add (hf 0) (hf 1)]

private lemma integral_E3_laplacian {NN : ℕ} {pp : MvPolynomial (Fin 3) ℝ}
    (hp : pp.IsHomogeneous NN) :
    ∫ x : E3, realPoly (polyLaplacian pp) x * Real.exp (-‖x‖ ^ 2 / 2)
      = (NN : ℝ) * ∫ x : E3, realPoly pp x * Real.exp (-‖x‖ ^ 2 / 2) := by
  have hsum1 : ∫ x : E3, realPoly (polyLaplacian pp) x * Real.exp (-‖x‖ ^ 2 / 2)
      = ∑ ii : Fin 3, ∫ x : E3, realPoly (pderiv ii (pderiv ii pp)) x * Real.exp (-‖x‖ ^ 2 / 2) := by
    have hfun : (fun x : E3 => realPoly (polyLaplacian pp) x * Real.exp (-‖x‖ ^ 2 / 2))
        = fun x => ∑ ii : Fin 3, realPoly (pderiv ii (pderiv ii pp)) x * Real.exp (-‖x‖ ^ 2 / 2) := by
      funext x
      simp [polyLaplacian, realPoly, map_sum, Finset.sum_mul]
    rw [hfun]
    exact integral_fin3_sum (fun ii x => realPoly (pderiv ii (pderiv ii pp)) x * Real.exp (-‖x‖ ^ 2 / 2))
      fun ii => integrable_realPoly_gaussian _
  have hsum2 : ∑ ii : Fin 3, ∫ x : E3, realPoly (pderiv ii (pderiv ii pp)) x * Real.exp (-‖x‖ ^ 2 / 2)
      = ∑ ii : Fin 3, ∫ x : E3, x ii * realPoly (pderiv ii pp) x * Real.exp (-‖x‖ ^ 2 / 2) :=
    Finset.sum_congr rfl fun ii _ => gaussian_ibp_E3 (pderiv ii pp) ii
  have hsum3 : ∑ ii : Fin 3, ∫ x : E3, x ii * realPoly (pderiv ii pp) x * Real.exp (-‖x‖ ^ 2 / 2)
      = ∫ x : E3, (∑ ii : Fin 3, x ii * realPoly (pderiv ii pp) x) * Real.exp (-‖x‖ ^ 2 / 2) := by
    rw [← integral_fin3_sum]
    · congr 1
      funext x
      rw [Finset.sum_mul]
    · intro ii
      exact (integrable_realPoly_gaussian (X ii * pderiv ii pp)).congr
        (Eventually.of_forall fun x => by simp only [realPoly, map_mul, eval_X])
  rw [hsum1, hsum2, hsum3]
  have heuler : (fun x : E3 => (∑ ii : Fin 3, x ii * realPoly (pderiv ii pp) x) * Real.exp (-‖x‖ ^ 2 / 2))
      = fun x : E3 => (NN : ℝ) * (realPoly pp x * Real.exp (-‖x‖ ^ 2 / 2)) := by
    funext x
    rw [euler_realPoly_of_scale (realPoly_smul_vec hp) x, mul_assoc]
  rw [heuler, integral_const_mul]

private lemma radialMoment_add_two_even (k : ℕ) :
    radialMoment (2 * k + 2) = (2 * k + 3 : ℝ) * radialMoment (2 * k) := by
  let R2 : MvPolynomial (Fin 3) ℝ := X (0 : Fin 3) ^ 2 + X (1 : Fin 3) ^ 2 + X (2 : Fin 3) ^ 2
  have hR2 : ∀ x : E3, realPoly R2 x = ‖x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [R2, realPoly, Real.norm_eq_abs, sq_abs]
  have hR2k : ∀ x : E3, realPoly (R2 ^ k) x = ‖x‖ ^ (2 * k) := by
    intro x
    rw [realPoly, map_pow]
    have h := hR2 x
    rw [realPoly] at h
    rw [h, ← pow_mul]
  have hscale : ∀ (t : ℝ) (x : E3), realPoly (R2 ^ k) (t • x) = t ^ (2 * k) * realPoly (R2 ^ k) x := by
    intro t x
    rw [hR2k, hR2k, norm_smul, Real.norm_eq_abs, mul_pow, pow_mul, sq_abs, ← pow_mul]
  have hterm : ∀ ii : Fin 3,
      ∫ x : E3, x ii * x ii * realPoly (R2 ^ k) x * Real.exp (-‖x‖ ^ 2 / 2)
        = ∫ x : E3, (realPoly (R2 ^ k) x + x ii * realPoly (pderiv ii (R2 ^ k)) x)
            * Real.exp (-‖x‖ ^ 2 / 2) := by
    intro ii
    have hibp := (gaussian_ibp_E3 (X ii * R2 ^ k) ii).symm
    have hderiv : ∀ x : E3, realPoly (pderiv ii (X ii * R2 ^ k)) x
        = realPoly (R2 ^ k) x + x ii * realPoly (pderiv ii (R2 ^ k)) x := by
      intro x
      have hleib : pderiv ii (X ii * R2 ^ k) = X ii * pderiv ii (R2 ^ k) + R2 ^ k * pderiv ii (X ii) := by
        simpa [smul_eq_mul] using (pderiv ii).leibniz (X ii) (R2 ^ k)
      rw [hleib]
      simp [realPoly, MvPolynomial.pderiv_X_self]
      ring
    rw [show (fun x : E3 => x ii * x ii * realPoly (R2 ^ k) x * Real.exp (-‖x‖ ^ 2 / 2))
          = fun x => x ii * realPoly (X ii * R2 ^ k) x * Real.exp (-‖x‖ ^ 2 / 2) from by
        funext x; simp [realPoly]; ring]
    rw [hibp]
    congr 1
    funext x
    rw [hderiv x]
  have hlhs : ∑ ii : Fin 3, ∫ x : E3, x ii * x ii * realPoly (R2 ^ k) x * Real.exp (-‖x‖ ^ 2 / 2)
      = ∫ x : E3, ‖x‖ ^ (2 * k + 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
    rw [← integral_fin3_sum]
    · congr 1
      funext x
      rw [← Finset.sum_mul, ← Finset.sum_mul, hR2k x]
      have hsq : ∑ ii : Fin 3, x ii * x ii = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        ring
      rw [hsq, pow_add]
      ring
    · intro ii
      exact (integrable_realPoly_gaussian (X ii * (X ii * R2 ^ k))).congr
        (Eventually.of_forall fun x => by simp only [realPoly, map_mul, eval_X]; ring)
  have hrhs : ∑ ii : Fin 3,
        ∫ x : E3, (realPoly (R2 ^ k) x + x ii * realPoly (pderiv ii (R2 ^ k)) x)
          * Real.exp (-‖x‖ ^ 2 / 2)
      = (2 * k + 3 : ℝ) * ∫ x : E3, ‖x‖ ^ (2 * k) * Real.exp (-‖x‖ ^ 2 / 2) := by
    rw [← integral_fin3_sum]
    · have hfun : (fun x : E3 => ∑ ii : Fin 3,
          (realPoly (R2 ^ k) x + x ii * realPoly (pderiv ii (R2 ^ k)) x)
            * Real.exp (-‖x‖ ^ 2 / 2))
          = fun x : E3 => (2 * k + 3 : ℝ) * (‖x‖ ^ (2 * k) * Real.exp (-‖x‖ ^ 2 / 2)) := by
        funext x
        rw [← Finset.sum_mul, Finset.sum_add_distrib, euler_realPoly_of_scale hscale x]
        have h3 : ∑ _ii : Fin 3, realPoly (R2 ^ k) x = 3 * realPoly (R2 ^ k) x := by
          rw [Fin.sum_univ_three]; ring
        rw [h3, hR2k x]
        push_cast
        ring
      rw [hfun, integral_const_mul]
    · intro ii
      have hi1 := integrable_realPoly_gaussian (R2 ^ k)
      have hi2 : Integrable (fun x : E3 => x ii * realPoly (pderiv ii (R2 ^ k)) x
          * Real.exp (-‖x‖ ^ 2 / 2)) volume :=
        (integrable_realPoly_gaussian (X ii * pderiv ii (R2 ^ k))).congr
          (Eventually.of_forall fun x => by simp only [realPoly, map_mul, eval_X])
      exact (hi1.add hi2).congr (Eventually.of_forall fun x => by rw [Pi.add_apply]; ring)
  have heq : ∫ x : E3, ‖x‖ ^ (2 * k + 2) * Real.exp (-‖x‖ ^ 2 / 2)
      = (2 * k + 3 : ℝ) * ∫ x : E3, ‖x‖ ^ (2 * k) * Real.exp (-‖x‖ ^ 2 / 2) := by
    rw [← hlhs, ← hrhs]
    exact Finset.sum_congr rfl fun ii _ => hterm ii
  have hrad1 := integral_E3_radial (2 * k + 2) (fun x : E3 => ‖x‖ ^ (2 * k + 2)) (fun r hr w => by
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere w, mul_one, one_pow, mul_one])
  have hrad2 := integral_E3_radial (2 * k) (fun x : E3 => ‖x‖ ^ (2 * k)) (fun r hr w => by
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere w, mul_one, one_pow, mul_one])
  rw [hrad1, hrad2] at heq
  have h1 : ∀ w : S2, ‖(w : E3)‖ ^ (2 * k + 2) = 1 := fun w => by
    rw [norm_eq_of_mem_sphere w, one_pow]
  have h2 : ∀ w : S2, ‖(w : E3)‖ ^ (2 * k) = 1 := fun w => by
    rw [norm_eq_of_mem_sphere w, one_pow]
  simp only [h1, h2, ← mul_assoc] at heq
  exact mul_right_cancel₀ integral_sphere_one_ne_zero heq

private lemma integral_sphere_eq_zero_of_odd {N : ℕ} (f : E3 → ℝ)
    (hscale : ∀ (r : ℝ), 0 < r → ∀ w : S2, f (r • (w : E3)) = r ^ N * f w)
    (hneg : ∀ x : E3, f (-x) = -f x) :
    ∫ w : S2, f w ∂sphereMeasure = 0 := by
  have hI : ∫ x : E3, f x * Real.exp (-‖x‖ ^ 2 / 2) = 0 := by
    have h := integral_neg_eq_self (fun x : E3 => f x * Real.exp (-‖x‖ ^ 2 / 2)) volume
    have h' : (fun x : E3 => f (-x) * Real.exp (-‖-x‖ ^ 2 / 2))
        = fun x : E3 => -(f x * Real.exp (-‖x‖ ^ 2 / 2)) := by
      funext x
      rw [hneg x, norm_neg, neg_mul]
    rw [h', integral_neg] at h
    linarith
  rw [integral_E3_radial N f hscale] at hI
  exact (mul_eq_zero.mp hI).resolve_left (radialMoment_ne_zero N)

/-- For a homogeneous polynomial `P` of degree `N`, `∮ ΔP = N (N+1) ∮ P` on the unit sphere. -/
theorem integral_sphere_laplacian {NN : ℕ} {pp : MvPolynomial (Fin 3) ℝ} (hp : pp.IsHomogeneous NN) :
    ∫ ww : S2, realPoly (polyLaplacian pp) ww ∂sphereMeasure
      = (NN : ℝ) * (NN + 1) * ∫ ww : S2, realPoly pp ww ∂sphereMeasure := by
  by_cases h0 : NN = 0
  · subst h0
    have hzero : ∀ ww : S2, realPoly (polyLaplacian pp) ww = 0 := fun ww =>
      realPoly_polyLaplacian_eq_zero_of_le_one hp (by omega) ww
    simp [hzero]
  · by_cases hodd : NN % 2 = 1
    · have hp_neg : ∀ x : E3, realPoly pp (-x) = -realPoly pp x := by
        intro x
        have h := realPoly_smul_vec hp (-1) x
        have hpow : (-1 : ℝ) ^ NN = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
        simpa [hpow] using h
      have hp_zero : ∫ ww : S2, realPoly pp ww ∂sphereMeasure = 0 :=
        integral_sphere_eq_zero_of_odd (realPoly pp)
          (fun r _ w => realPoly_smul_vec hp r w) hp_neg
      rw [hp_zero, mul_zero]
      by_cases h1 : NN = 1
      · subst h1
        have hzero : ∀ ww : S2, realPoly (polyLaplacian pp) ww = 0 := fun ww =>
          realPoly_polyLaplacian_eq_zero_of_le_one hp (by omega) ww
        simp [hzero]
      · have hge2 : 2 ≤ NN := by omega
        have hlap_neg : ∀ x : E3, realPoly (polyLaplacian pp) (-x) = -realPoly (polyLaplacian pp) x := by
          intro x
          have h := realPoly_polyLaplacian_smul hp hge2 (by norm_num : (-1 : ℝ) ≠ 0) x
          have hodd2 : Odd (NN - 2) := Nat.odd_iff.mpr (by omega)
          have hpow : (-1 : ℝ) ^ (NN - 2) = -1 := hodd2.neg_one_pow
          simpa [hpow] using h
        exact integral_sphere_eq_zero_of_odd (realPoly (polyLaplacian pp))
          (fun r hr w => realPoly_polyLaplacian_smul hp hge2 hr.ne' w) hlap_neg
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, NN = 2 * k + 2 := ⟨(NN - 2) / 2, by omega⟩
      have hge2 : 2 ≤ 2 * k + 2 := by omega
      have hE3 := integral_E3_laplacian hp
      have hrad_lap := integral_E3_radial (2 * k) (realPoly (polyLaplacian pp))
        (fun r hr w => by
          simpa using realPoly_polyLaplacian_smul hp hge2 hr.ne' w)
      have hrad_p := integral_E3_radial (2 * k + 2) (realPoly pp)
        (fun r _ w => realPoly_smul_vec hp r w)
      rw [hrad_lap, hrad_p, radialMoment_add_two_even k] at hE3
      have hrearr : radialMoment (2 * k) * ∫ ww : S2, realPoly (polyLaplacian pp) ww ∂sphereMeasure
          = radialMoment (2 * k) * (((2 * k + 2 : ℕ) : ℝ) * (((2 * k + 2 : ℕ) : ℝ) + 1)
              * ∫ ww : S2, realPoly pp ww ∂sphereMeasure) := by
        rw [hE3]
        push_cast
        ring
      exact mul_left_cancel₀ (radialMoment_ne_zero (2 * k)) hrearr

private lemma integral_E3_harmonic_grad {l1 l2 : ℕ} {p1 p2 : MvPolynomial (Fin 3) ℝ}
    (h2 : p2.IsHomogeneous l2) (hh2 : polyLaplacian p2 = 0) :
    (l2 : ℝ) * ∫ x : E3, realPoly p1 x * realPoly p2 x * Real.exp (-‖x‖ ^ 2 / 2)
      = ∑ ii : Fin 3, ∫ x : E3, realPoly (pderiv ii p1) x * realPoly (pderiv ii p2) x
          * Real.exp (-‖x‖ ^ 2 / 2) := by
  have hibp : ∀ ii : Fin 3,
      ∫ x : E3, x ii * realPoly p1 x * realPoly (pderiv ii p2) x * Real.exp (-‖x‖ ^ 2 / 2)
        = ∫ x : E3, (realPoly (pderiv ii p1) x * realPoly (pderiv ii p2) x
            + realPoly p1 x * realPoly (pderiv ii (pderiv ii p2)) x)
            * Real.exp (-‖x‖ ^ 2 / 2) := by
    intro ii
    have h := (gaussian_ibp_E3 (p1 * pderiv ii p2) ii).symm
    have hleib : pderiv ii (p1 * pderiv ii p2)
        = p1 * pderiv ii (pderiv ii p2) + pderiv ii p2 * pderiv ii p1 := by
      simpa [smul_eq_mul] using (pderiv ii).leibniz p1 (pderiv ii p2)
    have hfun : ∀ x : E3, realPoly (pderiv ii (p1 * pderiv ii p2)) x
        = realPoly (pderiv ii p1) x * realPoly (pderiv ii p2) x
          + realPoly p1 x * realPoly (pderiv ii (pderiv ii p2)) x := by
      intro x
      rw [hleib]
      simp [realPoly]
      ring
    rw [show (fun x : E3 => x ii * realPoly p1 x * realPoly (pderiv ii p2) x * Real.exp (-‖x‖ ^ 2 / 2))
          = fun x => x ii * realPoly (p1 * pderiv ii p2) x * Real.exp (-‖x‖ ^ 2 / 2) from by
        funext x; simp [realPoly]; ring]
    rw [h]
    congr 1
    funext x
    rw [hfun x]
  have hsum_lhs : ∑ ii : Fin 3,
        ∫ x : E3, x ii * realPoly p1 x * realPoly (pderiv ii p2) x * Real.exp (-‖x‖ ^ 2 / 2)
      = (l2 : ℝ) * ∫ x : E3, realPoly p1 x * realPoly p2 x * Real.exp (-‖x‖ ^ 2 / 2) := by
    rw [← integral_fin3_sum]
    · have hfun : (fun x : E3 => ∑ ii : Fin 3,
          x ii * realPoly p1 x * realPoly (pderiv ii p2) x * Real.exp (-‖x‖ ^ 2 / 2))
          = fun x : E3 => (l2 : ℝ) * (realPoly p1 x * realPoly p2 x * Real.exp (-‖x‖ ^ 2 / 2)) := by
        funext x
        have hstep : ∑ ii : Fin 3,
            x ii * realPoly p1 x * realPoly (pderiv ii p2) x * Real.exp (-‖x‖ ^ 2 / 2)
            = realPoly p1 x * (∑ ii : Fin 3, x ii * realPoly (pderiv ii p2) x)
              * Real.exp (-‖x‖ ^ 2 / 2) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ii _ => by ring
        rw [hstep, euler_realPoly_of_scale (realPoly_smul_vec h2) x]
        ring
      rw [hfun, integral_const_mul]
    · intro ii
      exact (integrable_realPoly_gaussian (X ii * (p1 * pderiv ii p2))).congr
        (Eventually.of_forall fun x => by simp only [realPoly, map_mul, eval_X]; ring)
  have hsum_rhs : ∑ ii : Fin 3,
        ∫ x : E3, (realPoly (pderiv ii p1) x * realPoly (pderiv ii p2) x
          + realPoly p1 x * realPoly (pderiv ii (pderiv ii p2)) x)
          * Real.exp (-‖x‖ ^ 2 / 2)
      = ∑ ii : Fin 3, ∫ x : E3, realPoly (pderiv ii p1) x * realPoly (pderiv ii p2) x
          * Real.exp (-‖x‖ ^ 2 / 2) := by
    have hsplit : ∀ ii : Fin 3,
        ∫ x : E3, (realPoly (pderiv ii p1) x * realPoly (pderiv ii p2) x
          + realPoly p1 x * realPoly (pderiv ii (pderiv ii p2)) x)
          * Real.exp (-‖x‖ ^ 2 / 2)
        = (∫ x : E3, realPoly (pderiv ii p1) x * realPoly (pderiv ii p2) x * Real.exp (-‖x‖ ^ 2 / 2))
          + (∫ x : E3, realPoly p1 x * realPoly (pderiv ii (pderiv ii p2)) x * Real.exp (-‖x‖ ^ 2 / 2)) := by
      intro ii
      have hi1 : Integrable (fun x : E3 => realPoly (pderiv ii p1) x * realPoly (pderiv ii p2) x
          * Real.exp (-‖x‖ ^ 2 / 2)) volume := by
        simpa [realPoly] using integrable_realPoly_gaussian (pderiv ii p1 * pderiv ii p2)
      have hi2 : Integrable (fun x : E3 => realPoly p1 x * realPoly (pderiv ii (pderiv ii p2)) x
          * Real.exp (-‖x‖ ^ 2 / 2)) volume := by
        simpa [realPoly] using integrable_realPoly_gaussian (p1 * pderiv ii (pderiv ii p2))
      simpa [add_mul] using integral_add hi1 hi2
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have hlap0 : ∑ ii : Fin 3,
        ∫ x : E3, realPoly p1 x * realPoly (pderiv ii (pderiv ii p2)) x * Real.exp (-‖x‖ ^ 2 / 2)
        = 0 := by
      rw [← integral_fin3_sum]
      · have hzero : (fun x : E3 => ∑ ii : Fin 3,
            realPoly p1 x * realPoly (pderiv ii (pderiv ii p2)) x * Real.exp (-‖x‖ ^ 2 / 2))
            = fun _ => 0 := by
          funext x
          have : ∑ ii : Fin 3,
              realPoly p1 x * realPoly (pderiv ii (pderiv ii p2)) x * Real.exp (-‖x‖ ^ 2 / 2)
              = realPoly p1 x * realPoly (polyLaplacian p2) x * Real.exp (-‖x‖ ^ 2 / 2) := by
            simp [polyLaplacian, realPoly, map_sum, Finset.mul_sum, Finset.sum_mul]
          rw [this, hh2]
          simp [realPoly]
        rw [hzero, integral_zero]
      · intro ii
        simpa [realPoly] using integrable_realPoly_gaussian (p1 * pderiv ii (pderiv ii p2))
    rw [hlap0, add_zero]
  rw [← hsum_lhs, ← hsum_rhs]
  exact Finset.sum_congr rfl fun ii _ => hibp ii

/-- Harmonic homogeneous polynomials of different degrees are orthogonal on the sphere. -/
theorem integral_sphere_mul_of_ne {l1 l2 : ℕ} (hne : l1 ≠ l2) {p1 p2 : MvPolynomial (Fin 3) ℝ}
    (h1 : p1.IsHomogeneous l1) (h2 : p2.IsHomogeneous l2) (hh1 : polyLaplacian p1 = 0)
    (hh2 : polyLaplacian p2 = 0) :
    ∫ ww : S2, realPoly p1 ww * realPoly p2 ww ∂sphereMeasure = 0 := by
  have heq1 := integral_E3_harmonic_grad (l1 := l1) (p1 := p1) h2 hh2
  have heq2 := integral_E3_harmonic_grad (l1 := l2) (p1 := p2) h1 hh1
  have hcomm_I : ∫ x : E3, realPoly p2 x * realPoly p1 x * Real.exp (-‖x‖ ^ 2 / 2)
      = ∫ x : E3, realPoly p1 x * realPoly p2 x * Real.exp (-‖x‖ ^ 2 / 2) := by
    congr 1; funext x; ring
  have hcomm_sum : ∑ ii : Fin 3, ∫ x : E3, realPoly (pderiv ii p2) x * realPoly (pderiv ii p1) x
        * Real.exp (-‖x‖ ^ 2 / 2)
      = ∑ ii : Fin 3, ∫ x : E3, realPoly (pderiv ii p1) x * realPoly (pderiv ii p2) x
        * Real.exp (-‖x‖ ^ 2 / 2) :=
    Finset.sum_congr rfl fun ii _ => by congr 1; funext x; ring
  rw [hcomm_I, hcomm_sum] at heq2
  have hdiff : ((l2 : ℝ) - (l1 : ℝ))
      * ∫ x : E3, realPoly p1 x * realPoly p2 x * Real.exp (-‖x‖ ^ 2 / 2) = 0 := by
    linarith
  have hneR : (l2 : ℝ) - (l1 : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne.symm)
  have hE3_zero : ∫ x : E3, realPoly p1 x * realPoly p2 x * Real.exp (-‖x‖ ^ 2 / 2) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left hneR
  have hrad := integral_E3_radial (l1 + l2) (fun x => realPoly p1 x * realPoly p2 x)
    (fun r _ w => by
      rw [realPoly_smul_vec h1 r w, realPoly_smul_vec h2 r w, pow_add]
      ring)
  rw [hrad] at hE3_zero
  exact (mul_eq_zero.mp hE3_zero).resolve_left (radialMoment_ne_zero (l1 + l2))

private lemma inner_cross_cross (a b x : E3) :
    ⟪cross a x, cross b x⟫ = ⟪a, b⟫ * ‖x‖ ^ 2 - ⟪a, x⟫ * ⟪b, x⟫ := by
  simp [cross, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    RCLike.inner_apply, Real.norm_eq_abs, sq_abs]
  ring

private lemma integrable_realPoly_sphere (pp : MvPolynomial (Fin 3) ℝ) :
    Integrable (fun ww : S2 => realPoly pp ww) sphereMeasure := by
  haveI : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  exact ((contDiff_realPoly pp).continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integral_sphere_toroidal_general {l1 l2 : ℕ} {p1 p2 : MvPolynomial (Fin 3) ℝ}
    (h1 : p1.IsHomogeneous l1) (h2 : p2.IsHomogeneous l2) (hh1 : polyLaplacian p1 = 0)
    (hh2 : polyLaplacian p2 = 0) :
    ∫ ww : S2, ⟪cross (∇ (realPoly p1) (ww : E3)) ww, cross (∇ (realPoly p2) (ww : E3)) ww⟫ ∂sphereMeasure
      = ((1 / 2 : ℝ) * ((l1 + l2 : ℕ) : ℝ) * (((l1 + l2 : ℕ) : ℝ) + 1) - (l1 : ℝ) * (l2 : ℝ))
        * ∫ ww : S2, realPoly p1 ww * realPoly p2 ww ∂sphereMeasure := by
  have hpt : ∀ ww : S2,
      ⟪cross (∇ (realPoly p1) (ww : E3)) ww, cross (∇ (realPoly p2) (ww : E3)) ww⟫
        = (1 / 2 : ℝ) * realPoly (polyLaplacian (p1 * p2)) ww
          - (l1 : ℝ) * (l2 : ℝ) * realPoly (p1 * p2) ww := by
    intro ww
    rw [inner_cross_cross, norm_eq_of_mem_sphere ww, one_pow, mul_one,
      inner_grad_self_of_scale (realPoly_smul_vec h1) ww,
      inner_grad_self_of_scale (realPoly_smul_vec h2) ww]
    have hgrad : ⟪∇ (realPoly p1) (ww : E3), ∇ (realPoly p2) (ww : E3)⟫
        = (1 / 2 : ℝ) * realPoly (polyLaplacian (p1 * p2)) ww := by
      have hlap := realPoly_polyLaplacian_mul p1 p2 ww
      rw [hh1, hh2] at hlap
      simp only [realPoly, map_zero, mul_zero, zero_add] at hlap
      rw [PiLp.inner_apply]
      have hsum : ∑ ii : Fin 3, ⟪(∇ (realPoly p1) (ww : E3)) ii, (∇ (realPoly p2) (ww : E3)) ii⟫
          = ∑ ii : Fin 3, realPoly (pderiv ii p1) ww * realPoly (pderiv ii p2) ww := by
        refine Finset.sum_congr rfl fun ii _ => ?_
        rw [RCLike.inner_apply, gradient_realPoly, gradient_realPoly]
        simp only [starRingEnd_apply, star_trivial]
        ring
      rw [hsum]
      simp only [realPoly] at hlap ⊢
      linarith
    rw [hgrad]
    simp only [realPoly, map_mul]
    ring
  simp_rw [hpt]
  rw [integral_sub ((integrable_realPoly_sphere _).const_mul _)
        ((integrable_realPoly_sphere _).const_mul _),
    integral_const_mul, integral_const_mul, integral_sphere_laplacian (h1.mul h2)]
  have hmul_int : ∫ ww : S2, realPoly (p1 * p2) ww ∂sphereMeasure
      = ∫ ww : S2, realPoly p1 ww * realPoly p2 ww ∂sphereMeasure := by
    congr 1; funext ww; simp [realPoly]
  rw [hmul_int]
  ring

/-- The toroidal fields `w_H = -x × ∇H` of two harmonic homogeneous polynomials of the same
degree `l` satisfy `∮ w_{H1} · w_{H2} = l (l+1) ∮ H1 H2`. -/
theorem integral_sphere_toroidal {ll : ℕ} {p1 p2 : MvPolynomial (Fin 3) ℝ}
    (h1 : p1.IsHomogeneous ll) (h2 : p2.IsHomogeneous ll) (hh1 : polyLaplacian p1 = 0)
    (hh2 : polyLaplacian p2 = 0) :
    ∫ ww : S2, ⟪cross (∇ (realPoly p1) (ww : E3)) ww, cross (∇ (realPoly p2) (ww : E3)) ww⟫ ∂sphereMeasure
      = (ll : ℝ) * (ll + 1) * ∫ ww : S2, realPoly p1 ww * realPoly p2 ww ∂sphereMeasure := by
  rw [integral_sphere_toroidal_general h1 h2 hh1 hh2]
  congr 1
  push_cast
  ring

/-- For different degrees the toroidal fields are orthogonal on the sphere. -/
theorem integral_sphere_toroidal_of_ne {l1 l2 : ℕ} (hne : l1 ≠ l2) {p1 p2 : MvPolynomial (Fin 3) ℝ}
    (h1 : p1.IsHomogeneous l1) (h2 : p2.IsHomogeneous l2) (hh1 : polyLaplacian p1 = 0)
    (hh2 : polyLaplacian p2 = 0) :
    ∫ ww : S2, ⟪cross (∇ (realPoly p1) (ww : E3)) ww, cross (∇ (realPoly p2) (ww : E3)) ww⟫ ∂sphereMeasure
      = 0 := by
  rw [integral_sphere_toroidal_general h1 h2 hh1 hh2, integral_sphere_mul_of_ne hne h1 h2 hh1 hh2,
    mul_zero]

end DynamoLaws
