-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Gubbins.Ellipsoid
public import DynamoLaws.Gubbins.SphereIntegral
public import DynamoLaws.Gubbins.Radial

/-!
# Theorem 2(c): coupling of zonal multipoles on oblate spheroids
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient ENNReal

/-! ### Helper lemmas: algebra of the zonal polynomials -/

open MvPolynomial in
private def cylMon (mm jj : ℕ) : MvPolynomial (Fin 3) ℝ := (X 0 ^ 2 + X 1 ^ 2) ^ mm * X 2 ^ jj

private def hz (ll mm : ℕ) : ℝ :=
  (-1 : ℝ) ^ mm * (ll.descFactorial (2 * mm) : ℝ) / (4 ^ mm * (mm.factorial : ℝ) ^ 2)

private def uc (nn mm : ℕ) : ℝ :=
  (-1 : ℝ) ^ mm * ((nn + 2).descFactorial (2 * mm + 2) : ℝ)
    / (2 * 4 ^ mm * (mm.factorial : ℝ) * ((mm + 1).factorial : ℝ))

private lemma desc_succ (NN kk : ℕ) :
    (NN.descFactorial (kk + 1) : ℝ) = ((NN : ℝ) - kk) * (NN.descFactorial kk : ℝ) := by
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  rcases le_or_gt kk NN with hh | hh
  · rw [Nat.cast_sub hh]
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 hh]; simp

private lemma hz_succ (ll mm : ℕ) :
    4 * ((mm : ℝ) + 1) ^ 2 * hz ll (mm + 1) = -(((ll : ℝ) - 2 * mm) * (ll - 2 * mm - 1) * hz ll mm) := by
  have h1 : (mm.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((mm : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (ll.descFactorial (2 * (mm + 1)) : ℝ)
      = ((ll : ℝ) - 2 * mm - 1) * (((ll : ℝ) - 2 * mm) * (ll.descFactorial (2 * mm) : ℝ)) := by
    rw [show 2 * (mm + 1) = 2 * mm + 1 + 1 by ring, desc_succ, desc_succ]
    push_cast; ring
  unfold hz
  rw [h3, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma hz_eq_zero {ll mm : ℕ} (hh : ll < 2 * mm) : hz ll mm = 0 := by
  simp [hz, Nat.descFactorial_eq_zero_iff_lt.2 hh]

private lemma uc_eq_zero {nn mm : ℕ} (hh : nn < 2 * mm) : uc nn mm = 0 := by
  have h1 : (nn + 2).descFactorial (2 * mm + 2) = 0 :=
    Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
  rw [uc, h1]; simp

private lemma uc_succ (nn mm : ℕ) :
    4 * ((mm : ℝ) + 1) * (mm + 2) * uc nn (mm + 1)
      = -(((nn : ℝ) - 2 * mm) * (nn - 2 * mm - 1) * uc nn mm) := by
  have h1 : (mm.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((mm : ℝ) + 1) ≠ 0 := by positivity
  have h4 : ((mm : ℝ) + 2) ≠ 0 := by positivity
  have h3 : ((nn + 2).descFactorial (2 * (mm + 1) + 2) : ℝ)
      = ((nn : ℝ) - 2 * mm - 1) * (((nn : ℝ) - 2 * mm)
        * ((nn + 2).descFactorial (2 * mm + 2) : ℝ)) := by
    rw [show 2 * (mm + 1) + 2 = 2 * mm + 2 + 1 + 1 by ring, desc_succ, desc_succ]
    push_cast; ring
  unfold uc
  rw [h3, Nat.factorial_succ (mm + 1), Nat.factorial_succ mm, pow_succ, pow_succ]
  push_cast
  rw [show (mm : ℝ) + 1 + 1 = mm + 2 by ring]
  field_simp

private lemma uc_step (nn mm : ℕ) :
    ((nn : ℝ) + 2 - 2 * mm) * (nn + 1 - 2 * mm) * uc (nn + 2) mm
      = ((nn : ℝ) + 3) * (nn + 4) * uc nn mm := by
  have h3 : ((nn : ℝ) + 2 - 2 * mm) * (nn + 1 - 2 * mm)
        * ((nn + 2 + 2).descFactorial (2 * mm + 2) : ℝ)
      = ((nn : ℝ) + 3) * (nn + 4) * ((nn + 2).descFactorial (2 * mm + 2) : ℝ) := by
    have h5 := desc_succ (nn + 2 + 2) (2 * mm + 2)
    have h6 := desc_succ (nn + 2 + 2) (2 * mm + 2 + 1)
    rw [h5, Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ] at h6
    push_cast at h6
    linear_combination -h6
  unfold uc
  linear_combination ((-1 : ℝ) ^ mm
    / (2 * 4 ^ mm * (mm.factorial : ℝ) * ((mm + 1).factorial : ℝ))) * h3

private lemma uc_of_hz (nn mm : ℕ) :
    ((nn : ℝ) + 1 - 2 * mm) * hz (nn + 1) mm - 2 * ((mm : ℝ) + 1) * hz (nn + 1) (mm + 1)
      = uc nn mm := by
  have h1 : (mm.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((mm : ℝ) + 1) ≠ 0 := by positivity
  have h5 := hz_succ (nn + 1) mm
  have h6 : hz (nn + 1) (mm + 1) = -(((nn : ℝ) + 1 - 2 * mm) * (nn - 2 * mm) * hz (nn + 1) mm)
      / (4 * ((mm : ℝ) + 1) ^ 2) := by
    rw [eq_div_iff (by positivity)]
    push_cast at h5
    linear_combination h5
  have h7 : ((nn + 2).descFactorial (2 * mm + 2) : ℝ)
      = ((nn : ℝ) + 2) * ((nn + 1 - 2 * mm) * ((nn + 1).descFactorial (2 * mm) : ℝ)) := by
    rw [Nat.succ_descFactorial_succ, Nat.cast_mul, desc_succ]
    push_cast; ring
  rw [h6]
  unfold uc hz
  rw [h7, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma uc_sign (nn mm : ℕ) : 0 ≤ (-1 : ℝ) ^ mm * uc nn mm := by
  have h1 : (-1 : ℝ) ^ mm * uc nn mm = ((nn + 2).descFactorial (2 * mm + 2) : ℝ)
    / (2 * 4 ^ mm * (mm.factorial : ℝ) * ((mm + 1).factorial : ℝ)) := by
    have h2 : (-1 : ℝ) ^ mm * (-1) ^ mm = 1 := by rw [← mul_pow]; simp
    unfold uc
    linear_combination (((nn + 2).descFactorial (2 * mm + 2) : ℝ)
      / (2 * 4 ^ mm * (mm.factorial : ℝ) * ((mm + 1).factorial : ℝ))) * h2
  rw [h1]; positivity

private lemma uc_zero_pos (nn : ℕ) : 0 < uc nn 0 := by
  have h1 : 0 < (nn + 2).descFactorial 2 := Nat.descFactorial_pos.2 (by omega)
  have h2 : (0 : ℝ) < ((nn + 2).descFactorial 2 : ℝ) := by exact_mod_cast h1
  simp only [uc, pow_zero, Nat.factorial]
  positivity

private lemma zonalPoly_eq (ll NN : ℕ) (hN : ll / 2 + 1 ≤ NN) :
    zonalPoly ll = ∑ mm ∈ Finset.range NN, MvPolynomial.C (hz ll mm) * cylMon mm (ll - 2 * mm) := by
  have h1 : zonalPoly ll = ∑ mm ∈ Finset.range (ll / 2 + 1),
      MvPolynomial.C (hz ll mm) * cylMon mm (ll - 2 * mm) := by
    unfold zonalPoly
    refine Finset.sum_congr rfl fun mm hm => ?_
    have h2 : 2 * mm ≤ ll := by have := Finset.mem_range.1 hm; omega
    have h3 : ((ll - 2 * mm).factorial : ℝ) * (ll.descFactorial (2 * mm) : ℝ) = ll.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial h2
    have h4 : ((ll - 2 * mm).factorial : ℝ) ≠ 0 := by positivity
    have h5 : (mm.factorial : ℝ) ≠ 0 := by positivity
    rw [cylMon, ← mul_assoc]
    congr 3
    unfold hz
    rw [← h3]
    field_simp
  rw [h1]
  refine Finset.sum_subset (Finset.range_mono hN) fun mm _ hm => ?_
  rw [hz_eq_zero (by have := Finset.mem_range.not.1 hm; omega)]
  simp

open MvPolynomial in
private lemma pderiv_cylMon_zero (mm jj : ℕ) :
    pderiv 0 (cylMon mm jj) = C (2 * (mm : ℝ)) * X 0 * cylMon (mm - 1) jj := by
  simp only [cylMon, Derivation.leibniz, Derivation.leibniz_pow, map_add, pderiv_X, smul_eq_mul,
    nsmul_eq_mul, map_mul, map_natCast, map_ofNat]
  simp
  ring

open MvPolynomial in
private lemma pderiv_cylMon_one (mm jj : ℕ) :
    pderiv 1 (cylMon mm jj) = C (2 * (mm : ℝ)) * X 1 * cylMon (mm - 1) jj := by
  simp only [cylMon, Derivation.leibniz, Derivation.leibniz_pow, map_add, pderiv_X, smul_eq_mul,
    nsmul_eq_mul, map_mul, map_natCast, map_ofNat]
  simp
  ring

open MvPolynomial in
private lemma pderiv_cylMon_two (mm jj : ℕ) :
    pderiv 2 (cylMon mm jj) = C (jj : ℝ) * cylMon mm (jj - 1) := by
  simp only [cylMon, Derivation.leibniz, Derivation.leibniz_pow, map_add, pderiv_X, smul_eq_mul,
    nsmul_eq_mul, map_natCast]
  simp
  ring

open MvPolynomial in
private lemma polyLaplacian_cylMon (mm jj : ℕ) :
    polyLaplacian (cylMon mm jj) = C (4 * (mm : ℝ) ^ 2) * cylMon (mm - 1) jj
      + C ((jj : ℝ) * (jj - 1)) * cylMon mm (jj - 2) := by
  have h2 : pderiv 2 (pderiv 2 (cylMon mm jj)) = C ((jj : ℝ) * (jj - 1)) * cylMon mm (jj - 2) := by
    rw [pderiv_cylMon_two, pderiv_C_mul, pderiv_cylMon_two, ← mul_assoc, ← C_mul]
    rcases jj with _ | jj
    · simp
    · simp
  have h01 : pderiv 0 (pderiv 0 (cylMon mm jj)) + pderiv 1 (pderiv 1 (cylMon mm jj))
      = C (4 * (mm : ℝ) ^ 2) * cylMon (mm - 1) jj := by
    rcases mm with _ | mm
    · simp [pderiv_cylMon_zero, pderiv_cylMon_one]
    · have h3 : C (mm : ℝ) * ((X 0 ^ 2 + X 1 ^ 2) * cylMon (mm - 1) jj)
          = C (mm : ℝ) * cylMon mm jj := by
        rcases mm with _ | mm
        · simp
        · simp only [cylMon, Nat.add_sub_cancel]; ring
      rw [pderiv_cylMon_zero, pderiv_cylMon_one, Nat.add_sub_cancel, mul_assoc, mul_assoc,
        pderiv_C_mul, pderiv_C_mul, Derivation.leibniz, Derivation.leibniz, pderiv_cylMon_zero,
        pderiv_cylMon_one]
      simp only [pderiv_X_self, smul_eq_mul, C_mul, map_natCast, map_ofNat, C_pow,
        Nat.cast_add, Nat.cast_one, C_add, C_1] at h3 ⊢
      linear_combination (4 * ((mm : MvPolynomial (Fin 3) ℝ) + 1)) * h3
  rw [polyLaplacian, Fin.sum_univ_three, h01, h2]

open MvPolynomial in
private lemma polyLaplacian_sum (ss : Finset ℕ) (aa : ℕ → ℝ) (ff : ℕ → MvPolynomial (Fin 3) ℝ) :
    polyLaplacian (∑ mm ∈ ss, C (aa mm) * ff mm) = ∑ mm ∈ ss, C (aa mm) * polyLaplacian (ff mm) := by
  unfold polyLaplacian
  simp only [map_sum, pderiv_C_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem zonalPoly_isHomogeneous (ll : ℕ) : (zonalPoly ll).IsHomogeneous ll := by
  unfold zonalPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun mm hm => ?_
  have h2 : 2 * mm ≤ ll := by have := Finset.mem_range.1 hm; omega
  have h3 : (0 + 2 * mm) + (ll - 2 * mm) = ll := by omega
  rw [← h3]
  refine ((MvPolynomial.isHomogeneous_C _ _).mul ?_).mul ?_
  · exact (((MvPolynomial.isHomogeneous_X ℝ 0).pow 2).add
      ((MvPolynomial.isHomogeneous_X ℝ 1).pow 2)).pow mm
  · rw [h3]
    simpa using (MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3)).pow (ll - 2 * mm)

theorem polyLaplacian_zonalPoly (ll : ℕ) : polyLaplacian (zonalPoly ll) = 0 := by
  rw [zonalPoly_eq ll (ll + 1) (by omega), polyLaplacian_sum]
  simp only [polyLaplacian_cylMon, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← MvPolynomial.C_mul]
  rw [Finset.sum_range_succ', Finset.sum_range_succ (fun mm => MvPolynomial.C (hz ll mm
    * ((ll - 2 * mm : ℕ) : ℝ) * (((ll - 2 * mm : ℕ) : ℝ) - 1)) * cylMon mm (ll - 2 * mm - 2))]
  have h1 : ll - 2 * ll = 0 := by omega
  rw [h1]
  simp only [Nat.cast_zero, zero_mul, mul_zero, MvPolynomial.C_0, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.add_sub_cancel]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun mm _ => ?_
  have h2 : ll - 2 * (mm + 1) = ll - 2 * mm - 2 := by omega
  rw [h2, ← add_mul, ← MvPolynomial.C_add]
  have h3 : hz ll (mm + 1) * 4 * ((mm + 1 : ℕ) : ℝ) ^ 2
      + hz ll mm * ((ll - 2 * mm : ℕ) : ℝ) * (((ll - 2 * mm : ℕ) : ℝ) - 1) = 0 := by
    have h4 := hz_succ ll mm
    rcases le_or_gt (2 * mm) ll with h5 | h5
    · rw [Nat.cast_sub h5]
      push_cast
      linear_combination h4
    · rw [hz_eq_zero h5, hz_eq_zero (show ll < 2 * (mm + 1) by omega)]
      ring
  rw [h3, MvPolynomial.C_0, zero_mul]

theorem zonalPoly_rotZ (ll : ℕ) (tt : ℝ) (xx : E3) :
    realPoly (zonalPoly ll) (rotZ tt xx) = realPoly (zonalPoly ll) xx := by
  have h0 : rotZ tt xx 0 = Real.cos tt * xx 0 - Real.sin tt * xx 1 := rfl
  have h1 : rotZ tt xx 1 = Real.sin tt * xx 0 + Real.cos tt * xx 1 := rfl
  have h2 : rotZ tt xx 2 = xx 2 := rfl
  have h3 : rotZ tt xx 0 ^ 2 + rotZ tt xx 1 ^ 2 = xx 0 ^ 2 + xx 1 ^ 2 := by
    rw [h0, h1]
    linear_combination (xx 0 ^ 2 + xx 1 ^ 2) * Real.sin_sq_add_cos_sq tt
  simp only [realPoly, zonalPoly, map_sum, map_mul, map_pow, map_add, MvPolynomial.eval_C,
    MvPolynomial.eval_X, h3, h2]

/-! ### Helper lemmas: the expansion of a stretched zonal polynomial -/

open Polynomial in
private def up (tt : ℝ) (nn : ℕ) : Polynomial ℝ :=
  ∑ mm ∈ Finset.range (nn + 1), monomial mm (uc nn mm * tt ^ mm)

private lemma up_coeff (tt : ℝ) (nn mm : ℕ) : (up tt nn).coeff mm = uc nn mm * tt ^ mm := by
  simp only [up, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq (Finset.range (nn + 1)) mm fun kk => uc nn kk * tt ^ kk]
  split_ifs with hh
  · rfl
  · rw [uc_eq_zero (by have := Finset.mem_range.not.1 hh; omega)]; simp

private lemma up_eval_pos {tt : ℝ} (ht : 0 ≤ tt) (nn : ℕ) : 0 < (up tt nn).eval (-1) := by
  simp only [up, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  refine Finset.sum_pos' (fun mm _ => ?_) ⟨0, by simp, by simpa using uc_zero_pos nn⟩
  have h1 := mul_nonneg (uc_sign nn mm) (pow_nonneg ht mm)
  linarith

open Polynomial in
private def Lop (ww : ℝ) (ff : Polynomial ℝ) : Polynomial ℝ :=
  4 * X * (1 + X) * derivative (derivative ff) + (8 - C (4 * ww - 6) * X) * derivative ff
    + C (ww * (ww - 1)) * ff

open Polynomial in
private lemma Lop_coeff (ww : ℝ) (ff : Polynomial ℝ) (mm : ℕ) :
    (Lop ww ff).coeff mm = 4 * ((mm : ℝ) + 1) * (mm + 2) * ff.coeff (mm + 1)
      + (ww - 2 * mm) * (ww - 2 * mm - 1) * ff.coeff mm := by
  have h1 : Lop ww ff = C 4 * (X * derivative (derivative ff))
      + C 4 * (X * (X * derivative (derivative ff))) + C 8 * derivative ff
      - C (4 * ww - 6) * (X * derivative ff) + C (ww * (ww - 1)) * ff := by
    have h4 : (C 4 : Polynomial ℝ) = 4 := map_ofNat C 4
    have h8 : (C 8 : Polynomial ℝ) = 8 := map_ofNat C 8
    rw [Lop, h4, h8]; ring
  rw [h1]
  simp only [coeff_add, coeff_sub, coeff_C_mul]
  rcases mm with _ | _ | mm
  · simp only [coeff_X_mul_zero, coeff_derivative]
    push_cast; ring
  · simp only [coeff_X_mul, coeff_X_mul_zero, coeff_derivative]
    push_cast; ring
  · simp only [coeff_X_mul, coeff_derivative]
    push_cast; ring

private lemma Lop_sub (ww : ℝ) (ff gg : Polynomial ℝ) : Lop ww (ff - gg) = Lop ww ff - Lop ww gg := by
  simp only [Lop, map_sub]; ring

private lemma Lop_add (ww : ℝ) (ff gg : Polynomial ℝ) : Lop ww (ff + gg) = Lop ww ff + Lop ww gg := by
  simp only [Lop, map_add]; ring

private lemma Lop_C_mul (ww aa : ℝ) (ff : Polynomial ℝ) :
    Lop ww (Polynomial.C aa * ff) = Polynomial.C aa * Lop ww ff := by
  simp only [Lop, Polynomial.derivative_C_mul]; ring

private lemma Lop_sum (ww : ℝ) (ss : Finset ℕ) (ff : ℕ → Polynomial ℝ) :
    Lop ww (∑ ii ∈ ss, ff ii) = ∑ ii ∈ ss, Lop ww (ff ii) := by
  simp only [Lop, map_sum, Finset.mul_sum, Finset.sum_add_distrib]

private lemma Lop_up (tt : ℝ) (nn : ℕ) :
    Lop ((nn + 2 : ℕ) : ℝ) (up tt (nn + 2))
      = Polynomial.C (-((tt - 1) * ((nn : ℝ) + 3) * (nn + 4))) * up tt nn := by
  ext mm
  rw [Lop_coeff, Polynomial.coeff_C_mul, up_coeff, up_coeff, up_coeff]
  have h1 := uc_succ (nn + 2) mm
  have h2 := uc_step nn mm
  push_cast at h1 ⊢
  linear_combination tt ^ (mm + 1) * h1 + (1 - tt) * tt ^ mm * h2

private lemma Lop_up_one (nn : ℕ) : Lop (nn : ℝ) (up 1 nn) = 0 := by
  ext mm
  rw [Lop_coeff, up_coeff, up_coeff]
  have h1 := uc_succ nn mm
  simp only [one_pow, mul_one, Polynomial.coeff_zero]
  linear_combination h1

open Polynomial in
private lemma Lop_pow_mul {jj : ℝ} {ff : Polynomial ℝ} (hf : Lop jj ff = 0) (ii : ℕ) :
    Lop (jj + 2 * ((ii : ℝ) + 1)) ((1 + X) ^ (ii + 1) * ff)
      = C (2 * ((ii : ℝ) + 1) * (2 * ((ii : ℝ) + 1) + 2 * jj + 3)) * ((1 + X) ^ ii * ff) := by
  have hD : derivative (1 + X : Polynomial ℝ) = 1 := by simp
  have hP : (1 + X) * derivative ((1 + X : Polynomial ℝ) ^ ii) = (ii : Polynomial ℝ) * (1 + X) ^ ii := by
    rcases ii with _ | ii
    · simp
    · rw [derivative_pow_succ, hD]
      simp only [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
      ring
  have h1 : derivative ((1 + X : Polynomial ℝ) ^ (ii + 1)) = ((ii : Polynomial ℝ) + 1) * (1 + X) ^ ii := by
    rw [derivative_pow_succ, hD]
    simp only [map_add, map_natCast, map_one, mul_one]
  have hc : derivative ((ii : Polynomial ℝ) + 1) = 0 := by simp
  have h2 : derivative (derivative ((1 + X : Polynomial ℝ) ^ (ii + 1) * ff))
      = ((ii : Polynomial ℝ) + 1) * derivative ((1 + X : Polynomial ℝ) ^ ii) * ff
        + 2 * (((ii : Polynomial ℝ) + 1) * (1 + X) ^ ii) * derivative ff
        + (1 + X) ^ (ii + 1) * derivative (derivative ff) := by
    simp only [derivative_mul, derivative_add, h1, hc]
    ring
  unfold Lop at hf ⊢
  rw [h2, derivative_mul, h1]
  simp only [map_add, map_sub, map_mul, map_one, map_natCast, map_ofNat] at hf ⊢
  linear_combination (1 + X) ^ (ii + 1) * hf + 4 * X * ((ii : Polynomial ℝ) + 1) * ff * hP

open Polynomial in
private lemma Lop_unique {nn : ℕ} {ff : Polynomial ℝ} (hf : Lop (nn : ℝ) ff = 0)
    (he : ff.eval (-1) = 0) : ff = 0 := by
  have key : ∀ mm, uc nn 0 * ff.coeff mm = ff.coeff 0 * uc nn mm := by
    intro mm
    induction mm with
    | zero => ring
    | succ mm ih =>
      have h1 := congrArg (fun pp : Polynomial ℝ => pp.coeff mm) hf
      simp only [Lop_coeff, coeff_zero] at h1
      have h2 := uc_succ nn mm
      have h3 : 4 * ((mm : ℝ) + 1) * (mm + 2) ≠ 0 := by positivity
      refine mul_left_cancel₀ h3 ?_
      linear_combination uc nn 0 * h1 - ff.coeff 0 * h2
        - ((nn : ℝ) - 2 * mm) * (nn - 2 * mm - 1) * ih
  have h4 : C (uc nn 0) * ff = C (ff.coeff 0) * up 1 nn := by
    ext mm
    rw [coeff_C_mul, coeff_C_mul, up_coeff, key, one_pow, mul_one]
  have h5 := congrArg (eval (-1)) h4
  rw [eval_mul, eval_mul, he, eval_C, eval_C, mul_zero] at h5
  have h6 : ff.coeff 0 = 0 := by
    rcases mul_eq_zero.1 h5.symm with h7 | h7
    · exact h7
    · exact absurd h7 (up_eval_pos zero_le_one nn).ne'
  ext mm
  have h8 := key mm
  rw [h6, zero_mul] at h8
  simpa [(uc_zero_pos nn).ne'] using h8

open Polynomial in
private lemma up_expand {tt : ℝ} (ht : 1 < tt) (nn : ℕ) :
    ∃ al : ℕ → ℝ, (∀ ii, 0 < (-1 : ℝ) ^ ii * al ii) ∧
      up tt nn = ∑ ii ∈ Finset.range (nn / 2 + 1), C (al ii) * ((1 + X) ^ ii * up 1 (nn - 2 * ii)) := by
  have hbase : ∀ kk, kk < 2 → ∃ al : ℕ → ℝ, (∀ ii, 0 < (-1 : ℝ) ^ ii * al ii) ∧
      up tt kk = ∑ ii ∈ Finset.range (kk / 2 + 1), C (al ii) * ((1 + X) ^ ii * up 1 (kk - 2 * ii)) := by
    intro kk hk
    refine ⟨fun ii => (-1) ^ ii, fun ii => ?_, ?_⟩
    · rw [← mul_pow]; simp
    · rw [show kk / 2 + 1 = 1 by omega, Finset.sum_range_one]
      simp only [pow_zero, map_one, one_mul, mul_zero, Nat.sub_zero]
      ext mm
      rw [up_coeff, up_coeff]
      rcases mm with _ | mm
      · simp
      · rw [uc_eq_zero (by omega)]; simp
  induction nn using Nat.twoStepInduction with
  | zero => exact hbase 0 (by norm_num)
  | one => exact hbase 1 (by norm_num)
  | more nn ih _ =>
    obtain ⟨be, hb, hE⟩ := ih
    let dd : ℕ → ℝ := fun ii =>
      2 * ((ii : ℝ) + 1) * (2 * ((ii : ℝ) + 1) + 2 * ((nn - 2 * ii : ℕ) : ℝ) + 3)
    have hd : ∀ ii, 0 < dd ii := fun ii => by positivity
    let cc : ℝ := (tt - 1) * ((nn : ℝ) + 3) * (nn + 4)
    have hcc : 0 < cc := mul_pos (mul_pos (by linarith) (by positivity)) (by positivity)
    let al : ℕ → ℝ := fun ii => match ii with
      | 0 => (up tt (nn + 2)).eval (-1) / (up 1 (nn + 2)).eval (-1)
      | ii + 1 => -(cc / dd ii) * be ii
    have hal0 : al 0 = (up tt (nn + 2)).eval (-1) / (up 1 (nn + 2)).eval (-1) := rfl
    have hals : ∀ ii, al (ii + 1) = -(cc / dd ii) * be ii := fun _ => rfl
    have hp1 := up_eval_pos zero_le_one (nn + 2)
    refine ⟨al, fun ii => ?_, ?_⟩
    · rcases ii with _ | ii
      · rw [hal0, pow_zero, one_mul]
        exact div_pos (up_eval_pos (by linarith) _) hp1
      · rw [hals, pow_succ]
        have h1 := mul_pos (div_pos hcc (hd ii)) (hb ii)
        linarith
    · have hr : (nn + 2) / 2 + 1 = nn / 2 + 1 + 1 := by omega
      have hi : ∀ ii, nn + 2 - 2 * (ii + 1) = nn - 2 * ii := fun ii => by omega
      rw [hr, Finset.sum_range_succ', ← sub_eq_zero]
      simp only [hi, pow_zero, one_mul, mul_zero, Nat.sub_zero]
      refine Lop_unique (nn := nn + 2) ?_ ?_
      · rw [Lop_sub, Lop_add, Lop_sum, Lop_up, Lop_C_mul, Lop_up_one, mul_zero, add_zero]
        nth_rewrite 1 [hE]
        rw [Finset.mul_sum, sub_eq_zero]
        refine Finset.sum_congr rfl fun ii hii => ?_
        have h2 : 2 * ii ≤ nn := by have := Finset.mem_range.1 hii; omega
        have h3 : ((nn + 2 : ℕ) : ℝ) = ((nn - 2 * ii : ℕ) : ℝ) + 2 * ((ii : ℝ) + 1) := by
          rw [Nat.cast_sub h2]; push_cast; ring
        rw [Lop_C_mul, h3, Lop_pow_mul (Lop_up_one _), ← mul_assoc (C _) (C _),
          ← mul_assoc (C (al (ii + 1))) (C _), ← C_mul, ← C_mul]
        congr 2
        rw [hals]
        have h4 := (hd ii).ne'
        change -cc * be ii = -(cc / dd ii) * be ii * dd ii
        field_simp
      · rw [eval_sub, eval_add, eval_finsetSum, Finset.sum_eq_zero, eval_mul, eval_C, hal0,
          div_mul_cancel₀ _ hp1.ne']
        · ring
        · intro ii _
          simp

/-! ### Helper lemmas: the toroidal fields of the zonal polynomials -/

private def UU (nn : ℕ) (ss zz : ℝ) : ℝ :=
  ∑ mm ∈ Finset.range (nn + 1), uc nn mm * ss ^ mm * zz ^ (nn - 2 * mm)

private lemma continuous_UU {XX : Type*} [TopologicalSpace XX] {ff gg : XX → ℝ} (hf : Continuous ff)
    (hg : Continuous gg) (nn : ℕ) : Continuous fun xx => UU nn (ff xx) (gg xx) := by
  unfold UU; fun_prop

private lemma UU_homog (nn : ℕ) (cc ss zz : ℝ) : UU nn (cc ^ 2 * ss) (cc * zz) = cc ^ nn * UU nn ss zz := by
  unfold UU
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun mm _ => ?_
  rcases le_or_gt (2 * mm) nn with hh | hh
  · have h1 : cc ^ nn = (cc ^ 2) ^ mm * cc ^ (nn - 2 * mm) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [h1, mul_pow, mul_pow]; ring
  · rw [uc_eq_zero hh]; ring

private lemma UU_eval (nn : ℕ) (tt ss : ℝ) {zz : ℝ} (hz0 : zz ≠ 0) :
    UU nn (tt * ss) zz = zz ^ nn * (up tt nn).eval (ss / zz ^ 2) := by
  simp only [UU, up, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun mm _ => ?_
  rcases le_or_gt (2 * mm) nn with hh | hh
  · have h1 : zz ^ nn = (zz ^ 2) ^ mm * zz ^ (nn - 2 * mm) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [h1, mul_pow, div_pow]
    field_simp
  · rw [uc_eq_zero hh]; ring

private lemma UU_expand {tt : ℝ} (ht : 1 < tt) (nn : ℕ) :
    ∃ al : ℕ → ℝ, (∀ ii, 0 < (-1 : ℝ) ^ ii * al ii) ∧ ∀ ss zz : ℝ,
      UU nn (tt * ss) zz
        = ∑ ii ∈ Finset.range (nn / 2 + 1), al ii * ((ss + zz ^ 2) ^ ii * UU (nn - 2 * ii) ss zz) := by
  obtain ⟨al, ha, hE⟩ := up_expand ht nn
  refine ⟨al, ha, fun ss => ?_⟩
  have hc1 : Continuous fun zz : ℝ => UU nn (tt * ss) zz :=
    continuous_UU continuous_const continuous_id nn
  have hc2 : Continuous fun zz : ℝ =>
      ∑ ii ∈ Finset.range (nn / 2 + 1), al ii * ((ss + zz ^ 2) ^ ii * UU (nn - 2 * ii) ss zz) := by
    refine continuous_finsetSum _ fun ii _ => ?_
    have := continuous_UU (continuous_const (y := ss)) (continuous_id (X := ℝ)) (nn - 2 * ii)
    fun_prop
  refine congrFun (hc1.ext_on (dense_compl_singleton (0 : ℝ)) hc2 fun zz hzz => ?_)
  have hz0 : zz ≠ 0 := hzz
  change UU nn (tt * ss) zz = ∑ ii ∈ Finset.range (nn / 2 + 1), _
  rw [UU_eval nn tt ss hz0, hE, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ii hii => ?_
  have h2 : 2 * ii ≤ nn := by have := Finset.mem_range.1 hii; omega
  have h1 : zz ^ nn = (zz ^ 2) ^ ii * zz ^ (nn - 2 * ii) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have h3 : ss + zz ^ 2 = zz ^ 2 * (1 + ss / zz ^ 2) := by field_simp; ring
  have h4 := UU_eval (nn - 2 * ii) 1 ss hz0
  rw [one_mul] at h4
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X]
  rw [h4, h1, h3, mul_pow]
  ring

private lemma UU_zero (ss zz : ℝ) : UU 0 ss zz = 1 := by
  simp [UU, uc, Nat.descFactorial, Nat.factorial]

private lemma UU_two (ss zz : ℝ) : UU 2 ss zz = 6 * zz ^ 2 - 3 / 2 * ss := by
  simp [UU, uc, Finset.sum_range_succ, Nat.descFactorial, Nat.factorial]
  ring

private lemma UU_four (ss zz : ℝ) :
    UU 4 ss zz = 15 * zz ^ 4 - 45 / 2 * (ss * zz ^ 2) + 15 / 8 * ss ^ 2 := by
  simp [UU, uc, Finset.sum_range_succ, Nat.descFactorial, Nat.factorial]
  ring

private lemma toroidal_key (nn : ℕ) (ss zz : ℝ) :
    (∑ mm ∈ Finset.range (nn + 2), hz (nn + 1) mm * ((nn + 1 - 2 * mm : ℕ) : ℝ)
        * (ss ^ mm * zz ^ (nn + 1 - 2 * mm - 1)))
      - 2 * zz * (∑ mm ∈ Finset.range (nn + 2), hz (nn + 1) mm * (mm : ℝ)
        * (ss ^ (mm - 1) * zz ^ (nn + 1 - 2 * mm))) = UU nn ss zz := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (n := nn + 1),
    show nn + 1 - 2 * (nn + 1) = 0 by omega]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun mm _ => ?_
  have hk := uc_of_hz nn mm
  rcases lt_trichotomy (2 * mm) nn with hh | hh | hh
  · have e1 : nn + 1 - 2 * mm - 1 = nn - 2 * mm := by omega
    have e2 : zz ^ (nn - 2 * mm) = zz * zz ^ (nn + 1 - 2 * (mm + 1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [e1, e2, Nat.cast_sub (by omega), ← hk]
    push_cast; ring
  · have e1 : nn + 1 - 2 * mm - 1 = nn - 2 * mm := by omega
    have e3 : hz (nn + 1) (mm + 1) = 0 := hz_eq_zero (by omega)
    rw [e3, mul_zero, sub_zero] at hk
    rw [e1, e3, Nat.cast_sub (by omega), ← hk]
    push_cast; ring
  · have e3 : hz (nn + 1) (mm + 1) = 0 := hz_eq_zero (by omega)
    rw [e3, uc_eq_zero hh, show nn + 1 - 2 * mm = 0 by omega]
    push_cast; ring

private lemma toroidal_zonal (nn : ℕ) (xx : E3) :
    toroidal (zonalPoly (nn + 1)) xx
      = !₂[-(UU nn (xx 0 ^ 2 + xx 1 ^ 2) (xx 2) * xx 1), UU nn (xx 0 ^ 2 + xx 1 ^ 2) (xx 2) * xx 0, 0] := by
  have hk := toroidal_key nn (xx 0 ^ 2 + xx 1 ^ 2) (xx 2)
  set HH : ℝ := ∑ mm ∈ Finset.range (nn + 2), hz (nn + 1) mm * (mm : ℝ)
        * ((xx 0 ^ 2 + xx 1 ^ 2) ^ (mm - 1) * xx 2 ^ (nn + 1 - 2 * mm)) with hH
  have g0 : (∇ (realPoly (zonalPoly (nn + 1))) xx) 0 = 2 * xx 0 * HH := by
    rw [gradient_realPoly, zonalPoly_eq (nn + 1) (nn + 2) (by omega), hH, Finset.mul_sum]
    simp only [map_sum, MvPolynomial.pderiv_C_mul, pderiv_cylMon_zero]
    simp only [realPoly, cylMon, map_sum, map_mul, map_pow, map_add, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun mm _ => ?_
    ring
  have g1 : (∇ (realPoly (zonalPoly (nn + 1))) xx) 1 = 2 * xx 1 * HH := by
    rw [gradient_realPoly, zonalPoly_eq (nn + 1) (nn + 2) (by omega), hH, Finset.mul_sum]
    simp only [map_sum, MvPolynomial.pderiv_C_mul, pderiv_cylMon_one]
    simp only [realPoly, cylMon, map_sum, map_mul, map_pow, map_add, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun mm _ => ?_
    ring
  have g2 : (∇ (realPoly (zonalPoly (nn + 1))) xx) 2
      = UU nn (xx 0 ^ 2 + xx 1 ^ 2) (xx 2) + 2 * xx 2 * HH := by
    rw [gradient_realPoly, zonalPoly_eq (nn + 1) (nn + 2) (by omega), ← hk, sub_add_cancel]
    simp only [map_sum, MvPolynomial.pderiv_C_mul, pderiv_cylMon_two]
    simp only [realPoly, cylMon, map_sum, map_mul, map_pow, map_add, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun mm _ => ?_
    ring
  unfold toroidal cross
  rw [g0, g1, g2]
  congr 1
  funext ii
  fin_cases ii
  · simp; ring
  · simp; ring
  · simp; ring

private lemma inner_toroidal (nn kk : ℕ) (xx : E3) :
    ⟪toroidal (zonalPoly (nn + 1)) xx, toroidal (zonalPoly (kk + 1)) xx⟫
      = (xx 0 ^ 2 + xx 1 ^ 2) * UU nn (xx 0 ^ 2 + xx 1 ^ 2) (xx 2)
        * UU kk (xx 0 ^ 2 + xx 1 ^ 2) (xx 2) := by
  rw [toroidal_zonal, toroidal_zonal, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

/-! ### Helper lemmas: integrals over the ball -/

private lemma norm_sq_E3 (xx : E3) : ‖xx‖ ^ 2 = xx 0 ^ 2 + xx 1 ^ 2 + xx 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

private def ballFun (kk pp qq : ℕ) (xx : E3) : ℝ :=
  (xx 0 ^ 2 + xx 1 ^ 2 + xx 2 ^ 2) ^ kk * ((xx 0 ^ 2 + xx 1 ^ 2)
    * UU pp (xx 0 ^ 2 + xx 1 ^ 2) (xx 2) * UU qq (xx 0 ^ 2 + xx 1 ^ 2) (xx 2))

private lemma continuous_ballFun (kk pp qq : ℕ) : Continuous (ballFun kk pp qq) := by
  have hs : Continuous fun xx : E3 => xx 0 ^ 2 + xx 1 ^ 2 := by fun_prop
  have hz2 : Continuous fun xx : E3 => xx 2 := by fun_prop
  have h1 := continuous_UU hs hz2 pp
  have h2 := continuous_UU hs hz2 qq
  unfold ballFun
  fun_prop

private lemma integrableOn_ball {ff : E3 → ℝ} (hf : Continuous ff) :
    IntegrableOn ff (Metric.ball (0 : E3) 1) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) 1)).mono_set
    Metric.ball_subset_closedBall

private lemma ball_eq_shell : Metric.ball (0 : E3) 1 = shell 0 1 := by
  ext xx; simp [shell]

private lemma integral_ballFun_ne {pp qq : ℕ} (hpq : pp ≠ qq) (kk : ℕ) :
    ∫ xx in Metric.ball (0 : E3) 1, ballFun kk pp qq xx = 0 := by
  have hint := integrableOn_ball (continuous_ballFun kk pp qq)
  rw [ball_eq_shell] at hint ⊢
  rw [integral_shell le_rfl one_pos hint]
  have h1 : ∀ rr : ℝ, ∫ ww : S2, ballFun kk pp qq (rr • (ww : E3)) ∂sphereMeasure = 0 := by
    intro rr
    have h2 : ∀ ww : S2, ballFun kk pp qq (rr • (ww : E3)) = rr ^ (2 * kk + 2 + pp + qq) *
        ⟪cross (∇ (realPoly (zonalPoly (pp + 1))) (ww : E3)) ww,
          cross (∇ (realPoly (zonalPoly (qq + 1))) (ww : E3)) ww⟫ := by
      intro ww
      have h3 := inner_toroidal pp qq (ww : E3)
      unfold toroidal at h3
      rw [h3]
      have h4 : (ww : E3) 0 ^ 2 + (ww : E3) 1 ^ 2 + (ww : E3) 2 ^ 2 = 1 := by
        rw [← norm_sq_E3, norm_eq_of_mem_sphere ww, one_pow]
      have h5 : ∀ ii, (rr • (ww : E3)) ii = rr * (ww : E3) ii := fun _ => rfl
      have h6 : (rr * (ww : E3) 0) ^ 2 + (rr * (ww : E3) 1) ^ 2
          = rr ^ 2 * ((ww : E3) 0 ^ 2 + (ww : E3) 1 ^ 2) := by ring
      have h7 : rr ^ 2 * ((ww : E3) 0 ^ 2 + (ww : E3) 1 ^ 2) + (rr * (ww : E3) 2) ^ 2 = rr ^ 2 := by
        linear_combination rr ^ 2 * h4
      simp only [ballFun, h5]
      rw [h6, h7, UU_homog, UU_homog]
      ring
    simp only [h2]
    rw [integral_const_mul, integral_sphere_toroidal_of_ne (by omega) (zonalPoly_isHomogeneous _)
      (zonalPoly_isHomogeneous _) (polyLaplacian_zonalPoly _) (polyLaplacian_zonalPoly _), mul_zero]
  simp only [h1, mul_zero, intervalIntegral.integral_zero]

private lemma integral_ballFun_pos (kk pp : ℕ) :
    0 < ∫ xx in Metric.ball (0 : E3) 1, ballFun kk pp pp xx := by
  have hcont := continuous_ballFun kk pp pp
  have hnn : ∀ xx, 0 ≤ ballFun kk pp pp xx := by
    intro xx
    unfold ballFun
    rw [mul_assoc (xx 0 ^ 2 + xx 1 ^ 2)]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_self_nonneg _))
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hnn) (integrableOn_ball hcont)]
  refine (hcont.isOpen_support.inter Metric.isOpen_ball).measure_pos volume ?_
  have h0 : 0 < UU pp ((0 : ℝ) ^ 2) (1 / 2) := by
    unfold UU
    rw [Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp only [pow_zero, mul_one, zero_add]
      exact mul_pos (uc_zero_pos pp) (by positivity)
    · intro mm _
      simp
  have h1 : Continuous fun ee : ℝ => UU pp (ee ^ 2) (1 / 2) :=
    continuous_UU (by fun_prop) continuous_const pp
  have h2 : ∀ᶠ ee : ℝ in 𝓝[>] 0, 0 < UU pp (ee ^ 2) (1 / 2) :=
    (h1.tendsto 0).eventually_const_lt h0 |>.filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ ee : ℝ in 𝓝[>] 0, ee ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨ee, he1, he2, he3⟩ := (h2.and h3).exists
  let yy : E3 := !₂[ee, 0, 1 / 2]
  have y0 : yy 0 = ee := rfl
  have y1 : yy 1 = 0 := rfl
  have y2 : yy 2 = 1 / 2 := rfl
  refine ⟨yy, ?_, ?_⟩
  · rw [Function.mem_support]
    simp only [ballFun, y0, y1, y2]
    have h4 : ee ^ 2 + (0 : ℝ) ^ 2 = ee ^ 2 := by ring
    rw [h4]
    positivity
  · rw [Metric.mem_ball, dist_zero_right]
    have h5 := norm_sq_E3 yy
    rw [y0, y1, y2] at h5
    nlinarith [norm_nonneg yy]

private lemma basisVec_apply (ii jj : Fin 3) : basisVec ii jj = if jj = ii then 1 else 0 := by
  by_cases h : jj = ii
  · subst h; simp [basisVec]
  · simp [basisVec, h]

private def stretch (ae cp : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun xx := WithLp.toLp 2 (fun ii => ![ae, ae, cp] ii * xx ii)
  map_add' xx yy := by ext ii; simp [mul_add]
  map_smul' cc xx := by ext ii; simp [mul_left_comm]

private lemma stretch_apply (ae cp : ℝ) (xx : E3) (ii : Fin 3) :
    stretch ae cp xx ii = ![ae, ae, cp] ii * xx ii := rfl

private lemma det_stretch (ae cp : ℝ) : LinearMap.det (stretch ae cp) = ae * ae * cp := by
  have h1 : LinearMap.det (stretch ae cp)
      = (Matrix.of fun ii jj : Fin 3 => stretch ae cp (basisVec jj) ii).det := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    congr 1
  rw [h1, Matrix.det_fin_three]
  simp [stretch_apply, basisVec_apply]

private lemma stretch_image_ball {ae cp : ℝ} (ha : 0 < ae) (hc : 0 < cp) :
    stretch ae cp '' Metric.ball (0 : E3) 1 = ellipsoid ![ae, ae, cp] := by
  have haa : ∀ ii, 0 < ![ae, ae, cp] ii := fun ii => by fin_cases ii <;> assumption
  have hE : ∀ xx : E3, xx ∈ ellipsoid ![ae, ae, cp]
      ↔ (xx 0 / ae) ^ 2 + (xx 1 / ae) ^ 2 + (xx 2 / cp) ^ 2 < 1 := by
    intro xx
    simp [ellipsoid, Fin.sum_univ_three, div_pow]
  ext xx
  rw [hE]
  constructor
  · rintro ⟨yy, hy, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    have h1 := norm_sq_E3 yy
    have e0 : stretch ae cp yy 0 / ae = yy 0 := mul_div_cancel_left₀ _ ha.ne'
    have e1 : stretch ae cp yy 1 / ae = yy 1 := mul_div_cancel_left₀ _ ha.ne'
    have e2 : stretch ae cp yy 2 / cp = yy 2 := mul_div_cancel_left₀ _ hc.ne'
    rw [e0, e1, e2, ← h1]
    nlinarith [norm_nonneg yy]
  · intro hx
    refine ⟨WithLp.toLp 2 (fun ii => xx ii / ![ae, ae, cp] ii), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have h1 := norm_sq_E3 (WithLp.toLp 2 (fun ii => xx ii / ![ae, ae, cp] ii))
      have h2 : ‖(WithLp.toLp 2 (fun ii => xx ii / ![ae, ae, cp] ii) : E3)‖ ^ 2 < 1 := by
        rw [h1]; exact hx
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun ii => xx ii / ![ae, ae, cp] ii) : E3)]
    · ext ii
      exact mul_div_cancel₀ _ (haa ii).ne'

private lemma integral_spheroid_eq {ae cp : ℝ} (ha : 0 < ae) (hc : 0 < cp) (gg : E3 → ℝ) :
    ∫ xx in ellipsoid ![ae, ae, cp], gg xx
      = ae * ae * cp * ∫ yy in Metric.ball (0 : E3) 1, gg (stretch ae cp yy) := by
  have haa : ∀ ii, 0 < ![ae, ae, cp] ii := fun ii => by fin_cases ii <;> assumption
  let LL : E3 →L[ℝ] E3 := (stretch ae cp).toContinuousLinearMap
  have hL : ∀ yy, LL yy = stretch ae cp yy := fun yy =>
    congrFun (LinearMap.coe_toContinuousLinearMap' (stretch ae cp)) yy
  have hdet : LL.det = ae * ae * cp := by
    rw [← det_stretch ae cp]
    exact congrArg LinearMap.det (LinearMap.ext hL)
  have hinj : Function.Injective LL := by
    intro xx yy hxy
    rw [hL, hL] at hxy
    ext ii
    have hi : ![ae, ae, cp] ii * xx ii = ![ae, ae, cp] ii * yy ii :=
      congrArg (fun zz : E3 => zz ii) hxy
    exact mul_left_cancel₀ (haa ii).ne' hi
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure E3)
    (measurableSet_ball (x := (0 : E3)) (ε := 1))
    (fun xx _ => LL.hasFDerivAt.hasFDerivWithinAt) hinj.injOn gg
  have h2 : LL '' Metric.ball (0 : E3) 1 = ellipsoid ![ae, ae, cp] := by
    rw [← stretch_image_ball ha hc]
    exact image_congr fun yy _ => hL yy
  rw [h2, hdet, abs_of_pos (by positivity)] at h1
  rw [h1]
  simp only [smul_eq_mul, hL]
  exact integral_const_mul _ _

private lemma spheroid_moment {ae cp : ℝ} (ha : 0 < ae) (hc : 0 < cp) (jj kk : ℕ) {qq : ℝ}
    (hq : Real.Gamma (jj + 1) * Real.Gamma (kk + 1 / 2) / Real.Gamma (jj + kk + 5 / 2) = qq) :
    ∫ xx in ellipsoid ![ae, ae, cp], (xx 0 ^ 2 + xx 1 ^ 2) ^ jj * xx 2 ^ (2 * kk)
      = Real.pi * ae ^ (2 * jj + 2) * cp ^ (2 * kk + 1) * qq := by
  rw [integral_spheroid_moments ha hc, hq]

private lemma spheroid_integrable {ae cp : ℝ} (ha : 0 < ae) (hc : 0 < cp) (jj kk : ℕ) :
    IntegrableOn (fun xx : E3 => (xx 0 ^ 2 + xx 1 ^ 2) ^ jj * xx 2 ^ (2 * kk))
      (ellipsoid ![ae, ae, cp]) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_spheroid_moments ha hc]
  have h1 : 0 < Real.Gamma ((jj : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma ((kk : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < Real.Gamma ((jj : ℝ) + kk + 5 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h4 := Real.pi_pos
  positivity

private lemma gamma_three_half : Real.Gamma (3 / 2) = 1 / 2 * Real.Gamma (1 / 2) := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_five_half : Real.Gamma (5 / 2) = 3 / 4 * Real.Gamma (1 / 2) := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_three_half]
  ring

private lemma gamma_nine_half : Real.Gamma (9 / 2) = 105 / 16 * Real.Gamma (1 / 2) := by
  rw [show (9 / 2 : ℝ) = 5 / 2 + 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_add_one (by norm_num), gamma_five_half]
  ring

private lemma gamma_eleven_half : Real.Gamma (11 / 2) = 945 / 32 * Real.Gamma (1 / 2) := by
  rw [show (11 / 2 : ℝ) = 9 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_nine_half]
  ring

private lemma gamma_half_ne : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'

/-- The explicit coupling of the degrees 1 and 3. -/
theorem oblate_coupling_one_three {ae cp : ℝ} (ha : 0 < ae) (hc : 0 < cp) :
    ∫ xx in ellipsoid ![ae, ae, cp], ⟪toroidal (zonalPoly 1) xx, toroidal (zonalPoly 3) xx⟫
      = -(16 * Real.pi / 35) * ae ^ 4 * cp * (ae ^ 2 - cp ^ 2) := by
  have h1 := spheroid_moment ha hc 1 1 (qq := 8 / 105) (by
    have hg := gamma_half_ne
    rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, show ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 by norm_num,
      show ((1 : ℕ) : ℝ) + (1 : ℕ) + 5 / 2 = 9 / 2 by norm_num, Real.Gamma_two, gamma_three_half,
      gamma_nine_half]
    field_simp
    norm_num)
  have h2 := spheroid_moment ha hc 2 0 (qq := 32 / 105) (by
    have hg := gamma_half_ne
    rw [Real.Gamma_nat_eq_factorial, show ((0 : ℕ) : ℝ) + 1 / 2 = 1 / 2 by norm_num,
      show ((2 : ℕ) : ℝ) + (0 : ℕ) + 5 / 2 = 9 / 2 by norm_num, gamma_nine_half, Nat.factorial_two]
    field_simp
    norm_num)
  have hfun : ∀ xx : E3, ⟪toroidal (zonalPoly 1) xx, toroidal (zonalPoly 3) xx⟫
      = 6 * ((xx 0 ^ 2 + xx 1 ^ 2) ^ 1 * xx 2 ^ (2 * 1))
        - 3 / 2 * ((xx 0 ^ 2 + xx 1 ^ 2) ^ 2 * xx 2 ^ (2 * 0)) := by
    intro xx
    rw [inner_toroidal 0 2 xx, UU_zero, UU_two]
    ring
  simp only [hfun]
  rw [integral_sub ((spheroid_integrable ha hc 1 1).const_mul 6)
    ((spheroid_integrable ha hc 2 0).const_mul (3 / 2)), integral_const_mul, integral_const_mul, h1, h2]
  ring

/-- The explicit coupling of the degrees 1 and 5. -/
theorem oblate_coupling_one_five {ae cp : ℝ} (ha : 0 < ae) (hc : 0 < cp) :
    ∫ xx in ellipsoid ![ae, ae, cp], ⟪toroidal (zonalPoly 1) xx, toroidal (zonalPoly 5) xx⟫
      = 8 * Real.pi / 21 * ae ^ 4 * cp * (ae ^ 2 - cp ^ 2) ^ 2 := by
  have h1 := spheroid_moment ha hc 1 2 (qq := 8 / 315) (by
    have hg := gamma_half_ne
    rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, show ((2 : ℕ) : ℝ) + 1 / 2 = 5 / 2 by norm_num,
      show ((1 : ℕ) : ℝ) + (2 : ℕ) + 5 / 2 = 11 / 2 by norm_num, Real.Gamma_two, gamma_five_half,
      gamma_eleven_half]
    field_simp
    norm_num)
  have h2 := spheroid_moment ha hc 2 1 (qq := 32 / 945) (by
    have hg := gamma_half_ne
    rw [Real.Gamma_nat_eq_factorial, show ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 by norm_num,
      show ((2 : ℕ) : ℝ) + (1 : ℕ) + 5 / 2 = 11 / 2 by norm_num, gamma_three_half, gamma_eleven_half,
      Nat.factorial_two]
    field_simp
    norm_num)
  have h3 := spheroid_moment ha hc 3 0 (qq := 64 / 315) (by
    have hg := gamma_half_ne
    rw [Real.Gamma_nat_eq_factorial, show ((0 : ℕ) : ℝ) + 1 / 2 = 1 / 2 by norm_num,
      show ((3 : ℕ) : ℝ) + (0 : ℕ) + 5 / 2 = 11 / 2 by norm_num, gamma_eleven_half,
      show Nat.factorial 3 = 6 from rfl]
    field_simp
    norm_num)
  have hfun : ∀ xx : E3, ⟪toroidal (zonalPoly 1) xx, toroidal (zonalPoly 5) xx⟫
      = (15 * ((xx 0 ^ 2 + xx 1 ^ 2) ^ 1 * xx 2 ^ (2 * 2))
        - 45 / 2 * ((xx 0 ^ 2 + xx 1 ^ 2) ^ 2 * xx 2 ^ (2 * 1)))
        + 15 / 8 * ((xx 0 ^ 2 + xx 1 ^ 2) ^ 3 * xx 2 ^ (2 * 0)) := by
    intro xx
    rw [inner_toroidal 0 4 xx, UU_zero, UU_four]
    ring
  have i1 := (spheroid_integrable ha hc 1 2).const_mul 15
  have i2 := (spheroid_integrable ha hc 2 1).const_mul (45 / 2)
  have i3 := (spheroid_integrable ha hc 3 0).const_mul (15 / 8)
  have i12 : Integrable (fun xx : E3 => 15 * ((xx 0 ^ 2 + xx 1 ^ 2) ^ 1 * xx 2 ^ (2 * 2))
      - 45 / 2 * ((xx 0 ^ 2 + xx 1 ^ 2) ^ 2 * xx 2 ^ (2 * 1)))
      (volume.restrict (ellipsoid ![ae, ae, cp])) := i1.sub i2
  simp only [hfun]
  rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, h1, h2, h3]
  ring

/-- **Theorem 2(c), alternating signs.** On an oblate spheroid `a_e > c_p > 0` all zonal pairs of equal
parity are coupled, with strict sign `(-1)^{(ℓ'-ℓ)/2}`. -/
theorem oblate_coupling_sign {ae cp : ℝ} (hc : 0 < cp) (hac : cp < ae) {ll kk : ℕ} (hl : 1 ≤ ll)
    (hk : 1 ≤ kk) :
    0 < (-1 : ℝ) ^ kk * ∫ xx in ellipsoid ![ae, ae, cp],
      ⟪toroidal (zonalPoly ll) xx, toroidal (zonalPoly (ll + 2 * kk)) xx⟫ := by
  have ha : 0 < ae := hc.trans hac
  obtain ⟨nn, rfl⟩ : ∃ nn, ll = nn + 1 := ⟨ll - 1, by omega⟩
  have hidx : nn + 1 + 2 * kk = (nn + 2 * kk) + 1 := by ring
  rw [hidx, integral_spheroid_eq ha hc]
  set tt : ℝ := (ae / cp) ^ 2 with htt
  have ht : 1 < tt := by
    have h1 : 1 < ae / cp := (one_lt_div hc).2 hac
    exact one_lt_pow₀ h1 two_ne_zero
  obtain ⟨al, hal, hA⟩ := UU_expand ht nn
  obtain ⟨be, hbe, hB⟩ := UU_expand ht (nn + 2 * kk)
  have hpt : ∀ yy : E3, ⟪toroidal (zonalPoly (nn + 1)) (stretch ae cp yy),
        toroidal (zonalPoly (nn + 2 * kk + 1)) (stretch ae cp yy)⟫
      = ae ^ 2 * cp ^ nn * cp ^ (nn + 2 * kk) * ∑ ii ∈ Finset.range (nn / 2 + 1),
          ∑ jj ∈ Finset.range ((nn + 2 * kk) / 2 + 1),
            al ii * be jj * ballFun (ii + jj) (nn - 2 * ii) (nn + 2 * kk - 2 * jj) yy := by
    intro yy
    have e0 : stretch ae cp yy 0 = ae * yy 0 := rfl
    have e1 : stretch ae cp yy 1 = ae * yy 1 := rfl
    have e2 : stretch ae cp yy 2 = cp * yy 2 := rfl
    have e3 : (ae * yy 0) ^ 2 + (ae * yy 1) ^ 2 = cp ^ 2 * (tt * (yy 0 ^ 2 + yy 1 ^ 2)) := by
      rw [htt]; field_simp
    have e4 : cp ^ 2 * (tt * (yy 0 ^ 2 + yy 1 ^ 2)) = ae ^ 2 * (yy 0 ^ 2 + yy 1 ^ 2) := by
      rw [htt]; field_simp
    rw [inner_toroidal, e0, e1, e2, e3, UU_homog, UU_homog, hA, hB, e4]
    have e5 : (∑ ii ∈ Finset.range (nn / 2 + 1), ∑ jj ∈ Finset.range ((nn + 2 * kk) / 2 + 1),
            al ii * be jj * ballFun (ii + jj) (nn - 2 * ii) (nn + 2 * kk - 2 * jj) yy)
        = (yy 0 ^ 2 + yy 1 ^ 2) * ((∑ ii ∈ Finset.range (nn / 2 + 1),
            al ii * ((yy 0 ^ 2 + yy 1 ^ 2 + yy 2 ^ 2) ^ ii
              * UU (nn - 2 * ii) (yy 0 ^ 2 + yy 1 ^ 2) (yy 2)))
          * ∑ jj ∈ Finset.range ((nn + 2 * kk) / 2 + 1),
            be jj * ((yy 0 ^ 2 + yy 1 ^ 2 + yy 2 ^ 2) ^ jj
              * UU (nn + 2 * kk - 2 * jj) (yy 0 ^ 2 + yy 1 ^ 2) (yy 2))) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ii _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun jj _ => ?_
      unfold ballFun
      rw [pow_add]
      ring
    rw [e5]
    ring
  have hi : ∀ ii jj : ℕ, Integrable (fun yy : E3 => al ii * be jj
      * ballFun (ii + jj) (nn - 2 * ii) (nn + 2 * kk - 2 * jj) yy)
      (volume.restrict (Metric.ball (0 : E3) 1)) := fun ii jj =>
    (integrableOn_ball (continuous_ballFun _ _ _)).const_mul _
  simp only [hpt]
  rw [integral_const_mul, integral_finsetSum _ fun ii _ => integrable_finsetSum _ fun jj _ => hi ii jj]
  have hdiag : ∀ ii ∈ Finset.range (nn / 2 + 1),
      ∫ yy in Metric.ball (0 : E3) 1, (∑ jj ∈ Finset.range ((nn + 2 * kk) / 2 + 1),
        al ii * be jj * ballFun (ii + jj) (nn - 2 * ii) (nn + 2 * kk - 2 * jj) yy)
      = al ii * be (ii + kk) * ∫ yy in Metric.ball (0 : E3) 1,
          ballFun (ii + (ii + kk)) (nn - 2 * ii) (nn - 2 * ii) yy := by
    intro ii hii
    have h2 : 2 * ii ≤ nn := by have := Finset.mem_range.1 hii; omega
    rw [integral_finsetSum _ fun jj _ => hi ii jj, Finset.sum_eq_single (ii + kk)]
    · rw [integral_const_mul, show nn + 2 * kk - 2 * (ii + kk) = nn - 2 * ii by omega]
    · intro jj hjj hne
      have h3 := Finset.mem_range.1 hjj
      rw [integral_const_mul, integral_ballFun_ne (by omega), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.2 (by omega)) hnot
  rw [Finset.sum_congr rfl hdiag]
  have hpos : 0 < ∑ ii ∈ Finset.range (nn / 2 + 1), (-1 : ℝ) ^ kk * (al ii * be (ii + kk)
      * ∫ yy in Metric.ball (0 : E3) 1, ballFun (ii + (ii + kk)) (nn - 2 * ii) (nn - 2 * ii) yy) := by
    refine Finset.sum_pos (fun ii _ => ?_) ⟨0, by simp⟩
    have h4 := mul_pos (mul_pos (hal ii) (hbe (ii + kk)))
      (integral_ballFun_pos (ii + (ii + kk)) (nn - 2 * ii))
    have h5 : (-1 : ℝ) ^ ii * (-1) ^ (ii + kk) = (-1) ^ kk := by
      rw [pow_add, ← mul_assoc, ← mul_pow]; simp
    rw [← h5]
    linarith
  rw [← Finset.mul_sum] at hpos
  have h6 : 0 < ae * ae * cp * (ae ^ 2 * cp ^ nn * cp ^ (nn + 2 * kk)) := by positivity
  have h7 := mul_pos h6 hpos
  linarith

end DynamoLaws
