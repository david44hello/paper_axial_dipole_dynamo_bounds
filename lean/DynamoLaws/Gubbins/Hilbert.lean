-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Weighted projections and Gram matrices in a Hilbert space

The finite-dimensional duality behind Theorem 2(b), for a bounded symmetric coercive operator
`S` (multiplication by the conductivity) and a closed subspace `V` (the gradients).
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open Matrix
open scoped RealInnerProductSpace

variable {HH : Type*} [NormedAddCommGroup HH] [InnerProductSpace ℝ HH]
  {ι : Type*} [Fintype ι]

/-- Existence and uniqueness of the weighted projection onto a closed subspace (Lax–Milgram). -/
theorem exists_weighted_proj [CompleteSpace HH] (SS : HH →L[ℝ] HH) {cc : ℝ} (hc : 0 < cc)
    (hcoer : ∀ uu, cc * ‖uu‖ ^ 2 ≤ ⟪SS uu, uu⟫) (VV : Submodule ℝ HH) (hV : IsClosed (VV : Set HH))
    (ww : HH) : ∃! gg : HH, gg ∈ VV ∧ ∀ vv ∈ VV, ⟪SS (ww - gg), vv⟫ = 0 := by
  have : CompleteSpace VV := hV.completeSpace_coe
  set BB : VV →L[ℝ] VV →L[ℝ] ℝ :=
    ((innerSL ℝ).comp (SS.comp VV.subtypeL)).flip.comp VV.subtypeL |>.flip with hB
  have hBv : ∀ uu vv : VV, BB uu vv = ⟪SS uu, vv⟫ := fun uu vv => rfl
  have hco : IsCoercive BB := ⟨cc, hc, fun uu => by
    rw [hBv]; have := hcoer uu; rw [sq, ← mul_assoc] at this; exact this⟩
  set LL : VV →L[ℝ] ℝ := (innerSL ℝ (SS ww)).comp VV.subtypeL with hL
  obtain ⟨rr, hr⟩ : ∃ rr : VV, ∀ vv, ⟪rr, vv⟫ = LL vv :=
    ⟨(InnerProductSpace.toDual ℝ VV).symm LL, fun vv =>
      InnerProductSpace.toDual_symm_apply⟩
  set gg := hco.continuousLinearEquivOfBilin.symm rr with hg
  have hgv : ∀ vv : VV, ⟪SS gg, vv⟫ = ⟪SS ww, vv⟫ := by
    intro vv
    have h1 := hco.continuousLinearEquivOfBilin_apply gg vv
    rw [hg, ContinuousLinearEquiv.apply_symm_apply, hr] at h1
    exact h1.symm
  refine ⟨gg, ⟨gg.2, fun vv hv => ?_⟩, ?_⟩
  · rw [map_sub, inner_sub_left, hgv ⟨vv, hv⟩, sub_self]
  · rintro g2 ⟨h2, h3⟩
    have h4 : ⟪SS (g2 - gg), g2 - gg⟫ = 0 := by
      have hm : g2 - gg ∈ VV := VV.sub_mem h2 gg.2
      have e1 := h3 _ hm
      have e2 := hgv ⟨_, hm⟩
      rw [map_sub, inner_sub_left] at e1 ⊢
      linarith
    have h5 := hcoer (g2 - gg)
    rw [h4] at h5
    have h6 : ‖g2 - gg‖ ^ 2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_pos hc hcon]
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h6 (sq_nonneg _))))

/-- The Gram matrix `κ_α⁻¹ κ_β⁻¹ ⟪S z_α, z_β⟫`. -/
def gramOf (SS : HH →L[ℝ] HH) (kk : ι → ℝ) (zz : ι → HH) : Matrix ι ι ℝ :=
  fun al be => (kk al)⁻¹ * (kk be)⁻¹ * ⟪SS (zz al), zz be⟫

/-- The combination `∑ x_α κ_α⁻¹ z_α`. -/
def combo (kk : ι → ℝ) (zz : ι → HH) (xx : ι → ℝ) : HH := ∑ al, (xx al * (kk al)⁻¹) • zz al

theorem inner_combo_left (kk : ι → ℝ) (zz : ι → HH) (xx : ι → ℝ) (vv : HH) :
    ⟪combo kk zz xx, vv⟫ = ∑ al, xx al * ((kk al)⁻¹ * ⟪zz al, vv⟫) := by
  simp only [combo, sum_inner, real_inner_smul_left, mul_assoc]

theorem inner_combo_right (kk : ι → ℝ) (zz : ι → HH) (xx : ι → ℝ) (vv : HH) :
    ⟪vv, combo kk zz xx⟫ = ∑ al, xx al * ((kk al)⁻¹ * ⟪vv, zz al⟫) := by
  simp only [combo, inner_sum, real_inner_smul_right, mul_assoc]

variable {SS : HH →L[ℝ] HH} (hsym : ∀ uu vv, ⟪SS uu, vv⟫ = ⟪uu, SS vv⟫)

include hsym in
theorem gramOf_mulVec (kk : ι → ℝ) (zz : ι → HH) (xx : ι → ℝ) (al : ι) :
    (gramOf SS kk zz *ᵥ xx) al = (kk al)⁻¹ * ⟪zz al, SS (combo kk zz xx)⟫ := by
  rw [← hsym, inner_combo_right, Finset.mul_sum]
  simp only [mulVec, dotProduct, gramOf]
  exact Finset.sum_congr rfl fun be _ => by ring

include hsym in
theorem gramOf_form (kk : ι → ℝ) (zz : ι → HH) (xx : ι → ℝ) :
    xx ⬝ᵥ (gramOf SS kk zz *ᵥ xx) = ⟪SS (combo kk zz xx), combo kk zz xx⟫ := by
  rw [hsym, inner_combo_left]
  simp only [dotProduct, gramOf_mulVec hsym]

omit [Fintype ι] in
include hsym in
theorem gramOf_isHermitian (kk : ι → ℝ) (zz : ι → HH) : (gramOf SS kk zz).IsHermitian := by
  ext al be
  simp only [conjTranspose_apply, gramOf, star_trivial]
  rw [hsym, real_inner_comm]; ring

/-- Weighted Cauchy–Schwarz inequality. -/
theorem weighted_cauchy_schwarz (hsym : ∀ uu vv, ⟪SS uu, vv⟫ = ⟪uu, SS vv⟫)
    (hnn : ∀ uu, 0 ≤ ⟪SS uu, uu⟫) (uu vv : HH) :
    ⟪SS uu, vv⟫ ^ 2 ≤ ⟪SS uu, uu⟫ * ⟪SS vv, vv⟫ := by
  have key : ∀ tt : ℝ, 0 ≤ ⟪SS vv, vv⟫ * (tt * tt) + (2 * ⟪SS uu, vv⟫) * tt + ⟪SS uu, uu⟫ := by
    intro tt
    have h1 := hnn (uu + tt • vv)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right] at h1
    have h2 : ⟪SS vv, uu⟫ = ⟪SS uu, vv⟫ := by rw [hsym, real_inner_comm]
    rw [h2] at h1
    linarith
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

end DynamoLaws
