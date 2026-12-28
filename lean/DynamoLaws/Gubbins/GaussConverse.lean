-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Gubbins.Constraint
public import DynamoLaws.Gubbins.Radial
public import DynamoLaws.Gubbins.SphereIntegral
public import DynamoLaws.Induction.WeakGradient
public import DynamoLaws.Basic

/-!
# The multipole constraint is sufficient
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal

/-! ### Coordinates -/

private lemma inner_coord (aa bb : E3) : ⟪aa, bb⟫ = aa 0 * bb 0 + aa 1 * bb 1 + aa 2 * bb 2 := by
  simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three]
  ring

private lemma clm_coord (LL : E3 →L[ℝ] ℝ) (vv : E3) :
    LL vv = vv 0 * LL (basisVec 0) + vv 1 * LL (basisVec 1) + vv 2 * LL (basisVec 2) := by
  have h1 : vv = vv 0 • basisVec 0 + vv 1 • basisVec 1 + vv 2 • basisVec 2 := by
    ext ii
    fin_cases ii <;> simp [basisVec]
  conv_lhs => rw [h1]
  simp only [map_add, map_smul, smul_eq_mul]

/-- The bilinear form `(a, b) ↦ ⟪a, b⟫` as a continuous bilinear map. -/
private def innerB : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

private lemma innerB_apply (aa bb : E3) : innerB aa bb = ⟪aa, bb⟫ := rfl

/-! ### A mollified field is curl free -/

open scoped Convolution in
/-- The mollified field. -/
private def moll (ph : ContDiffBump (0 : E3)) (BB : E3 → E3) : E3 → E3 :=
  ph.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] BB

open scoped Convolution in
/-- The derivative of the mollified field. -/
private def dmoll (ph : ContDiffBump (0 : E3)) (BB : E3 → E3) : E3 → E3 →L[ℝ] E3 :=
  fderiv ℝ (ph.normed volume)
    ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E3 →L[ℝ] E3).precompL E3, volume] BB

private lemma hasFDerivAt_moll (ph : ContDiffBump (0 : E3)) {BB : E3 → E3} (hB : Continuous BB)
    (xx : E3) : HasFDerivAt (moll ph BB) (dmoll ph BB xx) xx :=
  ph.hasCompactSupport_normed.hasFDerivAt_convolution_left _ ph.contDiff_normed
    hB.locallyIntegrable xx

private lemma dmoll_apply (ph : ContDiffBump (0 : E3)) {BB : E3 → E3} (hB : Continuous BB)
    (xx uu vv : E3) :
    ⟪dmoll ph BB xx uu, vv⟫
      = ∫ tt, fderiv ℝ (ph.normed volume) (xx - tt) uu * ⟪BB tt, vv⟫ := by
  have hc : Continuous (fderiv ℝ (ph.normed volume)) :=
    (ph.contDiff_normed (n := 1)).continuous_fderiv one_ne_zero
  have h1 := (ph.hasCompactSupport_normed.fderiv (𝕜 := ℝ)).convolutionExists_left_of_continuous_right
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E3 →L[ℝ] E3).precompL E3)
    (hc.locallyIntegrable (μ := volume)) hB xx
  have h2 := h1.integrable_swap
  have hcomp : CompleteSpace (E3 →L[ℝ] E3) := FiniteDimensional.completeSpace ℝ (E3 →L[ℝ] E3)
  let TT : (E3 →L[ℝ] E3) →L[ℝ] ℝ := (innerB vv).comp (ContinuousLinearMap.apply ℝ E3 uu)
  have h3 : ∀ LL : E3 →L[ℝ] E3, TT LL = ⟪LL uu, vv⟫ := fun LL => by
    change ⟪vv, LL uu⟫ = _
    exact real_inner_comm _ _
  rw [← h3, dmoll, convolution_eq_swap, ← TT.integral_comp_comm h2]
  refine integral_congr_ae (ae_of_all _ fun tt => ?_)
  simp only [h3]
  simp [real_inner_smul_left]

/-- The curl of a scalar function times a constant cross product, tested with a vector. -/
private lemma inner_curl_smul {ps : E3 → ℝ} {xx : E3} (hd : DifferentiableAt ℝ ps xx)
    (aa bb cc : E3) :
    ⟪cc, curl (fun yy => ps yy • cross aa bb) xx⟫
      = fderiv ℝ ps xx bb * ⟪cc, aa⟫ - fderiv ℝ ps xx aa * ⟪cc, bb⟫ := by
  have h1 : fderiv ℝ (fun yy => ps yy • cross aa bb) xx
      = (fderiv ℝ ps xx).smulRight (cross aa bb) := by
    exact (hd.hasFDerivAt.smul_const (cross aa bb)).fderiv
  rw [clm_coord (fderiv ℝ ps xx) bb, clm_coord (fderiv ℝ ps xx) aa, inner_coord, inner_coord,
    inner_coord]
  simp only [curl, h1, ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [cross, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma fderiv_shift {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff) (xx tt vv : E3) :
    fderiv ℝ (fun yy => ff (xx - yy)) tt vv = -fderiv ℝ ff (xx - tt) vv := by
  have h1 := ((hf.differentiable one_ne_zero (xx - tt)).hasFDerivAt).comp tt
    ((hasFDerivAt_id (𝕜 := ℝ) tt).const_sub xx)
  have h2 : fderiv ℝ (fun yy => ff (xx - yy)) tt = _ := h1.fderiv
  rw [h2]
  simp

private lemma hasCompactSupport_shift {ff : E3 → ℝ} (hf : HasCompactSupport ff) (xx : E3) :
    HasCompactSupport fun tt => ff (xx - tt) :=
  hf.comp_homeomorph (Homeomorph.subLeft xx)

private lemma integrable_shift {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff) (hs : HasCompactSupport ff)
    {BB : E3 → E3} (hB : Continuous BB) (xx aa bb : E3) :
    Integrable fun tt => fderiv ℝ ff (xx - tt) aa * ⟪BB tt, bb⟫ := by
  have hc : Continuous fun yy => fderiv ℝ ff yy aa :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (hc.comp (continuous_const.sub continuous_id)).mul (hB.inner continuous_const)
  · exact (hasCompactSupport_shift (hs.fderiv_apply (𝕜 := ℝ) aa) xx).mul_right

private lemma integral_shift_symm {BB : E3 → E3} (hB : Continuous BB) {R0 dd : ℝ}
    (hcurl : ∀ Ph : E3 → E3, ContDiff ℝ 1 Ph → HasCompactSupport Ph →
      (∀ xx, ‖xx‖ ≤ R0 → Ph xx = 0) → ∫ xx, ⟪BB xx, curl Ph xx⟫ = 0)
    {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff) (hs : HasCompactSupport ff)
    (h0 : ∀ yy, dd ≤ ‖yy‖ → ff yy = 0) {xx : E3} (hx : R0 + dd < ‖xx‖) (uu vv : E3) :
    ∫ tt, fderiv ℝ ff (xx - tt) uu * ⟪BB tt, vv⟫
      = ∫ tt, fderiv ℝ ff (xx - tt) vv * ⟪BB tt, uu⟫ := by
  have hpc : ContDiff ℝ 1 fun tt => ff (xx - tt) := hf.comp (contDiff_const.sub contDiff_id)
  have h1 := hcurl (fun yy => ff (xx - yy) • cross uu vv) (hpc.smul contDiff_const)
    ((hasCompactSupport_shift hs xx).smul_right) (fun yy hy => by
      have h2 := norm_sub_norm_le xx yy
      have h3 : ff (xx - yy) = 0 := h0 _ (by linarith)
      simp only [h3, zero_smul])
  have h4 : ∀ yy, ⟪BB yy, curl (fun yy => ff (xx - yy) • cross uu vv) yy⟫
      = fderiv ℝ ff (xx - yy) uu * ⟪BB yy, vv⟫ - fderiv ℝ ff (xx - yy) vv * ⟪BB yy, uu⟫ :=
    fun yy => by
      rw [inner_curl_smul (hpc.differentiable one_ne_zero yy), fderiv_shift hf, fderiv_shift hf]
      ring
  simp_rw [h4] at h1
  rw [integral_sub (integrable_shift hf hs hB xx uu vv) (integrable_shift hf hs hB xx vv uu)] at h1
  linarith

private lemma dmoll_symm {BB : E3 → E3} (hB : Continuous BB) {R0 : ℝ}
    (hcurl : ∀ Ph : E3 → E3, ContDiff ℝ 1 Ph → HasCompactSupport Ph →
      (∀ xx, ‖xx‖ ≤ R0 → Ph xx = 0) → ∫ xx, ⟪BB xx, curl Ph xx⟫ = 0)
    (ph : ContDiffBump (0 : E3)) {xx : E3} (hx : R0 + ph.rOut < ‖xx‖) (uu vv : E3) :
    ⟪dmoll ph BB xx uu, vv⟫ = ⟪dmoll ph BB xx vv, uu⟫ := by
  rw [dmoll_apply ph hB, dmoll_apply ph hB]
  refine integral_shift_symm hB hcurl ph.contDiff_normed ph.hasCompactSupport_normed
    (fun yy hy => ?_) hx uu vv
  by_contra h
  have h2 : yy ∈ Function.support (ph.normed volume) := h
  rw [ph.support_normed_eq, mem_ball_zero_iff] at h2
  linarith

/-! ### Integrals along segments -/

/-- The integral of the field along a segment. -/
private def segInt (BB : E3 → E3) (aa bb : E3) : ℝ :=
  ∫ tt in (0 : ℝ)..1, ⟪BB (AffineMap.lineMap aa bb tt), bb - aa⟫

private lemma segInt_eq_curveIntegral (BB : E3 → E3) (aa bb : E3) :
    segInt BB aa bb = curveIntegral (fun xx => innerB (BB xx)) (Path.segment aa bb) := by
  rw [curveIntegral_segment]
  rfl

private lemma segInt_moll {BB : E3 → E3} (hB : Continuous BB) {R0 : ℝ}
    (hcurl : ∀ Ph : E3 → E3, ContDiff ℝ 1 Ph → HasCompactSupport Ph →
      (∀ xx, ‖xx‖ ≤ R0 → Ph xx = 0) → ∫ xx, ⟪BB xx, curl Ph xx⟫ = 0)
    (ph : ContDiffBump (0 : E3)) {SS : Set E3} (hS : Convex ℝ SS)
    (hx : ∀ xx ∈ SS, R0 + ph.rOut < ‖xx‖) {aa bb cc : E3} (ha : aa ∈ SS) (hb : bb ∈ SS)
    (hc : cc ∈ SS) :
    segInt (moll ph BB) aa bb + segInt (moll ph BB) bb cc = segInt (moll ph BB) aa cc := by
  simp only [segInt_eq_curveIntegral]
  refine hS.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
    (dω := fun xx => innerB.comp (dmoll ph BB xx)) (fun xx _ => ?_) (fun xx hxx uu _ vv _ => ?_)
    ha hb hc
  · exact (innerB.hasFDerivAt.comp xx (hasFDerivAt_moll ph hB xx)).hasFDerivWithinAt
  · exact dmoll_symm hB hcurl ph (hx xx hxx) uu vv

private lemma tendsto_segInt {BB : E3 → E3} (hB : Continuous BB) {ph : ℕ → ContDiffBump (0 : E3)}
    (hr : Tendsto (fun nn => (ph nn).rOut) atTop (𝓝 0)) (h1 : ∀ nn, (ph nn).rOut ≤ 1) (aa bb : E3) :
    Tendsto (fun nn => segInt (moll (ph nn) BB) aa bb) atTop (𝓝 (segInt BB aa bb)) := by
  have hl : Continuous fun tt : ℝ => (AffineMap.lineMap aa bb tt : E3) :=
    AffineMap.lineMap_continuous
  obtain ⟨RR, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hl.continuousOn
  obtain ⟨MM, hM⟩ := (isCompact_closedBall (0 : E3) (RR + 1)).exists_bound_of_continuousOn
    hB.continuousOn
  have hmc : ∀ nn, Continuous (moll (ph nn) BB) := fun nn =>
    continuous_iff_continuousAt.2 fun xx => (hasFDerivAt_moll (ph nn) hB xx).continuousAt
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (2 * MM + MM) * ‖bb - aa‖) ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun nn =>
      (((hmc nn).comp hl).inner continuous_const).aestronglyMeasurable
  · refine Eventually.of_forall fun nn => ae_of_all _ fun tt ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have h2 := hR tt (Ioc_subset_Icc_self ht)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    set yy : E3 := AffineMap.lineMap aa bb tt with hy
    have h3 : ‖BB yy‖ ≤ MM := hM yy (by rw [mem_closedBall_zero_iff]; linarith)
    have h4 : dist (moll (ph nn) BB yy) (BB yy) ≤ 2 * MM := by
      refine (ph nn).dist_normed_convolution_le hB.aestronglyMeasurable fun zz hz => ?_
      have h5 : ‖zz‖ ≤ RR + 1 := by
        rw [mem_ball_iff_norm] at hz
        have h6 := norm_sub_norm_le zz yy
        linarith [h1 nn]
      have h7 := hM zz (by rw [mem_closedBall_zero_iff]; exact h5)
      rw [dist_eq_norm]
      linarith [norm_sub_le (BB zz) (BB yy)]
    rw [dist_eq_norm] at h4
    linarith [norm_sub_norm_le (moll (ph nn) BB yy) (BB yy)]
  · refine ae_of_all _ fun tt _ => ?_
    refine Tendsto.inner ?_ tendsto_const_nhds
    exact ContDiffBump.convolution_tendsto_right_of_continuous hr hB _

/-- The integral of a weakly curl-free continuous field along the boundary of a triangle is zero. -/
private lemma segInt_add {BB : E3 → E3} (hB : Continuous BB) {R0 : ℝ}
    (hcurl : ∀ Ph : E3 → E3, ContDiff ℝ 1 Ph → HasCompactSupport Ph →
      (∀ xx, ‖xx‖ ≤ R0 → Ph xx = 0) → ∫ xx, ⟪BB xx, curl Ph xx⟫ = 0)
    {R1 : ℝ} (h01 : R0 < R1) {SS : Set E3} (hS : Convex ℝ SS)
    (hx : ∀ xx ∈ SS, R1 < ‖xx‖) {aa bb cc : E3} (ha : aa ∈ SS) (hb : bb ∈ SS)
    (hc : cc ∈ SS) : segInt BB aa bb + segInt BB bb cc = segInt BB aa cc := by
  have hp : ∀ nn : ℕ, 0 < ((nn : ℝ) + 1)⁻¹ := fun nn => by positivity
  let ph : ℕ → ContDiffBump (0 : E3) := fun nn =>
    ⟨((nn : ℝ) + 1)⁻¹ / 2, ((nn : ℝ) + 1)⁻¹, half_pos (hp nn), half_lt_self (hp nn)⟩
  have hr : Tendsto (fun nn => (ph nn).rOut) atTop (𝓝 0) := by
    simpa [ph, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : ∀ nn, (ph nn).rOut ≤ 1 := fun nn =>
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) nn])
  refine tendsto_nhds_unique_of_eventuallyEq ((tendsto_segInt hB hr h1 aa bb).add
    (tendsto_segInt hB hr h1 bb cc)) (tendsto_segInt hB hr h1 aa cc) ?_
  filter_upwards [hr.eventually_lt_const (sub_pos.2 h01)] with nn hn
  exact segInt_moll hB hcurl (ph nn) hS (fun xx hxx => by linarith [hx xx hxx]) ha hb hc

/-! ### The potential along rays -/

/-- The potential `Ψ(x) = ∫_1^∞ B(τx)·x dτ`. -/
private def pot (BB : E3 → E3) (xx : E3) : ℝ := ∫ ta in Ioi (1 : ℝ), ⟪BB (ta • xx), xx⟫

private lemma segInt_ray (BB : E3 → E3) (xx : E3) (TT : ℝ) :
    segInt BB xx (TT • xx) = ∫ ta in (1 : ℝ)..TT, ⟪BB (ta • xx), xx⟫ := by
  have h1 := intervalIntegral.mul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
    (f := fun ta => ⟪BB (ta • xx), xx⟫) (TT - 1) 1
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at h1
  rw [← h1, segInt, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun tt _ => ?_
  have h2 : (AffineMap.lineMap xx (TT • xx) tt : E3) = (1 + (TT - 1) * tt) • xx := by
    rw [AffineMap.lineMap_apply_module]
    module
  have h3 : TT • xx - xx = (TT - 1) • xx := by module
  simp only [h2, h3, real_inner_smul_right]

private lemma ray_bound {BB : E3 → E3} {CC R0 : ℝ} (h0 : 0 < R0)
    (hdec : ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3) {xx : E3} (hx : R0 ≤ ‖xx‖) {ta : ℝ}
    (ht : 1 ≤ ta) : ‖⟪BB (ta • xx), xx⟫‖ ≤ CC / ‖xx‖ ^ 2 * ta ^ (-3 : ℝ) := by
  have hx0 : 0 < ‖xx‖ := h0.trans_le hx
  have ht0 : 0 < ta := one_pos.trans_le ht
  have h1 : ‖ta • xx‖ = ta * ‖xx‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
  have h2 := hdec (ta • xx) (by rw [h1]; nlinarith)
  rw [h1] at h2
  have h3 : ta ^ (-3 : ℝ) = (ta ^ 3)⁻¹ := by
    rw [Real.rpow_neg ht0.le]
    norm_cast
  calc ‖⟪BB (ta • xx), xx⟫‖ ≤ ‖BB (ta • xx)‖ * ‖xx‖ := norm_inner_le_norm _ _
    _ ≤ CC / (ta * ‖xx‖) ^ 3 * ‖xx‖ := mul_le_mul_of_nonneg_right h2 hx0.le
    _ = CC / ‖xx‖ ^ 2 * ta ^ (-3 : ℝ) := by
      rw [h3]
      field_simp

private lemma integrableOn_ray {BB : E3 → E3} (hB : Continuous BB) {CC R0 : ℝ} (h0 : 0 < R0)
    (hdec : ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3) {xx : E3} (hx : R0 ≤ ‖xx‖) :
    IntegrableOn (fun ta : ℝ => ⟪BB (ta • xx), xx⟫) (Ioi 1) := by
  have h1 : IntegrableOn (fun ta : ℝ => ta ^ (-3 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  refine (h1.const_mul (CC / ‖xx‖ ^ 2)).mono' ?_ ?_
  · exact ((hB.comp (continuous_id.smul continuous_const)).inner
      continuous_const).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ta ht
    exact ray_bound h0 hdec hx (le_of_lt ht)

private lemma norm_pot_le {BB : E3 → E3} {CC R0 : ℝ} (h0 : 0 < R0)
    (hdec : ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3) {xx : E3} (hx : R0 ≤ ‖xx‖) :
    ‖pot BB xx‖ ≤ CC / ‖xx‖ ^ 2 * ∫ ta in Ioi (1 : ℝ), ta ^ (-3 : ℝ) := by
  have h1 : IntegrableOn (fun ta : ℝ => ta ^ (-3 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (h1.const_mul (CC / ‖xx‖ ^ 2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ta ht
  exact ray_bound h0 hdec hx (le_of_lt ht)

/-- Differences of the potential are integrals of the field along segments. -/
private lemma pot_sub {BB : E3 → E3} (hB : Continuous BB) {CC R0 : ℝ} (h0 : 0 < R0)
    (hdec : ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3)
    (hcurl : ∀ Ph : E3 → E3, ContDiff ℝ 1 Ph → HasCompactSupport Ph →
      (∀ xx, ‖xx‖ ≤ R0 → Ph xx = 0) → ∫ xx, ⟪BB xx, curl Ph xx⟫ = 0)
    {R1 : ℝ} (h01 : R0 < R1) {ee : E3} (he : ‖ee‖ = 1) {xx yy : E3} (hx : R1 < ⟪ee, xx⟫)
    (hy : R1 < ⟪ee, yy⟫) : pot BB xx - pot BB yy = segInt BB xx yy := by
  have hR1 : 0 < R1 := h0.trans h01
  have hnorm : ∀ zz : E3, ⟪ee, zz⟫ ≤ ‖zz‖ := fun zz => by
    have h1 := real_inner_le_norm ee zz
    rwa [he, one_mul] at h1
  have hconv : Convex ℝ {zz : E3 | R1 < ⟪ee, zz⟫} :=
    convex_halfSpace_gt (innerB ee).toLinearMap.isLinear R1
  have hscale : ∀ {TT : ℝ} {zz : E3}, 1 ≤ TT → R1 < ⟪ee, zz⟫ → R1 < ⟪ee, TT • zz⟫ := by
    intro TT zz hT hz
    rw [real_inner_smul_right]
    nlinarith
  have hCC : 0 ≤ CC := by
    have h1 := (norm_nonneg _).trans (hdec xx (h01.le.trans (hx.le.trans (hnorm xx))))
    have h2 : 0 < ‖xx‖ ^ 3 := pow_pos (hR1.trans (hx.trans_le (hnorm xx))) 3
    by_contra h
    exact absurd h1 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h) h2))
  have hlim : ∀ zz : E3, R1 < ⟪ee, zz⟫ →
      Tendsto (fun TT : ℝ => segInt BB zz (TT • zz)) atTop (𝓝 (pot BB zz)) := fun zz hz => by
    simp_rw [segInt_ray]
    exact intervalIntegral_tendsto_integral_Ioi 1
      (integrableOn_ray hB h0 hdec (h01.le.trans (hz.le.trans (hnorm zz)))) tendsto_id
  have htail : Tendsto (fun TT : ℝ => segInt BB (TT • xx) (TT • yy)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun TT : ℝ => CC / R1 ^ 3 * ‖yy - xx‖ * (TT ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)).const_mul
        (CC / R1 ^ 3 * ‖yy - xx‖)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with TT hT
    have hT0 : 0 < TT := one_pos.trans_le hT
    have h2 : ∀ tt ∈ uIoc (0 : ℝ) 1,
        ‖⟪BB (AffineMap.lineMap (TT • xx) (TT • yy) tt), TT • yy - TT • xx⟫‖
          ≤ CC / (TT * R1) ^ 3 * (TT * ‖yy - xx‖) := fun tt ht => by
      rw [uIoc_of_le zero_le_one] at ht
      have h3 : (AffineMap.lineMap (TT • xx) (TT • yy) tt : E3)
          = TT • (AffineMap.lineMap xx yy tt : E3) := by
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
        module
      have h4 : R1 < ⟪ee, (AffineMap.lineMap xx yy tt : E3)⟫ :=
        hconv.lineMap_mem hx hy (Ioc_subset_Icc_self ht)
      have h5 : TT * R1 ≤ ‖TT • (AffineMap.lineMap xx yy tt : E3)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hT0.le]
        exact mul_le_mul_of_nonneg_left (h4.le.trans (hnorm _)) hT0.le
      have h6 : R1 ≤ TT * R1 := by nlinarith
      have h7 : ‖TT • yy - TT • xx‖ = TT * ‖yy - xx‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hT0.le]
      rw [h3]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [h7]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (hdec _ (h01.le.trans (h6.trans h5))).trans ?_
      exact div_le_div_of_nonneg_left hCC (by positivity)
        (pow_le_pow_left₀ (by positivity) h5 3)
    have h8 := intervalIntegral.norm_integral_le_of_norm_le_const h2
    refine h8.trans (le_of_eq ?_)
    rw [sub_zero, abs_one, mul_one]
    field_simp
  have h1 : Tendsto (fun TT : ℝ => segInt BB xx (TT • xx) - segInt BB yy (TT • yy)) atTop
      (𝓝 (pot BB xx - pot BB yy)) := (hlim xx hx).sub (hlim yy hy)
  have h2 : Tendsto (fun TT : ℝ => segInt BB xx yy - segInt BB (TT • xx) (TT • yy)) atTop
      (𝓝 (segInt BB xx yy)) := by
    simpa using htail.const_sub (segInt BB xx yy)
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with TT hT
  have hS : ∀ zz ∈ {zz : E3 | R1 < ⟪ee, zz⟫}, R1 < ‖zz‖ := fun zz hz =>
    lt_of_lt_of_le hz (hnorm zz)
  have h3 := segInt_add hB hcurl h01 hconv hS hx hy (hscale hT hy)
  have h4 := segInt_add hB hcurl h01 hconv hS hx (hscale hT hx) (hscale hT hy)
  linarith

private lemma hasGradientAt_pot {BB : E3 → E3} (hB : Continuous BB) {CC R0 : ℝ} (h0 : 0 < R0)
    (hdec : ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3)
    (hcurl : ∀ Ph : E3 → E3, ContDiff ℝ 1 Ph → HasCompactSupport Ph →
      (∀ xx, ‖xx‖ ≤ R0 → Ph xx = 0) → ∫ xx, ⟪BB xx, curl Ph xx⟫ = 0)
    {xx : E3} (hx : R0 < ‖xx‖) : HasGradientAt (pot BB) (-BB xx) xx := by
  have hx0 : 0 < ‖xx‖ := h0.trans hx
  set ee : E3 := ‖xx‖⁻¹ • xx with hee
  have he : ‖ee‖ = 1 := by
    rw [hee, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  have hex : ⟪ee, xx⟫ = ‖xx‖ := by
    rw [hee, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  set R1 : ℝ := (R0 + ‖xx‖) / 2 with hR1
  have h01 : R0 < R1 := by rw [hR1]; linarith
  have h1x : R1 < ⟪ee, xx⟫ := by rw [hex, hR1]; linarith
  have h1 : HasFDerivAt (fun yy => segInt BB xx yy) (innerB (BB xx)) xx := by
    simp only [segInt_eq_curveIntegral]
    exact HasFDerivAt.curveIntegral_segment_source (innerB.continuous.comp hB)
  have h2 : ∀ᶠ yy in 𝓝 xx, pot BB yy = pot BB xx - segInt BB xx yy := by
    have h3 : IsOpen {yy : E3 | R1 < ⟪ee, yy⟫} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_id)
    filter_upwards [h3.mem_nhds h1x] with yy hy
    have h4 := pot_sub hB h0 hdec hcurl h01 he h1x hy
    linarith
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((h1.const_sub (pot BB xx)).congr_of_eventuallyEq h2).congr_fderiv ?_
  ext vv
  simp [innerB_apply]

private lemma contDiffOn_pot {BB : E3 → E3} (hB : Continuous BB) {R0 : ℝ}
    (hg : ∀ xx, R0 < ‖xx‖ → HasGradientAt (pot BB) (-BB xx) xx) :
    ContDiffOn ℝ 1 (pot BB) {xx | R0 < ‖xx‖} := by
  have hU : IsOpen {xx : E3 | R0 < ‖xx‖} := isOpen_lt continuous_const continuous_norm
  have h1 : Continuous fun xx => InnerProductSpace.toDual ℝ E3 (-BB xx) :=
    (InnerProductSpace.toDual ℝ E3).continuous.comp hB.neg
  have h2 := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := 0) (f := pot BB) hU).2
    ⟨fun xx hx => (hg xx hx).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 (h1.continuousOn.congr fun xx hx => (hg xx hx).hasFDerivAt.fderiv)⟩
  rwa [zero_add] at h2

/-! ### The first-order equation for the multipole component -/

private lemma realPoly_smul_hom {ll : ℕ} {pp : MvPolynomial (Fin 3) ℝ} (hp : pp.IsHomogeneous ll)
    (rr : ℝ) (xx : E3) : realPoly pp (rr • xx) = rr ^ ll * realPoly pp xx := by
  simp only [realPoly, MvPolynomial.eval_eq']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun dd hd => ?_
  have hdeg0 : ∑ ii ∈ dd.support, dd ii = ll := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.1 hd) (hp.coeff_eq_zero (d := dd) hne)
  have hdeg : ∑ ii : Fin 3, dd ii = ll := by
    rw [← hdeg0]
    exact (Finset.sum_subset (Finset.subset_univ _) fun ii _ hi => by
      simpa [Finsupp.mem_support_iff] using hi).symm
  have hprod : (∏ ii : Fin 3, (rr • xx) ii ^ dd ii) = rr ^ ll * ∏ ii : Fin 3, xx ii ^ dd ii := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

private lemma hasGradientAt_realPoly (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) :
    HasGradientAt (realPoly pp) (∇ (realPoly pp) xx) xx :=
  ((contDiff_realPoly pp).differentiable (by simp) xx).hasGradientAt

private lemma euler_hom {ll : ℕ} {pp : MvPolynomial (Fin 3) ℝ} (hp : pp.IsHomogeneous ll) (xx : E3) :
    ⟪∇ (realPoly pp) xx, xx⟫ = ll * realPoly pp xx := by
  have hlin : HasDerivAt (fun tt : ℝ => tt • xx) xx 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const xx
  have h1 : HasDerivAt (fun tt : ℝ => realPoly pp (tt • xx)) ⟪∇ (realPoly pp) xx, xx⟫ 1 := by
    have h2 := (hasGradientAt_realPoly pp ((1 : ℝ) • xx)).hasFDerivAt.comp_hasDerivAt 1 hlin
    rw [one_smul] at h2
    exact h2
  have h3 : HasDerivAt (fun tt : ℝ => realPoly pp (tt • xx)) (ll * realPoly pp xx) 1 := by
    simp_rw [realPoly_smul_hom hp]
    simpa using (hasDerivAt_pow ll (1 : ℝ)).mul_const (realPoly pp xx)
  exact h1.unique h3

private lemma hasGradientAt_fun_mul {ff gg : E3 → ℝ} {fa ga xx : E3} (hf : HasGradientAt ff fa xx)
    (hg : HasGradientAt gg ga xx) :
    HasGradientAt (fun yy => ff yy * gg yy) (ff xx • ga + gg xx • fa) xx := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  refine (hf.fun_mul hg).congr_fderiv ?_
  ext vv
  simp

/-- Vanishing of a weight and of its derivative near the points outside its support. -/
private lemma weight_zero {th : ℝ → ℝ} {R0 : ℝ} (hs : tsupport th ⊆ Ioi R0) {rr : ℝ} (hr : rr ≤ R0) :
    th =ᶠ[𝓝 rr] fun _ => 0 :=
  notMem_tsupport_iff_eventuallyEq.1 fun h => absurd (hs h) (not_lt.2 hr)

private lemma radial_weight {th : ℝ → ℝ} (hth : ContDiff ℝ 1 th) {R0 : ℝ} (h0 : 0 < R0)
    (hs : tsupport th ⊆ Ioi R0) :
    ContDiff ℝ 1 (fun xx : E3 => th ‖xx‖) ∧ ∀ xx : E3,
      HasGradientAt (fun yy : E3 => th ‖yy‖) ((deriv th ‖xx‖ / ‖xx‖) • xx) xx := by
  have hz : ∀ᶠ xx : E3 in 𝓝 0, th ‖xx‖ = 0 := by
    have h3 : Tendsto (fun xx : E3 => ‖xx‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm (E := E3)).tendsto 0
    exact h3.eventually (weight_zero hs h0.le)
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro xx
    by_cases hx : xx = 0
    · subst hx
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hz
    · exact hth.contDiffAt.comp xx (contDiffAt_norm ℝ hx)
  · intro xx
    rw [hasGradientAt_iff_hasFDerivAt]
    by_cases hx : xx = 0
    · subst hx
      rw [smul_zero, map_zero]
      exact (hasFDerivAt_const (0 : ℝ) (0 : E3)).congr_of_eventuallyEq hz
    · have hx0 : 0 < ‖xx‖ := norm_pos_iff.2 hx
      have hsq : HasFDerivAt (fun yy : E3 => ‖yy‖ ^ 2)
          (InnerProductSpace.toDual ℝ E3 ((2 : ℝ) • xx)) xx := by
        refine HasFDerivAt.congr_fderiv (hasFDerivAt_id (𝕜 := ℝ) xx).norm_sq ?_
        ext vv
        simp
      have h1 := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hx0.ne')).comp_hasFDerivAt xx hsq
      have hfun : (Real.sqrt ∘ fun yy : E3 => ‖yy‖ ^ 2) = (norm : E3 → ℝ) := by
        funext yy
        exact Real.sqrt_sq (norm_nonneg yy)
      rw [hfun, Real.sqrt_sq hx0.le] at h1
      have h2 := ((hth.differentiable one_ne_zero ‖xx‖).hasDerivAt).comp_hasFDerivAt xx h1
      refine HasFDerivAt.congr_fderiv h2 ?_
      ext vv
      simp
      field_simp

/-- The gradient of a harmonic polynomial is orthogonal to gradients of test functions. -/
private lemma integral_harmonic {pp : MvPolynomial (Fin 3) ℝ} (hh : polyLaplacian pp = 0)
    {qq : E3 → ℝ} (hq : ContDiff ℝ 1 qq) (hcs : HasCompactSupport qq) :
    Integrable (fun xx => ⟪∇ (realPoly pp) xx, ∇ qq xx⟫) ∧
      ∫ xx, ⟪∇ (realPoly pp) xx, ∇ qq xx⟫ = 0 := by
  have hgs : HasCompactSupport (∇ qq) :=
    (hcs.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ E3).symm) (map_zero _)
  have hH1 : ∀ rp : MvPolynomial (Fin 3) ℝ, ContDiff ℝ 1 (realPoly rp) := fun rp =>
    (contDiff_realPoly rp).of_le (by exact_mod_cast le_top)
  have hcg : Continuous (∇ (realPoly pp)) := continuous_gradient (hH1 pp)
  have hci : ∀ (ii : Fin 3) {FF : E3 → E3}, Continuous FF → Continuous fun xx => FF xx ii :=
    fun ii FF hF => (EuclideanSpace.proj (𝕜 := ℝ) ii).continuous.comp hF
  refine ⟨(hcg.inner (continuous_gradient hq)).integrable_of_hasCompactSupport
    (hgs.mono fun xx hx hx0 => hx (by simp only [hx0, inner_zero_right])), ?_⟩
  have h1 : ∀ ii : Fin 3, Integrable fun xx => realPoly (MvPolynomial.pderiv ii pp) xx * (∇ qq xx) ii :=
    fun ii => (((hH1 _).continuous).mul (hci ii (continuous_gradient hq))).integrable_of_hasCompactSupport
      (hgs.mono fun xx hx hx0 => hx (by simp [hx0]))
  have h2 : ∀ ii : Fin 3, Integrable fun xx =>
      realPoly (MvPolynomial.pderiv ii (MvPolynomial.pderiv ii pp)) xx * qq xx :=
    fun ii => (((hH1 _).continuous).mul hq.continuous).integrable_of_hasCompactSupport hcs.mul_left
  have h3 : ∀ ii : Fin 3, ∫ xx, (realPoly (MvPolynomial.pderiv ii pp) xx * (∇ qq xx) ii
      + realPoly (MvPolynomial.pderiv ii (MvPolynomial.pderiv ii pp)) xx * qq xx) = 0 := fun ii => by
    have h4 := weak_gradient_of_contDiff (hH1 (MvPolynomial.pderiv ii pp)) hq hcs ii
    simp_rw [gradient_realPoly] at h4
    rw [integral_add (h1 ii) (h2 ii), h4, neg_add_cancel]
  have h5 : ∫ xx, ∑ ii : Fin 3, (realPoly (MvPolynomial.pderiv ii pp) xx * (∇ qq xx) ii
      + realPoly (MvPolynomial.pderiv ii (MvPolynomial.pderiv ii pp)) xx * qq xx) = 0 := by
    rw [integral_finsetSum _ fun ii _ => (h1 ii).fun_add (h2 ii)]
    exact Finset.sum_eq_zero fun ii _ => h3 ii
  rw [← h5]
  refine integral_congr_ae (ae_of_all _ fun xx => ?_)
  have h6 : ∑ ii : Fin 3, realPoly (MvPolynomial.pderiv ii (MvPolynomial.pderiv ii pp)) xx = 0 := by
    have h7 : realPoly (polyLaplacian pp) xx = 0 := by rw [hh]; simp [realPoly]
    rw [← h7]
    simp [realPoly, polyLaplacian]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, h6, zero_mul, add_zero]
  rw [inner_coord, Fin.sum_univ_three, gradient_realPoly, gradient_realPoly, gradient_realPoly]

/-- The radial weak equation: `∫ θ'(|x|)/|x| H (B·x + ℓ Ψ) dx = 0`. -/
private lemma radial_weak {BB : E3 → E3} (hB : Continuous BB) {R0 : ℝ} (h0 : 0 < R0) {Ps : E3 → ℝ}
    (hgauss : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪BB xx, ∇ ph xx⟫ = 0)
    (hPc : ContDiffOn ℝ 1 Ps {xx | R0 < ‖xx‖})
    (hPg : ∀ xx, R0 < ‖xx‖ → HasGradientAt Ps (-BB xx) xx)
    {ll : ℕ} {pp : MvPolynomial (Fin 3) ℝ} (hp : pp.IsHomogeneous ll) (hh : polyLaplacian pp = 0)
    {th : ℝ → ℝ} (hth : ContDiff ℝ 1 th) (hcs : HasCompactSupport th) (hs : tsupport th ⊆ Ioi R0) :
    Integrable (fun xx : E3 => deriv th ‖xx‖ / ‖xx‖ *
        (realPoly pp xx * (⟪BB xx, xx⟫ + ll * Ps xx))) ∧
      ∫ xx : E3, deriv th ‖xx‖ / ‖xx‖ * (realPoly pp xx * (⟪BB xx, xx⟫ + ll * Ps xx)) = 0 := by
  obtain ⟨hw, hwg⟩ := radial_weight hth h0 hs
  have hH1 : ContDiff ℝ 1 (realPoly pp) := (contDiff_realPoly pp).of_le (by exact_mod_cast le_top)
  have hU : IsOpen {xx : E3 | R0 < ‖xx‖} := isOpen_lt continuous_const continuous_norm
  have hwcs : HasCompactSupport fun xx : E3 => th ‖xx‖ := by
    obtain ⟨R2, hR2⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) R2) fun xx hx => ?_
    refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
    have h1 := hR2 h
    rw [mem_closedBall_zero_iff, norm_norm] at h1
    rwa [mem_closedBall_zero_iff]
  have hz : ∀ xx : E3, ¬R0 < ‖xx‖ → ∀ᶠ yy in 𝓝 xx, th ‖yy‖ = 0 := fun xx hx =>
    (continuous_norm.tendsto xx).eventually (weight_zero hs (not_lt.1 hx))
  have hc1 : ContDiff ℝ 1 fun xx => th ‖xx‖ * realPoly pp xx := hw.mul hH1
  have hc2 : ContDiff ℝ 1 fun xx => th ‖xx‖ * Ps xx := by
    rw [contDiff_iff_contDiffAt]
    intro xx
    by_cases hx : R0 < ‖xx‖
    · exact hw.contDiffAt.mul (hPc.contDiffAt (hU.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hz xx hx] with yy hy
      rw [hy, zero_mul]
  have hg1 : ∀ xx, ∇ (fun xx => th ‖xx‖ * realPoly pp xx) xx
      = th ‖xx‖ • ∇ (realPoly pp) xx + realPoly pp xx • (deriv th ‖xx‖ / ‖xx‖) • xx := fun xx =>
    (hasGradientAt_fun_mul (hwg xx) (hasGradientAt_realPoly pp xx)).gradient
  have hg2 : ∀ xx, ∇ (fun xx => th ‖xx‖ * Ps xx) xx
      = th ‖xx‖ • (-BB xx) + Ps xx • (deriv th ‖xx‖ / ‖xx‖) • xx := fun xx => by
    by_cases hx : R0 < ‖xx‖
    · exact (hasGradientAt_fun_mul (hwg xx) (hPg xx hx)).gradient
    · have h1 : HasGradientAt (fun yy : E3 => th ‖yy‖ * Ps yy) 0 xx := by
        rw [hasGradientAt_iff_hasFDerivAt, map_zero]
        refine (hasFDerivAt_const (0 : ℝ) xx).congr_of_eventuallyEq ?_
        filter_upwards [hz xx hx] with yy hy
        rw [hy, zero_mul]
      have h2 : deriv th ‖xx‖ = 0 := by
        rw [(weight_zero hs (not_lt.1 hx)).deriv_eq, deriv_const]
      rw [h1.gradient, (hz xx hx).self_of_nhds, h2]
      simp
  have hcs1 : HasCompactSupport fun xx => th ‖xx‖ * realPoly pp xx := hwcs.mul_right
  have hcs2 : HasCompactSupport fun xx => th ‖xx‖ * Ps xx := hwcs.mul_right
  have hgs1 : HasCompactSupport (∇ fun xx => th ‖xx‖ * realPoly pp xx) :=
    (hcs1.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ E3).symm) (map_zero _)
  have hi1 : Integrable fun xx => ⟪BB xx, ∇ (fun xx => th ‖xx‖ * realPoly pp xx) xx⟫ :=
    (hB.inner (continuous_gradient hc1)).integrable_of_hasCompactSupport
      (hgs1.mono fun xx hx hx0 => hx (by simp only [hx0, inner_zero_right]))
  obtain ⟨hi2, h2⟩ := integral_harmonic hh hc2 hcs2
  have h1 := hgauss _ hc1 hcs1
  have hpt : ∀ xx : E3, ⟪BB xx, ∇ (fun xx => th ‖xx‖ * realPoly pp xx) xx⟫
      + ⟪∇ (realPoly pp) xx, ∇ (fun xx => th ‖xx‖ * Ps xx) xx⟫
      = deriv th ‖xx‖ / ‖xx‖ * (realPoly pp xx * (⟪BB xx, xx⟫ + ll * Ps xx)) := fun xx => by
    rw [hg1, hg2]
    simp only [inner_add_right, real_inner_smul_right, inner_neg_right]
    rw [euler_hom hp, real_inner_comm (∇ (realPoly pp) xx) (BB xx)]
    ring
  constructor
  · exact (hi1.fun_add hi2).congr (ae_of_all _ hpt)
  · simp_rw [← hpt]
    rw [integral_add hi1 hi2, h1, h2, add_zero]

/-- Sphere means of `H (B·x + ℓ Ψ)`, times `r`. -/
private def sphK (BB : E3 → E3) (Ps : E3 → ℝ) (pp : MvPolynomial (Fin 3) ℝ) (ll : ℕ) (rr : ℝ) : ℝ :=
  rr * ∫ ww : S2, realPoly pp (rr • (ww : E3)) *
    (⟪BB (rr • (ww : E3)), rr • (ww : E3)⟫ + ll * Ps (rr • (ww : E3))) ∂sphereMeasure

private lemma norm_smul_S2 {rr : ℝ} (hr : 0 < rr) (ww : S2) : ‖rr • (ww : E3)‖ = rr := by
  rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere ww, mul_one]

private lemma integral_sphK {BB : E3 → E3} {R0 : ℝ} (h0 : 0 < R0) {Ps : E3 → ℝ} {ll : ℕ}
    {pp : MvPolynomial (Fin 3) ℝ} {th : ℝ → ℝ} (hcs : HasCompactSupport th)
    (hs : tsupport th ⊆ Ioi R0)
    (hi : Integrable (fun xx : E3 => deriv th ‖xx‖ / ‖xx‖ *
        (realPoly pp xx * (⟪BB xx, xx⟫ + ll * Ps xx))))
    (hz : ∫ xx : E3, deriv th ‖xx‖ / ‖xx‖ * (realPoly pp xx * (⟪BB xx, xx⟫ + ll * Ps xx)) = 0) :
    ∫ rr, deriv th rr * sphK BB Ps pp ll rr = 0 := by
  obtain ⟨R2, hR2⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R3 : ℝ := max R0 R2 + 1 with hR3
  have h03 : R0 < R3 := by linarith [le_max_left R0 R2]
  have hd0 : ∀ rr : ℝ, rr ∉ Ioo R0 R3 → 0 ≤ rr → deriv th rr = 0 := fun rr hr hr0 => by
    by_contra h
    have h1 : rr ∈ tsupport th := support_deriv_subset h
    have h2 := hR2 h1
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg hr0] at h2
    exact hr ⟨hs h1, by linarith [le_max_right R0 R2]⟩
  have hd1 : ∀ rr : ℝ, rr ∉ Ioo R0 R3 → deriv th rr = 0 := fun rr hr => by
    by_cases hr0 : 0 ≤ rr
    · exact hd0 rr hr hr0
    · by_contra h
      have h1 : R0 < rr := hs (support_deriv_subset h)
      linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := shell R0 R3)] at hz
  · rw [integral_shell h0.le h03 hi.integrableOn, intervalIntegral.integral_of_le h03.le,
      integral_Ioc_eq_integral_Ioo] at hz
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo R0 R3)
      (fun rr hr => by rw [hd1 rr hr, zero_mul]), ← hz]
    refine setIntegral_congr_fun measurableSet_Ioo fun rr hr => ?_
    have hr0 : 0 < rr := h0.trans hr.1
    simp only [norm_smul_S2 hr0, integral_const_mul, sphK]
    field_simp
  · intro xx hx
    rw [hd0 ‖xx‖ (fun h => hx ⟨h.2, Or.inl h.1⟩) (norm_nonneg _), zero_div, zero_mul]

/-- A continuous function on `(a, ∞)` with vanishing weak derivative is constant. -/
private lemma eq_const_of_weak {kk : ℝ → ℝ} {aa : ℝ} (hk : ContinuousOn kk (Ioi aa))
    (h0 : ∀ th : ℝ → ℝ, ContDiff ℝ 1 th → HasCompactSupport th → tsupport th ⊆ Ioi aa →
      ∫ rr, deriv th rr * kk rr = 0) : ∃ cc, ∀ rr, aa < rr → kk rr = cc := by
  let ch : ContDiffBump (aa + 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set ce : ℝ → ℝ := ch.normed volume with hce
  have hcc : Continuous ce := ch.continuous_normed
  have hccs : HasCompactSupport ce := ch.hasCompactSupport_normed
  have hcs : tsupport ce ⊆ Ioi aa := by
    rw [hce, ch.tsupport_normed_eq]
    intro rr hr
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hr
    change aa < rr
    have h1 : ch.rOut = 1 := rfl
    linarith [hr.1]
  have hc1 : ∫ rr, ce rr = 1 := ch.integral_normed
  have hint : ∀ {et : ℝ → ℝ}, Continuous et → HasCompactSupport et → tsupport et ⊆ Ioi aa →
      Integrable fun rr => et rr * kk rr := by
    intro et he hes het
    have h1 : Continuous fun rr => et rr * kk rr := by
      rw [continuous_iff_continuousAt]
      intro rr
      by_cases hr : rr ∈ tsupport et
      · exact he.continuousAt.mul (hk.continuousAt (isOpen_Ioi.mem_nhds (het hr)))
      · have h2 : (fun ss => et ss * kk ss) =ᶠ[𝓝 rr] fun _ => 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hr] with ss hss
          rw [hss, Pi.zero_apply, zero_mul]
        exact continuousAt_const.congr h2.symm
    exact h1.integrable_of_hasCompactSupport hes.mul_right
  refine ⟨∫ rr, ce rr * kk rr, ?_⟩
  set cc : ℝ := ∫ rr, ce rr * kk rr with hcdef
  have hmain : ∀ et : ℝ → ℝ, Continuous et → HasCompactSupport et → tsupport et ⊆ Ioi aa →
      ∫ rr, et rr * kk rr = (∫ rr, et rr) * cc := by
    intro et he hes het
    set mm : ℝ := ∫ rr, et rr with hmm
    set ps : ℝ → ℝ := fun rr => et rr - mm * ce rr with hps
    have hpc : Continuous ps := he.sub (continuous_const.mul hcc)
    have hpK : IsCompact (tsupport et ∪ tsupport ce) := hes.isCompact.union hccs.isCompact
    have hpz : ∀ rr, rr ∉ tsupport et ∪ tsupport ce → ps rr = 0 := fun rr hr => by
      rw [mem_union, not_or] at hr
      simp only [hps, image_eq_zero_of_notMem_tsupport hr.1, image_eq_zero_of_notMem_tsupport hr.2,
        mul_zero, sub_zero]
    have hpi : Integrable ps :=
      hpc.integrable_of_hasCompactSupport (HasCompactSupport.intro hpK fun rr hr => hpz rr hr)
    have hp0 : ∫ rr, ps rr = 0 := by
      rw [hps, integral_sub (he.integrable_of_hasCompactSupport hes)
        ((hcc.integrable_of_hasCompactSupport hccs).const_mul mm), integral_const_mul, hc1, mul_one,
        hmm, sub_self]
    obtain ⟨m1, hm1, hm1'⟩ : ∃ m1, aa < m1 ∧ ∀ rr ∈ tsupport et ∪ tsupport ce, m1 ≤ rr := by
      by_cases hne : (tsupport et ∪ tsupport ce).Nonempty
      · obtain ⟨m1, h1, h2⟩ := hpK.exists_isLeast hne
        exact ⟨m1, (union_subset het hcs) h1, fun rr hr => h2 hr⟩
      · exact ⟨aa + 1, by linarith, fun rr hr => absurd ⟨rr, hr⟩ hne⟩
    obtain ⟨m2, hm2⟩ : ∃ m2, ∀ rr ∈ tsupport et ∪ tsupport ce, rr ≤ m2 := hpK.bddAbove
    set th : ℝ → ℝ := fun rr => ∫ ss in Iic rr, ps ss with hth
    have hd : ∀ rr, HasDerivAt th (ps rr) rr := fun rr => by
      have h1 : th = fun rr => (∫ ss in Iic aa, ps ss) + ∫ ss in aa..rr, ps ss := by
        funext rr
        rw [← intervalIntegral.integral_Iic_sub_Iic hpi.integrableOn hpi.integrableOn]
        ring
      rw [h1]
      exact (hpc.integral_hasStrictDerivAt aa rr).hasDerivAt.const_add _
    have hdd : deriv th = ps := funext fun rr => (hd rr).deriv
    have hsub : tsupport th ⊆ Icc m1 m2 := by
      refine closure_minimal ?_ isClosed_Icc
      intro rr hr
      by_contra hr2
      refine hr ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hr2
      rcases hr2 with h1 | h1
      · refine setIntegral_eq_zero_of_forall_eq_zero fun ss hss => hpz ss fun h2 => ?_
        have h3 := hm1' ss h2
        have h4 : ss ≤ rr := hss
        linarith
      · change ∫ ss in Iic rr, ps ss = 0
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hp0]
        intro ss hss
        refine hpz ss fun h2 => hss ?_
        exact (hm2 ss h2).trans h1.le
    have h1 := h0 th (contDiff_one_iff_deriv.2 ⟨fun rr => (hd rr).differentiableAt, hdd ▸ hpc⟩)
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsub)
      (hsub.trans fun rr hr => hm1.trans_le hr.1)
    rw [hdd] at h1
    have h2 : ∀ rr, ps rr * kk rr = et rr * kk rr - mm * (ce rr * kk rr) := fun rr => by
      simp only [hps]; ring
    simp_rw [h2] at h1
    rw [integral_sub (hint he hes het) ((hint hcc hccs hcs).const_mul mm), integral_const_mul] at h1
    linarith
  have hae := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure ℝ))
    (f := fun rr => kk rr - cc) (U := Ioi aa)
    ((hk.sub continuousOn_const).locallyIntegrableOn measurableSet_Ioi) (fun et he hes het => by
      have h1 := hmain et he.continuous hes het
      have h2 : ∀ rr, et rr • (kk rr - cc) = et rr * kk rr - et rr * cc := fun rr => by
        rw [smul_eq_mul]; ring
      simp_rw [h2]
      rw [integral_sub (hint he.continuous hes het)
        ((he.continuous.integrable_of_hasCompactSupport hes).mul_const cc), integral_mul_const, h1,
        sub_self])
  have heq := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ)) (U := Ioi aa) (f := kk)
    (g := fun _ => cc) (by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hae] with rr hr hrr
      exact sub_eq_zero.1 (hr hrr)) isOpen_Ioi hk continuousOn_const
  exact fun rr hr => heq hr

/-! ### The multipole component of the potential -/

private lemma integrable_S2 {ff : S2 → ℝ} (hf : Continuous ff) : Integrable ff sphereMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace ff)

private lemma continuous_realPoly (pp : MvPolynomial (Fin 3) ℝ) : Continuous (realPoly pp) :=
  (contDiff_realPoly pp).continuous

/-- `W(r) = ∮ H(ω) B(rω)·ω dω`. -/
private def sphW (BB : E3 → E3) (pp : MvPolynomial (Fin 3) ℝ) (rr : ℝ) : ℝ :=
  ∫ ww : S2, realPoly pp ww * ⟪BB (rr • (ww : E3)), (ww : E3)⟫ ∂sphereMeasure

/-- `f(r) = ∮ Ψ(rω) H(ω) dω`. -/
private def sphF (Ps : E3 → ℝ) (pp : MvPolynomial (Fin 3) ℝ) (rr : ℝ) : ℝ :=
  ∫ ww : S2, Ps (rr • (ww : E3)) * realPoly pp ww ∂sphereMeasure

private lemma continuous_sphW_integrand {BB : E3 → E3} (hB : Continuous BB)
    (pp : MvPolynomial (Fin 3) ℝ) : Continuous fun qq : ℝ × S2 =>
      realPoly pp (qq.2 : E3) * ⟪BB (qq.1 • (qq.2 : E3)), (qq.2 : E3)⟫ := by
  have h1 : Continuous fun qq : ℝ × S2 => (qq.2 : E3) := continuous_subtypeVal.comp continuous_snd
  exact ((continuous_realPoly pp).comp h1).mul ((hB.comp (continuous_fst.smul h1)).inner h1)

private lemma continuous_sphW {BB : E3 → E3} (hB : Continuous BB) (pp : MvPolynomial (Fin 3) ℝ) :
    Continuous (sphW BB pp) := by
  have h1 := continuous_parametric_integral_of_continuous (μ := sphereMeasure)
    (f := fun (rr : ℝ) (ww : S2) => realPoly pp ww * ⟪BB (rr • (ww : E3)), (ww : E3)⟫)
    (continuous_sphW_integrand hB pp) isCompact_univ
  rw [Measure.restrict_univ] at h1
  exact h1

private lemma continuous_slice {R0 : ℝ} (h0 : 0 < R0) {Ps : E3 → ℝ}
    (hPc : ContDiffOn ℝ 1 Ps {xx | R0 < ‖xx‖}) {rr : ℝ} (hr : R0 < rr) :
    Continuous fun ww : S2 => Ps (rr • (ww : E3)) :=
  hPc.continuousOn.comp_continuous
    ((continuous_const_smul rr).comp continuous_subtypeVal) fun ww => by
    change R0 < ‖rr • (ww : E3)‖
    rwa [norm_smul_S2 (h0.trans hr)]

private lemma hasDerivAt_sphF {BB : E3 → E3} (hB : Continuous BB) {R0 : ℝ} (h0 : 0 < R0)
    {Ps : E3 → ℝ} (hPc : ContDiffOn ℝ 1 Ps {xx | R0 < ‖xx‖})
    (hPg : ∀ xx, R0 < ‖xx‖ → HasGradientAt Ps (-BB xx) xx) (pp : MvPolynomial (Fin 3) ℝ)
    {rr : ℝ} (hr : R0 < rr) : HasDerivAt (sphF Ps pp) (-sphW BB pp rr) rr := by
  set r1 : ℝ := (R0 + rr) / 2 with hr1
  have h01 : R0 < r1 := by rw [hr1]; linarith
  have h1r : r1 < rr := by rw [hr1]; linarith
  have hcont := (continuous_sphW_integrand hB pp).neg
  obtain ⟨MM, hM⟩ := ((isCompact_Icc (a := r1) (b := rr + 1)).prod
    (isCompact_univ (X := S2))).exists_bound_of_continuousOn hcont.continuousOn
  have hnhds : Icc r1 (rr + 1) ∈ 𝓝 rr := Icc_mem_nhds h1r (by linarith)
  have hH : Continuous fun ww : S2 => realPoly pp (ww : E3) :=
    (continuous_realPoly pp).comp continuous_subtypeVal
  have h2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sphereMeasure) (𝕜 := ℝ)
    (F := fun (ss : ℝ) (ww : S2) => Ps (ss • (ww : E3)) * realPoly pp ww)
    (F' := fun (ss : ℝ) (ww : S2) => -(realPoly pp ww * ⟪BB (ss • (ww : E3)), (ww : E3)⟫))
    (bound := fun _ => MM) (x₀ := rr) hnhds ?_ ?_ ?_ ?_ (integrable_const MM) ?_
  · have h3 := h2.2
    rw [integral_neg] at h3
    exact h3
  · filter_upwards [hnhds] with ss hss
    exact ((continuous_slice h0 hPc (h01.trans_le hss.1)).mul hH).aestronglyMeasurable
  · exact integrable_S2 ((continuous_slice h0 hPc hr).mul hH)
  · exact (hcont.comp (Continuous.prodMk_right rr)).aestronglyMeasurable
  · exact ae_of_all _ fun ww ss hss => hM (ss, ww) ⟨hss, mem_univ _⟩
  · refine ae_of_all _ fun ww ss hss => ?_
    have h4 : R0 < ‖ss • (ww : E3)‖ := by
      rw [norm_smul_S2 (h0.trans (h01.trans_le hss.1))]
      exact h01.trans_le hss.1
    have h5 : HasDerivAt (fun tt : ℝ => tt • (ww : E3)) (ww : E3) ss := by
      simpa using (hasDerivAt_id ss).smul_const (ww : E3)
    have h6 := ((hPg _ h4).hasFDerivAt.comp_hasDerivAt ss h5).mul_const (realPoly pp ww)
    refine h6.congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_left]
    ring

private lemma sphK_eq {BB : E3 → E3} (hB : Continuous BB) {R0 : ℝ} (h0 : 0 < R0) {Ps : E3 → ℝ}
    (hPc : ContDiffOn ℝ 1 Ps {xx | R0 < ‖xx‖}) {ll : ℕ} {pp : MvPolynomial (Fin 3) ℝ}
    (hp : pp.IsHomogeneous ll) {rr : ℝ} (hr : R0 < rr) :
    sphK BB Ps pp ll rr = rr ^ (ll + 1) * (rr * sphW BB pp rr + ll * sphF Ps pp rr) := by
  have hH : Continuous fun ww : S2 => realPoly pp (ww : E3) :=
    (continuous_realPoly pp).comp continuous_subtypeVal
  have h1 : Integrable (fun ww : S2 => realPoly pp ww * ⟪BB (rr • (ww : E3)), (ww : E3)⟫)
      sphereMeasure :=
    integrable_S2 (hH.mul ((hB.comp ((continuous_const_smul rr).comp continuous_subtypeVal)).inner
      continuous_subtypeVal))
  have h2 : Integrable (fun ww : S2 => Ps (rr • (ww : E3)) * realPoly pp ww) sphereMeasure :=
    integrable_S2 ((continuous_slice h0 hPc hr).mul hH)
  have h3 : ∀ ww : S2, realPoly pp (rr • (ww : E3)) *
      (⟪BB (rr • (ww : E3)), rr • (ww : E3)⟫ + ll * Ps (rr • (ww : E3)))
      = rr ^ ll * rr * (realPoly pp ww * ⟪BB (rr • (ww : E3)), (ww : E3)⟫)
        + rr ^ ll * ll * (Ps (rr • (ww : E3)) * realPoly pp ww) := fun ww => by
    rw [realPoly_smul_hom hp, real_inner_smul_right]
    ring
  unfold sphK sphW sphF
  simp_rw [h3]
  rw [integral_add (h1.const_mul (rr ^ ll * rr)) (h2.const_mul (rr ^ ll * ll)), integral_const_mul,
    integral_const_mul]
  ring

/-- Solutions of `r^{ℓ+1} (-r f' + ℓ f) = c` that stay bounded are multiples of `r^{-ℓ-1}`. -/
private lemma ode_solution {ff WW : ℝ → ℝ} {R0 cc MM : ℝ} (h0 : 0 < R0) {ll : ℕ} (hl : 1 ≤ ll)
    (hd : ∀ rr, R0 < rr → HasDerivAt ff (-WW rr) rr)
    (hc : ∀ rr, R0 < rr → rr ^ (ll + 1) * (rr * WW rr + ll * ff rr) = cc)
    (hb : ∀ rr, R0 < rr → ‖ff rr‖ ≤ MM) {rr : ℝ} (hr : R0 < rr) :
    ff rr = cc / (2 * ll + 1) * (rr ^ (ll + 1))⁻¹ := by
  obtain ⟨mm, rfl⟩ : ∃ mm, ll = mm + 1 := ⟨ll - 1, by omega⟩
  set aa : ℝ := cc / (2 * ((mm + 1 : ℕ) : ℝ) + 1) with haa
  have hne : (2 * ((mm + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  have hcc : cc = aa * (2 * ((mm + 1 : ℕ) : ℝ) + 1) := by rw [haa]; field_simp
  set EE : ℝ → ℝ := fun ss => ff ss * (ss ^ (mm + 1))⁻¹ - aa * (ss ^ (2 * mm + 3))⁻¹ with hE
  have hEd : ∀ ss, R0 < ss → HasDerivAt EE 0 ss := fun ss hs => by
    have hs0 : 0 < ss := h0.trans hs
    have h1 := (hd ss hs).fun_mul ((hasDerivAt_pow (mm + 1) ss).fun_inv (pow_ne_zero _ hs0.ne'))
    have h2 := ((hasDerivAt_pow (2 * mm + 3) ss).fun_inv (pow_ne_zero _ hs0.ne')).const_mul aa
    refine (h1.fun_sub h2).congr_deriv ?_
    have h3 := hc ss hs
    rw [hcc] at h3
    have h4 : WW ss = (aa * (2 * ((mm + 1 : ℕ) : ℝ) + 1) / ss ^ (mm + 1 + 1)
        - ((mm + 1 : ℕ) : ℝ) * ff ss) / ss := by
      rw [← h3]
      field_simp
      ring
    have e1 : mm + 1 - 1 = mm := rfl
    have e2 : 2 * mm + 3 - 1 = 2 * mm + 2 := rfl
    rw [h4, e1, e2]
    push_cast
    field_simp
    ring
  have hconst : ∀ ss, R0 < ss → EE ss = EE rr := fun ss hs =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun tt ht => (hEd tt ht).differentiableAt.differentiableWithinAt)
      (fun tt ht => (hEd tt ht).deriv) hs hr
  have hpow : ∀ nn : ℕ, Tendsto (fun ss : ℝ => (ss ^ (nn + 1))⁻¹) atTop (𝓝 0) := fun nn =>
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.succ_ne_zero nn))
  have hlim : Tendsto EE atTop (𝓝 0) := by
    have h1 : Tendsto (fun ss : ℝ => ff ss * (ss ^ (mm + 1))⁻¹) atTop (𝓝 0) := by
      have h2 : Tendsto (fun ss : ℝ => MM * (ss ^ (mm + 1))⁻¹) atTop (𝓝 0) := by
        simpa using (hpow mm).const_mul MM
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [eventually_gt_atTop R0] with ss hs
      have hs0 : 0 < ss := h0.trans hs
      rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hs0.le _))]
      exact mul_le_mul_of_nonneg_right (hb ss hs) (inv_nonneg.2 (pow_nonneg hs0.le _))
    simpa [hE] using h1.sub ((hpow (2 * mm + 2)).const_mul aa)
  have hzero : EE rr = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [eventually_gt_atTop R0] with ss hs using (hconst ss hs).symm
  have hr0 : 0 < rr := h0.trans hr
  have h5 : ff rr * (rr ^ (mm + 1))⁻¹ = aa * (rr ^ (2 * mm + 3))⁻¹ := sub_eq_zero.1 hzero
  calc ff rr = ff rr * (rr ^ (mm + 1))⁻¹ * rr ^ (mm + 1) := by field_simp
    _ = aa * (rr ^ (mm + 1 + 1))⁻¹ := by
      rw [h5]
      field_simp
      ring

private lemma norm_sphF_le {R0 MM : ℝ} (h0 : 0 < R0) {Ps : E3 → ℝ}
    (hb : ∀ xx, R0 < ‖xx‖ → ‖Ps xx‖ ≤ MM) (pp : MvPolynomial (Fin 3) ℝ) :
    ∃ M2, ∀ rr, R0 < rr → ‖sphF Ps pp rr‖ ≤ M2 := by
  have hH : Continuous fun ww : S2 => realPoly pp (ww : E3) :=
    (continuous_realPoly pp).comp continuous_subtypeVal
  refine ⟨∫ ww : S2, MM * ‖realPoly pp ww‖ ∂sphereMeasure, fun rr hr => ?_⟩
  refine norm_integral_le_of_norm_le (integrable_S2 (continuous_const.mul hH.norm))
    (ae_of_all _ fun ww => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right (hb _ ?_) (norm_nonneg _)
  rwa [norm_smul_S2 (h0.trans hr)]

/-- A continuous field that is curl free outside a ball, divergence free and `O(r⁻³)` has a Gauss
coefficient for every multipole. -/
private lemma exists_gaussCoefficient {aa : ℝ} (ha : 0 < aa) {Om : Set E3} {BB : E3 → E3}
    (hB : Continuous BB) {CC R0 : ℝ} (h0 : 0 < R0) (hOm : Om ⊆ Metric.ball 0 R0)
    (hdec : ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3)
    (hcurl : ∀ Ph : E3 → E3, ContDiff ℝ 1 Ph → HasCompactSupport Ph →
      (∀ xx, ‖xx‖ ≤ R0 → Ph xx = 0) → ∫ xx, ⟪BB xx, curl Ph xx⟫ = 0)
    (hgauss : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪BB xx, ∇ ph xx⟫ = 0)
    {ll : ℕ} (hl : 1 ≤ ll) {pp : MvPolynomial (Fin 3) ℝ} (hp : pp.IsHomogeneous ll)
    (hh : polyLaplacian pp = 0) : ∃ gg, HasGaussCoefficient Om BB aa ll pp gg := by
  have hPg : ∀ xx, R0 < ‖xx‖ → HasGradientAt (pot BB) (-BB xx) xx := fun xx hx =>
    hasGradientAt_pot hB h0 hdec hcurl hx
  have hPc := contDiffOn_pot hB hPg
  have hFd : ∀ rr, R0 < rr → HasDerivAt (sphF (pot BB) pp) (-sphW BB pp rr) rr := fun rr hr =>
    hasDerivAt_sphF hB h0 hPc hPg pp hr
  have hKc : ContinuousOn (sphK BB (pot BB) pp ll) (Ioi R0) := by
    have h1 : ContinuousOn (sphF (pot BB) pp) (Ioi R0) := fun rr hr =>
      (hFd rr hr).continuousAt.continuousWithinAt
    refine ContinuousOn.congr ?_ fun rr hr => sphK_eq hB h0 hPc hp hr
    exact (continuous_pow (ll + 1)).continuousOn.mul
      ((continuousOn_id.mul (continuous_sphW hB pp).continuousOn).add (continuousOn_const.mul h1))
  obtain ⟨cc, hcc⟩ := eq_const_of_weak hKc fun th hth hcs hs => by
    obtain ⟨h1, h2⟩ := radial_weak hB h0 hgauss hPc hPg hp hh hth hcs hs
    exact integral_sphK h0 hcs hs h1 h2
  obtain ⟨M1, hM1⟩ : ∃ M1, ∀ xx, R0 < ‖xx‖ → ‖pot BB xx‖ ≤ M1 := by
    set DD : ℝ := ∫ ta in Ioi (1 : ℝ), ta ^ (-3 : ℝ) with hD
    have hD0 : 0 ≤ DD := setIntegral_nonneg measurableSet_Ioi fun ta ht =>
      Real.rpow_nonneg (zero_le_one.trans (le_of_lt ht)) _
    refine ⟨|CC| / R0 ^ 2 * DD, fun xx hx => (norm_pot_le h0 hdec hx.le).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ hD0
    calc CC / ‖xx‖ ^ 2 ≤ |CC| / ‖xx‖ ^ 2 := div_le_div_of_nonneg_right (le_abs_self CC) (by positivity)
      _ ≤ |CC| / R0 ^ 2 := div_le_div_of_nonneg_left (abs_nonneg CC) (by positivity)
        (pow_le_pow_left₀ h0.le hx.le 2)
  obtain ⟨M2, hM2⟩ := norm_sphF_le h0 hM1 pp
  refine ⟨cc / (4 * Real.pi * aa ^ (ll + 2)), pot BB, R0, h0, hOm, hPc, fun xx hx => ?_,
    fun rr hr => ?_⟩
  · rw [(hPg xx hx).gradient, neg_neg]
  · have h1 := ode_solution h0 hl hFd (fun ss hs => by rw [← sphK_eq hB h0 hPc hp hs, hcc ss hs])
      hM2 hr
    have hr0 : 0 < rr := h0.trans hr
    change sphF (pot BB) pp rr = _
    rw [h1, div_pow]
    have hpi := Real.pi_pos
    field_simp
    ring

/-! ### The theorem -/

/-- The field of a current in a bounded conductor has an external Gauss coefficient for every
multipole, and by `multipole_constraint` it is the moment of the current divided by `κ`. So a current
matches the coefficient `g` if and only if `∫_Ω J·w = κ g`. -/
theorem hasGaussCoefficient_of_moment {mu0 aa : ℝ} (hmu : 0 < mu0) (ha : 0 < aa) {Om : Set E3}
    (hOm : IsOpen Om) (hb : Bornology.IsBounded Om) {JJ BB : E3 → E3} (hJ : IntegrableOn JJ Om)
    (hBc : Continuous BB) (hdec : ∃ CC R0 : ℝ, 0 < R0 ∧ ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3)
    (hB : IsFieldOf mu0 Om JJ BB) {ll : ℕ} (hl : 1 ≤ ll) {pp : MvPolynomial (Fin 3) ℝ}
    (hp : pp.IsHomogeneous ll) (hh : polyLaplacian pp = 0) :
    HasGaussCoefficient Om BB aa ll pp
      ((∫ xx in Om, ⟪JJ xx, toroidal pp xx⟫) / kappa mu0 aa ll) := by
  obtain ⟨CC, R1, hR1, hdec1⟩ := hdec
  obtain ⟨R2, hR2⟩ := hb.subset_ball (0 : E3)
  set R0 : ℝ := max R1 R2 with hR0
  have h0 : 0 < R0 := hR1.trans_le (le_max_left _ _)
  have hsub : Om ⊆ Metric.ball 0 R0 := hR2.trans (Metric.ball_subset_ball (le_max_right _ _))
  have hcurl : ∀ Ph : E3 → E3, ContDiff ℝ 1 Ph → HasCompactSupport Ph →
      (∀ xx, ‖xx‖ ≤ R0 → Ph xx = 0) → ∫ xx, ⟪BB xx, curl Ph xx⟫ = 0 := fun Ph h1 h2 h3 => by
    have h4 := hB.ampere Ph h1 h2
    have h5 : ∫ xx in Om, ⟪JJ xx, Ph xx⟫ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun xx hx => ?_
      have h6 := hsub hx
      rw [mem_ball_zero_iff] at h6
      rw [h3 xx h6.le, inner_zero_right]
    rw [h4, h5, mul_zero]
  obtain ⟨gg, hgg⟩ := exists_gaussCoefficient ha hBc h0 hsub
    (fun xx hx => hdec1 xx ((le_max_left _ _).trans hx)) hcurl hB.gauss hl hp hh
  have hka : kappa mu0 aa ll ≠ 0 := by
    have hpi := Real.pi_pos
    unfold kappa
    positivity
  rwa [multipole_constraint hmu ha hOm hJ hB hl hp hh hgg, mul_div_cancel_left₀ _ hka]

end DynamoLaws
