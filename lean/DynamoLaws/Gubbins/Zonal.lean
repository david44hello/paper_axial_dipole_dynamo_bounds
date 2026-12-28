-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Defs

/-!
# Zonal multipoles on axisymmetric conductors
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient

private lemma e3_ext {xx yy : E3} (h0 : xx 0 = yy 0) (h1 : xx 1 = yy 1) (h2 : xx 2 = yy 2) :
    xx = yy := by
  ext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨_ + 3, h⟩ => omega

private lemma e3_add_apply (xx yy : E3) (i : Fin 3) : (xx + yy) i = xx i + yy i := rfl

private lemma e3_smul_apply (c : ℝ) (xx : E3) (i : Fin 3) : (c • xx) i = c * xx i := rfl

private lemma e3_zero_apply (i : Fin 3) : (0 : E3) i = 0 := rfl

private lemma rotZ_0 (tt : ℝ) (xx : E3) :
    rotZ tt xx 0 = Real.cos tt * xx 0 - Real.sin tt * xx 1 := rfl

private lemma rotZ_1 (tt : ℝ) (xx : E3) :
    rotZ tt xx 1 = Real.sin tt * xx 0 + Real.cos tt * xx 1 := rfl

private lemma rotZ_2 (tt : ℝ) (xx : E3) : rotZ tt xx 2 = xx 2 := rfl

private lemma cross_0 (aa bb : E3) : cross aa bb 0 = aa 1 * bb 2 - aa 2 * bb 1 := rfl

private lemma cross_1 (aa bb : E3) : cross aa bb 1 = aa 2 * bb 0 - aa 0 * bb 2 := rfl

private lemma cross_2 (aa bb : E3) : cross aa bb 2 = aa 0 * bb 1 - aa 1 * bb 0 := rfl

private lemma basisVec_apply (i j : Fin 3) : basisVec i j = if j = i then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

private lemma azimuthal_0 (xx : E3) : azimuthal xx 0 = -xx 1 := by
  change (basisVec 2) 1 * xx 2 - (basisVec 2) 2 * xx 1 = -xx 1
  simp [basisVec_apply]

private lemma azimuthal_1 (xx : E3) : azimuthal xx 1 = xx 0 := by
  change (basisVec 2) 2 * xx 0 - (basisVec 2) 0 * xx 2 = xx 0
  simp [basisVec_apply]

private lemma azimuthal_2 (xx : E3) : azimuthal xx 2 = 0 := by
  change (basisVec 2) 0 * xx 1 - (basisVec 2) 1 * xx 0 = 0
  simp [basisVec_apply]

private lemma real_inner_mul (a b : ℝ) : ⟪a, b⟫ = a * b := by
  have h1 : ⟪(1 : ℝ), (1 : ℝ)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  calc ⟪a, b⟫ = ⟪a • (1 : ℝ), b • (1 : ℝ)⟫ := by simp
    _ = a * ⟪(1 : ℝ), b • (1 : ℝ)⟫ := by rw [real_inner_smul_left]
    _ = a * ⟪b • (1 : ℝ), (1 : ℝ)⟫ := by rw [real_inner_comm]
    _ = a * (b * ⟪(1 : ℝ), (1 : ℝ)⟫) := by rw [real_inner_smul_left]
    _ = a * b := by rw [h1, mul_one]

private lemma inner_e3 (xx yy : E3) :
    ⟪xx, yy⟫ = xx 0 * yy 0 + xx 1 * yy 1 + xx 2 * yy 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [real_inner_mul]

private lemma norm_sq_e3 (xx : E3) :
    ‖xx‖ ^ 2 = xx 0 ^ 2 + xx 1 ^ 2 + xx 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e3]
  ring

private lemma e3_decomp (xx : E3) :
    xx = xx 0 • basisVec 0 + xx 1 • basisVec 1 + xx 2 • basisVec 2 := by
  apply e3_ext <;> simp [e3_add_apply, e3_smul_apply, basisVec_apply]

private lemma coord_eq_inner (i : Fin 3) (xx : E3) : xx i = ⟪basisVec i, xx⟫ := by
  rw [inner_e3]
  match i with
  | ⟨0, _⟩ => simp [basisVec_apply]
  | ⟨1, _⟩ => simp [basisVec_apply]
  | ⟨2, _⟩ => simp [basisVec_apply]
  | ⟨_ + 3, h⟩ => omega

private lemma rotZ_zero (xx : E3) : rotZ 0 xx = xx := by
  apply e3_ext <;> simp [rotZ_0, rotZ_1, rotZ_2]

private lemma rotZ_two_pi (xx : E3) : rotZ (2 * Real.pi) xx = xx := by
  apply e3_ext <;> simp [rotZ_0, rotZ_1, rotZ_2, Real.cos_two_pi, Real.sin_two_pi]

private lemma rotZ_add (ss tt : ℝ) (xx : E3) : rotZ (ss + tt) xx = rotZ ss (rotZ tt xx) := by
  apply e3_ext
  · simp only [rotZ_0, rotZ_1, Real.cos_add, Real.sin_add]; ring
  · simp only [rotZ_0, rotZ_1, Real.cos_add, Real.sin_add]; ring
  · simp only [rotZ_2]

private lemma rotZ_add_vec (tt : ℝ) (xx yy : E3) :
    rotZ tt (xx + yy) = rotZ tt xx + rotZ tt yy := by
  apply e3_ext <;> simp only [rotZ_0, rotZ_1, rotZ_2, e3_add_apply] <;> ring

private lemma rotZ_smul (tt c : ℝ) (xx : E3) : rotZ tt (c • xx) = c • rotZ tt xx := by
  apply e3_ext <;> simp only [rotZ_0, rotZ_1, rotZ_2, e3_smul_apply] <;> ring

private lemma inner_rotZ (tt : ℝ) (xx yy : E3) : ⟪rotZ tt xx, rotZ tt yy⟫ = ⟪xx, yy⟫ := by
  rw [inner_e3, inner_e3, rotZ_0, rotZ_1, rotZ_2, rotZ_0, rotZ_1, rotZ_2]
  linear_combination (xx 0 * yy 0 + xx 1 * yy 1) * Real.sin_sq_add_cos_sq tt

private lemma azimuthal_rotZ (tt : ℝ) (xx : E3) :
    azimuthal (rotZ tt xx) = rotZ tt (azimuthal xx) := by
  apply e3_ext <;> simp only [azimuthal_0, azimuthal_1, azimuthal_2, rotZ_0, rotZ_1, rotZ_2] <;> ring

private lemma cross_rotZ (tt : ℝ) (aa bb : E3) :
    cross (rotZ tt aa) (rotZ tt bb) = rotZ tt (cross aa bb) := by
  apply e3_ext
  · simp only [cross_0, cross_1, cross_2, rotZ_0, rotZ_1, rotZ_2]; ring
  · simp only [cross_0, cross_1, cross_2, rotZ_0, rotZ_1, rotZ_2]; ring
  · simp only [cross_0, cross_1, cross_2, rotZ_0, rotZ_1, rotZ_2]
    linear_combination (aa 0 * bb 1 - aa 1 * bb 0) * Real.sin_sq_add_cos_sq tt

private lemma norm_azimuthal_sq (xx : E3) : ‖azimuthal xx‖ ^ 2 = xx 0 ^ 2 + xx 1 ^ 2 := by
  rw [norm_sq_e3, azimuthal_0, azimuthal_1, azimuthal_2]
  ring

private lemma norm_azimuthal_rotZ (tt : ℝ) (xx : E3) :
    ‖azimuthal (rotZ tt xx)‖ = ‖azimuthal xx‖ := by
  rw [azimuthal_rotZ, norm_rotZ]

private lemma continuous_coord (i : Fin 3) : Continuous (fun xx : E3 => xx i) := by
  have h : (fun xx : E3 => xx i) = fun xx => ⟪basisVec i, xx⟫ := funext (coord_eq_inner i)
  rw [h]
  exact continuous_const.inner continuous_id

private lemma continuous_rotZ : Continuous (fun p : ℝ × E3 => rotZ p.1 p.2) := by
  have h : (fun p : ℝ × E3 => rotZ p.1 p.2) = fun p =>
      (Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1) • basisVec 0 +
      (Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1) • basisVec 1 +
      p.2 2 • basisVec 2 := by
    funext p
    rw [e3_decomp (rotZ p.1 p.2), rotZ_0, rotZ_1, rotZ_2]
  rw [h]
  have hc0 : Continuous (fun p : ℝ × E3 => p.2 0) := (continuous_coord 0).comp continuous_snd
  have hc1 : Continuous (fun p : ℝ × E3 => p.2 1) := (continuous_coord 1).comp continuous_snd
  have hc2 : Continuous (fun p : ℝ × E3 => p.2 2) := (continuous_coord 2).comp continuous_snd
  have hcos : Continuous (fun p : ℝ × E3 => Real.cos p.1) := Real.continuous_cos.comp continuous_fst
  have hsin : Continuous (fun p : ℝ × E3 => Real.sin p.1) := Real.continuous_sin.comp continuous_fst
  exact ((((hcos.mul hc0).sub (hsin.mul hc1)).smul continuous_const).add
    (((hsin.mul hc0).add (hcos.mul hc1)).smul continuous_const)).add
    (hc2.smul continuous_const)

private lemma continuous_azimuthal : Continuous azimuthal := by
  have h : azimuthal = fun xx => (-xx 1) • basisVec 0 + xx 0 • basisVec 1 := by
    funext xx
    apply e3_ext <;> simp [azimuthal_0, azimuthal_1, azimuthal_2, e3_add_apply, e3_smul_apply,
      basisVec_apply]
  rw [h]
  exact ((continuous_coord 1).neg.smul continuous_const).add
    ((continuous_coord 0).smul continuous_const)

private lemma continuous_cross {X : Type*} [TopologicalSpace X] {f g : X → E3}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => cross (f x) (g x)) := by
  have h : (fun x => cross (f x) (g x)) = fun x =>
      (f x 1 * g x 2 - f x 2 * g x 1) • basisVec 0 +
      (f x 2 * g x 0 - f x 0 * g x 2) • basisVec 1 +
      (f x 0 * g x 1 - f x 1 * g x 0) • basisVec 2 := by
    funext x
    rw [e3_decomp (cross (f x) (g x)), cross_0, cross_1, cross_2]
  rw [h]
  have hf0 := (continuous_coord 0).comp hf
  have hf1 := (continuous_coord 1).comp hf
  have hf2 := (continuous_coord 2).comp hf
  have hg0 := (continuous_coord 0).comp hg
  have hg1 := (continuous_coord 1).comp hg
  have hg2 := (continuous_coord 2).comp hg
  exact ((((hf1.mul hg2).sub (hf2.mul hg1)).smul continuous_const).add
    (((hf2.mul hg0).sub (hf0.mul hg2)).smul continuous_const)).add
    (((hf0.mul hg1).sub (hf1.mul hg0)).smul continuous_const)

private lemma continuous_gradient {ph : E3 → ℝ} (hph : ContDiff ℝ 1 ph) :
    Continuous (fun xx => ∇ ph xx) := by
  have h : (fun xx => ∇ ph xx) = fun xx => (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ ph xx) :=
    rfl
  rw [h]
  exact (InnerProductSpace.toDual ℝ E3).symm.continuous.comp (hph.continuous_fderiv (by simp))

private lemma contDiff_realPoly (pp : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ 1 (realPoly pp) := by
  have hci : ∀ i : Fin 3, ContDiff ℝ 1 (fun xx : E3 => xx i) := by
    intro i
    let L : E3 →L[ℝ] ℝ :=
      { toFun := fun xx => xx i
        map_add' := fun _ _ => rfl
        map_smul' := fun c x => by simp [e3_smul_apply]
        cont := continuous_coord i }
    exact L.contDiff
  have hC : ∀ a : ℝ, ContDiff ℝ 1 (realPoly (MvPolynomial.C a)) := by
    intro a
    have : realPoly (MvPolynomial.C a) = fun _ => a := by
      funext xx; simp [realPoly]
    rw [this]
    exact contDiff_const
  have hadd : ∀ p q : MvPolynomial (Fin 3) ℝ,
      ContDiff ℝ 1 (realPoly p) → ContDiff ℝ 1 (realPoly q) →
      ContDiff ℝ 1 (realPoly (p + q)) := by
    intro p q hp hq
    have : realPoly (p + q) = fun xx => realPoly p xx + realPoly q xx := by
      funext xx; simp [realPoly]
    rw [this]
    exact hp.add hq
  have hmul_X : ∀ (p : MvPolynomial (Fin 3) ℝ) (i : Fin 3),
      ContDiff ℝ 1 (realPoly p) → ContDiff ℝ 1 (realPoly (p * MvPolynomial.X i)) := by
    intro p i hp
    have : realPoly (p * MvPolynomial.X i) = fun xx => realPoly p xx * xx i := by
      funext xx; simp [realPoly]
    rw [this]
    exact hp.mul (hci i)
  induction pp using MvPolynomial.induction_on
  · intros; exact hC _
  · intros; exact hadd _ _ ‹_› ‹_›
  · intros; exact hmul_X _ _ ‹_›

private lemma continuous_toroidal (pp : MvPolynomial (Fin 3) ℝ) :
    Continuous (toroidal pp) :=
  continuous_cross (continuous_gradient (contDiff_realPoly pp)) continuous_id

private lemma hasDerivAt_rotZ (xx : E3) (tt : ℝ) :
    HasDerivAt (fun s => rotZ s xx) (azimuthal (rotZ tt xx)) tt := by
  have hrot : (fun s => rotZ s xx) = fun s =>
      (Real.cos s * xx 0 - Real.sin s * xx 1) • basisVec 0 +
      (Real.sin s * xx 0 + Real.cos s * xx 1) • basisVec 1 +
      xx 2 • basisVec 2 := by
    funext s
    rw [e3_decomp (rotZ s xx), rotZ_0, rotZ_1, rotZ_2]
  rw [hrot]
  have h0 : HasDerivAt (fun s => Real.cos s * xx 0 - Real.sin s * xx 1)
      (-Real.sin tt * xx 0 - Real.cos tt * xx 1) tt :=
    ((Real.hasDerivAt_cos tt).mul_const (xx 0)).fun_sub
      ((Real.hasDerivAt_sin tt).mul_const (xx 1))
  have h1 : HasDerivAt (fun s => Real.sin s * xx 0 + Real.cos s * xx 1)
      (Real.cos tt * xx 0 + -Real.sin tt * xx 1) tt :=
    ((Real.hasDerivAt_sin tt).mul_const (xx 0)).fun_add
      ((Real.hasDerivAt_cos tt).mul_const (xx 1))
  have h2 : HasDerivAt (fun _ : ℝ => xx 2 • basisVec 2) 0 tt :=
    hasDerivAt_const tt (xx 2 • basisVec 2)
  have hall := ((h0.smul_const (basisVec 0)).fun_add (h1.smul_const (basisVec 1))).fun_add h2
  have hval : (-Real.sin tt * xx 0 - Real.cos tt * xx 1) • basisVec 0 +
      (Real.cos tt * xx 0 + -Real.sin tt * xx 1) • basisVec 1 + 0 = azimuthal (rotZ tt xx) := by
    apply e3_ext
    · simp [e3_add_apply, e3_smul_apply, e3_zero_apply, basisVec_apply, azimuthal_0, rotZ_1] <;>
        ring
    · simp [e3_add_apply, e3_smul_apply, e3_zero_apply, basisVec_apply, azimuthal_1, rotZ_0] <;>
        ring
    · simp [e3_add_apply, e3_smul_apply, e3_zero_apply, basisVec_apply, azimuthal_2]
  rwa [hval] at hall

private lemma toDual_apply_e3 (v w : E3) : (InnerProductSpace.toDual ℝ E3 v) w = ⟪v, w⟫ := by
  simp

private lemma hasDerivAt_comp_rotZ {ph : E3 → ℝ} (hph : ContDiff ℝ 1 ph) (xx : E3) (tt : ℝ) :
    HasDerivAt (fun s => ph (rotZ s xx))
      ⟪azimuthal (rotZ tt xx), ∇ ph (rotZ tt xx)⟫ tt := by
  have hgrad : HasGradientAt ph (∇ ph (rotZ tt xx)) (rotZ tt xx) :=
    (hph.differentiable one_ne_zero (rotZ tt xx)).hasGradientAt
  have hfderiv : HasFDerivAt ph ((InnerProductSpace.toDual ℝ E3) (∇ ph (rotZ tt xx)))
      (rotZ tt xx) :=
    hasGradientAt_iff_hasFDerivAt.1 hgrad
  have hcomp := hfderiv.comp_hasDerivAt tt (hasDerivAt_rotZ xx tt)
  rw [toDual_apply_e3, real_inner_comm] at hcomp
  exact hcomp

private lemma det_rotZ (tt : ℝ) :
    LinearMap.det
      ({ toFun := rotZ tt
         map_add' := rotZ_add_vec tt
         map_smul' := fun c x => by simp only [RingHom.id_apply, rotZ_smul] } : E3 →ₗ[ℝ] E3)
    = 1 := by
  let L : E3 →ₗ[ℝ] E3 :=
    { toFun := rotZ tt
      map_add' := rotZ_add_vec tt
      map_smul' := fun c x => by simp only [RingHom.id_apply, rotZ_smul] }
  let e : E3 ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun xx i => xx i
      invFun := fun ff => !₂[ff 0, ff 1, ff 2]
      left_inv := fun xx => e3_ext rfl rfl rfl
      right_inv := fun ff => by
        ext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl
        | ⟨_ + 3, h⟩ => omega
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b : Module.Basis (Fin 3) ℝ E3 := Module.Basis.ofEquivFun e
  have hrep : ∀ (x : E3) (i : Fin 3), b.repr x i = x i := fun x i => by
    simp [b, e]; rfl
  have hb00 : b 0 0 = 1 := by rw [← hrep, Module.Basis.repr_self]; simp
  have hb01 : b 0 1 = 0 := by rw [← hrep, Module.Basis.repr_self]; simp
  have hb02 : b 0 2 = 0 := by rw [← hrep, Module.Basis.repr_self]; simp
  have hb10 : b 1 0 = 0 := by rw [← hrep, Module.Basis.repr_self]; simp
  have hb11 : b 1 1 = 1 := by rw [← hrep, Module.Basis.repr_self]; simp
  have hb12 : b 1 2 = 0 := by rw [← hrep, Module.Basis.repr_self]; simp
  have hb20 : b 2 0 = 0 := by rw [← hrep, Module.Basis.repr_self]; simp
  have hb21 : b 2 1 = 0 := by rw [← hrep, Module.Basis.repr_self]; simp
  have hb22 : b 2 2 = 1 := by rw [← hrep, Module.Basis.repr_self]; simp
  rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, hrep, L, LinearMap.coe_mk, AddHom.coe_mk,
    rotZ_0, rotZ_1, rotZ_2, hb00, hb01, hb02, hb10, hb11, hb12, hb20, hb21, hb22]
  linear_combination Real.sin_sq_add_cos_sq tt

private lemma measurePreserving_rotZ (tt : ℝ) :
    MeasurePreserving (rotZ tt) (volume : Measure E3) (volume : Measure E3) := by
  let Linv : E3 →ₗ[ℝ] E3 :=
    { toFun := rotZ (-tt)
      map_add' := rotZ_add_vec (-tt)
      map_smul' := fun c x => by simp only [RingHom.id_apply, rotZ_smul] }
  have hdet : LinearMap.det Linv = 1 := det_rotZ (-tt)
  have hmeas : Measurable (rotZ tt) :=
    (continuous_rotZ.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  have hpre : rotZ tt ⁻¹' s = Linv '' s := by
    ext xx
    constructor
    · intro hx
      exact ⟨rotZ tt xx, hx, by
        change rotZ (-tt) (rotZ tt xx) = xx
        rw [← rotZ_add, neg_add_cancel, rotZ_zero]⟩
    · rintro ⟨yy, hy, rfl⟩
      change rotZ tt (rotZ (-tt) yy) ∈ s
      rwa [← rotZ_add, add_neg_cancel, rotZ_zero]
  rw [hpre, Measure.addHaar_image_linearMap (volume : Measure E3) Linv s, hdet]
  simp

private lemma setIntegral_rotZ {Om : Set E3} (hOm : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) (tt : ℝ) (FF : E3 → ℝ) :
    ∫ xx in Om, FF (rotZ tt xx) = ∫ xx in Om, FF xx := by
  let h : E3 ≃ₜ E3 :=
    { toFun := rotZ tt
      invFun := rotZ (-tt)
      left_inv := fun xx => by rw [← rotZ_add, neg_add_cancel, rotZ_zero]
      right_inv := fun xx => by rw [← rotZ_add, add_neg_cancel, rotZ_zero]
      continuous_toFun := continuous_rotZ.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := continuous_rotZ.comp (continuous_const.prodMk continuous_id) }
  rw [← integral_indicator hOm, ← integral_indicator hOm]
  have hind : Om.indicator (fun xx => FF (rotZ tt xx)) = fun xx => Om.indicator FF (rotZ tt xx) := by
    funext xx
    simp only [Set.indicator]
    by_cases hx : xx ∈ Om
    · have hx' : rotZ tt xx ∈ Om := (hax tt xx).2 hx
      simp [hx, hx']
    · have hx' : rotZ tt xx ∉ Om := fun h => hx ((hax tt xx).1 h)
      simp [hx, hx']
  rw [hind]
  exact (measurePreserving_rotZ tt).integral_comp h.measurableEmbedding (Om.indicator FF)

private lemma integral_eq_zero_of_rotZ_deriv {Om : Set E3} (hOm : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {ph : E3 → ℝ} (hph : ContDiff ℝ 1 ph)
    {FF : E3 → ℝ}
    (hFprod : Integrable (fun p : ℝ × E3 => FF (rotZ p.1 p.2))
      (((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))).prod
        ((volume : Measure E3).restrict Om)))
    (hFae : ∀ᵐ xx ∂((volume : Measure E3).restrict Om), ∃ a : ℝ, ∀ tt : ℝ,
      FF (rotZ tt xx) = a * ⟪azimuthal (rotZ tt xx), ∇ ph (rotZ tt xx)⟫) :
    ∫ xx in Om, FF xx = 0 := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hswap : ∫ tt in Ioc (0 : ℝ) (2 * Real.pi), (∫ xx in Om, FF (rotZ tt xx)) =
      ∫ xx in Om, (∫ tt in Ioc (0 : ℝ) (2 * Real.pi), FF (rotZ tt xx)) :=
    MeasureTheory.integral_integral_swap hFprod
  have hlhs : ∫ tt in Ioc (0 : ℝ) (2 * Real.pi), (∫ xx in Om, FF (rotZ tt xx)) =
      (2 * Real.pi) * (∫ xx in Om, FF xx) := by
    have heq : (fun tt => ∫ xx in Om, FF (rotZ tt xx)) = fun _ => ∫ xx in Om, FF xx :=
      funext fun tt => setIntegral_rotZ hOm hax tt FF
    rw [heq, setIntegral_const, smul_eq_mul]
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal h2pi_pos.le]
    left
    positivity
  have hrhs : ∫ xx in Om, (∫ tt in Ioc (0 : ℝ) (2 * Real.pi), FF (rotZ tt xx)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hFae] with xx ⟨a, ha⟩
    rw [← intervalIntegral.integral_of_le h2pi_pos.le]
    have hderiv : ∀ tt ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s => a * ph (rotZ s xx)) (FF (rotZ tt xx)) tt := by
      intro tt _
      rw [ha tt]
      exact (hasDerivAt_comp_rotZ hph xx tt).const_mul a
    have hint : IntervalIntegrable (fun tt => FF (rotZ tt xx)) volume 0 (2 * Real.pi) := by
      have hcont : Continuous (fun tt => FF (rotZ tt xx)) := by
        have heq : (fun tt => FF (rotZ tt xx)) =
            fun tt => a * ⟪azimuthal (rotZ tt xx), ∇ ph (rotZ tt xx)⟫ :=
          funext ha
        rw [heq]
        have hrot_cont : Continuous (fun tt => rotZ tt xx) :=
          continuous_rotZ.comp (continuous_id.prodMk continuous_const)
        exact continuous_const.mul
          ((continuous_azimuthal.comp hrot_cont).inner
            ((continuous_gradient hph).comp hrot_cont))
      exact hcont.intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      rotZ_two_pi, rotZ_zero, sub_self]
    rfl
  have hmul : (2 * Real.pi) * (∫ xx in Om, FF xx) = 0 := by
    rw [← hlhs, hswap, hrhs]
  exact (mul_eq_zero.mp hmul).resolve_left h2pi_pos.ne'

private lemma gradient_realPoly_rotZ {pp : MvPolynomial (Fin 3) ℝ}
    (hz : ∀ tt : ℝ, ∀ xx, realPoly pp (rotZ tt xx) = realPoly pp xx) (tt : ℝ) (xx : E3) :
    ∇ (realPoly pp) (rotZ tt xx) = rotZ tt (∇ (realPoly pp) xx) := by
  let L : E3 →L[ℝ] E3 :=
    { toFun := rotZ tt
      map_add' := rotZ_add_vec tt
      map_smul' := fun c y => by simp only [RingHom.id_apply, rotZ_smul]
      cont := continuous_rotZ.comp (continuous_const.prodMk continuous_id) }
  have hf := (contDiff_realPoly pp).differentiable one_ne_zero
  have h1 : HasFDerivAt (realPoly pp)
      ((InnerProductSpace.toDual ℝ E3) (∇ (realPoly pp) (rotZ tt xx))) (rotZ tt xx) :=
    hasGradientAt_iff_hasFDerivAt.1 (hf (rotZ tt xx)).hasGradientAt
  have h2 : HasFDerivAt (realPoly pp)
      ((InnerProductSpace.toDual ℝ E3) (∇ (realPoly pp) xx)) xx :=
    hasGradientAt_iff_hasFDerivAt.1 (hf xx).hasGradientAt
  have hcomp : HasFDerivAt (fun y => realPoly pp (rotZ tt y))
      (((InnerProductSpace.toDual ℝ E3) (∇ (realPoly pp) (rotZ tt xx))).comp L) xx :=
    h1.comp xx L.hasFDerivAt
  have heq : (fun y => realPoly pp (rotZ tt y)) = realPoly pp :=
    funext fun y => hz tt y
  rw [heq] at hcomp
  have hderiv_eq := hcomp.unique h2
  have hinner : ∀ w : E3, ⟪∇ (realPoly pp) (rotZ tt xx), w⟫ =
      ⟪rotZ tt (∇ (realPoly pp) xx), w⟫ := by
    intro w
    have hv := congrArg (fun f : E3 →L[ℝ] ℝ => f (rotZ (-tt) w)) hderiv_eq
    simp only [ContinuousLinearMap.comp_apply, toDual_apply_e3] at hv
    have hLw : L (rotZ (-tt) w) = w := by
      change rotZ tt (rotZ (-tt) w) = w
      rw [← rotZ_add, add_neg_cancel, rotZ_zero]
    rw [hLw] at hv
    rw [hv, ← inner_rotZ tt (∇ (realPoly pp) xx) (rotZ (-tt) w)]
    rw [← rotZ_add, add_neg_cancel, rotZ_zero]
  have hdiff : ⟪∇ (realPoly pp) (rotZ tt xx) - rotZ tt (∇ (realPoly pp) xx),
      ∇ (realPoly pp) (rotZ tt xx) - rotZ tt (∇ (realPoly pp) xx)⟫ = 0 := by
    rw [inner_sub_left, hinner, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)

private lemma toroidal_rotZ {pp : MvPolynomial (Fin 3) ℝ}
    (hz : ∀ tt : ℝ, ∀ xx, realPoly pp (rotZ tt xx) = realPoly pp xx) (tt : ℝ) (xx : E3) :
    toroidal pp (rotZ tt xx) = rotZ tt (toroidal pp xx) := by
  simp only [toroidal, gradient_realPoly_rotZ hz, cross_rotZ]

private lemma inner_azimuthal_gradient_eq_zero {pp : MvPolynomial (Fin 3) ℝ}
    (hz : ∀ tt : ℝ, ∀ xx, realPoly pp (rotZ tt xx) = realPoly pp xx) (xx : E3) :
    ⟪azimuthal xx, ∇ (realPoly pp) xx⟫ = 0 := by
  have h1 : HasDerivAt (fun tt => realPoly pp (rotZ tt xx))
      ⟪azimuthal (rotZ 0 xx), ∇ (realPoly pp) (rotZ 0 xx)⟫ 0 :=
    hasDerivAt_comp_rotZ (contDiff_realPoly pp) xx 0
  rw [rotZ_zero] at h1
  have h2 : HasDerivAt (fun tt => realPoly pp (rotZ tt xx)) 0 0 := by
    have hconst : (fun tt => realPoly pp (rotZ tt xx)) = fun _ => realPoly pp xx :=
      funext fun tt => hz tt xx
    rw [hconst]
    exact hasDerivAt_const 0 (realPoly pp xx)
  exact h1.unique h2

private lemma toroidal_of_zonal_pointwise {pp : MvPolynomial (Fin 3) ℝ}
    (hz : ∀ tt : ℝ, ∀ xx, realPoly pp (rotZ tt xx) = realPoly pp xx) {xx : E3}
    (hk : azimuthal xx ≠ 0) :
    toroidal pp xx =
      (⟪toroidal pp xx, azimuthal xx⟫ / ‖azimuthal xx‖ ^ 2) • azimuthal xx := by
  have h01 : -xx 1 * (∇ (realPoly pp) xx) 0 + xx 0 * (∇ (realPoly pp) xx) 1 = 0 := by
    have h := inner_azimuthal_gradient_eq_zero hz xx
    rw [inner_e3, azimuthal_0, azimuthal_1, azimuthal_2] at h
    linarith
  have hd : xx 0 ^ 2 + xx 1 ^ 2 ≠ 0 := by
    rw [← norm_azimuthal_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hk)
  rw [norm_azimuthal_sq]
  apply e3_ext
  · rw [e3_smul_apply, toroidal, cross_0, inner_e3, cross_0, cross_1, cross_2,
      azimuthal_0, azimuthal_1, azimuthal_2, div_mul_eq_mul_div, eq_div_iff hd]
    linear_combination (xx 0 * xx 2) * h01
  · rw [e3_smul_apply, toroidal, cross_1, inner_e3, cross_0, cross_1, cross_2,
      azimuthal_0, azimuthal_1, azimuthal_2, div_mul_eq_mul_div, eq_div_iff hd]
    linear_combination (xx 1 * xx 2) * h01
  · rw [e3_smul_apply, toroidal, cross_2, azimuthal_2, mul_zero]
    linear_combination -h01

private lemma ae_azimuthal_ne_zero : ∀ᵐ xx : E3, azimuthal xx ≠ 0 := by
  let S : Submodule ℝ E3 :=
    { carrier := {xx : E3 | xx 0 = 0 ∧ xx 1 = 0}
      add_mem' := fun {a b} ha hb => by simp [e3_add_apply, ha.1, ha.2, hb.1, hb.2]
      zero_mem' := by simp [e3_zero_apply]
      smul_mem' := fun c {a} ha => by simp [e3_smul_apply, ha.1, ha.2] }
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : basisVec 0 ∈ S := by rw [htop]; trivial
    have h0 : basisVec 0 0 = 0 := hmem.1
    simp [basisVec_apply] at h0
  have hvol : (volume : Measure E3) (S : Set E3) = 0 :=
    Measure.addHaar_submodule volume S hne
  have hsub : {xx : E3 | ¬ azimuthal xx ≠ 0} ⊆ (S : Set E3) := by
    intro xx hx
    simp only [mem_setOf_eq, not_not] at hx
    refine ⟨?_, ?_⟩
    · simpa [azimuthal_1, e3_zero_apply] using congrArg (fun v : E3 => v 1) hx
    · have h0 := congrArg (fun v : E3 => v 0) hx
      simp only [azimuthal_0, e3_zero_apply, neg_eq_zero] at h0
      exact h0
  rw [ae_iff]
  exact measure_mono_null hsub hvol

/-- An azimuthal field with an axisymmetric coefficient is orthogonal to all gradients on an
axisymmetric set. -/
theorem integral_azimuthal_gradient {Om : Set E3} (hOm : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) (hb : Bornology.IsBounded Om) {cc : E3 → ℝ}
    (hc : IntegrableOn cc Om) (hcax : ∀ tt : ℝ, ∀ xx, cc (rotZ tt xx) = cc xx) {ph : E3 → ℝ}
    (hph : ContDiff ℝ 1 ph) :
    ∫ xx in Om, ⟪cc xx • azimuthal xx, ∇ ph xx⟫ = 0 := by
  let μt : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))
  let μx : Measure E3 := (volume : Measure E3).restrict Om
  let gg : E3 → ℝ := fun y => ⟪azimuthal y, ∇ ph y⟫
  have hgg_cont : Continuous gg := continuous_azimuthal.inner (continuous_gradient hph)
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : E3)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn hgg_cont.continuousOn
  let M' : ℝ := max M 0
  haveI : IsFiniteMeasure μt := ⟨by
    simp only [μt, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hdom : Integrable (fun p : ℝ × E3 => M' * ‖cc p.2‖) (μt.prod μx) := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μt := integrable_const 1
    have h2 : Integrable (fun xx : E3 => M' * ‖cc xx‖) μx := hc.norm.const_mul M'
    simpa using h1.mul_prod h2
  have hFprod : Integrable
      (fun p : ℝ × E3 => ⟪cc (rotZ p.1 p.2) • azimuthal (rotZ p.1 p.2), ∇ ph (rotZ p.1 p.2)⟫)
      (μt.prod μx) := by
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × E3 => ⟪cc (rotZ p.1 p.2) • azimuthal (rotZ p.1 p.2), ∇ ph (rotZ p.1 p.2)⟫)
        (μt.prod μx) := by
      have heq : (fun p : ℝ × E3 =>
            ⟪cc (rotZ p.1 p.2) • azimuthal (rotZ p.1 p.2), ∇ ph (rotZ p.1 p.2)⟫) =
          fun p => cc p.2 * gg (rotZ p.1 p.2) := by
        funext p; rw [real_inner_smul_left, hcax]
      rw [heq]
      exact (hc.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        (hgg_cont.comp continuous_rotZ).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hOm)] with p hp
    rw [real_inner_smul_left, hcax, norm_mul]
    have hnorm : ‖rotZ p.1 p.2‖ ≤ R := by
      rw [norm_rotZ]
      exact mem_closedBall_zero_iff.1 (hR hp)
    have hgg_le : ‖gg (rotZ p.1 p.2)‖ ≤ M' :=
      le_trans (hM (rotZ p.1 p.2) (mem_closedBall_zero_iff.2 hnorm)) (le_max_left _ _)
    calc ‖cc p.2‖ * ‖gg (rotZ p.1 p.2)‖ ≤ ‖cc p.2‖ * M' :=
          mul_le_mul_of_nonneg_left hgg_le (norm_nonneg _)
      _ = M' * ‖cc p.2‖ := mul_comm _ _
  have hFae : ∀ᵐ xx ∂μx, ∃ a : ℝ, ∀ tt : ℝ,
      ⟪cc (rotZ tt xx) • azimuthal (rotZ tt xx), ∇ ph (rotZ tt xx)⟫ =
        a * ⟪azimuthal (rotZ tt xx), ∇ ph (rotZ tt xx)⟫ :=
    Filter.Eventually.of_forall fun xx =>
      ⟨cc xx, fun tt => by rw [real_inner_smul_left, hcax]⟩
  exact integral_eq_zero_of_rotZ_deriv hOm hax hph hFprod hFae

/-- The toroidal field of a zonal polynomial is an axisymmetric multiple of the azimuthal field
away from the axis. -/
theorem toroidal_of_zonal {pp : MvPolynomial (Fin 3) ℝ}
    (hz : ∀ tt : ℝ, ∀ xx, realPoly pp (rotZ tt xx) = realPoly pp xx) :
    ∃ cc : E3 → ℝ, Measurable cc ∧ (∀ tt : ℝ, ∀ xx, cc (rotZ tt xx) = cc xx) ∧
      (∀ xx, |cc xx| * ‖azimuthal xx‖ ≤ ‖toroidal pp xx‖) ∧
      ∀ᵐ xx : E3, toroidal pp xx = cc xx • azimuthal xx := by
  refine ⟨fun xx => ⟪toroidal pp xx, azimuthal xx⟫ / ‖azimuthal xx‖ ^ 2, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_toroidal pp).inner continuous_azimuthal).measurable.div
      (continuous_azimuthal.norm.pow 2).measurable
  · intro tt xx
    simp only [toroidal_rotZ hz, azimuthal_rotZ, inner_rotZ, norm_rotZ]
  · intro xx
    by_cases hk : ‖azimuthal xx‖ = 0
    · simp [hk]
    · have hkpos : 0 < ‖azimuthal xx‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hk)
      calc |⟪toroidal pp xx, azimuthal xx⟫ / ‖azimuthal xx‖ ^ 2| * ‖azimuthal xx‖
          = |⟪toroidal pp xx, azimuthal xx⟫| / ‖azimuthal xx‖ ^ 2 * ‖azimuthal xx‖ := by
              rw [abs_div, abs_of_nonneg (sq_nonneg ‖azimuthal xx‖)]
        _ = |⟪toroidal pp xx, azimuthal xx⟫| / ‖azimuthal xx‖ := by
              rw [sq, div_mul_eq_div_div, div_mul_cancel₀ _ hk]
        _ ≤ (‖toroidal pp xx‖ * ‖azimuthal xx‖) / ‖azimuthal xx‖ :=
              div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) hkpos.le
        _ = ‖toroidal pp xx‖ := mul_div_cancel_right₀ _ hk
  · filter_upwards [ae_azimuthal_ne_zero] with xx hk
    exact toroidal_of_zonal_pointwise hz hk

/-- **Zonal attainment.** On an axisymmetric conductor with bounded axisymmetric conductivity the
weighted toroidal field `σ w` of a zonal multipole is itself divergence free with vanishing
normal component. -/
theorem integral_zonal_toroidal_gradient {Om : Set E3} (hOm : MeasurableSet Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) (hb : Bornology.IsBounded Om) {sg : E3 → ℝ}
    (hs : Measurable sg) {smax : ℝ} (hsb : ∀ xx ∈ Om, |sg xx| ≤ smax)
    (hsax : ∀ tt : ℝ, ∀ xx, sg (rotZ tt xx) = sg xx) {pp : MvPolynomial (Fin 3) ℝ}
    (hz : ∀ tt : ℝ, ∀ xx, realPoly pp (rotZ tt xx) = realPoly pp xx) {ph : E3 → ℝ}
    (hph : ContDiff ℝ 1 ph) :
    ∫ xx in Om, ⟪sg xx • toroidal pp xx, ∇ ph xx⟫ = 0 := by
  let μt : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))
  let μx : Measure E3 := (volume : Measure E3).restrict Om
  let gg : E3 → ℝ := fun y => ⟪toroidal pp y, ∇ ph y⟫
  have hgg_cont : Continuous gg :=
    (continuous_toroidal pp).inner (continuous_gradient hph)
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : E3)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn hgg_cont.continuousOn
  let M' : ℝ := max M 0
  let S' : ℝ := max smax 0
  have hOm_lt_top : (volume : Measure E3) Om < ⊤ :=
    lt_of_le_of_lt (measure_mono hR) (isCompact_closedBall (0 : E3) R).measure_lt_top
  haveI : IsFiniteMeasure μt := ⟨by
    simp only [μt, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure μx :=
    ⟨by simpa [μx, Measure.restrict_apply_univ] using hOm_lt_top⟩
  have hFprod : Integrable
      (fun p : ℝ × E3 => ⟪sg (rotZ p.1 p.2) • toroidal pp (rotZ p.1 p.2), ∇ ph (rotZ p.1 p.2)⟫)
      (μt.prod μx) := by
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × E3 => ⟪sg (rotZ p.1 p.2) • toroidal pp (rotZ p.1 p.2), ∇ ph (rotZ p.1 p.2)⟫)
        (μt.prod μx) := by
      have heq : (fun p : ℝ × E3 =>
            ⟪sg (rotZ p.1 p.2) • toroidal pp (rotZ p.1 p.2), ∇ ph (rotZ p.1 p.2)⟫) =
          fun p => sg p.2 * gg (rotZ p.1 p.2) := by
        funext p; rw [real_inner_smul_left, hsax]
      rw [heq]
      exact (hs.comp measurable_snd).aestronglyMeasurable.mul
        (hgg_cont.comp continuous_rotZ).aestronglyMeasurable
    refine (integrable_const (S' * M')).mono' hmeas ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hOm)] with p hp
    rw [real_inner_smul_left, hsax, norm_mul, Real.norm_eq_abs]
    have hnorm : ‖rotZ p.1 p.2‖ ≤ R := by
      rw [norm_rotZ]
      exact mem_closedBall_zero_iff.1 (hR hp)
    have hgg_le : ‖gg (rotZ p.1 p.2)‖ ≤ M' :=
      le_trans (hM (rotZ p.1 p.2) (mem_closedBall_zero_iff.2 hnorm)) (le_max_left _ _)
    have hsg_le : |sg p.2| ≤ S' := le_trans (hsb p.2 hp) (le_max_left _ _)
    exact mul_le_mul hsg_le hgg_le (norm_nonneg _) (le_max_right _ _)
  have hFae : ∀ᵐ xx ∂μx, ∃ a : ℝ, ∀ tt : ℝ,
      ⟪sg (rotZ tt xx) • toroidal pp (rotZ tt xx), ∇ ph (rotZ tt xx)⟫ =
        a * ⟪azimuthal (rotZ tt xx), ∇ ph (rotZ tt xx)⟫ := by
    filter_upwards [ae_restrict_of_ae ae_azimuthal_ne_zero] with xx hk
    refine ⟨sg xx * (⟪toroidal pp xx, azimuthal xx⟫ / ‖azimuthal xx‖ ^ 2), fun tt => ?_⟩
    have hkt : azimuthal (rotZ tt xx) ≠ 0 := by
      intro h0
      apply hk
      rw [← norm_eq_zero, ← norm_azimuthal_rotZ tt xx, h0, norm_zero]
    rw [toroidal_of_zonal_pointwise hz hkt, toroidal_rotZ hz, azimuthal_rotZ,
      inner_rotZ, norm_rotZ, ← azimuthal_rotZ, hsax, real_inner_smul_left,
      real_inner_smul_left, mul_assoc]
  exact integral_eq_zero_of_rotZ_deriv hOm hax hph hFprod hFae

end DynamoLaws
