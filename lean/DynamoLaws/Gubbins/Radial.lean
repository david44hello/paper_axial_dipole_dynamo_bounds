-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Defs

/-!
# Radially weighted toroidal fields carry no divergence
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient

private lemma inner_e3 (aa bb : E3) :
    ⟪aa, bb⟫ = aa 0 * bb 0 + aa 1 * bb 1 + aa 2 * bb 2 := by
  have hreal : ∀ a b : ℝ, ⟪a, b⟫ = a * b := by
    intro a b
    calc ⟪a, b⟫ = ⟪a • (1 : ℝ), b • (1 : ℝ)⟫ := by simp
      _ = a * (b * ⟪(1 : ℝ), (1 : ℝ)⟫) := by
        rw [real_inner_smul_left, real_inner_comm, real_inner_smul_left]
      _ = a * b := by rw [real_inner_self_eq_norm_sq]; simp
  rw [PiLp.inner_apply, Fin.sum_univ_three, hreal, hreal, hreal]

private lemma continuous_coord (kk : Fin 3) : Continuous (fun xx : E3 => xx kk) := by
  have h : (fun xx : E3 => xx kk) = ⇑(EuclideanSpace.proj kk) := by
    ext y; simp
  rw [h]
  exact (EuclideanSpace.proj kk).continuous

private lemma continuous_vec3 {α : Type*} [TopologicalSpace α] {g0 g1 g2 : α → ℝ}
    (h0 : Continuous g0) (h1 : Continuous g1) (h2 : Continuous g2) :
    Continuous (fun a => (!₂[g0 a, g1 a, g2 a] : E3)) := by
  have heq : (fun a => (!₂[g0 a, g1 a, g2 a] : E3)) =
      fun a => g0 a • basisVec 0 + g1 a • basisVec 1 + g2 a • basisVec 2 := by
    funext a; ext k; fin_cases k <;> simp [basisVec]
  rw [heq]
  exact ((h0.smul continuous_const).add (h1.smul continuous_const)).add (h2.smul continuous_const)

private lemma hasDerivAt_vec3 {g0 g1 g2 : ℝ → ℝ} {d0 d1 d2 t : ℝ}
    (h0 : HasDerivAt g0 d0 t) (h1 : HasDerivAt g1 d1 t) (h2 : HasDerivAt g2 d2 t) :
    HasDerivAt (fun s => (!₂[g0 s, g1 s, g2 s] : E3)) (!₂[d0, d1, d2] : E3) t := by
  have heq : (fun s => (!₂[g0 s, g1 s, g2 s] : E3)) =
      fun s => g0 s • basisVec 0 + g1 s • basisVec 1 + g2 s • basisVec 2 := by
    funext s; ext k; fin_cases k <;> simp [basisVec]
  have hd : (!₂[d0, d1, d2] : E3) = d0 • basisVec 0 + d1 • basisVec 1 + d2 • basisVec 2 := by
    ext k; fin_cases k <;> simp [basisVec]
  rw [heq, hd]
  exact ((h0.smul_const (basisVec 0)).fun_add (h1.smul_const (basisVec 1))).fun_add
    (h2.smul_const (basisVec 2))

private lemma cross_smul_right (aa bb : E3) (cc : ℝ) :
    cross aa (cc • bb) = cc • cross aa bb := by
  ext k; fin_cases k <;> simp [cross] <;> ring

private def rotDR (ii : Fin 3) (ff : E3 → ℝ) (xx : E3) : ℝ :=
  fderiv ℝ ff xx (cross (basisVec ii) xx)

private lemma continuous_rotDR (ii : Fin 3) {ff : E3 → ℝ} (hff : ContDiff ℝ 1 ff) :
    Continuous (rotDR ii ff) := by
  unfold rotDR
  have hcross : Continuous (fun xx : E3 => cross (basisVec ii) xx) := by
    unfold cross
    exact continuous_vec3
      ((continuous_const.mul (continuous_coord 2)).sub
        (continuous_const.mul (continuous_coord 1)))
      ((continuous_const.mul (continuous_coord 0)).sub
        (continuous_const.mul (continuous_coord 2)))
      ((continuous_const.mul (continuous_coord 1)).sub
        (continuous_const.mul (continuous_coord 0)))
  exact (hff.continuous_fderiv one_ne_zero).clm_apply hcross

private lemma rotDR_mul (ii : Fin 3) {ff gg : E3 → ℝ} {xx : E3}
    (hf : DifferentiableAt ℝ ff xx) (hg : DifferentiableAt ℝ gg xx) :
    rotDR ii (fun x => ff x * gg x) xx =
      ff xx * rotDR ii gg xx + gg xx * rotDR ii ff xx := by
  unfold rotDR
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp

private lemma fderiv_eq_inner_gradient {ph : E3 → ℝ} {xx : E3} (hd : DifferentiableAt ℝ ph xx)
    (vv : E3) : fderiv ℝ ph xx vv = ⟪vv, ∇ ph xx⟫ := by
  have hf : HasFDerivAt ph (InnerProductSpace.toDual ℝ E3 (∇ ph xx)) xx :=
    hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt
  rw [hf.fderiv, real_inner_comm]
  simp

private lemma continuous_gradient_of_contDiff {ph : E3 → ℝ} (hph : ContDiff ℝ 1 ph) :
    Continuous (fun xx => ∇ ph xx) := by
  have hfd : Continuous (fderiv ℝ ph) := hph.continuous_fderiv one_ne_zero
  have heq : (fun xx => ∇ ph xx) =
      fun xx => (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ ph xx) := by
    funext xx
    have hf : HasFDerivAt ph (InnerProductSpace.toDual ℝ E3 (∇ ph xx)) xx :=
      hasGradientAt_iff_hasFDerivAt.mp (hph.differentiable one_ne_zero xx).hasGradientAt
    rw [hf.fderiv]
    exact ((InnerProductSpace.toDual ℝ E3).symm_apply_apply (∇ ph xx)).symm
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E3).symm.continuous.comp hfd

private lemma contDiff_realPoly (pp : MvPolynomial (Fin 3) ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (realPoly pp) := by
  induction pp using MvPolynomial.induction_on
  · rename_i a
    have h : realPoly (MvPolynomial.C a) = fun _ => a := by ext y; simp [realPoly]
    rw [h]; exact contDiff_const
  · rename_i p q hp hq
    have h : realPoly (p + q) = fun y => realPoly p y + realPoly q y := by ext y; simp [realPoly]
    rw [h]; exact hp.add hq
  · rename_i p k hp
    have h : realPoly (p * MvPolynomial.X k) =
        fun y => realPoly p y * (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) y := by
      ext y; simp [realPoly]
    rw [h]
    exact hp.mul (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff

private lemma hasFDerivAt_realPoly (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) :
    HasFDerivAt (realPoly pp)
      (∑ ii : Fin 3, realPoly (MvPolynomial.pderiv ii pp) xx •
        (EuclideanSpace.proj ii : E3 →L[ℝ] ℝ)) xx := by
  induction pp using MvPolynomial.induction_on
  · rename_i a
    have hc : realPoly (MvPolynomial.C a) = fun _ => a := by ext y; simp [realPoly]
    have h0 : (∑ ii : Fin 3, realPoly (MvPolynomial.pderiv ii (MvPolynomial.C a)) xx •
        (EuclideanSpace.proj ii : E3 →L[ℝ] ℝ)) = 0 := by
      simp [MvPolynomial.pderiv_C, realPoly]
    rw [hc, h0]
    exact hasFDerivAt_const a xx
  · rename_i p q hp hq
    have hadd : realPoly (p + q) = fun y => realPoly p y + realPoly q y := by
      ext y; simp [realPoly]
    rw [hadd]
    convert hp.fun_add hq using 1
    ext v
    simp [Fin.sum_univ_three, realPoly]
    ring
  · rename_i p k hp
    have hmul : realPoly (p * MvPolynomial.X k) =
        fun y => realPoly p y * realPoly (MvPolynomial.X k) y := by
      ext y; simp [realPoly]
    have hX : HasFDerivAt (realPoly (MvPolynomial.X k))
        (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) xx := by
      have h : realPoly (MvPolynomial.X k) = ⇑(EuclideanSpace.proj k : E3 →L[ℝ] ℝ) := by
        ext y; simp [realPoly]
      rw [h]
      exact (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt
    rw [hmul]
    convert hp.fun_mul hX using 1
    ext v
    fin_cases k <;>
      simp [Fin.sum_univ_three, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply,
        realPoly] <;>
      ring

private lemma gradient_realPoly_apply (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) (ii : Fin 3) :
    (∇ (realPoly pp) xx) ii = realPoly (MvPolynomial.pderiv ii pp) xx := by
  have hd : DifferentiableAt ℝ (realPoly pp) xx :=
    (hasFDerivAt_realPoly pp xx).differentiableAt
  have h1 : fderiv ℝ (realPoly pp) xx (basisVec ii) = ⟪basisVec ii, ∇ (realPoly pp) xx⟫ :=
    fderiv_eq_inner_gradient hd (basisVec ii)
  have h2 : ⟪basisVec ii, ∇ (realPoly pp) xx⟫ = (∇ (realPoly pp) xx) ii := by
    rw [inner_e3]
    fin_cases ii <;> simp [basisVec]
  rw [← h2, ← h1, (hasFDerivAt_realPoly pp xx).fderiv]
  fin_cases ii <;> simp [Fin.sum_univ_three, basisVec]

private lemma pderiv_comm_e3 (ii jj : Fin 3) (pp : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.pderiv ii (MvPolynomial.pderiv jj pp) =
      MvPolynomial.pderiv jj (MvPolynomial.pderiv ii pp) := by
  induction pp using MvPolynomial.induction_on
  · rename_i a; simp [MvPolynomial.pderiv_C]
  · rename_i p q hp hq; simp only [map_add, hp, hq]
  · rename_i p k hp
    have hpX : ∀ a : Fin 3,
        MvPolynomial.pderiv a (MvPolynomial.X k : MvPolynomial (Fin 3) ℝ) =
          if k = a then 1 else 0 := by
      intro a
      by_cases h : k = a
      · subst h; simp [MvPolynomial.pderiv_X, Pi.single_apply]
      · simp [MvPolynomial.pderiv_X, Pi.single_apply, h, Ne.symm h]
    have hstep : ∀ a b : Fin 3,
        MvPolynomial.pderiv a (MvPolynomial.pderiv b (p * MvPolynomial.X k)) =
          (if k = b then MvPolynomial.pderiv a p else 0) +
          (if k = a then MvPolynomial.pderiv b p else 0) +
          MvPolynomial.X k * MvPolynomial.pderiv a (MvPolynomial.pderiv b p) := by
      intro a b
      have hb : MvPolynomial.pderiv b (p * MvPolynomial.X k) =
          (if k = b then p else 0) + MvPolynomial.X k * MvPolynomial.pderiv b p := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpX b]
        by_cases hkb : k = b
        · simp only [if_pos hkb, mul_one]
        · simp only [if_neg hkb, mul_zero, zero_add]
      have ha : MvPolynomial.pderiv a (MvPolynomial.X k * MvPolynomial.pderiv b p) =
          (if k = a then MvPolynomial.pderiv b p else 0) +
            MvPolynomial.X k * MvPolynomial.pderiv a (MvPolynomial.pderiv b p) := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpX a]
        by_cases hka : k = a
        · simp only [if_pos hka, mul_one]
          exact add_comm _ _
        · simp only [if_neg hka, mul_zero, add_zero, zero_add]
      rw [hb, map_add, ha]
      by_cases hkb : k = b
      · simp only [if_pos hkb]
        rw [add_assoc]
      · simp only [if_neg hkb, map_zero, zero_add]
    rw [hstep ii jj, hstep jj ii, hp]
    rw [add_comm (if k = jj then MvPolynomial.pderiv ii p else 0)
      (if k = ii then MvPolynomial.pderiv jj p else 0)]

private lemma inner_toroidal_gradient (pp : MvPolynomial (Fin 3) ℝ) {ph : E3 → ℝ}
    (hph : ContDiff ℝ 1 ph) (xx : E3) :
    ⟪toroidal pp xx, ∇ ph xx⟫ =
      ∑ ii : Fin 3, realPoly (MvPolynomial.pderiv ii pp) xx * rotDR ii ph xx := by
  have hd : DifferentiableAt ℝ ph xx := hph.differentiable one_ne_zero xx
  have hrot : ∀ ii : Fin 3, rotDR ii ph xx = ⟪cross (basisVec ii) xx, ∇ ph xx⟫ :=
    fun ii => fderiv_eq_inner_gradient hd (cross (basisVec ii) xx)
  simp_rw [hrot, ← gradient_realPoly_apply pp xx]
  unfold toroidal
  rw [Fin.sum_univ_three, inner_e3, inner_e3, inner_e3, inner_e3]
  simp [cross, basisVec]
  ring

private lemma sum_rotDR_pderiv_realPoly (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) :
    ∑ ii : Fin 3, rotDR ii (realPoly (MvPolynomial.pderiv ii pp)) xx = 0 := by
  have hterm : ∀ ii : Fin 3,
      rotDR ii (realPoly (MvPolynomial.pderiv ii pp)) xx =
        ∑ jj : Fin 3,
          realPoly (MvPolynomial.pderiv jj (MvPolynomial.pderiv ii pp)) xx *
            (cross (basisVec ii) xx) jj := by
    intro ii
    unfold rotDR
    rw [(hasFDerivAt_realPoly (MvPolynomial.pderiv ii pp) xx).fderiv]
    simp [Fin.sum_univ_three]
  simp_rw [hterm]
  simp only [Fin.sum_univ_three]
  have hc0 : cross (basisVec 0) xx 0 = 0 ∧ cross (basisVec 0) xx 1 = -xx 2 ∧
      cross (basisVec 0) xx 2 = xx 1 := by simp [cross, basisVec]
  have hc1 : cross (basisVec 1) xx 0 = xx 2 ∧ cross (basisVec 1) xx 1 = 0 ∧
      cross (basisVec 1) xx 2 = -xx 0 := by simp [cross, basisVec]
  have hc2 : cross (basisVec 2) xx 0 = -xx 1 ∧ cross (basisVec 2) xx 1 = xx 0 ∧
      cross (basisVec 2) xx 2 = 0 := by simp [cross, basisVec]
  have h01 := congrArg (fun q => realPoly q xx) (pderiv_comm_e3 0 1 pp)
  have h02 := congrArg (fun q => realPoly q xx) (pderiv_comm_e3 0 2 pp)
  have h12 := congrArg (fun q => realPoly q xx) (pderiv_comm_e3 1 2 pp)
  rw [hc0.1, hc0.2.1, hc0.2.2, hc1.1, hc1.2.1, hc1.2.2, hc2.1, hc2.2.1, hc2.2.2, h01, h02, h12]
  ring

private def rotAxisFun (ii : Fin 3) (tt : ℝ) (xx : E3) : E3 :=
  match ii with
  | 0 => !₂[xx 0, Real.cos tt * xx 1 - Real.sin tt * xx 2, Real.sin tt * xx 1 + Real.cos tt * xx 2]
  | 1 => !₂[Real.cos tt * xx 0 + Real.sin tt * xx 2, xx 1, Real.cos tt * xx 2 - Real.sin tt * xx 0]
  | 2 => !₂[Real.cos tt * xx 0 - Real.sin tt * xx 1, Real.sin tt * xx 0 + Real.cos tt * xx 1, xx 2]

private lemma rotAxisFun_zero (ii : Fin 3) (xx : E3) : rotAxisFun ii 0 xx = xx := by
  fin_cases ii <;> ext k <;> fin_cases k <;> simp [rotAxisFun]

private lemma rotAxisFun_add (ii : Fin 3) (tt : ℝ) (xx yy : E3) :
    rotAxisFun ii tt (xx + yy) = rotAxisFun ii tt xx + rotAxisFun ii tt yy := by
  fin_cases ii <;> ext k <;> fin_cases k <;> simp [rotAxisFun] <;> ring

private lemma rotAxisFun_smul (ii : Fin 3) (tt cc : ℝ) (xx : E3) :
    rotAxisFun ii tt (cc • xx) = cc • rotAxisFun ii tt xx := by
  fin_cases ii <;> ext k <;> fin_cases k <;> simp [rotAxisFun] <;> ring

private lemma norm_rotAxisFun (ii : Fin 3) (tt : ℝ) (xx : E3) :
    ‖rotAxisFun ii tt xx‖ = ‖xx‖ := by
  have hsq : ‖rotAxisFun ii tt xx‖ ^ 2 = ‖xx‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_e3, inner_e3]
    fin_cases ii
    · simp only [rotAxisFun]
      simp
      linear_combination (xx 1 ^ 2 + xx 2 ^ 2) * Real.sin_sq_add_cos_sq tt
    · simp only [rotAxisFun]
      simp
      linear_combination (xx 0 ^ 2 + xx 2 ^ 2) * Real.sin_sq_add_cos_sq tt
    · simp only [rotAxisFun]
      simp
      linear_combination (xx 0 ^ 2 + xx 1 ^ 2) * Real.sin_sq_add_cos_sq tt
  nlinarith [norm_nonneg (rotAxisFun ii tt xx), norm_nonneg xx]

private lemma rotAxisFun_left_inv (ii : Fin 3) (tt : ℝ) (xx : E3) :
    rotAxisFun ii (-tt) (rotAxisFun ii tt xx) = xx := by
  fin_cases ii
  · ext k; fin_cases k
    · simp [rotAxisFun]
    · simp [rotAxisFun, Real.cos_neg, Real.sin_neg]
      linear_combination xx 1 * Real.sin_sq_add_cos_sq tt
    · simp [rotAxisFun, Real.cos_neg, Real.sin_neg]
      linear_combination xx 2 * Real.sin_sq_add_cos_sq tt
  · ext k; fin_cases k
    · simp [rotAxisFun, Real.cos_neg, Real.sin_neg]
      linear_combination xx 0 * Real.sin_sq_add_cos_sq tt
    · simp [rotAxisFun]
    · simp [rotAxisFun, Real.cos_neg, Real.sin_neg]
      linear_combination xx 2 * Real.sin_sq_add_cos_sq tt
  · ext k; fin_cases k
    · simp [rotAxisFun, Real.cos_neg, Real.sin_neg]
      linear_combination xx 0 * Real.sin_sq_add_cos_sq tt
    · simp [rotAxisFun, Real.cos_neg, Real.sin_neg]
      linear_combination xx 1 * Real.sin_sq_add_cos_sq tt
    · simp [rotAxisFun]

private lemma rotAxisFun_right_inv (ii : Fin 3) (tt : ℝ) (xx : E3) :
    rotAxisFun ii tt (rotAxisFun ii (-tt) xx) = xx := by
  simpa using rotAxisFun_left_inv ii (-tt) xx

private def rotAxis (ii : Fin 3) (tt : ℝ) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := rotAxisFun ii tt
  invFun := rotAxisFun ii (-tt)
  left_inv := rotAxisFun_left_inv ii tt
  right_inv := rotAxisFun_right_inv ii tt
  map_add' := rotAxisFun_add ii tt
  map_smul' := fun c x => rotAxisFun_smul ii tt c x
  norm_map' := norm_rotAxisFun ii tt

private lemma hasDerivAt_rotAxisFun (ii : Fin 3) (xx : E3) (tt : ℝ) :
    HasDerivAt (fun s => rotAxisFun ii s xx) (cross (basisVec ii) (rotAxisFun ii tt xx)) tt := by
  fin_cases ii
  · unfold rotAxisFun
    convert hasDerivAt_vec3
      (hasDerivAt_const tt (xx 0))
      (((Real.hasDerivAt_cos tt).mul_const (xx 1)).fun_sub
        ((Real.hasDerivAt_sin tt).mul_const (xx 2)))
      (((Real.hasDerivAt_sin tt).mul_const (xx 1)).fun_add
        ((Real.hasDerivAt_cos tt).mul_const (xx 2))) using 1
    ext k; fin_cases k <;> simp [cross, basisVec] <;> ring
  · unfold rotAxisFun
    convert hasDerivAt_vec3
      (((Real.hasDerivAt_cos tt).mul_const (xx 0)).fun_add
        ((Real.hasDerivAt_sin tt).mul_const (xx 2)))
      (hasDerivAt_const tt (xx 1))
      (((Real.hasDerivAt_cos tt).mul_const (xx 2)).fun_sub
        ((Real.hasDerivAt_sin tt).mul_const (xx 0))) using 1
    ext k; fin_cases k <;> simp [cross, basisVec] <;> ring
  · unfold rotAxisFun
    convert hasDerivAt_vec3
      (((Real.hasDerivAt_cos tt).mul_const (xx 0)).fun_sub
        ((Real.hasDerivAt_sin tt).mul_const (xx 1)))
      (((Real.hasDerivAt_sin tt).mul_const (xx 0)).fun_add
        ((Real.hasDerivAt_cos tt).mul_const (xx 1)))
      (hasDerivAt_const tt (xx 2)) using 1
    ext k; fin_cases k <;> simp [cross, basisVec] <;> ring

private def mapSphere (g : E3 ≃ₗᵢ[ℝ] E3) : S2 ≃ₜ S2 where
  toFun ww := ⟨g ww, by rw [mem_sphere_zero_iff_norm, g.norm_map]; exact norm_eq_of_mem_sphere ww⟩
  invFun ww := ⟨g.symm ww, by
    rw [mem_sphere_zero_iff_norm, g.symm.norm_map]; exact norm_eq_of_mem_sphere ww⟩
  left_inv ww := Subtype.ext (g.symm_apply_apply ww)
  right_inv ww := Subtype.ext (g.apply_symm_apply ww)
  continuous_toFun := (g.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (g.symm.continuous.comp continuous_subtypeVal).subtype_mk _

open scoped Pointwise in
private lemma measurePreserving_mapSphere (g : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (mapSphere g) sphereMeasure sphereMeasure := by
  refine ⟨(mapSphere g).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (mapSphere g).continuous.measurable hs]
  have hs' : MeasurableSet ((mapSphere g) ⁻¹' s) :=
    hs.preimage (mapSphere g).continuous.measurable
  rw [(volume : Measure E3).toSphere_apply' hs', (volume : Measure E3).toSphere_apply' hs]
  congr 1
  have hset : Ioo (0 : ℝ) 1 • (Subtype.val '' ((mapSphere g) ⁻¹' s)) =
      g ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [mem_preimage, Set.mem_smul, mem_image]
    constructor
    · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨r, hr, (mapSphere g w : E3), ⟨mapSphere g w, hw, rfl⟩, (map_smul g r (w : E3)).symm⟩
    · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, hgx⟩
      refine ⟨r, hr, ((mapSphere g).symm w : E3), ⟨(mapSphere g).symm w, ?_, rfl⟩, ?_⟩
      · simpa using hw
      · change r • g.symm (w : E3) = x
        rw [← map_smul, hgx, g.symm_apply_apply]
  rw [hset]
  exact g.measurePreserving.measure_preimage_emb
    g.toHomeomorph.toMeasurableEquiv.measurableEmbedding _

private lemma integrable_sphere_of_continuous {ff : S2 → ℝ} (hf : Continuous ff) :
    Integrable ff sphereMeasure := by
  haveI : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun w => hC w (mem_univ w))

private lemma integral_sphere_rotDR (ii : Fin 3) {ff : E3 → ℝ} (hff : ContDiff ℝ 1 ff)
    {rr : ℝ} (hr : 0 < rr) :
    ∫ ww : S2, rotDR ii ff (rr • (ww : E3)) ∂sphereMeasure = 0 := by
  let F : ℝ → S2 → ℝ := fun tt ww => ff (rr • rotAxisFun ii tt (ww : E3))
  let F' : ℝ → S2 → ℝ := fun tt ww => rotDR ii ff (rr • rotAxisFun ii tt (ww : E3))
  have hI_const : ∀ tt : ℝ, ∫ ww : S2, F tt ww ∂sphereMeasure =
      ∫ ww : S2, F 0 ww ∂sphereMeasure := by
    intro tt
    have hmp := measurePreserving_mapSphere (rotAxis ii tt)
    have hemb := (mapSphere (rotAxis ii tt)).toMeasurableEquiv.measurableEmbedding
    have h1 := hmp.integral_comp hemb (fun ww : S2 => ff (rr • (ww : E3)))
    have h0 : ∀ ww : S2, F 0 ww = ff (rr • (ww : E3)) := by
      intro ww; simp [F, rotAxisFun_zero]
    simp_rw [h0]
    exact h1
  have hderiv_zero : HasDerivAt (fun tt => ∫ ww : S2, F tt ww ∂sphereMeasure) 0 0 := by
    have heq : (fun tt => ∫ ww : S2, F tt ww ∂sphereMeasure) =
        fun _ => ∫ ww : S2, F 0 ww ∂sphereMeasure := funext hI_const
    rw [heq]
    exact hasDerivAt_const 0 _
  have hrot_cont : ∀ tt : ℝ, Continuous (fun ww : S2 => rr • rotAxisFun ii tt (ww : E3)) :=
    fun tt => ((rotAxis ii tt).continuous.comp continuous_subtypeVal).const_smul rr
  have hF_cont : ∀ tt : ℝ, Continuous (F tt) :=
    fun tt => hff.continuous.comp (hrot_cont tt)
  have hF'_cont : ∀ tt : ℝ, Continuous (F' tt) :=
    fun tt => (continuous_rotDR ii hff).comp (hrot_cont tt)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) rr).exists_bound_of_continuousOn
    (continuous_rotDR ii hff).continuousOn
  have h_bound : ∀ᵐ ww ∂sphereMeasure, ∀ tt ∈ (univ : Set ℝ), ‖F' tt ww‖ ≤ C := by
    refine ae_of_all _ fun ww tt _ => hC (rr • rotAxisFun ii tt (ww : E3)) ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, norm_rotAxisFun,
      norm_eq_of_mem_sphere ww, mul_one]
  have h_diff : ∀ᵐ ww ∂sphereMeasure, ∀ tt ∈ (univ : Set ℝ),
      HasDerivAt (fun s => F s ww) (F' tt ww) tt := by
    refine ae_of_all _ fun ww tt _ => ?_
    have h1 : HasDerivAt (fun s => rr • rotAxisFun ii s (ww : E3))
        (cross (basisVec ii) (rr • rotAxisFun ii tt (ww : E3))) tt := by
      rw [cross_smul_right]
      exact (hasDerivAt_rotAxisFun ii (ww : E3) tt).const_smul rr
    have h2 : HasFDerivAt ff (fderiv ℝ ff (rr • rotAxisFun ii tt (ww : E3)))
        (rr • rotAxisFun ii tt (ww : E3)) :=
      (hff.differentiable one_ne_zero _).hasFDerivAt
    exact h2.comp_hasDerivAt tt h1
  have hderiv_int : HasDerivAt (fun tt => ∫ ww : S2, F tt ww ∂sphereMeasure)
      (∫ ww : S2, F' 0 ww ∂sphereMeasure) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      Filter.univ_mem
      (Filter.Eventually.of_forall fun tt => (hF_cont tt).aestronglyMeasurable)
      (integrable_sphere_of_continuous (hF_cont 0))
      (hF'_cont 0).aestronglyMeasurable
      h_bound
      (integrable_const C)
      h_diff).2
  have hres : ∫ ww : S2, F' 0 ww ∂sphereMeasure = 0 := hderiv_int.unique hderiv_zero
  simpa [F', rotAxisFun_zero] using hres

private lemma isOpen_shell (ri ro : ℝ) : IsOpen (shell ri ro) := by
  have h1 : IsOpen {xx : E3 | ‖xx‖ < ro} := isOpen_lt continuous_norm continuous_const
  have h2 : IsOpen {xx : E3 | ri < ‖xx‖ ∨ ri = 0} :=
    (isOpen_lt continuous_const continuous_norm).union isOpen_const
  exact h1.inter h2

/-- On every sphere the toroidal field of a polynomial is orthogonal to all gradients. -/
theorem integral_sphere_toroidal_gradient (pp : MvPolynomial (Fin 3) ℝ) {ph : E3 → ℝ}
    (hph : ContDiff ℝ 1 ph) {rr : ℝ} (hr : 0 < rr) :
    ∫ ww : S2, ⟪toroidal pp (rr • (ww : E3)), ∇ ph (rr • (ww : E3))⟫ ∂sphereMeasure = 0 := by
  have hpoint : ∀ xx : E3, ⟪toroidal pp xx, ∇ ph xx⟫ =
      ∑ ii : Fin 3, rotDR ii (fun x => realPoly (MvPolynomial.pderiv ii pp) x * ph x) xx := by
    intro xx
    have h1 := inner_toroidal_gradient pp hph xx
    have h2 : ∑ ii : Fin 3, realPoly (MvPolynomial.pderiv ii pp) xx * rotDR ii ph xx =
        (∑ ii : Fin 3, rotDR ii (fun x => realPoly (MvPolynomial.pderiv ii pp) x * ph x) xx) -
          (∑ ii : Fin 3, rotDR ii (realPoly (MvPolynomial.pderiv ii pp)) xx) * ph xx := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ii _ => ?_
      have hmul := rotDR_mul ii
        (hasFDerivAt_realPoly (MvPolynomial.pderiv ii pp) xx).differentiableAt
        (hph.differentiable one_ne_zero xx)
      linarith
    rw [h1, h2, sum_rotDR_pderiv_realPoly pp xx, zero_mul, sub_zero]
  simp_rw [hpoint]
  rw [integral_finsetSum Finset.univ]
  · refine Finset.sum_eq_zero fun ii _ => ?_
    have hprod : ContDiff ℝ 1 (fun x => realPoly (MvPolynomial.pderiv ii pp) x * ph x) :=
      (contDiff_realPoly (MvPolynomial.pderiv ii pp) 1).mul hph
    exact integral_sphere_rotDR ii hprod hr
  · intro ii _
    have hprod : ContDiff ℝ 1 (fun x => realPoly (MvPolynomial.pderiv ii pp) x * ph x) :=
      (contDiff_realPoly (MvPolynomial.pderiv ii pp) 1).mul hph
    exact integrable_sphere_of_continuous
      ((continuous_rotDR ii hprod).comp (continuous_subtypeVal.const_smul rr))

/-- Integration in polar coordinates over a shell. -/
theorem integral_shell {ri ro : ℝ} (hi : 0 ≤ ri) (hio : ri < ro) {ff : E3 → ℝ}
    (hf : IntegrableOn ff (shell ri ro)) :
    ∫ xx in shell ri ro, ff xx
      = ∫ rr in ri..ro, rr ^ 2 * ∫ ww : S2, ff (rr • (ww : E3)) ∂sphereMeasure := by
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by
    rw [finrank_euclideanSpace_fin]
  have hmp_sphere : MeasurePreserving (homeomorphUnitSphereProd E3)
      ((volume : Measure E3).comap Subtype.val)
      (sphereMeasure.prod (Measure.volumeIoiPow 2)) := by
    simpa only [hdim] using (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hmp_inv : MeasurePreserving (homeomorphUnitSphereProd E3).symm
      (sphereMeasure.prod (Measure.volumeIoiPow 2))
      ((volume : Measure E3).comap Subtype.val) :=
    MeasurePreserving.symm (homeomorphUnitSphereProd E3).toMeasurableEquiv hmp_sphere
  have hcompl_meas : MeasurableSet ({(0 : E3)}ᶜ : Set E3) :=
    (measurableSet_singleton (0 : E3)).compl
  have hmp_coe : MeasurePreserving (Subtype.val : ({(0 : E3)}ᶜ : Set E3) → E3)
      ((volume : Measure E3).comap Subtype.val) volume := by
    refine ⟨measurable_subtype_coe, ?_⟩
    ext t ht
    rw [Measure.map_apply measurable_subtype_coe ht,
      (MeasurableEmbedding.subtype_coe hcompl_meas).comap_apply]
    have himg : (Subtype.val : ({(0 : E3)}ᶜ : Set E3) → E3) ''
        ((Subtype.val : ({(0 : E3)}ᶜ : Set E3) → E3) ⁻¹' t) = t \ {(0 : E3)} := by
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
      · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
    rw [himg, measure_sdiff_null (measure_singleton (0 : E3))]
  have hmp_polar : MeasurePreserving
      (fun p : S2 × Ioi (0 : ℝ) => (p.2 : ℝ) • (p.1 : E3))
      (sphereMeasure.prod (Measure.volumeIoiPow 2)) volume :=
    hmp_coe.comp hmp_inv
  have hemb_polar : MeasurableEmbedding (fun p : S2 × Ioi (0 : ℝ) => (p.2 : ℝ) • (p.1 : E3)) :=
    (MeasurableEmbedding.subtype_coe hcompl_meas).comp
      (homeomorphUnitSphereProd E3).toMeasurableEquiv.symm.measurableEmbedding
  have hmeas_shell : MeasurableSet (shell ri ro) := (isOpen_shell ri ro).measurableSet
  have hind_int : Integrable ((shell ri ro).indicator ff) volume :=
    (integrable_indicator_iff hmeas_shell).mpr hf
  have hprod_int : Integrable (fun p : S2 × Ioi (0 : ℝ) =>
      (shell ri ro).indicator ff ((p.2 : ℝ) • (p.1 : E3)))
      (sphereMeasure.prod (Measure.volumeIoiPow 2)) :=
    (hmp_polar.integrable_comp_emb hemb_polar).mpr hind_int
  rw [← integral_indicator hmeas_shell, ← hmp_polar.integral_comp hemb_polar,
    integral_prod_symm _ hprod_int]
  let G : ℝ → ℝ := fun t => ∫ w : S2, ff (t • (w : E3)) ∂sphereMeasure
  have h_inner : ∀ r : Ioi (0 : ℝ),
      (∫ w : S2, (shell ri ro).indicator ff ((r : ℝ) • (w : E3)) ∂sphereMeasure) =
        (Ioo ri ro).indicator G (r : ℝ) := by
    intro r
    by_cases hr : (r : ℝ) ∈ Ioo ri ro
    · simp only [indicator_of_mem hr, G]
      congr 1; ext w
      have hmem : (r : ℝ) • (w : E3) ∈ shell ri ro := by
        refine ⟨?_, Or.inl ?_⟩ <;>
          rw [norm_smul, Real.norm_of_nonneg r.2.le, norm_eq_of_mem_sphere w, mul_one]
        · exact hr.2
        · exact hr.1
      exact indicator_of_mem hmem ff
    · simp only [hr, not_false_eq_true, indicator_of_notMem]
      have hzero : ∀ w : S2, (shell ri ro).indicator ff ((r : ℝ) • (w : E3)) = 0 := by
        intro w
        have hnotmem : (r : ℝ) • (w : E3) ∉ shell ri ro := by
          intro hmem
          apply hr
          have hnorm : ‖(r : ℝ) • (w : E3)‖ = (r : ℝ) := by
            rw [norm_smul, Real.norm_of_nonneg r.2.le, norm_eq_of_mem_sphere w, mul_one]
          rw [shell, mem_setOf_eq, hnorm] at hmem
          refine ⟨?_, hmem.1⟩
          rcases hmem.2 with hlt | rfl
          · exact hlt
          · exact r.2
        simp [hnotmem]
      simp_rw [hzero]
      exact integral_zero _ _
  simp_rw [h_inner]
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul]
  · simp_rw [show ∀ r : Ioi (0 : ℝ), (ENNReal.ofReal ((r : ℝ) ^ 2)).toReal = (r : ℝ) ^ 2 from
      fun r => ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    rw [integral_subtype_comap measurableSet_Ioi (fun r : ℝ => r ^ 2 * (Ioo ri ro).indicator G r)]
    have hmul_ind : (fun r : ℝ => r ^ 2 * (Ioo ri ro).indicator G r) =
        (Ioo ri ro).indicator (fun r : ℝ => r ^ 2 * G r) := by
      ext r; by_cases h : r ∈ Ioo ri ro <;> simp [h]
    rw [hmul_ind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have hinter : Ioo ri ro ∩ Ioi (0 : ℝ) = Ioo ri ro :=
      inter_eq_left.mpr fun r hr => lt_of_le_of_lt hi hr.1
    rw [hinter, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hio.le]
  · exact ENNReal.measurable_ofReal.comp (continuous_subtypeVal.pow 2).measurable
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

/-- `σ(r) w` is weakly divergence free with vanishing normal component on every shell. -/
theorem integral_radial_toroidal_gradient {ri ro : ℝ} (hi : 0 ≤ ri) (hio : ri < ro) {sg : ℝ → ℝ}
    (hs : IntegrableOn (fun xx : E3 => sg ‖xx‖) (shell ri ro)) (pp : MvPolynomial (Fin 3) ℝ)
    {ph : E3 → ℝ} (hph : ContDiff ℝ 1 ph) :
    ∫ xx in shell ri ro, ⟪sg ‖xx‖ • toroidal pp xx, ∇ ph xx⟫ = 0 := by
  let hh : E3 → ℝ := fun xx => ⟪toroidal pp xx, ∇ ph xx⟫
  have htor_cont : Continuous (toroidal pp) := by
    have hgrad_p : Continuous (fun xx => ∇ (realPoly pp) xx) :=
      continuous_gradient_of_contDiff (contDiff_realPoly pp 1)
    unfold toroidal cross
    exact continuous_vec3
      (((continuous_coord 1).comp hgrad_p |>.mul (continuous_coord 2)).sub
        ((continuous_coord 2).comp hgrad_p |>.mul (continuous_coord 1)))
      (((continuous_coord 2).comp hgrad_p |>.mul (continuous_coord 0)).sub
        ((continuous_coord 0).comp hgrad_p |>.mul (continuous_coord 2)))
      (((continuous_coord 0).comp hgrad_p |>.mul (continuous_coord 1)).sub
        ((continuous_coord 1).comp hgrad_p |>.mul (continuous_coord 0)))
  have hhh_cont : Continuous hh :=
    htor_cont.inner (continuous_gradient_of_contDiff hph)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) ro).exists_bound_of_continuousOn
    hhh_cont.continuousOn
  have hf_eq : (fun xx : E3 => ⟪sg ‖xx‖ • toroidal pp xx, ∇ ph xx⟫) =
      fun xx => hh xx * sg ‖xx‖ := by
    ext xx
    rw [real_inner_smul_left, mul_comm]
  have hf_int : IntegrableOn (fun xx : E3 => ⟪sg ‖xx‖ • toroidal pp xx, ∇ ph xx⟫) (shell ri ro) := by
    rw [hf_eq]
    refine (hs.norm.const_mul (max C 0)).mono'
      (hhh_cont.aestronglyMeasurable.mul hs.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem (isOpen_shell ri ro).measurableSet fun xx hx => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (le_trans (hC xx (mem_closedBall_zero_iff.mpr hx.1.le)) (le_max_left C 0))
      (norm_nonneg _)
  rw [integral_shell hi hio hf_int]
  have hzero : ∀ rr ∈ uIcc ri ro,
      rr ^ 2 * ∫ ww : S2, ⟪sg ‖rr • (ww : E3)‖ • toroidal pp (rr • (ww : E3)),
        ∇ ph (rr • (ww : E3))⟫ ∂sphereMeasure = 0 := by
    intro rr hrr
    rw [uIcc_of_le hio.le] at hrr
    have hr_nonneg : 0 ≤ rr := le_trans hi hrr.1
    rcases eq_or_lt_of_le hr_nonneg with rfl | hr_pos
    · simp
    · have h_inner : (∫ ww : S2, ⟪sg ‖rr • (ww : E3)‖ • toroidal pp (rr • (ww : E3)),
          ∇ ph (rr • (ww : E3))⟫ ∂sphereMeasure) = 0 := by
        have hrew : ∀ ww : S2,
            ⟪sg ‖rr • (ww : E3)‖ • toroidal pp (rr • (ww : E3)),
              ∇ ph (rr • (ww : E3))⟫ =
              sg rr * ⟪toroidal pp (rr • (ww : E3)), ∇ ph (rr • (ww : E3))⟫ := by
          intro ww
          rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg hr_pos.le,
            norm_eq_of_mem_sphere ww, mul_one]
        simp_rw [hrew]
        rw [integral_const_mul, integral_sphere_toroidal_gradient pp hph hr_pos, mul_zero]
      rw [h_inner, mul_zero]
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

end DynamoLaws
