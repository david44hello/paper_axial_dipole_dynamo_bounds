-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.FluxIdentity
public import DynamoLaws.Induction.Average
public import DynamoLaws.Induction.WeakGradient
public import DynamoLaws.Riesz.Talenti

/-!
# Theorem 1: the poloidal-flux identity in time and the common estimate of the source term
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal NNReal

variable {mu0 eta : ℝ} {Om Omfl Omd : Set E3} {uu BB dB EE JJ : ℝ → E3 → E3}

theorem CowlingDynamo.energy (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) :
    (∀ TT, 0 ≤ TT → IntervalIntegrable (fun tt => ∫ xx in Om,
        poloidalFlux (BB tt) xx * poloidalFlux (dB tt) xx) volume 0 TT ∧
      (1 / 2) * (∫ xx in Om, poloidalFlux (BB TT) xx ^ 2) - (1 / 2) * (∫ xx in Om, poloidalFlux (BB 0) xx ^ 2)
        = ∫ tt in (0 : ℝ)..TT, ∫ xx in Om, poloidalFlux (BB tt) xx * poloidalFlux (dB tt) xx) ∧
    ∀ᵐ tt, 0 < tt → HasDerivAt (fun ta => (1 / 2) * ∫ xx in Om, poloidalFlux (BB ta) xx ^ 2)
      (∫ xx in Om, poloidalFlux (BB tt) xx * poloidalFlux (dB tt) xx) tt := by
  have h := weighted_energy_derivative hS.path (rho := fun _ => 1) measurable_const (CC := 1) (by simp)
  simpa only [one_mul] using h

/-- The source term `∫_{Ω_d} s ψ (u'_⊥ × B'_⊥)_φ`; `s (a × b)_φ = (a × b)·k`, `k = e_z × x`. -/
def cowlingSource (Omd : Set E3) (uv Bv : E3 → E3) : ℝ :=
  ∫ xx in Omd, poloidalFlux Bv xx * ⟪cross (nonaxisymmetric uv xx) (nonaxisymmetric Bv xx), azimuthal xx⟫

theorem CowlingDynamo.balance (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) :
    ∀ᵐ tt, 0 < tt → ∫ xx in Om, poloidalFlux (BB tt) xx * poloidalFlux (dB tt) xx
      = -(eta * ∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2) + cowlingSource Omd (uu tt) (BB tt) := by
  filter_upwards [hS.at_time, hS.support] with tt h1 h2 ht
  have := cowling_identity_at hS.isOpen.measurableSet hS.bounded hS.axisymmetric hS.fluid_subset
    hS.support_subset (h1 ht) (by
      filter_upwards [h2 ht] with xx hx hn
      exact sub_eq_zero.1 (hx hn))
  unfold cowlingSource nonaxisymmetric
  linarith

/-- **Theorem 1, equation (cowling_id).** For almost every `t > 0`,
`½ d/dt ∫_Ω ψ² + η ∫_{ℝ³} |∇ψ|² = ∫_{Ω_d} s ψ (u'_⊥ × B'_⊥)_φ`. -/
theorem theorem_1_identity (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) :
    ∀ᵐ tt, 0 < tt → HasDerivAt (fun ta => (1 / 2) * ∫ xx in Om, poloidalFlux (BB ta) xx ^ 2)
      (-(eta * ∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)
        + ∫ xx in Omd, poloidalFlux (BB tt) xx
          * ⟪cross (nonaxisymmetric (uu tt) xx) (nonaxisymmetric (BB tt) xx), azimuthal xx⟫) tt := by
  filter_upwards [hS.energy.2, hS.balance] with tt h1 h2 ht
  have h3 := h1 ht
  rw [h2 ht] at h3
  exact h3

theorem norm_cross_le_mul (aa bb : E3) : ‖cross aa bb‖ ≤ ‖aa‖ * ‖bb‖ := by
  have h1 := inner_cross_cross aa bb aa bb
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm bb aa] at h1
  apply le_of_sq_le_sq _ (by positivity)
  rw [h1, mul_pow]
  nlinarith [mul_self_nonneg ⟪aa, bb⟫]

theorem norm_azimuthal (xx : E3) : ‖azimuthal xx‖ = axisDistance xx := by
  rw [EuclideanSpace.norm_eq, axisDistance]
  congr 1
  simp [azimuthal, cross, basisVec, Fin.sum_univ_three]
  ring

theorem cross_azimuthal_part (aa bb kk : E3) (c1 c2 : ℝ) :
    ⟪cross (aa - c1 • kk) (bb - c2 • kk), kk⟫ = ⟪cross aa bb, kk⟫ := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- `|s (a × b)_φ| ≤ s |a_⊥| |b_⊥|`. -/
theorem abs_cross_azimuthal_le (FF GG : E3 → E3) (xx : E3) :
    |⟪cross (FF xx) (GG xx), azimuthal xx⟫|
      ≤ axisDistance xx * (‖meridional FF xx‖ * ‖meridional GG xx‖) := by
  rw [← cross_azimuthal_part (FF xx) (GG xx) (azimuthal xx)
    (⟪FF xx, azimuthal xx⟫ / ‖azimuthal xx‖ ^ 2) (⟪GG xx, azimuthal xx⟫ / ‖azimuthal xx‖ ^ 2),
    ← norm_azimuthal, mul_comm ‖azimuthal xx‖]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_cross_le_mul _ _) (norm_nonneg _))

theorem norm_meridional_le (FF : E3 → E3) (xx : E3) : ‖meridional FF xx‖ ≤ ‖FF xx‖ := by
  rcases eq_or_ne (azimuthal xx) 0 with h | h
  · simp [meridional, h]
  · have hn : 0 < ‖azimuthal xx‖ ^ 2 := by positivity
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [meridional, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have : (⟪FF xx, azimuthal xx⟫ / ‖azimuthal xx‖ ^ 2) ^ 2 * ‖azimuthal xx‖ ^ 2
        = ⟪FF xx, azimuthal xx⟫ ^ 2 / ‖azimuthal xx‖ ^ 2 := by field_simp
    have h3 : ⟪FF xx, azimuthal xx⟫ / ‖azimuthal xx‖ ^ 2 * ⟪FF xx, azimuthal xx⟫
        = ⟪FF xx, azimuthal xx⟫ ^ 2 / ‖azimuthal xx‖ ^ 2 := by field_simp
    have h4 : 0 ≤ ⟪FF xx, azimuthal xx⟫ ^ 2 / ‖azimuthal xx‖ ^ 2 := by positivity
    rw [this, h3]; linarith

theorem axisDistance_nonneg (xx : E3) : 0 ≤ axisDistance xx := Real.sqrt_nonneg _

theorem continuous_axisDistance : Continuous axisDistance := by
  unfold axisDistance; fun_prop

theorem axisDistance_sq (xx : E3) : axisDistance xx ^ 2 = xx 0 ^ 2 + xx 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem axisDistance_le_norm (xx : E3) : axisDistance xx ≤ ‖xx‖ := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg (xx 2)]

theorem le_axisRadius {DD : Set E3} (hb : Bornology.IsBounded DD) {xx : E3} (hx : xx ∈ DD) :
    axisDistance xx ≤ axisRadius DD := by
  obtain ⟨RR, hR⟩ := hb.exists_norm_le
  exact le_csSup ⟨RR, by rintro _ ⟨yy, hy, rfl⟩; exact (axisDistance_le_norm yy).trans (hR yy hy)⟩
    (mem_image_of_mem _ hx)

theorem aestronglyMeasurable_meridional {FF : E3 → E3} {mm : Measure E3} (hF : AEStronglyMeasurable FF mm) :
    AEStronglyMeasurable (meridional FF) mm := by
  have hk : AEStronglyMeasurable azimuthal mm := continuous_azimuthal.aestronglyMeasurable
  have h1 : AEStronglyMeasurable (fun xx => ⟪FF xx, azimuthal xx⟫) mm := hF.inner hk
  have h2 : Measurable fun xx : E3 => (‖azimuthal xx‖ ^ 2)⁻¹ :=
    ((continuous_azimuthal.norm.pow 2).measurable).inv
  exact hF.sub ((h1.mul h2.aestronglyMeasurable).smul hk)

/-- The source term is at most `‖s ψ u'_⊥‖_{L²(Ω_d)} ‖B'_⊥‖_{L²(Ω_d)}`. -/
theorem cowlingSource_le {uv Bv : E3 → E3} (hm : AEStronglyMeasurable (nonaxisymmetric uv) (volume.restrict Omd))
    (hBm : AEStronglyMeasurable (nonaxisymmetric Bv) (volume.restrict Omd))
    (hps : AEStronglyMeasurable (poloidalFlux Bv) (volume.restrict Omd)) :
    ENNReal.ofReal |cowlingSource Omd uv Bv|
      ≤ eLpNorm (fun xx => (poloidalFlux Bv xx * axisDistance xx) • meridional (nonaxisymmetric uv) xx) 2
          (volume.restrict Omd)
        * eLpNorm (meridional (nonaxisymmetric Bv)) 2 (volume.restrict Omd) := by
  set mm := (volume : Measure E3).restrict Omd with hmm
  have hW : AEStronglyMeasurable (fun xx => (poloidalFlux Bv xx * axisDistance xx)
      • meridional (nonaxisymmetric uv) xx) mm :=
    (hps.mul continuous_axisDistance.aestronglyMeasurable).smul (aestronglyMeasurable_meridional hm)
  have hB := aestronglyMeasurable_meridional hBm
  have h1 : ENNReal.ofReal |cowlingSource Omd uv Bv|
      ≤ ∫⁻ xx, ‖(poloidalFlux Bv xx * axisDistance xx) • meridional (nonaxisymmetric uv) xx‖ₑ
        * ‖meridional (nonaxisymmetric Bv) xx‖ₑ ∂mm := by
    rw [← Real.norm_eq_abs, ofReal_norm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun xx => ?_)
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_mul, norm_smul, norm_mul, mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_of_nonneg (axisDistance_nonneg xx)]
    exact abs_cross_azimuthal_le _ _ xx
  refine h1.trans ?_
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq mm Real.HolderConjugate.two_two hW.enorm hB.enorm
  simp only [Pi.mul_apply] at h2
  refine h2.trans (le_of_eq ?_)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hW,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hB]
  simp

end DynamoLaws
