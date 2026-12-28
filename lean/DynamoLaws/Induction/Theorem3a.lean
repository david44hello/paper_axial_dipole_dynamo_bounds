-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.RadialEigenvalue
public import DynamoLaws.Induction.Gronwall

/-!
# Theorem 3(a): radial induction in time, decay and the poloidal–toroidal partition
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient ENNReal NNReal

variable {mu0 rc ri ro emin : ℝ} {hh : ℝ → ℝ} {uu BB dB EE JJ : ℝ → E3 → E3}

theorem RadialDynamo.rc_nonneg (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ) : 0 ≤ rc := by
  rcases hS.core with h | h
  · rw [h]; exact hS.ri_nonneg
  · exact h.ge

theorem RadialDynamo.rc_le (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ) : rc ≤ ri := by
  rcases hS.core with h | h
  · exact h.le
  · rw [h]; exact hS.ri_nonneg

/-- The right side of the flux identity (radial_id). -/
def radialSource (ri ro : ℝ) (hh : ℝ → ℝ) (uv Bv : E3 → E3) : ℝ :=
  -(∫ xx in shell ri ro, ⟪xx, uv xx⟫ / hh ‖xx‖ * ⟪Bv xx, ∇ (radialField Bv) xx⟫)
    + (1 / 2) * ∫ xx in shell ri ro,
      radialField Bv xx ^ 2 * (⟪xx, uv xx⟫ / ‖xx‖) * (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2)

theorem RadialDynamo.energy (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ) :
    (∀ TT, 0 ≤ TT → IntervalIntegrable (fun tt => ∫ xx in shell rc ro,
        (hh ‖xx‖)⁻¹ * (radialField (BB tt) xx * ⟪xx, dB tt xx⟫)) volume 0 TT ∧
      (1 / 2) * (∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * radialField (BB TT) xx ^ 2)
          - (1 / 2) * (∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * radialField (BB 0) xx ^ 2)
        = ∫ tt in (0 : ℝ)..TT, ∫ xx in shell rc ro,
          (hh ‖xx‖)⁻¹ * (radialField (BB tt) xx * ⟪xx, dB tt xx⟫)) ∧
    ∀ᵐ tt, 0 < tt → HasDerivAt (fun ta => (1 / 2) * ∫ xx in shell rc ro,
        (hh ‖xx‖)⁻¹ * radialField (BB ta) xx ^ 2)
      (∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * (radialField (BB tt) xx * ⟪xx, dB tt xx⟫)) tt := by
  obtain ⟨KK, hL⟩ := hS.lipschitz
  exact weighted_energy_derivative hS.path (rho := fun xx => (hh ‖xx‖)⁻¹)
    ((hL.continuous.measurable.comp measurable_norm).inv) (CC := emin⁻¹) (fun xx => by
      have h1 := hS.emin_pos.trans_le (hS.lower ‖xx‖)
      rw [abs_of_pos (inv_pos.2 h1)]
      exact inv_anti₀ hS.emin_pos (hS.lower _))

theorem RadialDynamo.balance (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ) :
    ∀ᵐ tt, 0 < tt → (∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * (radialField (BB tt) xx * ⟪xx, dB tt xx⟫))
      = -(∫ xx, ‖∇ (radialField (BB tt)) xx‖ ^ 2) + radialSource ri ro hh (uu tt) (BB tt) := by
  obtain ⟨KK, hL⟩ := hS.lipschitz
  filter_upwards [hS.at_time, hS.regular] with tt h1 h2 ht
  have := radial_identity_at hS.rc_nonneg hS.rc_le hS.ri_lt hL hS.emin_pos hS.lower (h1 ht) (h2 ht)
  unfold radialSource
  linarith

/-- **Theorem 3(a), equation (radial_id).** For almost every `t > 0`,
`½ d/dt ∫ w²/η + ∫_{ℝ³} |∇w|² = -∫_{Ω_fl} (r u_r/η) B·∇w + ½ ∫_{Ω_fl} w² u_r η'/η²`, `w = r B_r`. -/
theorem theorem_3a_identity (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ) :
    ∀ᵐ tt, 0 < tt → HasDerivAt (fun ta => (1 / 2) * ∫ xx in shell rc ro,
        (hh ‖xx‖)⁻¹ * radialField (BB ta) xx ^ 2)
      (-(∫ xx, ‖∇ (radialField (BB tt)) xx‖ ^ 2)
        + (-(∫ xx in shell ri ro, ⟪xx, uu tt xx⟫ / hh ‖xx‖ * ⟪BB tt xx, ∇ (radialField (BB tt)) xx⟫)
          + (1 / 2) * ∫ xx in shell ri ro, radialField (BB tt) xx ^ 2 * (⟪xx, uu tt xx⟫ / ‖xx‖)
            * (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2))) tt := by
  filter_upwards [hS.energy.2, hS.balance] with tt h1 h2 ht
  have h3 := h1 ht
  rw [h2 ht] at h3
  exact h3

/-- The Poincaré inequality for `w` on a shell inside the outer radius. -/
theorem RadialDynamo.poincare (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ) (rx : ℝ) :
    ∀ᵐ tt, 0 < tt → Integrable (fun xx => ‖∇ (radialField (BB tt)) xx‖ ^ 2) ∧
      IntegrableOn (fun xx => radialField (BB tt) xx ^ 2) (shell rx ro) ∧
      radialEigenvalue rx ro * ∫ xx in shell rx ro, radialField (BB tt) xx ^ 2
        ≤ ro ^ 2 * ∫ xx, ‖∇ (radialField (BB tt)) xx‖ ^ 2 := by
  filter_upwards [hS.at_time, hS.regular] with tt h1 h2 ht
  have h3 := h1 ht
  have hw := h2 ht
  have hJi := integrableOn_of_memLp_two (isBounded_shell' rc ro) h3.current
  have hin : IntegrableOn (fun xx => radialField (BB tt) xx ^ 2) (shell rx ro) :=
    ((hw.continuous.pow 2).continuousOn.integrableOn_compact
      (isBounded_shell' rx ro).isCompact_closure).mono_set subset_closure
  exact ⟨(integral_gradient_radialField_sq h3.field_cont h3.field_decay h3.field
      (measurableSet_shell rc ro) (isBounded_shell' rc ro) hJi hw).1, hin,
    radialEigenvalue_le (radialTrial_radialField h3.field_cont h3.field_decay h3.field
      (measurableSet_shell rc ro) (isBounded_shell' rc ro) hJi hw) hin⟩

/-- **Theorem 3(a), decay.** Without radial flow, `∫_{Ω_cond} η⁻¹ w²` decays at least at the rate
`2 η_min μ₁(χ_cond)/r_o²` under any toroidal flow and any radial diffusivity. -/
theorem theorem_3a_decay (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ)
    (hu : ∀ᵐ tt, 0 < tt → ∀ᵐ xx ∂(volume : Measure E3).restrict (shell ri ro), ⟪xx, uu tt xx⟫ = 0)
    {TT : ℝ} (hT : 0 ≤ TT) :
    ∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * radialField (BB TT) xx ^ 2
      ≤ (∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * radialField (BB 0) xx ^ 2)
        * Real.exp (-(2 * emin * radialEigenvalue rc ro / ro ^ 2) * TT) := by
  have hro : 0 < ro := lt_of_le_of_lt hS.ri_nonneg hS.ri_lt
  have hOc := measurableSet_shell rc ro
  have h1 := decay_of_integral (cc := 2 * emin * radialEigenvalue rc ro / ro ^ 2) hS.energy.1 (by
    filter_upwards [hS.balance, hS.poincare rc, hu] with tt a1 a2 a3 ht
    obtain ⟨-, hin, hP⟩ := a2 ht
    have h0 : radialSource ri ro hh (uu tt) (BB tt) = 0 := by
      have b1 : ∫ xx in shell ri ro, ⟪xx, uu tt xx⟫ / hh ‖xx‖
          * ⟪BB tt xx, ∇ (radialField (BB tt)) xx⟫ = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [a3 ht] with xx hx
        rw [hx]; simp
      have b2 : ∫ xx in shell ri ro, radialField (BB tt) xx ^ 2 * (⟪xx, uu tt xx⟫ / ‖xx‖)
          * (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [a3 ht] with xx hx
        rw [hx]; simp
      rw [radialSource, b1, b2]; simp
    rw [a1 ht, h0, add_zero]
    have h2 : emin * ∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * radialField (BB tt) xx ^ 2
        ≤ ∫ xx in shell rc ro, radialField (BB tt) xx ^ 2 := by
      rw [← integral_const_mul]
      apply integral_mono_of_nonneg _ hin
      · refine .of_forall fun xx => ?_
        have hp := hS.emin_pos.trans_le (hS.lower ‖xx‖)
        have := hS.emin_pos
        simp only []
        rw [← mul_assoc, ← div_eq_mul_inv]
        exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one hp).2 (hS.lower _))
      · refine .of_forall fun xx => ?_
        have hp := hS.emin_pos.trans_le (hS.lower ‖xx‖)
        have := hS.emin_pos
        simp only [Pi.zero_apply]
        positivity
    have h3 := mul_le_mul_of_nonneg_left h2 (radialEigenvalue_nonneg rc ro)
    have h4 := h3.trans hP
    rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith) hT
  linarith

end DynamoLaws
