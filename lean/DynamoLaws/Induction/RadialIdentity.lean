-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.RadialAmpere
public import DynamoLaws.Induction.RadialFaraday
public import DynamoLaws.Induction.Time

/-!
# Theorem 3(a): the `1/η(r)`-weighted radial flux identity
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient NNReal

theorem inner_cross_cross (aa bb cc dd : E3) :
    ⟪cross aa bb, cross cc dd⟫ = ⟪aa, cc⟫ * ⟪dd, bb⟫ - ⟪aa, dd⟫ * ⟪bb, cc⟫ := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  ring

theorem continuous_cross_fields {aa bb : E3 → E3} (ha : Continuous aa) (hb : Continuous bb) :
    Continuous fun xx => cross (aa xx) (bb xx) := by
  unfold cross
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ii => ?_)
  fin_cases ii <;> simp <;> fun_prop

theorem shell_subset {rc ri ro : ℝ} (hc : 0 ≤ rc) (hci : rc ≤ ri) : shell ri ro ⊆ shell rc ro := by
  rintro xx ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rcases h2 with h | h
  · exact Or.inl (lt_of_le_of_lt hci h)
  · exact Or.inr (le_antisymm (hci.trans h.le) hc)

theorem measurableSet_shell (ri ro : ℝ) : MeasurableSet (shell ri ro) := by
  unfold shell
  exact (measurableSet_lt measurable_norm measurable_const).inter
    ((measurableSet_lt measurable_const measurable_norm).union (MeasurableSet.const _))

theorem isBounded_shell' (ri ro : ℝ) : Bornology.IsBounded (shell ri ro) :=
  (Metric.isBounded_ball (x := (0 : E3)) (r := ro)).subset fun xx hx => by
    rw [mem_ball_zero_iff]; exact hx.1

/-- An `L²` field times a continuous field is integrable on a bounded set. -/
theorem integrableOn_inner_continuous {Om : Set E3} (hb : Bornology.IsBounded Om)
    (hO : MeasurableSet Om) {UU VV : E3 → E3} (hU : IntegrableOn UU Om) (hV : Continuous VV) :
    IntegrableOn (fun xx => ⟪UU xx, VV xx⟫) Om := by
  obtain ⟨CC, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hV.continuousOn
  refine Integrable.mono' (hU.norm.mul_const CC) (hU.aestronglyMeasurable.inner
    hV.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hO] with xx hx
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hC xx (subset_closure hx)) (norm_nonneg _))

theorem integrableOn_of_memLp_two {Om : Set E3} (hb : Bornology.IsBounded Om) {UU : E3 → E3}
    (hU : MemLp UU 2 (volume.restrict Om)) : IntegrableOn UU Om := by
  have : IsFiniteMeasure ((volume : Measure E3).restrict Om) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  exact hU.integrable one_le_two

theorem deriv_inv_of_pos {hh : ℝ → ℝ} (hp : ∀ rr, 0 < hh rr) (rr : ℝ) :
    deriv (fun ss => (hh ss)⁻¹) rr = -(deriv hh rr / hh rr ^ 2) := by
  by_cases hd : DifferentiableAt ℝ hh rr
  · rw [deriv_fun_inv'' hd (hp rr).ne', neg_div]
  · have h1 : ¬DifferentiableAt ℝ (fun ss => (hh ss)⁻¹) rr := by
      intro h2
      apply hd
      have h3 := h2.fun_inv (inv_ne_zero (hp rr).ne')
      simpa only [inv_inv] using h3
    rw [deriv_zero_of_not_differentiableAt h1, deriv_zero_of_not_differentiableAt hd]; simp

theorem lipschitzWith_inv {hh : ℝ → ℝ} {KK : ℝ≥0} (hL : LipschitzWith KK hh) {emin : ℝ}
    (he : 0 < emin) (hlo : ∀ rr, emin ≤ hh rr) :
    LipschitzWith (KK * (Real.toNNReal emin ^ 2)⁻¹) fun rr => (hh rr)⁻¹ := by
  apply LipschitzWith.of_dist_le_mul
  intro r1 r2
  have h1 := he.trans_le (hlo r1)
  have h2 := he.trans_le (hlo r2)
  have h3 := hL.dist_le_mul r1 r2
  rw [Real.dist_eq] at h3 ⊢
  rw [inv_sub_inv h1.ne' h2.ne', abs_div, abs_of_pos (mul_pos h1 h2), abs_sub_comm]
  have h4 : emin ^ 2 ≤ hh r1 * hh r2 := by
    rw [sq]; exact mul_le_mul (hlo r1) (hlo r2) he.le h1.le
  calc |hh r1 - hh r2| / (hh r1 * hh r2) ≤ (KK * dist r1 r2) / emin ^ 2 := by gcongr
    _ = _ := by
        push_cast [Real.coe_toNNReal emin he.le]
        ring

/-- **Theorem 3(a), equation (radial_id), at one instant.** `Om = {rc < r < ro}` is the conductor
(`rc = ri`, or `rc = 0` for a solid conducting inner core), `ri < r < ro` the fluid and
`η(x) = h(|x|)` with a Lipschitz function `h ≥ η_min > 0`. With `w = x·B = r B_r`,
`∫ η⁻¹ w ∂ₜw + ∫_{ℝ³} |∇w|² = -∫ (r u_r/η) B·∇w + ½ ∫ w² u_r η'/η²`. The toroidal flow does not
occur. -/
theorem radial_identity_at {mu0 rc ri ro : ℝ} (hc : 0 ≤ rc) (hci : rc ≤ ri) (hio : ri < ro)
    {hh : ℝ → ℝ} {KK : ℝ≥0} (hL : LipschitzWith KK hh) {emin : ℝ} (he : 0 < emin)
    (hlo : ∀ rr, emin ≤ hh rr) {uu BB dB EE JJ : E3 → E3}
    (hS : InductionAt mu0 (shell rc ro) (shell ri ro) (fun xx => hh ‖xx‖) uu BB dB EE JJ)
    (hw : ContDiff ℝ 1 (radialField BB)) :
    (∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * (radialField BB xx * ⟪xx, dB xx⟫))
        + ∫ xx, ‖∇ (radialField BB) xx‖ ^ 2
      = -(∫ xx in shell ri ro, ⟪xx, uu xx⟫ / hh ‖xx‖ * ⟪BB xx, ∇ (radialField BB) xx⟫)
        + (1 / 2) * ∫ xx in shell ri ro,
          radialField BB xx ^ 2 * (⟪xx, uu xx⟫ / ‖xx‖) * (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2) := by
  have hpos : ∀ rr, 0 < hh rr := fun rr => he.trans_le (hlo rr)
  have hOc := measurableSet_shell rc ro
  have hOf := measurableSet_shell ri ro
  have hbc := isBounded_shell' rc ro
  have hbf := isBounded_shell' ri ro
  have hsub := shell_subset (ro := ro) hc hci
  set ww := radialField BB with hww
  have hgw : Continuous (∇ ww) := continuous_gradient hw
  have hT : Continuous fun xx => cross (∇ ww xx) xx := continuous_cross_fields hgw continuous_id
  have hhc : Continuous fun xx : E3 => (hh ‖xx‖)⁻¹ :=
    (hL.continuous.comp continuous_norm).inv₀ fun xx => (hpos _).ne'
  have hJi := integrableOn_of_memLp_two hbc hS.current
  have hui := integrableOn_of_memLp_two hbc hS.velocity
  have huf : IntegrableOn uu (shell ri ro) := hui.mono_set hsub
  have h1 := (integral_gradient_radialField_sq hS.field_cont hS.field_decay hS.field hOc hbc hJi hw).2
  have h2 := integral_rate_radial hc (lt_of_le_of_lt hci hio) hS.rate_int hS.electric_int hS.faraday hw
    (rho := fun rr => (hh rr)⁻¹) (hL.continuous.measurable.inv) (CC := emin⁻¹) (fun rr => by
      rw [abs_of_pos (inv_pos.2 (hpos rr))]; exact inv_anti₀ he (hlo rr))
  -- the electric term
  have hIJ : IntegrableOn (fun xx => ⟪JJ xx, cross (∇ ww xx) xx⟫) (shell rc ro) :=
    integrableOn_inner_continuous hbc hOc hJi hT
  have hV1 : Continuous fun xx => ((hh ‖xx‖)⁻¹ * ww xx) • ∇ ww xx :=
    (hhc.mul hw.continuous).smul hgw
  have hV2 : Continuous fun xx => ((hh ‖xx‖)⁻¹ * ⟪BB xx, ∇ ww xx⟫) • xx :=
    (hhc.mul (hS.field_cont.inner hgw)).smul continuous_id
  have hI1 := integrableOn_inner_continuous hbc hOc hui hV1
  have hI2 := integrableOn_inner_continuous hbc hOc hui hV2
  have h3 : ∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * ⟪EE xx, cross (∇ ww xx) xx⟫
      = mu0 * (∫ xx in shell rc ro, ⟪JJ xx, cross (∇ ww xx) xx⟫)
        - ((∫ xx in shell rc ro, ⟪uu xx, ((hh ‖xx‖)⁻¹ * ww xx) • ∇ ww xx⟫)
          - ∫ xx in shell rc ro, ⟪uu xx, ((hh ‖xx‖)⁻¹ * ⟪BB xx, ∇ ww xx⟫) • xx⟫) := by
    rw [← integral_sub hI1 hI2, ← integral_const_mul, ← integral_sub (hIJ.const_mul _) (hI1.fun_sub hI2)]
    apply integral_congr_ae
    filter_upwards [hS.ohm] with xx hx
    have hne := (hpos ‖xx‖).ne'
    rw [hx, inner_sub_left, real_inner_smul_left, inner_cross_cross, real_inner_smul_right,
      real_inner_smul_right, show ⟪xx, BB xx⟫ = ww xx from rfl]
    field_simp
  -- restriction to the fluid
  have hres : ∀ VV : E3 → E3, ∫ xx in shell rc ro, ⟪uu xx, VV xx⟫ = ∫ xx in shell ri ro, ⟪uu xx, VV xx⟫ := by
    intro VV
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hOc.nullMeasurableSet hsub
    have h4 := (ae_restrict_iff' hOc).1 hS.solid
    filter_upwards [h4] with xx hx hd
    rw [hx hd.1 hd.2, inner_zero_left]
  -- the advection term
  have h5 := integral_radial_weight hOf hbf huf hS.incompressible (hw.pow 2)
    (lipschitzWith_inv hL he hlo)
  have hgsq : ∀ xx, ∇ (fun yy => ww yy ^ 2) xx = (2 * ww xx) • ∇ ww xx := by
    intro xx
    have hd := (hw.differentiable one_ne_zero xx).hasGradientAt
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt] at hd ⊢
    have := hd.pow 2
    convert this using 1
    ext yy
    simp [real_inner_smul_left]
  have hIr : IntegrableOn (fun xx => ww xx ^ 2 * (⟪xx, uu xx⟫ / ‖xx‖) * (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2))
      (shell ri ro) := by
    obtain ⟨CC, hCC⟩ := hbf.isCompact_closure.exists_bound_of_continuousOn hw.continuous.continuousOn
    refine Integrable.mono' (huf.norm.const_mul (CC ^ 2 * (KK / emin ^ 2))) ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun xx => ⟪xx, uu xx⟫) (volume.restrict (shell ri ro)) :=
        aestronglyMeasurable_id.inner huf.aestronglyMeasurable
      have hm2 : Measurable fun xx : E3 => ‖xx‖⁻¹ := measurable_norm.inv
      have hm3 : Measurable fun xx : E3 => deriv hh ‖xx‖ / hh ‖xx‖ ^ 2 :=
        ((measurable_deriv hh).comp measurable_norm).div
          ((hL.continuous.measurable.comp measurable_norm).pow_const 2)
      exact ((hw.continuous.pow 2).aestronglyMeasurable.mul
        (hm1.mul hm2.aestronglyMeasurable)).mul hm3.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hOf] with xx hx
      have hC := hCC xx (subset_closure hx)
      have b1 : ‖ww xx ^ 2‖ ≤ CC ^ 2 := by rw [norm_pow]; gcongr
      have b2 : ‖⟪xx, uu xx⟫ / ‖xx‖‖ ≤ ‖uu xx‖ := by
        rw [norm_div, norm_norm]
        rcases (norm_nonneg xx).eq_or_lt with h | h
        · rw [← h, div_zero]; exact norm_nonneg _
        · rw [div_le_iff₀ h, mul_comm]; exact norm_inner_le_norm _ _
      have b3 : ‖deriv hh ‖xx‖ / hh ‖xx‖ ^ 2‖ ≤ KK / emin ^ 2 := by
        rw [norm_div, norm_pow, Real.norm_of_nonneg (hpos _).le]
        gcongr
        · exact norm_deriv_le_of_lipschitz hL
        · exact hlo _
      calc ‖ww xx ^ 2 * (⟪xx, uu xx⟫ / ‖xx‖) * (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2)‖
          = ‖ww xx ^ 2‖ * ‖⟪xx, uu xx⟫ / ‖xx‖‖ * ‖deriv hh ‖xx‖ / hh ‖xx‖ ^ 2‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ CC ^ 2 * ‖uu xx‖ * (KK / emin ^ 2) := by gcongr
        _ = _ := by ring
  have h6 : ∫ xx in shell ri ro, ⟪uu xx, ((hh ‖xx‖)⁻¹ * ww xx) • ∇ ww xx⟫
      = (1 / 2) * ∫ xx in shell ri ro, ww xx ^ 2 * (⟪xx, uu xx⟫ / ‖xx‖) * (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2) := by
    have e1 : ∫ xx in shell ri ro, ((hh ‖xx‖)⁻¹ * ⟪uu xx, ∇ (fun yy => ww yy ^ 2) xx⟫
          + deriv (fun ss => (hh ss)⁻¹) ‖xx‖ * (⟪uu xx, xx⟫ / ‖xx‖) * ww xx ^ 2)
        = 2 * (∫ xx in shell ri ro, ⟪uu xx, ((hh ‖xx‖)⁻¹ * ww xx) • ∇ ww xx⟫)
          - ∫ xx in shell ri ro, ww xx ^ 2 * (⟪xx, uu xx⟫ / ‖xx‖) * (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2) := by
      rw [← integral_const_mul, ← integral_sub ((hI1.mono_set hsub).const_mul 2) hIr]
      apply integral_congr_ae
      refine .of_forall fun xx => ?_
      simp only []
      rw [hgsq, deriv_inv_of_pos hpos, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm xx (uu xx)]
      ring
    rw [e1] at h5
    linarith
  have h7 : ∫ xx in shell ri ro, ⟪uu xx, ((hh ‖xx‖)⁻¹ * ⟪BB xx, ∇ ww xx⟫) • xx⟫
      = ∫ xx in shell ri ro, ⟪xx, uu xx⟫ / hh ‖xx‖ * ⟪BB xx, ∇ ww xx⟫ := by
    apply integral_congr_ae
    refine .of_forall fun xx => ?_
    simp only []
    rw [real_inner_smul_right, real_inner_comm xx (uu xx)]; ring
  have h8 : ∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * (ww xx * ⟪xx, dB xx⟫)
      = ∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * (⟪xx, dB xx⟫ * ww xx) := by
    congr 1; ext xx; ring
  have h9 : ∫ xx, ‖∇ ww xx‖ ^ 2 = mu0 * ∫ xx in shell rc ro, ⟪JJ xx, cross (∇ ww xx) xx⟫ := h1
  rw [hres, hres, h6, h7] at h3
  rw [← h8, h3] at h2
  have h10 : (∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * (ww xx * ⟪xx, dB xx⟫)) + ∫ xx, ‖∇ ww xx‖ ^ 2
      = -(∫ xx in shell ri ro, ⟪xx, uu xx⟫ / hh ‖xx‖ * ⟪BB xx, ∇ ww xx⟫)
        + (1 / 2) * ∫ xx in shell ri ro,
          ww xx ^ 2 * (⟪xx, uu xx⟫ / ‖xx‖) * (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2) := by
    linarith
  exact h10

end DynamoLaws
