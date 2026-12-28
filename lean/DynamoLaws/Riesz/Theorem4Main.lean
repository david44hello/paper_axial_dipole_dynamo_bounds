-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Riesz.Theorem4
public import DynamoLaws.Riesz.Korn
public import DynamoLaws.Riesz.FieldOfCurrent

/-!
# Theorem 4: statements for sustained dynamos
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {mu0 : ℝ} {Om : Set E3} {sg : E3 → ℝ} {uu BB JJ : ℝ → E3 → E3}

/-- At almost every time the field is the Biot–Savart field of `μ₀ J 1_Ω`. -/
theorem DissipativeSolution.biot_savart (hS : DissipativeSolution mu0 Om sg uu BB JJ) :
    ∀ᵐ tt, 0 < tt → BB tt =ᵐ[volume] fun xx => mu0 • biotSavart (Om.indicator (JJ tt)) xx := by
  filter_upwards [hS.current, hS.field] with tt h1 h2 ht
  exact biotSavart_of_isFieldOf hS.isOpen.measurableSet hS.bounded (h1 ht).1 (hS.finite_energy tt ht.le) (h2 ht)

/-- The energy inequality of Theorem 4(a) for a real bound `UU` of the weighted velocity norm. -/
theorem energy_le (hT : TalentiInequality) (hS : DissipativeSolution mu0 Om sg uu BB JJ)
    {ss rr : ℝ≥0∞} (hss : 3 ≤ ss) (hrr : 3 ≤ rr) (hsr : ss⁻¹ + rr⁻¹ = 3⁻¹)
    (hsg : eLpNorm (fun xx => Real.sqrt (sg xx)) rr (volume.restrict Om) ≠ ∞) {TT : ℝ}
    (hTT : 0 < TT) {UU : ℝ≥0∞} (hU : UU ≠ ∞)
    (hu : ∀ᵐ tt, tt ∈ Ioc 0 TT →
      eLpNorm (fun xx => Real.sqrt (sg xx) • uu tt xx) ss (volume.restrict Om) ≤ UU) :
    ∫ tt in (0 : ℝ)..TT, (ohmic Om sg (JJ tt)).toReal
      ≤ magneticEnergy mu0 (BB 0) + mu0 * sobolevS3 * UU.toReal
        * (eLpNorm (fun xx => Real.sqrt (sg xx)) rr (volume.restrict Om)).toReal
        * ∫ tt in (0 : ℝ)..TT, (ohmic Om sg (JJ tt)).toReal := by
  set RN := eLpNorm (fun xx => Real.sqrt (sg xx)) rr (volume.restrict Om) with hRN
  have hc0 : 0 ≤ mu0 * sobolevS3 := mul_nonneg hS.mu0_pos.le sobolevS3_pos.le
  have hbal := hS.balance TT hTT.le
  have hE : 0 ≤ magneticEnergy mu0 (BB TT) := by
    have := hS.mu0_pos
    unfold magneticEnergy
    have h1 : 0 ≤ ∫ xx, ‖BB TT xx‖ ^ 2 := integral_nonneg fun xx => by positivity
    positivity
  have hpow : ∫ tt in (0 : ℝ)..TT,
        ∫ xx in Om ∩ {xx | 0 < sg xx}, ⟪cross (uu tt xx) (BB tt xx), JJ tt xx⟫
      ≤ ∫ tt in (0 : ℝ)..TT, mu0 * sobolevS3 * UU.toReal * RN.toReal
          * (ohmic Om sg (JJ tt)).toReal := by
    apply intervalIntegral.integral_mono_ae_restrict hTT.le (hS.power TT)
      ((hS.dissipation TT).const_mul _)
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have hne : ∀ᵐ tt : ℝ, tt ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hS.current, hS.biot_savart, hu, hne] with tt h1 h2 h3 h4 h5
    have ht : 0 < tt := lt_of_le_of_ne h5.1 (Ne.symm h4)
    have hut := h3 ⟨ht, h5.2⟩
    have hb := trilinear_bound hT hS.mu0_pos hS.isOpen hS.bounded hS.sigma_nonneg hS.sigma_meas
      (hS.u_meas tt) (h1 ht).1 (h1 ht).2 (h2 ht) hss hrr hsr (ne_top_of_le_ne_top hU hut) hsg
    have hb2 := hb.trans (mul_le_mul_left (mul_le_mul_left (mul_le_mul_right hut _) _) _)
    have hfin : ENNReal.ofReal (mu0 * sobolevS3) * UU * RN * ohmic Om sg (JJ tt) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU) hsg)
        (h1 ht).2
    have hb3 := ENNReal.toReal_mono hfin hb2
    rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at hb3
    exact (le_abs_self _).trans hb3
  rw [intervalIntegral.integral_const_mul] at hpow
  linarith

/-- **Theorem 4(a), equation (rt_mult).** For `1/s + 1/r = 1/3` with `s, r ∈ [3, ∞]`, and finite
`‖σ^{1/2} u‖_{L^∞_t L^s}` and `‖σ^{1/2}‖_{L^r}`, every `T > 0` obeys
`∫₀ᵀ Φ_Ω ≤ E(0) + μ₀ S₃ (sup_{t ≤ T} ‖σ^{1/2} u‖_{L^s}) ‖σ^{1/2}‖_{L^r} ∫₀ᵀ Φ_Ω`. -/
theorem theorem_4a (hT : TalentiInequality) (hS : DissipativeSolution mu0 Om sg uu BB JJ)
    {ss rr : ℝ≥0∞} (hss : 3 ≤ ss) (hrr : 3 ≤ rr) (hsr : ss⁻¹ + rr⁻¹ = 3⁻¹)
    (hsg : eLpNorm (fun xx => Real.sqrt (sg xx)) rr (volume.restrict Om) ≠ ∞)
    (hu : essSup (fun tt => eLpNorm (fun xx => Real.sqrt (sg xx) • uu tt xx) ss
      (volume.restrict Om)) (volume.restrict (Ioi 0)) ≠ ∞) {TT : ℝ} (hTT : 0 < TT) :
    ∫ tt in (0 : ℝ)..TT, (ohmic Om sg (JJ tt)).toReal
      ≤ magneticEnergy mu0 (BB 0) + mu0 * sobolevS3
        * (essSup (fun tt => eLpNorm (fun xx => Real.sqrt (sg xx) • uu tt xx) ss
            (volume.restrict Om)) (volume.restrict (Ioc 0 TT))).toReal
        * (eLpNorm (fun xx => Real.sqrt (sg xx)) rr (volume.restrict Om)).toReal
        * ∫ tt in (0 : ℝ)..TT, (ohmic Om sg (JJ tt)).toReal := by
  have hle : essSup (fun tt => eLpNorm (fun xx => Real.sqrt (sg xx) • uu tt xx) ss
      (volume.restrict Om)) (volume.restrict (Ioc 0 TT)) ≤ essSup (fun tt =>
      eLpNorm (fun xx => Real.sqrt (sg xx) • uu tt xx) ss (volume.restrict Om))
      (volume.restrict (Ioi 0)) :=
    essSup_mono_measure (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
  refine energy_le hT hS hss hrr hsr hsg hTT (ne_top_of_le_ne_top hu hle) ?_
  rw [← ae_restrict_iff' measurableSet_Ioc]
  exact ENNReal.ae_le_essSup _

/-- **Theorem 4(a), equation (rt_thresh).** A sustained or growing dynamo, `∫₀^∞ Φ_Ω = ∞`, obeys
`μ₀ (sup_t ‖σ^{1/2} u‖_{L^s}) ‖σ^{1/2}‖_{L^r} ≥ 1/S₃`. -/
theorem theorem_4a_threshold (hT : TalentiInequality)
    (hS : DissipativeSolution mu0 Om sg uu BB JJ) {ss rr : ℝ≥0∞} (hss : 3 ≤ ss) (hrr : 3 ≤ rr)
    (hsr : ss⁻¹ + rr⁻¹ = 3⁻¹)
    (hsg : eLpNorm (fun xx => Real.sqrt (sg xx)) rr (volume.restrict Om) ≠ ∞)
    (hsus : Tendsto (fun TT => ∫ tt in (0 : ℝ)..TT, (ohmic Om sg (JJ tt)).toReal) atTop atTop) :
    ENNReal.ofReal (1 / sobolevS3) ≤ ENNReal.ofReal mu0
      * essSup (fun tt => eLpNorm (fun xx => Real.sqrt (sg xx) • uu tt xx) ss (volume.restrict Om))
          (volume.restrict (Ioi 0))
      * eLpNorm (fun xx => Real.sqrt (sg xx)) rr (volume.restrict Om) := by
  set UU := essSup (fun tt => eLpNorm (fun xx => Real.sqrt (sg xx) • uu tt xx) ss
    (volume.restrict Om)) (volume.restrict (Ioi 0)) with hUU
  set RN := eLpNorm (fun xx => Real.sqrt (sg xx)) rr (volume.restrict Om) with hRN
  have hmu := hS.mu0_pos
  have hS3 := sobolevS3_pos
  -- the energy inequality for any finite bound of the velocity norm
  have key : ∀ VV : ℝ≥0∞, UU ≤ VV → VV ≠ ∞ → 1 ≤ mu0 * sobolevS3 * VV.toReal * RN.toReal := by
    intro VV hV hVt
    by_contra hcon
    push Not at hcon
    set cc := mu0 * sobolevS3 * VV.toReal * RN.toReal with hcc
    have hall : ∀ TT, 0 < TT → ∫ tt in (0 : ℝ)..TT, (ohmic Om sg (JJ tt)).toReal
        ≤ magneticEnergy mu0 (BB 0) / (1 - cc) := by
      intro TT hTT
      have h1 := energy_le hT hS hss hrr hsr hsg hTT hVt (by
        have h2 : ∀ᵐ tt ∂(volume : Measure ℝ).restrict (Ioi 0),
            eLpNorm (fun xx => Real.sqrt (sg xx) • uu tt xx) ss (volume.restrict Om) ≤ UU :=
          ENNReal.ae_le_essSup _
        rw [ae_restrict_iff' measurableSet_Ioi] at h2
        filter_upwards [h2] with tt h3 h4
        exact (h3 h4.1).trans hV)
      rw [le_div_iff₀ (by linarith)]
      rw [← hcc] at h1
      linarith
    obtain ⟨T1, hT1⟩ := (hsus.eventually (eventually_gt_atTop
      (magneticEnergy mu0 (BB 0) / (1 - cc)))).and (eventually_gt_atTop 0) |>.exists
    exact absurd (hall T1 hT1.2) (not_le.2 hT1.1)
  by_cases hUt : UU = ∞
  · -- an infinite supremum: the product is infinite because `‖σ^{1/2}‖` is positive
    by_cases hR0 : RN = 0
    · exfalso
      have hk := hsus.eventually (eventually_gt_atTop 0) |>.and (eventually_gt_atTop 0) |>.exists
      obtain ⟨T1, h1, h2⟩ := hk
      have hz : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, sg xx = 0 := by
        have hrr0 : rr ≠ 0 := by intro h; rw [h] at hrr; exact absurd hrr (by norm_num)
        have h3 := (eLpNorm_eq_zero_iff hrr0).1 hR0
        filter_upwards [h3] with xx h4
        exact (Real.sqrt_eq_zero (hS.sigma_nonneg xx)).1 h4
      have hzero : ∫ tt in (0 : ℝ)..T1, (ohmic Om sg (JJ tt)).toReal = 0 := by
        apply intervalIntegral.integral_zero_ae
        filter_upwards [hS.current] with tt h5 h6
        rw [uIoc_of_le h2.le] at h6
        obtain ⟨-, h7⟩ := h5 h6.1
        have h8 := (ENNReal.toReal_eq_zero_iff (ohmic Om sg (JJ tt))).2 (Or.inl ?_)
        · exact h8
        · obtain ⟨h9, h10⟩ := eLpNorm_weightedAmplitude hS.isOpen.measurableSet hS.sigma_nonneg
            hS.sigma_meas (h5 h6.1).1.aestronglyMeasurable h7
          have h13 : ohmic Om sg (JJ tt) = ∫⁻ _ in Om, (0 : ℝ≥0∞) := by
            apply lintegral_congr_ae
            filter_upwards [hz, h10] with xx h11 h12
            simp [h12 h11]
          rw [h13, lintegral_zero]
      rw [hzero] at h1
      exact lt_irrefl _ h1
    · rw [hUt, ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hmu),
        ENNReal.top_mul hR0]
      exact le_top
  · have h1 := key UU le_rfl hUt
    have h2 : ENNReal.ofReal mu0 * UU * RN = ENNReal.ofReal (mu0 * UU.toReal * RN.toReal) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hmu.le, ENNReal.ofReal_toReal hUt,
        ENNReal.ofReal_toReal hsg]
    rw [h2]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hS3]
    linarith

/-- The value `1/S₃ = √3 (π²/4)^{1/3}`. -/
theorem one_div_sobolevS3 : 1 / sobolevS3 = Real.sqrt 3 * (Real.pi ^ 2 / 4) ^ (1 / 3 : ℝ) := by
  have hp := Real.pi_pos
  have h1 : (4 / Real.pi ^ 2 : ℝ) = (Real.pi ^ 2 / 4)⁻¹ := by rw [inv_div]
  rw [sobolevS3, h1, Real.inv_rpow (by positivity), one_div, mul_inv, inv_inv, inv_inv]

end DynamoLaws
