-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.CowlingCore
public import DynamoLaws.Riesz.Theorem4

/-!
# Theorem 1: time-averaged Cowling bounds
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal NNReal

variable {mu0 eta : ℝ} {Om Omfl Omd : Set E3} {uu BB dB EE JJ : ℝ → E3 → E3}

/-- The common form of the time-averaged bounds: if `‖s ψ u'_⊥‖_{L²(Ω_d)} ≤ ‖∇ψ‖_{L²} X(t)`, then
`k η² ⟨‖∇ψ‖²⟩ ≤ ⟨k X² ‖B'_⊥‖²⟩`. -/
theorem cowling_core (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, poloidalFlux (BB tt) xx ^ 2 ≤ CC) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {kk : ℝ} (hk : 0 ≤ kk) {XX FF : ℝ → ℝ≥0∞}
    (hX : ∀ᵐ tt, 0 < tt → eLpNorm (fun xx => (poloidalFlux (BB tt) xx * axisDistance xx)
        • meridional (nonaxisymmetric (uu tt)) xx) 2 (volume.restrict Omd)
      ≤ ENNReal.ofReal (Real.sqrt (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)) * XX tt)
    (hF : ∀ᵐ tt, 0 < tt → ENNReal.ofReal kk * (XX tt
      * eLpNorm (meridional (nonaxisymmetric (BB tt))) 2 (volume.restrict Omd)) ^ 2 ≤ FF tt)
    {LG LF : ℝ≥0∞}
    (hLG : HasTimeAverage Tk (fun tt => ENNReal.ofReal (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)) LG)
    (hLF : HasTimeAverage Tk FF LF) : ENNReal.ofReal (kk * eta ^ 2) * LG ≤ LF := by
  rcases hk.eq_or_lt with hk0 | hkp
  · rw [← hk0]; simp
  have he := hS.eta_pos
  refine average_of_linear hT (cc := 2 * kk * eta) (CC := CC) (by positivity)
    (fun tt => integral_nonneg fun xx => by positivity) hS.energy.1 ?_ ?_ hLG hLF
  · intro TT hTT
    have h0 : 0 ≤ ∫ xx in Om, poloidalFlux (BB TT) xx ^ 2 := integral_nonneg fun xx => by positivity
    rw [abs_of_nonneg (by positivity)]
    linarith [hbd TT hTT]
  filter_upwards [hS.at_time, hS.balance, hX, hF] with tt a1 a2 a3 a4 ht hfin
  have hI := a1 ht
  have hB := hI.field_cont
  have hOd := hS.support_meas
  have hbd' : Bornology.IsBounded Omd := hS.bounded.subset hS.support_subset
  have hui := integrableOn_of_memLp_two hS.bounded hI.velocity
  have hUm : IntegrableOn (axMeanField (uu tt)) Om :=
    (integral_axMean_cross hS.isOpen.measurableSet hS.bounded hS.axisymmetric
      (XX := fun _ => 0) continuous_const (fun _ _ => rfl) hui hB).1
  have hm : AEStronglyMeasurable (nonaxisymmetric (uu tt)) (volume.restrict Omd) :=
    ((hui.sub hUm).mono_set hS.support_subset).aestronglyMeasurable
  have hBm : AEStronglyMeasurable (nonaxisymmetric (BB tt)) (volume.restrict Omd) :=
    (hB.sub (continuous_axMeanField hB)).aestronglyMeasurable
  have hps := (contDiff_poloidalFlux hB hI.field.gauss).continuous.aestronglyMeasurable
    (μ := volume.restrict Omd)
  have h1 := cowlingSource_le hm hBm hps
  set Aq := ∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2 with hAq
  have hA0 : 0 ≤ Aq := integral_nonneg fun xx => by positivity
  set bb := eLpNorm (meridional (nonaxisymmetric (BB tt))) 2 (volume.restrict Omd) with hbb
  have h2 : ENNReal.ofReal |cowlingSource Omd (uu tt) (BB tt)|
      ≤ ENNReal.ofReal (Real.sqrt Aq) * (XX tt * bb) := by
    refine h1.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left (a3 ht) _
  have hP : XX tt * bb ≠ ∞ := by
    intro h
    apply hfin
    have h3 := a4 ht
    rw [h, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (by
      rwa [Ne, ENNReal.ofReal_eq_zero, not_le])] at h3
    exact top_le_iff.1 h3
  have h4 : |cowlingSource Omd (uu tt) (BB tt)| ≤ (XX tt * bb).toReal * Real.sqrt Aq := by
    have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP) h2
    rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h5
    linarith
  have h6 : eta * Aq + ∫ xx in Om, poloidalFlux (BB tt) xx * poloidalFlux (dB tt) xx
      ≤ (XX tt * bb).toReal * Real.sqrt Aq := by
    rw [a2 ht]
    linarith [le_abs_self (cowlingSource Omd (uu tt) (BB tt))]
  have h7 := young_sq he hA0 h6
  have h8 : kk * (XX tt * bb).toReal ^ 2 ≤ (FF tt).toReal := by
    have h9 := ENNReal.toReal_mono hfin (a4 ht)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk, ENNReal.toReal_pow] at h9
  have h10 := mul_le_mul_of_nonneg_left h7 hk
  linarith

theorem memLp_six_of_decay {ff : E3 → ℝ} (hf : Continuous ff) {CC : ℝ} (hC : 0 ≤ CC)
    (hd : ∀ xx, |ff xx| ≤ CC / (1 + ‖xx‖)) : MemLp ff 6 volume := by
  have h1 : MemLp (fun xx : E3 => (1 + ‖xx‖)⁻¹) 6 volume := by
    have hpp : ∀ xx : E3, 1 + ‖xx‖ ≠ 0 := fun xx => by positivity
    have hc : Continuous fun xx : E3 => (1 + ‖xx‖)⁻¹ := (continuous_const.add continuous_norm).inv₀ hpp
    rw [← integrable_norm_rpow_iff hc.aestronglyMeasurable (by norm_num) (by norm_num)]
    have h2 := integrable_one_add_norm (E := E3) (μ := volume) (r := 6) (by
      rw [finrank_euclideanSpace_fin]; norm_num)
    refine h2.congr (.of_forall fun xx => ?_)
    have hp : 0 < 1 + ‖xx‖ := by positivity
    simp only [Real.norm_of_nonneg (inv_pos.2 hp).le, ENNReal.toReal_ofNat]
    rw [Real.rpow_neg hp.le, Real.inv_rpow hp.le]
  refine (h1.const_mul CC).mono hf.aestronglyMeasurable (.of_forall fun xx => ?_)
  have hp : 0 ≤ CC * (1 + ‖xx‖)⁻¹ := mul_nonneg hC (inv_nonneg.2 (by positivity))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hp]
  exact hd xx

/-- Properties of the flux function of a solution at one instant: it is a trial function for
`Λ`, and Talenti's inequality holds for it. -/
theorem flux_properties {BB : E3 → E3} {mu0 : ℝ} {JJ : E3 → E3} (hO : MeasurableSet Om)
    (hb : Bornology.IsBounded Om) (hB : Continuous BB)
    (hdec : ∃ CC R0 : ℝ, 0 < R0 ∧ ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3)
    (hF : IsFieldOf mu0 Om JJ BB) (hJ : IntegrableOn JJ Om) :
    AxisymmetricTrial (poloidalFlux BB) (∇ (poloidalFlux BB)) := by
  have hc := contDiff_poloidalFlux hB hF.gauss
  obtain ⟨CC, hC, hd⟩ := poloidalFlux_decay hB hdec hF.gauss
  exact {
    memLp := memLp_six_of_decay hc.continuous hC fun xx => (hd xx).1
    gradient_mem := by
      rw [memLp_two_iff_integrable_sq_norm (continuous_gradient hc).aestronglyMeasurable]
      exact (integral_gradient_poloidalFlux_sq hB hdec hF hO hb hJ).1
    weak_gradient := fun te hte hs ii =>
      weak_gradient_of_contDiff hc (hte.of_le (by exact_mod_cast le_top)) hs ii
    axisymmetric := fun tt => .of_forall (poloidalFlux_rotZ BB tt) }

theorem cowlingEigenvalue_nonneg (DD : Set E3) : 0 ≤ cowlingEigenvalue DD := by
  apply Real.sInf_nonneg
  rintro qq ⟨ph, GG, -, h1, rfl⟩
  have h2 : 0 ≤ ∫ xx, ‖GG xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  positivity

/-- The defining inequality of `Λ_D`. -/
theorem cowlingEigenvalue_le {DD : Set E3} {ph : E3 → ℝ} {GG : E3 → E3} (h : AxisymmetricTrial ph GG) :
    cowlingEigenvalue DD * ∫ xx in DD, (xx 0 ^ 2 + xx 1 ^ 2) * ph xx ^ 2 ≤ ∫ xx, ‖GG xx‖ ^ 2 := by
  have h0 : 0 ≤ ∫ xx in DD, (xx 0 ^ 2 + xx 1 ^ 2) * ph xx ^ 2 := integral_nonneg fun xx => by positivity
  have h2 : 0 ≤ ∫ xx, ‖GG xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1, mul_zero]; exact h2
  · rw [← le_div_iff₀ h1]
    refine csInf_le ⟨0, ?_⟩ ⟨ph, GG, h, h1, rfl⟩
    rintro qq ⟨p1, G1, -, h3, rfl⟩
    have h4 : 0 ≤ ∫ xx, ‖G1 xx‖ ^ 2 := integral_nonneg fun xx => by positivity
    positivity

theorem CowlingDynamo.trial (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) :
    ∀ᵐ tt, 0 < tt → AxisymmetricTrial (poloidalFlux (BB tt)) (∇ (poloidalFlux (BB tt))) ∧
      ContDiff ℝ 1 (poloidalFlux (BB tt)) := by
  filter_upwards [hS.at_time] with tt a1 ht
  have hI := a1 ht
  exact ⟨flux_properties hS.isOpen.measurableSet hS.bounded hI.field_cont hI.field_decay hI.field
    (integrableOn_of_memLp_two hS.bounded hI.current), contDiff_poloidalFlux hI.field_cont hI.field.gauss⟩

/-- `B'_⊥` is square integrable on `Ω_d`, and so its norm is an integral. -/
theorem CowlingDynamo.norm_field (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) :
    ∀ᵐ tt, 0 < tt → eLpNorm (meridional (nonaxisymmetric (BB tt))) 2 (volume.restrict Omd) ^ 2
      = ENNReal.ofReal (∫ xx in Omd, ‖meridional (nonaxisymmetric (BB tt)) xx‖ ^ 2) := by
  filter_upwards [hS.at_time] with tt a1 ht
  have hB := (a1 ht).field_cont
  have hc : Continuous (nonaxisymmetric (BB tt)) := hB.sub (continuous_axMeanField hB)
  have hbd' : Bornology.IsBounded Omd := hS.bounded.subset hS.support_subset
  have hfin : IsFiniteMeasure ((volume : Measure E3).restrict Omd) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hbd'.measure_lt_top⟩
  obtain ⟨CC, hC⟩ := hbd'.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  apply eLpNorm_two_sq
  refine MemLp.of_bound (aestronglyMeasurable_meridional hc.aestronglyMeasurable) CC ?_
  filter_upwards [ae_restrict_mem hS.support_meas] with xx hx
  exact (norm_meridional_le _ xx).trans (hC xx (subset_closure hx))

theorem CowlingDynamo.meas_velocity (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) :
    ∀ᵐ tt, 0 < tt → AEStronglyMeasurable (nonaxisymmetric (uu tt)) (volume.restrict Omd) := by
  filter_upwards [hS.at_time] with tt a1 ht
  have hI := a1 ht
  have hui := integrableOn_of_memLp_two hS.bounded hI.velocity
  have hUm : IntegrableOn (axMeanField (uu tt)) Om :=
    (integral_axMean_cross hS.isOpen.measurableSet hS.bounded hS.axisymmetric
      (XX := fun _ => 0) continuous_const (fun _ _ => rfl) hui hI.field_cont).1
  exact ((hui.sub hUm).mono_set hS.support_subset).aestronglyMeasurable

/-- **Theorem 1(a), equation (cowling_linf).** If `sup_t ‖ψ‖_{L²(Ω)} < ∞`, then
`η² Λ_{Ω_d} ⟨‖∇ψ‖²⟩ ≤ ⟨‖u'_⊥‖²_{L^∞(Ω_d)} ‖B'_⊥‖²_{L²(Ω_d)}⟩` in `[0, ∞]`. -/
theorem theorem_1a_linf (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, poloidalFlux (BB tt) xx ^ 2 ≤ CC) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LG LR : ℝ≥0∞}
    (hLG : HasTimeAverage Tk (fun tt => ENNReal.ofReal (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)) LG)
    (hLR : HasTimeAverage Tk (fun tt =>
      eLpNorm (meridional (nonaxisymmetric (uu tt))) ∞ (volume.restrict Omd) ^ 2
        * ENNReal.ofReal (∫ xx in Omd, ‖meridional (nonaxisymmetric (BB tt)) xx‖ ^ 2)) LR) :
    ENNReal.ofReal (eta ^ 2 * cowlingEigenvalue Omd) * LG ≤ LR := by
  set La := cowlingEigenvalue Omd with hLa
  rcases (cowlingEigenvalue_nonneg Omd).eq_or_lt with h0 | hp
  · rw [hLa, ← h0]; simp
  rw [mul_comm (eta ^ 2)]
  refine cowling_core hS hbd hT hp.le (XX := fun tt => ENNReal.ofReal (Real.sqrt La)⁻¹
    * eLpNorm (meridional (nonaxisymmetric (uu tt))) ∞ (volume.restrict Omd)) ?_ ?_ hLG hLR
  · filter_upwards [hS.trial, hS.meas_velocity] with tt a1 a2 ht
    obtain ⟨h1, h2⟩ := a1 ht
    have hc : Continuous fun xx => poloidalFlux (BB tt) xx * axisDistance xx :=
      h2.continuous.mul continuous_axisDistance
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := ∞) (r := 2) hc.aestronglyMeasurable
      (aestronglyMeasurable_meridional (a2 ht))).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    have hbd' : Bornology.IsBounded Omd := hS.bounded.subset hS.support_subset
    have hfin : IsFiniteMeasure ((volume : Measure E3).restrict Omd) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hbd'.measure_lt_top⟩
    obtain ⟨C1, hC1⟩ := hbd'.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    have hm : MemLp (fun xx => poloidalFlux (BB tt) xx * axisDistance xx) 2 (volume.restrict Omd) := by
      refine MemLp.of_bound hc.aestronglyMeasurable C1 ?_
      filter_upwards [ae_restrict_mem hS.support_meas] with xx hx using hC1 xx (subset_closure hx)
    rw [eLpNorm_two_eq hm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← div_eq_mul_inv, ← Real.sqrt_div' _ hp.le]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hp, mul_comm]
    have h3 := cowlingEigenvalue_le (DD := Omd) h1
    refine le_trans (le_of_eq ?_) h3
    congr 2; ext xx
    rw [Real.norm_eq_abs, sq_abs, mul_pow, axisDistance_sq]; ring
  · filter_upwards [hS.norm_field] with tt a1 ht
    have hs : (0 : ℝ) < Real.sqrt La := Real.sqrt_pos.2 hp
    rw [mul_pow, a1 ht, mul_pow, ← ENNReal.ofReal_pow (inv_pos.2 hs).le, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hp.le, inv_pow, Real.sq_sqrt hp.le, mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one,
      one_mul]

/-- Talenti's inequality for the flux function, with the Dirichlet norm as an integral. -/
theorem CowlingDynamo.talenti (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ)
    (hTa : TalentiInequality) : ∀ᵐ tt, 0 < tt → eLpNorm (poloidalFlux (BB tt)) 6 (volume.restrict Omd)
      ≤ ENNReal.ofReal (Real.sqrt (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)) * ENNReal.ofReal sobolevS3 := by
  filter_upwards [hS.trial] with tt a1 ht
  obtain ⟨h1, h2⟩ := a1 ht
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  rw [mul_comm, ← eLpNorm_two_eq h1.gradient_mem]
  exact talenti_of_memLp hTa h2 h1.memLp h1.gradient_mem

/-- **Theorem 1(a), equation (cowling_l3).**
`η² ⟨‖∇ψ‖²⟩ ≤ s_max(Ω_d)² S₃² ⟨‖u'_⊥‖²_{L³(Ω_d)} ‖B'_⊥‖²_{L²(Ω_d)}⟩` in `[0, ∞]`. -/
theorem theorem_1a_l3 (hTa : TalentiInequality) (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ)
    {CC : ℝ} (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, poloidalFlux (BB tt) xx ^ 2 ≤ CC) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LG LR : ℝ≥0∞}
    (hLG : HasTimeAverage Tk (fun tt => ENNReal.ofReal (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)) LG)
    (hLR : HasTimeAverage Tk (fun tt =>
      eLpNorm (meridional (nonaxisymmetric (uu tt))) 3 (volume.restrict Omd) ^ 2
        * ENNReal.ofReal (∫ xx in Omd, ‖meridional (nonaxisymmetric (BB tt)) xx‖ ^ 2)) LR) :
    ENNReal.ofReal (eta ^ 2) * LG ≤ ENNReal.ofReal (axisRadius Omd ^ 2 * sobolevS3 ^ 2) * LR := by
  have hbd' : Bornology.IsBounded Omd := hS.bounded.subset hS.support_subset
  have hS3 := sobolevS3_pos
  have hsm : 0 ≤ axisRadius Omd := by
    apply Real.sSup_nonneg
    rintro _ ⟨yy, -, rfl⟩; exact axisDistance_nonneg yy
  have key := cowling_core hS hbd hT zero_le_one (XX := fun tt =>
    ENNReal.ofReal (axisRadius Omd * sobolevS3)
      * eLpNorm (meridional (nonaxisymmetric (uu tt))) 3 (volume.restrict Omd)) ?_ ?_ hLG
    (hLR.const_mul (cc := ENNReal.ofReal (axisRadius Omd ^ 2 * sobolevS3 ^ 2)) ENNReal.ofReal_ne_top)
  · rwa [one_mul] at key
  · filter_upwards [hS.trial, hS.meas_velocity, hS.talenti hTa] with tt a1 a2 a3 ht
    obtain ⟨h1, h2⟩ := a1 ht
    have hc : Continuous fun xx => poloidalFlux (BB tt) xx * axisDistance xx :=
      h2.continuous.mul continuous_axisDistance
    have hht : ENNReal.HolderTriple 6 3 2 := ⟨by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
      norm_num⟩
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 6) (q := 3) (r := 2) hc.aestronglyMeasurable
      (aestronglyMeasurable_meridional (a2 ht))).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    have h3 : eLpNorm (fun xx => poloidalFlux (BB tt) xx * axisDistance xx) 6 (volume.restrict Omd)
        ≤ ENNReal.ofReal (axisRadius Omd) * eLpNorm (poloidalFlux (BB tt)) 6 (volume.restrict Omd) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hc.aestronglyMeasurable ?_ 6
      filter_upwards [ae_restrict_mem hS.support_meas] with xx hx
      rw [norm_mul, mul_comm, Real.norm_of_nonneg (axisDistance_nonneg xx)]
      exact mul_le_mul_of_nonneg_right (le_axisRadius hbd' hx) (norm_nonneg _)
    refine h3.trans ((mul_le_mul_right (a3 ht) _).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul hsm]; ring
  · filter_upwards [hS.norm_field] with tt a1 ht
    rw [ENNReal.ofReal_one, one_mul, mul_pow, a1 ht, mul_pow, ← ENNReal.ofReal_pow (by positivity),
      mul_pow, mul_assoc]

end DynamoLaws
