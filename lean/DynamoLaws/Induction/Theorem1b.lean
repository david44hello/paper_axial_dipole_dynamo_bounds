-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.Theorem1
public import DynamoLaws.Induction.NonaxisymmetricField
public import DynamoLaws.Riesz.Korn
public import DynamoLaws.Gubbins.Ellipsoid

/-!
# Theorem 1(b): the velocity-free viscous–Ohmic product law
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal NNReal

variable {mu0 eta : ℝ} {Om Omfl Omd : Set E3} {uu BB dB EE JJ : ℝ → E3 → E3}

theorem memLp_axisDistance {DD : Set E3} (hb : Bornology.IsBounded DD) (hD : MeasurableSet DD) :
    MemLp axisDistance 6 (volume.restrict DD) := by
  have hfin : IsFiniteMeasure ((volume : Measure E3).restrict DD) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  obtain ⟨CC, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn continuous_axisDistance.continuousOn
  refine MemLp.of_bound continuous_axisDistance.aestronglyMeasurable CC ?_
  filter_upwards [ae_restrict_mem hD] with xx hx using hC xx (subset_closure hx)

theorem eLpNorm_axisDistance_ne_top {DD : Set E3} (hb : Bornology.IsBounded DD) (hD : MeasurableSet DD) :
    eLpNorm axisDistance 6 (volume.restrict DD) ≠ ∞ := (memLp_axisDistance hb hD).eLpNorm_ne_top

/-- The two estimates that enter `cowling_core` in part (b). -/
theorem CowlingDynamo.product_estimates (hTa : TalentiInequality)
    (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) {rho nu C1 : ℝ} (hrho : 0 < rho)
    (hnu : 0 < nu) (hC1 : 0 ≤ C1) {GG : ℝ → GradField}
    (hKS : ∀ᵐ tt, 0 < tt → eLpNorm (nonaxisymmetric (uu tt)) 6 (volume.restrict Omd)
      ≤ ENNReal.ofReal C1 * eLpNorm (strainNorm (GG tt)) 2 (volume.restrict Omd)) :
    (∀ᵐ tt, 0 < tt → eLpNorm (fun xx => (poloidalFlux (BB tt) xx * axisDistance xx)
        • meridional (nonaxisymmetric (uu tt)) xx) 2 (volume.restrict Omd)
      ≤ ENNReal.ofReal (Real.sqrt (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2))
        * (ENNReal.ofReal (sobolevS3 * axisNormSix Omd * C1)
          * eLpNorm (strainNorm (GG tt)) 2 (volume.restrict Omd))) ∧
    ∀ᵐ tt, 0 < tt → ((ENNReal.ofReal (sobolevS3 * axisNormSix Omd * C1)
          * eLpNorm (strainNorm (GG tt)) 2 (volume.restrict Omd))
        * eLpNorm (meridional (nonaxisymmetric (BB tt))) 2 (volume.restrict Omd)) ^ 2
      = ENNReal.ofReal (productConstant mu0 rho nu C1 Omd) * (viscous rho nu Omd (GG tt)
        * ENNReal.ofReal (magneticEnergyOn mu0 Omd (meridional (nonaxisymmetric (BB tt))))) := by
  have hS3 := sobolevS3_pos
  have hm0 := hS.mu0_pos
  have hbd' : Bornology.IsBounded Omd := hS.bounded.subset hS.support_subset
  have hst := eLpNorm_axisDistance_ne_top hbd' hS.support_meas
  have hs0 : 0 ≤ axisNormSix Omd := ENNReal.toReal_nonneg
  have hs1 : eLpNorm axisDistance 6 (volume.restrict Omd) = ENNReal.ofReal (axisNormSix Omd) :=
    (ENNReal.ofReal_toReal hst).symm
  constructor
  · filter_upwards [hS.trial, hS.meas_velocity, hS.talenti hTa, hKS] with tt a1 a2 a3 a4 ht
    obtain ⟨h1, h2⟩ := a1 ht
    have hc : Continuous fun xx => poloidalFlux (BB tt) xx * axisDistance xx :=
      h2.continuous.mul continuous_axisDistance
    have ht1 : ENNReal.HolderTriple 3 6 2 := ⟨by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
      norm_num⟩
    have ht2 : ENNReal.HolderTriple 6 6 3 := ⟨by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
      norm_num⟩
    have e1 := eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) (r := 2)
      (hc.aestronglyMeasurable (μ := volume.restrict Omd)) (aestronglyMeasurable_meridional (a2 ht))
    have e2 : eLpNorm (fun xx => poloidalFlux (BB tt) xx * axisDistance xx) 3 (volume.restrict Omd)
        ≤ eLpNorm (poloidalFlux (BB tt)) 6 (volume.restrict Omd)
          * eLpNorm axisDistance 6 (volume.restrict Omd) :=
      eLpNorm_smul_le_mul_eLpNorm (p := 6) (q := 6) (r := 3)
        (h2.continuous.aestronglyMeasurable (μ := volume.restrict Omd))
        (continuous_axisDistance.aestronglyMeasurable (μ := volume.restrict Omd))
    have e3 : eLpNorm (meridional (nonaxisymmetric (uu tt))) 6 (volume.restrict Omd)
        ≤ eLpNorm (nonaxisymmetric (uu tt)) 6 (volume.restrict Omd) :=
      eLpNorm_mono (aestronglyMeasurable_meridional (a2 ht)) fun xx => norm_meridional_le _ xx
    refine e1.trans ((mul_le_mul' (e2.trans (mul_le_mul_left (a3 ht) _)) (e3.trans (a4 ht))).trans
      (le_of_eq ?_))
    rw [hs1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hS3.le]
    ring
  · filter_upwards [hS.norm_field] with tt a1 ht
    have hb0 : 0 ≤ ∫ xx in Omd, ‖meridional (nonaxisymmetric (BB tt)) xx‖ ^ 2 :=
      integral_nonneg fun xx => by positivity
    rw [mul_pow, mul_pow, a1 ht, ← ENNReal.ofReal_pow (by positivity), viscous, magneticEnergyOn,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * mu0)⁻¹)]
    have e1 : ENNReal.ofReal ((sobolevS3 * axisNormSix Omd * C1) ^ 2)
        = ENNReal.ofReal (productConstant mu0 rho nu C1 Omd) * ENNReal.ofReal (2 * rho * nu)
          * ENNReal.ofReal (2 * mu0)⁻¹ := by
      rw [← ENNReal.ofReal_mul (by unfold productConstant; positivity),
        ← ENNReal.ofReal_mul (by unfold productConstant; positivity)]
      congr 1
      unfold productConstant
      field_simp
    rw [e1]; ring

/-- **Theorem 1(b), equation (cowling_prodE).** With a Korn–Sobolev constant `C` of the
non-axisymmetric velocity, `‖u'‖_{L⁶(Ω_d)} ≤ C ‖S(u')‖_{L²(Ω_d)}`,
`η² ⟨‖∇ψ‖²⟩ ≤ (μ₀ S₃² C² ‖s‖²_{L⁶(Ω_d)}/(ρν)) ⟨Φ_ν' E^na_{⊥,Ω_d}⟩` in `[0, ∞]`. -/
theorem theorem_1b_energy (hTa : TalentiInequality)
    (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, poloidalFlux (BB tt) xx ^ 2 ≤ CC) {rho nu C1 : ℝ}
    (hrho : 0 < rho) (hnu : 0 < nu) (hC1 : 0 ≤ C1) {GG : ℝ → GradField}
    (hKS : ∀ᵐ tt, 0 < tt → eLpNorm (nonaxisymmetric (uu tt)) 6 (volume.restrict Omd)
      ≤ ENNReal.ofReal C1 * eLpNorm (strainNorm (GG tt)) 2 (volume.restrict Omd)) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LG LR : ℝ≥0∞}
    (hLG : HasTimeAverage Tk (fun tt => ENNReal.ofReal (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)) LG)
    (hLR : HasTimeAverage Tk (fun tt => viscous rho nu Omd (GG tt)
      * ENNReal.ofReal (magneticEnergyOn mu0 Omd (meridional (nonaxisymmetric (BB tt))))) LR) :
    ENNReal.ofReal (eta ^ 2) * LG ≤ ENNReal.ofReal (productConstant mu0 rho nu C1 Omd) * LR := by
  obtain ⟨h1, h2⟩ := hS.product_estimates hTa hrho hnu hC1 hKS
  have key := cowling_core hS hbd hT zero_le_one h1 (FF := fun tt =>
    ENNReal.ofReal (productConstant mu0 rho nu C1 Omd) * (viscous rho nu Omd (GG tt)
      * ENNReal.ofReal (magneticEnergyOn mu0 Omd (meridional (nonaxisymmetric (BB tt)))))) (by
    filter_upwards [h2] with tt h3 ht
    rw [ENNReal.ofReal_one, one_mul, h3 ht]) hLG (hLR.const_mul ENNReal.ofReal_ne_top)
  rwa [one_mul] at key

/-- **Theorem 1(b), uniform viscous bound.** If `Φ_ν'(t) ≤ M` for almost every `t`, then
`η² ⟨‖∇ψ‖²⟩ ≤ (μ₀ S₃² C² ‖s‖²/(ρν)) M ⟨E^na_{⊥,Ω_d}⟩`. For `M = 0` this says `⟨‖∇ψ‖²⟩ = 0`. -/
theorem theorem_1b_bounded (hTa : TalentiInequality)
    (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, poloidalFlux (BB tt) xx ^ 2 ≤ CC) {rho nu C1 MM : ℝ}
    (hrho : 0 < rho) (hnu : 0 < nu) (hC1 : 0 ≤ C1) {GG : ℝ → GradField}
    (hKS : ∀ᵐ tt, 0 < tt → eLpNorm (nonaxisymmetric (uu tt)) 6 (volume.restrict Omd)
      ≤ ENNReal.ofReal C1 * eLpNorm (strainNorm (GG tt)) 2 (volume.restrict Omd))
    (hM : ∀ᵐ tt, 0 < tt → viscous rho nu Omd (GG tt) ≤ ENNReal.ofReal MM) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LG LE : ℝ≥0∞}
    (hLG : HasTimeAverage Tk (fun tt => ENNReal.ofReal (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)) LG)
    (hLE : HasTimeAverage Tk (fun tt =>
      ENNReal.ofReal (magneticEnergyOn mu0 Omd (meridional (nonaxisymmetric (BB tt))))) LE) :
    ENNReal.ofReal (eta ^ 2) * LG
      ≤ ENNReal.ofReal (productConstant mu0 rho nu C1 Omd) * (ENNReal.ofReal MM * LE) := by
  obtain ⟨h1, h2⟩ := hS.product_estimates hTa hrho hnu hC1 hKS
  have key := cowling_core hS hbd hT zero_le_one h1 (FF := fun tt =>
    ENNReal.ofReal (productConstant mu0 rho nu C1 Omd) * (ENNReal.ofReal MM
      * ENNReal.ofReal (magneticEnergyOn mu0 Omd (meridional (nonaxisymmetric (BB tt)))))) (by
    filter_upwards [h2, hM] with tt h3 h4 ht
    rw [ENNReal.ofReal_one, one_mul, h3 ht]
    gcongr
    exact h4 ht) hLG ((hLE.const_mul ENNReal.ofReal_ne_top).const_mul ENNReal.ofReal_ne_top)
  rwa [one_mul] at key

theorem ohmic_const {Om : Set E3} {s0 : ℝ} (hs : 0 < s0) {KK : E3 → E3} (hK : MemLp KK 2 (volume.restrict Om)) :
    ohmic Om (fun _ => s0) KK = ENNReal.ofReal (s0⁻¹ * ∫ xx in Om, ‖KK xx‖ ^ 2) := by
  have hi : Integrable (fun xx => ‖KK xx‖ ^ 2) (volume.restrict Om) :=
    (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).1 hK
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
    (.of_forall fun xx => by positivity)]
  apply lintegral_congr
  intro xx
  rw [ENNReal.ofReal_mul (inv_pos.2 hs).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_inv_of_pos hs, div_eq_mul_inv, mul_comm]

theorem decayEigenvalue_nonneg (DD : Set E3) : 0 ≤ decayEigenvalue DD := by
  apply Real.sInf_nonneg
  rintro qq ⟨KK, bb, -, -, -, -, h1, rfl⟩
  have h2 : 0 ≤ ∫ xx in DD, ‖KK xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  positivity

/-- The defining inequality of `λ₁^na`. -/
theorem decayEigenvalue_le {Om : Set E3} {KK bb : E3 → E3} (hK : MemLp KK 2 (volume.restrict Om))
    (hF : IsFieldOf 1 Om KK bb) (hb : MemLp bb 2 volume) (hm : axMeanField bb =ᵐ[volume] 0) :
    decayEigenvalue Om * ∫ xx, ‖bb xx‖ ^ 2 ≤ ∫ xx in Om, ‖KK xx‖ ^ 2 := by
  have h0 : 0 ≤ ∫ xx, ‖bb xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  have h2 : 0 ≤ ∫ xx in Om, ‖KK xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1, mul_zero]; exact h2
  · rw [← le_div_iff₀ h1]
    refine csInf_le ⟨0, ?_⟩ ⟨KK, bb, hK, hF, hb, hm, h1, rfl⟩
    rintro qq ⟨K1, b1, -, -, -, -, h3, rfl⟩
    have h4 : 0 ≤ ∫ xx in Om, ‖K1 xx‖ ^ 2 := integral_nonneg fun xx => by positivity
    positivity

/-- `B'` is a trial field for `λ₁^na(Ω)`, with curl `μ₀ J'`. -/
theorem CowlingDynamo.decay (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) :
    ∀ᵐ tt, 0 < tt → MemLp (nonaxisymmetric (JJ tt)) 2 (volume.restrict Om) ∧
      Integrable (fun xx => ‖nonaxisymmetric (BB tt) xx‖ ^ 2) ∧
      decayEigenvalue Om * ∫ xx, ‖nonaxisymmetric (BB tt) xx‖ ^ 2
        ≤ mu0 ^ 2 * ∫ xx in Om, ‖nonaxisymmetric (JJ tt) xx‖ ^ 2 := by
  filter_upwards [hS.at_time] with tt a1 ht
  have hI := a1 ht
  have hB := hI.field_cont
  have hO := hS.isOpen.measurableSet
  have hMc := continuous_axMeanField hB
  have hJi := integrableOn_of_memLp_two hS.bounded hI.current
  obtain ⟨hJm, hJ', -⟩ := integral_axMean_orthogonal hO hS.axisymmetric hI.current hI.current
    (rho := fun _ => 1) measurable_const (fun _ _ => rfl) (CC := 1) (by simp)
  have hF1 := isFieldOf_axMeanField hO hS.bounded hS.axisymmetric hB hJi hI.field
  have hJmi := integrableOn_of_memLp_two hS.bounded hJm
  -- decay of the field and of its average
  obtain ⟨C0, R0, hR0, hd0⟩ := hI.field_decay
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall (0 : E3) R0).exists_bound_of_continuousOn hB.continuousOn
  obtain ⟨C2, hC2, hdec⟩ : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ xx, ‖BB tt xx‖ ≤ C2 * (1 + ‖xx‖) ^ (-3 : ℝ) := by
    have hC1' : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0 (by simp [hR0.le]))
    have hC0 : 0 ≤ |C0| := abs_nonneg _
    refine ⟨C1 * (1 + R0) ^ 3 + |C0| * ((1 + R0) / R0) ^ 3, by positivity, fun xx => ?_⟩
    have hp : 0 < 1 + ‖xx‖ := by positivity
    rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rcases le_or_gt ‖xx‖ R0 with h | h
    · have h1 := hC1 xx (by rwa [mem_closedBall_zero_iff])
      calc ‖BB tt xx‖ * (1 + ‖xx‖) ^ 3 ≤ C1 * (1 + R0) ^ 3 := by gcongr
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have hx : 0 < ‖xx‖ := hR0.trans h
      have h1 := (hd0 xx h.le).trans (div_le_div_of_nonneg_right (le_abs_self C0) (by positivity))
      have h2 : 1 + ‖xx‖ ≤ (1 + R0) / R0 * ‖xx‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hR0]; nlinarith
      calc ‖BB tt xx‖ * (1 + ‖xx‖) ^ 3 ≤ |C0| / ‖xx‖ ^ 3 * ((1 + R0) / R0 * ‖xx‖) ^ 3 := by gcongr
        _ = |C0| * ((1 + R0) / R0) ^ 3 := by field_simp
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hdecM : ∀ xx, ‖axMeanField (BB tt) xx‖ ≤ C2 * (1 + ‖xx‖) ^ (-3 : ℝ) := by
    intro xx
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 : ‖∫ ta in (0 : ℝ)..2 * Real.pi, rotZ (-ta) (BB tt (rotZ ta xx))‖
        ≤ C2 * (1 + ‖xx‖) ^ (-3 : ℝ) * |2 * Real.pi - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro ta _
      rw [norm_rotZ]
      have := hdec (rotZ ta xx)
      rwa [norm_rotZ] at this
    rw [sub_zero, abs_of_pos hpi] at h1
    rw [axMeanField, norm_smul, Real.norm_of_nonneg (inv_pos.2 hpi).le, inv_mul_le_iff₀ hpi]
    linarith
  have hBc : Continuous (nonaxisymmetric (BB tt)) := hB.sub hMc
  have hB2 : MemLp (nonaxisymmetric (BB tt)) 2 volume := by
    have h1 : MemLp (fun xx : E3 => (1 + ‖xx‖) ^ (-3 : ℝ)) 2 volume := by
      have hpp : ∀ xx : E3, 1 + ‖xx‖ ≠ 0 := fun xx => by positivity
      have hc : Continuous fun xx : E3 => (1 + ‖xx‖) ^ (-3 : ℝ) :=
        (continuous_const.add continuous_norm).rpow_const fun xx => Or.inl (hpp xx)
      rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
      have h2 := integrable_one_add_norm (E := E3) (μ := volume) (r := 6) (by
        rw [finrank_euclideanSpace_fin]; norm_num)
      refine h2.congr (.of_forall fun xx => ?_)
      have hp : 0 < 1 + ‖xx‖ := by positivity
      simp only []
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
    refine (h1.const_mul (2 * C2)).mono hBc.aestronglyMeasurable (.of_forall fun xx => ?_)
    have hp : 0 ≤ 2 * C2 * (1 + ‖xx‖) ^ (-3 : ℝ) := by positivity
    rw [Real.norm_of_nonneg hp]
    refine (norm_sub_le _ _).trans ?_
    linarith [hdec xx, hdecM xx]
  -- the current of `B'`
  have hF : IsFieldOf 1 Om (fun xx => mu0 • nonaxisymmetric (JJ tt) xx) (nonaxisymmetric (BB tt)) := by
    refine ⟨hBc.locallyIntegrable, fun Ph hPh hs => ?_, fun ph hph hs => ?_⟩
    · have hcurl : Continuous (curl Ph) := by
        have c1 := hPh.continuous_fderiv one_ne_zero
        unfold curl
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ii => ?_)
        fin_cases ii <;> simp <;> fun_prop
      have hcs : HasCompactSupport (curl Ph) := by
        refine (hs.fderiv (𝕜 := ℝ)).mono fun xx hx => ?_
        rw [Function.mem_support] at hx ⊢
        intro h0; apply hx; unfold curl; rw [h0]; ext ii; fin_cases ii <;> simp
      have i1 : ∀ {VV : E3 → E3}, Continuous VV → Integrable fun xx => ⟪VV xx, curl Ph xx⟫ := by
        intro VV hV
        refine (hV.inner hcurl).integrable_of_hasCompactSupport (hcs.mono fun xx hx => ?_)
        rw [Function.mem_support] at hx ⊢
        intro h0; apply hx; rw [h0, inner_zero_right]
      have j1 := integrableOn_inner_continuous hS.bounded hO hJi hPh.continuous
      have j2 := integrableOn_inner_continuous hS.bounded hO hJmi hPh.continuous
      have e1 : ∫ xx, ⟪nonaxisymmetric (BB tt) xx, curl Ph xx⟫
          = (∫ xx, ⟪BB tt xx, curl Ph xx⟫) - ∫ xx, ⟪axMeanField (BB tt) xx, curl Ph xx⟫ := by
        rw [← integral_sub (i1 hB) (i1 hMc)]
        congr 1; ext xx; rw [nonaxisymmetric, inner_sub_left]
      have e2 : ∫ xx in Om, ⟪mu0 • nonaxisymmetric (JJ tt) xx, Ph xx⟫
          = mu0 * ((∫ xx in Om, ⟪JJ tt xx, Ph xx⟫) - ∫ xx in Om, ⟪axMeanField (JJ tt) xx, Ph xx⟫) := by
        rw [← integral_sub j1 j2, ← integral_const_mul]
        congr 1; ext xx; rw [nonaxisymmetric, real_inner_smul_left, inner_sub_left]
      rw [e1, e2, hI.field.ampere Ph hPh hs, hF1.ampere Ph hPh hs]; ring
    · have hgc := continuous_gradient hph
      have hcs : HasCompactSupport (∇ ph) := by
        refine (hs.fderiv (𝕜 := ℝ)).mono fun xx hx => ?_
        rw [Function.mem_support] at hx ⊢
        intro h0; apply hx; rw [gradient, h0, map_zero]
      have i1 : ∀ {VV : E3 → E3}, Continuous VV → Integrable fun xx => ⟪VV xx, ∇ ph xx⟫ := by
        intro VV hV
        refine (hV.inner hgc).integrable_of_hasCompactSupport (hcs.mono fun xx hx => ?_)
        rw [Function.mem_support] at hx ⊢
        intro h0; apply hx; rw [h0, inner_zero_right]
      have e1 : ∫ xx, ⟪nonaxisymmetric (BB tt) xx, ∇ ph xx⟫
          = (∫ xx, ⟪BB tt xx, ∇ ph xx⟫) - ∫ xx, ⟪axMeanField (BB tt) xx, ∇ ph xx⟫ := by
        rw [← integral_sub (i1 hB) (i1 hMc)]
        congr 1; ext xx; rw [nonaxisymmetric, inner_sub_left]
      rw [e1, hI.field.gauss ph hph hs, hF1.gauss ph hph hs, sub_zero]
  have h1 := decayEigenvalue_le (hJ'.const_smul mu0) hF hB2
    (.of_forall fun xx => congrFun (axMeanField_sub_self hB) xx)
  refine ⟨hJ', (memLp_two_iff_integrable_sq_norm hBc.aestronglyMeasurable).1 hB2, h1.trans (le_of_eq ?_)⟩
  rw [← integral_const_mul]
  congr 1; ext xx
  change ‖mu0 • nonaxisymmetric (JJ tt) xx‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- **Theorem 1(b), equation (cowling_prodPhi).** With the non-axisymmetric Ohmic dissipation
`Φ^na = ∫_Ω |J'|²/σ`, `σ = 1/(μ₀η)`:
`(2ρνη³ λ₁^na(Ω) / (μ₀ S₃² C² ‖s‖²_{L⁶(Ω_d)})) ⟨‖∇ψ‖²⟩ ≤ ⟨Φ_ν' Φ^na⟩` in `[0, ∞]`. -/
theorem theorem_1b_product (hTa : TalentiInequality)
    (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, poloidalFlux (BB tt) xx ^ 2 ≤ CC) {rho nu C1 : ℝ}
    (hrho : 0 < rho) (hnu : 0 < nu) (hC1 : 0 ≤ C1) {GG : ℝ → GradField}
    (hKS : ∀ᵐ tt, 0 < tt → eLpNorm (nonaxisymmetric (uu tt)) 6 (volume.restrict Omd)
      ≤ ENNReal.ofReal C1 * eLpNorm (strainNorm (GG tt)) 2 (volume.restrict Omd)) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LG LR : ℝ≥0∞}
    (hLG : HasTimeAverage Tk (fun tt => ENNReal.ofReal (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)) LG)
    (hLR : HasTimeAverage Tk (fun tt => viscous rho nu Omd (GG tt)
      * ohmic Om (fun _ => (mu0 * eta)⁻¹) (nonaxisymmetric (JJ tt))) LR) :
    ENNReal.ofReal (productCoefficient mu0 eta rho nu C1 Om Omd) * LG ≤ LR := by
  have hm0 := hS.mu0_pos
  have he := hS.eta_pos
  have hS3 := sobolevS3_pos
  have hla := decayEigenvalue_nonneg Om
  have hs0 : 0 ≤ axisNormSix Omd := ENNReal.toReal_nonneg
  by_cases hdeg : C1 * axisNormSix Omd = 0
  · have : productCoefficient mu0 eta rho nu C1 Om Omd = 0 := by
      unfold productCoefficient
      rw [show mu0 * sobolevS3 ^ 2 * C1 ^ 2 * axisNormSix Omd ^ 2
        = mu0 * sobolevS3 ^ 2 * (C1 * axisNormSix Omd) ^ 2 by ring, hdeg]
      simp
    rw [this]; simp
  have hC1p : 0 < C1 := lt_of_le_of_ne hC1 fun h => hdeg (by rw [← h, zero_mul])
  have hsp : 0 < axisNormSix Omd := lt_of_le_of_ne hs0 fun h => hdeg (by rw [← h, mul_zero])
  obtain ⟨h1, h2⟩ := hS.product_estimates hTa hrho hnu hC1 hKS
  set kk := 2 * eta * decayEigenvalue Om / productConstant mu0 rho nu C1 Omd with hkk
  have hKp : 0 < productConstant mu0 rho nu C1 Omd := by unfold productConstant; positivity
  have hk0 : 0 ≤ kk := by positivity
  have hcoef : productCoefficient mu0 eta rho nu C1 Om Omd = kk * eta ^ 2 := by
    rw [hkk]; unfold productCoefficient productConstant; field_simp
  rw [hcoef]
  refine cowling_core hS hbd hT hk0 h1 ?_ hLG hLR
  filter_upwards [h2, hS.decay] with tt h3 h4 ht
  obtain ⟨b1, b2, b3⟩ := h4 ht
  rw [h3 ht, ← mul_assoc, ← ENNReal.ofReal_mul hk0, mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [ohmic_const (inv_pos.2 (mul_pos hm0 he)) b1, inv_inv, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [hkk, div_mul_cancel₀ _ hKp.ne']
  have h5 : ∫ xx in Omd, ‖meridional (nonaxisymmetric (BB tt)) xx‖ ^ 2
      ≤ ∫ xx, ‖nonaxisymmetric (BB tt) xx‖ ^ 2 := by
    refine le_trans ?_ (setIntegral_le_integral (s := Omd) b2 (.of_forall fun xx => by positivity))
    apply integral_mono_of_nonneg (.of_forall fun xx => by positivity) b2.integrableOn
    exact .of_forall fun xx => pow_le_pow_left₀ (norm_nonneg _) (norm_meridional_le _ xx) 2
  have h6 := (mul_le_mul_of_nonneg_left h5 hla).trans b3
  unfold magneticEnergyOn
  have h7 : 2 * eta * decayEigenvalue Om * ((2 * mu0)⁻¹
      * ∫ xx in Omd, ‖meridional (nonaxisymmetric (BB tt)) xx‖ ^ 2)
      = eta / mu0 * (decayEigenvalue Om * ∫ xx in Omd, ‖meridional (nonaxisymmetric (BB tt)) xx‖ ^ 2) := by
    field_simp
  rw [h7]
  refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq ?_)
  field_simp

end DynamoLaws
