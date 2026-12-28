-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.ToroidalWeak
public import DynamoLaws.Induction.ToroidalLimit
public import DynamoLaws.Induction.CowlingCore
public import DynamoLaws.Induction.FieldDecay

/-!
# Theorem 3(b): the toroidal identity and the ceiling of the `Ω`-effect
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal NNReal

variable {mu0 eta : ℝ} {Om : Set E3} {uu BB dB EE JJ : ℝ → E3 → E3} {gg dg WW : ℝ → E3 → ℝ}
  {GW : ℝ → E3 → E3} {Sr : ℝ → E3 → ℝ}

theorem ToroidalDynamo.energy (hS : ToroidalDynamo mu0 eta Om uu BB dB EE JJ gg dg WW GW Sr) :
    (∀ TT, 0 ≤ TT → IntervalIntegrable (fun tt => ∫ xx in Om, gg tt xx * dg tt xx) volume 0 TT ∧
      (1 / 2) * (∫ xx in Om, gg TT xx ^ 2) - (1 / 2) * (∫ xx in Om, gg 0 xx ^ 2)
        = ∫ tt in (0 : ℝ)..TT, ∫ xx in Om, gg tt xx * dg tt xx) ∧
    ∀ᵐ tt, 0 < tt → HasDerivAt (fun ta => (1 / 2) * ∫ xx in Om, gg ta xx ^ 2)
      (∫ xx in Om, gg tt xx * dg tt xx) tt := by
  have h := weighted_energy_derivative hS.path (rho := fun _ => 1) measurable_const (CC := 1) (by simp)
  simpa only [one_mul] using h

/-- `B̄_P` is bounded on `Ω`, so `B̄_P·∇Ω_rot ∈ L¹(Ω)`. -/
theorem ToroidalDynamo.shear_integrable (hS : ToroidalDynamo mu0 eta Om uu BB dB EE JJ gg dg WW GW Sr) :
    ∀ᵐ tt, 0 < tt → IntegrableOn (fun xx => ⟪meridional (axMeanField (BB tt)) xx, GW tt xx⟫) Om := by
  filter_upwards [hS.at_time, hS.data] with tt a1 a2 ht
  have hMc := continuous_axMeanField (a1 ht).field_cont
  have hGi := integrableOn_of_memLp_two hS.bounded (a2 ht).gw_mem
  obtain ⟨CC, hC⟩ := hS.bounded.isCompact_closure.exists_bound_of_continuousOn hMc.continuousOn
  refine Integrable.mono' (hGi.norm.const_mul CC)
    ((aestronglyMeasurable_meridional hMc.aestronglyMeasurable).inner hGi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hS.isOpen.measurableSet] with xx hx
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_meridional_le _ xx).trans (hC xx (subset_closure hx))) (norm_nonneg _))

theorem ToroidalDynamo.balance (hS : ToroidalDynamo mu0 eta Om uu BB dB EE JJ gg dg WW GW Sr) :
    ∀ᵐ tt, 0 < tt → (∫ xx in Om, gg tt xx * dg tt xx) + eta * (∫ xx in Om, ‖∇ (gg tt) xx‖ ^ 2)
        + eta * axisIntegral Om (gg tt)
      = (∫ xx in Om, gg tt xx * ⟪meridional (axMeanField (BB tt)) xx, GW tt xx⟫)
        + ∫ xx in Om, gg tt xx * Sr tt xx := by
  filter_upwards [hS.at_time, hS.data, hS.shear_integrable] with tt a1 a2 a3 ht
  have hI := a1 ht
  have hD := a2 ht
  have h1 := toroidal_limit hS.isOpen hS.bounded hS.axisymmetric hD.g_smooth hD.g_axisymmetric
    hD.g_boundary hD.g_dirichlet hD.dg_mem ((a3 ht).add hD.s_int) hI.velocity hI.incompressible
    (fun ps hp hs hsub hpax => toroidal_weak hS.isOpen hS.bounded hS.axisymmetric hI hD hp hs hsub hpax)
  obtain ⟨CC, hC⟩ := hS.bounded.isCompact_closure.exists_bound_of_continuousOn
    hD.g_smooth.continuous.continuousOn
  have hmul : ∀ {ff : E3 → ℝ}, IntegrableOn ff Om → IntegrableOn (fun xx => gg tt xx * ff xx) Om := by
    intro ff hf
    refine Integrable.bdd_mul hf hD.g_smooth.continuous.aestronglyMeasurable (c := CC) ?_
    filter_upwards [ae_restrict_mem hS.isOpen.measurableSet] with xx hx using hC xx (subset_closure hx)
  rw [← integral_add (hmul (a3 ht)) (hmul hD.s_int)]
  unfold axisIntegral
  have h2 : ∫ xx in Om, (gg tt xx * ⟪meridional (axMeanField (BB tt)) xx, GW tt xx⟫ + gg tt xx * Sr tt xx)
      = ∫ xx in Om, gg tt xx * (⟪meridional (axMeanField (BB tt)) xx, GW tt xx⟫ + Sr tt xx) := by
    congr 1; ext xx; ring
  rw [h2]
  refine Eq.trans ?_ h1
  ring

/-- **Theorem 3(b), equation (toroidal_id).** For almost every `t > 0`, with `g = B̄_φ/s`,
`½ d/dt ∫_Ω g² + η ∫_Ω |∇g|² + 2πη ∫_{Ω∩{s=0}} g(0,z)² dz
  = ∫_Ω g B̄_P·∇Ω_rot + ∫_Ω (g/s) [∇ × mean(u' × B')]_φ`. The meridional flow does not occur. -/
theorem theorem_3b_identity (hS : ToroidalDynamo mu0 eta Om uu BB dB EE JJ gg dg WW GW Sr) :
    ∀ᵐ tt, 0 < tt → HasDerivAt (fun ta => (1 / 2) * ∫ xx in Om, gg ta xx ^ 2)
      (-(eta * (∫ xx in Om, ‖∇ (gg tt) xx‖ ^ 2) + eta * axisIntegral Om (gg tt))
        + ((∫ xx in Om, gg tt xx * ⟪meridional (axMeanField (BB tt)) xx, GW tt xx⟫)
          + ∫ xx in Om, gg tt xx * Sr tt xx)) tt := by
  filter_upwards [hS.energy.2, hS.balance] with tt h1 h2 ht
  have h3 := h1 ht
  convert h3 using 1
  linarith [h2 ht]

theorem dirichletEigenvalue_nonneg (Om : Set E3) : 0 ≤ dirichletEigenvalue Om := by
  apply Real.sInf_nonneg
  rintro qq ⟨ph, -, -, -, h1, rfl⟩
  have h2 : 0 ≤ ∫ xx in Om, ‖∇ ph xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  positivity

theorem memLp_of_continuous {Om : Set E3} (hO : MeasurableSet Om) (hb : Bornology.IsBounded Om)
    {VV : Type*} [NormedAddCommGroup VV] {ff : E3 → VV} (hf : Continuous ff)
    (hm : AEStronglyMeasurable ff (volume.restrict Om)) : MemLp ff 2 (volume.restrict Om) := by
  have hfin : IsFiniteMeasure ((volume : Measure E3).restrict Om) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  obtain ⟨CC, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hm CC ?_
  filter_upwards [ae_restrict_mem hO] with xx hx using hC xx (subset_closure hx)

/-- Convergence in `L²` implies convergence of the integrals of the squares. -/
theorem tendsto_integral_sq {XX VV : Type*} [MeasurableSpace XX] [NormedAddCommGroup VV] {mm : Measure XX}
    {fn : ℕ → XX → VV} {ff : XX → VV} (hn : ∀ kk, MemLp (fn kk) 2 mm) (hf : MemLp ff 2 mm)
    (h : Tendsto (fun kk => eLpNorm (fun xx => fn kk xx - ff xx) 2 mm) atTop (𝓝 0)) :
    Tendsto (fun kk => ∫ xx, ‖fn kk xx‖ ^ 2 ∂mm) atTop (𝓝 (∫ xx, ‖ff xx‖ ^ 2 ∂mm)) := by
  have hsq : ∀ {gg : XX → VV} (hg : MemLp gg 2 mm), ‖hg.toLp gg‖ ^ 2 = ∫ xx, ‖gg xx‖ ^ 2 ∂mm := by
    intro gg hg
    have h0 : 0 ≤ ∫ xx, ‖gg xx‖ ^ 2 ∂mm := integral_nonneg fun xx => by positivity
    rw [Lp.norm_toLp, ← ENNReal.toReal_pow, eLpNorm_two_sq hg, ENNReal.toReal_ofReal h0]
  have h1 : Tendsto (fun kk => (hn kk).toLp (fn kk)) atTop (𝓝 (hf.toLp ff)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : ∀ kk, ‖(hn kk).toLp (fn kk) - hf.toLp ff‖ = (eLpNorm (fun xx => fn kk xx - ff xx) 2 mm).toReal := by
      intro kk
      rw [← MemLp.toLp_sub, Lp.norm_toLp]; rfl
    simp only [h2]
    have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at h5
    exact h5
  have h3 := (h1.norm).pow 2
  simpa only [hsq] using h3

/-- Poincaré's inequality `λ_D ∫_Ω g² ≤ ∫_Ω |∇g|²` for `g ∈ H¹₀(Ω)`. -/
theorem dirichlet_poincare {Om : Set E3} (hO : MeasurableSet Om) (hb : Bornology.IsBounded Om)
    {gv : E3 → ℝ} (hg : ContDiff ℝ 1 gv) (hD : IsDirichlet Om gv) :
    dirichletEigenvalue Om * ∫ xx in Om, gv xx ^ 2 ≤ ∫ xx in Om, ‖∇ gv xx‖ ^ 2 := by
  obtain ⟨gn, h1, h2, h3⟩ := hD
  have hn1 : ∀ kk, ContDiff ℝ 1 (gn kk) := fun kk => (h1 kk).1.of_le (by exact_mod_cast le_top)
  have hm : ∀ {ff : E3 → ℝ}, ContDiff ℝ 1 ff → MemLp ff 2 (volume.restrict Om) := fun hf =>
    memLp_of_continuous hO hb hf.continuous hf.continuous.aestronglyMeasurable
  have hm' : ∀ {ff : E3 → ℝ}, ContDiff ℝ 1 ff → MemLp (∇ ff) 2 (volume.restrict Om) := fun hf =>
    memLp_of_continuous hO hb (continuous_gradient hf) (continuous_gradient hf).aestronglyMeasurable
  have t1 := tendsto_integral_sq (fun kk => hm (hn1 kk)) (hm hg) h2
  have t2 := tendsto_integral_sq (fun kk => hm' (hn1 kk)) (hm' hg) h3
  simp only [Real.norm_eq_abs, sq_abs] at t1
  refine le_of_tendsto_of_tendsto' (t1.const_mul (dirichletEigenvalue Om)) t2 fun kk => ?_
  have h0 : 0 ≤ ∫ xx in Om, gn kk xx ^ 2 := integral_nonneg fun xx => by positivity
  have h4 : 0 ≤ ∫ xx in Om, ‖∇ (gn kk) xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  rcases h0.eq_or_lt with h | h
  · rw [← h, mul_zero]; exact h4
  · rw [← le_div_iff₀ h]
    refine csInf_le ⟨0, ?_⟩ ⟨gn kk, (h1 kk).1, (h1 kk).2.1, (h1 kk).2.2, h, rfl⟩
    rintro qq ⟨ph, -, -, -, h5, rfl⟩
    have h6 : 0 ≤ ∫ xx in Om, ‖∇ ph xx‖ ^ 2 := integral_nonneg fun xx => by positivity
    positivity

/-- The common form of the bounds of Theorem 3(b), without the last division:
`η² λ_D² ⟨E_T^ax⟩ ≤ s_max² ⟨F⟩` if `F ≥ ‖∇Ω_rot‖²_∞ E_P^ax`. -/
theorem toroidal_core (hS : ToroidalDynamo mu0 eta Om uu BB dB EE JJ gg dg WW GW Sr) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, gg tt xx ^ 2 ≤ CC)
    (hSr : ∀ᵐ tt, 0 < tt → ∀ᵐ xx ∂(volume : Measure E3).restrict Om, Sr tt xx = 0) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {FF : ℝ → ℝ≥0∞}
    (hF : ∀ᵐ tt, 0 < tt → eLpNorm (GW tt) ∞ (volume.restrict Om) ^ 2
      * ENNReal.ofReal (magneticEnergy mu0 (meridional (axMeanField (BB tt)))) ≤ FF tt ∨
      ∀ᵐ xx ∂(volume : Measure E3).restrict Om, meridional (axMeanField (BB tt)) xx = 0) {LT LF : ℝ≥0∞}
    (hLT : HasTimeAverage Tk (fun tt => ENNReal.ofReal (toroidalEnergy mu0 Om (gg tt))) LT)
    (hLF : HasTimeAverage Tk FF LF) :
    ENNReal.ofReal (eta ^ 2 * dirichletEigenvalue Om ^ 2) * LT ≤ ENNReal.ofReal (axisRadius Om ^ 2) * LF := by
  have hm0 := hS.mu0_pos
  have he := hS.eta_pos
  have hOm := hS.isOpen.measurableSet
  set la := dirichletEigenvalue Om with hla
  have hla0 : 0 ≤ la := dirichletEigenvalue_nonneg Om
  rcases hla0.eq_or_lt with h0 | hlp
  · rw [← h0]; simp
  set sm := axisRadius Om with hsm
  refine average_of_linear hT (cc := eta * la * sm ^ 2 / mu0) (CC := CC) (by positivity) (fun tt => ?_)
    hS.energy.1 ?_ ?_ hLT (hLF.const_mul ENNReal.ofReal_ne_top)
  · unfold toroidalEnergy magneticEnergyOn
    have : 0 ≤ ∫ xx in Om, ‖gg tt xx • azimuthal xx‖ ^ 2 := integral_nonneg fun xx => by positivity
    positivity
  · intro TT hTT
    have h0 : 0 ≤ ∫ xx in Om, gg TT xx ^ 2 := integral_nonneg fun xx => by positivity
    rw [abs_of_nonneg (by positivity)]
    linarith [hbd TT hTT]
  filter_upwards [hS.at_time, hS.data, hS.balance, hSr, hF, hS.shear_integrable] with tt a1 a2 a3 a4 a5 a6 ht hfin
  have hI := a1 ht
  have hD := a2 ht
  have hgc := hD.g_smooth
  have hMc := continuous_axMeanField hI.field_cont
  have hbal := a3 ht
  have hs0 : ∫ xx in Om, gg tt xx * Sr tt xx = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [a4 ht] with xx hx
    rw [hx]; simp
  rw [hs0, add_zero] at hbal
  have hax0 : 0 ≤ axisIntegral Om (gg tt) := by
    unfold axisIntegral
    have : 0 ≤ ∫ zz in {zz : ℝ | (!₂[0, 0, zz] : E3) ∈ Om}, gg tt !₂[0, 0, zz] ^ 2 :=
      integral_nonneg fun zz => by positivity
    positivity
  set Aq := ∫ xx in Om, ‖∇ (gg tt) xx‖ ^ 2 with hAq
  have hA0 : 0 ≤ Aq := integral_nonneg fun xx => by positivity
  set gq := ∫ xx in Om, gg tt xx ^ 2 with hgq
  have hg0 : 0 ≤ gq := integral_nonneg fun xx => by positivity
  have hP : la * gq ≤ Aq := dirichlet_poincare hOm hS.bounded hgc hD.g_dirichlet
  have hg2 : MemLp (gg tt) 2 (volume.restrict Om) :=
    memLp_of_continuous hOm hS.bounded hgc.continuous hgc.continuous.aestronglyMeasurable
  -- the toroidal energy
  have hET : 2 * mu0 * toroidalEnergy mu0 Om (gg tt) ≤ sm ^ 2 * gq := by
    unfold toroidalEnergy magneticEnergyOn
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, hgq, ← integral_const_mul]
    apply integral_mono_of_nonneg (.of_forall fun xx => by positivity) (hg2.integrable_sq.const_mul _)
    filter_upwards [ae_restrict_mem hOm] with xx hx
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_azimuthal, mul_comm]
    have h1 := le_axisRadius hS.bounded hx
    have h2 := axisDistance_nonneg xx
    gcongr
  -- the shear source
  obtain ⟨CB, hCB, hdB⟩ := exists_decay_bound hI.field_cont hI.field_decay
  have hMm : MemLp (meridional (axMeanField (BB tt))) 2 volume :=
    memLp_two_of_decay (aestronglyMeasurable_meridional hMc.aestronglyMeasurable) hCB
      fun xx => (norm_meridional_le _ xx).trans (hdB xx).2
  have hMi : Integrable (fun xx => ‖meridional (axMeanField (BB tt)) xx‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hMm.aestronglyMeasurable).1 hMm
  set bq := ∫ xx in Om, ‖meridional (axMeanField (BB tt)) xx‖ ^ 2 with hbq
  have hb0 : 0 ≤ bq := integral_nonneg fun xx => by positivity
  have hbE : bq ≤ 2 * mu0 * magneticEnergy mu0 (meridional (axMeanField (BB tt))) := by
    unfold magneticEnergy
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    exact setIntegral_le_integral hMi (.of_forall fun xx => by positivity)
  have hE0 : 0 ≤ magneticEnergy mu0 (meridional (axMeanField (BB tt))) := by
    have : 0 < 2 * mu0 := by positivity
    by_contra hcon
    push Not at hcon
    nlinarith
  have hf0 : 0 ≤ (FF tt).toReal := ENNReal.toReal_nonneg
  -- a bound of the source of the form `P √A`
  have key : sm ≠ 0 → ∃ PP : ℝ, 0 ≤ PP ∧ PP ^ 2 * la ≤ 2 * mu0 * (FF tt).toReal ∧
      ∫ xx in Om, gg tt xx * ⟪meridional (axMeanField (BB tt)) xx, GW tt xx⟫ ≤ PP * Real.sqrt Aq := by
    intro hsm0
    have hFt : FF tt ≠ ∞ := by
      intro h
      apply hfin
      rw [h, ENNReal.mul_top]
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hzero : (∀ᵐ xx ∂(volume : Measure E3).restrict Om, meridional (axMeanField (BB tt)) xx = 0) →
        ∃ PP : ℝ, 0 ≤ PP ∧ PP ^ 2 * la ≤ 2 * mu0 * (FF tt).toReal ∧
          ∫ xx in Om, gg tt xx * ⟪meridional (axMeanField (BB tt)) xx, GW tt xx⟫ ≤ PP * Real.sqrt Aq := by
      intro hz
      refine ⟨0, le_rfl, by simp; positivity, ?_⟩
      rw [zero_mul]
      apply le_of_eq
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with xx hx
      rw [hx]; simp
    rcases a5 ht with h5 | h5
    swap
    · exact hzero h5
    set NN := eLpNorm (GW tt) ∞ (volume.restrict Om) with hNN
    by_cases hNt : NN = ∞
    · apply hzero
      have hEz : magneticEnergy mu0 (meridional (axMeanField (BB tt))) ≤ 0 := by
        by_contra hcon
        apply hFt
        rw [hNt, ENNReal.top_pow two_ne_zero, ENNReal.top_mul (by
          rwa [Ne, ENNReal.ofReal_eq_zero])] at h5
        exact top_le_iff.1 h5
      have hbz : bq = 0 := le_antisymm (hbE.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hEz)) hb0
      have h6 := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun xx => by positivity)
        hMi.integrableOn).1 hbz
      filter_upwards [h6] with xx hx
      simpa using hx
    · refine ⟨NN.toReal * Real.sqrt bq * (Real.sqrt la)⁻¹, by positivity, ?_, ?_⟩
      · have h7 := ENNReal.toReal_mono hFt h5
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hE0] at h7
        rw [mul_pow, mul_pow, Real.sq_sqrt hb0, inv_pow, Real.sq_sqrt hla0, mul_assoc,
          inv_mul_cancel₀ hlp.ne', mul_one]
        calc NN.toReal ^ 2 * bq ≤ NN.toReal ^ 2
              * (2 * mu0 * magneticEnergy mu0 (meridional (axMeanField (BB tt)))) := by gcongr
          _ = 2 * mu0 * (NN.toReal ^ 2 * magneticEnergy mu0 (meridional (axMeanField (BB tt)))) := by ring
          _ ≤ _ := by gcongr
      · have hbdd := ae_norm_le_toReal hD.gw_mem.aestronglyMeasurable hNt
        have hMo : MemLp (meridional (axMeanField (BB tt))) 2 (volume.restrict Om) := hMm.restrict Om
        have hfg : Integrable (fun xx => ‖gg tt xx‖ * ‖meridional (axMeanField (BB tt)) xx‖)
            (volume.restrict Om) := hg2.norm.integrable_mul hMo.norm
        have hCS := integral_mul_le_sqrt (mm := volume.restrict Om) (fun xx => norm_nonneg (gg tt xx))
          (fun xx => norm_nonneg (meridional (axMeanField (BB tt)) xx)) hg2.aestronglyMeasurable.norm
          hMo.aestronglyMeasurable.norm (by simpa [Real.norm_eq_abs, sq_abs] using hg2.integrable_sq)
          hMi.integrableOn
        simp only [Real.norm_eq_abs, sq_abs] at hCS
        calc ∫ xx in Om, gg tt xx * ⟪meridional (axMeanField (BB tt)) xx, GW tt xx⟫
            ≤ ∫ xx in Om, NN.toReal * (‖gg tt xx‖ * ‖meridional (axMeanField (BB tt)) xx‖) := by
              refine (le_abs_self _).trans ?_
              rw [← Real.norm_eq_abs]
              apply norm_integral_le_of_norm_le (hfg.const_mul _)
              filter_upwards [hbdd] with xx hx
              rw [norm_mul]
              calc ‖gg tt xx‖ * ‖⟪meridional (axMeanField (BB tt)) xx, GW tt xx⟫‖
                  ≤ ‖gg tt xx‖ * (‖meridional (axMeanField (BB tt)) xx‖ * NN.toReal) := by
                    gcongr
                    exact (norm_inner_le_norm _ _).trans (by gcongr)
                _ = _ := by ring
          _ = NN.toReal * ∫ xx in Om, ‖gg tt xx‖ * ‖meridional (axMeanField (BB tt)) xx‖ :=
              integral_const_mul _ _
          _ ≤ NN.toReal * (Real.sqrt gq * Real.sqrt bq) := by
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              simpa only [Real.norm_eq_abs] using hCS
          _ ≤ NN.toReal * ((Real.sqrt la)⁻¹ * Real.sqrt Aq * Real.sqrt bq) := by
              have h8 : Real.sqrt gq ≤ (Real.sqrt la)⁻¹ * Real.sqrt Aq := by
                rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_pos.2 hlp).le]
                apply Real.sqrt_le_sqrt
                rw [inv_mul_eq_div, le_div_iff₀ hlp, mul_comm]; exact hP
              gcongr
          _ = _ := by ring
  set dd := ∫ xx in Om, gg tt xx * dg tt xx with hdd
  have hsm2 : 0 ≤ sm ^ 2 := sq_nonneg _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hsm2]
  have hE1 : la * (2 * mu0 * toroidalEnergy mu0 Om (gg tt)) ≤ sm ^ 2 * Aq := by
    calc la * (2 * mu0 * toroidalEnergy mu0 Om (gg tt)) ≤ la * (sm ^ 2 * gq) := by gcongr
      _ = sm ^ 2 * (la * gq) := by ring
      _ ≤ _ := by gcongr
  by_cases hsm0 : sm = 0
  · rw [hsm0] at hE1 ⊢
    have h9 : toroidalEnergy mu0 Om (gg tt) ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have : 0 < la * (2 * mu0 * toroidalEnergy mu0 Om (gg tt)) := by positivity
      linarith
    have h10 : eta ^ 2 * la ^ 2 * toroidalEnergy mu0 Om (gg tt) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h9
    simpa using h10
  obtain ⟨PP, hP0, hP1, hP2⟩ := key hsm0
  have h11 : eta * Aq + dd ≤ PP * Real.sqrt Aq := by
    have : 0 ≤ eta * axisIntegral Om (gg tt) := by positivity
    linarith
  have h12 := young_sq he hA0 h11
  have h13 : (2 * mu0) * (eta ^ 2 * la ^ 2 * toroidalEnergy mu0 Om (gg tt)
      + eta * la * sm ^ 2 / mu0 * dd) ≤ (2 * mu0) * (sm ^ 2 * (FF tt).toReal) := by
    have e1 : (2 * mu0) * (eta ^ 2 * la ^ 2 * toroidalEnergy mu0 Om (gg tt) + eta * la * sm ^ 2 / mu0 * dd)
        = eta ^ 2 * la * (la * (2 * mu0 * toroidalEnergy mu0 Om (gg tt))) + 2 * eta * la * sm ^ 2 * dd := by
      field_simp
    rw [e1]
    calc eta ^ 2 * la * (la * (2 * mu0 * toroidalEnergy mu0 Om (gg tt))) + 2 * eta * la * sm ^ 2 * dd
        ≤ eta ^ 2 * la * (sm ^ 2 * Aq) + 2 * eta * la * sm ^ 2 * dd := by gcongr
      _ = la * sm ^ 2 * (eta ^ 2 * Aq + 2 * eta * dd) := by ring
      _ ≤ la * sm ^ 2 * PP ^ 2 := by gcongr
      _ = sm ^ 2 * (PP ^ 2 * la) := by ring
      _ ≤ sm ^ 2 * (2 * mu0 * (FF tt).toReal) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h13 (by positivity)

end DynamoLaws
