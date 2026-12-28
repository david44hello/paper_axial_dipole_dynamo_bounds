-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.Theorem3a
public import DynamoLaws.Induction.Average

/-!
# Theorem 3(a): the poloidal–toroidal partition
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal NNReal

variable {mu0 rc ri ro emin : ℝ} {hh : ℝ → ℝ} {uu BB dB EE JJ : ℝ → E3 → E3}

theorem integrableOn_continuous_shell {ff : E3 → ℝ} (hf : Continuous ff) (rx ry : ℝ) :
    IntegrableOn ff (shell rx ry) :=
  (hf.continuousOn.integrableOn_compact (isBounded_shell' rx ry).isCompact_closure).mono_set
    subset_closure

theorem gradientParameter_toReal (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ)
    (hTh : gradientParameter ri ro hh uu < 1) :
    ∀ᵐ tt, 0 < tt → ∀ᵐ xx ∂(volume : Measure E3).restrict (shell ri ro),
      ro ^ 2 / (2 * radialEigenvalue ri ro)
        * |(⟪xx, uu tt xx⟫ / ‖xx‖) * (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2)|
          ≤ (gradientParameter ri ro hh uu).toReal := by
  obtain ⟨KK, hL⟩ := hS.lipschitz
  have hro : 0 < ro := lt_of_le_of_lt hS.ri_nonneg hS.ri_lt
  have hmu := radialEigenvalue_pos hS.ri_nonneg hS.ri_lt
  have hcp : 0 < ro ^ 2 / (2 * radialEigenvalue ri ro) := by positivity
  set QQ := essSup (fun tt => eLpNorm (fun xx => (⟪xx, uu tt xx⟫ / ‖xx‖) *
    (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2)) ∞ (volume.restrict (shell ri ro))) (volume.restrict (Ioi 0)) with hQQ
  have hdef : gradientParameter ri ro hh uu
      = ENNReal.ofReal (ro ^ 2 / (2 * radialEigenvalue ri ro)) * QQ := rfl
  have hQt : QQ ≠ ∞ := by
    intro h
    rw [hdef, h, ENNReal.mul_top (by rwa [Ne, ENNReal.ofReal_eq_zero, not_le])] at hTh
    exact absurd hTh (by simp)
  have h1 : ∀ᵐ tt ∂(volume : Measure ℝ).restrict (Ioi 0), eLpNorm (fun xx => (⟪xx, uu tt xx⟫ / ‖xx‖) *
      (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2)) ∞ (volume.restrict (shell ri ro)) ≤ QQ := ENNReal.ae_le_essSup _
  rw [ae_restrict_iff' measurableSet_Ioi] at h1
  filter_upwards [h1, hS.at_time] with tt h2 h3 ht
  have hum : AEStronglyMeasurable (uu tt) (volume.restrict (shell ri ro)) :=
    (h3 ht).velocity.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (shell_subset hS.rc_nonneg hS.rc_le) le_rfl)
  have hm : AEStronglyMeasurable (fun xx => (⟪xx, uu tt xx⟫ / ‖xx‖) *
      (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2)) ((volume : Measure E3).restrict (shell ri ro)) := by
    have hm1 : AEStronglyMeasurable (fun xx => ⟪xx, uu tt xx⟫)
        ((volume : Measure E3).restrict (shell ri ro)) := aestronglyMeasurable_id.inner hum
    have hm2 : Measurable fun xx : E3 => ‖xx‖⁻¹ := measurable_norm.inv
    have hm3 : Measurable fun xx : E3 => deriv hh ‖xx‖ / hh ‖xx‖ ^ 2 :=
      ((measurable_deriv hh).comp measurable_norm).div
        ((hL.continuous.measurable.comp measurable_norm).pow_const 2)
    exact (hm1.mul hm2.aestronglyMeasurable).mul hm3.aestronglyMeasurable
  have h4 := h2 ht
  filter_upwards [ae_norm_le_toReal hm (ne_top_of_le_ne_top hQt h4)] with xx h5
  rw [hdef, ENNReal.toReal_mul, ENNReal.toReal_ofReal hcp.le]
  exact mul_le_mul_of_nonneg_left (h5.trans (ENNReal.toReal_mono hQt h4)) hcp.le

/-- The pointwise-in-time inequality behind (radial_part), after Young's inequality. -/
theorem partition_at (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ) (hBk : BackusInequality)
    {BP : ℝ → E3 → E3} (hP : ∀ᵐ tt, 0 < tt → IsPoloidalPart (BB tt) (BP tt))
    (hTh : gradientParameter ri ro hh uu < 1) :
    ∀ᵐ tt, 0 < tt →
      radialReynolds ri ro hh uu tt ^ 2 * ENNReal.ofReal (magneticEnergyOn mu0 (shell ri ro) (BB tt)) ≠ ∞ →
      2 * (1 - (gradientParameter ri ro hh uu).toReal) ^ 2 * magneticEnergy mu0 (BP tt)
          + (1 - (gradientParameter ri ro hh uu).toReal) / mu0
            * ∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * (radialField (BB tt) xx * ⟪xx, dB tt xx⟫)
        ≤ (radialReynolds ri ro hh uu tt ^ 2
          * ENNReal.ofReal (magneticEnergyOn mu0 (shell ri ro) (BB tt))).toReal := by
  obtain ⟨KK, hL⟩ := hS.lipschitz
  have hro : 0 < ro := lt_of_le_of_lt hS.ri_nonneg hS.ri_lt
  have hmu := radialEigenvalue_pos hS.ri_nonneg hS.ri_lt
  have hm0 := hS.mu0_pos
  set Th := (gradientParameter ri ro hh uu).toReal with hThd
  have hTh0 : 0 ≤ Th := ENNReal.toReal_nonneg
  have hTh1 : Th < 1 := by
    have := (ENNReal.toReal_lt_toReal (ne_top_of_lt hTh) ENNReal.one_ne_top).2 hTh
    simpa using this
  filter_upwards [hS.at_time, hS.regular, hP, hS.balance, hS.poincare ri, gradientParameter_toReal hS hTh]
    with tt a1 a2 a3 a4 a5 a6 ht hfin
  have hI := a1 ht
  have hw := a2 ht
  obtain ⟨hAi, hwi, hpo⟩ := a5 ht
  have hBk1 := hBk _ _ hI.field_cont hw hAi (a3 ht)
  have hbal := a4 ht
  have hgw := continuous_gradient hw
  have hBc := hI.field_cont
  have hOf := measurableSet_shell ri ro
  have hum : AEStronglyMeasurable (uu tt) (volume.restrict (shell ri ro)) :=
    hI.velocity.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (shell_subset hS.rc_nonneg hS.rc_le) le_rfl)
  set Aq := ∫ xx, ‖∇ (radialField (BB tt)) xx‖ ^ 2 with hAq
  have hA0 : 0 ≤ Aq := integral_nonneg fun xx => by positivity
  set bq := ∫ xx in shell ri ro, ‖BB tt xx‖ ^ 2 with hbq
  have hb0 : 0 ≤ bq := integral_nonneg fun xx => by positivity
  have hbi : IntegrableOn (fun xx => ‖BB tt xx‖ ^ 2) (shell ri ro) :=
    integrableOn_continuous_shell (hBc.norm.pow 2) ri ro
  set NN := radialReynolds ri ro hh uu tt with hNN
  have hEn : magneticEnergyOn mu0 (shell ri ro) (BB tt) = (2 * mu0)⁻¹ * bq := rfl
  -- the advection term
  have hrm : AEStronglyMeasurable (fun xx => ⟪xx, uu tt xx⟫ / hh ‖xx‖)
      ((volume : Measure E3).restrict (shell ri ro)) := by
    have hm1 : AEStronglyMeasurable (fun xx => ⟪xx, uu tt xx⟫)
        ((volume : Measure E3).restrict (shell ri ro)) := aestronglyMeasurable_id.inner hum
    have hm2 : Measurable fun xx : E3 => (hh ‖xx‖)⁻¹ := (hL.continuous.measurable.comp measurable_norm).inv
    exact hm1.mul hm2.aestronglyMeasurable
  have hadv : |∫ xx in shell ri ro, ⟪xx, uu tt xx⟫ / hh ‖xx‖
      * ⟪BB tt xx, ∇ (radialField (BB tt)) xx⟫| ≤ NN.toReal * Real.sqrt bq * Real.sqrt Aq := by
    by_cases hNt : NN = ∞
    · have hE0 : magneticEnergyOn mu0 (shell ri ro) (BB tt) ≤ 0 := by
        by_contra hcon
        apply hfin
        rw [hNt, ENNReal.top_pow two_ne_zero, ENNReal.top_mul]
        rwa [Ne, ENNReal.ofReal_eq_zero]
      have hbz : bq = 0 := by
        rw [hEn] at hE0
        have : 0 < (2 * mu0)⁻¹ := by positivity
        nlinarith
      have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun xx => by positivity) hbi).1 hbz
      have h2 : ∫ xx in shell ri ro, ⟪xx, uu tt xx⟫ / hh ‖xx‖
          * ⟪BB tt xx, ∇ (radialField (BB tt)) xx⟫ = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [h1] with xx hx
        have hz : BB tt xx = 0 := by simpa using hx
        rw [hz]; simp
      rw [h2, abs_zero, hbz]; simp
    · have hbd := ae_norm_le_toReal hrm hNt
      have hgi : IntegrableOn (fun xx => ‖∇ (radialField (BB tt)) xx‖ ^ 2) (shell ri ro) := hAi.integrableOn
      have hfg : IntegrableOn (fun xx => ‖BB tt xx‖ * ‖∇ (radialField (BB tt)) xx‖) (shell ri ro) :=
        integrableOn_continuous_shell (hBc.norm.mul hgw.norm) ri ro
      have hCS := integral_mul_le_sqrt (mm := volume.restrict (shell ri ro)) (fun xx => norm_nonneg (BB tt xx))
        (fun xx => norm_nonneg (∇ (radialField (BB tt)) xx)) hBc.norm.aestronglyMeasurable
        hgw.norm.aestronglyMeasurable hbi hgi
      have hmono : ∫ xx in shell ri ro, ‖∇ (radialField (BB tt)) xx‖ ^ 2 ≤ Aq :=
        setIntegral_le_integral hAi (.of_forall fun xx => by positivity)
      calc |∫ xx in shell ri ro, ⟪xx, uu tt xx⟫ / hh ‖xx‖ * ⟪BB tt xx, ∇ (radialField (BB tt)) xx⟫|
          ≤ ∫ xx in shell ri ro, NN.toReal * (‖BB tt xx‖ * ‖∇ (radialField (BB tt)) xx‖) := by
            rw [← Real.norm_eq_abs]
            apply norm_integral_le_of_norm_le (hfg.const_mul _)
            filter_upwards [hbd] with xx hx
            rw [norm_mul]
            exact mul_le_mul hx (norm_inner_le_norm _ _) (norm_nonneg _) ENNReal.toReal_nonneg
        _ = NN.toReal * ∫ xx in shell ri ro, ‖BB tt xx‖ * ‖∇ (radialField (BB tt)) xx‖ :=
            integral_const_mul _ _
        _ ≤ NN.toReal * (Real.sqrt bq * Real.sqrt Aq) := by
            gcongr
            exact hCS.trans (by gcongr)
        _ = _ := by ring
  -- the diffusivity-gradient term
  have hgrad : |(1 / 2) * ∫ xx in shell ri ro, radialField (BB tt) xx ^ 2 * (⟪xx, uu tt xx⟫ / ‖xx‖)
      * (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2)| ≤ Th * Aq := by
    have hcp : 0 < ro ^ 2 / (2 * radialEigenvalue ri ro) := by positivity
    have h1 : |∫ xx in shell ri ro, radialField (BB tt) xx ^ 2 * (⟪xx, uu tt xx⟫ / ‖xx‖)
        * (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2)|
        ≤ ∫ xx in shell ri ro, Th / (ro ^ 2 / (2 * radialEigenvalue ri ro)) * radialField (BB tt) xx ^ 2 := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (hwi.const_mul _)
      filter_upwards [a6 ht] with xx hx
      rw [mul_assoc, norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [le_div_iff₀ hcp, mul_comm]
      exact hx
    rw [integral_const_mul] at h1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 : Th / (ro ^ 2 / (2 * radialEigenvalue ri ro)) * ∫ xx in shell ri ro, radialField (BB tt) xx ^ 2
        ≤ 2 * (Th * Aq) := by
      have h3 := mul_le_mul_of_nonneg_left hpo hTh0
      have h4 : Th / (ro ^ 2 / (2 * radialEigenvalue ri ro)) * (∫ xx in shell ri ro, radialField (BB tt) xx ^ 2)
          = 2 * (Th * (radialEigenvalue ri ro * ∫ xx in shell ri ro, radialField (BB tt) xx ^ 2)) / ro ^ 2 := by
        field_simp
      rw [h4, div_le_iff₀ (by positivity)]
      linarith
    linarith
  -- Young's inequality
  set dd := ∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * (radialField (BB tt) xx * ⟪xx, dB tt xx⟫) with hdd
  have hmain : (1 - Th) * Aq + dd ≤ (NN.toReal * Real.sqrt bq) * Real.sqrt Aq := by
    have h1 := (abs_le.1 hadv).1
    have h2 := (abs_le.1 hgrad).2
    rw [hbal]
    unfold radialSource
    linarith
  have hy := young_sq (by linarith : 0 < 1 - Th) hA0 hmain
  rw [mul_pow, Real.sq_sqrt hb0] at hy
  have hval : (NN ^ 2 * ENNReal.ofReal (magneticEnergyOn mu0 (shell ri ro) (BB tt))).toReal
      = NN.toReal ^ 2 * ((2 * mu0)⁻¹ * bq) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by rw [hEn]; positivity), hEn]
  rw [hval]
  have hEP : 4 * mu0 * magneticEnergy mu0 (BP tt) ≤ Aq := by
    unfold magneticEnergy
    have : 4 * mu0 * ((2 * mu0)⁻¹ * ∫ xx, ‖BP tt xx‖ ^ 2) = 2 * ∫ xx, ‖BP tt xx‖ ^ 2 := by
      field_simp; ring
    rw [this]; exact hBk1
  have hal2 : 0 ≤ (1 - Th) ^ 2 := sq_nonneg _
  have h5 := mul_le_mul_of_nonneg_left hEP hal2
  have h6 : (2 * mu0) * (2 * (1 - Th) ^ 2 * magneticEnergy mu0 (BP tt) + (1 - Th) / mu0 * dd)
      ≤ NN.toReal ^ 2 * bq := by
    have : (2 * mu0) * (2 * (1 - Th) ^ 2 * magneticEnergy mu0 (BP tt) + (1 - Th) / mu0 * dd)
        = (1 - Th) ^ 2 * (4 * mu0 * magneticEnergy mu0 (BP tt)) + 2 * (1 - Th) * dd := by
      field_simp; ring
    rw [this]; linarith
  have h7 : NN.toReal ^ 2 * ((2 * mu0)⁻¹ * bq) = (NN.toReal ^ 2 * bq) / (2 * mu0) := by
    field_simp
  rw [h7, le_div_iff₀ (by positivity), mul_comm]
  exact h6

/-- The common form of the time-averaged partition bounds. -/
theorem partition_core (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ) (hBk : BackusInequality)
    {BP : ℝ → E3 → E3} (hP : ∀ᵐ tt, 0 < tt → IsPoloidalPart (BB tt) (BP tt)) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in shell rc ro, radialField (BB tt) xx ^ 2 ≤ CC)
    (hTh : gradientParameter ri ro hh uu < 1) {Tk : ℕ → ℝ} (hT : Tendsto Tk atTop atTop)
    {FF : ℝ → ℝ≥0∞} (hFF : ∀ᵐ tt, 0 < tt → radialReynolds ri ro hh uu tt ^ 2
      * ENNReal.ofReal (magneticEnergyOn mu0 (shell ri ro) (BB tt)) ≤ FF tt) {LP LF : ℝ≥0∞}
    (hLP : HasTimeAverage Tk (fun tt => ENNReal.ofReal (magneticEnergy mu0 (BP tt))) LP)
    (hLF : HasTimeAverage Tk FF LF) :
    2 * (1 - gradientParameter ri ro hh uu) ^ 2 * LP ≤ LF := by
  have hm0 := hS.mu0_pos
  have hTt := ne_top_of_lt hTh
  set Th := (gradientParameter ri ro hh uu).toReal with hThd
  have hTh1 : Th ≤ 1 := by
    have := (ENNReal.toReal_lt_toReal hTt ENNReal.one_ne_top).2 hTh
    simpa using this.le
  have hcoef : 2 * (1 - gradientParameter ri ro hh uu) ^ 2 = ENNReal.ofReal (2 * (1 - Th) ^ 2) := by
    rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_pow (by linarith),
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hTt]
    simp
  rw [hcoef]
  refine average_of_linear hT (cc := (1 - Th) / mu0) (CC := emin⁻¹ * CC) (by positivity)
    (fun tt => ?_) hS.energy.1 ?_ ?_ hLP hLF
  · unfold magneticEnergy
    have : 0 ≤ ∫ xx, ‖BP tt xx‖ ^ 2 := integral_nonneg fun xx => by positivity
    positivity
  · intro TT hTT
    obtain ⟨YY, dY, hY, -, -⟩ := hS.path
    have hwi : IntegrableOn (fun xx => radialField (BB TT) xx ^ 2) (shell rc ro) := by
      have h1 : MemLp (radialField (BB TT)) 2 (volume.restrict (shell rc ro)) :=
        (memLp_congr_ae (hY TT hTT)).1 (Lp.memLp (YY TT))
      exact h1.integrable_sq
    have he := hS.emin_pos
    have h2 : ∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * radialField (BB TT) xx ^ 2
        ≤ emin⁻¹ * ∫ xx in shell rc ro, radialField (BB TT) xx ^ 2 := by
      rw [← integral_const_mul]
      apply integral_mono_of_nonneg _ (hwi.const_mul _)
      · refine .of_forall fun xx => ?_
        exact mul_le_mul_of_nonneg_right (inv_anti₀ he (hS.lower _)) (sq_nonneg _)
      · refine .of_forall fun xx => ?_
        have hp := he.trans_le (hS.lower ‖xx‖)
        simp only [Pi.zero_apply]; positivity
    have h0 : 0 ≤ ∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * radialField (BB TT) xx ^ 2 := by
      apply integral_nonneg fun xx => ?_
      have hp := he.trans_le (hS.lower ‖xx‖)
      simp only [Pi.zero_apply]; positivity
    have h3 := mul_le_mul_of_nonneg_left (hbd TT hTT) (inv_pos.2 he).le
    rw [abs_of_nonneg (by positivity)]
    linarith
  · filter_upwards [partition_at hS hBk hP hTh, hFF] with tt h1 h2 ht hfin
    have h3 := ne_top_of_le_ne_top hfin (h2 ht)
    exact (h1 ht h3).trans (ENNReal.toReal_mono hfin (h2 ht))

/-- **Theorem 3(a), equation (radial_part).** If `sup_t ‖w‖_{L²(Ω_cond)} < ∞` and `Θ_η < 1`, then
`2 (1 - Θ_η)² ⟨E_P⟩ ≤ ⟨‖r u_r/η‖²_{L^∞(Ω_fl)} E_tot^fl⟩` in `[0, ∞]`. -/
theorem theorem_3a_partition (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ)
    (hBk : BackusInequality) {BP : ℝ → E3 → E3} (hP : ∀ᵐ tt, 0 < tt → IsPoloidalPart (BB tt) (BP tt))
    {CC : ℝ} (hbd : ∀ tt, 0 ≤ tt → ∫ xx in shell rc ro, radialField (BB tt) xx ^ 2 ≤ CC)
    (hTh : gradientParameter ri ro hh uu < 1) {Tk : ℕ → ℝ} (hT : Tendsto Tk atTop atTop) {LP LR : ℝ≥0∞}
    (hLP : HasTimeAverage Tk (fun tt => ENNReal.ofReal (magneticEnergy mu0 (BP tt))) LP)
    (hLR : HasTimeAverage Tk (fun tt => radialReynolds ri ro hh uu tt ^ 2
      * ENNReal.ofReal (magneticEnergyOn mu0 (shell ri ro) (BB tt))) LR) :
    2 * (1 - gradientParameter ri ro hh uu) ^ 2 * LP ≤ LR :=
  partition_core hS hBk hP hbd hTh hT (.of_forall fun _ _ => le_rfl) hLP hLR

/-- **Theorem 3(a), factored form.** With `Rm = sup_t ‖r u_r/η‖_{L^∞(Ω_fl)} < ∞`:
`2 (1 - Θ_η)² ⟨E_P⟩ ≤ Rm² ⟨E_tot^fl⟩`. For `Rm = 0` this says `⟨E_P⟩ = 0`. -/
theorem theorem_3a_factored (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ)
    (hBk : BackusInequality) {BP : ℝ → E3 → E3} (hP : ∀ᵐ tt, 0 < tt → IsPoloidalPart (BB tt) (BP tt))
    {CC : ℝ} (hbd : ∀ tt, 0 ≤ tt → ∫ xx in shell rc ro, radialField (BB tt) xx ^ 2 ≤ CC)
    (hTh : gradientParameter ri ro hh uu < 1) {Tk : ℕ → ℝ} (hT : Tendsto Tk atTop atTop) {LP LE : ℝ≥0∞}
    (hLP : HasTimeAverage Tk (fun tt => ENNReal.ofReal (magneticEnergy mu0 (BP tt))) LP)
    (hLE : HasTimeAverage Tk (fun tt => ENNReal.ofReal (magneticEnergyOn mu0 (shell ri ro) (BB tt))) LE)
    (hRm : essSup (radialReynolds ri ro hh uu) (volume.restrict (Ioi 0)) ≠ ∞) :
    2 * (1 - gradientParameter ri ro hh uu) ^ 2 * LP
      ≤ essSup (radialReynolds ri ro hh uu) (volume.restrict (Ioi 0)) ^ 2 * LE := by
  refine partition_core hS hBk hP hbd hTh hT ?_ hLP (hLE.const_mul (ENNReal.pow_ne_top hRm))
  have h1 : ∀ᵐ tt ∂(volume : Measure ℝ).restrict (Ioi 0), radialReynolds ri ro hh uu tt
      ≤ essSup (radialReynolds ri ro hh uu) (volume.restrict (Ioi 0)) := ENNReal.ae_le_essSup _
  rw [ae_restrict_iff' measurableSet_Ioi] at h1
  filter_upwards [h1] with tt h2 ht
  gcongr
  exact h2 ht

end DynamoLaws
