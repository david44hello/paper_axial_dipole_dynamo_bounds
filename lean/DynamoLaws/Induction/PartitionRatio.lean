-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.Partition
public import DynamoLaws.Induction.ShellOrthogonal

/-!
# Theorem 3(a): the toroidal share of a slow radial dynamo
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal NNReal

variable {mu0 rc ri ro emin : ℝ} {hh : ℝ → ℝ} {uu BB dB EE JJ : ℝ → E3 → E3}

/-- The weighted radial energy of the conductor stays bounded when `‖w‖_{L²}` does. -/
private lemma weighted_energy_bound (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in shell rc ro, radialField (BB tt) xx ^ 2 ≤ CC) {TT : ℝ} (hTT : 0 ≤ TT) :
    |(1 / 2) * ∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * radialField (BB TT) xx ^ 2| ≤ emin⁻¹ * CC := by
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

private lemma magneticEnergy_nonneg' (hm0 : 0 < mu0) (FF : E3 → E3) : 0 ≤ magneticEnergy mu0 FF := by
  unfold magneticEnergy
  have : 0 ≤ ∫ xx, ‖FF xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  positivity

private lemma magneticEnergyOn_nonneg' (hm0 : 0 < mu0) (SS : Set E3) (FF : E3 → E3) :
    0 ≤ magneticEnergyOn mu0 SS FF := by
  unfold magneticEnergyOn
  have : 0 ≤ ∫ xx in SS, ‖FF xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  positivity

/-- `E_tot^fl ≤ E_P + E_T^fl`. -/
private lemma energy_split_le (hm0 : 0 < mu0) {Om : Set E3} {J1 B1 P1 : E3 → E3} (hc : Continuous B1)
    (hF : IsFieldOf mu0 Om J1 B1) (hP : IsPoloidalPart B1 P1) (hi : 0 ≤ ri) (hio : ri < ro) :
    magneticEnergyOn mu0 (shell ri ro) B1
      ≤ magneticEnergy mu0 P1 + magneticEnergyOn mu0 (shell ri ro) (fun xx => B1 xx - P1 xx) := by
  have h1 := shell_energy_split hc hF.gauss hP ri ro hi hio
  have h2 : ∫ xx in shell ri ro, ‖P1 xx‖ ^ 2 ≤ ∫ xx, ‖P1 xx‖ ^ 2 :=
    setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm hP.memLp.aestronglyMeasurable).1 hP.memLp)
      (.of_forall fun xx => by positivity)
  unfold magneticEnergyOn magneticEnergy
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

/-- The algebra of the ratio form. -/
private lemma ratio_algebra {aa pp xx nn mm tt Rm : ℝ} (hRm : 0 < Rm) (hn : 0 ≤ nn) (hnR : nn ≤ Rm)
    (hm : 0 ≤ mm) (h1 : aa * pp + xx ≤ nn ^ 2 * mm) (h2 : mm ≤ pp + tt) :
    (aa / Rm ^ 2 - 1) * pp + xx / Rm ^ 2 ≤ tt := by
  have h3 : nn ^ 2 * mm ≤ Rm ^ 2 * (pp + tt) :=
    mul_le_mul (pow_le_pow_left₀ hn hnR 2) h2 hm (by positivity)
  have h4 : (aa / Rm ^ 2 - 1) * pp + xx / Rm ^ 2 = (aa * pp + xx) / Rm ^ 2 - pp := by
    field_simp; ring
  rw [h4, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith

/-- **Theorem 3(a), ratio.** With `Rm = sup_t ‖r u_r/η‖_{L^∞(Ω_fl)}`, `0 < Rm < ∞`:
`(2(1-Θ_η)²/Rm² - 1) ⟨E_P⟩ ≤ ⟨E_T^fl⟩`, that is `⟨E_T^fl⟩/⟨E_P⟩ ≥ 2(1-Θ_η)²/Rm² - 1` when
`0 < ⟨E_P⟩ < ∞`. `E_T^fl` is the energy of `B_T = B - B_P` in the fluid shell. -/
theorem theorem_3a_ratio (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ) (hBk : BackusInequality)
    {BP : ℝ → E3 → E3} (hP : ∀ᵐ tt, 0 < tt → IsPoloidalPart (BB tt) (BP tt)) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in shell rc ro, radialField (BB tt) xx ^ 2 ≤ CC)
    (hTh : gradientParameter ri ro hh uu < 1) {Tk : ℕ → ℝ} (hT : Tendsto Tk atTop atTop) {LP LT : ℝ≥0∞}
    (hLP : HasTimeAverage Tk (fun tt => ENNReal.ofReal (magneticEnergy mu0 (BP tt))) LP)
    (hLT : HasTimeAverage Tk (fun tt =>
      ENNReal.ofReal (magneticEnergyOn mu0 (shell ri ro) (fun xx => BB tt xx - BP tt xx))) LT)
    {Rm : ℝ} (hRm : 0 < Rm)
    (hRs : essSup (radialReynolds ri ro hh uu) (volume.restrict (Ioi 0)) = ENNReal.ofReal Rm)
    (hPt : LP ≠ ∞) :
    ENNReal.ofReal (2 * (1 - (gradientParameter ri ro hh uu).toReal) ^ 2 / Rm ^ 2 - 1) * LP ≤ LT := by
  have hm0 := hS.mu0_pos
  set Th := (gradientParameter ri ro hh uu).toReal with hThd
  rcases le_total (2 * (1 - Th) ^ 2 / Rm ^ 2 - 1) 0 with hk | hk
  · rw [ENNReal.ofReal_of_nonpos hk, zero_mul]; exact zero_le
  have h1 : ∀ᵐ tt ∂(volume : Measure ℝ).restrict (Ioi 0),
      radialReynolds ri ro hh uu tt ≤ ENNReal.ofReal Rm := by
    rw [← hRs]; exact ENNReal.ae_le_essSup _
  rw [ae_restrict_iff' measurableSet_Ioi] at h1
  refine average_of_linear hT (cc := (1 - Th) / mu0 / Rm ^ 2) (CC := emin⁻¹ * CC) hk
    (fun tt => magneticEnergy_nonneg' hm0 (BP tt)) hS.energy.1
    (fun TT hTT => weighted_energy_bound hS hbd hTT) ?_ hLP hLT
  filter_upwards [partition_at hS hBk hP hTh, h1, hS.at_time, hP] with tt a1 a2 a3 a4 ht _
  have hN := a2 ht
  have hNt : radialReynolds ri ro hh uu tt ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hN
  have hI := a3 ht
  have hE0 := magneticEnergyOn_nonneg' hm0 (shell ri ro) (BB tt)
  have b1 := a1 ht (ENNReal.mul_ne_top (ENNReal.pow_ne_top hNt) ENNReal.ofReal_ne_top)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hE0] at b1
  have hNR : (radialReynolds ri ro hh uu tt).toReal ≤ Rm := ENNReal.toReal_le_of_le_ofReal hRm.le hN
  rw [ENNReal.toReal_ofReal (magneticEnergyOn_nonneg' hm0 _ _), div_mul_eq_mul_div _ (Rm ^ 2)]
  exact ratio_algebra hRm ENNReal.toReal_nonneg hNR hE0 b1
    (energy_split_le hm0 hI.field_cont hI.field (a4 ht) hS.ri_nonneg hS.ri_lt)

end DynamoLaws
