-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Riesz.Theorem4Main

/-!
# Theorem 4(b): floors for the viscous dissipation and the total power
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {mu0 : ℝ} {Om : Set E3} {sg : E3 → ℝ} {uu BB JJ : ℝ → E3 → E3}

/-- `‖σ^{1/2}‖_{L⁶}² = ‖σ‖_{L³}`. -/
theorem eLpNorm_sqrt_sq (hs : ∀ xx, 0 ≤ sg xx) (hm : Measurable sg) (mm : Measure E3) :
    eLpNorm (fun xx => Real.sqrt (sg xx)) 6 mm ^ 2 = eLpNorm sg 3 mm := by
  have h1 := eLpNorm_norm_rpow (μ := mm) (p := 3) (fun xx => Real.sqrt (sg xx)) (q := 2)
    hm.sqrt.aestronglyMeasurable two_pos
  have h2 : (3 : ℝ≥0∞) * ENNReal.ofReal 2 = 6 := by
    rw [ENNReal.ofReal_ofNat]; norm_num
  rw [h2] at h1
  have h3 : (fun xx => ‖Real.sqrt (sg xx)‖ ^ (2 : ℝ)) = sg := by
    funext xx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (hs xx)]
  rw [h3] at h1
  rw [h1, ← ENNReal.rpow_natCast]
  norm_num

/-- A bounded conductivity on a bounded set lies in `L³`. -/
theorem eLpNorm_sigma_ne_top (hS : DissipativeSolution mu0 Om sg uu BB JJ) {smax : ℝ}
    (hhi : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, sg xx ≤ smax) : eLpNorm sg 3 (volume.restrict Om) ≠ ∞ := by
  have : IsFiniteMeasure ((volume : Measure E3).restrict Om) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS.bounded.measure_lt_top⟩
  refine (MemLp.of_bound hS.sigma_meas.aestronglyMeasurable smax ?_).eLpNorm_ne_top
  filter_upwards [hhi] with xx hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hS.sigma_nonneg xx)]
  exact hx

/-- **Theorem 4(b), equation (visc_floor).** Let `σ ≤ σmax` on `Ω` and let the velocity obey a
Korn–Sobolev inequality `‖u‖_{L⁶(Ω)} ≤ C ‖S(u)‖_{L²(Ω)}` at almost every time. A sustained dynamo
obeys `sup_t Φ_ν(t) ≥ 2ρν / (μ₀² S₃² C² σmax ‖σ‖_{L³(Ω)})`. -/
theorem theorem_4b (hT : TalentiInequality) (hS : DissipativeSolution mu0 Om sg uu BB JJ)
    {smax CC rho nu : ℝ} (hhi : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, sg xx ≤ smax) (hC : 0 < CC) (hrho : 0 < rho)
    (hnu : 0 < nu) {GG : ℝ → GradField}
    (hKS : ∀ᵐ tt, 0 < tt → eLpNorm (uu tt) 6 (volume.restrict Om)
      ≤ ENNReal.ofReal CC * eLpNorm (strainNorm (GG tt)) 2 (volume.restrict Om))
    (hsus : Tendsto (fun TT => ∫ tt in (0 : ℝ)..TT, (ohmic Om sg (JJ tt)).toReal) atTop atTop) :
    ENNReal.ofReal (viscousFloor rho nu mu0 CC smax Om sg)
      ≤ essSup (fun tt => viscous rho nu Om (GG tt)) (volume.restrict (Ioi 0)) := by
  set VV := essSup (fun tt => viscous rho nu Om (GG tt)) (volume.restrict (Ioi 0)) with hVV
  by_cases hVt : VV = ∞
  · rw [hVt]; exact le_top
  have hmu := hS.mu0_pos
  have hS3 := sobolevS3_pos
  have hsig := eLpNorm_sigma_ne_top hS hhi
  have hsq := eLpNorm_sqrt_sq hS.sigma_nonneg hS.sigma_meas (volume.restrict Om)
  set RN := eLpNorm (fun xx => Real.sqrt (sg xx)) 6 (volume.restrict Om) with hRN
  have hRt : RN ≠ ∞ := by
    intro h
    rw [h] at hsq
    exact hsig (by rw [← hsq]; simp)
  have hrn : (0 : ℝ) < 2 * rho * nu := by positivity
  set WW : ℝ := Real.sqrt (VV.toReal / (2 * rho * nu)) with hWW
  have hbound : ∀ᵐ tt ∂(volume : Measure ℝ).restrict (Ioi 0),
      eLpNorm (fun xx => Real.sqrt (sg xx) • uu tt xx) 6 (volume.restrict Om)
        ≤ ENNReal.ofReal (Real.sqrt smax * (CC * WW)) := by
    have h1 : ∀ᵐ tt ∂(volume : Measure ℝ).restrict (Ioi 0), viscous rho nu Om (GG tt) ≤ VV :=
      ENNReal.ae_le_essSup _
    have h2 := ae_restrict_of_ae (s := Ioi (0 : ℝ)) hKS
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioi] with tt h3 h4 h5
    have h6 : eLpNorm (strainNorm (GG tt)) 2 (volume.restrict Om) ≤ ENNReal.ofReal WW := by
      unfold viscous at h3
      have h7 : eLpNorm (strainNorm (GG tt)) 2 (volume.restrict Om) ^ 2
          ≤ ENNReal.ofReal WW ^ 2 := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
          ENNReal.ofReal_div_of_pos hrn, ENNReal.ofReal_toReal hVt,
          ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hrn)) (Or.inl ENNReal.ofReal_ne_top),
          mul_comm]
        exact h3
      exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h7
    calc eLpNorm (fun xx => Real.sqrt (sg xx) • uu tt xx) 6 (volume.restrict Om)
        ≤ ENNReal.ofReal (Real.sqrt smax) * eLpNorm (uu tt) 6 (volume.restrict Om) := by
          refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ ?_ 6
          · exact (hS.sigma_meas.sqrt.aestronglyMeasurable).smul (hS.u_meas tt)
          filter_upwards [hhi] with xx hx
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx) (norm_nonneg _)
      _ ≤ ENNReal.ofReal (Real.sqrt smax) * (ENNReal.ofReal CC * ENNReal.ofReal WW) := by
          gcongr
          exact (h4 h5).trans (by gcongr)
      _ = ENNReal.ofReal (Real.sqrt smax * (CC * WW)) := by
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul hC.le]
  have hthr := theorem_4a_threshold hT hS (ss := 6) (rr := 6) (by norm_num) (by norm_num)
    (by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
      norm_num) hRt hsus
  have h1 : ENNReal.ofReal (1 / sobolevS3)
      ≤ ENNReal.ofReal (mu0 * (Real.sqrt smax * (CC * WW)) * RN.toReal) := by
    refine hthr.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hmu.le, ENNReal.ofReal_toReal hRt]
    gcongr
    exact essSup_le_of_ae_le _ hbound
  have h2 : 1 / sobolevS3 ≤ mu0 * (Real.sqrt smax * (CC * WW)) * RN.toReal := by
    by_contra hcon
    push Not at hcon
    exact absurd h1 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hcon))
  have hpos : 0 < mu0 * (Real.sqrt smax * (CC * WW)) * RN.toReal := lt_of_lt_of_le (by positivity) h2
  have hsm : 0 < smax := by
    by_contra hcon
    rw [Real.sqrt_eq_zero_of_nonpos (not_lt.1 hcon)] at hpos
    simp at hpos
  have hRp : 0 < RN.toReal := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h => ?_
    rw [← h] at hpos; simp at hpos
  have h3 : (1 / sobolevS3) ^ 2 ≤ (mu0 * (Real.sqrt smax * (CC * WW)) * RN.toReal) ^ 2 := by
    gcongr
  have hs3 : (eLpNorm sg 3 (volume.restrict Om)).toReal = RN.toReal ^ 2 := by
    rw [← hsq, ENNReal.toReal_pow]
  have h4 : (mu0 * (Real.sqrt smax * (CC * WW)) * RN.toReal) ^ 2
      = mu0 ^ 2 * CC ^ 2 * smax * RN.toReal ^ 2 * (VV.toReal / (2 * rho * nu)) := by
    have e1 : Real.sqrt smax ^ 2 = smax := Real.sq_sqrt hsm.le
    have e2 : WW ^ 2 = VV.toReal / (2 * rho * nu) := Real.sq_sqrt (by positivity)
    calc _ = mu0 ^ 2 * CC ^ 2 * Real.sqrt smax ^ 2 * RN.toReal ^ 2 * WW ^ 2 := by ring
      _ = _ := by rw [e1, e2]
  rw [h4] at h3
  apply ENNReal.ofReal_le_of_le_toReal
  unfold viscousFloor
  rw [hs3, div_le_iff₀ (by positivity)]
  rw [div_pow, one_pow, div_le_iff₀ (by positivity), mul_div_assoc', div_mul_eq_mul_div,
    le_div_iff₀ hrn] at h3
  linarith

/-- **Theorem 4(b) for no-slip velocities.** For incompressible velocities in `H¹₀(Ω; ℝ³)` the
constant `C = √2 S₃` is admissible. -/
theorem theorem_4b_noSlip (hT : TalentiInequality) (hS : DissipativeSolution mu0 Om sg uu BB JJ)
    {smax rho nu : ℝ} (hhi : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, sg xx ≤ smax) (hrho : 0 < rho) (hnu : 0 < nu)
    {GG : ℝ → GradField} (hns : ∀ᵐ tt, 0 < tt → IsNoSlip Om (uu tt) (GG tt))
    (hdiv : ∀ᵐ tt, 0 < tt → ∀ᵐ xx, ∑ ii, GG tt xx ii ii = 0)
    (hsus : Tendsto (fun TT => ∫ tt in (0 : ℝ)..TT, (ohmic Om sg (JJ tt)).toReal) atTop atTop) :
    ENNReal.ofReal (viscousFloor rho nu mu0 (Real.sqrt 2 * sobolevS3) smax Om sg)
      ≤ essSup (fun tt => viscous rho nu Om (GG tt)) (volume.restrict (Ioi 0)) := by
  refine theorem_4b hT hS hhi (mul_pos (by positivity) sobolevS3_pos) hrho hnu ?_ hsus
  filter_upwards [hns, hdiv] with tt h1 h2 h3
  have h4 := noSlip_korn_sobolev hT (h1 h3) (h2 h3)
  have h5 := noSlip_ae_eq_zero hS.isOpen (h1 h3)
  have h6 : eLpNorm (strainNorm (GG tt)) 2 (volume.restrict Om)
      = eLpNorm (strainNorm (GG tt)) 2 volume := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS.isOpen.measurableSet.nullMeasurableSet]
    apply eLpNorm_congr_ae
    filter_upwards [h5] with xx hx
    by_cases hO : xx ∈ Om
    · rw [indicator_of_mem hO]
    · rw [indicator_of_notMem hO]
      simp [strainNorm, (hx hO).2]
  rw [h6]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans h4

/-- The numerical constant of the uniform no-slip ball: `18.61 ≤ 1/(S₃⁴ (4π/3)^{1/3})`. -/
theorem noSlip_ball_constant :
    18.61 ≤ 1 / (sobolevS3 ^ 4 * (4 * Real.pi / 3) ^ (1 / 3 : ℝ)) := by
  have hp := Real.pi_pos
  have h1 := one_div_sobolevS3
  have h2 : 1 / (sobolevS3 ^ 4 * (4 * Real.pi / 3) ^ (1 / 3 : ℝ))
      = 9 * (3 * Real.pi ^ 7 / 1024) ^ (1 / 3 : ℝ) := by
    have e1 : 1 / (sobolevS3 ^ 4 * (4 * Real.pi / 3) ^ (1 / 3 : ℝ))
        = (1 / sobolevS3) ^ 4 * ((4 * Real.pi / 3) ^ (1 / 3 : ℝ))⁻¹ := by
      field_simp
    rw [e1, h1, mul_pow, ← Real.inv_rpow (by positivity), ← Real.rpow_natCast (_ ^ _) 4,
      ← Real.rpow_mul (by positivity), mul_comm (1 / 3 : ℝ), Real.rpow_mul (by positivity),
      mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    have e2 : Real.sqrt 3 ^ 4 = 9 := by
      have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [e2]
    congr 2
    rw [Real.rpow_natCast]
    field_simp
    ring
  rw [h2]
  have h3 : (18.61 / 9 : ℝ) ≤ (3 * Real.pi ^ 7 / 1024) ^ (1 / 3 : ℝ) := by
    have e3 : (18.61 / 9 : ℝ) = ((18.61 / 9 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [e3]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have e4 : (3.1415 : ℝ) ^ 7 ≤ Real.pi ^ 7 := by
      gcongr
      exact Real.pi_gt_d4.le
    calc (18.61 / 9 : ℝ) ^ (3 : ℕ) ≤ 3 * 3.1415 ^ 7 / 1024 := by norm_num
      _ ≤ _ := by gcongr
  linarith

end DynamoLaws
