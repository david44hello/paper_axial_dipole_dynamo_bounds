-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.Theorem1b

/-!
# Theorem 1(b): no-slip velocities and the uniform ball
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal NNReal

variable {mu0 eta : ℝ} {Om Omfl Omd : Set E3} {uu BB dB EE JJ : ℝ → E3 → E3}

theorem ball_eq_ellipsoid {RR : ℝ} (hR : 0 < RR) : Metric.ball (0 : E3) RR = ellipsoid ![RR, RR, RR] := by
  ext xx
  rw [mem_ball_zero_iff, ellipsoid, mem_setOf_eq, EuclideanSpace.norm_eq, Real.sqrt_lt' hR]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [← add_div, ← add_div, div_lt_one (by positivity)]

/-- `∫_{B_R} s⁶ = 64π/315 R⁹`. -/
theorem integral_axisDistance_six {RR : ℝ} (hR : 0 < RR) :
    ∫ xx in Metric.ball (0 : E3) RR, axisDistance xx ^ 6 = 64 * Real.pi / 315 * RR ^ 9 := by
  have h1 := integral_spheroid_moments hR hR 3 0
  rw [← ball_eq_ellipsoid hR] at h1
  have h2 : ∀ xx : E3, axisDistance xx ^ 6 = (xx 0 ^ 2 + xx 1 ^ 2) ^ 3 * xx 2 ^ (2 * 0) := by
    intro xx
    rw [mul_zero, pow_zero, mul_one, ← axisDistance_sq]; ring
  simp only [h2]
  rw [h1]
  have g1 : Real.Gamma ((3 : ℕ) + 1 : ℝ) = 6 := by
    rw [Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have g2 : Real.Gamma ((3 : ℕ) + (0 : ℕ) + 5 / 2 : ℝ) = 945 / 32 * Real.Gamma (1 / 2) := by
    have e1 : ((3 : ℕ) + (0 : ℕ) + 5 / 2 : ℝ) = 1 / 2 + 1 + 1 + 1 + 1 + 1 := by norm_num
    rw [e1, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num)]
    ring
  have g3 : Real.Gamma ((0 : ℕ) + 1 / 2 : ℝ) = Real.Gamma (1 / 2) := by norm_num
  have g4 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [g1, g2, g3]
  field_simp
  ring

/-- `‖s‖²_{L⁶(B_R)} = (64π/315)^{1/3} R³`. -/
theorem axisNormSix_ball {RR : ℝ} (hR : 0 < RR) :
    axisNormSix (Metric.ball 0 RR) ^ 2 = (64 * Real.pi / 315) ^ (1 / 3 : ℝ) * RR ^ 3 := by
  have hb : Bornology.IsBounded (Metric.ball (0 : E3) RR) := Metric.isBounded_ball
  have hm : MemLp axisDistance 6 (volume.restrict (Metric.ball (0 : E3) RR)) :=
    memLp_axisDistance hb measurableSet_ball
  have hp := Real.pi_pos
  unfold axisNormSix
  rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have h1 : ∫ xx in Metric.ball (0 : E3) RR, ‖axisDistance xx‖ ^ (6 : ℝ≥0∞).toReal
      = 64 * Real.pi / 315 * RR ^ 9 := by
    rw [← integral_axisDistance_six hR]
    congr 1; ext xx
    rw [Real.norm_of_nonneg (axisDistance_nonneg xx), ENNReal.toReal_ofNat,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h1, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast RR 9, ← Real.rpow_mul hR.le, ← Real.rpow_natCast RR 3]
  norm_num

/-- For a no-slip velocity `u'` on `Ω_d` the constant `C = √2 S₃` is admissible. -/
theorem korn_of_noSlip (hTa : TalentiInequality) (hO : IsOpen Omd) {uv : E3 → E3} {GG : GradField}
    (hns : IsNoSlip Omd (Omd.indicator (nonaxisymmetric uv)) GG)
    (hdiv : ∀ᵐ xx, ∑ ii, GG xx ii ii = 0) :
    eLpNorm (nonaxisymmetric uv) 6 (volume.restrict Omd)
      ≤ ENNReal.ofReal (Real.sqrt 2 * sobolevS3) * eLpNorm (strainNorm GG) 2 (volume.restrict Omd) := by
  have h4 := noSlip_korn_sobolev hTa hns hdiv
  have h5 := noSlip_ae_eq_zero hO hns
  have hOm := hO.measurableSet.nullMeasurableSet (μ := (volume : Measure E3))
  have h6 : eLpNorm (strainNorm GG) 2 (volume.restrict Omd) = eLpNorm (strainNorm GG) 2 volume := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hOm]
    apply eLpNorm_congr_ae
    filter_upwards [h5] with xx hx
    by_cases hx1 : xx ∈ Omd
    · rw [indicator_of_mem hx1]
    · rw [indicator_of_notMem hx1]; simp [strainNorm, (hx hx1).2]
  rw [h6, ← eLpNorm_indicator_eq_eLpNorm_restrict hOm]
  exact h4

/-- **Theorem 1(b), equation (cowling_ball).** For a no-slip ball `Ω_d = Ω = B_R`:
`⟨Φ_ν' Φ^na⟩ ≥ π²ρνη³ / (μ₀ S₃⁴ (64π/315)^{1/3} R⁵) ⟨‖∇ψ‖²⟩`. -/
theorem theorem_1b_ball (hTa : TalentiInequality) (hBk : BackusDecay) {RR : ℝ} (hR : 0 < RR)
    (hS : CowlingDynamo mu0 eta (Metric.ball 0 RR) Omfl (Metric.ball 0 RR) uu BB dB EE JJ) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Metric.ball 0 RR, poloidalFlux (BB tt) xx ^ 2 ≤ CC) {rho nu : ℝ}
    (hrho : 0 < rho) (hnu : 0 < nu) {GG : ℝ → GradField}
    (hns : ∀ᵐ tt, 0 < tt →
      IsNoSlip (Metric.ball 0 RR) ((Metric.ball 0 RR).indicator (nonaxisymmetric (uu tt))) (GG tt))
    (hdiv : ∀ᵐ tt, 0 < tt → ∀ᵐ xx, ∑ ii, GG tt xx ii ii = 0) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LG LR : ℝ≥0∞}
    (hLG : HasTimeAverage Tk (fun tt => ENNReal.ofReal (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)) LG)
    (hLR : HasTimeAverage Tk (fun tt => viscous rho nu (Metric.ball 0 RR) (GG tt)
      * ohmic (Metric.ball 0 RR) (fun _ => (mu0 * eta)⁻¹) (nonaxisymmetric (JJ tt))) LR) :
    ENNReal.ofReal (Real.pi ^ 2 * rho * nu * eta ^ 3
      / (mu0 * sobolevS3 ^ 4 * (64 * Real.pi / 315) ^ (1 / 3 : ℝ) * RR ^ 5)) * LG ≤ LR := by
  have hS3 := sobolevS3_pos
  have hm0 := hS.mu0_pos
  have hp := Real.pi_pos
  have key := theorem_1b_product hTa hS hbd hrho hnu (C1 := Real.sqrt 2 * sobolevS3) (by positivity)
    (GG := GG) (by
      filter_upwards [hns, hdiv] with tt h1 h2 ht
      exact korn_of_noSlip hTa Metric.isOpen_ball (h1 ht) (h2 ht)) hT hLG hLR
  convert key using 3
  unfold productCoefficient
  have hq : (0 : ℝ) < (64 * Real.pi / 315) ^ (1 / 3 : ℝ) := by positivity
  rw [hBk RR hR, axisNormSix_ball hR, mul_pow, Real.sq_sqrt two_pos.le]
  field_simp

end DynamoLaws
