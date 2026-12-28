-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Riesz.Theorem4B

/-!
# Theorem 4: the uniform ball, the Childress case and the total power of a steady dynamo
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {mu0 : ℝ} {Om : Set E3} {sg : E3 → ℝ} {uu BB JJ : ℝ → E3 → E3}

theorem volume_ball_toReal {RR : ℝ} (hR : 0 < RR) :
    (volume (Metric.ball (0 : E3) RR)).toReal = 4 * Real.pi / 3 * RR ^ 3 := by
  rw [EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- `‖c‖_{L^p(B_R)} = c (4π/3 R³)^{1/p}` for a constant `c ≥ 0`. -/
theorem eLpNorm_const_ball {RR cc : ℝ} (hR : 0 < RR) (hc : 0 ≤ cc) {pp : ℝ≥0∞} (hp : pp ≠ 0)
    (hpt : pp ≠ ∞) :
    (eLpNorm (fun _ : E3 => cc) pp (volume.restrict (Metric.ball 0 RR))).toReal
      = cc * (4 * Real.pi / 3 * RR ^ 3) ^ (1 / pp.toReal) := by
  have h1 : (volume.restrict (Metric.ball (0 : E3) RR)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; exact (Metric.measure_ball_pos volume 0 hR).ne'
  rw [eLpNorm_const' cc hp hpt, Measure.restrict_apply_univ, ENNReal.toReal_mul, toReal_eNorm,
    Real.norm_of_nonneg hc, ← ENNReal.toReal_rpow, volume_ball_toReal hR]

/-- **Theorem 4(b), uniform no-slip ball.** For `σ = σ₀` on `B_R` and `η = 1/(μ₀σ₀)`, a sustained dynamo
with an incompressible no-slip velocity obeys `sup_t Φ_ν ≥ 18.61 ρνη²/R`. -/
theorem theorem_4b_ball (hT : TalentiInequality) {RR s0 rho nu : ℝ} (hR : 0 < RR) (hs0 : 0 < s0)
    (hS : DissipativeSolution mu0 (Metric.ball 0 RR) (fun _ => s0) uu BB JJ) (hrho : 0 < rho)
    (hnu : 0 < nu) {GG : ℝ → GradField}
    (hns : ∀ᵐ tt, 0 < tt → IsNoSlip (Metric.ball 0 RR) (uu tt) (GG tt))
    (hdiv : ∀ᵐ tt, 0 < tt → ∀ᵐ xx, ∑ ii, GG tt xx ii ii = 0)
    (hsus : Tendsto (fun TT => ∫ tt in (0 : ℝ)..TT,
      (ohmic (Metric.ball 0 RR) (fun _ => s0) (JJ tt)).toReal) atTop atTop) :
    ENNReal.ofReal (18.61 * (rho * nu * (1 / (mu0 * s0)) ^ 2 / RR))
      ≤ essSup (fun tt => viscous rho nu (Metric.ball 0 RR) (GG tt)) (volume.restrict (Ioi 0)) := by
  have h1 := theorem_4b_noSlip hT hS (smax := s0) (.of_forall fun _ => le_rfl) hrho hnu hns hdiv hsus
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
  have hmu := hS.mu0_pos
  have hS3 := sobolevS3_pos
  have hp := Real.pi_pos
  have h2 := eLpNorm_const_ball hR hs0.le (pp := 3) (by norm_num) (by norm_num)
  have h3 : (4 * Real.pi / 3 * RR ^ 3) ^ (1 / (3 : ℝ)) = (4 * Real.pi / 3) ^ (1 / 3 : ℝ) * RR := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast RR 3, ← Real.rpow_mul hR.le]
    norm_num
  rw [ENNReal.toReal_ofNat, h3] at h2
  have h4 : viscousFloor rho nu mu0 (Real.sqrt 2 * sobolevS3) s0 (Metric.ball 0 RR) (fun _ => s0)
      = 1 / (sobolevS3 ^ 4 * (4 * Real.pi / 3) ^ (1 / 3 : ℝ)) * (rho * nu * (1 / (mu0 * s0)) ^ 2 / RR) := by
    unfold viscousFloor
    have e1 : (Real.sqrt 2 * sobolevS3) ^ 2 = 2 * sobolevS3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt two_pos.le]
    have hq : (0 : ℝ) < (4 * Real.pi / 3) ^ (1 / 3 : ℝ) := by positivity
    rw [h2, e1]
    field_simp
  rw [h4]
  exact mul_le_mul_of_nonneg_right noSlip_ball_constant (by positivity)

/-- **Theorem 4(a), case `s = ∞`, `r = 3` on a uniform ball.** With `Rm = μ₀σ₀ R sup |u|` a sustained dynamo
needs `Rm ≥ (4π/3)^{-1/3}/S₃ > 1.45`. -/
theorem childress_ball_constant :
    1.45 < (4 * Real.pi / 3) ^ (-(1 / 3) : ℝ) * (1 / sobolevS3) := by
  have hp := Real.pi_pos
  rw [one_div_sobolevS3, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
    mul_left_comm, ← Real.mul_rpow (by positivity) (by positivity)]
  have e1 : (4 * Real.pi / 3)⁻¹ * (Real.pi ^ 2 / 4) = 3 * Real.pi / 16 := by field_simp; ring
  rw [e1]
  have h1 : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : (0.838 : ℝ) < (3 * Real.pi / 16) ^ (1 / 3 : ℝ) := by
    have e3 : (0.838 : ℝ) = ((0.838 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [e3]
    apply Real.rpow_lt_rpow (by positivity) _ (by norm_num)
    have := Real.pi_gt_d4
    norm_num at this ⊢
    linarith
  nlinarith

/-- **Theorem 4(b), total power.** A steady dynamo with nonvanishing current `J` that matches the
external multipoles `g` obeys
`P_tot = Φ_Ω + Φ_ν ≥ Φ_min[g; σ, Ω] + Φ_{ν,min}`, `Φ_min` the infimum of the Ohmic dissipation over all
admissible currents. -/
theorem theorem_4b_total_power (hT : TalentiInequality) {uv Bv : E3 → E3} {Jv : L2V Om}
    (hS : DissipativeSolution mu0 Om sg (fun _ => uv) (fun _ => Bv) (fun _ => Jv)) {smax CC rho nu : ℝ}
    (hhi : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, sg xx ≤ smax) (hC : 0 < CC) (hrho : 0 < rho)
    (hnu : 0 < nu) {GG : GradField}
    (hKS : eLpNorm uv 6 (volume.restrict Om)
      ≤ ENNReal.ofReal CC * eLpNorm (strainNorm GG) 2 (volume.restrict Om))
    (hJ0 : ohmic Om sg Jv ≠ 0) {ι : Type*} {aa : ℝ} (SS : MultipoleFamily ι) (gg : ι → ℝ)
    (hadm : Jv ∈ admissible mu0 aa Om SS gg) :
    (⨅ KK ∈ admissible mu0 aa Om SS gg, ohmic Om sg KK)
        + ENNReal.ofReal (viscousFloor rho nu mu0 CC smax Om sg)
      ≤ ohmic Om sg Jv + viscous rho nu Om GG := by
  refine add_le_add (iInf₂_le Jv hadm) ?_
  have hfin : ohmic Om sg Jv ≠ ∞ := by
    by_contra hcon
    have h3 : ∀ᵐ tt : ℝ, ¬ 0 < tt := by
      filter_upwards [hS.current] with ta h4 h5 using (h4 h5).2 hcon
    have h6 : volume (Ioi (0 : ℝ)) = 0 := by
      rw [ae_iff] at h3
      simp only [not_not] at h3
      exact h3
    rw [Real.volume_Ioi] at h6
    exact ENNReal.top_ne_zero h6
  have hsus : Tendsto (fun TT => ∫ tt in (0 : ℝ)..TT, (ohmic Om sg Jv).toReal) atTop atTop := by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact tendsto_id.atTop_mul_const (ENNReal.toReal_pos hJ0 hfin)
  have h1 := theorem_4b hT hS hhi hC hrho hnu (GG := fun _ => GG) (.of_forall fun _ _ => hKS) hsus
  refine h1.trans (le_of_eq ?_)
  have hne : (volume : Measure ℝ).restrict (Ioi 0) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; simp
  exact essSup_const _ hne

end DynamoLaws
