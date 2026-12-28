-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Riesz.TalentiProof
public import DynamoLaws.Riesz.Theorem4C
public import DynamoLaws.Gubbins.RadialLaw
public import DynamoLaws.Gubbins.Law3D
public import DynamoLaws.Gubbins.ZonalLaw
public import DynamoLaws.Gubbins.FieldExists
public import DynamoLaws.Gubbins.OblateRatio
public import DynamoLaws.Gubbins.Theorem2d
public import DynamoLaws.Skin.Sharp
public import DynamoLaws.Skin.Attenuation
public import DynamoLaws.Induction.CowlingConstant
public import DynamoLaws.Induction.CowlingScale
public import DynamoLaws.Induction.DecayPositive
public import DynamoLaws.Induction.DecayBall
public import DynamoLaws.Induction.DipoleFloor
public import DynamoLaws.Induction.DipoleStrict
public import DynamoLaws.Induction.DipoleSharp
public import DynamoLaws.Induction.MultipoleFloor
public import DynamoLaws.Induction.SteadyPower
public import DynamoLaws.Induction.Theorem1c
public import DynamoLaws.Induction.PartitionRatio
public import DynamoLaws.Induction.BackusProof
public import DynamoLaws.Induction.Theorem3b
public import DynamoLaws.Induction.DirichletPositive
public import DynamoLaws.Induction.FreeDecay

/-!
# The theorems of the paper

The statements below are the compared statements of this package. Their definitions stand in
`DynamoLaws/Defs.lean`, and `RegistryChallenge.lean` repeats both in one file. The sharp Sobolev inequality of
Talenti and Aubin is proved in this package and is not an assumption of any theorem here.
-/

@[expose] public section

noncomputable section

namespace DynamoLaws.Paper

open MeasureTheory Set Filter Topology Matrix
open scoped RealInnerProductSpace Gradient ENNReal NNReal

/-! ## Theorem 1 -/

/-- **Theorem 1, poloidal-flux identity.** For almost every `t > 0`,
`½ d/dt ∫_Ω ψ² = -η ∫_{ℝ³} |∇ψ|² + ∫_{Ω_d} s ψ (u'_⊥ × B'_⊥)_φ`. -/
theorem theorem_1_identity {mu0 eta : ℝ} {Om Omfl Omd : Set E3} {uu BB dB EE JJ : ℝ → E3 → E3}
    (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) :
    ∀ᵐ tt, 0 < tt → HasDerivAt (fun ta => (1 / 2) * ∫ xx in Om, poloidalFlux (BB ta) xx ^ 2)
      (-(eta * ∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)
        + ∫ xx in Omd, poloidalFlux (BB tt) xx
          * ⟪cross (nonaxisymmetric (uu tt) xx) (nonaxisymmetric (BB tt) xx), azimuthal xx⟫) tt :=
  DynamoLaws.theorem_1_identity hS

/-- **Theorem 1, positivity of the two eigenvalues**: `Λ_D > 0` for bounded measurable `D` with
nonempty interior, and `λ₁^na(Ω) > 0` for bounded, open, nonempty `Ω`. -/
theorem theorem_1_eigenvalues_pos :
    (∀ DD : Set E3, MeasurableSet DD → Bornology.IsBounded DD → (interior DD).Nonempty →
      0 < cowlingEigenvalue DD) ∧
    ∀ Om : Set E3, IsOpen Om → Bornology.IsBounded Om → Om.Nonempty → 0 < decayEigenvalue Om :=
  ⟨fun _ h1 h2 h3 => cowlingEigenvalue_pos talentiInequality h1 h2 h3,
    fun _ h1 h2 h3 => decayEigenvalue_pos talentiInequality h1 h2 h3⟩

/-- **The solution classes have members.** In a conducting ball at rest there is a freely decaying axisymmetric field
that is a solution in the sense of `CowlingDynamo`, `RadialDynamo` and `DissipativeSolution`, with nonzero poloidal
flux at all times. -/
theorem solution_free_decay {mu0 eta RR : ℝ} (hmu : 0 < mu0) (he : 0 < eta) (hR : 0 < RR) :
    ∃ BB dB EE JJ : ℝ → E3 → E3,
      CowlingDynamo mu0 eta (Metric.ball 0 RR) (Metric.ball 0 RR) (Metric.ball 0 RR) (fun _ _ => 0) BB dB EE JJ ∧
      RadialDynamo mu0 0 0 RR eta (fun _ => eta) (fun _ _ => 0) BB dB EE JJ ∧
      DissipativeSolution mu0 (Metric.ball 0 RR) (fun _ => (mu0 * eta)⁻¹) (fun _ _ => 0) BB JJ ∧
      ∀ tt, 0 < ∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2 :=
  exists_free_decay hmu he hR

/-- **Theorem 1(a), first bound** (velocity in `L^∞`). If `Ω_d` has positive volume and `sup_t ‖ψ‖_{L²(Ω)} < ∞`, then
`η² Λ_{Ω_d} ⟨‖∇ψ‖²⟩ ≤ ⟨‖u'_⊥‖²_{L^∞(Ω_d)} ‖B'_⊥‖²_{L²(Ω_d)}⟩` in `[0, ∞]`. -/
theorem theorem_1_a_linf {mu0 eta : ℝ} {Om Omfl Omd : Set E3} {uu BB dB EE JJ : ℝ → E3 → E3}
    (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) (hvol : 0 < volume Omd) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, poloidalFlux (BB tt) xx ^ 2 ≤ CC) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LG LR : ℝ≥0∞}
    (hLG : IsTimeAverage Tk (fun tt => ENNReal.ofReal (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)) LG)
    (hLR : IsTimeAverage Tk (fun tt =>
      eLpNorm (meridional (nonaxisymmetric (uu tt))) ∞ (volume.restrict Omd) ^ 2
        * ENNReal.ofReal (∫ xx in Omd, ‖meridional (nonaxisymmetric (BB tt)) xx‖ ^ 2)) LR) :
    ENNReal.ofReal (eta ^ 2 * cowlingEigenvalue Omd) * LG ≤ LR :=
  DynamoLaws.theorem_1a_linf hS hbd hT hLG.2 hLR.2

/-- **Theorem 1(a), second bound** (velocity in `L³`). If `Ω_d` has positive volume and `sup_t ‖ψ‖_{L²(Ω)} < ∞`, then
`η² ⟨‖∇ψ‖²⟩ ≤ s_max(Ω_d)² S₃² ⟨‖u'_⊥‖²_{L³(Ω_d)} ‖B'_⊥‖²_{L²(Ω_d)}⟩` in `[0, ∞]`. -/
theorem theorem_1_a_l3 {mu0 eta : ℝ} {Om Omfl Omd : Set E3} {uu BB dB EE JJ : ℝ → E3 → E3}
    (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) (hvol : 0 < volume Omd) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, poloidalFlux (BB tt) xx ^ 2 ≤ CC) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LG LR : ℝ≥0∞}
    (hLG : IsTimeAverage Tk (fun tt => ENNReal.ofReal (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)) LG)
    (hLR : IsTimeAverage Tk (fun tt =>
      eLpNorm (meridional (nonaxisymmetric (uu tt))) 3 (volume.restrict Omd) ^ 2
        * ENNReal.ofReal (∫ xx in Omd, ‖meridional (nonaxisymmetric (BB tt)) xx‖ ^ 2)) LR) :
    ENNReal.ofReal (eta ^ 2) * LG ≤ ENNReal.ofReal (axisRadius Omd ^ 2 * sobolevS3 ^ 2) * LR :=
  DynamoLaws.theorem_1a_l3 talentiInequality hS hbd hT hLG.2 hLR.2

/-- **Theorem 1(a), balls**: `Λ_{B_r} = c_Λ / r⁴` with `c_Λ = Λ_{B_1}`. -/
theorem theorem_1_a_ball {rr : ℝ} (hr : 0 < rr) :
    cowlingEigenvalue (Metric.ball 0 rr) = cowlingEigenvalue (Metric.ball 0 1) / rr ^ 4 :=
  cowlingEigenvalue_ball hr

/-- **Theorem 1(a), enclosure of the constant** `c_Λ = Λ_{B_1}`:
`6.523903979711076 < c_Λ < 6.523903979711078`. -/
theorem theorem_1_a_enclosure :
    6.523903979711076 < cowlingEigenvalue (Metric.ball 0 1) ∧
      cowlingEigenvalue (Metric.ball 0 1) < 6.523903979711078 :=
  cowling_constant_enclosure

private lemma zonalPoly_one_eq : zonalPoly 1 = MvPolynomial.X 2 := by
  simp [zonalPoly]

/-- **Theorem 1(a), free decay in a ball**: `λ₁^na(B_R) = π²/R²`. -/
theorem theorem_1_a_decay_ball {RR : ℝ} (hR : 0 < RR) :
    decayEigenvalue (Metric.ball 0 RR) = Real.pi ^ 2 / RR ^ 2 :=
  backusDecay RR hR

/-- **Theorem 1(a), dipole floor.** If a continuous field is `O(r⁻³)`, its integrable current lies in the closed ball of
radius `R` and the external zonal
dipole coefficient at radius `a` is `g`, then `∫_{ℝ³} |∇ψ|²` is finite and at least `(16π/9) a⁶ g²/R`,
whatever the higher multipoles are. -/
theorem theorem_1_a_dipole_floor {mu0 aa RR gg : ℝ} (ha : 0 < aa) (hR : 0 < RR) {Om : Set E3}
    (hO : MeasurableSet Om) (hsub : Om ⊆ Metric.closedBall 0 RR) {JJ BB : E3 → E3}
    (hJ : IntegrableOn JJ Om) (hB : Continuous BB)
    (hdec : ∃ CC R0 : ℝ, 0 < R0 ∧ ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3)
    (hF : IsFieldOf mu0 Om JJ BB) (hg : HasGaussCoefficient Om BB aa 1 (zonalPoly 1) gg) :
    Integrable (fun xx => ‖∇ (poloidalFlux BB) xx‖ ^ 2) ∧
      16 * Real.pi / 9 * (aa ^ 6 * gg ^ 2 / RR) ≤ ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2 := by
  have hi := (integral_gradient_poloidalFlux_sq hB hdec hF hO (Metric.isBounded_closedBall.subset hsub) hJ).1
  exact ⟨hi, dipole_floor ha hR hO hsub hJ hB hF (zonalPoly_one_eq ▸ hg) hi⟩

/-- **Theorem 1(a), field asymmetry in a ball.** Let the conductor be the ball of radius `R`, let `U` be the essential
supremum in time and space of `|u'_⊥|`, and let `B_d(t)` be the external zonal dipole coefficient at radius `R`, that
is the axial dipole field at the equator of the sphere `r = R`. If `sup_t ‖ψ‖_{L²} < ∞` and `U < ∞`, then
`(4/3) c_Λ (η/R)² ⟨B_d²⟩ ≤ U² ⟨mean over B_R of |B'_⊥|²⟩`. For `U = 0` this says `⟨B_d²⟩ = 0`. -/
theorem theorem_1_a_asymmetry {mu0 eta RR : ℝ} (hR : 0 < RR) {Omfl : Set E3} {uu BB dB EE JJ : ℝ → E3 → E3}
    (hS : CowlingDynamo mu0 eta (Metric.ball 0 RR) Omfl (Metric.ball 0 RR) uu BB dB EE JJ) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Metric.ball 0 RR, poloidalFlux (BB tt) xx ^ 2 ≤ CC) {Bd : ℝ → ℝ}
    (hd : ∀ᵐ tt, 0 < tt → HasGaussCoefficient (Metric.ball 0 RR) (BB tt) RR 1 (zonalPoly 1) (Bd tt))
    (hU : essSup (fun tt => eLpNorm (meridional (nonaxisymmetric (uu tt))) ∞ (volume.restrict (Metric.ball 0 RR)))
      (volume.restrict (Ioi 0)) ≠ ∞) {Tk : ℕ → ℝ} (hT : Tendsto Tk atTop atTop) {LD LB : ℝ≥0∞}
    (hLD : IsTimeAverage Tk (fun tt => ENNReal.ofReal (Bd tt ^ 2)) LD)
    (hLB : IsTimeAverage Tk (fun tt =>
      ENNReal.ofReal (⨍ xx in Metric.ball 0 RR, ‖meridional (nonaxisymmetric (BB tt)) xx‖ ^ 2)) LB) :
    ENNReal.ofReal (4 / 3 * cowlingEigenvalue (Metric.ball 0 1) * (eta / RR) ^ 2) * LD
      ≤ essSup (fun tt => eLpNorm (meridional (nonaxisymmetric (uu tt))) ∞ (volume.restrict (Metric.ball 0 RR)))
          (volume.restrict (Ioi 0)) ^ 2 * LB := by
  set UU := essSup (fun tt => eLpNorm (meridional (nonaxisymmetric (uu tt))) ∞ (volume.restrict (Metric.ball 0 RR)))
    (volume.restrict (Ioi 0)) with hUU
  set GF : ℝ → ℝ≥0∞ := fun tt => ENNReal.ofReal (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2) with hGF
  set PF : ℝ → ℝ≥0∞ := fun tt => eLpNorm (meridional (nonaxisymmetric (uu tt))) ∞ (volume.restrict (Metric.ball 0 RR)) ^ 2
    * ENNReal.ofReal (∫ xx in Metric.ball 0 RR, ‖meridional (nonaxisymmetric (BB tt)) xx‖ ^ 2) with hPF
  have hVol : volume.real (Metric.ball (0 : E3) RR) = 4 * Real.pi / 3 * RR ^ 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hVp : (0 : ℝ) < 4 * Real.pi / 3 * RR ^ 3 := by positivity
  -- averages along subsequences
  obtain ⟨LG, f1, hf1, hG1⟩ := CompactSpace.tendsto_subseq
    (fun kk => (ENNReal.ofReal (Tk kk))⁻¹ * ∫⁻ tt in Ioc 0 (Tk kk), GF tt)
  obtain ⟨LP, f2, hf2, hP2⟩ := CompactSpace.tendsto_subseq
    (fun kk => (ENNReal.ofReal (Tk (f1 kk)))⁻¹ * ∫⁻ tt in Ioc 0 (Tk (f1 kk)), PF tt)
  have hs1 := hf1.tendsto_atTop
  have hs2 := hf2.tendsto_atTop
  have hsT : Tendsto (fun kk => Tk (f1 (f2 kk))) atTop atTop := hT.comp (hs1.comp hs2)
  have hAG : HasTimeAverage (fun kk => Tk (f1 (f2 kk))) GF LG := hG1.comp hs2
  have hAP : HasTimeAverage (fun kk => Tk (f1 (f2 kk))) PF LP := hP2
  have hAD : Tendsto _ atTop (𝓝 LD) := (show Tendsto _ atTop (𝓝 LD) from hLD.2).comp (hs1.comp hs2)
  have hAB : Tendsto _ atTop (𝓝 LB) := (show Tendsto _ atTop (𝓝 LB) from hLB.2).comp (hs1.comp hs2)
  have h1 := DynamoLaws.theorem_1a_linf hS hbd hsT hAG hAP
  rw [cowlingEigenvalue_ball hR] at h1
  -- the dipole floor at almost every time
  have h2 : ENNReal.ofReal (16 * Real.pi / 9 * RR ^ 5) * LD ≤ LG := by
    refine le_of_tendsto_of_tendsto' (ENNReal.Tendsto.const_mul hAD (.inr ENNReal.ofReal_ne_top)) hAG fun kk => ?_
    simp only [Function.comp_apply]
    rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right (lintegral_mono_ae ?_) _
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hS.at_time, hd] with tt a1 a2 ht
    have b1 := a1 ht.1
    have hJi : IntegrableOn (JJ tt) (Metric.ball 0 RR) := by
      have hfin : IsFiniteMeasure ((volume : Measure E3).restrict (Metric.ball 0 RR)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact b1.current.integrable one_le_two
    have b2 := (theorem_1_a_dipole_floor hR hR Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall hJi
      b1.field_cont b1.field_decay b1.field (a2 ht.1)).2
    rw [hGF, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) b2)
    field_simp
  -- the supremum of the velocity
  have h3 : LP ≤ ENNReal.ofReal (4 * Real.pi / 3 * RR ^ 3) * (UU ^ 2 * LB) := by
    rw [mul_left_comm]
    refine le_of_tendsto_of_tendsto' hAP (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hAB
      (.inr ENNReal.ofReal_ne_top)) (.inr (ENNReal.pow_ne_top hU))) fun kk => ?_
    simp only [Function.comp_apply]
    rw [mul_left_comm (ENNReal.ofReal _), mul_left_comm (UU ^ 2),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hU)]
    refine mul_le_mul_right (lintegral_mono_ae ?_) _
    have hsup : ∀ᵐ tt ∂(volume : Measure ℝ).restrict (Ioi 0),
        eLpNorm (meridional (nonaxisymmetric (uu tt))) ∞ (volume.restrict (Metric.ball 0 RR)) ≤ UU := ae_le_essSup
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun tt ht => ht.1) hsup] with tt a1
    rw [← ENNReal.ofReal_mul hVp.le, setAverage_eq, smul_eq_mul, hVol, ← mul_assoc, mul_inv_cancel₀ hVp.ne', one_mul]
    exact mul_le_mul_left (pow_le_pow_left a1 2) _
  -- together
  have he := hS.eta_pos
  have hc := (theorem_1_eigenvalues_pos.1 (Metric.ball 0 1) Metric.isOpen_ball.measurableSet Metric.isBounded_ball
    (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.nonempty_ball.2 one_pos))
  have h4 : ENNReal.ofReal (4 * Real.pi / 3 * RR ^ 3)
      * (ENNReal.ofReal (4 / 3 * cowlingEigenvalue (Metric.ball 0 1) * (eta / RR) ^ 2) * LD)
      ≤ ENNReal.ofReal (4 * Real.pi / 3 * RR ^ 3) * (UU ^ 2 * LB) := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_right h2 _).trans (h1.trans h3))
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hVp.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
    ring
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hVp).ne' ENNReal.ofReal_ne_top).1 h4

/-- **Theorem 1(a), known zonal spectrum, mode by mode.** For a continuous `O(r⁻³)` field whose integrable current lies
in the closed ball of radius `R`: if the external zonal coefficients of the degrees
`1, …, K + 1` are `g_1, …, g_{K+1}`, then `∫_{ℝ³} |∇ψ|²` is at least the sum of the energies of its
Legendre modes `0, …, K`. There is no condition on the higher multipoles. -/
theorem theorem_1_a_mode_floor {mu0 aa RR : ℝ} (ha : 0 < aa) (hR : 0 < RR) {Om : Set E3}
    (hO : MeasurableSet Om) (hsub : Om ⊆ Metric.closedBall 0 RR) {JJ BB : E3 → E3}
    (hJ : IntegrableOn JJ Om) (hB : Continuous BB)
    (hdec : ∃ CC R0 : ℝ, 0 < R0 ∧ ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3)
    (hF : IsFieldOf mu0 Om JJ BB) {gg : ℕ → ℝ} {KK : ℕ}
    (hg : ∀ ll, 1 ≤ ll → ll ≤ KK + 1 → HasGaussCoefficient Om BB aa ll (zonalPoly ll) (gg ll)) :
    ∑ kk ∈ Finset.range (KK + 1), modeEnergy aa RR gg kk ≤ ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2 :=
  multipole_floor ha hR hO hsub hJ hB hF hg
    (integral_gradient_poloidalFlux_sq hB hdec hF hO (Metric.isBounded_closedBall.subset hsub) hJ).1

/-- **Theorem 1(a), finite zonal spectrum**: `∫_{ℝ³} |∇ψ|² ≥ gᵀ Q_tot(a, R) g` with the closed-form
entries `zonalForm`, for a continuous `O(r⁻³)` field whose integrable current lies in the closed ball of radius
`R`, with the zonal coefficients `g_1, …, g_N` and vanishing zonal
coefficients of the degrees `N + 1` and `N + 2`. -/
theorem theorem_1_a_multipole_floor {mu0 aa RR : ℝ} (ha : 0 < aa) (hR : 0 < RR) {Om : Set E3}
    (hO : MeasurableSet Om) (hsub : Om ⊆ Metric.closedBall 0 RR) {JJ BB : E3 → E3}
    (hJ : IntegrableOn JJ Om) (hB : Continuous BB)
    (hdec : ∃ CC R0 : ℝ, 0 < R0 ∧ ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3)
    (hF : IsFieldOf mu0 Om JJ BB) {gg : ℕ → ℝ} {NN : ℕ}
    (hg : ∀ ll, 1 ≤ ll → ll ≤ NN + 2 → HasGaussCoefficient Om BB aa ll (zonalPoly ll) (gg ll))
    (hN : ∀ ll, NN < ll → gg ll = 0) :
    ∑ l1 ∈ Finset.Icc 1 NN, ∑ l2 ∈ Finset.Icc 1 NN, gg l1 * zonalForm aa RR l1 l2 * gg l2
      ≤ ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2 := by
  rw [← sum_modeEnergy ha hR hN]
  exact theorem_1_a_mode_floor ha hR hO hsub hJ hB hdec hF (KK := NN + 1) hg

/-- **Theorem 1(a), pure dipole.** For a continuous `O(r⁻³)` field whose integrable current lies in the closed ball of
radius `R`: if the external zonal coefficients of degrees 2 and 3 vanish, then
`∫_{ℝ³} |∇ψ|² ≥ (224π/45) a⁶ g²/R`, with strict inequality for `g ≠ 0`. -/
theorem theorem_1_a_pure_dipole {mu0 aa RR gg : ℝ} (ha : 0 < aa) (hR : 0 < RR) {Om : Set E3}
    (hO : MeasurableSet Om) (hsub : Om ⊆ Metric.closedBall 0 RR) {JJ BB : E3 → E3}
    (hJ : IntegrableOn JJ Om) (hB : Continuous BB)
    (hdec : ∃ CC R0 : ℝ, 0 < R0 ∧ ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3)
    (hF : IsFieldOf mu0 Om JJ BB)
    (h1 : HasGaussCoefficient Om BB aa 1 (zonalPoly 1) gg)
    (h2 : HasGaussCoefficient Om BB aa 2 (zonalPoly 2) 0)
    (h3 : HasGaussCoefficient Om BB aa 3 (zonalPoly 3) 0) :
    224 * Real.pi / 45 * (aa ^ 6 * gg ^ 2 / RR) ≤ ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2 ∧
      (gg ≠ 0 → 224 * Real.pi / 45 * (aa ^ 6 * gg ^ 2 / RR) < ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2) := by
  have hi := (integral_gradient_poloidalFlux_sq hB hdec hF hO (Metric.isBounded_closedBall.subset hsub) hJ).1
  exact ⟨pure_dipole_floor ha hR hO hsub hJ hB hF h1 h2 h3 hi,
    fun hg => pure_dipole_floor_strict ha hR hg hO hsub hJ hB hF h1 h2 h3 hi⟩

/-- **Theorem 1(a), sharpness of the pure dipole floor.** The constant `224π/45` is the best possible for the ball:
for every `ε > 0` there is a continuous field of a current in the ball of radius `R`, with a pure zonal dipole of
coefficient `g` as its external zonal field, and `∫_{ℝ³} |∇ψ|² < (224π/45) a⁶ g²/R + ε`. -/
theorem theorem_1_a_dipole_sharp {mu0 aa RR gg ep : ℝ} (hmu : 0 < mu0) (ha : 0 < aa) (hR : 0 < RR) (hep : 0 < ep) :
    ∃ JJ BB : E3 → E3, MemLp JJ 2 (volume.restrict (Metric.ball 0 RR)) ∧ Continuous BB ∧
      (∃ CC R0 : ℝ, 0 < R0 ∧ ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3) ∧
      IsFieldOf mu0 (Metric.ball 0 RR) JJ BB ∧
      HasGaussCoefficient (Metric.ball 0 RR) BB aa 1 (zonalPoly 1) gg ∧
      (∀ ll, 2 ≤ ll → HasGaussCoefficient (Metric.ball 0 RR) BB aa ll (zonalPoly ll) 0) ∧
      ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2 < 224 * Real.pi / 45 * (aa ^ 6 * gg ^ 2 / RR) + ep :=
  exists_dipole_sharp hmu ha hR hep

/-- **Theorem 1(b), product law with the magnetic energy.** For `Ω_d` of positive volume, with a Korn–Sobolev constant `C` of the
non-axisymmetric velocity, `‖u'‖_{L⁶(Ω_d)} ≤ C ‖S(u')‖_{L²(Ω_d)}`, and `sup_t ‖ψ‖_{L²(Ω)} < ∞`:
`η² ⟨‖∇ψ‖²⟩ ≤ (μ₀ S₃² C² ‖s‖²_{L⁶(Ω_d)}/(ρν)) ⟨Φ_ν' E^na_{⊥,Ω_d}⟩` in `[0, ∞]`. -/
theorem theorem_1_b_energy {mu0 eta : ℝ} {Om Omfl Omd : Set E3} {uu BB dB EE JJ : ℝ → E3 → E3}
    (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) (hvol : 0 < volume Omd) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, poloidalFlux (BB tt) xx ^ 2 ≤ CC) {rho nu C1 : ℝ}
    (hrho : 0 < rho) (hnu : 0 < nu) (hC1 : 0 < C1) {GG : ℝ → GradField}
    (hGr : ∀ᵐ tt, 0 < tt → IsVelocityGradient Omd (nonaxisymmetric (uu tt)) (GG tt))
    (hKS : ∀ᵐ tt, 0 < tt → eLpNorm (nonaxisymmetric (uu tt)) 6 (volume.restrict Omd)
      ≤ ENNReal.ofReal C1 * eLpNorm (strainNorm (GG tt)) 2 (volume.restrict Omd)) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LG LR : ℝ≥0∞}
    (hLG : IsTimeAverage Tk (fun tt => ENNReal.ofReal (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)) LG)
    (hLR : IsTimeAverage Tk (fun tt => viscous rho nu Omd (GG tt)
      * ENNReal.ofReal (magneticEnergyOn mu0 Omd (meridional (nonaxisymmetric (BB tt))))) LR) :
    ENNReal.ofReal (eta ^ 2) * LG ≤ ENNReal.ofReal (productConstant mu0 rho nu C1 Omd) * LR :=
  DynamoLaws.theorem_1b_energy talentiInequality hS hbd hrho hnu hC1.le hKS hT hLG.2 hLR.2

/-- **Theorem 1(b), uniform viscous bound.** If moreover `0 ≤ M` and `Φ_ν'(t) ≤ M` for almost every `t`, then
`η² ⟨‖∇ψ‖²⟩ ≤ (μ₀ S₃² C² ‖s‖²_{L⁶(Ω_d)}/(ρν)) M ⟨E^na_{⊥,Ω_d}⟩`. For `M = 0` the right side is `0`
(also when the average is infinite) and `⟨‖∇ψ‖²⟩ = 0`. -/
theorem theorem_1_b_bounded {mu0 eta : ℝ} {Om Omfl Omd : Set E3} {uu BB dB EE JJ : ℝ → E3 → E3}
    (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) (hvol : 0 < volume Omd) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, poloidalFlux (BB tt) xx ^ 2 ≤ CC) {rho nu C1 MM : ℝ}
    (hrho : 0 < rho) (hnu : 0 < nu) (hC1 : 0 < C1) {GG : ℝ → GradField}
    (hGr : ∀ᵐ tt, 0 < tt → IsVelocityGradient Omd (nonaxisymmetric (uu tt)) (GG tt))
    (hKS : ∀ᵐ tt, 0 < tt → eLpNorm (nonaxisymmetric (uu tt)) 6 (volume.restrict Omd)
      ≤ ENNReal.ofReal C1 * eLpNorm (strainNorm (GG tt)) 2 (volume.restrict Omd))
    (hM0 : 0 ≤ MM) (hM : ∀ᵐ tt, 0 < tt → viscous rho nu Omd (GG tt) ≤ ENNReal.ofReal MM) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LG LE : ℝ≥0∞}
    (hLG : IsTimeAverage Tk (fun tt => ENNReal.ofReal (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)) LG)
    (hLE : IsTimeAverage Tk (fun tt =>
      ENNReal.ofReal (magneticEnergyOn mu0 Omd (meridional (nonaxisymmetric (BB tt))))) LE) :
    ENNReal.ofReal (eta ^ 2) * LG
      ≤ ENNReal.ofReal (productConstant mu0 rho nu C1 Omd) * (ENNReal.ofReal MM * LE) :=
  DynamoLaws.theorem_1b_bounded talentiInequality hS hbd hrho hnu hC1.le hKS hM hT hLG.2 hLE.2

/-- **Theorem 1(b), product law with the Ohmic dissipation** `Φ^na = ∫_Ω |J'|²/σ`, `σ = 1/(μ₀η)`, with the Korn–Sobolev
constant `C` and bounded flux storage as before:
`(2ρνη³ λ₁^na(Ω) / (μ₀ S₃² C² ‖s‖²_{L⁶(Ω_d)})) ⟨‖∇ψ‖²⟩ ≤ ⟨Φ_ν' Φ^na⟩` in `[0, ∞]`. -/
theorem theorem_1_b_product {mu0 eta : ℝ} {Om Omfl Omd : Set E3} {uu BB dB EE JJ : ℝ → E3 → E3}
    (hS : CowlingDynamo mu0 eta Om Omfl Omd uu BB dB EE JJ) (hvol : 0 < volume Omd) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, poloidalFlux (BB tt) xx ^ 2 ≤ CC) {rho nu C1 : ℝ}
    (hrho : 0 < rho) (hnu : 0 < nu) (hC1 : 0 < C1) {GG : ℝ → GradField}
    (hGr : ∀ᵐ tt, 0 < tt → IsVelocityGradient Omd (nonaxisymmetric (uu tt)) (GG tt))
    (hKS : ∀ᵐ tt, 0 < tt → eLpNorm (nonaxisymmetric (uu tt)) 6 (volume.restrict Omd)
      ≤ ENNReal.ofReal C1 * eLpNorm (strainNorm (GG tt)) 2 (volume.restrict Omd)) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LG LR : ℝ≥0∞}
    (hLG : IsTimeAverage Tk (fun tt => ENNReal.ofReal (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)) LG)
    (hLR : IsTimeAverage Tk (fun tt => viscous rho nu Omd (GG tt)
      * ohmic Om (fun _ => (mu0 * eta)⁻¹) (nonaxisymmetric (JJ tt))) LR) :
    ENNReal.ofReal (productCoefficient mu0 eta rho nu C1 Om Omd) * LG ≤ LR :=
  DynamoLaws.theorem_1b_product talentiInequality hS hbd hrho hnu hC1.le hKS hT hLG.2 hLR.2

/-- **Theorem 1(b), no-slip constant.** For an incompressible non-axisymmetric velocity in
`H¹₀(Ω_d; ℝ³)` the constant `C = √2 S₃` is admissible. -/
theorem theorem_1_b_noSlip_constant {Omd : Set E3} (hO : IsOpen Omd)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Omd ↔ xx ∈ Omd) {uv : E3 → E3} (huv : MemLp uv 2 (volume.restrict Omd))
    {GG : GradField}
    (hns : IsNoSlip Omd (Omd.indicator (nonaxisymmetric uv)) GG)
    (hdiv : ∀ᵐ xx, ∑ ii, GG xx ii ii = 0) :
    eLpNorm (nonaxisymmetric uv) 6 (volume.restrict Omd)
      ≤ ENNReal.ofReal (Real.sqrt 2 * sobolevS3) * eLpNorm (strainNorm GG) 2 (volume.restrict Omd) :=
  korn_of_noSlip talentiInequality hO hns hdiv

/-- **Theorem 1(b), no-slip ball** `Ω_d = Ω = B_R`, for divergence-free `u'` in `H¹₀` and bounded flux storage:
`⟨Φ_ν' Φ^na⟩ ≥ π²ρνη³ / (μ₀ S₃⁴ (64π/315)^{1/3} R⁵) ⟨‖∇ψ‖²⟩`. -/
theorem theorem_1_b_ball {mu0 eta RR : ℝ} (hR : 0 < RR) {Omfl : Set E3}
    {uu BB dB EE JJ : ℝ → E3 → E3}
    (hS : CowlingDynamo mu0 eta (Metric.ball 0 RR) Omfl (Metric.ball 0 RR) uu BB dB EE JJ) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Metric.ball 0 RR, poloidalFlux (BB tt) xx ^ 2 ≤ CC) {rho nu : ℝ}
    (hrho : 0 < rho) (hnu : 0 < nu) {GG : ℝ → GradField}
    (hns : ∀ᵐ tt, 0 < tt →
      IsNoSlip (Metric.ball 0 RR) ((Metric.ball 0 RR).indicator (nonaxisymmetric (uu tt))) (GG tt))
    (hdiv : ∀ᵐ tt, 0 < tt → ∀ᵐ xx, ∑ ii, GG tt xx ii ii = 0) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LG LR : ℝ≥0∞}
    (hLG : IsTimeAverage Tk (fun tt => ENNReal.ofReal (∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2)) LG)
    (hLR : IsTimeAverage Tk (fun tt => viscous rho nu (Metric.ball 0 RR) (GG tt)
      * ohmic (Metric.ball 0 RR) (fun _ => (mu0 * eta)⁻¹) (nonaxisymmetric (JJ tt))) LR) :
    ENNReal.ofReal (Real.pi ^ 2 * rho * nu * eta ^ 3
      / (mu0 * sobolevS3 ^ 4 * (64 * Real.pi / 315) ^ (1 / 3 : ℝ) * RR ^ 5)) * LG ≤ LR :=
  DynamoLaws.theorem_1b_ball talentiInequality backusDecay hR hS hbd hrho hnu hns hdiv hT hLG.2 hLR.2

/-- **Theorem 1(b), total power of a steady dynamo.** Let `u ∈ H¹(Ω_fl)` and let `C` satisfy the Korn–Sobolev inequality
for `u'`. A steady dynamo whose current matches the zonal multipoles `g` obeys `Φ_Ω + Φ_ν ≥ Φ_min[g; (μ₀η)⁻¹, Ω] + 2 √K₁ ‖∇ψ‖_{L²}`, where `K₁` is the coefficient
`2ρνη³ λ₁^na(Ω) / (μ₀ S₃² C² ‖s‖²_{L⁶(Ω_d)})` and `Φ_min` the infimum of the Ohmic dissipation over all
currents matching `g`. -/
theorem theorem_1_b_steady_power {ι : Type*} {mu0 eta aa rho nu C1 : ℝ}
    (hm0 : 0 < mu0) (he : 0 < eta) (hrho : 0 < rho) (hnu : 0 < nu) (hC1 : 0 < C1) {Om Omfl Omd : Set E3}
    (hO : IsOpen Om) (hb : Bornology.IsBounded Om) (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om)
    (hfl : Omfl ⊆ Om) (hdf : Omd ⊆ Omfl) (hflm : MeasurableSet Omfl) (hdm : MeasurableSet Omd) (hvol : 0 < volume Omd)
    (hflax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Omfl ↔ xx ∈ Omfl)
    (hdax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Omd ↔ xx ∈ Omd) {uu BB EE : E3 → E3} {JJ : L2V Om}
    (hS : InductionAt mu0 Om Omfl (fun _ => eta) uu BB 0 EE JJ)
    (hsupp : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, xx ∉ Omd → nonaxisymmetric uu xx = 0)
    {GG : GradField} (hG : IsVelocityGradient Omfl uu GG)
    (hKS : eLpNorm (nonaxisymmetric uu) 6 (volume.restrict Omd)
      ≤ ENNReal.ofReal C1 * eLpNorm (strainNorm (nonaxisymmetricTensor GG)) 2 (volume.restrict Omd))
    (SS : MultipoleFamily ι)
    (hz : ∀ al, ∀ tt : ℝ, ∀ xx, realPoly (SS.poly al) (rotZ tt xx) = realPoly (SS.poly al) xx)
    (gg : ι → ℝ) (hJ : JJ ∈ admissible mu0 aa Om SS gg) :
    (⨅ KK ∈ admissible mu0 aa Om SS gg, ohmic Om (fun _ => (mu0 * eta)⁻¹) KK)
        + ENNReal.ofReal (2 * Real.sqrt (productCoefficient mu0 eta rho nu C1 Om Omd)
          * Real.sqrt (∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2))
      ≤ ohmic Om (fun _ => (mu0 * eta)⁻¹) JJ + viscous rho nu Omfl GG :=
  DynamoLaws.theorem_1b_steady_power talentiInequality hm0 he hrho hnu hC1.le hO hb hax hfl hdf hflm hdm
    hflax hdax hS hsupp hG.1 hKS SS hz gg hJ

/-! ## Theorem 2 -/

/-- **Theorem 2, the constraint.** For a bounded open conductor the admissible currents are exactly the currents
`J ∈ H₀(div 0; Ω)` whose magnetic field has the prescribed external Gauss coefficients `g_α`: the moments
`∫_Ω J·w_α = κ_α g_α` in `admissible` say the same as `B = -∇Ψ` outside with the coefficients `g_α`. -/
theorem theorem_2_admissible {ι : Type*} {mu0 aa : ℝ} (hmu : 0 < mu0) (ha : 0 < aa) {Om : Set E3} (hO : IsOpen Om)
    (hb : Bornology.IsBounded Om) (SS : MultipoleFamily ι) (gg : ι → ℝ) (JJ : L2V Om) :
    JJ ∈ admissible mu0 aa Om SS gg ↔ JJ ∈ solenoidal Om ∧ ∃ BB : E3 → E3, MemLp BB 2 volume ∧
      IsFieldOf mu0 Om JJ BB ∧ ∀ al, HasGaussCoefficient Om BB aa (SS.deg al) (SS.poly al) (gg al) := by
  have hfin : IsFiniteMeasure ((volume : Measure E3).restrict Om) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hJi : IntegrableOn JJ Om := (Lp.memLp JJ).integrable one_le_two
  refine ⟨fun hJ => ⟨hJ.1, ?_⟩, fun hJ => ⟨hJ.1, fun al => ?_⟩⟩
  · obtain ⟨BB, h1, h2, h3⟩ := exists_field_of_solenoidal hmu ha hO hb hJ.1
    refine ⟨BB, h1, h2, fun al => ?_⟩
    have h4 := h3 (SS.deg al) (SS.deg_pos al) (SS.poly al) (SS.homogeneous al) (SS.harmonic al)
    have hk : kappa mu0 aa (SS.deg al) ≠ 0 := by unfold kappa; positivity
    rwa [hJ.2 al, mul_div_cancel_left₀ _ hk] at h4
  · obtain ⟨BB, _, h2, h3⟩ := hJ.2
    exact multipole_constraint hmu ha hO hJi h2 (SS.deg_pos al) (SS.homogeneous al) (SS.harmonic al) (h3 al)

/-- **Theorem 2(a).** For a radial conductivity `σ ≥ 0` in `L²` of the shell with positive moments
`∫ σ r^{2ℓ+2} dr`, the minimal Ohmic dissipation is given by the closed-form quadrature, and it is
attained by exactly one current, `σ(r) ∑ λ_α w_α`. -/
theorem theorem_2_a {ι : Type*} [Fintype ι] {mu0 aa ri ro : ℝ} (hmu : 0 < mu0) (ha : 0 < aa)
    (SS : MultipoleFamily ι) (hi : 0 ≤ ri) (hio : ri < ro) {sg : ℝ → ℝ} (hsm : Measurable sg)
    (hs0 : ∀ rr, 0 ≤ sg rr)
    (hL : MemLp (fun xx : E3 => sg ‖xx‖) 2 (volume.restrict (shell ri ro)))
    (hmom : ∀ al, 0 < ∫ rr in ri..ro, sg rr * rr ^ (2 * SS.deg al + 2)) (gg : ι → ℝ) :
    IsLeast ((fun JJ : L2V (shell ri ro) => ohmic (shell ri ro) (fun xx => sg ‖xx‖) JJ) ''
        admissible mu0 aa (shell ri ro) SS gg)
      (ENNReal.ofReal (4 * Real.pi / mu0 ^ 2 * ∑ al, ((SS.deg al : ℝ) + 1) * (2 * SS.deg al + 1)
        / SS.deg al * (aa ^ (2 * SS.deg al + 4)
          / ∫ rr in ri..ro, sg rr * rr ^ (2 * SS.deg al + 2)) * gg al ^ 2)) ∧
    ∃ lam : ι → ℝ, ∃ J0 ∈ admissible mu0 aa (shell ri ro) SS gg,
      (J0 =ᵐ[volume.restrict (shell ri ro)]
        fun xx => sg ‖xx‖ • ∑ al, lam al • toroidal (SS.poly al) xx) ∧
      ∀ JJ ∈ admissible mu0 aa (shell ri ro) SS gg,
        ohmic (shell ri ro) (fun xx => sg ‖xx‖) JJ ≤ ohmic (shell ri ro) (fun xx => sg ‖xx‖) J0 →
          JJ = J0 :=
  DynamoLaws.theorem_2a hmu ha SS hi hio hsm hs0 hL hmom gg

/-- **Theorem 2(b).** Let `Ω` be bounded, open and nonempty and `0 < σmin ≤ σ ≤ σmax` on `Ω`. The
Neumann gradients `∇φ_α` exist uniquely, `M_proj` and `M` are positive definite with
`M_proj ≤ M`, and for all prescribed coefficients `g` the minimal dissipation is
`gᵀ M_proj⁻¹ g`. It is attained by exactly one current, it is the largest value of the dual
problem, and it is at least `gᵀ M⁻¹ g`. -/
theorem theorem_2_b {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {mu0 aa : ℝ}
    (hmu : 0 < mu0) (ha : 0 < aa) (SS : MultipoleFamily ι) {Om : Set E3} (hO : IsOpen Om)
    (hne : Om.Nonempty) (hb : Bornology.IsBounded Om) {sg : E3 → ℝ} (hsm : Measurable sg)
    (hs0 : ∀ xx, 0 ≤ sg xx) {smin smax : ℝ}
    (hmin : 0 < smin) (hlo : ∀ xx ∈ Om, smin ≤ sg xx) (hhi : ∀ xx ∈ Om, sg xx ≤ smax) :
    (∀ al, ∃! GG : L2V Om, IsNeumannGradient Om sg (toroidal (SS.poly al)) GG) ∧
    ∀ GG : ι → L2V Om, (∀ al, IsNeumannGradient Om sg (toroidal (SS.poly al)) (GG al)) →
      (gramProj mu0 aa Om sg SS GG).PosDef ∧ (gramMatrix mu0 aa Om sg SS).PosDef ∧
      (gramMatrix mu0 aa Om sg SS - gramProj mu0 aa Om sg SS GG).PosSemidef ∧
      ∀ gg : ι → ℝ,
        IsLeast ((fun JJ : L2V Om => ohmic Om sg JJ) '' admissible mu0 aa Om SS gg)
          (ENNReal.ofReal (gg ⬝ᵥ ((gramProj mu0 aa Om sg SS GG)⁻¹ *ᵥ gg))) ∧
        (∃! JJ : L2V Om, JJ ∈ admissible mu0 aa Om SS gg ∧
          ohmic Om sg JJ = ENNReal.ofReal (gg ⬝ᵥ ((gramProj mu0 aa Om sg SS GG)⁻¹ *ᵥ gg))) ∧
        IsGreatest (dualValues mu0 aa Om sg SS gg)
          (gg ⬝ᵥ ((gramProj mu0 aa Om sg SS GG)⁻¹ *ᵥ gg)) ∧
        gg ⬝ᵥ ((gramMatrix mu0 aa Om sg SS)⁻¹ *ᵥ gg)
          ≤ gg ⬝ᵥ ((gramProj mu0 aa Om sg SS GG)⁻¹ *ᵥ gg) :=
  DynamoLaws.theorem_2b hmu ha SS hO hne hb hsm hs0 hmin hlo hhi

/-- **Theorem 2(c), zonal modes.** On an axisymmetric conductor with axisymmetric conductivity
`0 < σmin ≤ σ ≤ σmax` the Neumann gradient of every zonal multipole vanishes, so that
`M_proj = M` on all pairs of zonal modes. -/
theorem theorem_2_c_zonal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {mu0 aa : ℝ}
    (hmu : 0 < mu0) (ha : 0 < aa) (SS : MultipoleFamily ι) {Om : Set E3} (hO : IsOpen Om)
    (hne : Om.Nonempty) (hb : Bornology.IsBounded Om) {sg : E3 → ℝ} (hsm : Measurable sg)
    (hs0 : ∀ xx, 0 ≤ sg xx) {smin smax : ℝ}
    (hmin : 0 < smin) (hlo : ∀ xx ∈ Om, smin ≤ sg xx) (hhi : ∀ xx ∈ Om, sg xx ≤ smax)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om)
    (hsax : ∀ tt : ℝ, ∀ xx, sg (rotZ tt xx) = sg xx) {GG : ι → L2V Om}
    (hG : ∀ al, IsNeumannGradient Om sg (toroidal (SS.poly al)) (GG al)) :
    (∀ al, (∀ tt : ℝ, ∀ xx, realPoly (SS.poly al) (rotZ tt xx) = realPoly (SS.poly al) xx) →
      GG al = 0) ∧
    ∀ al be, (∀ tt : ℝ, ∀ xx, realPoly (SS.poly al) (rotZ tt xx) = realPoly (SS.poly al) xx) →
      (∀ tt : ℝ, ∀ xx, realPoly (SS.poly be) (rotZ tt xx) = realPoly (SS.poly be) xx) →
      gramProj mu0 aa Om sg SS GG al be = gramMatrix mu0 aa Om sg SS al be :=
  DynamoLaws.theorem_2c_zonal hmu ha SS hO hne hb hsm hs0 hmin hlo hhi hax hsax hG

/-- **Theorem 2(c), coupling on oblate spheroids.** For `a_e > c_p > 0` all zonal pairs of equal parity
`1 ≤ ℓ < ℓ' = ℓ + 2k` are coupled, with strict sign `(-1)^k`. -/
theorem theorem_2_c_coupling_sign {ae cp : ℝ} (hc : 0 < cp) (hac : cp < ae) {ll kk : ℕ} (hl : 1 ≤ ll)
    (hk : 1 ≤ kk) :
    0 < (-1 : ℝ) ^ kk * ∫ xx in ellipsoid ![ae, ae, cp],
      ⟪toroidal (zonalPoly ll) xx, toroidal (zonalPoly (ll + 2 * kk)) xx⟫ :=
  oblate_coupling_sign hc hac hl hk

/-- **Theorem 2(c), explicit couplings** of the zonal degrees 1, 3 and 1, 5 on the spheroid. -/
theorem theorem_2_c_coupling_values {ae cp : ℝ} (ha : 0 < ae) (hc : 0 < cp) :
    ∫ xx in ellipsoid ![ae, ae, cp], ⟪toroidal (zonalPoly 1) xx, toroidal (zonalPoly 3) xx⟫
        = -(16 * Real.pi / 35) * ae ^ 4 * cp * (ae ^ 2 - cp ^ 2) ∧
      ∫ xx in ellipsoid ![ae, ae, cp], ⟪toroidal (zonalPoly 1) xx, toroidal (zonalPoly 5) xx⟫
        = 8 * Real.pi / 21 * ae ^ 4 * cp * (ae ^ 2 - cp ^ 2) ^ 2 :=
  ⟨oblate_coupling_one_three ha hc, oblate_coupling_one_five ha hc⟩

private lemma eq_dipoleFamily {SS : MultipoleFamily (Fin 3)} (hSS : ∀ ii, SS.poly ii = MvPolynomial.X ii) :
    SS = dipoleFamily := by
  have hd : SS.deg = fun _ => 1 := by
    funext ii
    have h1 := SS.homogeneous ii
    rw [hSS ii] at h1
    exact h1.inj_right (MvPolynomial.isHomogeneous_X ℝ ii) (MvPolynomial.X_ne_zero ii)
  have hp : SS.poly = fun ii => MvPolynomial.X ii := funext hSS
  rcases SS with ⟨dd, pp, h1, h2, h3, h4, h5⟩
  dsimp only at hd hp
  subst hd hp
  rfl

/-- **Theorem 2(c), triaxial ellipsoids.** On an ellipsoid with uniform conductivity the Neumann
potentials of the three dipoles are `(a_i² - a_j²)/(a_i² + a_j²) x_i x_j`, and the minimal dissipation
for prescribed dipole coefficients `g₁¹ = g 0`, `h₁¹ = g 1`, `g₁⁰ = g 2` (all higher multipoles free) is
`60π a⁶/(μ₀² σ a₁a₂a₃) [ (a₁²+a₂²)/(a₁²a₂²) (g₁⁰)² + (a₂²+a₃²)/(a₂²a₃²) (g₁¹)² + (a₃²+a₁²)/(a₃²a₁²) (h₁¹)² ]`. -/
theorem theorem_2_c_triaxial {mu0 aa sg0 : ℝ} (hmu : 0 < mu0) (haa : 0 < aa) (hsg : 0 < sg0)
    {ax : Fin 3 → ℝ} (ha : ∀ ii, 0 < ax ii) {SS : MultipoleFamily (Fin 3)}
    (hSS : ∀ ii, SS.poly ii = MvPolynomial.X ii) (gg : Fin 3 → ℝ) :
    (∀ kk, ∃ GG : L2V (ellipsoid ax), IsNeumannGradient (ellipsoid ax) (fun _ => sg0)
        (toroidal (SS.poly kk)) GG ∧
      GG =ᵐ[volume.restrict (ellipsoid ax)] fun xx => ∇ (dipolePotential ax kk) xx) ∧
    IsLeast ((fun JJ : L2V (ellipsoid ax) => ohmic (ellipsoid ax) (fun _ => sg0) JJ) ''
        admissible mu0 aa (ellipsoid ax) SS gg)
      (ENNReal.ofReal (triaxialMinimum mu0 aa sg0 ax gg)) := by
  rw [eq_dipoleFamily hSS]
  exact DynamoLaws.theorem_2c_triaxial hmu haa hsg ha gg

private lemma iInf_eq_triaxialMinimum {mu0 aa sg0 : ℝ} (hmu : 0 < mu0) (haa : 0 < aa) (hsg : 0 < sg0)
    {ax : Fin 3 → ℝ} (ha : ∀ ii, 0 < ax ii) (gg : Fin 3 → ℝ) :
    (⨅ KK ∈ admissible mu0 aa (ellipsoid ax) dipoleFamily gg, ohmic (ellipsoid ax) (fun _ => sg0) KK)
      = ENNReal.ofReal (triaxialMinimum mu0 aa sg0 ax gg) := by
  rw [← sInf_image]
  exact (DynamoLaws.theorem_2c_triaxial hmu haa hsg ha gg).2.csInf_eq

private lemma spheroid_pos {ae cp : ℝ} (hae : 0 < ae) (hcp : 0 < cp) :
    ∀ ii, 0 < (![ae, ae, cp] : Fin 3 → ℝ) ii := by
  intro ii
  fin_cases ii
  · exact hae
  · exact hae
  · exact hcp

/-- **Theorem 2(c), spheroids.** On the spheroid `a₁ = a₂ = a_e`, `a₃ = c_p` the minimal dissipation of
the unit dipole along `x₁` is `(a_e² + c_p²)/(2c_p²)` times that of the unit axial dipole, and it
exceeds the unprojected value `g²/M` by the factor `(a_e² + c_p²)²/(4 a_e² c_p²)`, which is larger than 1
for `a_e ≠ c_p`. -/
theorem theorem_2_c_spheroid {mu0 aa sg0 ae cp : ℝ} (hmu : 0 < mu0) (haa : 0 < aa) (hsg : 0 < sg0)
    (hae : 0 < ae) (hcp : 0 < cp) {SS : MultipoleFamily (Fin 3)}
    (hSS : ∀ ii, SS.poly ii = MvPolynomial.X ii) :
    (⨅ KK ∈ admissible mu0 aa (ellipsoid ![ae, ae, cp]) SS ![1, 0, 0],
        ohmic (ellipsoid ![ae, ae, cp]) (fun _ => sg0) KK)
      = ENNReal.ofReal ((ae ^ 2 + cp ^ 2) / (2 * cp ^ 2))
        * ⨅ KK ∈ admissible mu0 aa (ellipsoid ![ae, ae, cp]) SS ![0, 0, 1],
          ohmic (ellipsoid ![ae, ae, cp]) (fun _ => sg0) KK ∧
    (⨅ KK ∈ admissible mu0 aa (ellipsoid ![ae, ae, cp]) SS ![1, 0, 0],
        ohmic (ellipsoid ![ae, ae, cp]) (fun _ => sg0) KK)
      = ENNReal.ofReal ((ae ^ 2 + cp ^ 2) ^ 2 / (4 * ae ^ 2 * cp ^ 2)
        * (gramMatrix mu0 aa (ellipsoid ![ae, ae, cp]) (fun _ => sg0) SS 0 0)⁻¹) ∧
    (ae ≠ cp → 1 < (ae ^ 2 + cp ^ 2) ^ 2 / (4 * ae ^ 2 * cp ^ 2)) := by
  have hpos := spheroid_pos hae hcp
  have h1 := oblate_dipole_ratio hmu haa hsg hae hcp
  have h2 := oblate_dipole_gain hmu haa hsg hae hcp
  have hz : 0 < triaxialMinimum mu0 aa sg0 ![ae, ae, cp] ![0, 0, 1] := by
    simp only [triaxialMinimum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    positivity
  rw [eq_dipoleFamily hSS, iInf_eq_triaxialMinimum hmu haa hsg hpos,
    iInf_eq_triaxialMinimum hmu haa hsg hpos]
  refine ⟨?_, by rw [h2.1], h2.2⟩
  rw [← ENNReal.ofReal_mul (by positivity), ← h1, div_mul_cancel₀ _ hz.ne']

private lemma intervalIntegrable_moment {sg : ℝ → ℝ} {rm : ℝ} (hrm : 0 < rm)
    (hL2 : MemLp (fun xx : E3 => sg ‖xx‖) 2 (volume.restrict (shell 0 rm))) (ll : ℕ) :
    IntervalIntegrable (fun ro => sg ro * ro ^ (2 * ll + 2)) volume 0 rm := by
  have hms : MeasurableSet (shell 0 rm) := (isOpen_shell 0 rm).measurableSet
  have h1 : IntegrableOn (fun xx : E3 => sg ‖xx‖ * ‖xx‖ ^ (2 * ll)) (shell 0 rm) :=
    integrable_radial_mul hL2 (continuous_norm.pow _)
  have h2 : Integrable (fun xx : E3 => (Iio rm).indicator (fun rr => sg rr * rr ^ (2 * ll)) ‖xx‖) := by
    refine ((integrable_indicator_iff hms).2 h1).congr (.of_forall fun xx => ?_)
    dsimp only
    by_cases hx : ‖xx‖ < rm
    · rw [indicator_of_mem (show xx ∈ shell 0 rm from ⟨hx, Or.inr rfl⟩), indicator_of_mem (mem_Iio.2 hx)]
    · rw [indicator_of_notMem (fun hh : xx ∈ shell 0 rm => hx hh.1), indicator_of_notMem (by simpa using hx)]
  have h3 := (integrable_fun_norm_addHaar (volume : Measure E3)).1 h2
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hrm.le]
  refine (h3.mono_set (fun rr hr => hr.1 : Ioo 0 rm ⊆ Ioi 0)).congr_fun (fun rr hr => ?_) measurableSet_Ioo
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  rw [indicator_of_mem (mem_Iio.2 hr.2)]
  ring

/-- **Theorem 2(d).** Let a current `J` in a bounded conductor match the multipoles `g ≠ 0`, vanish
outside the ball of radius `r_d ≤ r_max`, and have dissipation at most `L` for a conductivity
`σ' ≤ σ(|x|)` with a radial envelope `σ ∈ L²(B_{r_max})`. Let `Φ(r) = Φ_min[g; σ, B_r]` be the quadrature
of part (a), infinite when a required moment vanishes, and `r_min = inf {r ∈ (0, r_max] : Φ(r) ≤ L}`. Then
`r_d ≥ r_min > 0` and `Φ(r_min) = L`, and `r_min` is the only solution of `Φ(r) = L` if `σ > 0` almost
everywhere near `r_min`. -/
theorem theorem_2_d {ι : Type*} [Fintype ι] {mu0 aa : ℝ} (hmu : 0 < mu0) (ha : 0 < aa)
    (SS : MultipoleFamily ι) {gg : ι → ℝ} (hg : gg ≠ 0) {sg : ℝ → ℝ} (hsm : Measurable sg)
    (hs0 : ∀ rr, 0 ≤ sg rr) {rm : ℝ} (hrm : 0 < rm)
    (hL2 : MemLp (fun xx : E3 => sg ‖xx‖) 2 (volume.restrict (shell 0 rm))) {Om : Set E3}
    (hO : MeasurableSet Om) (hb : Bornology.IsBounded Om) {sa : E3 → ℝ} (hsam : Measurable sa) (hsa : ∀ xx, 0 ≤ sa xx)
    {rd : ℝ} (hrd : rd ∈ Ioc 0 rm)
    (henv : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, ‖xx‖ < rd → sa xx ≤ sg ‖xx‖)
    {JJ : L2V Om} (hJ : JJ ∈ admissible mu0 aa Om SS gg)
    (hsupp : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, rd ≤ ‖xx‖ → JJ xx = 0) {LL : ℝ} (hLL : 0 < LL)
    (hPhi : ohmic Om sa JJ ≤ ENNReal.ofReal LL) :
    let phi := quadrature sg (quadratureCoefficient mu0 aa SS gg) (fun al => 2 * SS.deg al + 2)
    let r0 := sInf {rr | rr ∈ Ioc 0 rm ∧ phi rr ≤ ENNReal.ofReal LL}
    r0 ≤ rd ∧ 0 < r0 ∧ phi r0 = ENNReal.ofReal LL ∧
      ((∃ ep > 0, ∀ᵐ rr, rr ∈ Ioo (r0 - ep) (r0 + ep) → 0 < sg rr) →
        ∀ rr ∈ Ioc 0 rm, phi rr = ENNReal.ofReal LL → rr = r0) := by
  have h1 := DynamoLaws.theorem_2d hmu ha SS hg hsm hs0 hrm hL2 hO hb hsa hrd henv hJ hsupp hLL hPhi
  have hint : ∀ al, IntervalIntegrable (fun ro => sg ro * ro ^ (2 * SS.deg al + 2)) volume 0 rm :=
    fun al => intervalIntegrable_moment hrm hL2 (SS.deg al)
  have hc : ∀ al, 0 ≤ quadratureCoefficient mu0 aa SS gg al := fun al => by
    unfold quadratureCoefficient; positivity
  have hc0 : ∃ al, 0 < quadratureCoefficient mu0 aa SS gg al := by
    obtain ⟨al, hal⟩ := Function.ne_iff.1 hg
    have hd : (0 : ℝ) < SS.deg al := by exact_mod_cast SS.deg_pos al
    have h2 : 0 < gg al ^ 2 := by
      have h3 : gg al ≠ 0 := hal
      positivity
    exact ⟨al, by unfold quadratureCoefficient; positivity⟩
  have h2 := quadrature_root hs0 hrm hint hc hc0 hLL ⟨rd, hrd, h1.1⟩
  exact ⟨h1.2, h2.1.1, h2.2.1, h2.2.2⟩

/-- **Theorem 2(d), the quadrature is the minimum of part (a)** on every ball whose
moments are positive, for `σ ≥ 0` in `L²` of the ball. -/
theorem theorem_2_d_quadrature {ι : Type*} [Fintype ι] {mu0 aa ro : ℝ} (hmu : 0 < mu0) (ha : 0 < aa)
    (SS : MultipoleFamily ι) (hro : 0 < ro) {sg : ℝ → ℝ} (hsm : Measurable sg) (hs0 : ∀ rr, 0 ≤ sg rr)
    (hL : MemLp (fun xx : E3 => sg ‖xx‖) 2 (volume.restrict (shell 0 ro)))
    (hmom : ∀ al, 0 < ∫ rr in (0 : ℝ)..ro, sg rr * rr ^ (2 * SS.deg al + 2)) (gg : ι → ℝ) :
    quadrature sg (quadratureCoefficient mu0 aa SS gg) (fun al => 2 * SS.deg al + 2) ro
      = ⨅ JJ ∈ admissible mu0 aa (shell 0 ro) SS gg, ohmic (shell 0 ro) (fun xx => sg ‖xx‖) JJ := by
  rw [← sInf_image, (DynamoLaws.theorem_2a hmu ha SS le_rfl hro hsm hs0 hL hmom gg).1.csInf_eq]
  unfold quadrature
  have hterm : ∀ al, ENNReal.ofReal (quadratureCoefficient mu0 aa SS gg al)
      / ENNReal.ofReal (∫ rr in (0 : ℝ)..ro, sg rr * rr ^ (2 * SS.deg al + 2))
      = ENNReal.ofReal (quadratureCoefficient mu0 aa SS gg al
        / ∫ rr in (0 : ℝ)..ro, sg rr * rr ^ (2 * SS.deg al + 2)) := fun al =>
    (ENNReal.ofReal_div_of_pos (hmom al)).symm
  rw [Finset.sum_congr rfl fun al _ => hterm al, ← ENNReal.ofReal_sum_of_nonneg, Finset.mul_sum]
  · congr 1
    refine Finset.sum_congr rfl fun al _ => ?_
    unfold quadratureCoefficient
    ring
  · intro al _
    have := hmom al
    unfold quadratureCoefficient
    positivity

/-- **Theorem 2(d), homologous spheroids.** A current in the spheroid `E_{r_d,r_d,(1-f)r_d}` with
dissipation at most `L` for the uniform envelope `σ₀` gives `r_d ≥ inf {r : Φ_min[g; σ₀, E_r] ≤ L}`, and
`Φ_min[g; σ₀, E_r]` does not increase with `r`. -/
theorem theorem_2_d_spheroid {ι : Type*} {mu0 aa s0 ff : ℝ} (hmu : 0 < mu0) (ha : 0 < aa) (hs0 : 0 < s0)
    (hf0 : 0 ≤ ff) (hf1 : ff < 1)
    (SS : MultipoleFamily ι) (gg : ι → ℝ) {LL : ℝ≥0∞} {rd : ℝ} (hrd : 0 < rd)
    {JJ : L2V (ellipsoid ![rd, rd, (1 - ff) * rd])}
    (hJ : JJ ∈ admissible mu0 aa (ellipsoid ![rd, rd, (1 - ff) * rd]) SS gg)
    (hPhi : ohmic (ellipsoid ![rd, rd, (1 - ff) * rd]) (fun _ => s0) JJ ≤ LL) :
    (∀ r1 r2 : ℝ, 0 < r1 → r1 ≤ r2 →
      (⨅ KK ∈ admissible mu0 aa (ellipsoid ![r2, r2, (1 - ff) * r2]) SS gg,
          ohmic (ellipsoid ![r2, r2, (1 - ff) * r2]) (fun _ => s0) KK)
        ≤ ⨅ KK ∈ admissible mu0 aa (ellipsoid ![r1, r1, (1 - ff) * r1]) SS gg,
          ohmic (ellipsoid ![r1, r1, (1 - ff) * r1]) (fun _ => s0) KK) ∧
    sInf {rr : ℝ | 0 < rr ∧ (⨅ KK ∈ admissible mu0 aa (ellipsoid ![rr, rr, (1 - ff) * rr]) SS gg,
        ohmic (ellipsoid ![rr, rr, (1 - ff) * rr]) (fun _ => s0) KK) ≤ LL} ≤ rd :=
  DynamoLaws.theorem_2d_spheroid hf0 hf1 SS gg hrd hJ hPhi

/-! ## Theorem 3 -/

/-- **Theorem 3, the eigenvalue `μ₁`**, for `0 ≤ r_i < r_o`: it is positive and depends only on `χ = r_i/r_o`, `μ₁(0) = π²`, and
`(1-χ) μ₁(χ) → 3` as `χ → 1⁻`. -/
theorem theorem_3_eigenvalue :
    (∀ ri ro : ℝ, 0 ≤ ri → ri < ro →
      0 < radialEigenvalue ri ro ∧ radialEigenvalue ri ro = radialEigenvalue (ri / ro) 1) ∧
    (∀ ro : ℝ, 0 < ro → radialEigenvalue 0 ro = Real.pi ^ 2) ∧
    Tendsto (fun ch => (1 - ch) * radialEigenvalue ch 1) (𝓝[<] 1) (𝓝 3) := by
  refine ⟨fun ri ro hi hio => ⟨radialEigenvalue_pos hi hio, radialEigenvalue_scale hi (hi.trans_lt hio)⟩,
    fun ro ho => ?_, radialEigenvalue_thin_shell⟩
  rw [radialEigenvalue_scale le_rfl ho, zero_div, radialEigenvalue_ball]

/-- **Theorem 3(a), radial flux identity.** For almost every `t > 0`, with `w = r B_r`,
`½ d/dt ∫_{Ω_cond} w²/η = -∫_{ℝ³} |∇w|² - ∫_{Ω_fl} (r u_r/η) B·∇w + ½ ∫_{Ω_fl} w² u_r η'/η²`. -/
theorem theorem_3_a_identity {mu0 rc ri ro emin : ℝ} {hh : ℝ → ℝ} {uu BB dB EE JJ : ℝ → E3 → E3}
    (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ) :
    ∀ᵐ tt, 0 < tt → HasDerivAt (fun ta => (1 / 2) * ∫ xx in shell rc ro,
        (hh ‖xx‖)⁻¹ * radialField (BB ta) xx ^ 2)
      (-(∫ xx, ‖∇ (radialField (BB tt)) xx‖ ^ 2)
        + (-(∫ xx in shell ri ro, ⟪xx, uu tt xx⟫ / hh ‖xx‖ * ⟪BB tt xx, ∇ (radialField (BB tt)) xx⟫)
          + (1 / 2) * ∫ xx in shell ri ro, radialField (BB tt) xx ^ 2 * (⟪xx, uu tt xx⟫ / ‖xx‖)
            * (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2))) tt :=
  DynamoLaws.theorem_3a_identity hS

/-- **Theorem 3(a), decay.** Without radial flow, `∫_{Ω_cond} η⁻¹ w²` decays at least at the rate
`2 η_min μ₁(χ_cond)/r_o²` under any toroidal flow and any Lipschitz radial diffusivity `η ≥ η_min > 0`. -/
theorem theorem_3_a_decay {mu0 rc ri ro emin : ℝ} {hh : ℝ → ℝ} {uu BB dB EE JJ : ℝ → E3 → E3}
    (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ)
    (hu : ∀ᵐ tt, 0 < tt → ∀ᵐ xx ∂(volume : Measure E3).restrict (shell ri ro), ⟪xx, uu tt xx⟫ = 0)
    {TT : ℝ} (hT : 0 ≤ TT) :
    ∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * radialField (BB TT) xx ^ 2
      ≤ (∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * radialField (BB 0) xx ^ 2)
        * Real.exp (-(2 * emin * radialEigenvalue rc ro / ro ^ 2) * TT) :=
  DynamoLaws.theorem_3a_decay hS hu hT

/-- **Theorem 3(a), partition bound.** Let `B_P ∈ L²` be the poloidal part of `B`. If `sup_t ‖w‖_{L²(Ω_cond)} < ∞`
and `Θ_η < 1`, then `2 (1 - Θ_η)² ⟨E_P⟩ ≤ ⟨‖r u_r/η‖²_{L^∞(Ω_fl)} E_tot^fl⟩` in `[0, ∞]`. -/
theorem theorem_3_a_partition {mu0 rc ri ro emin : ℝ} {hh : ℝ → ℝ}
    {uu BB dB EE JJ : ℝ → E3 → E3} (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ)
    {BP : ℝ → E3 → E3} (hP : ∀ᵐ tt, 0 < tt → IsPoloidalPart (BB tt) (BP tt))
    {CC : ℝ} (hbd : ∀ tt, 0 ≤ tt → ∫ xx in shell rc ro, radialField (BB tt) xx ^ 2 ≤ CC)
    (hTh : gradientParameter ri ro hh uu < 1) {Tk : ℕ → ℝ} (hT : Tendsto Tk atTop atTop) {LP LR : ℝ≥0∞}
    (hLP : IsTimeAverage Tk (fun tt => ENNReal.ofReal (magneticEnergy mu0 (BP tt))) LP)
    (hLR : IsTimeAverage Tk (fun tt => radialReynolds ri ro hh uu tt ^ 2
      * ENNReal.ofReal (magneticEnergyOn mu0 (shell ri ro) (BB tt))) LR) :
    2 * (1 - gradientParameter ri ro hh uu) ^ 2 * LP ≤ LR :=
  DynamoLaws.theorem_3a_partition hS backusInequality hP hbd hTh hT hLP.2 hLR.2

/-- **Theorem 3(a), factored form.** If moreover `Rm = sup_t ‖r u_r/η‖_{L^∞(Ω_fl)} < ∞`:
`2 (1 - Θ_η)² ⟨E_P⟩ ≤ Rm² ⟨E_tot^fl⟩`. For `Rm = 0` the right side is `0` and `⟨E_P⟩ = 0`. -/
theorem theorem_3_a_factored {mu0 rc ri ro emin : ℝ} {hh : ℝ → ℝ}
    {uu BB dB EE JJ : ℝ → E3 → E3} (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ)
    {BP : ℝ → E3 → E3} (hP : ∀ᵐ tt, 0 < tt → IsPoloidalPart (BB tt) (BP tt))
    {CC : ℝ} (hbd : ∀ tt, 0 ≤ tt → ∫ xx in shell rc ro, radialField (BB tt) xx ^ 2 ≤ CC)
    (hTh : gradientParameter ri ro hh uu < 1) {Tk : ℕ → ℝ} (hT : Tendsto Tk atTop atTop) {LP LE : ℝ≥0∞}
    (hLP : IsTimeAverage Tk (fun tt => ENNReal.ofReal (magneticEnergy mu0 (BP tt))) LP)
    (hLE : IsTimeAverage Tk (fun tt => ENNReal.ofReal (magneticEnergyOn mu0 (shell ri ro) (BB tt))) LE)
    (hRm : essSup (radialReynolds ri ro hh uu) (volume.restrict (Ioi 0)) ≠ ∞) :
    2 * (1 - gradientParameter ri ro hh uu) ^ 2 * LP
      ≤ essSup (radialReynolds ri ro hh uu) (volume.restrict (Ioi 0)) ^ 2 * LE :=
  DynamoLaws.theorem_3a_factored hS backusInequality hP hbd hTh hT hLP.2 hLE.2 hRm

/-- **Theorem 3(a), energy ratio.** Under the same conditions, with `Rm = sup_t ‖r u_r/η‖_{L^∞(Ω_fl)}`,
`0 < Rm < ∞`, and `⟨E_P⟩ < ∞`: `(2(1-Θ_η)²/Rm² - 1) ⟨E_P⟩ ≤ ⟨E_T^fl⟩`, that is
`⟨E_T^fl⟩/⟨E_P⟩ ≥ 2(1-Θ_η)²/Rm² - 1` when `⟨E_P⟩ > 0`. `E_T^fl` is the energy of `B_T = B - B_P` in the
fluid shell. -/
theorem theorem_3_a_ratio {mu0 rc ri ro emin : ℝ} {hh : ℝ → ℝ}
    {uu BB dB EE JJ : ℝ → E3 → E3} (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ)
    {BP : ℝ → E3 → E3} (hP : ∀ᵐ tt, 0 < tt → IsPoloidalPart (BB tt) (BP tt)) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in shell rc ro, radialField (BB tt) xx ^ 2 ≤ CC)
    (hTh : gradientParameter ri ro hh uu < 1) {Tk : ℕ → ℝ} (hT : Tendsto Tk atTop atTop) {LP LT : ℝ≥0∞}
    (hLP : IsTimeAverage Tk (fun tt => ENNReal.ofReal (magneticEnergy mu0 (BP tt))) LP)
    (hLT : IsTimeAverage Tk (fun tt =>
      ENNReal.ofReal (magneticEnergyOn mu0 (shell ri ro) (fun xx => BB tt xx - BP tt xx))) LT)
    {Rm : ℝ} (hRm : 0 < Rm)
    (hRs : essSup (radialReynolds ri ro hh uu) (volume.restrict (Ioi 0)) = ENNReal.ofReal Rm)
    (hPt : LP ≠ ∞) :
    ENNReal.ofReal (2 * (1 - (gradientParameter ri ro hh uu).toReal) ^ 2 / Rm ^ 2 - 1) * LP ≤ LT :=
  DynamoLaws.theorem_3a_ratio hS backusInequality hP hbd hTh hT hLP.2 hLT.2 hRm hRs hPt

/-- **Theorem 3(b), toroidal identity.** For almost every `t > 0`, with `g = B̄_φ/s`, both source
integrands are integrable on `Ω` and
`½ d/dt ∫_Ω g² = -η ∫_Ω |∇g|² - 2πη ∫_{Ω∩{s=0}} g(0,z)² dz
  + ∫_Ω g B̄_P·∇Ω_rot + ∫_Ω (g/s) [∇ × mean(u' × B')]_φ`. The meridional flow does not occur. -/
theorem theorem_3_b_identity {mu0 eta : ℝ} {Om : Set E3} {uu BB dB EE JJ : ℝ → E3 → E3}
    {gg dg WW : ℝ → E3 → ℝ} {GW : ℝ → E3 → E3} {Sr : ℝ → E3 → ℝ}
    (hS : ToroidalDynamo mu0 eta Om uu BB dB EE JJ gg dg WW GW Sr) :
    ∀ᵐ tt, 0 < tt →
      IntegrableOn (fun xx => gg tt xx * ⟪meridional (axMeanField (BB tt)) xx, GW tt xx⟫) Om ∧
      IntegrableOn (fun xx => gg tt xx * Sr tt xx) Om ∧
      HasDerivAt (fun ta => (1 / 2) * ∫ xx in Om, gg ta xx ^ 2)
        (-(eta * (∫ xx in Om, ‖∇ (gg tt) xx‖ ^ 2) + eta * axisIntegral Om (gg tt))
          + ((∫ xx in Om, gg tt xx * ⟪meridional (axMeanField (BB tt)) xx, GW tt xx⟫)
            + ∫ xx in Om, gg tt xx * Sr tt xx)) tt := by
  filter_upwards [DynamoLaws.theorem_3b_identity hS, hS.shear_integrable, hS.data] with tt h1 h2 h3 ht
  have hg := (h3 ht).g_smooth.continuous
  obtain ⟨CC, hC⟩ := hS.bounded.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  have hbd : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, ‖gg tt xx‖ ≤ CC := by
    filter_upwards [ae_restrict_mem hS.isOpen.measurableSet] with xx hx using hC xx (subset_closure hx)
  exact ⟨(h2 ht).bdd_mul hg.aestronglyMeasurable hbd, (h3 ht).s_int.bdd_mul hg.aestronglyMeasurable hbd, h1 ht⟩

/-- **Theorem 3(b), no poloidal field.** Without toroidal induction by the non-axisymmetric fields and with
`sup_t ‖g‖_{L²(Ω)} < ∞`: if `B̄_P(·,t) = 0` almost everywhere in `Ω` for almost every `t`, then
`⟨E_T^ax⟩ = 0`, whatever the angular velocity is. -/
theorem theorem_3_b_no_poloidal {mu0 eta : ℝ} {Om : Set E3} (hne : Om.Nonempty)
    {uu BB dB EE JJ : ℝ → E3 → E3} {gg dg WW : ℝ → E3 → ℝ} {GW : ℝ → E3 → E3} {Sr : ℝ → E3 → ℝ}
    (hS : ToroidalDynamo mu0 eta Om uu BB dB EE JJ gg dg WW GW Sr) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, gg tt xx ^ 2 ≤ CC)
    (hSr : ∀ᵐ tt, 0 < tt → ∀ᵐ xx ∂(volume : Measure E3).restrict Om, Sr tt xx = 0)
    (hB : ∀ᵐ tt, 0 < tt → ∀ᵐ xx ∂(volume : Measure E3).restrict Om,
      meridional (axMeanField (BB tt)) xx = 0) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LT : ℝ≥0∞}
    (hLT : IsTimeAverage Tk (fun tt => ENNReal.ofReal (toroidalEnergy mu0 Om (gg tt))) LT) : LT = 0 :=
  DynamoLaws.theorem_3b_no_poloidal talentiInequality hne hS hbd hSr hB hT hLT.2

/-- **Theorem 3(b), Ω-effect ceiling.** Without toroidal induction by the non-axisymmetric fields and with
`sup_t ‖g‖_{L²(Ω)} < ∞`: `λ_D(Ω) > 0` and
`⟨E_T^ax⟩ ≤ s_max²/(η² λ_D(Ω)²) ⟨‖∇Ω_rot‖²_{L^∞(Ω)} E_P^ax⟩` in `[0, ∞]`. -/
theorem theorem_3_b_ceiling {mu0 eta : ℝ} {Om : Set E3} (hne : Om.Nonempty)
    {uu BB dB EE JJ : ℝ → E3 → E3} {gg dg WW : ℝ → E3 → ℝ} {GW : ℝ → E3 → E3} {Sr : ℝ → E3 → ℝ}
    (hS : ToroidalDynamo mu0 eta Om uu BB dB EE JJ gg dg WW GW Sr) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, gg tt xx ^ 2 ≤ CC)
    (hSr : ∀ᵐ tt, 0 < tt → ∀ᵐ xx ∂(volume : Measure E3).restrict Om, Sr tt xx = 0) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LT LR : ℝ≥0∞}
    (hLT : IsTimeAverage Tk (fun tt => ENNReal.ofReal (toroidalEnergy mu0 Om (gg tt))) LT)
    (hLR : IsTimeAverage Tk (fun tt => eLpNorm (GW tt) ∞ (volume.restrict Om) ^ 2
      * ENNReal.ofReal (magneticEnergy mu0 (meridional (axMeanField (BB tt))))) LR) :
    0 < dirichletEigenvalue Om ∧
      LT ≤ ENNReal.ofReal (axisRadius Om ^ 2 / (eta ^ 2 * dirichletEigenvalue Om ^ 2)) * LR :=
  ⟨dirichletEigenvalue_pos talentiInequality hS.isOpen hS.bounded hne,
    DynamoLaws.theorem_3b_ceiling talentiInequality hne hS hbd hSr hT hLT.2 hLR.2⟩

/-- **Theorem 3(b), factored form.** Under the same conditions, with `M = sup_t ‖∇Ω_rot‖_{L^∞(Ω)} < ∞`:
`⟨E_T^ax⟩ ≤ s_max² M²/(η² λ_D(Ω)²) ⟨E_P^ax⟩`. For `M = 0` the right side is `0` and `⟨E_T^ax⟩ = 0`. -/
theorem theorem_3_b_factored {mu0 eta : ℝ} {Om : Set E3} (hne : Om.Nonempty)
    {uu BB dB EE JJ : ℝ → E3 → E3} {gg dg WW : ℝ → E3 → ℝ} {GW : ℝ → E3 → E3} {Sr : ℝ → E3 → ℝ}
    (hS : ToroidalDynamo mu0 eta Om uu BB dB EE JJ gg dg WW GW Sr) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, gg tt xx ^ 2 ≤ CC)
    (hSr : ∀ᵐ tt, 0 < tt → ∀ᵐ xx ∂(volume : Measure E3).restrict Om, Sr tt xx = 0) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LT LE : ℝ≥0∞}
    (hLT : IsTimeAverage Tk (fun tt => ENNReal.ofReal (toroidalEnergy mu0 Om (gg tt))) LT)
    (hLE : IsTimeAverage Tk (fun tt =>
      ENNReal.ofReal (magneticEnergy mu0 (meridional (axMeanField (BB tt))))) LE)
    (hM : essSup (fun tt => eLpNorm (GW tt) ∞ (volume.restrict Om)) (volume.restrict (Ioi 0)) ≠ ∞) :
    LT ≤ ENNReal.ofReal (axisRadius Om ^ 2 / (eta ^ 2 * dirichletEigenvalue Om ^ 2))
      * (essSup (fun tt => eLpNorm (GW tt) ∞ (volume.restrict Om)) (volume.restrict (Ioi 0)) ^ 2 * LE) :=
  DynamoLaws.theorem_3b_factored talentiInequality hne hS hbd hSr hT hLT.2 hLE.2 hM

/-! ## Theorem 4 -/

/-- **Theorem 4(a), energy inequality.** For `1/s + 1/r = 1/3` with `s, r ∈ [3, ∞]`, and finite
`‖σ^{1/2} u‖_{L^∞_t L^s}` and `‖σ^{1/2}‖_{L^r}`, every `T > 0` obeys
`∫₀ᵀ Φ_Ω ≤ E(0) + μ₀ S₃ (sup_{t ≤ T} ‖σ^{1/2} u‖_{L^s}) ‖σ^{1/2}‖_{L^r} ∫₀ᵀ Φ_Ω`. -/
theorem theorem_4_a {mu0 : ℝ} {Om : Set E3} {sg : E3 → ℝ} {uu BB JJ : ℝ → E3 → E3}
    (hS : DissipativeSolution mu0 Om sg uu BB JJ)
    {ss rr : ℝ≥0∞} (hss : 3 ≤ ss) (hrr : 3 ≤ rr) (hsr : ss⁻¹ + rr⁻¹ = 3⁻¹)
    (hsg : eLpNorm (fun xx => Real.sqrt (sg xx)) rr (volume.restrict Om) ≠ ∞)
    (hu : essSup (fun tt => eLpNorm (fun xx => Real.sqrt (sg xx) • uu tt xx) ss
      (volume.restrict Om)) (volume.restrict (Ioi 0)) ≠ ∞) {TT : ℝ} (hTT : 0 < TT) :
    ∫ tt in (0 : ℝ)..TT, (ohmic Om sg (JJ tt)).toReal
      ≤ magneticEnergy mu0 (BB 0) + mu0 * sobolevS3
        * (essSup (fun tt => eLpNorm (fun xx => Real.sqrt (sg xx) • uu tt xx) ss
            (volume.restrict Om)) (volume.restrict (Ioc 0 TT))).toReal
        * (eLpNorm (fun xx => Real.sqrt (sg xx)) rr (volume.restrict Om)).toReal
        * ∫ tt in (0 : ℝ)..TT, (ohmic Om sg (JJ tt)).toReal :=
  DynamoLaws.theorem_4a talentiInequality hS hss hrr hsr hsg hu hTT

/-- **Theorem 4(a), threshold.** For the same exponents and finite `‖σ^{1/2}‖_{L^r}`, a sustained or growing dynamo, `∫₀^∞ Φ_Ω = ∞`, obeys
`μ₀ (sup_t ‖σ^{1/2} u‖_{L^s}) ‖σ^{1/2}‖_{L^r} ≥ 1/S₃ = √3 (π²/4)^{1/3}`. -/
theorem theorem_4_a_threshold {mu0 : ℝ} {Om : Set E3} {sg : E3 → ℝ} {uu BB JJ : ℝ → E3 → E3}
    (hS : DissipativeSolution mu0 Om sg uu BB JJ) {ss rr : ℝ≥0∞} (hss : 3 ≤ ss) (hrr : 3 ≤ rr)
    (hsr : ss⁻¹ + rr⁻¹ = 3⁻¹)
    (hsg : eLpNorm (fun xx => Real.sqrt (sg xx)) rr (volume.restrict Om) ≠ ∞)
    (hsus : Tendsto (fun TT => ∫ tt in (0 : ℝ)..TT, (ohmic Om sg (JJ tt)).toReal) atTop atTop) :
    1 / sobolevS3 = Real.sqrt 3 * (Real.pi ^ 2 / 4) ^ (1 / 3 : ℝ) ∧
    ENNReal.ofReal (1 / sobolevS3) ≤ ENNReal.ofReal mu0
      * essSup (fun tt => eLpNorm (fun xx => Real.sqrt (sg xx) • uu tt xx) ss (volume.restrict Om))
          (volume.restrict (Ioi 0))
      * eLpNorm (fun xx => Real.sqrt (sg xx)) rr (volume.restrict Om) :=
  ⟨one_div_sobolevS3, DynamoLaws.theorem_4a_threshold talentiInequality hS hss hrr hsr hsg hsus⟩

/-- **Theorem 4(a), uniform ball** (`s = ∞`, `r = 3`). For `σ = σ₀` on `B_R` a sustained dynamo needs
`μ₀σ₀ R sup |u| ≥ (4π/3)^{-1/3}/S₃ > 1.45`. -/
theorem theorem_4_a_ball {mu0 RR s0 : ℝ} (hR : 0 < RR) (hs0 : 0 < s0) {uu BB JJ : ℝ → E3 → E3}
    (hS : DissipativeSolution mu0 (Metric.ball 0 RR) (fun _ => s0) uu BB JJ)
    (hsus : Tendsto (fun TT => ∫ tt in (0 : ℝ)..TT,
      (ohmic (Metric.ball 0 RR) (fun _ => s0) (JJ tt)).toReal) atTop atTop) :
    1.45 < (4 * Real.pi / 3) ^ (-(1 / 3) : ℝ) * (1 / sobolevS3) ∧
    ENNReal.ofReal ((4 * Real.pi / 3) ^ (-(1 / 3) : ℝ) * (1 / sobolevS3))
      ≤ ENNReal.ofReal (mu0 * s0 * RR)
        * essSup (fun tt => eLpNorm (uu tt) ∞ (volume.restrict (Metric.ball 0 RR))) (volume.restrict (Ioi 0)) := by
  refine ⟨childress_ball_constant, ?_⟩
  have hmu := hS.mu0_pos
  have hV : (volume.restrict (Metric.ball (0 : E3) RR)) univ = ENNReal.ofReal (4 * Real.pi / 3 * RR ^ 3) := by
    rw [Measure.restrict_apply_univ, EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hV0 : volume.restrict (Metric.ball (0 : E3) RR) ≠ 0 := by
    intro h0
    rw [h0, FunLike.coe_zero, Pi.zero_apply] at hV
    exact (ENNReal.ofReal_pos.2 (by positivity : 0 < 4 * Real.pi / 3 * RR ^ 3)).ne hV
  have hcub : (4 * Real.pi / 3 * RR ^ 3) ^ (1 / 3 : ℝ) = (4 * Real.pi / 3) ^ (1 / 3 : ℝ) * RR := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast RR 3, ← Real.rpow_mul hR.le]
    norm_num
  have h3 : eLpNorm (fun _ : E3 => Real.sqrt s0) 3 (volume.restrict (Metric.ball 0 RR))
      = ENNReal.ofReal (Real.sqrt s0 * ((4 * Real.pi / 3) ^ (1 / 3 : ℝ) * RR)) := by
    rw [eLpNorm_const _ (by norm_num) hV0, hV, Real.eNorm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← hcub, ENNReal.toReal_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  have h1 := DynamoLaws.theorem_4a_threshold talentiInequality hS (ss := ∞) (rr := 3) le_top le_rfl (by simp)
    (by rw [h3]; exact ENNReal.ofReal_ne_top) hsus
  rw [h3] at h1
  have hsm : ∀ tt, eLpNorm (fun xx => Real.sqrt s0 • uu tt xx) ∞ (volume.restrict (Metric.ball 0 RR))
      = ENNReal.ofReal (Real.sqrt s0) * eLpNorm (uu tt) ∞ (volume.restrict (Metric.ball 0 RR)) := fun tt => by
    rw [show (fun xx => Real.sqrt s0 • uu tt xx) = Real.sqrt s0 • uu tt from rfl, eLpNorm_const_smul,
      Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]
  simp only [hsm] at h1
  rw [ENNReal.essSup_const_mul] at h1
  set SU := essSup (fun tt => eLpNorm (uu tt) ∞ (volume.restrict (Metric.ball 0 RR))) (volume.restrict (Ioi 0))
  have hq : (0 : ℝ) < (4 * Real.pi / 3) ^ (1 / 3 : ℝ) := by positivity
  have hneg : (4 * Real.pi / 3 : ℝ) ^ (-(1 / 3) : ℝ) = ((4 * Real.pi / 3) ^ (1 / 3 : ℝ))⁻¹ :=
    Real.rpow_neg (by positivity) _
  have h4 : ENNReal.ofReal mu0 * (ENNReal.ofReal (Real.sqrt s0) * SU)
      * ENNReal.ofReal (Real.sqrt s0 * ((4 * Real.pi / 3) ^ (1 / 3 : ℝ) * RR))
      = ENNReal.ofReal ((4 * Real.pi / 3) ^ (1 / 3 : ℝ)) * (ENNReal.ofReal (mu0 * s0 * RR) * SU) := by
    have h5 : ENNReal.ofReal mu0 * (ENNReal.ofReal (Real.sqrt s0) * SU)
        * ENNReal.ofReal (Real.sqrt s0 * ((4 * Real.pi / 3) ^ (1 / 3 : ℝ) * RR))
        = (ENNReal.ofReal mu0 * ENNReal.ofReal (Real.sqrt s0)
          * ENNReal.ofReal (Real.sqrt s0 * ((4 * Real.pi / 3) ^ (1 / 3 : ℝ) * RR))) * SU := by ring
    have h7 : ENNReal.ofReal ((4 * Real.pi / 3) ^ (1 / 3 : ℝ)) * (ENNReal.ofReal (mu0 * s0 * RR) * SU)
        = ENNReal.ofReal ((4 * Real.pi / 3) ^ (1 / 3 : ℝ) * (mu0 * s0 * RR)) * SU := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hq.le]
    rw [h5, h7, ← ENNReal.ofReal_mul hmu.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have h6 := Real.mul_self_sqrt hs0.le
    linear_combination (mu0 * (4 * Real.pi / 3) ^ (1 / 3 : ℝ) * RR) * h6
  rw [h4] at h1
  rw [hneg, ENNReal.ofReal_mul (inv_nonneg.2 hq.le), ENNReal.ofReal_inv_of_pos hq]
  calc (ENNReal.ofReal ((4 * Real.pi / 3) ^ (1 / 3 : ℝ)))⁻¹ * ENNReal.ofReal (1 / sobolevS3)
      ≤ (ENNReal.ofReal ((4 * Real.pi / 3) ^ (1 / 3 : ℝ)))⁻¹
        * (ENNReal.ofReal ((4 * Real.pi / 3) ^ (1 / 3 : ℝ)) * (ENNReal.ofReal (mu0 * s0 * RR) * SU)) := by gcongr
    _ = ENNReal.ofReal (mu0 * s0 * RR) * SU := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top, one_mul]

/-- **Theorem 4(b), viscous floor.** Let `σ ≤ σmax` on `Ω` and let the velocity obey a
Korn–Sobolev inequality `‖u‖_{L⁶(Ω)} ≤ C ‖S(u)‖_{L²(Ω)}` at almost every time. A sustained dynamo
obeys `sup_t Φ_ν(t) ≥ 2ρν / (μ₀² S₃² C² σmax ‖σ‖_{L³(Ω)})`. -/
theorem theorem_4_b {mu0 : ℝ} {Om : Set E3} {sg : E3 → ℝ} {uu BB JJ : ℝ → E3 → E3}
    (hS : DissipativeSolution mu0 Om sg uu BB JJ) {smax CC rho nu : ℝ}
    (hhi : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, sg xx ≤ smax) (hC : 0 < CC) (hrho : 0 < rho)
    (hnu : 0 < nu) {GG : ℝ → GradField} (hGr : ∀ᵐ tt, 0 < tt → IsVelocityGradient Om (uu tt) (GG tt))
    (hKS : ∀ᵐ tt, 0 < tt → eLpNorm (uu tt) 6 (volume.restrict Om)
      ≤ ENNReal.ofReal CC * eLpNorm (strainNorm (GG tt)) 2 (volume.restrict Om))
    (hsus : Tendsto (fun TT => ∫ tt in (0 : ℝ)..TT, (ohmic Om sg (JJ tt)).toReal) atTop atTop) :
    ENNReal.ofReal (viscousFloor rho nu mu0 CC smax Om sg)
      ≤ essSup (fun tt => viscous rho nu Om (GG tt)) (volume.restrict (Ioi 0)) :=
  DynamoLaws.theorem_4b talentiInequality hS hhi hC hrho hnu hKS hsus

/-- **Theorem 4(b) for no-slip velocities.** For incompressible velocities in `H¹₀(Ω; ℝ³)` the
floor holds with `C = √2 S₃`. -/
theorem theorem_4_b_noSlip {mu0 : ℝ} {Om : Set E3} {sg : E3 → ℝ} {uu BB JJ : ℝ → E3 → E3}
    (hS : DissipativeSolution mu0 Om sg uu BB JJ) {smax rho nu : ℝ}
    (hhi : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, sg xx ≤ smax) (hrho : 0 < rho) (hnu : 0 < nu)
    {GG : ℝ → GradField} (hns : ∀ᵐ tt, 0 < tt → IsNoSlip Om (uu tt) (GG tt))
    (hdiv : ∀ᵐ tt, 0 < tt → ∀ᵐ xx, ∑ ii, GG tt xx ii ii = 0)
    (hsus : Tendsto (fun TT => ∫ tt in (0 : ℝ)..TT, (ohmic Om sg (JJ tt)).toReal) atTop atTop) :
    ENNReal.ofReal (viscousFloor rho nu mu0 (Real.sqrt 2 * sobolevS3) smax Om sg)
      ≤ essSup (fun tt => viscous rho nu Om (GG tt)) (volume.restrict (Ioi 0)) :=
  DynamoLaws.theorem_4b_noSlip talentiInequality hS hhi hrho hnu hns hdiv hsus

/-- **Theorem 4(b), uniform no-slip ball.** For `σ = σ₀` on `B_R` and `η = 1/(μ₀σ₀)`, a sustained dynamo
with an incompressible no-slip velocity obeys `sup_t Φ_ν ≥ 18.61 ρνη²/R`. -/
theorem theorem_4_b_ball {mu0 RR s0 rho nu : ℝ} (hR : 0 < RR) (hs0 : 0 < s0) {uu BB JJ : ℝ → E3 → E3}
    (hS : DissipativeSolution mu0 (Metric.ball 0 RR) (fun _ => s0) uu BB JJ) (hrho : 0 < rho)
    (hnu : 0 < nu) {GG : ℝ → GradField}
    (hns : ∀ᵐ tt, 0 < tt → IsNoSlip (Metric.ball 0 RR) (uu tt) (GG tt))
    (hdiv : ∀ᵐ tt, 0 < tt → ∀ᵐ xx, ∑ ii, GG tt xx ii ii = 0)
    (hsus : Tendsto (fun TT => ∫ tt in (0 : ℝ)..TT,
      (ohmic (Metric.ball 0 RR) (fun _ => s0) (JJ tt)).toReal) atTop atTop) :
    ENNReal.ofReal (18.61 * (rho * nu * (1 / (mu0 * s0)) ^ 2 / RR))
      ≤ essSup (fun tt => viscous rho nu (Metric.ball 0 RR) (GG tt)) (volume.restrict (Ioi 0)) :=
  DynamoLaws.theorem_4b_ball talentiInequality hR hs0 hS hrho hnu hns hdiv hsus

/-- **Theorem 4(b), total power.** Let `σ ≤ σmax` and let `C` satisfy the Korn–Sobolev inequality for `u`. A steady dynamo with nonvanishing current `J` that matches the
external multipoles `g` obeys `P_tot = Φ_Ω + Φ_ν ≥ Φ_min[g; σ, Ω] + Φ_{ν,min}`, `Φ_min` the infimum of the
Ohmic dissipation over all currents matching `g`. -/
theorem theorem_4_b_total_power {mu0 : ℝ} {Om : Set E3} {sg : E3 → ℝ} {uv Bv : E3 → E3} {Jv : L2V Om}
    (hS : DissipativeSolution mu0 Om sg (fun _ => uv) (fun _ => Bv) (fun _ => Jv)) {smax CC rho nu : ℝ}
    (hhi : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, sg xx ≤ smax) (hC : 0 < CC) (hrho : 0 < rho)
    (hnu : 0 < nu) {GG : GradField} (hGr : IsVelocityGradient Om uv GG)
    (hKS : eLpNorm uv 6 (volume.restrict Om)
      ≤ ENNReal.ofReal CC * eLpNorm (strainNorm GG) 2 (volume.restrict Om))
    (hJ0 : ohmic Om sg Jv ≠ 0) {ι : Type*} {aa : ℝ} (SS : MultipoleFamily ι) (gg : ι → ℝ)
    (hadm : Jv ∈ admissible mu0 aa Om SS gg) :
    (⨅ KK ∈ admissible mu0 aa Om SS gg, ohmic Om sg KK)
        + ENNReal.ofReal (viscousFloor rho nu mu0 CC smax Om sg)
      ≤ ohmic Om sg Jv + viscous rho nu Om GG :=
  DynamoLaws.theorem_4b_total_power talentiInequality hS hhi hC hrho hnu hKS hJ0 SS gg hadm

/-! ## Theorem 5 -/

/-- **Theorem 5(a), universal no-amplification.** For every bounded real detuning, `J(Ro) = 0`,
`E'(Ro) ≤ -(2|m|/Ro) E(Ro)`, for almost every `r` with `A(r) > 0` the second derivative satisfies
`A'' ≥ |m|(|m|+1)/r² A + J²/A³`, and the amplitude satisfies `A(rd) ≥ (Ro/rd)^|m| A(Ro)`. For the
radial field `B_r = r⁻² y_m` the exponent is `|m| + 2`. -/
theorem theorem_5_a {rd Ro : ℝ} {mm : ℤ} {qq : ℝ → S2 → ℝ} {YY Y1 Y2 Lap : ℝ → L2S}
    {Yh : ℕ → L2S} {ext : ℝ → L2S} (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) :
    skinJ YY Y1 Ro = 0 ∧
    derivWithin (skinE YY) (Icc rd Ro) Ro ≤ -(2 * |(mm : ℝ)| / Ro) * skinE YY Ro ∧
    (∀ᵐ rr, rr ∈ Ioo rd Ro → 0 < skinA YY rr →
      |(mm : ℝ)| * (|(mm : ℝ)| + 1) / rr ^ 2 * skinA YY rr
        + skinJ YY Y1 rr ^ 2 / skinA YY rr ^ 3 ≤ deriv (deriv (skinA YY)) rr) ∧
    (Ro / rd) ^ mm.natAbs * skinA YY Ro ≤ skinA YY rd ∧
    (Ro / rd) ^ (mm.natAbs + 2) * ‖(((Ro ^ 2)⁻¹ : ℝ) : ℂ) • YY Ro‖
      ≤ ‖(((rd ^ 2)⁻¹ : ℝ) : ℂ) • YY rd‖ :=
  DynamoLaws.theorem_5a hS

/-- **Theorem 5(b), exponential skin attenuation.** If `ε q ≥ qmin ≥ 0` with `ε = ±1`, then
`|J(rd)| = -ε J(rd)`, `-E'(rd) + 2 |J(rd)| ≥ (2|m|/Ro) E(Ro) exp (∫ √(2 qmin))`, and the product of the
norms of the traces of `y_m` and `∂_r y_m` at the inner boundary has the corresponding lower bound. -/
theorem theorem_5_b {rd Ro : ℝ} {mm : ℤ} {qq : ℝ → S2 → ℝ} {YY Y1 Y2 Lap : ℝ → L2S}
    {Yh : ℕ → L2S} {ext : ℝ → L2S} (hS : SkinMode rd Ro mm qq YY Y1 Y2 Lap Yh ext) {ee : ℝ}
    {qmin : ℝ → ℝ} (hee : ee = 1 ∨ ee = -1) (hq0 : ∀ rr ∈ Ioo rd Ro, 0 ≤ qmin rr)
    (hqm : AEStronglyMeasurable qmin (volume.restrict (Ioo rd Ro)))
    (hqb : ∃ CC : ℝ, ∀ᵐ rr, rr ∈ Ioo rd Ro → qmin rr ≤ CC)
    (hq : ∀ᵐ rr, rr ∈ Ioo rd Ro → ∀ᵐ ww ∂sphereMeasure, qmin rr ≤ ee * qq rr ww) :
    |skinJ YY Y1 rd| = -ee * skinJ YY Y1 rd ∧
    2 * |(mm : ℝ)| / Ro * skinE YY Ro * Real.exp (∫ rr in rd..Ro, Real.sqrt (2 * qmin rr))
      ≤ -derivWithin (skinE YY) (Icc rd Ro) rd + 2 * |skinJ YY Y1 rd| ∧
    |(mm : ℝ)| / (Real.sqrt 2 * Ro) * ‖YY Ro‖ ^ 2
        * Real.exp (∫ rr in rd..Ro, Real.sqrt (2 * qmin rr))
      ≤ ‖YY rd‖ * ‖Y1 rd‖ :=
  DynamoLaws.theorem_5b hS hee hq0 hqm hqb hq

private lemma sqrt_detuning {ee QQ : ℝ} (hee : ee = 1 ∨ ee = -1) (hQ : 0 < QQ) :
    ((Real.sqrt (QQ / 2) : ℂ) * (1 + ee * Complex.I)) ^ 2 = Complex.I * (ee * QQ) ∧
      0 < ((Real.sqrt (QQ / 2) : ℂ) * (1 + ee * Complex.I)).re := by
  have h1 : ((Real.sqrt (QQ / 2) : ℝ) : ℂ) ^ 2 = QQ / 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have h2 : (ee : ℂ) ^ 2 = 1 := by rcases hee with rfl | rfl <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [mul_pow, h1]
    linear_combination ((QQ : ℂ) / 2) * Complex.I ^ 2 * h2 + ((QQ : ℂ) / 2) * Complex.I_sq
  · have h3 : 0 < Real.sqrt (QQ / 2) := Real.sqrt_pos.2 (by positivity)
    simpa using h3

/-- **Theorem 5(b), sharpness of the rate.** For either sign `ε` there are modes `y_Q` (with `m = 1`) for
the constant detunings `q = ε Q`, `Q > 0`, for which the logarithm of
`‖y_Q(rd)‖ ‖∂_r y_Q(rd)‖ / ‖y_Q(Ro)‖²` divided by `√(2Q) (Ro - rd)` tends to `1` as `Q → ∞`. -/
theorem theorem_5_b_sharp {rd Ro : ℝ} (hd : 0 < rd) (hR : rd < Ro) {ee : ℝ} (hee : ee = 1 ∨ ee = -1) :
    ∃ YY Y1 : ℝ → ℝ → L2S,
      (∀ QQ, 0 < QQ → ∃ Y2 Lap ext : ℝ → L2S, ∃ Yh : ℕ → L2S,
        SkinMode rd Ro 1 (fun _ _ => ee * QQ) (YY QQ) (Y1 QQ) Y2 Lap Yh ext) ∧
      Tendsto (fun QQ : ℝ => Real.log (‖YY QQ rd‖ * ‖Y1 QQ rd‖ / ‖YY QQ Ro‖ ^ 2)
        / (Real.sqrt (2 * QQ) * (Ro - rd))) atTop (𝓝 1) := by
  let kk : ℝ → ℂ := fun QQ => (Real.sqrt (QQ / 2) : ℂ) * (1 + ee * Complex.I)
  have hk : ∀ QQ, 0 < QQ → kk QQ ^ 2 = Complex.I * (ee * QQ) ∧ 0 < (kk QQ).re :=
    fun QQ hQ => sqrt_detuning hee hQ
  refine ⟨fun QQ rr => sharpProfile (kk QQ) Ro rr • harmonicOne,
    fun QQ rr => deriv (fun ss : ℝ => sharpProfile (kk QQ) Ro ss) rr • harmonicOne, fun QQ hQ => ?_,
    sharp_rate hd hR hee kk hk⟩
  have h0 : kk QQ ≠ 0 := fun h1 => by
    have := (hk QQ hQ).2
    rw [h1] at this
    simp at this
  exact sharp_isSkinMode hd hR (q0 := ee * QQ) (by rw [(hk QQ hQ).1]; push_cast; ring) h0

end DynamoLaws.Paper
