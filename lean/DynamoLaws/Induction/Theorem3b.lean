-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.Toroidal
public import DynamoLaws.Induction.DirichletPositive

/-!
# Theorem 3(b): the ceiling of the axisymmetric toroidal energy
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal NNReal

variable {mu0 eta : ℝ} {Om : Set E3} {uu BB dB EE JJ : ℝ → E3 → E3} {gg dg WW : ℝ → E3 → ℝ}
  {GW : ℝ → E3 → E3} {Sr : ℝ → E3 → ℝ}

theorem le_of_toroidal_core {eta la sm : ℝ} (he : 0 < eta) (hl : 0 < la) {LT LF : ℝ≥0∞}
    (h : ENNReal.ofReal (eta ^ 2 * la ^ 2) * LT ≤ ENNReal.ofReal (sm ^ 2) * LF) :
    LT ≤ ENNReal.ofReal (sm ^ 2 / (eta ^ 2 * la ^ 2)) * LF := by
  have hp : 0 < eta ^ 2 * la ^ 2 := by positivity
  have h1 : ENNReal.ofReal (eta ^ 2 * la ^ 2) ≠ 0 := by rwa [Ne, ENNReal.ofReal_eq_zero, not_le]
  rw [ENNReal.ofReal_div_of_pos hp, mul_comm, ENNReal.div_eq_inv_mul, ← mul_assoc]
  calc LT = (ENNReal.ofReal (eta ^ 2 * la ^ 2))⁻¹ * (ENNReal.ofReal (eta ^ 2 * la ^ 2) * LT) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h1 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (eta ^ 2 * la ^ 2))⁻¹ * (ENNReal.ofReal (sm ^ 2) * LF) := by gcongr
    _ = _ := by ring

/-- **Theorem 3(b), equation (toroidal_ceil).** Without toroidal induction by the non-axisymmetric
fields and with `sup_t ‖g‖_{L²(Ω)} < ∞`:
`⟨E_T^ax⟩ ≤ s_max²/(η² λ_D(Ω)²) ⟨‖∇Ω_rot‖²_{L^∞(Ω)} E_P^ax⟩` in `[0, ∞]`. -/
theorem theorem_3b_ceiling (hTa : TalentiInequality) (hne : Om.Nonempty)
    (hS : ToroidalDynamo mu0 eta Om uu BB dB EE JJ gg dg WW GW Sr) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, gg tt xx ^ 2 ≤ CC)
    (hSr : ∀ᵐ tt, 0 < tt → ∀ᵐ xx ∂(volume : Measure E3).restrict Om, Sr tt xx = 0) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LT LR : ℝ≥0∞}
    (hLT : HasTimeAverage Tk (fun tt => ENNReal.ofReal (toroidalEnergy mu0 Om (gg tt))) LT)
    (hLR : HasTimeAverage Tk (fun tt => eLpNorm (GW tt) ∞ (volume.restrict Om) ^ 2
      * ENNReal.ofReal (magneticEnergy mu0 (meridional (axMeanField (BB tt))))) LR) :
    LT ≤ ENNReal.ofReal (axisRadius Om ^ 2 / (eta ^ 2 * dirichletEigenvalue Om ^ 2)) * LR :=
  le_of_toroidal_core hS.eta_pos (dirichletEigenvalue_pos hTa hS.isOpen hS.bounded hne)
    (toroidal_core hS hbd hSr hT (.of_forall fun _ _ => Or.inl le_rfl) hLT hLR)

/-- **Theorem 3(b), factored form.** With `M = sup_t ‖∇Ω_rot‖_{L^∞(Ω)} < ∞`:
`⟨E_T^ax⟩ ≤ s_max² M²/(η² λ_D(Ω)²) ⟨E_P^ax⟩`. For `M = 0` this says `⟨E_T^ax⟩ = 0`. -/
theorem theorem_3b_factored (hTa : TalentiInequality) (hne : Om.Nonempty)
    (hS : ToroidalDynamo mu0 eta Om uu BB dB EE JJ gg dg WW GW Sr) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, gg tt xx ^ 2 ≤ CC)
    (hSr : ∀ᵐ tt, 0 < tt → ∀ᵐ xx ∂(volume : Measure E3).restrict Om, Sr tt xx = 0) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LT LE : ℝ≥0∞}
    (hLT : HasTimeAverage Tk (fun tt => ENNReal.ofReal (toroidalEnergy mu0 Om (gg tt))) LT)
    (hLE : HasTimeAverage Tk (fun tt =>
      ENNReal.ofReal (magneticEnergy mu0 (meridional (axMeanField (BB tt))))) LE)
    (hM : essSup (fun tt => eLpNorm (GW tt) ∞ (volume.restrict Om)) (volume.restrict (Ioi 0)) ≠ ∞) :
    LT ≤ ENNReal.ofReal (axisRadius Om ^ 2 / (eta ^ 2 * dirichletEigenvalue Om ^ 2))
      * (essSup (fun tt => eLpNorm (GW tt) ∞ (volume.restrict Om)) (volume.restrict (Ioi 0)) ^ 2 * LE) := by
  refine le_of_toroidal_core hS.eta_pos (dirichletEigenvalue_pos hTa hS.isOpen hS.bounded hne)
    (toroidal_core hS hbd hSr hT ?_ hLT (hLE.const_mul (ENNReal.pow_ne_top hM)))
  have h1 : ∀ᵐ tt ∂(volume : Measure ℝ).restrict (Ioi 0), eLpNorm (GW tt) ∞ (volume.restrict Om)
      ≤ essSup (fun tt => eLpNorm (GW tt) ∞ (volume.restrict Om)) (volume.restrict (Ioi 0)) :=
    ENNReal.ae_le_essSup _
  rw [ae_restrict_iff' measurableSet_Ioi] at h1
  filter_upwards [h1] with tt h2 ht
  left
  gcongr
  exact h2 ht

/-- **Theorem 3(b), no poloidal field.** If `B̄_P(·,t) = 0` almost everywhere in `Ω` for almost every `t`,
then `⟨E_T^ax⟩ = 0`, whatever the angular velocity is. -/
theorem theorem_3b_no_poloidal (hTa : TalentiInequality) (hne : Om.Nonempty)
    (hS : ToroidalDynamo mu0 eta Om uu BB dB EE JJ gg dg WW GW Sr) {CC : ℝ}
    (hbd : ∀ tt, 0 ≤ tt → ∫ xx in Om, gg tt xx ^ 2 ≤ CC)
    (hSr : ∀ᵐ tt, 0 < tt → ∀ᵐ xx ∂(volume : Measure E3).restrict Om, Sr tt xx = 0)
    (hB : ∀ᵐ tt, 0 < tt → ∀ᵐ xx ∂(volume : Measure E3).restrict Om,
      meridional (axMeanField (BB tt)) xx = 0) {Tk : ℕ → ℝ}
    (hT : Tendsto Tk atTop atTop) {LT : ℝ≥0∞}
    (hLT : HasTimeAverage Tk (fun tt => ENNReal.ofReal (toroidalEnergy mu0 Om (gg tt))) LT) : LT = 0 := by
  have h0 : HasTimeAverage Tk (fun _ => 0) 0 := by
    unfold HasTimeAverage; simp
  have h1 := le_of_toroidal_core hS.eta_pos (dirichletEigenvalue_pos hTa hS.isOpen hS.bounded hne)
    (toroidal_core hS hbd hSr hT (hB.mono fun tt h ht => Or.inr (h ht)) hLT h0)
  simpa using h1

end DynamoLaws
