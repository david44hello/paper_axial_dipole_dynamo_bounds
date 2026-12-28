-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.FluxAmpere
public import DynamoLaws.Induction.FluxFaraday
public import DynamoLaws.Induction.RadialIdentity

/-!
# Theorem 1: the poloidal-flux identity
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient NNReal

theorem continuous_azimuthal : Continuous azimuthal :=
  continuous_cross_fields continuous_const continuous_id

theorem gradient_poloidalFlux {BB : E3 → E3} (hB : Continuous BB)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪BB xx, ∇ ph xx⟫ = 0)
    (xx : E3) : ∇ (poloidalFlux BB) xx = cross (azimuthal xx) (axMeanField BB xx) :=
  (hasGradientAt_poloidalFlux hB hg xx).gradient

theorem contDiff_poloidalFlux {BB : E3 → E3} (hB : Continuous BB)
    (hg : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph → ∫ xx, ⟪BB xx, ∇ ph xx⟫ = 0) :
    ContDiff ℝ 1 (poloidalFlux BB) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun xx => (hasGradientAt_poloidalFlux hB hg xx).differentiableAt, ?_⟩
  have h1 : fderiv ℝ (poloidalFlux BB)
      = fun xx => InnerProductSpace.toDual ℝ E3 (cross (azimuthal xx) (axMeanField BB xx)) := by
    funext xx
    exact (hasGradientAt_poloidalFlux hB hg xx).hasFDerivAt.fderiv
  rw [h1]
  exact (InnerProductSpace.toDual ℝ E3).continuous.comp
    (continuous_cross_fields continuous_azimuthal (continuous_axMeanField hB))

theorem inner_cross_swap (aa bb cc : E3) : ⟪cross aa bb, cc⟫ = -⟪aa, cross cc bb⟫ := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  ring

theorem cross_zero_left (bb : E3) : cross 0 bb = 0 := by
  ext ii; fin_cases ii <;> simp [cross]

theorem cross_sub_left (aa bb cc : E3) : cross (aa - bb) cc = cross aa cc - cross bb cc := by
  ext ii; fin_cases ii <;> simp [cross] <;> ring

theorem cross_sub_right (aa bb cc : E3) : cross aa (bb - cc) = cross aa bb - cross aa cc := by
  ext ii; fin_cases ii <;> simp [cross] <;> ring

/-- **Theorem 1, equation (cowling_id), at one instant.** For uniform `η` on an axisymmetric
conductor, a velocity whose non-axisymmetric part `u' = u - ū` is supported in `Omd`, and the flux
function `ψ` of `B`: `∫_Ω ψ ∂ₜψ + η ∫_{ℝ³} |∇ψ|² = ∫_{Ω_d} s ψ (u'_⊥ × B'_⊥)_φ`. Here
`s (a × b)_φ = (a × b)·k` with `k = e_z × x`, which involves only the meridional components of `a`
and `b`. The axisymmetric flow does not occur. -/
theorem cowling_identity_at {mu0 eta : ℝ} {Om Omfl Omd : Set E3} (hO : MeasurableSet Om)
    (hb : Bornology.IsBounded Om) (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om)
    (hfl : Omfl ⊆ Om) (hd : Omd ⊆ Om) {uu BB dB EE JJ : E3 → E3}
    (hS : InductionAt mu0 Om Omfl (fun _ => eta) uu BB dB EE JJ)
    (hsupp : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, xx ∉ Omd → uu xx = axMeanField uu xx) :
    (∫ xx in Om, poloidalFlux BB xx * poloidalFlux dB xx)
        + eta * ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2
      = ∫ xx in Omd, poloidalFlux BB xx
          * ⟪cross (uu xx - axMeanField uu xx) (BB xx - axMeanField BB xx), azimuthal xx⟫ := by
  have hB := hS.field_cont
  have hg := hS.field.gauss
  set ps := poloidalFlux BB with hps
  have hpc : ContDiff ℝ 1 ps := contDiff_poloidalFlux hB hg
  have hrot : ∀ tt : ℝ, ∀ xx, ps (rotZ tt xx) = ps xx := poloidalFlux_rotZ BB
  have hMc := continuous_axMeanField hB
  have hJi := integrableOn_of_memLp_two hb hS.current
  have hui := integrableOn_of_memLp_two hb hS.velocity
  obtain ⟨-, h1⟩ := integral_flux_rate hO hb hax hS.rate_int hS.electric_int hS.faraday hpc.continuous hrot
  obtain ⟨-, h2⟩ := integral_gradient_poloidalFlux_sq hB hS.field_decay hS.field hO hb hJi
  obtain ⟨hUm, h3⟩ := integral_axMean_cross hO hb hax hpc.continuous hrot hui hB
  -- all integrands have the form `⟪L² field, continuous field⟫`
  have hform : ∀ (UU VV : E3 → E3) xx, ps xx * ⟪cross (UU xx) (VV xx), azimuthal xx⟫
      = -⟪UU xx, ps xx • cross (azimuthal xx) (VV xx)⟫ := by
    intro UU VV xx
    rw [inner_cross_swap, real_inner_smul_right]; ring
  have hint : ∀ {UU VV : E3 → E3}, IntegrableOn UU Om → Continuous VV →
      IntegrableOn (fun xx => ps xx * ⟪cross (UU xx) (VV xx), azimuthal xx⟫) Om := by
    intro UU VV hU hV
    simp only [hform]
    exact (integrableOn_inner_continuous hb hO hU
      (hpc.continuous.smul (continuous_cross_fields continuous_azimuthal hV))).neg
  have hIJ : IntegrableOn (fun xx => ps xx * ⟪JJ xx, azimuthal xx⟫) Om := by
    have := integrableOn_inner_continuous hb hO hJi (hpc.continuous.smul continuous_azimuthal)
    refine this.congr (.of_forall fun xx => ?_)
    change ⟪JJ xx, ps xx • azimuthal xx⟫ = _
    rw [real_inner_smul_right]
  have h4 : ∫ xx in Om, ps xx * ⟪EE xx, azimuthal xx⟫
      = mu0 * eta * (∫ xx in Om, ps xx * ⟪JJ xx, azimuthal xx⟫)
        - ∫ xx in Om, ps xx * ⟪cross (uu xx) (BB xx), azimuthal xx⟫ := by
    rw [← integral_const_mul, ← integral_sub (hIJ.const_mul _) (hint hui hB)]
    apply integral_congr_ae
    filter_upwards [hS.ohm] with xx hx
    rw [hx, inner_sub_left, real_inner_smul_left]; ring
  -- transport of `ψ` by the full flow
  have hgsq : ∀ xx, ∇ (fun yy => ps yy ^ 2) xx = (2 * ps xx) • ∇ ps xx := by
    intro xx
    have hd := (hpc.differentiable one_ne_zero xx).hasGradientAt
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt] at hd ⊢
    have := hd.pow 2
    convert this using 1
    ext yy
    simp [real_inner_smul_left]
  have h5 : ∫ xx in Om, ps xx * ⟪cross (uu xx) (axMeanField BB xx), azimuthal xx⟫ = 0 := by
    have h6 := hS.incompressible _ (hpc.pow 2)
    have h7 : ∫ xx in Om, ⟪uu xx, ∇ (fun yy => ps yy ^ 2) xx⟫ = 0 := by
      rw [← h6]
      apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hO.nullMeasurableSet hfl
      filter_upwards [(ae_restrict_iff' hO).1 hS.solid] with xx hx hd
      rw [hx hd.1 hd.2, inner_zero_left]
    have h8 : ∫ xx in Om, ps xx * ⟪cross (uu xx) (axMeanField BB xx), azimuthal xx⟫
        = -(1 / 2) * ∫ xx in Om, ⟪uu xx, ∇ (fun yy => ps yy ^ 2) xx⟫ := by
      rw [← integral_const_mul]
      congr 1; ext xx
      rw [hform, hgsq, hps, gradient_poloidalFlux hB hg, real_inner_smul_right, real_inner_smul_right]
      ring
    rw [h8, h7, mul_zero]
  have h9 : ∫ xx in Om, ps xx * ⟪cross (uu xx) (BB xx), azimuthal xx⟫
      = ∫ xx in Om, ps xx * ⟪cross (uu xx - axMeanField uu xx) (BB xx - axMeanField BB xx),
          azimuthal xx⟫ := by
    have e1 : ∫ xx in Om, ps xx * ⟪cross (uu xx - axMeanField uu xx) (BB xx - axMeanField BB xx),
          azimuthal xx⟫
        = ((∫ xx in Om, ps xx * ⟪cross (uu xx) (BB xx), azimuthal xx⟫)
            - ∫ xx in Om, ps xx * ⟪cross (uu xx) (axMeanField BB xx), azimuthal xx⟫)
          - ∫ xx in Om, ps xx * ⟪cross (axMeanField uu xx) (BB xx - axMeanField BB xx),
              azimuthal xx⟫ := by
      have i3 : IntegrableOn (fun xx => ps xx * ⟪cross (axMeanField uu xx)
          (BB xx - axMeanField BB xx), azimuthal xx⟫) Om := hint hUm (hB.sub hMc)
      rw [← integral_sub (hint hui hB) (hint hui hMc),
        ← integral_sub ((hint hui hB).fun_sub (hint hui hMc)) i3]
      congr 1; ext xx
      rw [cross_sub_left, inner_sub_left, cross_sub_right (uu xx), inner_sub_left]
      ring
    rw [e1, h5, h3]; ring
  have h10 : ∫ xx in Omd, ps xx * ⟪cross (uu xx - axMeanField uu xx) (BB xx - axMeanField BB xx),
        azimuthal xx⟫
      = ∫ xx in Om, ps xx * ⟪cross (uu xx - axMeanField uu xx) (BB xx - axMeanField BB xx),
          azimuthal xx⟫ := by
    symm
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hO.nullMeasurableSet hd
    filter_upwards [(ae_restrict_iff' hO).1 hsupp] with xx hx hd
    rw [← hx hd.1 hd.2, sub_self, cross_zero_left, inner_zero_left, mul_zero]
  rw [h10, ← h9, h1, h4, h2]
  ring

end DynamoLaws
