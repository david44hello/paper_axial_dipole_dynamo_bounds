-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Gubbins.Zonal
public import DynamoLaws.Gubbins.Law3D

/-!
# Theorem 2(c): zonal attainment on axisymmetric conductors
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology Matrix
open scoped ContDiff RealInnerProductSpace Gradient

variable {Om : Set E3} {sg : E3 → ℝ}

/-- An identity `∫_Ω F·∇φ = 0` for all continuously differentiable `φ` extends to the closure
`∇H¹(Ω)` of the gradients. -/
theorem integral_inner_gradSpace {FF : E3 → E3} (hF : MemLp FF 2 (volume.restrict Om))
    (h0 : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → ∫ xx in Om, ⟪FF xx, ∇ ph xx⟫ = 0) {vv : L2V Om}
    (hv : vv ∈ gradSpace Om) : ∫ xx in Om, ⟪FF xx, vv xx⟫ = 0 := by
  have h1 : ∀ uu : L2V Om, ⟪hF.toLp FF, uu⟫ = ∫ xx in Om, ⟪FF xx, uu xx⟫ := by
    intro uu
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with xx hx
    rw [hx]
  have h2 : gradSpace Om ≤ (ℝ ∙ hF.toLp FF)ᗮ := by
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
    rintro gg ⟨ph, hph, he⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, h1, ← h0 ph hph]
    apply integral_congr_ae
    filter_upwards [he] with xx hx
    rw [hx]
  rw [← h1]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h2 hv)

/-- **Theorem 2(c), zonal modes.** On an axisymmetric conductor with axisymmetric conductivity
`0 < σmin ≤ σ ≤ σmax` the Neumann gradient of every zonal multipole vanishes, so that
`M_proj = M` on all pairs of zonal modes. -/
theorem theorem_2c_zonal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {mu0 aa : ℝ}
    (hmu : 0 < mu0) (ha : 0 < aa) (SS : MultipoleFamily ι) (hO : IsOpen Om) (hne : Om.Nonempty)
    (hb : Bornology.IsBounded Om) (hsm : Measurable sg) (hs0 : ∀ xx, 0 ≤ sg xx) {smin smax : ℝ}
    (hmin : 0 < smin) (hlo : ∀ xx ∈ Om, smin ≤ sg xx) (hhi : ∀ xx ∈ Om, sg xx ≤ smax)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om)
    (hsax : ∀ tt : ℝ, ∀ xx, sg (rotZ tt xx) = sg xx) {GG : ι → L2V Om}
    (hG : ∀ al, IsNeumannGradient Om sg (toroidal (SS.poly al)) (GG al)) :
    (∀ al, (∀ tt : ℝ, ∀ xx, realPoly (SS.poly al) (rotZ tt xx) = realPoly (SS.poly al) xx) →
      GG al = 0) ∧
    ∀ al be, (∀ tt : ℝ, ∀ xx, realPoly (SS.poly al) (rotZ tt xx) = realPoly (SS.poly al) xx) →
      (∀ tt : ℝ, ∀ xx, realPoly (SS.poly be) (rotZ tt xx) = realPoly (SS.poly be) xx) →
      gramProj mu0 aa Om sg SS GG al be = gramMatrix mu0 aa Om sg SS al be := by
  have hOm := hO.measurableSet
  have hsb : ∀ xx ∈ Om, |sg xx| ≤ smax := fun xx hx => by
    rw [abs_of_nonneg (hs0 xx)]; exact hhi xx hx
  have hz : ∀ al, (∀ tt : ℝ, ∀ xx, realPoly (SS.poly al) (rotZ tt xx) = realPoly (SS.poly al) xx) →
      GG al = 0 := by
    intro al hzon
    have hF : MemLp (fun xx => sg xx • toroidal (SS.poly al) xx) 2 (volume.restrict Om) := by
      refine ((memLp_toroidal hb (SS.poly al)).const_smul smax).mono
        (hsm.aestronglyMeasurable.smul (continuous_toroidal _).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hOm] with xx hx
      simp only [Pi.smul_apply, norm_smul]
      gcongr
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hsb xx hx).trans (le_abs_self _)
    have h0 : IsNeumannGradient Om sg (toroidal (SS.poly al)) (0 : L2V Om) := by
      refine ⟨Submodule.zero_mem _, fun vv hv => ?_⟩
      have h1 := integral_inner_gradSpace hF (fun ph hph =>
        integral_zonal_toroidal_gradient hOm hax hb hsm hsb hsax hzon hph) hv
      rw [← h1]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero E3 2 ((volume : Measure E3).restrict Om)] with xx hx
      rw [hx, Pi.zero_apply, sub_zero, real_inner_smul_left]
    exact ((theorem_2b hmu ha SS hO hne hb hsm hs0 hmin hlo hhi).1 al).unique (hG al) h0
  refine ⟨hz, fun al be hal hbe => ?_⟩
  unfold gramProj gramMatrix
  congr 1
  rw [hz al hal, hz be hbe]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero E3 2 ((volume : Measure E3).restrict Om)] with xx hx
  rw [hx, Pi.zero_apply, sub_zero, sub_zero]

end DynamoLaws
