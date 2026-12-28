-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Basic
public import DynamoLaws.Gubbins.Law3D
public import DynamoLaws.Gubbins.Radial
public import DynamoLaws.Gubbins.SphereIntegral

/-!
# Theorem 2(a): the closed-form quadrature for a radial conductivity in `L²`
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Gradient

theorem isBounded_shell (ri ro : ℝ) : Bornology.IsBounded (shell ri ro) :=
  Metric.isBounded_ball.subset (s := shell ri ro) (t := Metric.ball 0 ro)
    fun xx hx => by rw [mem_ball_zero_iff]; exact hx.1

theorem isOpen_shell (ri ro : ℝ) : IsOpen (shell ri ro) := by
  have h1 : IsOpen {xx : E3 | ‖xx‖ < ro} := isOpen_lt continuous_norm continuous_const
  have h2 : IsOpen {xx : E3 | ri < ‖xx‖ ∨ ri = 0} := by
    by_cases h : ri = 0
    · simp only [h, or_true]; exact isOpen_univ
    · simp only [h, or_false]; exact isOpen_lt continuous_const continuous_norm
  exact h1.inter h2

/-- The toroidal field of a homogeneous polynomial of degree `l` is homogeneous of degree `l`. -/
theorem toroidal_smul {ll : ℕ} {pp : MvPolynomial (Fin 3) ℝ} (hp : pp.IsHomogeneous ll)
    (hl : 1 ≤ ll) (rr : ℝ) (xx : E3) : toroidal pp (rr • xx) = rr ^ ll • toroidal pp xx := by
  have h1 : ∇ (realPoly pp) (rr • xx) = rr ^ (ll - 1) • ∇ (realPoly pp) xx := by
    ext ii
    rw [PiLp.smul_apply, gradient_realPoly, gradient_realPoly, smul_eq_mul]
    exact (hp.pderiv (i := ii)).eval_smul rr fun jj => xx jj
  have h2 : rr ^ ll = rr ^ (ll - 1) * rr := by
    rw [← pow_succ, Nat.sub_add_cancel hl]
  rw [toroidal, h1, toroidal, h2]
  ext ii
  fin_cases ii <;> simp [cross] <;> ring

variable {ri ro : ℝ} {sg : ℝ → ℝ}

theorem finite_shell (ri ro : ℝ) : IsFiniteMeasure ((volume : Measure E3).restrict (shell ri ro)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_shell ri ro).measure_lt_top⟩

theorem bounded_on_shell {FF : Type*} [NormedAddCommGroup FF] {ff : E3 → FF} (hf : Continuous ff)
    (ri ro : ℝ) : ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ᵐ xx ∂(volume : Measure E3).restrict (shell ri ro), ‖ff xx‖ ≤ CC := by
  obtain ⟨CC, hC⟩ := (isBounded_shell ri ro).isCompact_closure.exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max CC 0, le_max_right _ _, ?_⟩
  filter_upwards [ae_restrict_mem (isOpen_shell ri ro).measurableSet] with xx hx
  exact (hC xx (subset_closure hx)).trans (le_max_left _ _)

theorem integrable_radial_mul
    (hL : MemLp (fun xx : E3 => sg ‖xx‖) 2 (volume.restrict (shell ri ro))) {ff : E3 → ℝ}
    (hf : Continuous ff) : IntegrableOn (fun xx => sg ‖xx‖ * ff xx) (shell ri ro) := by
  have := finite_shell ri ro
  obtain ⟨CC, -, hC⟩ := bounded_on_shell hf ri ro
  exact (hL.integrable one_le_two).mul_bdd hf.aestronglyMeasurable hC

/-- The weighted moments of the toroidal fields over a shell. -/
theorem integral_shell_toroidal {ι : Type*} [DecidableEq ι] (SS : MultipoleFamily ι) (hi : 0 ≤ ri)
    (hio : ri < ro) (hL : MemLp (fun xx : E3 => sg ‖xx‖) 2 (volume.restrict (shell ri ro)))
    (al be : ι) :
    ∫ xx in shell ri ro, sg ‖xx‖ * ⟪toroidal (SS.poly al) xx, toroidal (SS.poly be) xx⟫
      = if al = be then 4 * Real.pi * SS.deg al * (SS.deg al + 1) / (2 * SS.deg al + 1)
          * ∫ rr in ri..ro, sg rr * rr ^ (2 * SS.deg al + 2) else 0 := by
  have hcont : Continuous fun xx => ⟪toroidal (SS.poly al) xx, toroidal (SS.poly be) xx⟫ :=
    (continuous_toroidal _).inner (continuous_toroidal _)
  rw [integral_shell hi hio (integrable_radial_mul hL hcont)]
  have hsph : ∫ ww : S2, ⟪toroidal (SS.poly al) (ww : E3), toroidal (SS.poly be) (ww : E3)⟫
      ∂sphereMeasure = if al = be then 4 * Real.pi * SS.deg al * (SS.deg al + 1)
        / (2 * SS.deg al + 1) else 0 := by
    by_cases hd : SS.deg al = SS.deg be
    · have h1 := integral_sphere_toroidal (SS.homogeneous al) (hd ▸ SS.homogeneous be)
        (SS.harmonic al) (SS.harmonic be)
      refine Eq.trans h1 ?_
      split_ifs with hab
      · subst hab; rw [SS.norm_self]; ring
      · rw [SS.orthogonal al be hab, mul_zero]
    · have hab : al ≠ be := fun h => hd (h ▸ rfl)
      rw [ite_eq_right hab]
      exact integral_sphere_toroidal_of_ne hd (SS.homogeneous al) (SS.homogeneous be)
        (SS.harmonic al) (SS.harmonic be)
  have hin : ∀ rr ∈ uIoc ri ro, rr ^ 2 * ∫ ww : S2, sg ‖rr • (ww : E3)‖
        * ⟪toroidal (SS.poly al) (rr • (ww : E3)), toroidal (SS.poly be) (rr • (ww : E3))⟫
          ∂sphereMeasure
      = (if al = be then 4 * Real.pi * SS.deg al * (SS.deg al + 1) / (2 * SS.deg al + 1) else 0)
        * (sg rr * rr ^ (SS.deg al + SS.deg be + 2)) := by
    intro rr hr
    rw [uIoc_of_le hio.le] at hr
    have hr0 : 0 < rr := hi.trans_lt hr.1
    have h1 : ∀ ww : S2, sg ‖rr • (ww : E3)‖
        * ⟪toroidal (SS.poly al) (rr • (ww : E3)), toroidal (SS.poly be) (rr • (ww : E3))⟫
        = (sg rr * (rr ^ SS.deg al * rr ^ SS.deg be))
          * ⟪toroidal (SS.poly al) (ww : E3), toroidal (SS.poly be) (ww : E3)⟫ := by
      intro ww
      have hn : ‖rr • (ww : E3)‖ = rr := by
        rw [norm_smul, norm_eq_of_mem_sphere ww, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
      rw [hn, toroidal_smul (SS.homogeneous al) (SS.deg_pos al),
        toroidal_smul (SS.homogeneous be) (SS.deg_pos be), real_inner_smul_left,
        real_inner_smul_right]
      ring
    simp only [h1]
    rw [integral_const_mul, hsph, pow_add, pow_add]; ring
  rw [intervalIntegral.integral_congr_ae (.of_forall hin), intervalIntegral.integral_const_mul]
  split_ifs with hab
  · subst hab
    congr 2; ext rr; congr 2; ring
  · rw [zero_mul]

/-- **Theorem 2(a).** For a radial conductivity `σ ≥ 0` in `L²` of the shell with positive moments
`∫ σ r^{2ℓ+2} dr`, the minimal Ohmic dissipation is given by the closed-form quadrature, and it is
attained by exactly one current, `σ(r) ∑ λ_α w_α`. -/
theorem theorem_2a {ι : Type*} [Fintype ι] {mu0 aa : ℝ} (hmu : 0 < mu0) (ha : 0 < aa)
    (SS : MultipoleFamily ι) (hi : 0 ≤ ri) (hio : ri < ro) (hsm : Measurable sg)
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
          JJ = J0 := by
  classical
  have hfin := finite_shell ri ro
  set mom : ι → ℝ := fun al => ∫ rr in ri..ro, sg rr * rr ^ (2 * SS.deg al + 2) with hmomdef
  set NN : ι → ℝ := fun al => 4 * Real.pi * SS.deg al * (SS.deg al + 1) / (2 * SS.deg al + 1)
    * mom al with hNN
  have hdeg : ∀ al, (0 : ℝ) < SS.deg al := fun al => by exact_mod_cast SS.deg_pos al
  have hNpos : ∀ al, 0 < NN al := fun al => by
    have h1 := hdeg al
    have h2 := hmom al
    simp only [hNN]; positivity
  set lam : ι → ℝ := fun al => kappa mu0 aa (SS.deg al) * gg al / NN al with hlam
  set WW : E3 → E3 := fun xx => ∑ al, lam al • toroidal (SS.poly al) xx with hWW
  have hWc : Continuous WW :=
    continuous_finsetSum _ fun al _ => (continuous_toroidal (SS.poly al)).fun_const_smul (lam al)
  set VV : ℝ := 4 * Real.pi / mu0 ^ 2 * ∑ al, ((SS.deg al : ℝ) + 1) * (2 * SS.deg al + 1)
    / SS.deg al * (aa ^ (2 * SS.deg al + 4) / mom al) * gg al ^ 2 with hVV
  have hgram := integral_shell_toroidal SS hi hio hL
  -- moments of the optimal current
  have hWw : ∀ be, ∫ xx in shell ri ro, sg ‖xx‖ * ⟪WW xx, toroidal (SS.poly be) xx⟫
      = kappa mu0 aa (SS.deg be) * gg be := by
    intro be
    have h1 : ∀ xx, sg ‖xx‖ * ⟪WW xx, toroidal (SS.poly be) xx⟫
        = ∑ al, lam al * (sg ‖xx‖ * ⟪toroidal (SS.poly al) xx, toroidal (SS.poly be) xx⟫) := by
      intro xx
      simp only [hWW, sum_inner, real_inner_smul_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun al _ => by ring
    simp only [h1]
    rw [integral_finsetSum _ fun al _ => (integrable_radial_mul hL
      ((continuous_toroidal _).inner (continuous_toroidal _))).const_mul _]
    simp only [integral_const_mul, hgram]
    rw [Finset.sum_eq_single be]
    · rw [ite_eq_left rfl]
      change lam be * NN be = _
      simp only [hlam]
      exact div_mul_cancel₀ _ (hNpos be).ne'
    · intro al _ hab; rw [ite_eq_right hab, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hVsum : ∑ al, lam al * (kappa mu0 aa (SS.deg al) * gg al) = VV := by
    rw [hVV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun al _ => ?_
    have h1 := hdeg al
    have h2 : 0 < mom al := hmom al
    simp only [hlam, hNN, kappa]
    have h3 : (0 : ℝ) < 2 * SS.deg al + 1 := by positivity
    have h4 : aa ^ (2 * SS.deg al + 4) = aa ^ (SS.deg al + 2) * aa ^ (SS.deg al + 2) := by
      rw [← pow_add]; congr 1; ring
    rw [h4]
    field_simp
  have hWint : IntegrableOn (fun xx => sg ‖xx‖ * ‖WW xx‖ ^ 2) (shell ri ro) :=
    integrable_radial_mul hL (hWc.norm.pow 2)
  have hWval : ∫ xx in shell ri ro, sg ‖xx‖ * ‖WW xx‖ ^ 2 = VV := by
    have h1 : ∀ xx, sg ‖xx‖ * ‖WW xx‖ ^ 2
        = ∑ al, lam al * (sg ‖xx‖ * ⟪WW xx, toroidal (SS.poly al) xx⟫) := by
      intro xx
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rw [hWW]; simp only [inner_sum, real_inner_smul_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun al _ => by ring
    simp only [h1]
    rw [integral_finsetSum _ fun al _ => (integrable_radial_mul hL
      (hWc.inner (continuous_toroidal _))).const_mul _]
    simp only [integral_const_mul, hWw, hVsum]
  -- the optimal current as an element of `L²`
  have hJmem : MemLp (fun xx => sg ‖xx‖ • WW xx) 2 (volume.restrict (shell ri ro)) := by
    obtain ⟨CC, hC0, hC⟩ := bounded_on_shell hWc ri ro
    refine (hL.const_mul CC).mono
      ((hsm.comp measurable_norm).aestronglyMeasurable.smul hWc.aestronglyMeasurable) ?_
    filter_upwards [hC] with xx hx
    rw [norm_smul, norm_mul, Real.norm_eq_abs CC, abs_of_nonneg hC0, mul_comm]
    gcongr
  set J0 : L2V (shell ri ro) := hJmem.toLp _ with hJ0
  have hJ0c : J0 =ᵐ[volume.restrict (shell ri ro)] fun xx => sg ‖xx‖ • WW xx := hJmem.coeFn_toLp
  have hsol : J0 ∈ solenoidal (shell ri ro) := by
    rw [mem_solenoidal_iff (isBounded_shell ri ro)]
    intro ph hph
    have h1 : ∀ al, IntegrableOn (fun xx => ⟪sg ‖xx‖ • toroidal (SS.poly al) xx, ∇ ph xx⟫)
        (shell ri ro) := by
      intro al
      simp only [real_inner_smul_left]
      exact integrable_radial_mul hL ((continuous_toroidal _).inner (continuous_gradient hph))
    have h2 : ∫ xx in shell ri ro, ⟪J0 xx, ∇ ph xx⟫
        = ∫ xx in shell ri ro, ∑ al, lam al * ⟪sg ‖xx‖ • toroidal (SS.poly al) xx, ∇ ph xx⟫ := by
      apply integral_congr_ae
      filter_upwards [hJ0c] with xx a1
      rw [a1]
      simp only [hWW, Finset.smul_sum, sum_inner, real_inner_smul_left]
      exact Finset.sum_congr rfl fun al _ => by ring
    rw [h2, integral_finsetSum _ fun al _ => (h1 al).const_mul _]
    apply Finset.sum_eq_zero
    intro al _
    rw [integral_const_mul, integral_radial_toroidal_gradient hi hio
      (hL.integrable one_le_two) _ hph, mul_zero]
  have hJadm : J0 ∈ admissible mu0 aa (shell ri ro) SS gg := by
    refine ⟨hsol, fun al => ?_⟩
    rw [← hWw al]
    apply integral_congr_ae
    filter_upwards [hJ0c] with xx h
    rw [h, real_inner_smul_left]
  have hs0' : ∀ xx : E3, 0 ≤ sg ‖xx‖ := fun xx => hs0 _
  have hatt : ohmic (shell ri ro) (fun xx => sg ‖xx‖) J0 = ENNReal.ofReal VV := by
    rw [← hWval, ← ohmic_smul hs0' hWint]
    apply lintegral_congr_ae
    filter_upwards [hJ0c] with xx h
    rw [h]
  have hJint : ∀ JJ : L2V (shell ri ro),
      ∀ al, IntegrableOn (fun xx => ⟪JJ xx, toroidal (SS.poly al) xx⟫) (shell ri ro) := by
    intro JJ al
    have hw := memLp_toroidal (isBounded_shell ri ro) (SS.poly al)
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) JJ (hw.toLp _)).congr ?_
    filter_upwards [hw.coeFn_toLp] with xx h
    rw [h]
  have hJWe : ∀ JJ : L2V (shell ri ro), ∀ xx, ⟪JJ xx, WW xx⟫
      = ∑ al, lam al * ⟪JJ xx, toroidal (SS.poly al) xx⟫ := by
    intro JJ xx; simp only [hWW, inner_sum, real_inner_smul_right]
  have hJW : ∀ JJ : L2V (shell ri ro), IntegrableOn (fun xx => ⟪JJ xx, WW xx⟫) (shell ri ro) := by
    intro JJ
    simp only [hJWe]
    exact integrable_finsetSum _ fun al _ => (hJint JJ al).const_mul _
  have hJval : ∀ JJ ∈ admissible mu0 aa (shell ri ro) SS gg,
      ∫ xx in shell ri ro, ⟪JJ xx, WW xx⟫ = VV := by
    intro JJ hJ
    simp only [hJWe]
    rw [integral_finsetSum _ fun al _ => (hJint JJ al).const_mul _]
    simp only [integral_const_mul, hJ.2, hVsum]
  refine ⟨⟨⟨J0, hJadm, hatt⟩, ?_⟩, lam, J0, hJadm, hJ0c, ?_⟩
  · rintro _ ⟨JJ, hJ, rfl⟩
    exact le_ohmic hs0' (hJW JJ) hWint (hJval JJ hJ) hWval
  · intro JJ hJ hle
    rw [hatt] at hle
    have hJe := eq_of_ohmic_le hs0' (hsm.comp measurable_norm).aestronglyMeasurable
      (Lp.aestronglyMeasurable JJ) (hJW JJ) hWint (hJval JJ hJ) hWval hle
    apply Lp.ext
    filter_upwards [hJe, hJ0c] with xx h1 h2
    rw [h1, h2]

end DynamoLaws
