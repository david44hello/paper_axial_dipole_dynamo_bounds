-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Basic
public import DynamoLaws.Gubbins.Ellipsoid
public import DynamoLaws.Gubbins.SphereIntegral
public import DynamoLaws.Gubbins.ZonalLaw

/-!
# Theorem 2(c): the dipole law on triaxial ellipsoids
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology Matrix
open scoped ContDiff RealInnerProductSpace Gradient

theorem sphere_mass : ∫ _ : S2, (1 : ℝ) ∂sphereMeasure = 4 * Real.pi := by
  have h1 : (sphereMeasure).real univ = 4 * Real.pi := by
    rw [Measure.real, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
      EuclideanSpace.volume_ball_fin_three]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp
    ring
  rw [integral_const, h1]; simp

/-- Second moments of the unit sphere. -/
theorem integral_sphere_coord (ii jj : Fin 3) :
    ∫ ww : S2, (ww : E3) ii * (ww : E3) jj ∂sphereMeasure = if ii = jj then 4 * Real.pi / 3 else 0 := by
  have hh : (MvPolynomial.X ii * MvPolynomial.X jj : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℝ ii).mul (MvPolynomial.isHomogeneous_X ℝ jj)
  have h1 := integral_sphere_laplacian hh
  have h2 : ∀ xx : E3, realPoly (MvPolynomial.X ii * MvPolynomial.X jj) xx = xx ii * xx jj := by
    intro xx; simp [realPoly]
  have h3 : ∀ xx : E3, realPoly (polyLaplacian (MvPolynomial.X ii * MvPolynomial.X jj)) xx
      = if ii = jj then 2 else 0 := by
    intro xx
    simp only [realPoly, polyLaplacian, Fin.sum_univ_three]
    fin_cases ii <;> fin_cases jj <;>
      simp [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply] <;> norm_num
  simp only [h2, h3] at h1
  by_cases hij : ii = jj
  · simp only [hij, ite_true] at h1 ⊢
    rw [show (fun _ : S2 => (2 : ℝ)) = fun _ => 2 * (1 : ℝ) by simp, integral_const_mul,
      sphere_mass] at h1
    norm_num at h1
    linarith
  · simp only [hij, ite_false, integral_zero] at h1 ⊢
    norm_num at h1
    linarith

/-- The three dipoles `x₁, x₂, x₃`: the coefficients are `g₁¹, h₁¹, g₁⁰`. -/
def dipoleFamily : MultipoleFamily (Fin 3) where
  deg _ := 1
  poly kk := MvPolynomial.X kk
  deg_pos _ := le_rfl
  homogeneous kk := MvPolynomial.isHomogeneous_X ℝ kk
  harmonic kk := by
    simp only [polyLaplacian, Fin.sum_univ_three]
    fin_cases kk <;> simp [MvPolynomial.pderiv_X, Pi.single_apply]
  norm_self kk := by
    have h1 := integral_sphere_coord kk kk
    simp only [ite_true] at h1
    simp only [realPoly, MvPolynomial.eval_X, h1]
    norm_num
  orthogonal al be hab := by
    have h1 := integral_sphere_coord al be
    simp only [hab, ite_false] at h1
    simpa only [realPoly, MvPolynomial.eval_X] using h1

theorem toroidal_X (kk : Fin 3) (xx : E3) :
    toroidal (MvPolynomial.X kk) xx = cross (basisVec kk) xx := by
  have h1 : ∇ (realPoly (MvPolynomial.X kk)) xx = basisVec kk := by
    ext ii
    rw [gradient_realPoly]
    simp [realPoly, basisVec, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
  rw [toroidal, h1]

variable {ax : Fin 3 → ℝ}

theorem isOpen_ellipsoid (ax : Fin 3 → ℝ) : IsOpen (ellipsoid ax) :=
  isOpen_lt (by fun_prop) continuous_const

theorem zero_mem_ellipsoid (ax : Fin 3 → ℝ) : (0 : E3) ∈ ellipsoid ax := by
  simp [ellipsoid]

theorem isBounded_ellipsoid (ha : ∀ ii, 0 < ax ii) : Bornology.IsBounded (ellipsoid ax) := by
  refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := Real.sqrt (∑ ii, ax ii ^ 2))).subset ?_
  intro xx hx
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro ii _
  have h1 : xx ii ^ 2 / ax ii ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun jj => xx jj ^ 2 / ax jj ^ 2) (fun jj _ => by positivity)
      (Finset.mem_univ ii)).trans hx.le
  rw [div_le_one (pow_pos (ha ii) 2)] at h1
  simpa using h1

theorem contDiff_dipolePotential (ax : Fin 3 → ℝ) (kk : Fin 3) :
    ContDiff ℝ 1 (dipolePotential ax kk) := by
  unfold dipolePotential; fun_prop

theorem gradient_dipolePotential (ax : Fin 3 → ℝ) (kk : Fin 3) (xx : E3) :
    ∇ (dipolePotential ax kk) xx
      = ((ax (kk + 1) ^ 2 - ax (kk + 2) ^ 2) / (ax (kk + 1) ^ 2 + ax (kk + 2) ^ 2)) •
        (xx (kk + 2) • basisVec (kk + 1) + xx (kk + 1) • basisVec (kk + 2)) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : ∀ ii : Fin 3, HasFDerivAt (fun yy : E3 => yy ii) (EuclideanSpace.proj ii : E3 →L[ℝ] ℝ) xx :=
    fun ii => (EuclideanSpace.proj ii : E3 →L[ℝ] ℝ).hasFDerivAt
  have h2 := ((h1 (kk + 1)).mul (h1 (kk + 2))).const_mul
    ((ax (kk + 1) ^ 2 - ax (kk + 2) ^ 2) / (ax (kk + 1) ^ 2 + ax (kk + 2) ^ 2))
  have h3 : HasFDerivAt (dipolePotential ax kk) _ xx := h2
  refine h3.congr_fderiv ?_
  ext yy
  simp [basisVec, inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
  ring

/-- `w_k - ∇φ_k` is the projected dipole field. -/
theorem toroidal_sub_gradient (ha : ∀ ii, 0 < ax ii) (kk : Fin 3) (xx : E3) :
    toroidal (MvPolynomial.X kk) xx - ∇ (dipolePotential ax kk) xx
      = dipoleField ax (kk + 1) (kk + 2) xx := by
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2
  rw [toroidal_X, gradient_dipolePotential]
  ext ii
  fin_cases kk <;> fin_cases ii <;>
    simp [cross, basisVec, dipoleField, Fin.ext_iff] <;> field_simp <;> ring

theorem continuous_dipoleField (ax : Fin 3 → ℝ) (ii jj : Fin 3) :
    Continuous (dipoleField ax ii jj) := by
  unfold dipoleField; fun_prop

theorem integrable_ellipsoid (ha : ∀ ii, 0 < ax ii) {ff : E3 → ℝ} (hf : Continuous ff) :
    IntegrableOn ff (ellipsoid ax) := by
  refine (hf.continuousOn.integrableOn_compact (isBounded_ellipsoid ha).isCompact_closure).mono_set
    subset_closure

/-- `∫_E |w_k - ∇φ_k|² = (16π/15) a₁a₂a₃ a_i² a_j² / (a_i² + a_j²)`, and different dipoles stay
orthogonal. -/
theorem integral_dipoleField (ha : ∀ ii, 0 < ax ii) (kk ll : Fin 3) :
    ∫ xx in ellipsoid ax, ⟪dipoleField ax (kk + 1) (kk + 2) xx, dipoleField ax (ll + 1) (ll + 2) xx⟫
      = if kk = ll then 16 * Real.pi / 15 * (ax 0 * ax 1 * ax 2)
          * (ax (kk + 1) ^ 2 * ax (kk + 2) ^ 2 / (ax (kk + 1) ^ 2 + ax (kk + 2) ^ 2)) else 0 := by
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2
  have hsq := integral_ellipsoid_sq ha
  have hmul := fun ii jj (hij : ii ≠ jj) => integral_ellipsoid_mul ha hij
  by_cases hkl : kk = ll
  · subst hkl
    simp only [ite_true]
    set ii := kk + 1 with hii
    set jj := kk + 2 with hjj
    have hij : ii ≠ jj := by rw [hii, hjj]; fin_cases kk <;> decide
    have e1 : ∀ xx, ⟪dipoleField ax ii jj xx, dipoleField ax ii jj xx⟫
        = (2 / (ax ii ^ 2 + ax jj ^ 2)) ^ 2 * ax jj ^ 4 * xx ii ^ 2
          + (2 / (ax ii ^ 2 + ax jj ^ 2)) ^ 2 * ax ii ^ 4 * xx jj ^ 2 := by
      intro xx
      have e2 : ⟪basisVec ii, basisVec jj⟫ = (0 : ℝ) := by
        simp [basisVec, EuclideanSpace.inner_single_left, hij, hij.symm]
      have e3 : ∀ mm, ⟪basisVec mm, basisVec mm⟫ = (1 : ℝ) := by
        intro mm; simp [basisVec, EuclideanSpace.inner_single_left]
      have e4 : ⟪basisVec jj, basisVec ii⟫ = (0 : ℝ) := by rw [real_inner_comm]; exact e2
      simp only [dipoleField, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
        inner_sub_right, e2, e3, e4]
      ring
    simp only [e1]
    rw [integral_add (integrable_ellipsoid ha (by fun_prop)) (integrable_ellipsoid ha (by fun_prop)),
      integral_const_mul, integral_const_mul, hsq, hsq]
    have hi := ha ii; have hj := ha jj
    field_simp
    ring
  · simp only [hkl, ite_false]
    have e1 : ∃ c1 : ℝ, ∃ i1 j1 : Fin 3, i1 ≠ j1 ∧ ∀ xx,
        ⟪dipoleField ax (kk + 1) (kk + 2) xx, dipoleField ax (ll + 1) (ll + 2) xx⟫
          = c1 * (xx i1 * xx j1) := by
      have key : ∀ aa bb cc : Fin 3, aa ≠ bb → bb ≠ cc → aa ≠ cc → ∃ c1 : ℝ, ∀ xx : E3,
          ⟪dipoleField ax aa bb xx, dipoleField ax bb cc xx⟫ = c1 * (xx aa * xx cc) := by
        intro aa bb cc hab hbc hac
        refine ⟨-((2 / (ax aa ^ 2 + ax bb ^ 2)) * (2 / (ax bb ^ 2 + ax cc ^ 2))
          * ax bb ^ 4), fun xx => ?_⟩
        have e3 : ∀ mm nn, ⟪basisVec mm, basisVec nn⟫ = if mm = nn then (1 : ℝ) else 0 := by
          intro mm nn
          by_cases h : mm = nn
          · subst h; simp [basisVec, EuclideanSpace.inner_single_left]
          · simp [basisVec, EuclideanSpace.inner_single_left, h, Ne.symm h]
        simp only [dipoleField, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
          inner_sub_right, e3, hab, hbc, hac, ite_true, ite_false]
        ring
      rcases (by revert hkl; fin_cases kk <;> fin_cases ll <;> decide :
          ll = kk + 1 ∨ kk = ll + 1) with h | h
      · subst h
        have e5 : kk + 1 + 1 = kk + 2 := by fin_cases kk <;> decide
        obtain ⟨c1, hc⟩ := key (kk + 1) (kk + 2) (kk + 1 + 2) (by fin_cases kk <;> decide)
          (by fin_cases kk <;> decide) (by fin_cases kk <;> decide)
        exact ⟨c1, kk + 1, kk + 1 + 2, by fin_cases kk <;> decide, fun xx => by rw [e5]; exact hc xx⟩
      · subst h
        have e5 : ll + 1 + 1 = ll + 2 := by fin_cases ll <;> decide
        obtain ⟨c1, hc⟩ := key (ll + 1) (ll + 2) (ll + 1 + 2) (by fin_cases ll <;> decide)
          (by fin_cases ll <;> decide) (by fin_cases ll <;> decide)
        exact ⟨c1, ll + 1, ll + 1 + 2, by fin_cases ll <;> decide,
          fun xx => by rw [e5, real_inner_comm]; exact hc xx⟩
    obtain ⟨c1, i1, j1, hij, he⟩ := e1
    simp only [he]
    rw [integral_const_mul, hmul _ _ hij, mul_zero]

theorem dipole_neumann {sg0 : ℝ} (ha : ∀ ii, 0 < ax ii) (kk : Fin 3) :
    ∃ GG : L2V (ellipsoid ax), IsNeumannGradient (ellipsoid ax) (fun _ => sg0)
        (toroidal (MvPolynomial.X kk)) GG ∧
      GG =ᵐ[volume.restrict (ellipsoid ax)] fun xx => ∇ (dipolePotential ax kk) xx := by
  have hO := (isOpen_ellipsoid ax).measurableSet
  have hb := isBounded_ellipsoid ha
  have hfin : IsFiniteMeasure ((volume : Measure E3).restrict (ellipsoid ax)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hbdd : ∀ {FF : E3 → E3}, Continuous FF → MemLp FF 2 (volume.restrict (ellipsoid ax)) := by
    intro FF hF
    obtain ⟨CC, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hF.continuousOn
    refine MemLp.of_bound hF.aestronglyMeasurable CC ?_
    filter_upwards [ae_restrict_mem hO] with xx hx using hC xx (subset_closure hx)
  have hg := hbdd (continuous_gradient (contDiff_dipolePotential ax kk))
  refine ⟨hg.toLp _, ⟨Submodule.le_topologicalClosure _
    ⟨_, contDiff_dipolePotential ax kk, hg.coeFn_toLp⟩, fun vv hv => ?_⟩, hg.coeFn_toLp⟩
  have hij : kk + 1 ≠ kk + 2 := by fin_cases kk <;> decide
  have h1 := integral_inner_gradSpace (hbdd (continuous_dipoleField ax (kk + 1) (kk + 2)))
    (fun ph hph => integral_dipoleField_gradient ha hij hph) hv
  rw [integral_const_mul]
  apply mul_eq_zero_of_right
  rw [← h1]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with xx hx
  rw [hx, toroidal_sub_gradient ha]

/-- **Theorem 2(c), equation (triaxial_dip).** On a triaxial ellipsoid with uniform conductivity the
Neumann potentials of the dipoles are `(a_i² - a_j²)/(a_i² + a_j²) x_i x_j`, and the minimal
dissipation for prescribed dipole coefficients `g₁¹ = g 0`, `h₁¹ = g 1`, `g₁⁰ = g 2` (all higher
multipoles free) is
`60π a⁶/(μ₀² σ a₁a₂a₃) [ (a₁²+a₂²)/(a₁²a₂²) (g₁⁰)² + (a₂²+a₃²)/(a₂²a₃²) (g₁¹)² + (a₃²+a₁²)/(a₃²a₁²) (h₁¹)² ]`. -/
theorem theorem_2c_triaxial {mu0 aa sg0 : ℝ} (hmu : 0 < mu0) (haa : 0 < aa) (hsg : 0 < sg0)
    (ha : ∀ ii, 0 < ax ii) (gg : Fin 3 → ℝ) :
    (∀ kk, ∃ GG : L2V (ellipsoid ax), IsNeumannGradient (ellipsoid ax) (fun _ => sg0)
        (toroidal (dipoleFamily.poly kk)) GG ∧
      GG =ᵐ[volume.restrict (ellipsoid ax)] fun xx => ∇ (dipolePotential ax kk) xx) ∧
    IsLeast ((fun JJ : L2V (ellipsoid ax) => ohmic (ellipsoid ax) (fun _ => sg0) JJ) ''
        admissible mu0 aa (ellipsoid ax) dipoleFamily gg)
      (ENNReal.ofReal (triaxialMinimum mu0 aa sg0 ax gg)) := by
  refine ⟨fun kk => dipole_neumann ha kk, ?_⟩
  choose GG hG hGe using fun kk => dipole_neumann (sg0 := sg0) ha kk
  have h1 := ((theorem_2b hmu haa dipoleFamily (isOpen_ellipsoid ax) ⟨0, zero_mem_ellipsoid ax⟩
    (isBounded_ellipsoid ha) measurable_const (fun _ => hsg.le) hsg (fun _ _ => le_rfl)
    (fun _ _ => le_rfl)).2 GG hG)
  obtain ⟨hPD, -, -, h2⟩ := h1
  have h3 := (h2 gg).1
  convert h3 using 2
  set DD : Fin 3 → ℝ := fun kk => (kappa mu0 aa 1)⁻¹ * (kappa mu0 aa 1)⁻¹ * (sg0 *
    (16 * Real.pi / 15 * (ax 0 * ax 1 * ax 2)
      * (ax (kk + 1) ^ 2 * ax (kk + 2) ^ 2 / (ax (kk + 1) ^ 2 + ax (kk + 2) ^ 2)))) with hDD
  have h4 : gramProj mu0 aa (ellipsoid ax) (fun _ => sg0) dipoleFamily GG = Matrix.diagonal DD := by
    ext al be
    have e1 : ∫ xx in ellipsoid ax, sg0 * ⟪toroidal (dipoleFamily.poly al) xx - GG al xx,
          toroidal (dipoleFamily.poly be) xx - GG be xx⟫
        = sg0 * ∫ xx in ellipsoid ax, ⟪dipoleField ax (al + 1) (al + 2) xx,
          dipoleField ax (be + 1) (be + 2) xx⟫ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hGe al, hGe be] with xx e2 e3
      rw [e2, e3]
      change sg0 * ⟪toroidal (MvPolynomial.X al) xx - _, toroidal (MvPolynomial.X be) xx - _⟫ = _
      rw [toroidal_sub_gradient ha, toroidal_sub_gradient ha]
    unfold gramProj
    rw [e1, integral_dipoleField ha, Matrix.diagonal_apply]
    change (kappa mu0 aa 1)⁻¹ * (kappa mu0 aa 1)⁻¹ * _ = _
    split_ifs with h
    · rfl
    · simp
  have h0 := ha 0; have h1 := ha 1; have h2' := ha 2
  have hk := kappa_pos hmu haa 1
  have hp := Real.pi_pos
  have hDp : ∀ kk, 0 < DD kk := by
    intro kk
    have := ha (kk + 1); have := ha (kk + 2)
    simp only [hDD]; positivity
  have h5 : (Matrix.diagonal DD)⁻¹ *ᵥ gg = fun kk => (DD kk)⁻¹ * gg kk := by
    have hu : IsUnit (Matrix.diagonal DD).det := by
      rw [Matrix.det_diagonal]; exact (Finset.prod_ne_zero_iff.2 fun kk _ => (hDp kk).ne').isUnit
    have e1 : (Matrix.diagonal DD) *ᵥ (fun kk => (DD kk)⁻¹ * gg kk) = gg := by
      ext kk
      rw [Matrix.mulVec_diagonal, mul_inv_cancel_left₀ (hDp kk).ne']
    calc (Matrix.diagonal DD)⁻¹ *ᵥ gg
        = (Matrix.diagonal DD)⁻¹ *ᵥ ((Matrix.diagonal DD) *ᵥ (fun kk => (DD kk)⁻¹ * gg kk)) := by rw [e1]
      _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  rw [h4, h5]
  simp only [dotProduct, Fin.sum_univ_three, hDD, triaxialMinimum, kappa]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  field_simp
  ring

end DynamoLaws
