-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Gubbins.Triaxial

/-!
# Theorem 2(c): equatorial against axial dipole on an oblate spheroid
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology Matrix
open scoped RealInnerProductSpace

/-- **Theorem 2(c), dissipation ratio.** On the spheroid `a₁ = a₂ = a_e`, `a₃ = c_p` the minimal
dissipations of an equatorial and of an axial dipole of the same strength have the ratio
`(a_e² + c_p²)/(2c_p²)`. -/
theorem oblate_dipole_ratio {mu0 aa sg0 ae cp : ℝ} (hmu : 0 < mu0) (haa : 0 < aa) (hsg : 0 < sg0)
    (hae : 0 < ae) (hcp : 0 < cp) :
    triaxialMinimum mu0 aa sg0 ![ae, ae, cp] ![1, 0, 0]
        / triaxialMinimum mu0 aa sg0 ![ae, ae, cp] ![0, 0, 1]
      = (ae ^ 2 + cp ^ 2) / (2 * cp ^ 2) := by
  have hp := Real.pi_pos
  simp only [triaxialMinimum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

/-- The diagonal entry of the unprojected Gram matrix of the equatorial dipole. -/
theorem gramMatrix_equatorial {mu0 aa sg0 : ℝ} {ax : Fin 3 → ℝ} (ha : ∀ ii, 0 < ax ii) :
    gramMatrix mu0 aa (ellipsoid ax) (fun _ => sg0) dipoleFamily 0 0
      = (kappa mu0 aa 1)⁻¹ * (kappa mu0 aa 1)⁻¹
        * (sg0 * (4 * Real.pi / 15 * (ax 0 * ax 1 * ax 2) * (ax 1 ^ 2 + ax 2 ^ 2))) := by
  have h1 : ∀ xx : E3, ⟪toroidal (dipoleFamily.poly 0) xx, toroidal (dipoleFamily.poly 0) xx⟫
      = xx 1 ^ 2 + xx 2 ^ 2 := by
    intro xx
    change ⟪toroidal (MvPolynomial.X 0) xx, toroidal (MvPolynomial.X 0) xx⟫ = _
    rw [toroidal_X, real_inner_self_eq_norm_sq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [cross, basisVec, Fin.sum_univ_three]
    ring
  unfold gramMatrix
  simp only [h1]
  rw [integral_const_mul, integral_add (integrable_ellipsoid ha (by fun_prop))
    (integrable_ellipsoid ha (by fun_prop)), integral_ellipsoid_sq ha, integral_ellipsoid_sq ha]
  change (kappa mu0 aa 1)⁻¹ * (kappa mu0 aa 1)⁻¹ * _ = _
  ring

/-- **Theorem 2(c), gain over the unprojected bound.** For the equatorial dipole alone the exact minimum
exceeds the unprojected value `g²/M` by the factor `(a_e² + c_p²)²/(4 a_e² c_p²)`, which is larger
than 1 for `a_e ≠ c_p`. -/
theorem oblate_dipole_gain {mu0 aa sg0 ae cp : ℝ} (hmu : 0 < mu0) (haa : 0 < aa) (hsg : 0 < sg0)
    (hae : 0 < ae) (hcp : 0 < cp) :
    triaxialMinimum mu0 aa sg0 ![ae, ae, cp] ![1, 0, 0]
        = (ae ^ 2 + cp ^ 2) ^ 2 / (4 * ae ^ 2 * cp ^ 2)
          * (gramMatrix mu0 aa (ellipsoid ![ae, ae, cp]) (fun _ => sg0) dipoleFamily 0 0)⁻¹ ∧
      (ae ≠ cp → 1 < (ae ^ 2 + cp ^ 2) ^ 2 / (4 * ae ^ 2 * cp ^ 2)) := by
  have hp := Real.pi_pos
  have ha : ∀ ii, 0 < (![ae, ae, cp] : Fin 3 → ℝ) ii := by
    intro ii; fin_cases ii <;> simp [hae, hcp]
  constructor
  · rw [gramMatrix_equatorial ha]
    simp only [triaxialMinimum, kappa, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    ring
  · intro hne
    rw [lt_div_iff₀ (by positivity)]
    have h1 : ae ^ 2 - cp ^ 2 ≠ 0 := by
      intro h
      apply hne
      nlinarith [pow_pos hae 2, pow_pos hcp 2]
    have h2 : 0 < (ae ^ 2 - cp ^ 2) ^ 2 := by positivity
    nlinarith

end DynamoLaws
