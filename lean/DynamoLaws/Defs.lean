-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Definitions used by the statements

All definitions that occur in the statements of the theorems stand in this file.

## The unit sphere `S²`, rotations and the weak Laplace–Beltrami operator

`S²` is the unit sphere of `ℝ³` with its surface measure (total mass `4π`). The three
generators of rotations `rotD i F x = DF(x)(e_i × x)` act on smooth functions on `ℝ³`, and
`Δ_{S²} = rotD 0 ² + rotD 1 ² + rotD 2 ²` on restrictions to the sphere. The operator on
`L²(S²; ℂ)` is taken in the weak (distributional) sense.
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate ENNReal

/-- Three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The standard basis vectors of `ℝ³`. -/
def basisVec (ii : Fin 3) : E3 := EuclideanSpace.single ii (1 : ℝ)

/-- The cross product on `ℝ³`. -/
def cross (aa bb : E3) : E3 :=
  !₂[aa 1 * bb 2 - aa 2 * bb 1, aa 2 * bb 0 - aa 0 * bb 2, aa 0 * bb 1 - aa 1 * bb 0]

/-- The unit sphere `S²`. -/
abbrev S2 := Metric.sphere (0 : E3) 1

/-- The surface measure of `S²`, with total mass `4π`. -/
abbrev sphereMeasure : Measure S2 := (volume : Measure E3).toSphere

/-- The Hilbert space `L²(S²; ℂ)`. -/
abbrev L2S := Lp ℂ 2 sphereMeasure

/-- Generator of the rotations about the axis `e_i`: the derivative of `F` at `x` in the
direction `e_i × x`, for `F` differentiable at `x`. -/
def rotD (ii : Fin 3) (FF : E3 → ℂ) (xx : E3) : ℂ := fderiv ℝ FF xx (cross (basisVec ii) xx)

/-- The Laplace–Beltrami operator of the spheres centred at the origin, scaled to the unit
sphere, on smooth functions: the sum of the squares of the three rotation generators. -/
def sphereLaplacian (FF : E3 → ℂ) (xx : E3) : ℂ := ∑ ii, rotD ii (rotD ii FF) xx

/-- `gg` is the Laplace–Beltrami operator applied to `ff ∈ L²(S²; ℂ)` in the sense of
distributions: `∫ gg F = ∫ ff Δ_{S²} F` for every smooth test function `F`. -/
def IsWeakSphereLaplacian (ff gg : L2S) : Prop :=
  ∀ FF : E3 → ℂ, ContDiff ℝ ∞ FF →
    ∫ ww : S2, gg ww * FF ww ∂sphereMeasure = ∫ ww : S2, ff ww * sphereLaplacian FF ww ∂sphereMeasure

/-- Rotation of `ℝ³` by the angle `tt` about the third coordinate axis. -/
def rotZ (tt : ℝ) (xx : E3) : E3 :=
  !₂[Real.cos tt * xx 0 - Real.sin tt * xx 1, Real.sin tt * xx 0 + Real.cos tt * xx 1, xx 2]

theorem norm_rotZ (tt : ℝ) (xx : E3) : ‖rotZ tt xx‖ = ‖xx‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [rotZ, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [Real.sin_sq_add_cos_sq tt]

/-- Rotation of the sphere by the angle `tt` about the polar axis. -/
def rotS (tt : ℝ) (ww : S2) : S2 :=
  ⟨rotZ tt ww, by rw [mem_sphere_zero_iff_norm, norm_rotZ]; exact norm_eq_of_mem_sphere ww⟩

/-- `ff` lies in the `m`-th azimuthal Fourier subspace of `L²(S²; ℂ)`:
`ff (θ, φ + t) = e^{i m t} ff (θ, φ)`. -/
def IsAzimuthalMode (mm : ℤ) (ff : L2S) : Prop :=
  ∀ tt : ℝ, ∀ᵐ ww ∂sphereMeasure, ff (rotS tt ww) = Complex.exp (Complex.I * mm * tt) * ff ww

/-! ## Theorem 5: a rigidly drifting single mode in a sheared shell -/

/-- The data of Theorem 5. `YY r ∈ L²(S²; ℂ)` is the profile `y_m(r, ·) = r² B_r^{(m)}` of a rigidly
drifting mode with azimuthal wavenumber `mm ≠ 0` in the shell `rd < r < Ro`, `Y1 = ∂_r y_m`,
`Y2 = ∂_r² y_m`, `Lap r = Δ_{S²} y_m(r, ·)` and `qq r ω` is the real, bounded detuning
`m (Ω_rot(r, θ) - Ω_p) / η(r)`.

Functions in `H²((rd, Ro) × S²; ℂ)` have the regularity that is asked for: `YY` is continuously
differentiable in `r` with values in `L²(S²)`, its derivative is absolutely continuous and has
the derivative `Y2` almost everywhere, and for almost every `r` the weak spherical Laplacian of
`YY r` lies in `L²(S²)`. The equation is `∂_r² y + r⁻² Δ_{S²} y = i q y` almost everywhere.

Outside `Ro` the field is a decaying harmonic field, `ext r = ∑_ℓ (Ro/r)^ℓ Yh ℓ` for `r ≥ Ro`
with `Yh ℓ` a spherical harmonic of degree `ℓ` in the `mm`-th azimuthal mode, and `YY` and `Y1`
match `ext` and its radial derivative at `Ro`. -/
structure SkinMode (rd Ro : ℝ) (mm : ℤ) (qq : ℝ → S2 → ℝ) (YY Y1 Y2 Lap : ℝ → L2S)
    (Yh : ℕ → L2S) (ext : ℝ → L2S) : Prop where
  rd_pos : 0 < rd
  rd_lt : rd < Ro
  mode_ne : mm ≠ 0
  q_meas : ∀ rr, AEStronglyMeasurable (qq rr) sphereMeasure
  q_bdd : ∃ CC : ℝ, ∀ᵐ rr, rr ∈ Ioo rd Ro → ∀ᵐ ww ∂sphereMeasure, |qq rr ww| ≤ CC
  deriv1 : ∀ rr ∈ Icc rd Ro, HasDerivWithinAt YY (Y1 rr) (Icc rd Ro) rr
  ac : AbsolutelyContinuousOnInterval Y1 rd Ro
  deriv2 : ∀ᵐ rr, rr ∈ Ioo rd Ro → HasDerivAt Y1 (Y2 rr) rr
  laplacian : ∀ᵐ rr, rr ∈ Ioo rd Ro → IsWeakSphereLaplacian (YY rr) (Lap rr)
  equation : ∀ᵐ rr, rr ∈ Ioo rd Ro → ∀ᵐ ww ∂sphereMeasure,
    Y2 rr ww + ((rr ^ 2)⁻¹ : ℝ) * Lap rr ww = Complex.I * (qq rr ww : ℂ) * YY rr ww
  mode : ∀ rr ∈ Icc rd Ro, IsAzimuthalMode mm (YY rr)
  harmonic : ∀ ll, IsWeakSphereLaplacian (Yh ll) (-((ll : ℂ) * (ll + 1)) • Yh ll)
  harmonic_mode : ∀ ll, IsAzimuthalMode mm (Yh ll)
  exterior : ∀ rr, Ro ≤ rr → HasSum (fun ll => (((Ro / rr) ^ ll : ℝ) : ℂ) • Yh ll) (ext rr)
  matching : ext Ro = YY Ro
  matching_deriv : HasDerivWithinAt ext (Y1 Ro) (Ici Ro) Ro

/-- The spherical energy `E(r) = ∮ |y_m|² dΩ`. -/
def skinE (YY : ℝ → L2S) (rr : ℝ) : ℝ := ‖YY rr‖ ^ 2

/-- The amplitude `A(r) = √E(r)`. -/
def skinA (YY : ℝ → L2S) (rr : ℝ) : ℝ := Real.sqrt (skinE YY rr)

/-- The radial flux `J(r) = Im ∮ conj(y_m) ∂_r y_m dΩ`. -/
def skinJ (YY Y1 : ℝ → L2S) (rr : ℝ) : ℝ :=
  (∫ ww, conj (YY rr ww) * Y1 rr ww ∂sphereMeasure).im

/-! ## Vector calculus and currents in a conductor -/

/-- The curl of a differentiable vector field on `ℝ³`. -/
def curl (FF : E3 → E3) (xx : E3) : E3 :=
  !₂[(fderiv ℝ FF xx (basisVec 1)) 2 - (fderiv ℝ FF xx (basisVec 2)) 1,
    (fderiv ℝ FF xx (basisVec 2)) 0 - (fderiv ℝ FF xx (basisVec 0)) 2,
    (fderiv ℝ FF xx (basisVec 0)) 1 - (fderiv ℝ FF xx (basisVec 1)) 0]

/-- The Hilbert space `L²(Ω; ℝ³)`. -/
abbrev L2V (Om : Set E3) := Lp E3 2 ((volume : Measure E3).restrict Om)

/-- Gradients on `Ω` of continuously differentiable functions on `ℝ³`. -/
def gradSet (Om : Set E3) : Submodule ℝ (L2V Om) where
  carrier := {GG | ∃ ph : E3 → ℝ, ContDiff ℝ 1 ph ∧
    GG =ᵐ[(volume : Measure E3).restrict Om] fun xx => gradient ph xx}
  zero_mem' := ⟨fun _ => 0, contDiff_const, by
    filter_upwards [Lp.coeFn_zero E3 2 ((volume : Measure E3).restrict Om)] with xx hx
    rw [hx]; simp⟩
  add_mem' := by
    rintro aa bb ⟨pa, ha, ea⟩ ⟨pb, hb, eb⟩
    refine ⟨fun xx => pa xx + pb xx, ha.add hb, ?_⟩
    filter_upwards [Lp.coeFn_add aa bb, ea, eb] with xx h1 h2 h3
    have da := (ha.differentiable one_ne_zero xx).hasGradientAt
    have db := (hb.differentiable one_ne_zero xx).hasGradientAt
    rw [h1, Pi.add_apply, h2, h3]
    exact ((hasGradientAt_iff_hasFDerivAt.2 (by
      simpa using (hasGradientAt_iff_hasFDerivAt.1 da).fun_add
        (hasGradientAt_iff_hasFDerivAt.1 db))).gradient).symm
  smul_mem' := by
    rintro cc aa ⟨pa, ha, ea⟩
    refine ⟨fun xx => cc * pa xx, contDiff_const.mul ha, ?_⟩
    filter_upwards [Lp.coeFn_smul cc aa, ea] with xx h1 h2
    have da := (ha.differentiable one_ne_zero xx).hasGradientAt
    rw [h1, Pi.smul_apply, h2]
    exact ((hasGradientAt_iff_hasFDerivAt.2 (by
      simpa using (hasGradientAt_iff_hasFDerivAt.1 da).const_mul cc)).gradient).symm

/-- The space `∇H¹(Ω)`: the closure in `L²(Ω; ℝ³)` of the gradients of continuously differentiable
functions. On a bounded connected Lipschitz domain these are exactly the gradients of the
functions in `H¹(Ω)`. -/
def gradSpace (Om : Set E3) : Submodule ℝ (L2V Om) := (gradSet Om).topologicalClosure

/-- The space `H₀(div 0; Ω)` of currents `J ∈ L²(Ω; ℝ³)` with `∇·J = 0` in `Ω` and `J·n = 0` on
`∂Ω`, in its weak form `∫_Ω J·∇φ = 0` for all `∇φ` in `gradSpace Ω`. -/
def solenoidal (Om : Set E3) : Submodule ℝ (L2V Om) := (gradSpace Om)ᗮ

/-- Ohmic dissipation `∫_Ω |J|²/σ`, `σ ≥ 0`, with values in `[0, ∞]`. The conventions `0/0 = 0` and
`c/0 = ∞` for `c > 0` express that `J` has to vanish where `σ` does. -/
def ohmic (Om : Set E3) (sg : E3 → ℝ) (JJ : E3 → E3) : ENNReal :=
  ∫⁻ xx in Om, ‖JJ xx‖ₑ ^ 2 / ENNReal.ofReal (sg xx)

/-! ## External multipoles -/

/-- The function on `ℝ³` given by a real polynomial. -/
def realPoly (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) : ℝ := MvPolynomial.eval (fun ii => xx ii) pp

/-- The Laplacian of a polynomial. -/
def polyLaplacian (pp : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ ii, MvPolynomial.pderiv ii (MvPolynomial.pderiv ii pp)

/-- A finite family of independent external multipoles: harmonic homogeneous polynomials `H_α`
of degrees `ℓ_α ≥ 1` with the Schmidt normalization
`∮ H_α H_β dΩ = 4π/(2ℓ_α+1) δ_{αβ}` on the unit sphere. The real solid harmonics
`r^ℓ P_ℓ^m(cos θ) cos mφ` and `r^ℓ P_ℓ^m(cos θ) sin mφ` with Schmidt quasi-normalization are of
this form. -/
structure MultipoleFamily (ι : Type*) where
  deg : ι → ℕ
  poly : ι → MvPolynomial (Fin 3) ℝ
  deg_pos : ∀ al, 1 ≤ deg al
  homogeneous : ∀ al, (poly al).IsHomogeneous (deg al)
  harmonic : ∀ al, polyLaplacian (poly al) = 0
  norm_self : ∀ al, ∫ ww : S2, realPoly (poly al) ww * realPoly (poly al) ww ∂sphereMeasure
    = 4 * Real.pi / (2 * deg al + 1)
  orthogonal : ∀ al be, al ≠ be →
    ∫ ww : S2, realPoly (poly al) ww * realPoly (poly be) ww ∂sphereMeasure = 0

/-- The toroidal weight field `w = ∇ × (x H) = -x × ∇H` of a solid harmonic `H`. -/
def toroidal (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) : E3 := cross (gradient (realPoly pp) xx) xx

/-- The constant `κ_α = 4π (ℓ+1) a^{ℓ+2} / μ₀`. -/
def kappa (mu0 aa : ℝ) (ll : ℕ) : ℝ := 4 * Real.pi * (ll + 1) * aa ^ (ll + 2) / mu0

/-- `B` is a magnetic field of the integrable current `J` carried by `Ω` (unique among the fields in `L²(ℝ³)`): weak Ampère law
`∇ × B = μ₀ J 1_Ω` and weak Gauss law `∇·B = 0` on all of `ℝ³` (no current sheets). -/
structure IsFieldOf (mu0 : ℝ) (Om : Set E3) (JJ BB : E3 → E3) : Prop where
  locallyIntegrable : LocallyIntegrable BB volume
  ampere : ∀ Ph : E3 → E3, ContDiff ℝ 1 Ph → HasCompactSupport Ph →
    ∫ xx, inner ℝ (BB xx) (curl Ph xx) = mu0 * ∫ xx in Om, inner ℝ (JJ xx) (Ph xx)
  gauss : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph →
    ∫ xx, inner ℝ (BB xx) (gradient ph xx) = 0

/-- `B` has the external Gauss coefficient `g` at reference radius `a` for the multipole `H` of
degree `ℓ`: outside a ball containing `Ω` one has `B = -∇Ψ`, and the `H`-component of `Ψ` on the
sphere of radius `r` is `a (a/r)^{ℓ+1} g`, that is
`∮ Ψ(r ω) H(ω) dΩ = 4π/(2ℓ+1) a (a/r)^{ℓ+1} g`. -/
def HasGaussCoefficient (Om : Set E3) (BB : E3 → E3) (aa : ℝ) (ll : ℕ)
    (pp : MvPolynomial (Fin 3) ℝ) (gg : ℝ) : Prop :=
  ∃ (Ps : E3 → ℝ) (R0 : ℝ), 0 < R0 ∧ Om ⊆ Metric.ball 0 R0 ∧
    ContDiffOn ℝ 1 Ps {xx | R0 < ‖xx‖} ∧ (∀ xx, R0 < ‖xx‖ → BB xx = -gradient Ps xx) ∧
    ∀ rr, R0 < rr → ∫ ww : S2, Ps (rr • (ww : E3)) * realPoly pp ww ∂sphereMeasure
      = 4 * Real.pi / (2 * ll + 1) * (aa * (aa / rr) ^ (ll + 1)) * gg

/-- The currents that are admissible for the prescribed multipoles: `J ∈ H₀(div 0; Ω)` with the
moments `∫_Ω J·w_α = κ_α g_α`. By `multipole_constraint` these are the moments of a current whose
magnetic field has the external Gauss coefficients `g_α`. -/
def admissible {ι : Type*} (mu0 aa : ℝ) (Om : Set E3) (SS : MultipoleFamily ι) (gg : ι → ℝ) :
    Set (L2V Om) :=
  {JJ | JJ ∈ solenoidal Om ∧
    ∀ al, ∫ xx in Om, inner ℝ (JJ xx) (toroidal (SS.poly al) xx) = kappa mu0 aa (SS.deg al) * gg al}

/-- The concentric shell `ri < |x| < ro`, with the convention that `ri = 0` is the full ball. -/
def shell (ri ro : ℝ) : Set E3 := {xx | ‖xx‖ < ro ∧ (ri < ‖xx‖ ∨ ri = 0)}

/-- `G = ∇φ` is the gradient of the Neumann potential of the field `w` for the conductivity `σ`:
`∫_Ω σ (w - ∇φ)·∇v = 0` for all `∇v` in `gradSpace Ω`. -/
def IsNeumannGradient (Om : Set E3) (sg : E3 → ℝ) (ww : E3 → E3) (GG : L2V Om) : Prop :=
  GG ∈ gradSpace Om ∧
    ∀ vv ∈ gradSpace Om, ∫ xx in Om, sg xx * inner ℝ (ww xx - GG xx) (vv xx) = 0

/-- The Gram matrix `M_{αβ} = κ_α⁻¹ κ_β⁻¹ ∫_Ω σ w_α·w_β`. -/
def gramMatrix {ι : Type*} (mu0 aa : ℝ) (Om : Set E3) (sg : E3 → ℝ) (SS : MultipoleFamily ι) :
    Matrix ι ι ℝ := fun al be =>
  (kappa mu0 aa (SS.deg al))⁻¹ * (kappa mu0 aa (SS.deg be))⁻¹ *
    ∫ xx in Om, sg xx * inner ℝ (toroidal (SS.poly al) xx) (toroidal (SS.poly be) xx)

/-- The projected Gram matrix
`(M_proj)_{αβ} = κ_α⁻¹ κ_β⁻¹ ∫_Ω σ (w_α - ∇φ_α)·(w_β - ∇φ_β)`. -/
def gramProj {ι : Type*} (mu0 aa : ℝ) (Om : Set E3) (sg : E3 → ℝ) (SS : MultipoleFamily ι)
    (GG : ι → L2V Om) : Matrix ι ι ℝ := fun al be =>
  (kappa mu0 aa (SS.deg al))⁻¹ * (kappa mu0 aa (SS.deg be))⁻¹ *
    ∫ xx in Om, sg xx * inner ℝ (toroidal (SS.poly al) xx - GG al xx)
      (toroidal (SS.poly be) xx - GG be xx)

/-- The values of the dual variational problem
`(∑ λ_α κ_α g_α)² / ∫_Ω σ |∑ λ_α w_α - ∇φ|²` over `λ ≠ 0` and `∇φ` in `gradSpace Ω`. -/
def dualValues {ι : Type*} [Fintype ι] (mu0 aa : ℝ) (Om : Set E3) (sg : E3 → ℝ)
    (SS : MultipoleFamily ι) (gg : ι → ℝ) : Set ℝ :=
  {tt | ∃ lam : ι → ℝ, lam ≠ 0 ∧ ∃ GG ∈ gradSpace Om,
    tt = (∑ al, lam al * kappa mu0 aa (SS.deg al) * gg al) ^ 2 /
      ∫ xx in Om, sg xx * ‖∑ al, lam al • toroidal (SS.poly al) xx - GG xx‖ ^ 2}

/-! ## Theorem 4: finite-energy dissipative solutions -/

/-- The constant `S₃ = 3^{-1/2} (4/π²)^{1/3}` of the sharp Sobolev inequality in dimension three. The inequality with this
constant is proved in this package; that no smaller constant works is not used. -/
def sobolevS3 : ℝ := (Real.sqrt 3)⁻¹ * (4 / Real.pi ^ 2) ^ (1 / 3 : ℝ)

/-- The total magnetic energy `(1/2μ₀) ∫_{ℝ³} |B|²` of a field `B ∈ L²(ℝ³)`. -/
def magneticEnergy (mu0 : ℝ) (BB : E3 → E3) : ℝ := (2 * mu0)⁻¹ * ∫ xx, ‖BB xx‖ ^ 2

/-- A finite-energy dissipative solution of the induction system on `Ω`, as far as Theorem 4 uses
it: at almost every time the current lies in `L²(Ω)` and has finite Ohmic dissipation, Ampère's law
`∇ × B = μ₀ J 1_Ω` and `∇·B = 0` hold on all of `ℝ³` in the weak sense (no current sheets), and the power
density `(u × B)·J` is integrable on `{σ > 0}`; the magnetic energy is finite at every time, the
dissipation and the power are integrable on bounded time intervals, and the global energy balance
`dE/dt + Φ_Ω = ∫_{σ>0} (u × B)·J` holds in integrated form. -/
structure DissipativeSolution (mu0 : ℝ) (Om : Set E3) (sg : E3 → ℝ) (uu BB JJ : ℝ → E3 → E3) :
    Prop where
  mu0_pos : 0 < mu0
  isOpen : IsOpen Om
  bounded : Bornology.IsBounded Om
  sigma_meas : Measurable sg
  sigma_nonneg : ∀ xx, 0 ≤ sg xx
  u_meas : ∀ tt, AEStronglyMeasurable (uu tt) (volume.restrict Om)
  current : ∀ᵐ tt, 0 < tt → MemLp (JJ tt) 2 (volume.restrict Om) ∧ ohmic Om sg (JJ tt) ≠ ⊤
  field : ∀ᵐ tt, 0 < tt → IsFieldOf mu0 Om (JJ tt) (BB tt)
  finite_energy : ∀ tt, 0 ≤ tt → MemLp (BB tt) 2 volume
  dissipation : ∀ TT : ℝ, IntervalIntegrable (fun tt => (ohmic Om sg (JJ tt)).toReal) volume 0 TT
  work : ∀ᵐ tt, 0 < tt → IntegrableOn (fun xx => inner ℝ (cross (uu tt xx) (BB tt xx)) (JJ tt xx))
    (Om ∩ {xx | 0 < sg xx})
  power : ∀ TT : ℝ, IntervalIntegrable
    (fun tt => ∫ xx in Om ∩ {xx | 0 < sg xx}, inner ℝ (cross (uu tt xx) (BB tt xx)) (JJ tt xx))
    volume 0 TT
  balance : ∀ TT : ℝ, 0 ≤ TT →
    magneticEnergy mu0 (BB TT) + ∫ tt in (0 : ℝ)..TT, (ohmic Om sg (JJ tt)).toReal
      = magneticEnergy mu0 (BB 0) + ∫ tt in (0 : ℝ)..TT,
          ∫ xx in Om ∩ {xx | 0 < sg xx}, inner ℝ (cross (uu tt xx) (BB tt xx)) (JJ tt xx)

/-- A velocity gradient, `G x i j = ∂_i u_j (x)`. -/
abbrev GradField := E3 → Fin 3 → Fin 3 → ℝ

/-- The Frobenius norm `|S|` of the rate-of-strain tensor `S = (G + Gᵀ)/2`. -/
def strainNorm (GG : GradField) (xx : E3) : ℝ :=
  Real.sqrt (∑ ii, ∑ jj, ((GG xx ii jj + GG xx jj ii) / 2) ^ 2)

/-- Viscous dissipation `Φ_ν = 2ρν ∫_Ω |S(u)|²`, with values in `[0, ∞]`; `S(u)` is formed from the velocity gradient `G`. -/
def viscous (rho nu : ℝ) (Om : Set E3) (GG : GradField) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * rho * nu) * eLpNorm (strainNorm GG) 2 (volume.restrict Om) ^ 2

/-- `u ∈ H¹₀(Ω; ℝ³)` with weak gradient `G` (no-slip condition): `u` and `G` are the limits in
`L²(ℝ³)` of smooth fields with compact support in `Ω` and of their gradients, so both vanish outside `Ω`. -/
def IsNoSlip (Om : Set E3) (uu : E3 → E3) (GG : GradField) : Prop :=
  AEStronglyMeasurable uu volume ∧ (∀ ii jj, AEStronglyMeasurable (fun xx => GG xx ii jj) volume) ∧
  ∃ un : ℕ → E3 → E3, (∀ kk, ContDiff ℝ ∞ (un kk) ∧ HasCompactSupport (un kk) ∧
      tsupport (un kk) ⊆ Om) ∧
    Tendsto (fun kk => eLpNorm (fun xx => un kk xx - uu xx) 2 volume) atTop (𝓝 0) ∧
    ∀ ii jj, Tendsto (fun kk => eLpNorm (fun xx => fderiv ℝ (un kk) xx (basisVec ii) jj - GG xx ii jj)
      2 volume) atTop (𝓝 0)

/-! ## Theorems 1 and 3: the induction equation -/

/-- The system (ind)–(incomp) at one instant, in weak form. `Om` is the conductor, `Omfl ⊆ Om` the
fluid, `eta` the magnetic diffusivity on `Om`; `BB` is the magnetic field, `dB` its time derivative,
`EE` the electric field, `JJ` the current density and `uu` the velocity. The field is continuous on
`ℝ³` and `O(r⁻³)`, it is the field of the current `J` carried by `Ω` (no current sheets), Faraday's
law `∂ₜB = -∇ × E` holds on all of `ℝ³` in the sense of distributions, Ohm's law
`E = η ∇ × B - u × B` holds in `Ω`, the velocity is divergence free and tangential on `Ω_fl` and
vanishes in the solid part. -/
structure InductionAt (mu0 : ℝ) (Om Omfl : Set E3) (eta : E3 → ℝ) (uu BB dB EE JJ : E3 → E3) :
    Prop where
  field_cont : Continuous BB
  field_decay : ∃ CC R0 : ℝ, 0 < R0 ∧ ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3
  field : IsFieldOf mu0 Om JJ BB
  current : MemLp JJ 2 (volume.restrict Om)
  rate_int : LocallyIntegrable dB volume
  electric_int : LocallyIntegrable EE volume
  faraday : ∀ Ph : E3 → E3, ContDiff ℝ 1 Ph → HasCompactSupport Ph →
    ∫ xx, inner ℝ (dB xx) (Ph xx) = -∫ xx, inner ℝ (EE xx) (curl Ph xx)
  ohm : ∀ᵐ xx ∂(volume : Measure E3).restrict Om,
    EE xx = (mu0 * eta xx) • JJ xx - cross (uu xx) (BB xx)
  velocity : MemLp uu 2 (volume.restrict Om)
  incompressible : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph →
    ∫ xx in Omfl, inner ℝ (uu xx) (gradient ph xx) = 0
  solid : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, xx ∉ Omfl → uu xx = 0

/-- `F` is an absolutely continuous path in `L²(Ω)` on every interval `[0, T]` and `dF` is its time
derivative. Every `F ∈ H¹_loc([0, ∞); L²(Ω))` is of this kind after a change on a null set of times. -/
def HasTimeDerivative (Om : Set E3) (FF dF : ℝ → E3 → ℝ) : Prop :=
  ∃ YY dY : ℝ → Lp ℝ 2 ((volume : Measure E3).restrict Om),
    (∀ tt, 0 ≤ tt → YY tt =ᵐ[volume.restrict Om] FF tt) ∧
    (∀ᵐ tt, 0 < tt → dY tt =ᵐ[volume.restrict Om] dF tt) ∧
    ∀ TT, 0 ≤ TT → IntervalIntegrable dY volume 0 TT ∧ YY TT = YY 0 + ∫ tt in (0 : ℝ)..TT, dY tt

/-- `L ∈ [0, ∞]` is the long-time average `⟨F⟩ = lim (1/T_k) ∫₀^{T_k} F dt` along a sequence `T_k → ∞`, for a function `F`
that is measurable on `(0, ∞)`. -/
def IsTimeAverage (Tk : ℕ → ℝ) (FF : ℝ → ℝ≥0∞) (LL : ℝ≥0∞) : Prop :=
  AEMeasurable FF (volume.restrict (Ioi 0)) ∧
    Tendsto (fun kk => (ENNReal.ofReal (Tk kk))⁻¹ * ∫⁻ tt in Ioc 0 (Tk kk), FF tt) atTop (𝓝 LL)

/-- The radial field variable `w = r B_r = x·B`. -/
def radialField (BB : E3 → E3) (xx : E3) : ℝ := inner ℝ xx (BB xx)

/-- `w` has the weak gradient `G ∈ L²(ℝ³)` and zero mean on almost every sphere about the origin. -/
structure RadialTrial (ww : E3 → ℝ) (GG : E3 → E3) : Prop where
  locallyIntegrable : LocallyIntegrable ww volume
  gradient_mem : MemLp GG 2 volume
  weak_gradient : ∀ ph : E3 → ℝ, ContDiff ℝ ∞ ph → HasCompactSupport ph → ∀ ii,
    ∫ xx, ww xx * gradient ph xx ii = -∫ xx, GG xx ii * ph xx
  zero_mean : ∀ᵐ rr : ℝ, 0 < rr → ∫ om : S2, ww (rr • (om : E3)) ∂sphereMeasure = 0

/-- The eigenvalue `μ₁ = inf r_o² ∫_{ℝ³} |∇w|² / ∫_{S_{r_i,r_o}} w²` over functions `w` with zero mean
on spheres, for `0 ≤ r_i < r_o`. -/
def radialEigenvalue (ri ro : ℝ) : ℝ :=
  sInf {qq | ∃ ww GG, RadialTrial ww GG ∧ IntegrableOn (fun xx => ww xx ^ 2) (shell ri ro) ∧
    0 < ∫ xx in shell ri ro, ww xx ^ 2 ∧
    qq = ro ^ 2 * (∫ xx, ‖GG xx‖ ^ 2) / ∫ xx in shell ri ro, ww xx ^ 2}

/-- `BP` is the poloidal part of the solenoidal field `BB`: it is divergence free, has the radial
component of `BB`, and its curl has no radial component. -/
structure IsPoloidalPart (BB BP : E3 → E3) : Prop where
  memLp : MemLp BP 2 volume
  gauss : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph →
    ∫ xx, inner ℝ (BP xx) (gradient ph xx) = 0
  radial : ∀ᵐ xx, inner ℝ xx (BP xx) = radialField BB xx
  poloidal : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → HasCompactSupport ph →
    ∫ xx, inner ℝ (BP xx) (cross (gradient ph xx) xx) = 0

/-- The field `k = e_z × x = (-x₂, x₁, 0)`, of length `s`, the distance from the axis. -/
def azimuthal (xx : E3) : E3 := cross (basisVec 2) xx

/-- The azimuthal average of a scalar function that is integrable on circles about the axis. -/
def axMean (ff : E3 → ℝ) (xx : E3) : ℝ := (2 * Real.pi)⁻¹ * ∫ tt in (0 : ℝ)..2 * Real.pi, ff (rotZ tt xx)

/-- The azimuthal average of a vector field that is integrable on circles about the axis: the average of its rotated
copies. -/
def axMeanField (FF : E3 → E3) (xx : E3) : E3 :=
  (2 * Real.pi)⁻¹ • ∫ tt in (0 : ℝ)..2 * Real.pi, rotZ (-tt) (FF (rotZ tt xx))

/-- The poloidal flux function `ψ(s, z) = ∫₀ˢ ρ B̄_z(ρ, z) dρ`, written as
`∫₀¹ τ s² B̄_z(τ s, z) dτ`. -/
def poloidalFlux (BB : E3 → E3) (xx : E3) : ℝ :=
  (xx 0 ^ 2 + xx 1 ^ 2) * ∫ ta in (0 : ℝ)..1, ta * axMean (fun yy => BB yy 2) !₂[ta * xx 0, ta * xx 1, xx 2]

/-- `φ ∈ Ḣ¹_ax(ℝ³)`: an axisymmetric function in `L⁶(ℝ³)` with weak gradient `G ∈ L²(ℝ³)`. -/
structure AxisymmetricTrial (ph : E3 → ℝ) (GG : E3 → E3) : Prop where
  memLp : MemLp ph 6 volume
  gradient_mem : MemLp GG 2 volume
  weak_gradient : ∀ te : E3 → ℝ, ContDiff ℝ ∞ te → HasCompactSupport te → ∀ ii,
    ∫ xx, ph xx * gradient te xx ii = -∫ xx, GG xx ii * te xx
  axisymmetric : ∀ tt : ℝ, ∀ᵐ xx, ph (rotZ tt xx) = ph xx

/-- The weighted Poincaré eigenvalue
`Λ_D = inf ∫_{ℝ³} |∇φ|² / ∫_D s² φ²` over `φ ∈ Ḣ¹_ax(ℝ³)` with `∫_D s² φ² > 0`, for
bounded `D` of positive volume. -/
def cowlingEigenvalue (DD : Set E3) : ℝ :=
  sInf {qq | ∃ ph GG, AxisymmetricTrial ph GG ∧ 0 < ∫ xx in DD, (xx 0 ^ 2 + xx 1 ^ 2) * ph xx ^ 2 ∧
    qq = (∫ xx, ‖GG xx‖ ^ 2) / ∫ xx in DD, (xx 0 ^ 2 + xx 1 ^ 2) * ph xx ^ 2}

/-- The non-axisymmetric free-decay eigenvalue
`λ₁^na(Ω) = inf ∫_Ω |∇ × b|² / ∫_{ℝ³} |b|²` over divergence-free fields `b ≠ 0` in `L²(ℝ³)` without
azimuthal mean whose curl `K ∈ L²(Ω)` vanishes outside `Ω` (no current sheets), for bounded, open, nonempty `Ω`. -/
def decayEigenvalue (Om : Set E3) : ℝ :=
  sInf {qq | ∃ KK bb : E3 → E3, MemLp KK 2 (volume.restrict Om) ∧ IsFieldOf 1 Om KK bb ∧
    MemLp bb 2 volume ∧ axMeanField bb =ᵐ[volume] 0 ∧ 0 < ∫ xx, ‖bb xx‖ ^ 2 ∧
    qq = (∫ xx in Om, ‖KK xx‖ ^ 2) / ∫ xx, ‖bb xx‖ ^ 2}

/-- The magnetic energy `(1/2μ₀) ∫_S |B|²` of a region. -/
def magneticEnergyOn (mu0 : ℝ) (SS : Set E3) (BB : E3 → E3) : ℝ := (2 * mu0)⁻¹ * ∫ xx in SS, ‖BB xx‖ ^ 2

/-- A solution of the induction system with radial diffusivity `η(x) = h(|x|)`, `h ≥ η_min > 0`
Lipschitz, in the conductor `rc < r < ro` (`rc = ri`, or `rc = 0` for a solid conducting inner core)
with fluid shell `ri < r < ro`. At almost every time the system holds in the sense of `InductionAt`
and `w = r B_r` is continuously differentiable on `ℝ³`; `w` is an absolutely continuous path in
`L²` of the conductor with time derivative `x·∂ₜB`. -/
structure RadialDynamo (mu0 rc ri ro emin : ℝ) (hh : ℝ → ℝ) (uu BB dB EE JJ : ℝ → E3 → E3) : Prop where
  mu0_pos : 0 < mu0
  ri_nonneg : 0 ≤ ri
  ri_lt : ri < ro
  core : rc = ri ∨ rc = 0
  lipschitz : ∃ KK : NNReal, LipschitzWith KK hh
  emin_pos : 0 < emin
  lower : ∀ rr, emin ≤ hh rr
  at_time : ∀ᵐ tt, 0 < tt → InductionAt mu0 (shell rc ro) (shell ri ro) (fun xx => hh ‖xx‖)
    (uu tt) (BB tt) (dB tt) (EE tt) (JJ tt)
  regular : ∀ᵐ tt, 0 < tt → ContDiff ℝ 1 (radialField (BB tt))
  path : HasTimeDerivative (shell rc ro) (fun tt => radialField (BB tt)) (fun tt xx => inner ℝ xx (dB tt xx))

/-- The diffusivity-gradient parameter
`Θ_η = r_o²/(2 μ₁) sup_t ‖u_r η'/η²‖_{L^∞(Ω_fl)}`. -/
def gradientParameter (ri ro : ℝ) (hh : ℝ → ℝ) (uu : ℝ → E3 → E3) : ℝ≥0∞ :=
  ENNReal.ofReal (ro ^ 2 / (2 * radialEigenvalue ri ro)) *
    essSup (fun tt => eLpNorm (fun xx => (inner ℝ xx (uu tt xx) / ‖xx‖) * (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2)) ∞
      (volume.restrict (shell ri ro))) (volume.restrict (Ioi 0))

/-- The instantaneous radial Reynolds number `‖r u_r/η‖_{L^∞(Ω_fl)}`. -/
def radialReynolds (ri ro : ℝ) (hh : ℝ → ℝ) (uu : ℝ → E3 → E3) (tt : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun xx => inner ℝ xx (uu tt xx) / hh ‖xx‖) ∞ (volume.restrict (shell ri ro))

/-- The non-axisymmetric part `F' = F - F̄` of a vector field. -/
def nonaxisymmetric (FF : E3 → E3) (xx : E3) : E3 := FF xx - axMeanField FF xx

/-- The meridional part `F_⊥ = (F_s, F_z)` of a vector field. -/
def meridional (FF : E3 → E3) (xx : E3) : E3 :=
  FF xx - (inner ℝ (FF xx) (azimuthal xx) / ‖azimuthal xx‖ ^ 2) • azimuthal xx

/-- The distance `s` from the axis. -/
def axisDistance (xx : E3) : ℝ := Real.sqrt (xx 0 ^ 2 + xx 1 ^ 2)

/-- `s_max(D) = sup_D s` for bounded, nonempty `D`. -/
def axisRadius (DD : Set E3) : ℝ := sSup (axisDistance '' DD)

/-- A solution of the induction system with uniform diffusivity `η > 0` on an axisymmetric conductor
`Om`, with fluid `Omfl ⊆ Om` and non-axisymmetric velocity supported in the axisymmetric set
`Omd ⊆ Om`. At almost every time the system holds in the sense of `InductionAt`; the poloidal flux
function `ψ` of `B` is an absolutely continuous path in `L²(Ω)` whose time derivative is the flux
function of `∂ₜB`. -/
structure CowlingDynamo (mu0 eta : ℝ) (Om Omfl Omd : Set E3) (uu BB dB EE JJ : ℝ → E3 → E3) : Prop where
  mu0_pos : 0 < mu0
  eta_pos : 0 < eta
  isOpen : IsOpen Om
  bounded : Bornology.IsBounded Om
  axisymmetric : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om
  fluid_subset : Omfl ⊆ Om
  support_subset : Omd ⊆ Om
  support_meas : MeasurableSet Omd
  support_axisymmetric : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Omd ↔ xx ∈ Omd
  at_time : ∀ᵐ tt, 0 < tt → InductionAt mu0 Om Omfl (fun _ => eta) (uu tt) (BB tt) (dB tt) (EE tt) (JJ tt)
  support : ∀ᵐ tt, 0 < tt → ∀ᵐ xx ∂(volume : Measure E3).restrict Om, xx ∉ Omd →
    nonaxisymmetric (uu tt) xx = 0
  path : HasTimeDerivative Om (fun tt => poloidalFlux (BB tt)) (fun tt => poloidalFlux (dB tt))

/-- `g ∈ H¹₀(Ω)` for a continuously differentiable `g`: it is the limit in `H¹(Ω)` of smooth functions
with compact support in `Ω`. -/
def IsDirichlet (Om : Set E3) (gg : E3 → ℝ) : Prop :=
  ∃ gn : ℕ → E3 → ℝ, (∀ kk, ContDiff ℝ ∞ (gn kk) ∧ HasCompactSupport (gn kk) ∧ tsupport (gn kk) ⊆ Om) ∧
    Tendsto (fun kk => eLpNorm (fun xx => gn kk xx - gg xx) 2 (volume.restrict Om)) atTop (𝓝 0) ∧
    Tendsto (fun kk => eLpNorm (fun xx => gradient (gn kk) xx - gradient gg xx) 2 (volume.restrict Om))
      atTop (𝓝 0)

/-- The locally integrable function `F` has the weak gradient `G` in the open set `Ω`. -/
def HasWeakGradientOn (Om : Set E3) (FF : E3 → ℝ) (GG : E3 → E3) : Prop :=
  ∀ ph : E3 → ℝ, ContDiff ℝ ∞ ph → HasCompactSupport ph → tsupport ph ⊆ Om → ∀ ii,
    ∫ xx in Om, FF xx * gradient ph xx ii = -∫ xx in Om, GG xx ii * ph xx

/-- `G x i j = ∂_i u_j(x)` is the weak gradient of the velocity `u` in `Ω` and is square integrable there, so that
`u ∈ H¹(Ω; ℝ³)` when `u ∈ L²(Ω)`. -/
def IsVelocityGradient (Om : Set E3) (uu : E3 → E3) (GG : GradField) : Prop :=
  (∀ ii jj, MemLp (fun xx => GG xx ii jj) 2 (volume.restrict Om)) ∧
    ∀ jj, HasWeakGradientOn Om (fun xx => uu xx jj) (fun xx => !₂[GG xx 0 jj, GG xx 1 jj, GG xx 2 jj])

/-- The first Dirichlet eigenvalue `λ_D(Ω) = inf ∫_Ω |∇φ|² / ∫_Ω φ²` over `φ ∈ C_c^∞(Ω)`, `φ ≠ 0`,
for open, nonempty `Ω`. -/
def dirichletEigenvalue (Om : Set E3) : ℝ :=
  sInf {qq | ∃ ph : E3 → ℝ, ContDiff ℝ ∞ ph ∧ HasCompactSupport ph ∧ tsupport ph ⊆ Om ∧
    0 < ∫ xx in Om, ph xx ^ 2 ∧ qq = (∫ xx in Om, ‖gradient ph xx‖ ^ 2) / ∫ xx in Om, ph xx ^ 2}

/-- The data of Theorem 3(b) at one instant, for a solution of the induction system on an axisymmetric
conductor `Ω = Ω_fl`. `g = B̄_φ/s` in `Ω` is the restriction of a continuously differentiable function on `ℝ³`, vanishes on
the boundary and lies in `H¹₀(Ω)`; `dg = ∂ₜg ∈ L²(Ω)`; `W = Ω_rot = ū_φ/s ∈ W^{1,2}(Ω)` has the weak gradient `GW`;
`Sr = s⁻¹ [∇ × mean(u' × B')]_φ ∈ L¹(Ω)` in the sense of distributions away from the axis. In
products with `k = e_z × x`: `s² g = B̄·k`, `s² dg = mean(∂ₜB)·k`, `s² W = ū·k`. -/
structure ToroidalData (Om : Set E3) (uu BB dB : E3 → E3) (gg dg WW : E3 → ℝ) (GW : E3 → E3)
    (Sr : E3 → ℝ) : Prop where
  g_smooth : ContDiff ℝ 1 gg
  g_axisymmetric : ∀ tt : ℝ, ∀ xx, gg (rotZ tt xx) = gg xx
  g_field : ∀ xx ∈ Om, (xx 0 ^ 2 + xx 1 ^ 2) * gg xx = inner ℝ (axMeanField BB xx) (azimuthal xx)
  g_boundary : ∀ xx ∈ frontier Om, gg xx = 0
  g_dirichlet : IsDirichlet Om gg
  dg_mem : MemLp dg 2 (volume.restrict Om)
  dg_field : ∀ᵐ xx ∂(volume : Measure E3).restrict Om,
    (xx 0 ^ 2 + xx 1 ^ 2) * dg xx = inner ℝ (axMeanField dB xx) (azimuthal xx)
  w_mem : MemLp WW 2 (volume.restrict Om)
  gw_mem : MemLp GW 2 (volume.restrict Om)
  w_gradient : HasWeakGradientOn Om WW GW
  w_flow : ∀ᵐ xx ∂(volume : Measure E3).restrict Om,
    (xx 0 ^ 2 + xx 1 ^ 2) * WW xx = inner ℝ (axMeanField uu xx) (azimuthal xx)
  s_int : IntegrableOn Sr Om
  s_curl : ∀ ff : E3 → ℝ, ContDiff ℝ ∞ ff → HasCompactSupport ff →
    tsupport ff ⊆ Om ∩ {xx | azimuthal xx ≠ 0} → (∀ tt : ℝ, ∀ xx, ff (rotZ tt xx) = ff xx) →
    ∫ xx in Om, inner ℝ (cross (nonaxisymmetric uu xx) (nonaxisymmetric BB xx))
        (curl (fun yy => ff yy • azimuthal yy) xx)
      = ∫ xx in Om, ff xx * (xx 0 ^ 2 + xx 1 ^ 2) * Sr xx

/-! ## Definitions of single theorems -/

section

open scoped RealInnerProductSpace Gradient ENNReal NNReal

/-- The zonal solid harmonic `r^ℓ P_ℓ(cos θ) = ∑_m (-1)^m ℓ!/(4^m m!² (ℓ-2m)!) (x₁²+x₂²)^m x₃^{ℓ-2m}`. -/
def zonalPoly (ll : ℕ) : MvPolynomial (Fin 3) ℝ :=
  ∑ mm ∈ Finset.range (ll / 2 + 1), MvPolynomial.C ((-1 : ℝ) ^ mm * (ll.factorial : ℝ)
      / (4 ^ mm * (mm.factorial : ℝ) ^ 2 * ((ll - 2 * mm).factorial : ℝ)))
    * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) ^ mm * MvPolynomial.X 2 ^ (ll - 2 * mm)

/-- `c_ℓ = (ℓ+1)/(2ℓ+1) a^{ℓ+2} g_ℓ`. -/
def fluxCoefficient (aa : ℝ) (gg : ℕ → ℝ) (ll : ℕ) : ℝ :=
  ((ll : ℝ) + 1) / (2 * ll + 1) * aa ^ (ll + 2) * gg ll

/-- The `k`-th Legendre mode `α_k(r) = c_{k+1} r^{-(k+1)} - c_{k-1} r^{-(k-1)}` of the external flux
function, with `c_{-1} = c_0 = 0`. -/
def fluxMode (aa : ℝ) (gg : ℕ → ℝ) (kk : ℕ) (rr : ℝ) : ℝ :=
  fluxCoefficient aa gg (kk + 1) / rr ^ (kk + 1)
    - if kk ≤ 1 then 0 else fluxCoefficient aa gg (kk - 1) / rr ^ (kk - 1)

/-- The energy of the `k`-th mode: harmonic extension into the ball of radius `R` and the exterior. -/
def modeEnergy (aa RR : ℝ) (gg : ℕ → ℝ) (kk : ℕ) : ℝ :=
  4 * Real.pi / (2 * kk + 1) * (kk * RR * fluxMode aa gg kk RR ^ 2
    + ∫ rr in Ioi RR, (rr ^ 2 * deriv (fluxMode aa gg kk) rr ^ 2 + kk * (kk + 1) * fluxMode aa gg kk rr ^ 2))

/-- The entries of the quadratic form `Q_tot(a, R)`. -/
def zonalForm (aa RR : ℝ) (l1 l2 : ℕ) : ℝ :=
  if l1 = l2 then 4 * Real.pi * (((l1 : ℝ) + 1) ^ 2 * aa ^ (2 * l1 + 4) / ((2 * l1 + 1) ^ 2 * RR ^ (2 * l1 - 1)))
      * ((8 * (l1 : ℝ) ^ 2 + 8 * l1 - 2) / ((2 * l1 + 3) * (2 * l1 - 1)))
  else if l2 = l1 + 2 then -(4 * Real.pi * (((l1 : ℝ) + 1) * (l1 + 3) / ((2 * l1 + 1) * (2 * l1 + 5)))
      * (aa ^ (2 * l1 + 6) / RR ^ (2 * l1 + 1)))
  else if l1 = l2 + 2 then -(4 * Real.pi * (((l2 : ℝ) + 1) * (l2 + 3) / ((2 * l2 + 1) * (2 * l2 + 5)))
      * (aa ^ (2 * l2 + 6) / RR ^ (2 * l2 + 1)))
  else 0

/-- `‖s‖_{L⁶(D)}` for bounded `D`. -/
def axisNormSix (DD : Set E3) : ℝ := (eLpNorm axisDistance 6 (volume.restrict DD)).toReal

/-- The constant `μ₀ S₃² C² ‖s‖²_{L⁶(Ω_d)} / (ρν)` of (cowling_prodE). -/
def productConstant (mu0 rho nu CC : ℝ) (Omd : Set E3) : ℝ :=
  mu0 * sobolevS3 ^ 2 * CC ^ 2 * axisNormSix Omd ^ 2 / (rho * nu)

/-- The coefficient `2ρνη³ λ₁^na(Ω) / (μ₀ S₃² C² ‖s‖²_{L⁶(Ω_d)})` of (cowling_prodPhi). -/
def productCoefficient (mu0 eta rho nu CC : ℝ) (Om Omd : Set E3) : ℝ :=
  2 * rho * nu * eta ^ 3 * decayEigenvalue Om / (mu0 * sobolevS3 ^ 2 * CC ^ 2 * axisNormSix Omd ^ 2)

/-- The gradient of the azimuthal average of a velocity with gradient `G x i j = ∂_i u_j(x)`: the average
of the rotated gradients. -/
def axMeanTensor (GG : GradField) (xx : E3) (ii jj : Fin 3) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ tt in (0 : ℝ)..2 * Real.pi,
    ∑ aa, ∑ bb, rotZ tt (basisVec ii) aa * rotZ tt (basisVec jj) bb * GG (rotZ tt xx) aa bb

/-- The gradient of the non-axisymmetric velocity `u' = u - ū`. -/
def nonaxisymmetricTensor (GG : GradField) (xx : E3) (ii jj : Fin 3) : ℝ :=
  GG xx ii jj - axMeanTensor GG xx ii jj

/-- The solid ellipsoid with semi-axes `a 0, a 1, a 2 > 0`. -/
def ellipsoid (aa : Fin 3 → ℝ) : Set E3 := {xx | ∑ ii, xx ii ^ 2 / aa ii ^ 2 < 1}

/-- The Neumann potential `φ_k = (a_i² - a_j²)/(a_i² + a_j²) x_i x_j`, `(i, j, k)` cyclic. -/
def dipolePotential (ax : Fin 3 → ℝ) (kk : Fin 3) (xx : E3) : ℝ :=
  (ax (kk + 1) ^ 2 - ax (kk + 2) ^ 2) / (ax (kk + 1) ^ 2 + ax (kk + 2) ^ 2)
    * (xx (kk + 1) * xx (kk + 2))

/-- The closed-form minimum of the triaxial dipole law. -/
def triaxialMinimum (mu0 aa sg0 : ℝ) (ax gg : Fin 3 → ℝ) : ℝ :=
  60 * Real.pi * aa ^ 6 / (mu0 ^ 2 * sg0 * (ax 0 * ax 1 * ax 2))
    * ((ax 0 ^ 2 + ax 1 ^ 2) / (ax 0 ^ 2 * ax 1 ^ 2) * gg 2 ^ 2
      + (ax 1 ^ 2 + ax 2 ^ 2) / (ax 1 ^ 2 * ax 2 ^ 2) * gg 0 ^ 2
      + (ax 2 ^ 2 + ax 0 ^ 2) / (ax 2 ^ 2 * ax 0 ^ 2) * gg 1 ^ 2)

/-- The quadrature `Φ_min(r) = ∑ c_α / ∫₀ʳ σ ρ^{n_α} dρ` with values in `[0, ∞]`, infinite when a
required moment vanishes. -/
def quadrature {ι : Type*} [Fintype ι] (sg : ℝ → ℝ) (cc : ι → ℝ) (nn : ι → ℕ) (rr : ℝ) : ℝ≥0∞ :=
  ∑ al, ENNReal.ofReal (cc al) / ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al)

/-- The coefficients `(4π/μ₀²) (ℓ+1)(2ℓ+1)/ℓ a^{2ℓ+4} g²` of the radial quadrature. -/
def quadratureCoefficient {ι : Type*} (mu0 aa : ℝ) (SS : MultipoleFamily ι) (gg : ι → ℝ) (al : ι) : ℝ :=
  4 * Real.pi / mu0 ^ 2 * (((SS.deg al : ℝ) + 1) * (2 * SS.deg al + 1) / SS.deg al
    * aa ^ (2 * SS.deg al + 4)) * gg al ^ 2

/-- The line integral `2π ∫_{Ω ∩ {s=0}} g(0,z)² dz`. -/
def axisIntegral (Om : Set E3) (gg : E3 → ℝ) : ℝ :=
  2 * Real.pi * ∫ zz in {zz : ℝ | (!₂[0, 0, zz] : E3) ∈ Om}, gg !₂[0, 0, zz] ^ 2

/-- A solution of the induction system with uniform `η` on an axisymmetric conductor `Ω = Ω_fl`,
together with the data `g = B̄_φ/s`, `Ω_rot = ū_φ/s` and the toroidal induction of the
non-axisymmetric fields at almost every time; `g` is an absolutely continuous path in `L²(Ω)`. -/
structure ToroidalDynamo (mu0 eta : ℝ) (Om : Set E3) (uu BB dB EE JJ : ℝ → E3 → E3)
    (gg dg WW : ℝ → E3 → ℝ) (GW : ℝ → E3 → E3) (Sr : ℝ → E3 → ℝ) : Prop where
  mu0_pos : 0 < mu0
  eta_pos : 0 < eta
  isOpen : IsOpen Om
  bounded : Bornology.IsBounded Om
  axisymmetric : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om
  at_time : ∀ᵐ tt, 0 < tt → InductionAt mu0 Om Om (fun _ => eta) (uu tt) (BB tt) (dB tt) (EE tt) (JJ tt)
  data : ∀ᵐ tt, 0 < tt → ToroidalData Om (uu tt) (BB tt) (dB tt) (gg tt) (dg tt) (WW tt) (GW tt) (Sr tt)
  path : HasTimeDerivative Om gg dg

/-- The axisymmetric toroidal energy `E_T^ax = (1/2μ₀) ∫_Ω |B̄_φ|²`, `B̄_φ φ̂ = g k`. -/
def toroidalEnergy (mu0 : ℝ) (Om : Set E3) (gv : E3 → ℝ) : ℝ :=
  magneticEnergyOn mu0 Om (fun xx => gv xx • azimuthal xx)

/-- The viscous floor
`Φ_{ν,min} = 2ρν / (μ₀² S₃² C² σmax ‖σ‖_{L³(Ω)})` of Theorem 4(b), where `C` is the constant of the
Korn–Sobolev inequality of the velocity class. -/
def viscousFloor (rho nu mu0 CC smax : ℝ) (Om : Set E3) (sg : E3 → ℝ) : ℝ :=
  2 * rho * nu / (mu0 ^ 2 * sobolevS3 ^ 2 * CC ^ 2 * smax
    * (eLpNorm sg 3 (volume.restrict Om)).toReal)

end

end DynamoLaws
