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
          * ⟪cross (nonaxisymmetric (uu tt) xx) (nonaxisymmetric (BB tt) xx), azimuthal xx⟫) tt := by
  sorry

/-- **Theorem 1, positivity of the two eigenvalues**: `Λ_D > 0` for bounded measurable `D` with
nonempty interior, and `λ₁^na(Ω) > 0` for bounded, open, nonempty `Ω`. -/
theorem theorem_1_eigenvalues_pos :
    (∀ DD : Set E3, MeasurableSet DD → Bornology.IsBounded DD → (interior DD).Nonempty →
      0 < cowlingEigenvalue DD) ∧
    ∀ Om : Set E3, IsOpen Om → Bornology.IsBounded Om → Om.Nonempty → 0 < decayEigenvalue Om := by
  sorry

/-- **The solution classes have members.** In a conducting ball at rest there is a freely decaying axisymmetric field
that is a solution in the sense of `CowlingDynamo`, `RadialDynamo` and `DissipativeSolution`, with nonzero poloidal
flux at all times. -/
theorem solution_free_decay {mu0 eta RR : ℝ} (hmu : 0 < mu0) (he : 0 < eta) (hR : 0 < RR) :
    ∃ BB dB EE JJ : ℝ → E3 → E3,
      CowlingDynamo mu0 eta (Metric.ball 0 RR) (Metric.ball 0 RR) (Metric.ball 0 RR) (fun _ _ => 0) BB dB EE JJ ∧
      RadialDynamo mu0 0 0 RR eta (fun _ => eta) (fun _ _ => 0) BB dB EE JJ ∧
      DissipativeSolution mu0 (Metric.ball 0 RR) (fun _ => (mu0 * eta)⁻¹) (fun _ _ => 0) BB JJ ∧
      ∀ tt, 0 < ∫ xx, ‖∇ (poloidalFlux (BB tt)) xx‖ ^ 2 := by
  sorry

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
    ENNReal.ofReal (eta ^ 2 * cowlingEigenvalue Omd) * LG ≤ LR := by
  sorry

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
    ENNReal.ofReal (eta ^ 2) * LG ≤ ENNReal.ofReal (axisRadius Omd ^ 2 * sobolevS3 ^ 2) * LR := by
  sorry

/-- **Theorem 1(a), balls**: `Λ_{B_r} = c_Λ / r⁴` with `c_Λ = Λ_{B_1}`. -/
theorem theorem_1_a_ball {rr : ℝ} (hr : 0 < rr) :
    cowlingEigenvalue (Metric.ball 0 rr) = cowlingEigenvalue (Metric.ball 0 1) / rr ^ 4 := by
  sorry

/-- **Theorem 1(a), enclosure of the constant** `c_Λ = Λ_{B_1}`:
`6.523903979711076 < c_Λ < 6.523903979711078`. -/
theorem theorem_1_a_enclosure :
    6.523903979711076 < cowlingEigenvalue (Metric.ball 0 1) ∧
      cowlingEigenvalue (Metric.ball 0 1) < 6.523903979711078 := by
  sorry

/-- **Theorem 1(a), free decay in a ball**: `λ₁^na(B_R) = π²/R²`. -/
theorem theorem_1_a_decay_ball {RR : ℝ} (hR : 0 < RR) :
    decayEigenvalue (Metric.ball 0 RR) = Real.pi ^ 2 / RR ^ 2 := by
  sorry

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
  sorry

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
  sorry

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
    ∑ kk ∈ Finset.range (KK + 1), modeEnergy aa RR gg kk ≤ ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2 := by
  sorry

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
  sorry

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
  sorry

/-- **Theorem 1(a), sharpness of the pure dipole floor.** The constant `224π/45` is the best possible for the ball:
for every `ε > 0` there is a continuous field of a current in the ball of radius `R`, with a pure zonal dipole of
coefficient `g` as its external zonal field, and `∫_{ℝ³} |∇ψ|² < (224π/45) a⁶ g²/R + ε`. -/
theorem theorem_1_a_dipole_sharp {mu0 aa RR gg ep : ℝ} (hmu : 0 < mu0) (ha : 0 < aa) (hR : 0 < RR) (hep : 0 < ep) :
    ∃ JJ BB : E3 → E3, MemLp JJ 2 (volume.restrict (Metric.ball 0 RR)) ∧ Continuous BB ∧
      (∃ CC R0 : ℝ, 0 < R0 ∧ ∀ xx, R0 ≤ ‖xx‖ → ‖BB xx‖ ≤ CC / ‖xx‖ ^ 3) ∧
      IsFieldOf mu0 (Metric.ball 0 RR) JJ BB ∧
      HasGaussCoefficient (Metric.ball 0 RR) BB aa 1 (zonalPoly 1) gg ∧
      (∀ ll, 2 ≤ ll → HasGaussCoefficient (Metric.ball 0 RR) BB aa ll (zonalPoly ll) 0) ∧
      ∫ xx, ‖∇ (poloidalFlux BB) xx‖ ^ 2 < 224 * Real.pi / 45 * (aa ^ 6 * gg ^ 2 / RR) + ep := by
  sorry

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
    ENNReal.ofReal (eta ^ 2) * LG ≤ ENNReal.ofReal (productConstant mu0 rho nu C1 Omd) * LR := by
  sorry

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
      ≤ ENNReal.ofReal (productConstant mu0 rho nu C1 Omd) * (ENNReal.ofReal MM * LE) := by
  sorry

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
    ENNReal.ofReal (productCoefficient mu0 eta rho nu C1 Om Omd) * LG ≤ LR := by
  sorry

/-- **Theorem 1(b), no-slip constant.** For an incompressible non-axisymmetric velocity in
`H¹₀(Ω_d; ℝ³)` the constant `C = √2 S₃` is admissible. -/
theorem theorem_1_b_noSlip_constant {Omd : Set E3} (hO : IsOpen Omd)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Omd ↔ xx ∈ Omd) {uv : E3 → E3} (huv : MemLp uv 2 (volume.restrict Omd))
    {GG : GradField}
    (hns : IsNoSlip Omd (Omd.indicator (nonaxisymmetric uv)) GG)
    (hdiv : ∀ᵐ xx, ∑ ii, GG xx ii ii = 0) :
    eLpNorm (nonaxisymmetric uv) 6 (volume.restrict Omd)
      ≤ ENNReal.ofReal (Real.sqrt 2 * sobolevS3) * eLpNorm (strainNorm GG) 2 (volume.restrict Omd) := by
  sorry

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
      / (mu0 * sobolevS3 ^ 4 * (64 * Real.pi / 315) ^ (1 / 3 : ℝ) * RR ^ 5)) * LG ≤ LR := by
  sorry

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
      ≤ ohmic Om (fun _ => (mu0 * eta)⁻¹) JJ + viscous rho nu Omfl GG := by
  sorry

/-! ## Theorem 2 -/

/-- **Theorem 2, the constraint.** For a bounded open conductor the admissible currents are exactly the currents
`J ∈ H₀(div 0; Ω)` whose magnetic field has the prescribed external Gauss coefficients `g_α`: the moments
`∫_Ω J·w_α = κ_α g_α` in `admissible` say the same as `B = -∇Ψ` outside with the coefficients `g_α`. -/
theorem theorem_2_admissible {ι : Type*} {mu0 aa : ℝ} (hmu : 0 < mu0) (ha : 0 < aa) {Om : Set E3} (hO : IsOpen Om)
    (hb : Bornology.IsBounded Om) (SS : MultipoleFamily ι) (gg : ι → ℝ) (JJ : L2V Om) :
    JJ ∈ admissible mu0 aa Om SS gg ↔ JJ ∈ solenoidal Om ∧ ∃ BB : E3 → E3, MemLp BB 2 volume ∧
      IsFieldOf mu0 Om JJ BB ∧ ∀ al, HasGaussCoefficient Om BB aa (SS.deg al) (SS.poly al) (gg al) := by
  sorry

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
          JJ = J0 := by
  sorry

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
          ≤ gg ⬝ᵥ ((gramProj mu0 aa Om sg SS GG)⁻¹ *ᵥ gg) := by
  sorry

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
      gramProj mu0 aa Om sg SS GG al be = gramMatrix mu0 aa Om sg SS al be := by
  sorry

/-- **Theorem 2(c), coupling on oblate spheroids.** For `a_e > c_p > 0` all zonal pairs of equal parity
`1 ≤ ℓ < ℓ' = ℓ + 2k` are coupled, with strict sign `(-1)^k`. -/
theorem theorem_2_c_coupling_sign {ae cp : ℝ} (hc : 0 < cp) (hac : cp < ae) {ll kk : ℕ} (hl : 1 ≤ ll)
    (hk : 1 ≤ kk) :
    0 < (-1 : ℝ) ^ kk * ∫ xx in ellipsoid ![ae, ae, cp],
      ⟪toroidal (zonalPoly ll) xx, toroidal (zonalPoly (ll + 2 * kk)) xx⟫ := by
  sorry

/-- **Theorem 2(c), explicit couplings** of the zonal degrees 1, 3 and 1, 5 on the spheroid. -/
theorem theorem_2_c_coupling_values {ae cp : ℝ} (ha : 0 < ae) (hc : 0 < cp) :
    ∫ xx in ellipsoid ![ae, ae, cp], ⟪toroidal (zonalPoly 1) xx, toroidal (zonalPoly 3) xx⟫
        = -(16 * Real.pi / 35) * ae ^ 4 * cp * (ae ^ 2 - cp ^ 2) ∧
      ∫ xx in ellipsoid ![ae, ae, cp], ⟪toroidal (zonalPoly 1) xx, toroidal (zonalPoly 5) xx⟫
        = 8 * Real.pi / 21 * ae ^ 4 * cp * (ae ^ 2 - cp ^ 2) ^ 2 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- **Theorem 2(d), the quadrature is the minimum of part (a)** on every ball whose
moments are positive, for `σ ≥ 0` in `L²` of the ball. -/
theorem theorem_2_d_quadrature {ι : Type*} [Fintype ι] {mu0 aa ro : ℝ} (hmu : 0 < mu0) (ha : 0 < aa)
    (SS : MultipoleFamily ι) (hro : 0 < ro) {sg : ℝ → ℝ} (hsm : Measurable sg) (hs0 : ∀ rr, 0 ≤ sg rr)
    (hL : MemLp (fun xx : E3 => sg ‖xx‖) 2 (volume.restrict (shell 0 ro)))
    (hmom : ∀ al, 0 < ∫ rr in (0 : ℝ)..ro, sg rr * rr ^ (2 * SS.deg al + 2)) (gg : ι → ℝ) :
    quadrature sg (quadratureCoefficient mu0 aa SS gg) (fun al => 2 * SS.deg al + 2) ro
      = ⨅ JJ ∈ admissible mu0 aa (shell 0 ro) SS gg, ohmic (shell 0 ro) (fun xx => sg ‖xx‖) JJ := by
  sorry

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
        ohmic (ellipsoid ![rr, rr, (1 - ff) * rr]) (fun _ => s0) KK) ≤ LL} ≤ rd := by
  sorry

/-! ## Theorem 3 -/

/-- **Theorem 3, the eigenvalue `μ₁`**, for `0 ≤ r_i < r_o`: it is positive and depends only on `χ = r_i/r_o`, `μ₁(0) = π²`, and
`(1-χ) μ₁(χ) → 3` as `χ → 1⁻`. -/
theorem theorem_3_eigenvalue :
    (∀ ri ro : ℝ, 0 ≤ ri → ri < ro →
      0 < radialEigenvalue ri ro ∧ radialEigenvalue ri ro = radialEigenvalue (ri / ro) 1) ∧
    (∀ ro : ℝ, 0 < ro → radialEigenvalue 0 ro = Real.pi ^ 2) ∧
    Tendsto (fun ch => (1 - ch) * radialEigenvalue ch 1) (𝓝[<] 1) (𝓝 3) := by
  sorry

/-- **Theorem 3(a), radial flux identity.** For almost every `t > 0`, with `w = r B_r`,
`½ d/dt ∫_{Ω_cond} w²/η = -∫_{ℝ³} |∇w|² - ∫_{Ω_fl} (r u_r/η) B·∇w + ½ ∫_{Ω_fl} w² u_r η'/η²`. -/
theorem theorem_3_a_identity {mu0 rc ri ro emin : ℝ} {hh : ℝ → ℝ} {uu BB dB EE JJ : ℝ → E3 → E3}
    (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ) :
    ∀ᵐ tt, 0 < tt → HasDerivAt (fun ta => (1 / 2) * ∫ xx in shell rc ro,
        (hh ‖xx‖)⁻¹ * radialField (BB ta) xx ^ 2)
      (-(∫ xx, ‖∇ (radialField (BB tt)) xx‖ ^ 2)
        + (-(∫ xx in shell ri ro, ⟪xx, uu tt xx⟫ / hh ‖xx‖ * ⟪BB tt xx, ∇ (radialField (BB tt)) xx⟫)
          + (1 / 2) * ∫ xx in shell ri ro, radialField (BB tt) xx ^ 2 * (⟪xx, uu tt xx⟫ / ‖xx‖)
            * (deriv hh ‖xx‖ / hh ‖xx‖ ^ 2))) tt := by
  sorry

/-- **Theorem 3(a), decay.** Without radial flow, `∫_{Ω_cond} η⁻¹ w²` decays at least at the rate
`2 η_min μ₁(χ_cond)/r_o²` under any toroidal flow and any Lipschitz radial diffusivity `η ≥ η_min > 0`. -/
theorem theorem_3_a_decay {mu0 rc ri ro emin : ℝ} {hh : ℝ → ℝ} {uu BB dB EE JJ : ℝ → E3 → E3}
    (hS : RadialDynamo mu0 rc ri ro emin hh uu BB dB EE JJ)
    (hu : ∀ᵐ tt, 0 < tt → ∀ᵐ xx ∂(volume : Measure E3).restrict (shell ri ro), ⟪xx, uu tt xx⟫ = 0)
    {TT : ℝ} (hT : 0 ≤ TT) :
    ∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * radialField (BB TT) xx ^ 2
      ≤ (∫ xx in shell rc ro, (hh ‖xx‖)⁻¹ * radialField (BB 0) xx ^ 2)
        * Real.exp (-(2 * emin * radialEigenvalue rc ro / ro ^ 2) * TT) := by
  sorry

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
    2 * (1 - gradientParameter ri ro hh uu) ^ 2 * LP ≤ LR := by
  sorry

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
      ≤ essSup (radialReynolds ri ro hh uu) (volume.restrict (Ioi 0)) ^ 2 * LE := by
  sorry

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
    ENNReal.ofReal (2 * (1 - (gradientParameter ri ro hh uu).toReal) ^ 2 / Rm ^ 2 - 1) * LP ≤ LT := by
  sorry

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
  sorry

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
    (hLT : IsTimeAverage Tk (fun tt => ENNReal.ofReal (toroidalEnergy mu0 Om (gg tt))) LT) : LT = 0 := by
  sorry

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
      LT ≤ ENNReal.ofReal (axisRadius Om ^ 2 / (eta ^ 2 * dirichletEigenvalue Om ^ 2)) * LR := by
  sorry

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
      * (essSup (fun tt => eLpNorm (GW tt) ∞ (volume.restrict Om)) (volume.restrict (Ioi 0)) ^ 2 * LE) := by
  sorry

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
        * ∫ tt in (0 : ℝ)..TT, (ohmic Om sg (JJ tt)).toReal := by
  sorry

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
      * eLpNorm (fun xx => Real.sqrt (sg xx)) rr (volume.restrict Om) := by
  sorry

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
  sorry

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
      ≤ essSup (fun tt => viscous rho nu Om (GG tt)) (volume.restrict (Ioi 0)) := by
  sorry

/-- **Theorem 4(b) for no-slip velocities.** For incompressible velocities in `H¹₀(Ω; ℝ³)` the
floor holds with `C = √2 S₃`. -/
theorem theorem_4_b_noSlip {mu0 : ℝ} {Om : Set E3} {sg : E3 → ℝ} {uu BB JJ : ℝ → E3 → E3}
    (hS : DissipativeSolution mu0 Om sg uu BB JJ) {smax rho nu : ℝ}
    (hhi : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, sg xx ≤ smax) (hrho : 0 < rho) (hnu : 0 < nu)
    {GG : ℝ → GradField} (hns : ∀ᵐ tt, 0 < tt → IsNoSlip Om (uu tt) (GG tt))
    (hdiv : ∀ᵐ tt, 0 < tt → ∀ᵐ xx, ∑ ii, GG tt xx ii ii = 0)
    (hsus : Tendsto (fun TT => ∫ tt in (0 : ℝ)..TT, (ohmic Om sg (JJ tt)).toReal) atTop atTop) :
    ENNReal.ofReal (viscousFloor rho nu mu0 (Real.sqrt 2 * sobolevS3) smax Om sg)
      ≤ essSup (fun tt => viscous rho nu Om (GG tt)) (volume.restrict (Ioi 0)) := by
  sorry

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
      ≤ essSup (fun tt => viscous rho nu (Metric.ball 0 RR) (GG tt)) (volume.restrict (Ioi 0)) := by
  sorry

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
      ≤ ohmic Om sg Jv + viscous rho nu Om GG := by
  sorry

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
      ≤ ‖(((rd ^ 2)⁻¹ : ℝ) : ℂ) • YY rd‖ := by
  sorry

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
      ≤ ‖YY rd‖ * ‖Y1 rd‖ := by
  sorry

/-- **Theorem 5(b), sharpness of the rate.** For either sign `ε` there are modes `y_Q` (with `m = 1`) for
the constant detunings `q = ε Q`, `Q > 0`, for which the logarithm of
`‖y_Q(rd)‖ ‖∂_r y_Q(rd)‖ / ‖y_Q(Ro)‖²` divided by `√(2Q) (Ro - rd)` tends to `1` as `Q → ∞`. -/
theorem theorem_5_b_sharp {rd Ro : ℝ} (hd : 0 < rd) (hR : rd < Ro) {ee : ℝ} (hee : ee = 1 ∨ ee = -1) :
    ∃ YY Y1 : ℝ → ℝ → L2S,
      (∀ QQ, 0 < QQ → ∃ Y2 Lap ext : ℝ → L2S, ∃ Yh : ℕ → L2S,
        SkinMode rd Ro 1 (fun _ _ => ee * QQ) (YY QQ) (Y1 QQ) Y2 Lap Yh ext) ∧
      Tendsto (fun QQ : ℝ => Real.log (‖YY QQ rd‖ * ‖Y1 QQ rd‖ / ‖YY QQ Ro‖ ^ 2)
        / (Real.sqrt (2 * QQ) * (Ro - rd))) atTop (𝓝 1) := by
  sorry

end DynamoLaws.Paper
