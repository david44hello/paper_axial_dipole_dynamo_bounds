# Reading guide

Theorem numbers as in version 1 of the paper, *No Uniform Axisymmetric Conductor Can Sustain an Axial Magnetic Dipole Without a Minimum Product of Flow and Field Asymmetry*.

## Where to start

Read [`RegistryChallenge.lean`](RegistryChallenge.lean): it holds every definition and every compared statement in one file. [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) puts each statement beside the printed claim.

The comments are short descriptions, also those above the compared theorems. They do not repeat every hypothesis: often they leave out the solution class, the gradient of the velocity or the sign of a constant. What is proved is the Lean statement below the comment.

## Files

- [`DynamoLaws/Defs.lean`](DynamoLaws/Defs.lean): all definitions of the statements, from the sphere to the solution classes
- [`DynamoLaws/Paper/Statements.lean`](DynamoLaws/Paper/Statements.lean): the compared statements
- [`RegistryChallenge.lean`](RegistryChallenge.lean): one file that depends only on Mathlib: all definitions and statements, without proofs
- [`DynamoLaws/Induction/`](DynamoLaws/Induction/): Theorems 1 and 3: flux functions, weak induction equation, eigenvalues, averages (`Theorem1.lean`, `Theorem1b.lean`, `Theorem1c.lean`, `SteadyPower.lean`, `DipoleFloor.lean`, `MultipoleFloor.lean`, `CowlingConstant.lean`, `Theorem3a.lean`, `Partition.lean`, `RadialEigenvalue.lean`, `Theorem3b.lean`)
- [`DynamoLaws/Gubbins/`](DynamoLaws/Gubbins/): Theorem 2: solid harmonics, moments, the constrained minimization, ellipsoids
- [`DynamoLaws/Riesz/`](DynamoLaws/Riesz/): Theorem 4: the Biot–Savart operator, interpolation, the sharp Sobolev constant, Korn's inequality for no-slip fields
- [`DynamoLaws/Skin/`](DynamoLaws/Skin/): Theorem 5: the mode equation and its explicit solution for the sharpness
- [`DynamoLaws/Sphere/`](DynamoLaws/Sphere/): integration by parts and spectral gaps on the unit sphere
- [`DynamoLaws/Support/MagneticThreshold/`](DynamoLaws/Support/MagneticThreshold/): the sharp Sobolev inequality by symmetrization, from an earlier library of the author

## Outside results

There are none. Every step that the paper takes from the literature for these statements is proved here.

## How the statements compare with the paper

**Solutions.** The paper speaks of sufficiently regular solutions. Lean uses weak solution classes, so that each theorem says exactly what it needs:

- `InductionAt` is the system at one instant: the field is continuous on `ℝ³` and `O(r⁻³)`; Ampère's law with the current carried by `Ω`, Gauss's law and Faraday's law hold on `ℝ³` in the sense of distributions; Ohm's law holds almost everywhere in `Ω`; the current is in `L²(Ω)`, the electric field and `∂ₜB` are locally integrable; the velocity is in `L²(Ω)`, divergence free and tangential on the fluid domain (in weak form) and zero in the solid part.
- `CowlingDynamo`, `RadialDynamo` and `ToroidalDynamo` ask for this at almost every time, and that `ψ`, `w = x·B` or `g = B̄_φ/s` is an absolutely continuous path in `L²` with the expected time derivative. Every path in `H¹_loc([0,∞); L²)` is of this kind after a change on a null set of times.
- `CowlingDynamo` and `ToroidalDynamo` have a uniform diffusivity `η > 0` and a bounded open axisymmetric conductor; in `CowlingDynamo` the non-axisymmetric velocity vanishes outside an axisymmetric set `Ω_d`. `RadialDynamo` has a ball or a spherical shell as conductor and a radial Lipschitz diffusivity `η ≥ η_min > 0`.
- `RadialDynamo` asks in addition that `x·B` is continuously differentiable on `ℝ³`. `ToroidalDynamo` asks that the angular velocity `Ω_rot = ū_φ/s` is in `H¹(Ω)` and that `g` is the restriction of a continuously differentiable function on `ℝ³` (on a Lipschitz domain this is the same as `C¹` up to the boundary), vanishes on the boundary and lies in `H¹₀(Ω)`; the condition `g ∈ H²` of the paper is not needed.
- `DissipativeSolution` (Theorem 4) asks for a current in `L²(Ω)`, for Ampère's and Gauss's laws on `ℝ³` in the weak sense at almost every time, for finite magnetic energy at every time, for an integrable power density and a locally integrable dissipation, and for the energy balance in integrated form. That the field is then the Biot–Savart field of the current is proved.
- `SkinMode` (Theorem 5) describes a mode with azimuthal number `m ≠ 0` and bounded real detuning as an `L²(S²; ℂ)`-valued function of `r` with absolutely continuous derivative and weak spherical Laplacian, matched to a convergent series of decaying solid harmonics. `theorem_5_b_sharp` exhibits explicit modes, so this class is not empty.

**Domains.** The statements hold for bounded open sets; the Lipschitz and connectedness conditions of the paper do not occur in them. They matter for reading Theorem 2, see "Currents and multipoles" below.

**Members.** `solution_free_decay` exhibits a freely decaying field with nonzero poloidal flux in the classes `CowlingDynamo`, `RadialDynamo` and `DissipativeSolution`. The theorems do not claim that maintained fields exist.

**Averages.** `IsTimeAverage` is the limit along a sequence `T_k → ∞` with values in `[0, ∞]`, for a quantity that is measurable in time. A steady solution is a solution that does not depend on time; its storage is bounded and its averages are its values. Suprema in time are essential suprema, which makes lower bounds for them stronger.

**Currents and multipoles (Theorem 2).** `gradSpace Om` is the closure in `L²(Ω; ℝ³)` of the restrictions of gradients of `C¹` functions on `ℝ³`, and `solenoidal Om` is its orthogonal complement. On the bounded connected Lipschitz domains of the paper these are the space of gradients of `H¹(Ω)` and the space `H₀(div 0; Ω)`. For a general bounded open set, for example a ball with a slit, there can be more `H¹` gradients, and the Lean results speak about the two spaces just defined. `MultipoleFamily` is a family of harmonic homogeneous polynomials of positive degrees with the Schmidt normalization, orthogonal on the unit sphere; the real solid harmonics of the paper are such families. Prescribed coefficients enter as moments of the current; `theorem_2_admissible` proves for every such current that its magnetic field exists and that the moments say the same as the prescribed external Gauss coefficients of this field.

**Velocity gradients.** A `GradField` holds the partial derivatives of the velocity. `IsVelocityGradient` says that it is the weak gradient and square integrable, so that the velocity is in `H¹`; `IsNoSlip` says that velocity and gradient are limits of smooth fields with compact support. The Korn–Sobolev inequality is a hypothesis for a given constant, as in the paper; for no-slip velocities it is proved.

**Normalizations.** The numbers of the theorems refer to these quantities; the definitions stand in `DynamoLaws/Defs.lean`:

- `ψ(s, z) = ∫₀ˢ ρ B̄_z dρ`. The floors `16π/9` and `224π/45` are the factors of `a⁶ g²/R` in lower bounds for `∫ |∇ψ|²` over `ℝ³`, without the factor `1/(2μ₀)` of a magnetic energy; `a` is the reference radius of the Gauss coefficient `g`.
- `Λ_D` is the infimum of `∫ |∇φ|²` over `ℝ³` divided by `∫_D s² φ²`, for axisymmetric `φ`, and `c_Λ` is its value for the unit ball.
- `λ₁ⁿᵃ(Ω)` is the infimum of `∫_Ω |∇ × b|² / ∫ |b|²` over divergence-free fields without azimuthal mean whose curl vanishes outside `Ω`. It is an inverse length squared; `η λ₁ⁿᵃ` is a decay rate.
- `μ₁` is the infimum of `r_o² ∫ |∇w|²` over `ℝ³` divided by `∫ w²` over the shell, for functions with zero mean on spheres.
- `S₃ = 3^(-1/2) (4/π²)^(1/3)`, so that `‖f‖₆ ≤ S₃ ‖∇f‖₂`. The constant `C` stands in `‖u‖₆ ≤ C ‖S(u)‖₂` with `S(u) = (∇u + ∇uᵀ)/2`, and the viscous dissipation is `2ρν ∫ |S(u)|²`.
- `18.61` is the factor of `ρνη²/R`. The magnetic Reynolds number of the ball is `R sup |u|/η` with its radius `R`.
- The matrices `M` and `M_proj` contain the factors `1/(κ_α κ_β)`, so that they act on the Gauss coefficients. The zonal harmonics are `r^ℓ P_ℓ(cos θ)` with `P_ℓ(1) = 1`.

**Default values.** For real numbers Lean gives an integral that does not converge the value `0`, and a quotient by zero too. The hypotheses exclude these cases for the quantities that the theorems compare; for the definitions alone the comments name the intended range. Quantities with values in `[0, ∞]`, such as the Ohmic dissipation, can be infinite: there `c/0 = ∞` for `c > 0` and `0/0 = 0`, so that a current of finite dissipation vanishes where `σ` does.

**Numbers.** The enclosure of `c_Λ` is proved with exact integer arithmetic in the kernel (`decide +kernel`); no native evaluation is used.

## Not formalized

- **Theorem 1:** the comparisons with the unweighted bound `(π/2)²` and with Gubbins's dipole value; two remarks inside the proof, the improvement of the universal dipole floor to `16π/5` and the sharpness of the floor for general zonal spectra (for the pure dipole it is proved); the existence of a finite Korn–Sobolev constant for free-slip velocities without net equatorial angular momentum (Korn's second inequality). The theorems of part (b) hold for every constant `C` that satisfies the inequality, and `C = √2 S₃` is proved for no-slip velocities.
- **Theorem 2:** the percentages for Jupiter and Saturn. The paper's proof also gives formulas for the minimizing currents, the coefficients `λ_α` in part (a) and the expression by the projected fields in part (b). The Lean proofs construct the minimizers with these formulas, but the compared statements do not display them.
- **Theorem 3:** the comparison of `μ₁` with the toroidal decay eigenvalue inside the proof.
- **Theorem 4:** the comparisons with the constants of Lieb, of Childress and of Luo and coauthors, and the existence of a finite Korn–Sobolev constant for free-slip velocities.
- **Outside the theorems:** the planetary applications, the numerical simulations, figures and tables, the remark on scope boundaries and the open questions.

## Checks

`PrintAxioms.lean` prints the axioms of every compared statement. They are the three standard axioms of Lean: `propext`, `Classical.choice`, `Quot.sound`.
