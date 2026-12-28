<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs check in Lean's own kernel | passed |
| nanoda | an independent proof checker | passed |
| Comparator | the 51 proved theorems are exactly the ones stated in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_axial_dipole_dynamo_bounds/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization — No Uniform Axisymmetric Conductor Can Sustain an Axial Magnetic Dipole Without a Minimum Product of Flow and Field Asymmetry

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_axial_dipole_dynamo_bounds).

## What is proved

This Lean 4 (`v4.37.1`) package proves the five main theorems of the paper in 51 statements, collected in [`DynamoLaws/Paper/Statements.lean`](DynamoLaws/Paper/Statements.lean). They start from the equations: the induction system, the energy balance and the mode equation are defined in Lean in weak form, and the identities and bounds are derived from them.

- **Theorem 1** (quantitative Cowling law): the poloidal-flux identity; both averaged Cowling bounds; `Λ = c_Λ/r⁴` on balls with the enclosure `6.523903979711076 < c_Λ < 6.523903979711078`; the dipole floor `16π/9` and the asymmetry that a maintained dipole needs in a ball, the result in the title (`theorem_1_a_asymmetry`), the floor for known zonal spectra, `gᵀ Q_tot g` when they are finite, and the pure dipole floor `224π/45`, which is strict for a nonzero dipole coefficient and has the best constant; the viscous–Ohmic product laws, the bound for uniformly bounded viscous dissipation, the no-slip constant `√2 S₃`, the no-slip ball and the total power of steady dynamos.
- **Theorem 2** (generalized Gubbins law): the equivalence of external Gauss coefficients and moments of the current; the closed-form minimum for radial conductivity with its unique minimizer; the dual law `gᵀ M_proj⁻¹ g` for uniformly elliptic conductivity; the exact zonal attainment, the alternating signs and explicit values of the unweighted overlaps on oblate spheroids, the triaxial dipole law for uniform conductivity with its potentials; the radius floors.
- **Theorem 3** (radial and toroidal induction): the weighted radial flux identity, the decay without radial flow and the poloidal–toroidal partition bounds; `μ₁(0) = π²` and `(1-χ) μ₁(χ) → 3`; the toroidal identity without meridional flow and the ceiling for the Ω-effect.
- **Theorem 4** (thresholds): the energy inequality and the threshold `1/S₃` for all exponents `s, r ∈ [3, ∞]` with `1/s + 1/r = 1/3` and finite norms; the viscous floor, its no-slip form, the constant `18.61` for a uniform ball and the total power bound.
- **Theorem 5** (skin attenuation): no-amplification, the exponential lower bounds and the sharpness of the rate.

The Sobolev inequality with the sharp constant of Talenti and Aubin, on which Theorems 1, 3(b) and 4 rest, is itself proved in this package (`talentiInequality`). That no smaller constant works is neither used nor formalized.

## What is assumed

No outside result is assumed.

Every other hypothesis of a statement describes its objects: the domain, the solution, the exponents and the constants. The solution classes are defined in [`DynamoLaws/Defs.lean`](DynamoLaws/Defs.lean); [`WHAT_TO_READ.md`](WHAT_TO_READ.md) explains them and says how they compare with the paper. In particular, the existence of nontrivial dynamos is not claimed, neither here nor in the paper.

## What is not formalized

- **Theorem 1:** the comparisons with the unweighted bound `(π/2)²` and with Gubbins's dipole value; two remarks inside the proof, the improvement of the universal dipole floor to `16π/5` and the sharpness of the floor for general zonal spectra (for the pure dipole it is proved); the existence of a finite Korn–Sobolev constant for free-slip velocities without net equatorial angular momentum (Korn's second inequality). The theorems of part (b) hold for every constant `C` that satisfies the inequality, and `C = √2 S₃` is proved for no-slip velocities.
- **Theorem 2:** the percentages for Jupiter and Saturn. The paper's proof also gives formulas for the minimizing currents, the coefficients `λ_α` in part (a) and the expression by the projected fields in part (b). The Lean proofs construct the minimizers with these formulas, but the compared statements do not display them.
- **Theorem 3:** the comparison of `μ₁` with the toroidal decay eigenvalue inside the proof.
- **Theorem 4:** the comparisons with the constants of Lieb, of Childress and of Luo and coauthors, and the existence of a finite Korn–Sobolev constant for free-slip velocities.
- **Outside the theorems:** the planetary applications, the numerical simulations, figures and tables, the remark on scope boundaries and the open questions.

[`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) lists every compared statement with its place in the paper.

## How to verify

Install [elan](https://github.com/leanprover/elan) (it selects the exact Lean version from `lean-toolchain`). Then run in this directory:

```bash
lake exe cache get && lake build DynamoLaws RegistryChallenge RegistrySolution && lake env lean PrintAxioms.lean
```

Expected: `Build completed successfully`, and then for each of the 51 statements its type and its axioms, which are only Lean's three standard axioms. `RegistryChallenge.lean` states the theorems without proofs, so the build reports `declaration uses 'sorry'` for that file and for no other. To compare the proved theorems with these statements, run `lake comparator` with `comparator.json`.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved for new Lean work and documentation. See `LICENSE` and `NOTICE` in the top folder.

The files in `DynamoLaws/Support/MagneticThreshold/` come from an earlier release of the author and retain their Apache-2.0 license.
