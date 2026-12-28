-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-! # The definitions of the numbered theorems -/

@[expose] public section

open _root_.MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-! ### Clouds, fields, loads and energies (Sections 2 to 4) -/

/-- Euclidean space of three dimensions. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- A test function: smooth with compact support. -/
def IsTest {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ
/-- The densities of the paper: nonnegative, integrable, and in `L^(6/5)`. -/
structure IsDensity (ρ : E3 → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ρ x
  integrable : Integrable ρ
  memLp : MemLp ρ (6 / 5) volume

/-! ### Prescribed loads, excess mass and rearrangement (Sections 6, 8 and 10) -/

/-- `σ` is the gas of `ρ` rearranged around the origin so that the density decreases outwards, with the same volume for each density.
The value at the origin itself is free, because the density may be unbounded there. -/
structure IsRearrangement (ρ σ : E3 → ℝ) : Prop where
  measurable : Measurable σ
  nonneg : ∀ x, 0 ≤ σ x
  decreasing : ∀ x y, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → σ y ≤ σ x
  volume_eq : ∀ c : ℝ, 0 < c → volume {x | c < σ x} = volume {x | c < ρ x}

/-! ### The thin disk (Proposition 2) -/

/-! ### Filaments (Section 7) -/

/-! ### Layers (Section 9) -/

/-! ### General relativity (Section 11) -/

/-! ### Spinors (Appendix A) -/

end MagneticThreshold
