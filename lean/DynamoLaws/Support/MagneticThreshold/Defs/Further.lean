-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Support.MagneticThreshold.Defs.Main

/-! # Further definitions, which only the proofs use -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- The theorem of Pólya and Szegő for Lipschitz functions `f ≥ 0` with compact support: the symmetric rearrangement of `f` is again
Lipschitz, and it does not raise `∫ |∇f|²`. A classical theorem (Burchard, A short course on rearrangement inequalities, Theorem 4.7), proved here as
`polyaSzego`. -/
def PolyaSzego : Prop :=
  ∀ f : E3 → ℝ, (∃ K : ℝ≥0, LipschitzWith K f) → HasCompactSupport f → (∀ x, 0 ≤ f x) →
    ∃ σ : E3 → ℝ, IsRearrangement f σ ∧ (∃ K : ℝ≥0, LipschitzWith K σ) ∧ ∫ x, ‖fderiv ℝ σ x‖ ^ 2 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2

end MagneticThreshold
