-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Support.MagneticThreshold.Defs.Further

/-! # Limits of bounded functions

Decreasing convex sets of bounded functions contain a sequence that converges almost everywhere, and a weak divergence passes to such a limit. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

theorem norm_toLp_sq {X F : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : X → F} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

end MagneticThreshold

end
