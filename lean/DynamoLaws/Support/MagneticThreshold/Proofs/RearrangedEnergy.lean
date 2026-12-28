-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import DynamoLaws.Support.MagneticThreshold.Proofs.Rearrange
public import DynamoLaws.Support.MagneticThreshold.Proofs.PolyaSzego
public import DynamoLaws.Support.MagneticThreshold.Proofs.WeakLimit
public import DynamoLaws.Support.MagneticThreshold.Defs.Further

/-! # The gravitational energy of rearranged gas -/

@[expose] public section

open _root_.MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- The rearrangement of a function with compact support has compact support. -/
theorem IsRearrangement.hasCompactSupport {v τ : E3 → ℝ} (hs : HasCompactSupport v) (hτ : IsRearrangement v τ) : HasCompactSupport τ := by
  have hA : volume (tsupport v) < ⊤ := hs.isCompact.measure_lt_top
  have hlim : Tendsto (fun R : ℝ => volume (Metric.ball (0 : E3) R)) atTop (𝓝 ⊤) := by
    have h1 : (fun R : ℝ => volume (Metric.ball (0 : E3) R)) = fun R : ℝ => ENNReal.ofReal (R ^ 3) * volume (Metric.ball (0 : E3) 1) := by
      funext R
      rcases le_or_gt 0 R with hR | hR
      · rw [Measure.addHaar_ball volume (0 : E3) hR, finrank_euclideanSpace_fin]
      · have h2 : R ^ 3 ≤ 0 := by nlinarith [sq_nonneg R]
        rw [Metric.ball_eq_empty.2 hR.le, measure_empty, ENNReal.ofReal_of_nonpos h2, zero_mul]
    rw [h1]
    have h2 : volume (Metric.ball (0 : E3) 1) ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
    have h3 := ENNReal.Tendsto.mul_const (b := volume (Metric.ball (0 : E3) 1)) (ENNReal.tendsto_ofReal_atTop.comp (tendsto_pow_atTop (α := ℝ) three_ne_zero))
      (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.top_mul h2] at h3
  obtain ⟨R, hR1, hR0⟩ := ((hlim.eventually (lt_mem_nhds hA)).and (eventually_gt_atTop 0)).exists
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) R) fun x hx => ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  by_contra hne
  have hpos : 0 < τ x := lt_of_le_of_ne (hτ.nonneg x) (Ne.symm hne)
  have h1 : volume {y | τ x / 2 < τ y} ≤ volume (tsupport v) := by
    rw [hτ.volume_eq _ (half_pos hpos)]
    refine measure_mono fun y hy => subset_tsupport v ?_
    exact ((half_pos hpos).trans hy).ne'
  have h2 : volume (Metric.ball (0 : E3) R) ≤ volume {y | τ x / 2 < τ y} := by
    rw [← measure_diff_null (s := Metric.ball (0 : E3) R) (measure_singleton 0)]
    refine measure_mono fun y hy => ?_
    have h3 := hτ.decreasing y x (norm_pos_iff.2 hy.2) ((mem_ball_zero_iff.1 hy.1).le.trans hx.le)
    exact (half_lt_self hpos).trans_le h3
  exact absurd (h2.trans h1) (not_le.2 hR1)

end MagneticThreshold

end
