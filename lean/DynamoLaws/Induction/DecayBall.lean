-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.Theorem1c
public import DynamoLaws.Induction.DecayBallLower
public import DynamoLaws.Induction.DecayBallUpper

/-!
# The free-decay eigenvalue of a ball
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology

/-- `λ₁^na(B_R) = π²/R²`. -/
theorem backusDecay : BackusDecay := by
  intro RR hR
  refine le_antisymm ?_ ?_
  · obtain ⟨KK, bb, h1, h2, h3, h4, h5, h6⟩ := exists_decay_ball hR
    refine csInf_le ⟨0, ?_⟩ ⟨KK, bb, h1, h2, h3, h4, h5, ?_⟩
    · rintro qq ⟨K1, b1, _, _, _, _, _, rfl⟩
      exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    · rw [h6, mul_div_cancel_right₀ _ h5.ne']
  · obtain ⟨KK, bb, h1, h2, h3, h4, h5, _⟩ := exists_decay_ball hR
    refine le_csInf ⟨_, KK, bb, h1, h2, h3, h4, h5, rfl⟩ ?_
    rintro qq ⟨K1, b1, a1, a2, a3, _, a5, rfl⟩
    exact (le_div_iff₀ a5).2 (decay_ball_lower hR a1 a2 a3)

end DynamoLaws
