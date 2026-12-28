-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Defs

/-!
# Small facts of vector calculus used throughout
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient

open scoped ENNReal in
/-- `L ∈ [0, ∞]` is the long-time average `⟨F⟩ = lim (1/T_k) ∫₀^{T_k} F dt` along the sequence `T_k`, without a
condition of measurability. -/
def HasTimeAverage (Tk : ℕ → ℝ) (FF : ℝ → ℝ≥0∞) (LL : ℝ≥0∞) : Prop :=
  Tendsto (fun kk => (ENNReal.ofReal (Tk kk))⁻¹ * ∫⁻ tt in Ioc 0 (Tk kk), FF tt) atTop (𝓝 LL)

/-- The Biot–Savart integral `(1/4π) ∫ K(y) × (x - y) / |x - y|³ dy`. -/
def biotSavart (KK : E3 → E3) (xx : E3) : E3 :=
  (4 * Real.pi)⁻¹ • ∫ yy, (‖xx - yy‖ ^ 3)⁻¹ • cross (KK yy) (xx - yy)

/-- The inequality of Backus (1958), proved in this package (`backusInequality`): `∫_{ℝ³} |∇(x·B_P)|² ≥ 2 ∫_{ℝ³} |B_P|²` for the poloidal part
`B_P` of a continuous solenoidal field `B` whose radial variable `x·B` is continuously
differentiable with square-integrable gradient. -/
def BackusInequality : Prop :=
  ∀ BB BP : E3 → E3, Continuous BB → ContDiff ℝ 1 (radialField BB) →
    Integrable (fun xx => ‖gradient (radialField BB) xx‖ ^ 2) → IsPoloidalPart BB BP →
    2 * ∫ xx, ‖BP xx‖ ^ 2 ≤ ∫ xx, ‖gradient (radialField BB) xx‖ ^ 2

/-- A result of Backus (1958), proved in this package (`backusDecay`): the non-axisymmetric free-decay eigenvalue of the ball,
`λ₁^na(B_R) = π²/R²`. -/
def BackusDecay : Prop := ∀ RR : ℝ, 0 < RR → decayEigenvalue (Metric.ball 0 RR) = Real.pi ^ 2 / RR ^ 2

open scoped ContDiff ENNReal in
/-- The sharp Sobolev inequality of Talenti and Aubin, `‖f‖_{L⁶} ≤ S₃ ‖∇f‖_{L²}` for smooth compactly
supported functions on `ℝ³`. It is proved in this package (`talentiInequality`). -/
def TalentiInequality : Prop :=
  ∀ ff : E3 → ℝ, ContDiff ℝ ∞ ff → HasCompactSupport ff →
    eLpNorm ff 6 volume ≤ ENNReal.ofReal sobolevS3 * eLpNorm (fun xx => gradient ff xx) 2 volume

theorem continuous_gradient {ph : E3 → ℝ} (hph : ContDiff ℝ 1 ph) : Continuous (∇ ph) :=
  (InnerProductSpace.toDual ℝ E3).symm.continuous.comp (hph.continuous_fderiv one_ne_zero)

/-- To belong to `H₀(div 0; Ω)` it suffices to be orthogonal to the gradients of `C¹` functions. -/
theorem mem_solenoidal_iff {Om : Set E3} (hb : Bornology.IsBounded Om) (JJ : L2V Om) :
    JJ ∈ solenoidal Om ↔ ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → ∫ xx in Om, ⟪JJ xx, ∇ ph xx⟫ = 0 := by
  have hfin : IsFiniteMeasure ((volume : Measure E3).restrict Om) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hmem : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph →
      MemLp (∇ ph) 2 ((volume : Measure E3).restrict Om) := by
    intro ph hph
    have hc := continuous_gradient hph
    obtain ⟨CC, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    refine MemLp.of_bound hc.aestronglyMeasurable CC ?_
    have h1 : ∀ᵐ xx ∂(volume : Measure E3).restrict (closure Om), ‖∇ ph xx‖ ≤ CC := by
      filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with xx hx using hC xx hx
    exact ae_mono (Measure.restrict_mono subset_closure le_rfl) h1
  constructor
  · intro hJ ph hph
    have h1 : (hmem ph hph).toLp _ ∈ gradSpace Om :=
      Submodule.le_topologicalClosure _ ⟨ph, hph, (hmem ph hph).coeFn_toLp⟩
    have h2 := hJ _ h1
    rw [real_inner_comm, MeasureTheory.L2.inner_def] at h2
    rw [← h2]
    apply integral_congr_ae
    filter_upwards [(hmem ph hph).coeFn_toLp] with xx h
    rw [h]
  · intro h
    have hker : gradSpace Om ≤ (LinearMap.ker (innerSL ℝ JJ).toLinearMap) := by
      apply Submodule.topologicalClosure_minimal
      · rintro GG ⟨ph, hph, hG⟩
        rw [LinearMap.mem_ker]
        change ⟪JJ, GG⟫ = 0
        rw [MeasureTheory.L2.inner_def, ← h ph hph]
        apply integral_congr_ae
        filter_upwards [hG] with xx a1
        rw [a1]
      · exact (innerSL ℝ JJ).isClosed_ker
    intro vv hv
    have := hker hv
    rw [real_inner_comm]
    exact this

end DynamoLaws
