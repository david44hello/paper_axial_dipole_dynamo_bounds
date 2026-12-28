-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Basic

/-!
# The Sobolev inequality for functions with a tail

The sharp Sobolev inequality for smooth compactly supported functions extends to continuously
differentiable functions in `L⁶` with a square integrable gradient.
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace Gradient Pointwise

private lemma ofReal_norm_eq_enorm' {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  simp

private lemma eLpNorm_eq_eLpNorm'_of_ae {F : Type*} [NormedAddCommGroup F]
    {f : E3 → F} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f p volume = eLpNorm' f p.toReal volume := by
  rw [eLpNorm_eq_eLpNorm' hp0 hp]
  exact hf

private lemma hasCompactSupport_of_eq_zero_outside {F : Type*} [Zero F] {f : E3 → F}
    {R : ℝ} (h : ∀ x, R < ‖x‖ → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R) fun x hx => by
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun hgt => hx (h x hgt)

private lemma exists_bound_of_continuous_of_eq_zero_outside {F : Type*} [NormedAddCommGroup F]
    {g : E3 → F} (hg : Continuous g) {R : ℝ} (hzero : ∀ x, R < ‖x‖ → g x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · exact (hC x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).trans (le_max_left C 0)
  · rw [hzero x (lt_of_not_ge hx), norm_zero]
    exact le_max_right C 0

private lemma gradient_eq_zero_of_eventuallyEq_const {f : E3 → ℝ} {x : E3} {c : ℝ}
    (h : f =ᶠ[𝓝 x] fun _ => c) : ∇ f x = 0 := by
  have hfd : HasFDerivAt f (0 : E3 →L[ℝ] ℝ) x :=
    (hasFDerivAt_const c x).congr_of_eventuallyEq h
  have hg : HasGradientAt f 0 x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hfd
  exact hg.gradient

private lemma gradient_comp_smul {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (x : E3) :
    ∇ (fun y => f (c • y)) x = c • ∇ f (c • x) := by
  have h1 : HasFDerivAt (fun y : E3 => c • y) (c • ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).const_smul c
  have h2 : HasFDerivAt f ((InnerProductSpace.toDual ℝ E3) (∇ f (c • x))) (c • x) :=
    hasGradientAt_iff_hasFDerivAt.mp (hf.differentiable one_ne_zero (c • x)).hasGradientAt
  have hcomp : HasFDerivAt (fun y => f (c • y))
      (((InnerProductSpace.toDual ℝ E3) (∇ f (c • x))).comp (c • ContinuousLinearMap.id ℝ E3)) x :=
    h2.comp x h1
  have heq : ((InnerProductSpace.toDual ℝ E3) (∇ f (c • x))).comp (c • ContinuousLinearMap.id ℝ E3)
      = (InnerProductSpace.toDual ℝ E3) (c • ∇ f (c • x)) := by
    ext v
    simp [map_smul, map_smulₛₗ]
  rw [heq] at hcomp
  exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient

private lemma gradient_mul {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y => f y * g y) x = g x • ∇ f x + f x • ∇ g x := by
  have h1 : HasFDerivAt f ((InnerProductSpace.toDual ℝ E3) (∇ f x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  have h2 : HasFDerivAt g ((InnerProductSpace.toDual ℝ E3) (∇ g x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hg.hasGradientAt
  have hmul : HasFDerivAt (fun y => f y * g y)
      ((InnerProductSpace.toDual ℝ E3) (g x • ∇ f x + f x • ∇ g x)) x := by
    convert h1.fun_mul h2 using 1
    ext v
    simp [map_add, map_smul, map_smulₛₗ]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hmul).gradient

private def stdBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : E3) where
  rIn := r / 2
  rOut := r
  rIn_pos := half_pos hr
  rIn_lt_rOut := half_lt_self hr

private lemma stdBump_integral_pos (r : ℝ) (hr : 0 < r) : 0 < ∫ y, stdBump r hr y := by
  let φ := stdBump r hr
  have hφ_cont : Continuous φ := (φ.contDiff (n := 1)).continuous
  have hφ_int : Integrable φ volume :=
    hφ_cont.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hφ_nonneg : ∀ y, 0 ≤ φ y := fun y => φ.nonneg
  let s : Set E3 := Metric.closedBall 0 (r / 2)
  have hs_eq : ∫ y in s, φ y = volume.real s := by
    calc ∫ y in s, φ y
        = ∫ _ in s, (1 : ℝ) :=
          setIntegral_congr_fun measurableSet_closedBall fun y hy => φ.one_of_mem_closedBall hy
      _ = volume.real s := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have hs_pos : 0 < volume.real s := by
    have hpos : 0 < volume s :=
      lt_of_lt_of_le (Metric.measure_ball_pos volume 0 (half_pos hr))
        (measure_mono Metric.ball_subset_closedBall)
    exact ENNReal.toReal_pos hpos.ne' measure_closedBall_lt_top.ne
  exact hs_pos.trans_le
    (hs_eq ▸ setIntegral_le_integral hφ_int (Filter.Eventually.of_forall hφ_nonneg))

private def normBump (r : ℝ) (hr : 0 < r) (x : E3) : ℝ :=
  (∫ y, stdBump r hr y)⁻¹ * stdBump r hr x

private lemma normBump_contDiff (r : ℝ) (hr : 0 < r) : ContDiff ℝ ∞ (normBump r hr) :=
  contDiff_const.mul (stdBump r hr).contDiff

private lemma normBump_nonneg (r : ℝ) (hr : 0 < r) (x : E3) : 0 ≤ normBump r hr x :=
  mul_nonneg (inv_nonneg.mpr (stdBump_integral_pos r hr).le) (stdBump r hr).nonneg

private lemma normBump_eq_zero (r : ℝ) (hr : 0 < r) {x : E3} (hx : r ≤ ‖x‖) :
    normBump r hr x = 0 := by
  unfold normBump
  rw [(stdBump r hr).zero_of_le_dist (by simpa [stdBump, dist_zero_right] using hx), mul_zero]

private lemma normBump_hasCompactSupport (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (normBump r hr) :=
  hasCompactSupport_of_eq_zero_outside fun _ hx => normBump_eq_zero r hr hx.le

private lemma normBump_integral (r : ℝ) (hr : 0 < r) : ∫ x, normBump r hr x = 1 := by
  change ∫ x, (∫ y, stdBump r hr y)⁻¹ * stdBump r hr x = 1
  rw [integral_const_mul, inv_mul_cancel₀ (stdBump_integral_pos r hr).ne']

private lemma gradient_convolution_eq {ψ ff : E3 → ℝ} {r R : ℝ}
    (hψ_cont : Continuous ψ) (hψ_zero : ∀ t, r < ‖t‖ → ψ t = 0)
    (hf : ContDiff ℝ 1 ff) (hff_zero : ∀ y, R < ‖y‖ → ∇ ff y = 0) (x₀ : E3) :
    ∇ (fun x => ∫ t, ψ t * ff (x - t)) x₀ = ∫ t, ψ t • ∇ ff (x₀ - t) := by
  have h_grad_cont : Continuous (∇ ff) := continuous_gradient hf
  have h_grad_uc : UniformContinuous (∇ ff) := by
    have hucOn : UniformContinuousOn (∇ ff) (Metric.closedBall (0 : E3) (max R 0 + 1)) :=
      (isCompact_closedBall (0 : E3) (max R 0 + 1)).uniformContinuousOn_of_continuous
        h_grad_cont.continuousOn
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.uniformContinuousOn_iff.mp hucOn ε hε
    refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun u v huv => ?_⟩
    have huv1 : dist u v < 1 := huv.trans_le (min_le_right _ _)
    have huvδ : dist u v < δ₁ := huv.trans_le (min_le_left _ _)
    by_cases hu : ‖u‖ ≤ max R 0
    · have hu_mem : u ∈ Metric.closedBall (0 : E3) (max R 0 + 1) := by
        simp only [Metric.mem_closedBall, dist_zero_right]; linarith
      have hv_mem : v ∈ Metric.closedBall (0 : E3) (max R 0 + 1) := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
          simpa [sub_add_cancel] using norm_add_le (v - u) u
        rw [← dist_eq_norm, dist_comm] at htri
        linarith
      exact hδ₁_bound u hu_mem v hv_mem huvδ
    · by_cases hv : ‖v‖ ≤ max R 0
      · have hv_mem : v ∈ Metric.closedBall (0 : E3) (max R 0 + 1) := by
          simp only [Metric.mem_closedBall, dist_zero_right]; linarith
        have hu_mem : u ∈ Metric.closedBall (0 : E3) (max R 0 + 1) := by
          simp only [Metric.mem_closedBall, dist_zero_right]
          have htri : ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by
            simpa [sub_add_cancel] using norm_add_le (u - v) v
          rw [← dist_eq_norm] at htri
          linarith
        exact hδ₁_bound u hu_mem v hv_mem huvδ
      · have huR : R < ‖u‖ := lt_of_le_of_lt (le_max_left R 0) (lt_of_not_ge hu)
        have hvR : R < ‖v‖ := lt_of_le_of_lt (le_max_left R 0) (lt_of_not_ge hv)
        rw [hff_zero u huR, hff_zero v hvR, dist_self]
        exact hε
  have h_int_grad : Integrable (fun t => ψ t • ∇ ff (x₀ - t)) volume :=
    (hψ_cont.smul (h_grad_cont.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_of_eq_zero_outside (R := r) fun t ht => by
        change ψ t • ∇ ff (x₀ - t) = 0
        rw [hψ_zero t ht, zero_smul])
  have h_int_f (x : E3) : Integrable (fun t => ψ t * ff (x - t)) volume :=
    (hψ_cont.mul (hf.continuous.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_of_eq_zero_outside (R := r) fun t ht => by
        change ψ t * ff (x - t) = 0
        rw [hψ_zero t ht, zero_mul])
  have hψ_norm_int : Integrable (fun t => ‖ψ t‖) volume :=
    hψ_cont.norm.integrable_of_hasCompactSupport
      (hasCompactSupport_of_eq_zero_outside (R := r) fun t ht => by
        change ‖ψ t‖ = 0
        rw [hψ_zero t ht, norm_zero])
  let g : E3 := ∫ t, ψ t • ∇ ff (x₀ - t)
  have hfd : HasFDerivAt (fun x => ∫ t, ψ t * ff (x - t)) ((InnerProductSpace.toDual ℝ E3) g) x₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    let M : ℝ := (∫ t, ‖ψ t‖) + 1
    have hI_nonneg : 0 ≤ ∫ t, ‖ψ t‖ := integral_nonneg fun t => norm_nonneg _
    have hM_pos : 0 < M := by linarith
    have hε_pos : 0 < c / M := div_pos hc hM_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp h_grad_uc (c / M) hε_pos
    filter_upwards [Metric.ball_mem_nhds (0 : E3) hδ_pos] with h hh
    have hh_lt : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
    let evLin : E3 →ₗ[ℝ] ℝ :=
      { toFun := fun v => (InnerProductSpace.toDual ℝ E3) v h
        map_add' := fun u v => by simp [map_add]
        map_smul' := fun a v => by simp [map_smulₛₗ] }
    let ev : E3 →L[ℝ] ℝ := evLin.mkContinuous ‖h‖ fun v => by
      change ‖(InnerProductSpace.toDual ℝ E3) v h‖ ≤ ‖h‖ * ‖v‖
      calc ‖(InnerProductSpace.toDual ℝ E3) v h‖
          ≤ ‖(InnerProductSpace.toDual ℝ E3) v‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖h‖ * ‖v‖ := by rw [LinearIsometryEquiv.norm_map, mul_comm]
    have hev_apply (v : E3) : ev v = (InnerProductSpace.toDual ℝ E3) v h := rfl
    have hev : (InnerProductSpace.toDual ℝ E3) g h = ∫ t, ψ t * ev (∇ ff (x₀ - t)) := by
      change ev (∫ t, ψ t • ∇ ff (x₀ - t)) = _
      rw [← ev.integral_comp_comm h_int_grad]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      change ev (ψ t • ∇ ff (x₀ - t)) = ψ t * ev (∇ ff (x₀ - t))
      rw [map_smul, smul_eq_mul]
    have h_int_lin : Integrable (fun t => ψ t * ev (∇ ff (x₀ - t))) volume :=
      (hψ_cont.mul (ev.continuous.comp
        (h_grad_cont.comp (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport
        (hasCompactSupport_of_eq_zero_outside (R := r) fun t ht => by
          change ψ t * _ = 0
          rw [hψ_zero t ht, zero_mul])
    have h_pt (y : E3) : ‖ff (y + h) - ff y - ev (∇ ff y)‖ ≤ (c / M) * ‖h‖ := by
      let γ : ℝ → ℝ := fun s => ff (y + s • h) - s * ev (∇ ff y)
      let γ' : ℝ → ℝ := fun s => ev (∇ ff (y + s • h)) - ev (∇ ff y)
      have hγ_deriv (s : ℝ) : HasDerivAt γ (γ' s) s := by
        have h1 : HasDerivAt (fun s : ℝ => y + s • h) h s := by
          simpa using ((hasDerivAt_id s).smul_const h).const_add y
        have h2 : HasFDerivAt ff ((InnerProductSpace.toDual ℝ E3) (∇ ff (y + s • h))) (y + s • h) :=
          hasGradientAt_iff_hasFDerivAt.mp (hf.differentiable one_ne_zero (y + s • h)).hasGradientAt
        have h3 : HasDerivAt (fun s : ℝ => ff (y + s • h)) (ev (∇ ff (y + s • h))) s := by
          rw [hev_apply]
          exact h2.comp_hasDerivAt s h1
        have h4 : HasDerivAt (fun s : ℝ => s * ev (∇ ff y)) (ev (∇ ff y)) s := by
          simpa using (hasDerivAt_id s).mul_const (ev (∇ ff y))
        exact h3.fun_sub h4
      have hγ'_cont : Continuous γ' :=
        (ev.continuous.comp (h_grad_cont.comp
          (continuous_const.add (continuous_id.smul continuous_const)))).sub continuous_const
      have h_ftc : ∫ s in (0 : ℝ)..1, γ' s = γ 1 - γ 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hγ_deriv s)
          (hγ'_cont.intervalIntegrable 0 1)
      have h_eq_γ : γ 1 - γ 0 = ff (y + h) - ff y - ev (∇ ff y) := by
        simp only [γ, one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero]
        ring
      rw [← h_eq_γ, ← h_ftc]
      have h_bd : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖γ' s‖ ≤ (c / M) * ‖h‖ := by
        intro s hs
        rw [Set.uIoc_of_le zero_le_one] at hs
        have hdist : dist (y + s • h) y < δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]
          exact (mul_le_of_le_one_left (norm_nonneg h) hs.2).trans_lt hh_lt
        have hgrad_lt : ‖∇ ff (y + s • h) - ∇ ff y‖ < c / M := by
          simpa [dist_eq_norm] using hδ hdist
        have hγ'_eq : γ' s = ev (∇ ff (y + s • h) - ∇ ff y) := by
          simp only [γ', map_sub]
        rw [hγ'_eq, hev_apply]
        calc ‖(InnerProductSpace.toDual ℝ E3) (∇ ff (y + s • h) - ∇ ff y) h‖
            ≤ ‖(InnerProductSpace.toDual ℝ E3) (∇ ff (y + s • h) - ∇ ff y)‖ * ‖h‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖∇ ff (y + s • h) - ∇ ff y‖ * ‖h‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ (c / M) * ‖h‖ := mul_le_mul_of_nonneg_right hgrad_lt.le (norm_nonneg h)
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const h_bd
    have h_int_sub1 :
        Integrable (fun t => ψ t * ff (x₀ + h - t) - ψ t * ff (x₀ - t)) volume :=
      (h_int_f (x₀ + h)).sub (h_int_f x₀)
    have h_int_sub2 :
        Integrable (fun t => ψ t * ff (x₀ + h - t) - ψ t * ff (x₀ - t) -
          ψ t * ev (∇ ff (x₀ - t))) volume :=
      h_int_sub1.sub h_int_lin
    rw [hev, ← integral_sub (h_int_f (x₀ + h)) (h_int_f x₀), ← integral_sub h_int_sub1 h_int_lin]
    calc ‖∫ t, (ψ t * ff (x₀ + h - t) - ψ t * ff (x₀ - t) - ψ t * ev (∇ ff (x₀ - t)))‖
        ≤ ∫ t, ‖ψ t * ff (x₀ + h - t) - ψ t * ff (x₀ - t) - ψ t * ev (∇ ff (x₀ - t))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t, ‖ψ t‖ * ((c / M) * ‖h‖) := by
          refine integral_mono h_int_sub2.norm (hψ_norm_int.mul_const _) fun t => ?_
          have hsub : ψ t * ff (x₀ + h - t) - ψ t * ff (x₀ - t) - ψ t * ev (∇ ff (x₀ - t))
              = ψ t * (ff ((x₀ - t) + h) - ff (x₀ - t) - ev (∇ ff (x₀ - t))) := by
            rw [add_sub_right_comm]
            ring
          rw [hsub, norm_mul]
          exact mul_le_mul_of_nonneg_left (h_pt (x₀ - t)) (norm_nonneg _)
      _ = (∫ t, ‖ψ t‖) * ((c / M) * ‖h‖) := integral_mul_const _ _
      _ ≤ M * ((c / M) * ‖h‖) := by
          have hle : ∫ t, ‖ψ t‖ ≤ M := by linarith
          exact mul_le_mul_of_nonneg_right hle (mul_nonneg hε_pos.le (norm_nonneg h))
      _ = c * ‖h‖ := by field_simp [hM_pos.ne']
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private lemma mollify_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : E3 → F} (hg : Continuous g) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    {r : ℝ} (hr : 0 < r) (x : E3) :
    ‖∫ t, normBump r hr t • g (x - t)‖ ≤ M := by
  let ψ : E3 → ℝ := normBump r hr
  have hψ_cont : Continuous ψ := (normBump_contDiff r hr).continuous
  have hψ_int : Integrable ψ volume :=
    hψ_cont.integrable_of_hasCompactSupport (normBump_hasCompactSupport r hr)
  have h_int : Integrable (fun t => ψ t • g (x - t)) volume :=
    (hψ_cont.smul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_of_eq_zero_outside (R := r) fun t ht => by
        change normBump r hr t • g (x - t) = 0
        rw [normBump_eq_zero r hr ht.le, zero_smul])
  calc ‖∫ t, ψ t • g (x - t)‖
      ≤ ∫ t, ‖ψ t • g (x - t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ψ t * M := by
        refine integral_mono h_int.norm (hψ_int.mul_const M) fun t => ?_
        rw [norm_smul, Real.norm_of_nonneg (normBump_nonneg r hr t)]
        exact mul_le_mul_of_nonneg_left (hM (x - t)) (normBump_nonneg r hr t)
    _ = M := by rw [integral_mul_const, normBump_integral r hr, one_mul]

private lemma mollify_tendsto_pointwise {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : E3 → F} (hg : Continuous g) (x : E3) :
    Tendsto (fun n : ℕ => ∫ t, normBump (1 / (n + 1 : ℝ)) (by positivity) t • g (x - t))
      atTop (𝓝 (g x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn => ?_⟩
  let r : ℝ := 1 / (n + 1 : ℝ)
  have hr : 0 < r := by positivity
  have hr_lt : r < δ := by
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    exact hle.trans_lt hN
  let ψ : E3 → ℝ := normBump r hr
  have hψ_cont : Continuous ψ := (normBump_contDiff r hr).continuous
  have hψ_int : Integrable ψ volume :=
    hψ_cont.integrable_of_hasCompactSupport (normBump_hasCompactSupport r hr)
  have h_int1 : Integrable (fun t => ψ t • g (x - t)) volume :=
    (hψ_cont.smul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_of_eq_zero_outside (R := r) fun t ht => by
        change normBump r hr t • g (x - t) = 0
        rw [normBump_eq_zero r hr ht.le, zero_smul])
  have h_int2 : Integrable (fun t => ψ t • g x) volume :=
    (hψ_cont.smul continuous_const).integrable_of_hasCompactSupport
      (hasCompactSupport_of_eq_zero_outside (R := r) fun t ht => by
        change normBump r hr t • g x = 0
        rw [normBump_eq_zero r hr ht.le, zero_smul])
  have hgx : ∫ t, ψ t • g x = g x := by
    rw [integral_smul_const, normBump_integral r hr, one_smul]
  rw [dist_eq_norm]
  calc ‖(∫ t, ψ t • g (x - t)) - g x‖
      = ‖(∫ t, ψ t • g (x - t)) - (∫ t, ψ t • g x)‖ := by rw [hgx]
    _ = ‖∫ t, (ψ t • g (x - t) - ψ t • g x)‖ := by rw [← integral_sub h_int1 h_int2]
    _ ≤ ∫ t, ‖ψ t • g (x - t) - ψ t • g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ψ t * (ε / 2) := by
        refine integral_mono (h_int1.sub h_int2).norm (hψ_int.mul_const (ε / 2)) fun t => ?_
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (normBump_nonneg r hr t)]
        by_cases ht : r ≤ ‖t‖
        · dsimp only [ψ]
          rw [normBump_eq_zero r hr ht, zero_mul, zero_mul]
        · have ht_lt : dist (x - t) x < δ := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            exact (lt_of_not_ge ht).trans hr_lt
          have hdist : ‖g (x - t) - g x‖ ≤ ε / 2 := by
            rw [← dist_eq_norm]
            exact (hδ_bound ht_lt).le
          exact mul_le_mul_of_nonneg_left hdist (normBump_nonneg r hr t)
    _ = ε / 2 := by rw [integral_mul_const, normBump_integral r hr, one_mul]
    _ < ε := half_lt_self hε

private lemma eLpNorm_tendsto_of_mollify {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : E3 → F} (hg : Continuous g) {R : ℝ} (hzero : ∀ x, R < ‖x‖ → g x = 0)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) :
    Tendsto
      (fun n : ℕ =>
        eLpNorm (fun x => ∫ t, normBump (1 / (n + 1 : ℝ)) (by positivity) t • g (x - t)) p volume)
      atTop (𝓝 (eLpNorm g p volume)) := by
  obtain ⟨M, _, hM⟩ := exists_bound_of_continuous_of_eq_zero_outside hg hzero
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let g_n : ℕ → E3 → F := fun n x =>
    ∫ t, normBump (1 / (n + 1 : ℝ)) (by positivity) t • g (x - t)
  have hgn_cont (n : ℕ) : Continuous (g_n n) := by
    have hsmooth : ContDiff ℝ ∞
        (convolution (normBump (1 / (n + 1 : ℝ)) (by positivity)) g
          (ContinuousLinearMap.lsmul ℝ ℝ) volume) :=
      (normBump_hasCompactSupport _ _).contDiff_convolution_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ)
        (normBump_contDiff _ _) hg.locallyIntegrable
    exact hsmooth.continuous
  have hgn_zero (n : ℕ) (x : E3) (hx : R + 1 < ‖x‖) : g_n n x = 0 := by
    have hpt : ∀ t : E3, normBump (1 / (n + 1 : ℝ)) (by positivity) t • g (x - t) = 0 := by
      intro t
      by_cases ht : 1 / ((n : ℝ) + 1) ≤ ‖t‖
      · rw [normBump_eq_zero _ _ ht, zero_smul]
      · have hr1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        have htri : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - t) t
        have hxt : R < ‖x - t‖ := by linarith
        rw [hzero (x - t) hxt, smul_zero]
    simp only [g_n, hpt, integral_zero]
  let bound : E3 → ℝ≥0∞ :=
    (Metric.closedBall (0 : E3) (R + 1)).indicator (fun _ => (ENNReal.ofReal M) ^ p.toReal)
  have h_meas (n : ℕ) : Measurable (fun x => ‖g_n n x‖ₑ ^ p.toReal) := by
    have : (fun x => ‖g_n n x‖ₑ ^ p.toReal) = fun x => (ENNReal.ofReal ‖g_n n x‖) ^ p.toReal := by
      ext x; rw [ofReal_norm_eq_enorm']
    rw [this]
    exact (ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp (continuous_norm.comp (hgn_cont n)))).measurable
  have h_bound (n : ℕ) : ∀ᵐ x ∂volume, ‖g_n n x‖ₑ ^ p.toReal ≤ bound x :=
    Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.closedBall (0 : E3) (R + 1)
      · simp only [bound, Set.indicator_of_mem hx, ← ofReal_norm_eq_enorm']
        exact ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal (mollify_norm_le hg hM _ x)) hp_pos.le
      · have hgt : R + 1 < ‖x‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx
        rw [hgn_zero n x hgt]
        simp [bound, Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp_pos]
  have h_bound_fin : ∫⁻ x, bound x ≠ ⊤ := by
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_lt_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top).ne
      measure_closedBall_lt_top.ne
  have h_lim : ∀ᵐ x ∂volume,
      Tendsto (fun n => ‖g_n n x‖ₑ ^ p.toReal) atTop (𝓝 (‖g x‖ₑ ^ p.toReal)) :=
    Filter.Eventually.of_forall fun x => by
      have hcont : Continuous fun y : F => (ENNReal.ofReal ‖y‖) ^ p.toReal :=
        ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp continuous_norm)
      simpa only [g_n, Function.comp_def, ofReal_norm_eq_enorm'] using
        hcont.continuousAt.tendsto.comp (mollify_tendsto_pointwise hg x)
  have h_int_lim :=
    tendsto_lintegral_of_dominated_convergence bound h_meas h_bound h_bound_fin h_lim
  have h_eq_lhs : (fun n => eLpNorm (g_n n) p volume) =
      fun n => (∫⁻ x, ‖g_n n x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
    funext n
    rw [eLpNorm_eq_eLpNorm'_of_ae hp0 hp (hgn_cont n).aestronglyMeasurable, eLpNorm']
  change Tendsto (fun n => eLpNorm (g_n n) p volume) atTop (𝓝 (eLpNorm g p volume))
  rw [h_eq_lhs, eLpNorm_eq_eLpNorm'_of_ae hp0 hp hg.aestronglyMeasurable, eLpNorm']
  have h_rpow : Continuous (fun z : ℝ≥0∞ => z ^ (1 / p.toReal)) := ENNReal.continuous_rpow_const
  exact h_rpow.continuousAt.tendsto.comp h_int_lim

private lemma talenti_of_contDiff_one_compact (hT : TalentiInequality) {ff : E3 → ℝ}
    (hf : ContDiff ℝ 1 ff) (hsupp : HasCompactSupport ff) :
    eLpNorm ff 6 volume ≤ ENNReal.ofReal sobolevS3 * eLpNorm (∇ ff) 2 volume := by
  obtain ⟨R0, hR0⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : E3)
  let R : ℝ := max R0 1
  have hff_zero : ∀ x, R < ‖x‖ → ff x = 0 := by
    intro x hx
    have hx_not : x ∉ tsupport ff := by
      intro hmem
      have hle : ‖x‖ ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 hmem
      linarith [le_max_left R0 1]
    exact Function.notMem_support.mp fun hsup => hx_not (subset_tsupport ff hsup)
  have hgrad_zero : ∀ x, R < ‖x‖ → ∇ ff x = 0 := by
    intro x hx
    refine gradient_eq_zero_of_eventuallyEq_const (c := 0) ?_
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{y : E3 | R < ‖y‖}, (isOpen_lt continuous_const continuous_norm).mem_nhds hx,
        fun y hy => hff_zero y hy⟩
  let f_n : ℕ → E3 → ℝ := fun n x =>
    ∫ t, normBump (1 / (n + 1 : ℝ)) (by positivity) t * ff (x - t)
  have h_smooth (n : ℕ) : ContDiff ℝ ∞ (f_n n) :=
    (normBump_hasCompactSupport _ _).contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (normBump_contDiff _ _) hf.continuous.locallyIntegrable
  have h_supp (n : ℕ) : HasCompactSupport (f_n n) := by
    refine hasCompactSupport_of_eq_zero_outside (R := R + 1) fun x hx => ?_
    have hpt : ∀ t : E3, normBump (1 / (n + 1 : ℝ)) (by positivity) t * ff (x - t) = 0 := by
      intro t
      by_cases ht : 1 / ((n : ℝ) + 1) ≤ ‖t‖
      · rw [normBump_eq_zero _ _ ht, zero_mul]
      · have hr1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        have htri : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - t) t
        have hxt : R < ‖x - t‖ := by linarith
        rw [hff_zero (x - t) hxt, mul_zero]
    simp only [f_n, hpt, integral_zero]
  have h_grad_eq (n : ℕ) :
      ∇ (f_n n) = fun x => ∫ t, normBump (1 / (n + 1 : ℝ)) (by positivity) t • ∇ ff (x - t) := by
    funext x
    exact gradient_convolution_eq (normBump_contDiff _ _).continuous
      (fun t ht => normBump_eq_zero _ _ ht.le) hf hgrad_zero x
  have h_le (n : ℕ) :
      eLpNorm (f_n n) 6 volume
        ≤ ENNReal.ofReal sobolevS3 *
          eLpNorm (fun x => ∫ t, normBump (1 / (n + 1 : ℝ)) (by positivity) t • ∇ ff (x - t)) 2
            volume := by
    have h := hT (f_n n) (h_smooth n) (h_supp n)
    simpa only [← h_grad_eq n] using h
  have h_lim_lhs : Tendsto (fun n => eLpNorm (f_n n) 6 volume) atTop (𝓝 (eLpNorm ff 6 volume)) :=
    eLpNorm_tendsto_of_mollify hf.continuous hff_zero (by simp) (by simp)
  have h_lim_grad :
      Tendsto
        (fun n : ℕ =>
          eLpNorm (fun x => ∫ t, normBump (1 / (n + 1 : ℝ)) (by positivity) t • ∇ ff (x - t)) 2
            volume)
        atTop (𝓝 (eLpNorm (∇ ff) 2 volume)) :=
    eLpNorm_tendsto_of_mollify (continuous_gradient hf) hgrad_zero (by simp) (by simp)
  have h_lim_rhs :
      Tendsto
        (fun n : ℕ =>
          ENNReal.ofReal sobolevS3 *
            eLpNorm (fun x => ∫ t, normBump (1 / (n + 1 : ℝ)) (by positivity) t • ∇ ff (x - t)) 2
              volume)
        atTop (𝓝 (ENNReal.ofReal sobolevS3 * eLpNorm (∇ ff) 2 volume)) :=
    ENNReal.Tendsto.const_mul h_lim_grad (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto_of_tendsto h_lim_lhs h_lim_rhs (Filter.Eventually.of_forall h_le)

private lemma volume_closedBall_E3 {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall (0 : E3) r)
      = ENNReal.ofReal r ^ 3 * volume (Metric.closedBall (0 : E3) 1) := by
  have hsmul : r • Metric.closedBall (0 : E3) 1 = Metric.closedBall (0 : E3) r := by
    ext x
    simp only [Set.mem_smul_set, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
    · intro hx
      refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]
      exact hx
  rw [← hsmul, Measure.addHaar_smul]
  have hfin : Module.finrank ℝ E3 = 3 := by simp [E3]
  simp [hfin, abs_of_pos hr, ENNReal.ofReal_pow hr.le]

private lemma eLpNorm_smul_le_eLpNorm_three_mul_six {f : E3 → ℝ} {v : E3 → E3}
    (hf : AEStronglyMeasurable f volume) (hv : AEStronglyMeasurable v volume) :
    eLpNorm (fun x => f x • v x) 2 volume ≤ eLpNorm v 3 volume * eLpNorm f 6 volume := by
  have hfv : AEStronglyMeasurable (fun x => f x • v x) volume := hf.smul hv
  rw [eLpNorm_eq_eLpNorm'_of_ae (by simp) (by simp) hfv,
      eLpNorm_eq_eLpNorm'_of_ae (by simp) (by simp) hv,
      eLpNorm_eq_eLpNorm'_of_ae (by simp) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, eLpNorm']
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hmeas_v : AEMeasurable (fun x => ‖v x‖ₑ ^ (2 : ℝ)) volume := by
    have : (fun x => ‖v x‖ₑ ^ (2 : ℝ)) = fun x => (ENNReal.ofReal ‖v x‖) ^ (2 : ℝ) := by
      ext x; rw [ofReal_norm_eq_enorm']
    rw [this]
    exact (ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp continuous_norm)).measurable.comp_aemeasurable hv.aemeasurable
  have hmeas_f : AEMeasurable (fun x => ‖f x‖ₑ ^ (2 : ℝ)) volume := by
    have : (fun x => ‖f x‖ₑ ^ (2 : ℝ)) = fun x => (ENNReal.ofReal ‖f x‖) ^ (2 : ℝ) := by
      ext x; rw [ofReal_norm_eq_enorm']
    rw [this]
    exact (ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp continuous_norm)).measurable.comp_aemeasurable hf.aemeasurable
  have h_holder : ∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) * ‖f x‖ₑ ^ (2 : ℝ)
      ≤ (∫⁻ x, (‖v x‖ₑ ^ (2 : ℝ)) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) *
        (∫⁻ x, (‖f x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := by
    simpa only [Pi.mul_apply] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hmeas_v hmeas_f
  have h_eq : (∫⁻ x, ‖f x • v x‖ₑ ^ (2 : ℝ))
      = ∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) * ‖f x‖ₑ ^ (2 : ℝ) := by
    refine lintegral_congr fun x => ?_
    simp only [← ofReal_norm_eq_enorm', norm_smul,
      ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_comm _ _
  have h_v : (∫⁻ x, (‖v x‖ₑ ^ (2 : ℝ)) ^ (3 / 2 : ℝ)) = ∫⁻ x, ‖v x‖ₑ ^ (3 : ℝ) := by
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (3 / 2 : ℝ) = 3 by norm_num]
  have h_f : (∫⁻ x, (‖f x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) = ∫⁻ x, ‖f x‖ₑ ^ (6 : ℝ) := by
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (3 : ℝ) = 6 by norm_num]
  rw [h_v, h_f, ← h_eq] at h_holder
  calc (∫⁻ x, ‖f x • v x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      ≤ ((∫⁻ x, ‖v x‖ₑ ^ (3 : ℝ)) ^ (1 / (3 / 2 : ℝ)) *
          (∫⁻ x, ‖f x‖ₑ ^ (6 : ℝ)) ^ (1 / (3 : ℝ))) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow h_holder (by norm_num)
    _ = ((∫⁻ x, ‖v x‖ₑ ^ (3 : ℝ)) ^ (1 / (3 / 2 : ℝ))) ^ (1 / (2 : ℝ)) *
          ((∫⁻ x, ‖f x‖ₑ ^ (6 : ℝ)) ^ (1 / (3 : ℝ))) ^ (1 / (2 : ℝ)) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = (∫⁻ x, ‖v x‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) *
          (∫⁻ x, ‖f x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (1 / (3 / 2 : ℝ)) * (1 / (2 : ℝ)) = 1 / 3 by norm_num,
          show (1 / (3 : ℝ)) * (1 / (2 : ℝ)) = 1 / 6 by norm_num]

/-- The sharp Sobolev inequality for `C¹` functions in `L⁶` with `∇f ∈ L²`. -/
theorem talenti_of_memLp (hT : TalentiInequality) {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff)
    (h6 : MemLp ff 6 volume) (h2 : MemLp (∇ ff) 2 volume) :
    eLpNorm ff 6 volume ≤ ENNReal.ofReal sobolevS3 * eLpNorm (∇ ff) 2 volume := by
  let χ : ContDiffBump (0 : E3) := ⟨1, 2, zero_lt_one, by norm_num⟩
  have hχ_c1 : ContDiff ℝ 1 χ := χ.contDiff
  have hχ_zero : ∀ y : E3, 2 < ‖y‖ → ∇ χ y = 0 := fun y hy =>
    gradient_eq_zero_of_eventuallyEq_const (c := 0) <|
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{z : E3 | 2 < ‖z‖}, (isOpen_lt continuous_const continuous_norm).mem_nhds hy,
          fun z hz => χ.zero_of_le_dist (by simpa [χ, dist_zero_right] using hz.le)⟩
  obtain ⟨C, hC_nonneg, hC⟩ :=
    exists_bound_of_continuous_of_eq_zero_outside (continuous_gradient hχ_c1) hχ_zero
  let χ_n : ℕ → E3 → ℝ := fun n x => χ (((n : ℝ) + 1)⁻¹ • x)
  let g_n : ℕ → E3 → ℝ := fun n x => ff x * χ_n n x
  let A_n : ℕ → Set E3 := fun n => {x : E3 | ((n : ℝ) + 1) ≤ ‖x‖}
  have hA_meas (n : ℕ) : MeasurableSet (A_n n) :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hχn_c1 (n : ℕ) : ContDiff ℝ 1 (χ_n n) :=
    hχ_c1.comp (contDiff_id.const_smul ((n : ℝ) + 1)⁻¹)
  have hχn_zero_outer (n : ℕ) (x : E3) (hx : 2 * ((n : ℝ) + 1) ≤ ‖x‖) : χ_n n x = 0 := by
    have hRpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    apply χ.zero_of_le_dist
    simp only [χ, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
    rw [← div_eq_inv_mul, le_div_iff₀ hRpos]
    exact hx
  have hχn_one_inner (n : ℕ) (x : E3) (hx : ‖x‖ ≤ (n : ℝ) + 1) : χ_n n x = 1 := by
    have hRpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    apply χ.one_of_mem_closedBall
    simp only [χ, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
    rw [← div_eq_inv_mul, div_le_one hRpos]
    exact hx
  have hgrad_χn (n : ℕ) (x : E3) :
      ∇ (χ_n n) x = ((n : ℝ) + 1)⁻¹ • ∇ χ (((n : ℝ) + 1)⁻¹ • x) :=
    gradient_comp_smul hχ_c1 ((n : ℝ) + 1)⁻¹ x
  have hgrad_χn_zero_inner (n : ℕ) (x : E3) (hx : ‖x‖ < (n : ℝ) + 1) : ∇ (χ_n n) x = 0 :=
    gradient_eq_zero_of_eventuallyEq_const (c := 1) <|
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball (0 : E3) ((n : ℝ) + 1),
          Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hx),
          fun y hy => hχn_one_inner n y (by
            have : ‖y‖ < (n : ℝ) + 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
            exact this.le)⟩
  have hgrad_χn_zero_outer (n : ℕ) (x : E3) (hx : 2 * ((n : ℝ) + 1) < ‖x‖) : ∇ (χ_n n) x = 0 :=
    gradient_eq_zero_of_eventuallyEq_const (c := 0) <|
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{y : E3 | 2 * ((n : ℝ) + 1) < ‖y‖},
          (isOpen_lt continuous_const continuous_norm).mem_nhds hx,
          fun y hy => hχn_zero_outer n y hy.le⟩
  let K : ℝ≥0∞ :=
    ((ENNReal.ofReal (2 * C)) ^ 3 * volume (Metric.closedBall (0 : E3) 1)) ^ (1 / (3 : ℝ))
  have hK_ne_top : K ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        measure_closedBall_lt_top.ne)).ne
  have h_grad_χn_L3 (n : ℕ) : eLpNorm (∇ (χ_n n)) 3 volume ≤ K := by
    have hRpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [eLpNorm_eq_eLpNorm'_of_ae (by simp) (by simp)
      (continuous_gradient (hχn_c1 n)).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, eLpNorm']
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have hpt : ∀ x : E3, ‖∇ (χ_n n) x‖ₑ ^ (3 : ℝ)
        ≤ (Metric.closedBall (0 : E3) (2 * ((n : ℝ) + 1))).indicator
            (fun _ => (ENNReal.ofReal (C / ((n : ℝ) + 1))) ^ (3 : ℝ)) x := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (0 : E3) (2 * ((n : ℝ) + 1))
      · simp only [Set.indicator_of_mem hx, ← ofReal_norm_eq_enorm']
        refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)
        rw [hgrad_χn, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr hRpos.le)
      · have hgt : 2 * ((n : ℝ) + 1) < ‖x‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx
        rw [hgrad_χn_zero_outer n x hgt]
        simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc ∫⁻ x, ‖∇ (χ_n n) x‖ₑ ^ (3 : ℝ)
        ≤ ∫⁻ x, (Metric.closedBall (0 : E3) (2 * ((n : ℝ) + 1))).indicator
            (fun _ => (ENNReal.ofReal (C / ((n : ℝ) + 1))) ^ (3 : ℝ)) x := lintegral_mono hpt
      _ = (ENNReal.ofReal (C / ((n : ℝ) + 1))) ^ (3 : ℝ) *
            volume (Metric.closedBall (0 : E3) (2 * ((n : ℝ) + 1))) := by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
      _ = (ENNReal.ofReal (C / ((n : ℝ) + 1))) ^ 3 *
            (ENNReal.ofReal (2 * ((n : ℝ) + 1)) ^ 3 * volume (Metric.closedBall (0 : E3) 1)) := by
          rw [volume_closedBall_E3 (by positivity),
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      _ = (ENNReal.ofReal (C / ((n : ℝ) + 1)) * ENNReal.ofReal (2 * ((n : ℝ) + 1))) ^ 3 *
            volume (Metric.closedBall (0 : E3) 1) := by
          rw [← mul_assoc, ← mul_pow]
      _ = (ENNReal.ofReal (2 * C)) ^ 3 * volume (Metric.closedBall (0 : E3) 1) := by
          rw [← ENNReal.ofReal_mul (div_nonneg hC_nonneg hRpos.le)]
          have hcancel : C / ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1)) = 2 * C := by
            field_simp [hRpos.ne']
          rw [hcancel]
  let RHS : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal sobolevS3 *
      (eLpNorm (∇ ff) 2 volume + K * eLpNorm ((A_n n).indicator ff) 6 volume)
  have h_le (n : ℕ) : eLpNorm (g_n n) 6 volume ≤ RHS n := by
    have hgn_c1 : ContDiff ℝ 1 (g_n n) := hf.mul (hχn_c1 n)
    have hgn_supp : HasCompactSupport (g_n n) :=
      hasCompactSupport_of_eq_zero_outside (R := 2 * ((n : ℝ) + 1)) fun x hx => by
        simp [g_n, hχn_zero_outer n x hx.le]
    have h_step1 := talenti_of_contDiff_one_compact hT hgn_c1 hgn_supp
    have h_grad_gn : ∇ (g_n n) = (fun x => χ_n n x • ∇ ff x) + (fun x => ff x • ∇ (χ_n n) x) := by
      funext x
      exact gradient_mul (hf.differentiable one_ne_zero x) ((hχn_c1 n).differentiable one_ne_zero x)
    have h_tri : eLpNorm (∇ (g_n n)) 2 volume
        ≤ eLpNorm (fun x => χ_n n x • ∇ ff x) 2 volume +
          eLpNorm (fun x => ff x • ∇ (χ_n n) x) 2 volume := by
      rw [h_grad_gn]
      exact eLpNorm_add_le (by norm_num)
    have h_term1 : eLpNorm (fun x => χ_n n x • ∇ ff x) 2 volume ≤ eLpNorm (∇ ff) 2 volume := by
      have h_cont1 : Continuous (fun x => χ_n n x • ∇ ff x) :=
        (hχn_c1 n).continuous.smul (continuous_gradient hf)
      rw [eLpNorm_eq_eLpNorm'_of_ae (by simp) (by simp) h_cont1.aestronglyMeasurable,
          eLpNorm_eq_eLpNorm'_of_ae (by simp) (by simp) (continuous_gradient hf).aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, eLpNorm']
      refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← ofReal_norm_eq_enorm', ← ofReal_norm_eq_enorm']
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [χ_n]
      rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    have h_ind_eq : (fun x => ff x • ∇ (χ_n n) x)
        = (fun x => ((A_n n).indicator ff x) • ∇ (χ_n n) x) := by
      funext x
      by_cases hx : x ∈ A_n n
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, zero_smul,
          hgrad_χn_zero_inner n x (lt_of_not_ge hx), smul_zero]
    have h_term2 : eLpNorm (fun x => ff x • ∇ (χ_n n) x) 2 volume
        ≤ K * eLpNorm ((A_n n).indicator ff) 6 volume := by
      rw [h_ind_eq]
      calc eLpNorm (fun x => ((A_n n).indicator ff x) • ∇ (χ_n n) x) 2 volume
          ≤ eLpNorm (∇ (χ_n n)) 3 volume * eLpNorm ((A_n n).indicator ff) 6 volume :=
            eLpNorm_smul_le_eLpNorm_three_mul_six
              (hf.continuous.aestronglyMeasurable.indicator (hA_meas n))
              (continuous_gradient (hχn_c1 n)).aestronglyMeasurable
        _ ≤ K * eLpNorm ((A_n n).indicator ff) 6 volume := by
            gcongr
            exact h_grad_χn_L3 n
    calc eLpNorm (g_n n) 6 volume
        ≤ ENNReal.ofReal sobolevS3 * eLpNorm (∇ (g_n n)) 2 volume := h_step1
      _ ≤ ENNReal.ofReal sobolevS3 *
            (eLpNorm (∇ ff) 2 volume + K * eLpNorm ((A_n n).indicator ff) 6 volume) := by
          gcongr
          exact h_tri.trans (add_le_add h_term1 h_term2)
  have h_tail : Tendsto (fun n => eLpNorm ((A_n n).indicator ff) 6 volume) atTop (𝓝 0) := by
    have h_meas (n : ℕ) : Measurable (fun x => ‖(A_n n).indicator ff x‖ₑ ^ (6 : ℝ)) := by
      have : (fun x => ‖(A_n n).indicator ff x‖ₑ ^ (6 : ℝ))
          = fun x => (ENNReal.ofReal ‖(A_n n).indicator ff x‖) ^ (6 : ℝ) := by
        ext x; rw [ofReal_norm_eq_enorm']
      rw [this]
      exact (ENNReal.continuous_rpow_const.comp
        (ENNReal.continuous_ofReal.comp continuous_norm)).measurable.comp
        (hf.continuous.measurable.indicator (hA_meas n))
    have h_bound (n : ℕ) : ∀ᵐ x ∂volume, ‖(A_n n).indicator ff x‖ₑ ^ (6 : ℝ) ≤ ‖ff x‖ₑ ^ (6 : ℝ) :=
      Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ A_n n
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h_bound_fin : ∫⁻ x, ‖ff x‖ₑ ^ (6 : ℝ) ≠ ⊤ := by
      intro htop
      have hlt := h6.eLpNorm_lt_top
      rw [eLpNorm_eq_eLpNorm'_of_ae (by simp) (by simp) hf.continuous.aestronglyMeasurable] at hlt
      simp only [ENNReal.toReal_ofNat, eLpNorm', htop,
        ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at hlt
      exact lt_irrefl ⊤ hlt
    have h_lim : ∀ᵐ x ∂volume,
        Tendsto (fun n => ‖(A_n n).indicator ff x‖ₑ ^ (6 : ℝ)) atTop (𝓝 0) :=
      Filter.Eventually.of_forall fun x => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (Nat.floor ‖x‖)] with n hn
        have hlt : ‖x‖ < (n : ℝ) + 1 := by
          have h1 : ‖x‖ < (Nat.floor ‖x‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖x‖
          have h2' : (Nat.floor ‖x‖ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have hnot : x ∉ A_n n := not_le.mpr hlt
        simp [Set.indicator_of_notMem hnot, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h_int_lim := tendsto_lintegral_of_dominated_convergence
      (fun x => ‖ff x‖ₑ ^ (6 : ℝ)) h_meas h_bound h_bound_fin h_lim
    rw [lintegral_zero] at h_int_lim
    have h_tail_eq : (fun n => eLpNorm ((A_n n).indicator ff) 6 volume) =
        fun n => (∫⁻ x, ‖(A_n n).indicator ff x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) := by
      funext n
      rw [eLpNorm_eq_eLpNorm'_of_ae (by simp) (by simp)
        (hf.continuous.aestronglyMeasurable.indicator (hA_meas n))]
      simp only [ENNReal.toReal_ofNat, eLpNorm']
    rw [h_tail_eq]
    have h_rpow : Continuous (fun z : ℝ≥0∞ => z ^ (1 / (6 : ℝ))) := ENNReal.continuous_rpow_const
    have h_res :
        Tendsto (fun n => (∫⁻ x, ‖(A_n n).indicator ff x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ)))
          atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / (6 : ℝ)))) :=
      h_rpow.continuousAt.tendsto.comp h_int_lim
    rwa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / (6 : ℝ))] at h_res
  let L : ℝ≥0∞ := ENNReal.ofReal sobolevS3 * eLpNorm (∇ ff) 2 volume
  have hRHS_lim : Tendsto RHS atTop (𝓝 L) := by
    have h1 : Tendsto (fun n => K * eLpNorm ((A_n n).indicator ff) 6 volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h_tail (Or.inr hK_ne_top)
    have h2' : Tendsto
        (fun n => eLpNorm (∇ ff) 2 volume + K * eLpNorm ((A_n n).indicator ff) 6 volume)
        atTop (𝓝 (eLpNorm (∇ ff) 2 volume)) := by
      simpa using tendsto_const_nhds.add h1
    exact ENNReal.Tendsto.const_mul h2' (Or.inr ENNReal.ofReal_ne_top)
  have h_int_le (n : ℕ) : ∫⁻ x, ‖g_n n x‖ₑ ^ (6 : ℝ) ≤ (RHS n) ^ (6 : ℝ) := by
    have h1 := ENNReal.rpow_le_rpow (h_le n) (by norm_num : (0 : ℝ) ≤ 6)
    have hgn_cont : Continuous (g_n n) := (hf.mul (hχn_c1 n)).continuous
    rw [eLpNorm_eq_eLpNorm'_of_ae (by simp) (by simp) hgn_cont.aestronglyMeasurable] at h1
    simp only [ENNReal.toReal_ofNat, eLpNorm'] at h1
    rw [← ENNReal.rpow_mul, show (1 / (6 : ℝ)) * 6 = 1 by norm_num, ENNReal.rpow_one] at h1
    exact h1
  have h_lim_pt (x : E3) :
      Tendsto (fun n => ‖g_n n x‖ₑ ^ (6 : ℝ)) atTop (𝓝 (‖ff x‖ₑ ^ (6 : ℝ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Nat.floor ‖x‖)] with n hn
    have hle_x : ‖x‖ ≤ (n : ℝ) + 1 := by
      have h1 : ‖x‖ < (Nat.floor ‖x‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖x‖
      have h2' : (Nat.floor ‖x‖ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    simp [g_n, hχn_one_inner n x hle_x]
  have h_gn_meas (n : ℕ) : Measurable (fun x => ‖g_n n x‖ₑ ^ (6 : ℝ)) := by
    have : (fun x => ‖g_n n x‖ₑ ^ (6 : ℝ)) = fun x => (ENNReal.ofReal ‖g_n n x‖) ^ (6 : ℝ) := by
      ext x; rw [ofReal_norm_eq_enorm']
    rw [this]
    exact (ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp
        (continuous_norm.comp (hf.continuous.mul (hχn_c1 n).continuous)))).measurable
  have h_int_ff : ∫⁻ x, ‖ff x‖ₑ ^ (6 : ℝ) ≤ L ^ (6 : ℝ) := by
    have h_rpow6 : Continuous (fun z : ℝ≥0∞ => z ^ (6 : ℝ)) := ENNReal.continuous_rpow_const
    calc ∫⁻ x, ‖ff x‖ₑ ^ (6 : ℝ)
        = ∫⁻ x, liminf (fun n => ‖g_n n x‖ₑ ^ (6 : ℝ)) atTop :=
          lintegral_congr fun x => (h_lim_pt x).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ‖g_n n x‖ₑ ^ (6 : ℝ)) atTop :=
          lintegral_liminf_le h_gn_meas
      _ ≤ liminf (fun n => (RHS n) ^ (6 : ℝ)) atTop :=
          Filter.liminf_le_liminf (Filter.Eventually.of_forall h_int_le)
      _ = L ^ (6 : ℝ) :=
          (h_rpow6.continuousAt.tendsto.comp hRHS_lim).liminf_eq
  rw [eLpNorm_eq_eLpNorm'_of_ae (by simp) (by simp) hf.continuous.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, eLpNorm']
  calc (∫⁻ x, ‖ff x‖ₑ ^ (6 : ℝ)) ^ (1 / (6 : ℝ))
      ≤ (L ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) := ENNReal.rpow_le_rpow h_int_ff (by norm_num)
    _ = L := by rw [← ENNReal.rpow_mul, show (6 : ℝ) * (1 / 6) = 1 by norm_num, ENNReal.rpow_one]

private lemma sobolevS3_nonneg : 0 ≤ sobolevS3 := by
  unfold sobolevS3
  positivity

private lemma eLpNorm_sum_le_of_continuous {κ : Type*} (s : Finset κ) (g : κ → E3 → ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => ∑ i ∈ s, g i x) p volume ≤ ∑ i ∈ s, eLpNorm (g i) p volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change eLpNorm (0 : E3 → ℝ) p volume ≤ 0
    simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    calc eLpNorm (fun x => g a x + ∑ i ∈ s, g i x) p volume
        = eLpNorm (g a + fun x => ∑ i ∈ s, g i x) p volume := rfl
      _ ≤ eLpNorm (g a) p volume + eLpNorm (fun x => ∑ i ∈ s, g i x) p volume :=
          eLpNorm_add_le hp
      _ ≤ eLpNorm (g a) p volume + ∑ i ∈ s, eLpNorm (g i) p volume := by
          gcongr

private lemma eLpNorm_sq_three_eq {f : E3 → ℝ} (hf : Continuous f) :
    eLpNorm (fun x => f x ^ 2) 3 volume = (eLpNorm f 6 volume) ^ 2 := by
  have hf2 : Continuous (fun x => f x ^ 2) := (continuous_pow 2).comp hf
  rw [eLpNorm_eq_eLpNorm'_of_ae (by simp) (by simp) hf2.aestronglyMeasurable,
      eLpNorm_eq_eLpNorm'_of_ae (by simp) (by simp) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, eLpNorm']
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
    show (1 / (6 : ℝ)) * ((2 : ℕ) : ℝ) = 1 / 3 by norm_num]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [show (6 : ℝ) = (2 : ℝ) * (3 : ℝ) by norm_num, ENNReal.rpow_mul]
  congr 1
  rw [← ofReal_norm_eq_enorm', ← ofReal_norm_eq_enorm', norm_pow,
    ENNReal.ofReal_pow (norm_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast]

private lemma eLpNorm_sqrt_nonneg_six_sq {h : E3 → ℝ} (hcont : Continuous h) (hh : ∀ x, 0 ≤ h x) :
    (eLpNorm (fun x => Real.sqrt (h x)) 6 volume) ^ 2 = eLpNorm h 3 volume := by
  have hsqrt_cont : Continuous (fun x => Real.sqrt (h x)) := Real.continuous_sqrt.comp hcont
  rw [eLpNorm_eq_eLpNorm'_of_ae (by simp) (by simp) hsqrt_cont.aestronglyMeasurable,
      eLpNorm_eq_eLpNorm'_of_ae (by simp) (by simp) hcont.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, eLpNorm']
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
    show (1 / (6 : ℝ)) * ((2 : ℕ) : ℝ) = 1 / 3 by norm_num]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [show (6 : ℝ) = (2 : ℝ) * (3 : ℝ) by norm_num, ENNReal.rpow_mul]
  congr 1
  rw [← ofReal_norm_eq_enorm', ← ofReal_norm_eq_enorm',
    Real.norm_of_nonneg (Real.sqrt_nonneg (h x)), Real.norm_of_nonneg (hh x),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg (h x)), Real.sq_sqrt (hh x)]

/-- The same for a finite family of functions, with Euclidean norms inside:
`‖(∑ f_i²)^{1/2}‖_{L⁶}² ≤ S₃² ∑ ‖∇f_i‖_{L²}²`. -/
theorem talenti_family (hT : TalentiInequality) {κ : Type*} [Fintype κ] {ff : κ → E3 → ℝ}
    (hf : ∀ ii, ContDiff ℝ 1 (ff ii)) (h6 : ∀ ii, MemLp (ff ii) 6 volume)
    (h2 : ∀ ii, MemLp (∇ (ff ii)) 2 volume) :
    (eLpNorm (fun xx => Real.sqrt (∑ ii, ff ii xx ^ 2)) 6 volume) ^ 2
      ≤ ENNReal.ofReal (sobolevS3 ^ 2) * ∑ ii, (eLpNorm (∇ (ff ii)) 2 volume) ^ 2 := by
  have h_nonneg (xx : E3) : 0 ≤ ∑ ii, ff ii xx ^ 2 :=
    Finset.sum_nonneg fun ii _ => sq_nonneg (ff ii xx)
  have h_sum_cont : Continuous (fun xx => ∑ ii, ff ii xx ^ 2) := by
    have h : ∀ s : Finset κ, Continuous (fun xx => ∑ ii ∈ s, ff ii xx ^ 2) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((continuous_pow 2).comp (hf a).continuous).add ih
    exact h Finset.univ
  have hS3_sq : ENNReal.ofReal (sobolevS3 ^ 2) = (ENNReal.ofReal sobolevS3) ^ 2 := by
    rw [sq, sq, ENNReal.ofReal_mul sobolevS3_nonneg]
  calc (eLpNorm (fun xx => Real.sqrt (∑ ii, ff ii xx ^ 2)) 6 volume) ^ 2
      = eLpNorm (fun xx => ∑ ii, ff ii xx ^ 2) 3 volume :=
        eLpNorm_sqrt_nonneg_six_sq h_sum_cont h_nonneg
    _ ≤ ∑ ii, eLpNorm (fun xx => ff ii xx ^ 2) 3 volume :=
        eLpNorm_sum_le_of_continuous Finset.univ (fun ii xx => ff ii xx ^ 2) (by norm_num)
    _ = ∑ ii, (eLpNorm (ff ii) 6 volume) ^ 2 := by
        refine Finset.sum_congr rfl fun ii _ => eLpNorm_sq_three_eq (hf ii).continuous
    _ ≤ ∑ ii, (ENNReal.ofReal sobolevS3 * eLpNorm (∇ (ff ii)) 2 volume) ^ 2 := by
        refine Finset.sum_le_sum fun ii _ => ?_
        have hle := talenti_of_memLp hT (hf ii) (h6 ii) (h2 ii)
        rw [sq, sq]
        gcongr
    _ = ∑ ii, ENNReal.ofReal (sobolevS3 ^ 2) * (eLpNorm (∇ (ff ii)) 2 volume) ^ 2 := by
        refine Finset.sum_congr rfl fun ii _ => by rw [mul_pow, hS3_sq]
    _ = ENNReal.ofReal (sobolevS3 ^ 2) * ∑ ii, (eLpNorm (∇ (ff ii)) 2 volume) ^ 2 := by
        rw [← Finset.mul_sum]

end DynamoLaws
