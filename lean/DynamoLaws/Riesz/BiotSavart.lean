-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Basic

/-!
# The Biot–Savart integral of smooth compactly supported fields

The gradient bound `‖∇ (T K)‖_{L²} ≤ ‖K‖_{L²}` for the vector Biot–Savart integral, from the
representation of a function by its gradient and the vanishing of rotational derivatives.
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace Gradient

/-! ### Basic Euclidean algebra in `E3` -/

private lemma ext_E3 {xx yy : E3} (h0 : xx 0 = yy 0) (h1 : xx 1 = yy 1) (h2 : xx 2 = yy 2) :
    xx = yy := by
  ext jj
  fin_cases jj
  · exact h0
  · exact h1
  · exact h2

private lemma vec3_zero (a b c : ℝ) : (!₂[a, b, c] : E3) 0 = a := rfl
private lemma vec3_one (a b c : ℝ) : (!₂[a, b, c] : E3) 1 = b := rfl
private lemma vec3_two (a b c : ℝ) : (!₂[a, b, c] : E3) 2 = c := rfl

private lemma basisVec_apply (ii jj : Fin 3) : basisVec ii jj = if jj = ii then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

private lemma norm_sq_eq_sum (aa : E3) : ‖aa‖ ^ 2 = aa 0 ^ 2 + aa 1 ^ 2 + aa 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_eq_sum (aa bb : E3) : ⟪aa, bb⟫ = aa 0 * bb 0 + aa 1 * bb 1 + aa 2 * bb 2 := by
  have h1 : ‖aa + bb‖ ^ 2 = ⟪aa + bb, aa + bb⟫ := (real_inner_self_eq_norm_sq (aa + bb)).symm
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_sq_eq_sum, norm_sq_eq_sum, norm_sq_eq_sum] at h1
  simp only [PiLp.add_apply] at h1
  have h2 : (aa 0 + bb 0) ^ 2 + (aa 1 + bb 1) ^ 2 + (aa 2 + bb 2) ^ 2 =
      aa 0 ^ 2 + aa 1 ^ 2 + aa 2 ^ 2 + bb 0 ^ 2 + bb 1 ^ 2 + bb 2 ^ 2 +
        2 * (aa 0 * bb 0 + aa 1 * bb 1 + aa 2 * bb 2) := by ring
  linarith [real_inner_comm aa bb]

private lemma inner_basisVec (aa : E3) (ii : Fin 3) : ⟪aa, basisVec ii⟫ = aa ii := by
  rw [inner_eq_sum]
  fin_cases ii <;> simp [basisVec_apply]

private lemma inner_basisVec_left (ii : Fin 3) (aa : E3) : ⟪basisVec ii, aa⟫ = aa ii := by
  rw [real_inner_comm, inner_basisVec]

private lemma norm_basisVec (ii : Fin 3) : ‖basisVec ii‖ = 1 := by
  have h : ‖basisVec ii‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_eq_sum]
    fin_cases ii <;> simp [basisVec_apply]
  nlinarith [norm_nonneg (basisVec ii)]

private lemma abs_apply_le_norm (aa : E3) (ii : Fin 3) : |aa ii| ≤ ‖aa‖ := by
  have hsq : (aa ii) ^ 2 ≤ ‖aa‖ ^ 2 := by
    rw [norm_sq_eq_sum]
    have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
    rcases hii with rfl | rfl | rfl <;>
      nlinarith [sq_nonneg (aa 0), sq_nonneg (aa 1), sq_nonneg (aa 2)]
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (aa ii), norm_nonneg aa]

private lemma norm_le_sum_abs (aa : E3) : ‖aa‖ ≤ |aa 0| + |aa 1| + |aa 2| := by
  have hsq : ‖aa‖ ^ 2 ≤ (|aa 0| + |aa 1| + |aa 2|) ^ 2 := by
    rw [norm_sq_eq_sum]
    nlinarith [sq_abs (aa 0), sq_abs (aa 1), sq_abs (aa 2),
      abs_nonneg (aa 0), abs_nonneg (aa 1), abs_nonneg (aa 2)]
  nlinarith [norm_nonneg aa, abs_nonneg (aa 0), abs_nonneg (aa 1), abs_nonneg (aa 2)]

private lemma eq_sum_basisVec (aa : E3) :
    aa = aa 0 • basisVec 0 + aa 1 • basisVec 1 + aa 2 • basisVec 2 := by
  ext jj
  fin_cases jj <;> simp [basisVec_apply]

private lemma continuous_coord (ii : Fin 3) : Continuous (fun xx : E3 => xx ii) := by
  have h : (fun xx : E3 => xx ii) = fun xx => ⟪basisVec ii, xx⟫ := by
    ext xx
    exact (inner_basisVec_left ii xx).symm
  rw [h]
  exact continuous_const.inner continuous_id

private lemma cross_apply_zero (a b : E3) : cross a b 0 = a 1 * b 2 - a 2 * b 1 := by
  simp [cross]

private lemma cross_apply_one (a b : E3) : cross a b 1 = a 2 * b 0 - a 0 * b 2 := by
  simp [cross]

private lemma cross_apply_two (a b : E3) : cross a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [cross]

private lemma norm_cross_le (a b : E3) : ‖cross a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hsq : ‖cross a b‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_sum, norm_sq_eq_sum, norm_sq_eq_sum]
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two]
    have hid :
        (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 + (a 0 * b 1 - a 1 * b 0) ^ 2 +
          (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 =
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) := by ring
    linarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]
  nlinarith [norm_nonneg (cross a b), mul_nonneg (norm_nonneg a) (norm_nonneg b)]

private lemma inner_basisVec_cross (ii : Fin 3) (u z : E3) :
    ⟪basisVec ii, cross u z⟫ = -⟪u, cross (basisVec ii) z⟫ := by
  rw [inner_eq_sum, inner_eq_sum]
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two]
  fin_cases ii <;> simp [basisVec_apply] <;> ring

private def crossBL : E3 →ₗ[ℝ] E3 →ₗ[ℝ] E3 where
  toFun a :=
    { toFun := fun b => cross a b
      map_add' := fun b1 b2 => by
        ext i; fin_cases i <;> simp [cross_apply_zero, cross_apply_one, cross_apply_two] <;> ring
      map_smul' := fun c b => by
        ext i; fin_cases i <;> simp [cross_apply_zero, cross_apply_one, cross_apply_two] <;> ring }
  map_add' a1 a2 := by
    ext b i; fin_cases i <;> simp [cross_apply_zero, cross_apply_one, cross_apply_two] <;> ring
  map_smul' c a := by
    ext b i; fin_cases i <;> simp [cross_apply_zero, cross_apply_one, cross_apply_two] <;> ring

private def crossCLM : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  LinearMap.mkContinuous₂ crossBL 1 (fun a b => by
    simpa [crossBL] using norm_cross_le a b)

private lemma crossCLM_apply (a b : E3) : crossCLM a b = cross a b := rfl

private def smulCLM : ℝ →L[ℝ] E3 →L[ℝ] E3 :=
  LinearMap.mkContinuous₂ (LinearMap.lsmul ℝ E3) 1 (fun c v => by
    simp [norm_smul])

private lemma smulCLM_apply (c : ℝ) (v : E3) : smulCLM c v = c • v := rfl

private lemma inner_gradient_eq_fderiv (g : E3 → ℝ) (xx vv : E3) :
    ⟪∇ g xx, vv⟫ = fderiv ℝ g xx vv := by
  simp [gradient]

private lemma fderiv_coord {F : E3 → E3} (hF : Differentiable ℝ F) (ii : Fin 3) (xx vv : E3) :
    fderiv ℝ (fun yy => F yy ii) xx vv = (fderiv ℝ F xx vv) ii := by
  let ev : E3 →L[ℝ] ℝ := innerSL ℝ (basisVec ii)
  have hev : (fun yy => F yy ii) = ev ∘ F := by
    ext yy
    exact (inner_basisVec_left ii (F yy)).symm
  have hd : HasFDerivAt (ev ∘ F) (ev.comp (fderiv ℝ F xx)) xx :=
    ev.hasFDerivAt.comp xx (hF xx).hasFDerivAt
  rw [hev, hd.fderiv]
  exact inner_basisVec_left ii (fderiv ℝ F xx vv)

private lemma gradient_coord_apply {F : E3 → E3} (hF : Differentiable ℝ F) (ii jj : Fin 3)
    (xx : E3) : (∇ (fun yy => F yy ii) xx) jj = (fderiv ℝ F xx (basisVec jj)) ii := by
  rw [← inner_basisVec, inner_gradient_eq_fderiv, fderiv_coord hF]

private lemma contDiff_coord {F : E3 → E3} (hF : ContDiff ℝ ∞ F) (ii : Fin 3) :
    ContDiff ℝ ∞ (fun yy => F yy ii) := by
  have hev : (fun yy => F yy ii) = (innerSL ℝ (basisVec ii)) ∘ F := by
    ext yy
    exact (inner_basisVec_left ii (F yy)).symm
  rw [hev]
  exact (innerSL ℝ (basisVec ii)).contDiff.comp hF

private lemma clm_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E →L[ℝ] F) (x : E) :
    (f + g) x = f x + g x := by simp

private lemma clm_sub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E →L[ℝ] F) (x : E) :
    (f - g) x = f x - g x := by simp

private lemma clm_smul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (f : E →L[ℝ] F) (x : E) :
    (c • f) x = c • f x := by simp

private lemma differentiable_of_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ f :=
  hf.differentiable (by first | simp | exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))

private lemma contDiff_fderiv_top {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fderiv ℝ f) :=
  hf.fderiv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))

private lemma continuous_fderiv_top {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    Continuous (fderiv ℝ f) :=
  (contDiff_fderiv_top hf).continuous

private lemma contDiff_one_of_top {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 1 f :=
  hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))

private lemma integrable_add_fun {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f g : α → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

private lemma integrable_sub_fun {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f g : α → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ := hf.sub hg

/-! ### Compact support helpers -/

private lemma exists_radius_of_hasCompactSupport {E : Type*} [Zero E] {f : E3 → E}
    (hc : HasCompactSupport f) : ∃ R : ℝ, 1 ≤ R ∧ ∀ x, R ≤ ‖x‖ → f x = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : E3)
  refine ⟨max R 1 + 1, by linarith [le_max_right R 1], fun x hx => ?_⟩
  by_contra hne
  have hmem : x ∈ Metric.closedBall (0 : E3) R := hR (subset_closure hne)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith [le_max_left R 1]

private lemma exists_bound_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E] {f : E3 → E}
    (hf : Continuous f) (hc : HasCompactSupport f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · have h0 : f x = 0 := by
      by_contra hne
      exact hx (subset_closure hne)
    rw [h0, norm_zero]
    exact le_max_right _ _

private lemma fderiv_eq_zero_of_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E3 → E} {R : ℝ} (hzero : ∀ x, R ≤ ‖x‖ → f x = 0) {x : E3} (hx : R + 1 ≤ ‖x‖) :
    fderiv ℝ f x = 0 := by
  have hev : f =ᶠ[𝓝 x] fun _ => (0 : E) := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hny : R ≤ ‖y‖ := by
      have htri := norm_sub_norm_le x y
      rw [norm_sub_rev] at htri
      linarith
    exact hzero y hny
  exact ((hasFDerivAt_const (0 : E) x).congr_of_eventuallyEq hev).fderiv

private lemma hasCompactSupport_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E3 → E} (hc : HasCompactSupport f) (v : E3) :
    HasCompactSupport (fun x => fderiv ℝ f x v) := by
  obtain ⟨R, _, hR⟩ := exists_radius_of_hasCompactSupport hc
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (R + 1)) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push_neg at hgt
  have hf0 : fderiv ℝ f x = 0 := fderiv_eq_zero_of_radius hR hgt.le
  exact hx (by simp [hf0])

private lemma hasCompactSupport_gradient {f : E3 → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (∇ f) := by
  obtain ⟨R, _, hR⟩ := exists_radius_of_hasCompactSupport hc
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (R + 1)) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push_neg at hgt
  have hf0 : fderiv ℝ f x = 0 := fderiv_eq_zero_of_radius hR hgt.le
  exact hx (by simp [gradient, hf0])

private lemma hasCompactSupport_coord {F : E3 → E3} (hc : HasCompactSupport F) (ii : Fin 3) :
    HasCompactSupport (fun x => F x ii) := by
  obtain ⟨R, _, hR⟩ := exists_radius_of_hasCompactSupport hc
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push_neg at hgt
  exact hx (by simp [hR x hgt.le])

/-! ### Dyadic-shell integrability bounds in `E3` -/

private lemma enorm_le_ofReal {E : Type*} [SeminormedAddCommGroup E] {v : E} {r : ℝ}
    (h : ‖v‖ ≤ r) : ‖v‖ₑ ≤ ENNReal.ofReal r := by
  rw [ENNReal.ofReal]
  exact ENNReal.coe_le_coe.mpr
    ((Real.le_toNNReal_iff_coe_le ((norm_nonneg v).trans h)).2 h)

private lemma lintegral_inv_norm_sq_closedBall_lt_top (R : ℝ) (hR : 0 < R) :
    ∫⁻ zz in Metric.closedBall (0 : E3) R, ENNReal.ofReal ((‖zz‖ ^ 2)⁻¹) < ⊤ := by
  classical
  let f : E3 → ℝ≥0∞ := fun zz => ENNReal.ofReal ((‖zz‖ ^ 2)⁻¹)
  let A : ℕ → Set E3 := fun n => {z | R / 2 ^ (n + 1) < ‖z‖ ∧ ‖z‖ ≤ R / 2 ^ n}
  have hf_meas : Measurable f :=
    ENNReal.continuous_ofReal.measurable.comp ((continuous_norm.pow 2).measurable.inv)
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hpt : ∀ z : E3, (Metric.closedBall (0 : E3) R).indicator f z ≤ ∑' n, (A n).indicator f z := by
    intro z
    by_cases hz : z ∈ Metric.closedBall (0 : E3) R
    · by_cases hz0 : z = 0
      · subst hz0
        rw [Set.indicator_of_mem hz]
        simp [f]
      · have hnz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hnz_le : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        have hex : ∃ n : ℕ, R / (2 : ℝ) ^ (n + 1) < ‖z‖ := by
          obtain ⟨k, hk⟩ := exists_nat_gt (R / ‖z‖)
          refine ⟨k, ?_⟩
          have hk2 : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
            have h1 : k < 2 ^ k := Nat.lt_two_pow_self
            have h2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast h1
            have h3 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
              rw [pow_succ (2 : ℝ) k]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
            linarith
          have hdiv : R / ‖z‖ < (2 : ℝ) ^ (k + 1) := hk.trans hk2
          rw [div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)]
          rw [div_lt_iff₀ hnz_pos] at hdiv
          linarith
        have ⟨n, hmem⟩ : ∃ n : ℕ, z ∈ A n := by
          let m0 := Nat.find hex
          have hn_lt : R / (2 : ℝ) ^ (m0 + 1) < ‖z‖ := Nat.find_spec hex
          have hn_le : ‖z‖ ≤ R / (2 : ℝ) ^ m0 := by
            cases hn : m0 with
            | zero => simpa using hnz_le
            | succ m =>
              have hmin := Nat.find_min hex (show m < m0 by omega)
              push_neg at hmin
              exact hmin
          exact ⟨m0, hn_lt, hn_le⟩
        calc (Metric.closedBall (0 : E3) R).indicator f z
            = f z := Set.indicator_of_mem hz f
          _ = (A n).indicator f z := (Set.indicator_of_mem hmem f).symm
          _ ≤ ∑' k, (A k).indicator f z := by
              let g : ℕ → ℝ≥0∞ := fun k => (A k).indicator f z
              change g n ≤ ∑' k, g k
              exact ENNReal.le_tsum n
    · simp [hz]
  have hle1 : ∫⁻ z in Metric.closedBall (0 : E3) R, f z ≤ ∑' n, ∫⁻ z in A n, f z := by
    calc ∫⁻ z in Metric.closedBall (0 : E3) R, f z
        = ∫⁻ z, (Metric.closedBall (0 : E3) R).indicator f z :=
          (lintegral_indicator measurableSet_closedBall f).symm
      _ ≤ ∫⁻ z, ∑' n, (A n).indicator f z := lintegral_mono hpt
      _ = ∑' n, ∫⁻ z, (A n).indicator f z :=
          lintegral_tsum (fun n => (hf_meas.indicator (hA_meas n)).aemeasurable)
      _ = ∑' n, ∫⁻ z in A n, f z := by
          simp_rw [lintegral_indicator (hA_meas _)]
  have hterm : ∀ n : ℕ, ∫⁻ z in A n, f z ≤
      (ENNReal.ofReal (4 * R) * volume (Metric.ball (0 : E3) 1)) *
        (ENNReal.ofReal (1 / 2)) ^ n := by
    intro n
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have h2pos1 : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := pow_pos (by norm_num) (n + 1)
    have hsub : A n ⊆ Metric.closedBall (0 : E3) (R / 2 ^ n) := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2
    have hbound : ∀ z ∈ A n, f z ≤ ENNReal.ofReal (4 * (4 : ℝ) ^ n / R ^ 2) := by
      intro z hz
      apply ENNReal.ofReal_le_ofReal
      have hr : R / 2 ^ (n + 1) < ‖z‖ := hz.1
      have hpos : 0 < R / 2 ^ (n + 1) := div_pos hR h2pos1
      have hsq : (R / 2 ^ (n + 1)) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
      have hinv : (‖z‖ ^ 2)⁻¹ ≤ ((R / 2 ^ (n + 1)) ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hpos) hsq
      have heq : ((R / 2 ^ (n + 1)) ^ 2)⁻¹ = 4 * (4 : ℝ) ^ n / R ^ 2 := by
        rw [div_pow, inv_div]
        have h2sq : ((2 : ℝ) ^ (n + 1)) ^ 2 = 4 * (4 : ℝ) ^ n := by
          rw [pow_succ (2 : ℝ) n, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
          norm_num
          ring
        rw [h2sq]
      linarith
    have hvol : volume (A n) ≤
        ENNReal.ofReal ((R / 2 ^ n) ^ 3) * volume (Metric.ball (0 : E3) 1) := by
      calc volume (A n) ≤ volume (Metric.closedBall (0 : E3) (R / 2 ^ n)) := measure_mono hsub
        _ = ENNReal.ofReal ((R / 2 ^ n) ^ Module.finrank ℝ E3) *
              volume (Metric.ball (0 : E3) 1) :=
            Measure.addHaar_closedBall volume (0 : E3) (div_nonneg hR.le h2pos.le)
        _ = ENNReal.ofReal ((R / 2 ^ n) ^ 3) * volume (Metric.ball (0 : E3) 1) := by
            rw [finrank_euclideanSpace_fin]
    have halg : ENNReal.ofReal (4 * (4 : ℝ) ^ n / R ^ 2) * ENNReal.ofReal ((R / 2 ^ n) ^ 3) =
        ENNReal.ofReal (4 * R) * (ENNReal.ofReal (1 / 2)) ^ n := by
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        rw [← mul_pow]; norm_num
      rw [div_pow, one_div, inv_pow, h4]
      field_simp [hR.ne', h2pos.ne'] <;> ring
    calc ∫⁻ z in A n, f z
        ≤ ∫⁻ _ in A n, ENNReal.ofReal (4 * (4 : ℝ) ^ n / R ^ 2) :=
          setLIntegral_mono' (hA_meas n) hbound
      _ = ENNReal.ofReal (4 * (4 : ℝ) ^ n / R ^ 2) * volume (A n) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (4 * (4 : ℝ) ^ n / R ^ 2) *
            (ENNReal.ofReal ((R / 2 ^ n) ^ 3) * volume (Metric.ball (0 : E3) 1)) := by
          gcongr
      _ = (ENNReal.ofReal (4 * (4 : ℝ) ^ n / R ^ 2) * ENNReal.ofReal ((R / 2 ^ n) ^ 3)) *
            volume (Metric.ball (0 : E3) 1) := by rw [mul_assoc]
      _ = (ENNReal.ofReal (4 * R) * volume (Metric.ball (0 : E3) 1)) *
            (ENNReal.ofReal (1 / 2)) ^ n := by rw [halg]; ring
  have hsum : ∑' n, ∫⁻ z in A n, f z < ⊤ := by
    calc ∑' n, ∫⁻ z in A n, f z
        ≤ ∑' n, (ENNReal.ofReal (4 * R) * volume (Metric.ball (0 : E3) 1)) *
            (ENNReal.ofReal (1 / 2)) ^ n := ENNReal.tsum_le_tsum hterm
      _ = (ENNReal.ofReal (4 * R) * volume (Metric.ball (0 : E3) 1)) *
            ∑' n, (ENNReal.ofReal (1 / 2)) ^ n := ENNReal.tsum_mul_left
      _ = (ENNReal.ofReal (4 * R) * volume (Metric.ball (0 : E3) 1)) *
            (1 - ENNReal.ofReal (1 / 2))⁻¹ := by rw [ENNReal.tsum_geometric]
      _ < ⊤ := by
          apply ENNReal.mul_lt_top
          · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
          · rw [ENNReal.inv_lt_top]
            have hlt : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
              rw [← ENNReal.ofReal_one]
              exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
            exact tsub_pos_iff_lt.mpr hlt
  exact lt_of_le_of_lt hle1 hsum

private lemma integrableOn_inv_norm_sq_closedBall (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun zz : E3 => (‖zz‖ ^ 2)⁻¹) (Metric.closedBall 0 R) volume := by
  refine ⟨((continuous_norm.pow 2).measurable.inv).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt ?_ (lintegral_inv_norm_sq_closedBall_lt_top R hR)
  refine lintegral_mono fun z => ?_
  exact enorm_le_ofReal (le_of_eq (Real.norm_of_nonneg (by positivity)))

private lemma lintegral_one_add_norm_inv_pow_lt_top (p : ℕ) (hp : 4 ≤ p) :
    ∫⁻ zz : E3, ENNReal.ofReal (((1 + ‖zz‖) ^ p)⁻¹) < ⊤ := by
  classical
  let f : E3 → ℝ≥0∞ := fun zz => ENNReal.ofReal (((1 + ‖zz‖) ^ p)⁻¹)
  let B0 : Set E3 := Metric.closedBall (0 : E3) 1
  let B : ℕ → Set E3 := fun n => {z | (2 : ℝ) ^ n < ‖z‖ ∧ ‖z‖ ≤ (2 : ℝ) ^ (n + 1)}
  have hf_meas : Measurable f :=
    ENNReal.continuous_ofReal.measurable.comp
      (((continuous_const.add continuous_norm).pow p).measurable.inv)
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n =>
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hpt : ∀ z : E3, f z ≤ B0.indicator f z + ∑' n, (B n).indicator f z := by
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · have hmem : z ∈ B0 := by simpa [B0, Metric.mem_closedBall, dist_zero_right] using hz
      rw [Set.indicator_of_mem hmem]
      exact le_self_add
    · push_neg at hz
      have hex : ∃ n : ℕ, ‖z‖ ≤ (2 : ℝ) ^ (n + 1) := by
        obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
        refine ⟨k, ?_⟩
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast h1
        have h3 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
          rw [pow_succ (2 : ℝ) k]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
        linarith
      have ⟨n, hmem⟩ : ∃ n : ℕ, z ∈ B n := by
        let m0 := Nat.find hex
        have hn_le : ‖z‖ ≤ (2 : ℝ) ^ (m0 + 1) := Nat.find_spec hex
        have hn_gt : (2 : ℝ) ^ m0 < ‖z‖ := by
          cases hn : m0 with
          | zero => simpa using hz
          | succ m =>
            have hmin := Nat.find_min hex (show m < m0 by omega)
            push_neg at hmin
            exact hmin
        exact ⟨m0, hn_gt, hn_le⟩
      calc f z = (B n).indicator f z := (Set.indicator_of_mem hmem f).symm
        _ ≤ ∑' k, (B k).indicator f z := by
            let g : ℕ → ℝ≥0∞ := fun k => (B k).indicator f z
            change g n ≤ ∑' k, g k
            exact ENNReal.le_tsum n
        _ ≤ B0.indicator f z + ∑' k, (B k).indicator f z := le_add_self
  have hle1 : ∫⁻ z, f z ≤ (∫⁻ z in B0, f z) + ∑' n, ∫⁻ z in B n, f z := by
    calc ∫⁻ z, f z
        ≤ ∫⁻ z, (B0.indicator f z + ∑' n, (B n).indicator f z) := lintegral_mono hpt
      _ = (∫⁻ z, B0.indicator f z) + ∫⁻ z, ∑' n, (B n).indicator f z :=
          lintegral_add_left (hf_meas.indicator measurableSet_closedBall) _
      _ = (∫⁻ z in B0, f z) + ∑' n, ∫⁻ z in B n, f z := by
          rw [lintegral_indicator measurableSet_closedBall,
            lintegral_tsum (fun n => (hf_meas.indicator (hB_meas n)).aemeasurable)]
          simp_rw [lintegral_indicator (hB_meas _)]
          rfl
  have hB0_lt : ∫⁻ z in B0, f z < ⊤ := by
    have hle : ∫⁻ z in B0, f z ≤ volume B0 := by
      calc ∫⁻ z in B0, f z ≤ ∫⁻ _ in B0, (1 : ℝ≥0∞) := by
            refine setLIntegral_mono' measurableSet_closedBall fun z _ => ?_
            rw [← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            have h1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ p :=
              one_le_pow₀ (by linarith [norm_nonneg z])
            exact inv_le_one_of_one_le₀ h1
        _ = volume B0 := by simp [setLIntegral_const]
    exact lt_of_le_of_lt hle measure_closedBall_lt_top
  have hterm : ∀ n : ℕ, ∫⁻ z in B n, f z ≤
      (ENNReal.ofReal 8 * volume (Metric.ball (0 : E3) 1)) * (ENNReal.ofReal (1 / 2)) ^ n := by
    intro n
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hsub : B n ⊆ Metric.closedBall (0 : E3) ((2 : ℝ) ^ (n + 1)) := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2
    have hbound : ∀ z ∈ B n, f z ≤ ENNReal.ofReal (((16 : ℝ) ^ n)⁻¹) := by
      intro z hz
      apply ENNReal.ofReal_le_ofReal
      have h1 : (2 : ℝ) ^ n ≤ 1 + ‖z‖ := by linarith [hz.1]
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hpow1 : ((2 : ℝ) ^ n) ^ 4 ≤ ((2 : ℝ) ^ n) ^ p := pow_le_pow_right₀ h2ge1 hp
      have hpow2 : ((2 : ℝ) ^ n) ^ p ≤ (1 + ‖z‖) ^ p := pow_le_pow_left₀ (by positivity) h1 p
      have h16 : (16 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 4 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h16]
      exact inv_anti₀ (by positivity) (hpow1.trans hpow2)
    have hvol : volume (B n) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ 3) * volume (Metric.ball (0 : E3) 1) := by
      calc volume (B n) ≤ volume (Metric.closedBall (0 : E3) ((2 : ℝ) ^ (n + 1))) :=
            measure_mono hsub
        _ = ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ Module.finrank ℝ E3) *
              volume (Metric.ball (0 : E3) 1) :=
            Measure.addHaar_closedBall volume (0 : E3) (pow_nonneg (by norm_num) (n + 1))
        _ = ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ 3) * volume (Metric.ball (0 : E3) 1) := by
            rw [finrank_euclideanSpace_fin]
    have halg : ENNReal.ofReal (((16 : ℝ) ^ n)⁻¹) * ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ 3) =
        ENNReal.ofReal 8 * (ENNReal.ofReal (1 / 2)) ^ n := by
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h16 : (16 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
      rw [pow_succ (2 : ℝ) n, mul_pow, one_div, inv_pow, h16]
      field_simp [h2pos.ne'] <;> ring
    calc ∫⁻ z in B n, f z
        ≤ ∫⁻ _ in B n, ENNReal.ofReal (((16 : ℝ) ^ n)⁻¹) := setLIntegral_mono' (hB_meas n) hbound
      _ = ENNReal.ofReal (((16 : ℝ) ^ n)⁻¹) * volume (B n) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (((16 : ℝ) ^ n)⁻¹) *
            (ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ 3) * volume (Metric.ball (0 : E3) 1)) := by
          gcongr
      _ = (ENNReal.ofReal (((16 : ℝ) ^ n)⁻¹) * ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ 3)) *
            volume (Metric.ball (0 : E3) 1) := by rw [mul_assoc]
      _ = (ENNReal.ofReal 8 * volume (Metric.ball (0 : E3) 1)) *
            (ENNReal.ofReal (1 / 2)) ^ n := by rw [halg]; ring
  have hsum : ∑' n, ∫⁻ z in B n, f z < ⊤ := by
    calc ∑' n, ∫⁻ z in B n, f z
        ≤ ∑' n, (ENNReal.ofReal 8 * volume (Metric.ball (0 : E3) 1)) *
            (ENNReal.ofReal (1 / 2)) ^ n :=
          ENNReal.tsum_le_tsum hterm
      _ = (ENNReal.ofReal 8 * volume (Metric.ball (0 : E3) 1)) *
            ∑' n, (ENNReal.ofReal (1 / 2)) ^ n :=
          ENNReal.tsum_mul_left
      _ = (ENNReal.ofReal 8 * volume (Metric.ball (0 : E3) 1)) *
            (1 - ENNReal.ofReal (1 / 2))⁻¹ := by
          rw [ENNReal.tsum_geometric]
      _ < ⊤ := by
          apply ENNReal.mul_lt_top
          · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
          · rw [ENNReal.inv_lt_top]
            have hlt : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
              rw [← ENNReal.ofReal_one]
              exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
            exact tsub_pos_iff_lt.mpr hlt
  exact lt_of_le_of_lt hle1 (ENNReal.add_lt_top.mpr ⟨hB0_lt, hsum⟩)

private lemma integrable_one_add_norm_inv_pow (p : ℕ) (hp : 4 ≤ p) :
    Integrable (fun zz : E3 => ((1 + ‖zz‖) ^ p)⁻¹) volume := by
  refine ⟨(((continuous_const.add continuous_norm).pow p).measurable.inv).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt ?_ (lintegral_one_add_norm_inv_pow_lt_top p hp)
  refine lintegral_mono fun z => ?_
  exact enorm_le_ofReal (le_of_eq (Real.norm_of_nonneg (by positivity)))

private lemma memLp_of_decay {E : Type*} [NormedAddCommGroup E] {g : E3 → E} {p : ℕ}
    (hp : 2 ≤ p) (hg : AEStronglyMeasurable g volume)
    (hdecay : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C / (1 + ‖x‖) ^ 2) :
    MemLp g (p : ℝ≥0∞) volume := by
  obtain ⟨C, hC⟩ := hdecay
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  have hmeas_rhs : Measurable (fun x : E3 => ENNReal.ofReal (((1 + ‖x‖) ^ (2 * p))⁻¹)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (((continuous_const.add continuous_norm).pow (2 * p)).measurable.inv)
  have hle : ∫⁻ x : E3, ‖g x‖ₑ ^ (p : ℝ) ≤
      ENNReal.ofReal (M ^ p) * ∫⁻ x : E3, ENNReal.ofReal (((1 + ‖x‖) ^ (2 * p))⁻¹) := by
    rw [← lintegral_const_mul _ hmeas_rhs]
    refine lintegral_mono fun x => ?_
    have hx : ‖g x‖ ≤ M / (1 + ‖x‖) ^ 2 :=
      (hC x).trans (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
    rw [ENNReal.rpow_natCast]
    calc ‖g x‖ₑ ^ p
        ≤ (ENNReal.ofReal (M / (1 + ‖x‖) ^ 2)) ^ p := by
          gcongr
          exact enorm_le_ofReal hx
      _ = ENNReal.ofReal ((M / (1 + ‖x‖) ^ 2) ^ p) :=
          (ENNReal.ofReal_pow (by positivity) p).symm
      _ = ENNReal.ofReal (M ^ p * ((1 + ‖x‖) ^ (2 * p))⁻¹) := by
          congr 1
          rw [div_pow, div_eq_mul_inv, ← pow_mul]
      _ = ENNReal.ofReal (M ^ p) * ENNReal.ofReal (((1 + ‖x‖) ^ (2 * p))⁻¹) :=
          ENNReal.ofReal_mul (pow_nonneg hM0 p)
  have hpow_eq : eLpNorm g (p : ℝ≥0∞) volume ^ p = ∫⁻ x : E3, ‖g x‖ₑ ^ (p : ℝ) := by
    rw [← ENNReal.rpow_natCast]
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := (p : NNReal))
      (show (p : NNReal) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)) hg
    simpa only [ENNReal.coe_natCast, NNReal.coe_natCast] using h1
  have hpow_lt : eLpNorm g (p : ℝ≥0∞) volume ^ p < ⊤ := by
    rw [hpow_eq]
    exact lt_of_le_of_lt hle
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_one_add_norm_inv_pow_lt_top (2 * p) (by omega)))
  have he_lt : eLpNorm g (p : ℝ≥0∞) volume < ⊤ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    have htop : (⊤ : ℝ≥0∞) ^ p = ⊤ := by
      have haux : ∀ k : ℕ, (⊤ : ℝ≥0∞) ^ (k + 1) = ⊤ := by
        intro k
        induction k with
        | zero => simp
        | succ m ih => rw [pow_succ, ih]; simp
      have hk : p = (p - 1) + 1 := by omega
      rw [hk]
      exact haux (p - 1)
    rw [h, htop] at hpow_lt
    exact lt_irrefl ⊤ hpow_lt
  change inhmgELpNorm g (p : ℝ≥0∞) volume < ⊤
  rw [inhmgELpNorm_eq_eLpNorm (Nat.one_le_cast.mpr (by omega : 1 ≤ p))]
  exact he_lt

/-! ### Theorem 1: local integrability of the kernel -/

/-- The vector kernel `z / |z|³` is locally integrable, bounded by `|z|⁻²`. -/
theorem locallyIntegrable_kernel :
    LocallyIntegrable (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ • zz) volume := by
  rw [MeasureTheory.locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E3)
  let R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub : K ⊆ Metric.closedBall (0 : E3) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  have hint : IntegrableOn (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ • zz) (Metric.closedBall 0 R') volume := by
    refine (integrableOn_inv_norm_sq_closedBall R' hR').mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (((continuous_norm.pow 3).measurable.inv).smul measurable_id).aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hz : ‖z‖ = 0
      · simp [hz]
      · have heq : (‖z‖ ^ 3)⁻¹ * ‖z‖ = (‖z‖ ^ 2)⁻¹ := by field_simp [hz]
        exact heq.le
  exact hint.mono_set hsub

/-! ### Polar coordinates and Theorem 2 -/

private lemma sphereMeasure_real_univ : sphereMeasure.real (univ : Set S2) = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
    measureReal_def, EuclideanSpace.volume_ball]
  have hg1 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 2) * Real.Gamma ((3 : ℝ) / 2) :=
    Real.Gamma_add_one (by norm_num)
  have hg2 : Real.Gamma ((3 : ℝ) / 2) = (1 / 2) * Real.Gamma (1 / 2) := by
    have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    rw [h32, Real.Gamma_add_one (by norm_num)]
  have hgpos : 0 < Real.Gamma ((3 : ℝ) / 2 + 1) := by
    rw [hg1, hg2, Real.Gamma_one_half_eq]
    positivity
  simp only [Fintype.card_fin, Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul, mul_one,
    ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg Real.pi),
    ENNReal.toReal_ofReal hgpos.le]
  rw [hg1, hg2, Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hcube : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
    rw [pow_succ, hsq]
  rw [hcube]
  field_simp [hsp]
  ring

private lemma integral_eq_sphere_Ioi {g : E3 → ℝ} (hg : Integrable g volume) :
    ∫ z, g z = ∫ ww : S2, (∫ r in Ioi (0 : ℝ), r ^ 2 * g (r • (ww : E3))) ∂sphereMeasure := by
  let s0 : Set E3 := ({0} : Set E3)ᶜ
  have hs0_meas : MeasurableSet s0 := (measurableSet_singleton (0 : E3)).compl
  have hs0_ae : s0 =ᵐ[volume] univ := ae_eq_univ.mpr (by simp [s0])
  have hmap0 : Measure.map (Subtype.val : s0 → E3) (volume.comap Subtype.val) =
      (volume : Measure E3).restrict s0 := by
    apply map_comap_subtype_coe
    exact hs0_meas
  have hemb0 : MeasurableEmbedding (Subtype.val : s0 → E3) :=
    MeasurableEmbedding.subtype_coe hs0_meas
  have h1 : ∫ z : E3, g z = ∫ z : s0, g z.1 ∂(volume.comap Subtype.val) := by
    rw [← setIntegral_univ, ← Measure.restrict_congr_set hs0_ae, ← hmap0, hemb0.integral_map]
  have hg_s0 : Integrable (fun z : s0 => g z.1) (volume.comap Subtype.val) := by
    change Integrable (g ∘ Subtype.val) (volume.comap Subtype.val)
    rw [← hemb0.integrable_map_iff, hmap0]
    exact hg.integrableOn
  let e := homeomorphUnitSphereProd E3
  have hmp : MeasurePreserving e (volume.comap Subtype.val)
      (sphereMeasure.prod (Measure.volumeIoiPow 2)) := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E3)
  let F : S2 × Ioi (0 : ℝ) → ℝ := fun p => g (p.2.1 • (p.1 : E3))
  have hFe : F ∘ e = fun z : s0 => g z.1 := by
    funext z
    have hz : (e z).2.1 • ((e z).1 : E3) = z.1 := by
      have hz0 : ‖(z : E3)‖ ≠ 0 := norm_ne_zero_iff.mpr fun h => by
        have hmem : (z : E3) ∈ ({0} : Set E3) := Set.mem_singleton_iff.mpr h
        exact z.2 hmem
      simp [e]
      rw [smul_smul, mul_inv_cancel₀ hz0, one_smul]
    simp only [Function.comp_apply, F, hz]
  have hFe' : ∀ z : s0, F (e z) = g z.1 := congrFun hFe
  have hF_int : Integrable F (sphereMeasure.prod (Measure.volumeIoiPow 2)) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding, hFe]
    exact hg_s0
  have h2 : ∫ z : s0, g z.1 ∂(volume.comap Subtype.val) =
      ∫ p, F p ∂(sphereMeasure.prod (Measure.volumeIoiPow 2)) := by
    rw [← hmp.integral_comp e.measurableEmbedding F]
    simp_rw [hFe']
    rfl
  rw [h1, h2, integral_prod F hF_int]
  congr 1; funext ww
  have hw_meas : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_subtypeVal.pow 2).measurable
  have hw_lt : ∀ᵐ r ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)),
      ENNReal.ofReal (r.1 ^ 2) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt]
  have hmapI : Measure.map (Subtype.val : Ioi (0 : ℝ) → ℝ) (volume.comap Subtype.val) =
      (volume : Measure ℝ).restrict (Ioi (0 : ℝ)) := by
    apply map_comap_subtype_coe
    exact measurableSet_Ioi
  have hembI : MeasurableEmbedding (Subtype.val : Ioi (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  rw [← hmapI, hembI.integral_map]
  congr 1; funext r
  simp only [F, smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg r.1)]

/-- A compactly supported `C¹` function is recovered from its gradient:
`∫ ⟪∇f(x - z), z⟫ / |z|³ dz = 4π f(x)`. -/
theorem integral_gradient_kernel {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff) (hc : HasCompactSupport ff)
    (xx : E3) : ∫ zz, (‖zz‖ ^ 3)⁻¹ * ⟪∇ ff (xx - zz), zz⟫ = 4 * Real.pi * ff xx := by
  have hgrad_cont : Continuous (∇ ff) := continuous_gradient hf
  have hgrad_cs : HasCompactSupport (∇ ff) := hasCompactSupport_gradient hc
  obtain ⟨R, hR1, hR⟩ := exists_radius_of_hasCompactSupport hc
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_hasCompactSupport hgrad_cont hgrad_cs
  have hg_int : Integrable (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ * ⟪∇ ff (xx - zz), zz⟫) volume := by
    let Rbig := ‖xx‖ + R + 2
    have hRbig : 0 < Rbig := by linarith [norm_nonneg xx]
    have hdom_int : Integrable
        ((Metric.closedBall (0 : E3) Rbig).indicator (fun z => M * (‖z‖ ^ 2)⁻¹)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).2
        ((integrableOn_inv_norm_sq_closedBall Rbig hRbig).const_mul M)
    refine hdom_int.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (((continuous_norm.pow 3).measurable.inv).mul
        ((hgrad_cont.comp (continuous_const.sub continuous_id)).inner continuous_id).measurable).aestronglyMeasurable
    · by_cases hz : z ∈ Metric.closedBall (0 : E3) Rbig
      · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        have hcs : |⟪∇ ff (xx - z), z⟫| ≤ M * ‖z‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hM (xx - z)) (norm_nonneg z))
        have h1 : (‖z‖ ^ 3)⁻¹ * |⟪∇ ff (xx - z), z⟫| ≤ (‖z‖ ^ 3)⁻¹ * (M * ‖z‖) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        refine h1.trans ?_
        by_cases hz0 : ‖z‖ = 0
        · simp [hz0]
        · have heq : (‖z‖ ^ 3)⁻¹ * (M * ‖z‖) = M * (‖z‖ ^ 2)⁻¹ := by field_simp [hz0]
          exact heq.le
      · rw [Set.indicator_of_notMem hz]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
        have hnxz : R + 1 ≤ ‖xx - z‖ := by
          have htri := norm_sub_norm_le z xx
          rw [norm_sub_rev] at htri
          linarith
        have hf0 : fderiv ℝ ff (xx - z) = 0 := fderiv_eq_zero_of_radius hR hnxz
        simp [gradient, hf0]
  rw [integral_eq_sphere_Ioi hg_int]
  have hinner : ∀ ww : S2,
      (∫ r in Ioi (0 : ℝ), r ^ 2 * ((‖r • (ww : E3)‖ ^ 3)⁻¹ *
        ⟪∇ ff (xx - r • (ww : E3)), r • (ww : E3)⟫)) = ff xx := by
    intro ww
    have hww_norm : ‖(ww : E3)‖ = 1 := norm_eq_of_mem_sphere ww
    have hsimp : Set.EqOn
        (fun r : ℝ => r ^ 2 * ((‖r • (ww : E3)‖ ^ 3)⁻¹ * ⟪∇ ff (xx - r • (ww : E3)), r • (ww : E3)⟫))
        (fun r : ℝ => ⟪∇ ff (xx - r • (ww : E3)), (ww : E3)⟫) (Ioi (0 : ℝ)) := by
      intro r hr
      rw [Set.mem_Ioi] at hr
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg hr.le, hww_norm, mul_one, real_inner_smul_right]
      field_simp [hr.ne'] <;> ring
    rw [setIntegral_congr_fun measurableSet_Ioi hsimp]
    let R0 := ‖xx‖ + R + 2
    have hR0 : 0 ≤ R0 := by linarith [norm_nonneg xx]
    have hind : (Ioi (0 : ℝ)).indicator (fun r : ℝ => ⟪∇ ff (xx - r • (ww : E3)), (ww : E3)⟫) =
        (Ioc (0 : ℝ) R0).indicator (fun r : ℝ => ⟪∇ ff (xx - r • (ww : E3)), (ww : E3)⟫) := by
      ext r
      by_cases h1 : 0 < r
      · have h1m : r ∈ Ioi (0 : ℝ) := h1
        by_cases h2 : r ≤ R0
        · have h12m : r ∈ Ioc (0 : ℝ) R0 := ⟨h1, h2⟩
          rw [Set.indicator_of_mem h1m, Set.indicator_of_mem h12m]
        · push_neg at h2
          have h12n : r ∉ Ioc (0 : ℝ) R0 := fun hm => not_le.mpr h2 hm.2
          rw [Set.indicator_of_mem h1m, Set.indicator_of_notMem h12n]
          have hnx : R + 1 ≤ ‖xx - r • (ww : E3)‖ := by
            have htri := norm_sub_norm_le (r • (ww : E3)) xx
            rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg h1.le, hww_norm, mul_one] at htri
            linarith
          have hf0 : fderiv ℝ ff (xx - r • (ww : E3)) = 0 := fderiv_eq_zero_of_radius hR hnx
          simp [gradient, hf0]
      · have h1n : r ∉ Ioi (0 : ℝ) := h1
        have h12n : r ∉ Ioc (0 : ℝ) R0 := fun hm => h1 hm.1
        rw [Set.indicator_of_notMem h1n, Set.indicator_of_notMem h12n]
    rw [← integral_indicator measurableSet_Ioi, hind, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hR0]
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R0,
        HasDerivAt (fun t : ℝ => -ff (xx - t • (ww : E3)))
          ⟪∇ ff (xx - r • (ww : E3)), (ww : E3)⟫ r := by
      intro r _
      have hline : HasDerivAt (fun t : ℝ => xx - t • (ww : E3)) (-(ww : E3)) r := by
        simpa using ((hasDerivAt_id r).smul_const (ww : E3)).const_sub xx
      have hcomp : HasDerivAt (fun t : ℝ => ff (xx - t • (ww : E3)))
          (fderiv ℝ ff (xx - r • (ww : E3)) (-(ww : E3))) r :=
        ((hf.differentiable one_ne_zero (xx - r • (ww : E3))).hasFDerivAt).comp_hasDerivAt r hline
      have hneg := hcomp.neg
      convert hneg using 1
      rw [map_neg, neg_neg, inner_gradient_eq_fderiv]
    have hcont : Continuous (fun r : ℝ => ⟪∇ ff (xx - r • (ww : E3)), (ww : E3)⟫) :=
      (hgrad_cont.comp (continuous_const.sub (continuous_id.smul continuous_const))).inner
        continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 R0)]
    have hffR0 : ff (xx - R0 • (ww : E3)) = 0 := by
      apply hR
      have htri := norm_sub_norm_le (R0 • (ww : E3)) xx
      rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hR0, hww_norm, mul_one] at htri
      linarith
    simp [hffR0]
  simp_rw [hinner]
  rw [integral_const, smul_eq_mul, sphereMeasure_real_univ]

/-! ### Rotations about coordinate axes and Theorem 3 -/

private def rotAxisFun (ii : Fin 3) (tt : ℝ) (zz : E3) : E3 :=
  match ii with
  | ⟨0, _⟩ => !₂[zz 0, Real.cos tt * zz 1 - Real.sin tt * zz 2, Real.sin tt * zz 1 + Real.cos tt * zz 2]
  | ⟨1, _⟩ => !₂[Real.cos tt * zz 0 + Real.sin tt * zz 2, zz 1, -Real.sin tt * zz 0 + Real.cos tt * zz 2]
  | ⟨2, _⟩ => !₂[Real.cos tt * zz 0 - Real.sin tt * zz 1, Real.sin tt * zz 0 + Real.cos tt * zz 1, zz 2]

private lemma norm_rotAxisFun (ii : Fin 3) (tt : ℝ) (zz : E3) :
    ‖rotAxisFun ii tt zz‖ = ‖zz‖ := by
  have hsq : ‖rotAxisFun ii tt zz‖ ^ 2 = ‖zz‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
    rcases hii with rfl | rfl | rfl
    · simp only [rotAxisFun, vec3_zero, vec3_one, vec3_two]
      linear_combination (zz 1 ^ 2 + zz 2 ^ 2) * Real.sin_sq_add_cos_sq tt
    · simp only [rotAxisFun, vec3_zero, vec3_one, vec3_two]
      linear_combination (zz 0 ^ 2 + zz 2 ^ 2) * Real.sin_sq_add_cos_sq tt
    · simp only [rotAxisFun, vec3_zero, vec3_one, vec3_two]
      linear_combination (zz 0 ^ 2 + zz 1 ^ 2) * Real.sin_sq_add_cos_sq tt
  nlinarith [norm_nonneg (rotAxisFun ii tt zz), norm_nonneg zz]

private lemma rotAxisFun_zero (ii : Fin 3) (zz : E3) : rotAxisFun ii 0 zz = zz := by
  have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
  rcases hii with rfl | rfl | rfl <;>
    (apply ext_E3 <;> simp [rotAxisFun, vec3_zero, vec3_one, vec3_two])

private lemma rotAxisFun_two_pi (ii : Fin 3) (zz : E3) :
    rotAxisFun ii (2 * Real.pi) zz = zz := by
  have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
  rcases hii with rfl | rfl | rfl <;>
    (apply ext_E3 <;> simp [rotAxisFun, vec3_zero, vec3_one, vec3_two,
      Real.cos_two_pi, Real.sin_two_pi])

private def rotAxisEquiv (ii : Fin 3) (tt : ℝ) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := rotAxisFun ii tt
  invFun := rotAxisFun ii (-tt)
  map_add' x y := by
    have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
    rcases hii with rfl | rfl | rfl <;>
      (apply ext_E3 <;> simp [rotAxisFun, vec3_zero, vec3_one, vec3_two] <;> ring)
  map_smul' c x := by
    have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
    rcases hii with rfl | rfl | rfl <;>
      (apply ext_E3 <;> simp [rotAxisFun, vec3_zero, vec3_one, vec3_two] <;> ring)
  left_inv x := by
    have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
    rcases hii with rfl | rfl | rfl
    · apply ext_E3
      · simp [rotAxisFun, vec3_zero]
      · simp [rotAxisFun, vec3_zero, vec3_one, vec3_two, Real.cos_neg, Real.sin_neg]
        linear_combination x 1 * Real.sin_sq_add_cos_sq tt
      · simp [rotAxisFun, vec3_zero, vec3_one, vec3_two, Real.cos_neg, Real.sin_neg]
        linear_combination x 2 * Real.sin_sq_add_cos_sq tt
    · apply ext_E3
      · simp [rotAxisFun, vec3_zero, vec3_one, vec3_two, Real.cos_neg, Real.sin_neg]
        linear_combination x 0 * Real.sin_sq_add_cos_sq tt
      · simp [rotAxisFun, vec3_one]
      · simp [rotAxisFun, vec3_zero, vec3_one, vec3_two, Real.cos_neg, Real.sin_neg]
        linear_combination x 2 * Real.sin_sq_add_cos_sq tt
    · apply ext_E3
      · simp [rotAxisFun, vec3_zero, vec3_one, vec3_two, Real.cos_neg, Real.sin_neg]
        linear_combination x 0 * Real.sin_sq_add_cos_sq tt
      · simp [rotAxisFun, vec3_zero, vec3_one, vec3_two, Real.cos_neg, Real.sin_neg]
        linear_combination x 1 * Real.sin_sq_add_cos_sq tt
      · simp [rotAxisFun, vec3_two]
  right_inv x := by
    have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
    rcases hii with rfl | rfl | rfl
    · apply ext_E3
      · simp [rotAxisFun, vec3_zero]
      · simp [rotAxisFun, vec3_zero, vec3_one, vec3_two, Real.cos_neg, Real.sin_neg]
        linear_combination x 1 * Real.sin_sq_add_cos_sq tt
      · simp [rotAxisFun, vec3_zero, vec3_one, vec3_two, Real.cos_neg, Real.sin_neg]
        linear_combination x 2 * Real.sin_sq_add_cos_sq tt
    · apply ext_E3
      · simp [rotAxisFun, vec3_zero, vec3_one, vec3_two, Real.cos_neg, Real.sin_neg]
        linear_combination x 0 * Real.sin_sq_add_cos_sq tt
      · simp [rotAxisFun, vec3_one]
      · simp [rotAxisFun, vec3_zero, vec3_one, vec3_two, Real.cos_neg, Real.sin_neg]
        linear_combination x 2 * Real.sin_sq_add_cos_sq tt
    · apply ext_E3
      · simp [rotAxisFun, vec3_zero, vec3_one, vec3_two, Real.cos_neg, Real.sin_neg]
        linear_combination x 0 * Real.sin_sq_add_cos_sq tt
      · simp [rotAxisFun, vec3_zero, vec3_one, vec3_two, Real.cos_neg, Real.sin_neg]
        linear_combination x 1 * Real.sin_sq_add_cos_sq tt
      · simp [rotAxisFun, vec3_two]
  norm_map' x := norm_rotAxisFun ii tt x

private lemma measurePreserving_rotAxis (ii : Fin 3) (tt : ℝ) :
    MeasurePreserving (rotAxisEquiv ii tt) volume volume :=
  (rotAxisEquiv ii tt).measurePreserving

private lemma continuous_rotAxisFun (ii : Fin 3) :
    Continuous (fun p : ℝ × E3 => rotAxisFun ii p.1 p.2) := by
  have hc0 : Continuous (fun p : ℝ × E3 => p.2 0) := (continuous_coord 0).comp continuous_snd
  have hc1 : Continuous (fun p : ℝ × E3 => p.2 1) := (continuous_coord 1).comp continuous_snd
  have hc2 : Continuous (fun p : ℝ × E3 => p.2 2) := (continuous_coord 2).comp continuous_snd
  have hcos : Continuous (fun p : ℝ × E3 => Real.cos p.1) := Real.continuous_cos.comp continuous_fst
  have hsin : Continuous (fun p : ℝ × E3 => Real.sin p.1) := Real.continuous_sin.comp continuous_fst
  have hfun : (fun p : ℝ × E3 => rotAxisFun ii p.1 p.2) = fun p =>
      (rotAxisFun ii p.1 p.2 0) • basisVec 0 + (rotAxisFun ii p.1 p.2 1) • basisVec 1 +
        (rotAxisFun ii p.1 p.2 2) • basisVec 2 := by
    funext p; exact eq_sum_basisVec _
  rw [hfun]
  have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
  rcases hii with rfl | rfl | rfl
  · simp only [rotAxisFun, vec3_zero, vec3_one, vec3_two]
    exact ((hc0.smul continuous_const).add
      (((hcos.mul hc1).sub (hsin.mul hc2)).smul continuous_const)).add
      (((hsin.mul hc1).add (hcos.mul hc2)).smul continuous_const)
  · simp only [rotAxisFun, vec3_zero, vec3_one, vec3_two]
    exact ((((hcos.mul hc0).add (hsin.mul hc2)).smul continuous_const).add
      (hc1.smul continuous_const)).add
      ((((hsin.neg).mul hc0).add (hcos.mul hc2)).smul continuous_const)
  · simp only [rotAxisFun, vec3_zero, vec3_one, vec3_two]
    exact ((((hcos.mul hc0).sub (hsin.mul hc1)).smul continuous_const).add
      (((hsin.mul hc0).add (hcos.mul hc1)).smul continuous_const)).add
      (hc2.smul continuous_const)

private lemma hasDerivAt_rotAxisFun (ii : Fin 3) (zz : E3) (tt : ℝ) :
    HasDerivAt (fun t => rotAxisFun ii t zz) (cross (basisVec ii) (rotAxisFun ii tt zz)) tt := by
  have hfun : (fun t => rotAxisFun ii t zz) = fun t =>
      (rotAxisFun ii t zz 0) • basisVec 0 + (rotAxisFun ii t zz 1) • basisVec 1 +
        (rotAxisFun ii t zz 2) • basisVec 2 := by
    funext t; exact eq_sum_basisVec _
  rw [hfun]
  have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
  rcases hii with rfl | rfl | rfl
  · simp only [rotAxisFun, vec3_zero, vec3_one, vec3_two]
    have hd0 : HasDerivAt (fun _ : ℝ => zz 0 • basisVec 0) 0 tt := hasDerivAt_const tt _
    have hd1 : HasDerivAt
        (fun t : ℝ => (Real.cos t * zz 1 - Real.sin t * zz 2) • basisVec 1)
        ((-Real.sin tt * zz 1 - Real.cos tt * zz 2) • basisVec 1) tt :=
      (((Real.hasDerivAt_cos tt).mul_const (zz 1)).fun_sub
        ((Real.hasDerivAt_sin tt).mul_const (zz 2))).smul_const (basisVec 1)
    have hd2 : HasDerivAt
        (fun t : ℝ => (Real.sin t * zz 1 + Real.cos t * zz 2) • basisVec 2)
        ((Real.cos tt * zz 1 + -Real.sin tt * zz 2) • basisVec 2) tt :=
      (((Real.hasDerivAt_sin tt).mul_const (zz 1)).fun_add
        ((Real.hasDerivAt_cos tt).mul_const (zz 2))).smul_const (basisVec 2)
    convert (hd0.fun_add hd1).fun_add hd2 using 1
    apply ext_E3 <;>
      simp [cross_apply_zero, cross_apply_one, cross_apply_two, basisVec_apply,
        vec3_zero, vec3_one, vec3_two] <;> ring
  · simp only [rotAxisFun, vec3_zero, vec3_one, vec3_two]
    have hd0 : HasDerivAt
        (fun t : ℝ => (Real.cos t * zz 0 + Real.sin t * zz 2) • basisVec 0)
        ((-Real.sin tt * zz 0 + Real.cos tt * zz 2) • basisVec 0) tt :=
      (((Real.hasDerivAt_cos tt).mul_const (zz 0)).fun_add
        ((Real.hasDerivAt_sin tt).mul_const (zz 2))).smul_const (basisVec 0)
    have hd1 : HasDerivAt (fun _ : ℝ => zz 1 • basisVec 1) 0 tt := hasDerivAt_const tt _
    have hd2 : HasDerivAt
        (fun t : ℝ => (-Real.sin t * zz 0 + Real.cos t * zz 2) • basisVec 2)
        ((-Real.cos tt * zz 0 + -Real.sin tt * zz 2) • basisVec 2) tt :=
      ((((Real.hasDerivAt_sin tt).neg).mul_const (zz 0)).fun_add
        ((Real.hasDerivAt_cos tt).mul_const (zz 2))).smul_const (basisVec 2)
    convert (hd0.fun_add hd1).fun_add hd2 using 1
    apply ext_E3 <;>
      simp [cross_apply_zero, cross_apply_one, cross_apply_two, basisVec_apply,
        vec3_zero, vec3_one, vec3_two] <;> ring
  · simp only [rotAxisFun, vec3_zero, vec3_one, vec3_two]
    have hd0 : HasDerivAt
        (fun t : ℝ => (Real.cos t * zz 0 - Real.sin t * zz 1) • basisVec 0)
        ((-Real.sin tt * zz 0 - Real.cos tt * zz 1) • basisVec 0) tt :=
      (((Real.hasDerivAt_cos tt).mul_const (zz 0)).fun_sub
        ((Real.hasDerivAt_sin tt).mul_const (zz 1))).smul_const (basisVec 0)
    have hd1 : HasDerivAt
        (fun t : ℝ => (Real.sin t * zz 0 + Real.cos t * zz 1) • basisVec 1)
        ((Real.cos tt * zz 0 + -Real.sin tt * zz 1) • basisVec 1) tt :=
      (((Real.hasDerivAt_sin tt).mul_const (zz 0)).fun_add
        ((Real.hasDerivAt_cos tt).mul_const (zz 1))).smul_const (basisVec 1)
    have hd2 : HasDerivAt (fun _ : ℝ => zz 2 • basisVec 2) 0 tt := hasDerivAt_const tt _
    convert (hd0.fun_add hd1).fun_add hd2 using 1
    apply ext_E3 <;>
      simp [cross_apply_zero, cross_apply_one, cross_apply_two, basisVec_apply,
        vec3_zero, vec3_one, vec3_two] <;> ring

/-- The rotational derivatives integrate to zero: `∫ ∇f(x - z) × z / |z|³ dz = 0`. -/
theorem integral_cross_gradient_kernel {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff)
    (hc : HasCompactSupport ff) (xx : E3) :
    ∫ zz, (‖zz‖ ^ 3)⁻¹ • cross (∇ ff (xx - zz)) zz = 0 := by
  have hgrad_cont : Continuous (∇ ff) := continuous_gradient hf
  have hgrad_cs : HasCompactSupport (∇ ff) := hasCompactSupport_gradient hc
  obtain ⟨R, hR1, hR⟩ := exists_radius_of_hasCompactSupport hc
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_hasCompactSupport hgrad_cont hgrad_cs
  let Rbig := ‖xx‖ + R + 2
  have hRbig : 0 < Rbig := by linarith [norm_nonneg xx]
  have hdom_int : Integrable
      ((Metric.closedBall (0 : E3) Rbig).indicator (fun z => M * (‖z‖ ^ 2)⁻¹)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      ((integrableOn_inv_norm_sq_closedBall Rbig hRbig).const_mul M)
  have hvec_int : Integrable (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ • cross (∇ ff (xx - zz)) zz) volume := by
    refine hdom_int.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (((continuous_norm.pow 3).measurable.inv).smul
        (((crossCLM.continuous.comp (hgrad_cont.comp (continuous_const.sub continuous_id))).clm_apply
          continuous_id).measurable)).aestronglyMeasurable
    · by_cases hz : z ∈ Metric.closedBall (0 : E3) Rbig
      · rw [Set.indicator_of_mem hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 : (‖z‖ ^ 3)⁻¹ * ‖cross (∇ ff (xx - z)) z‖ ≤ (‖z‖ ^ 3)⁻¹ * (M * ‖z‖) :=
          mul_le_mul_of_nonneg_left
            ((norm_cross_le _ _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg z)))
            (by positivity)
        refine h1.trans ?_
        by_cases hz0 : ‖z‖ = 0
        · simp [hz0]
        · have heq : (‖z‖ ^ 3)⁻¹ * (M * ‖z‖) = M * (‖z‖ ^ 2)⁻¹ := by field_simp [hz0]
          exact heq.le
      · rw [Set.indicator_of_notMem hz]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
        have hnxz : R + 1 ≤ ‖xx - z‖ := by
          have htri := norm_sub_norm_le z xx
          rw [norm_sub_rev] at htri
          linarith
        have hf0 : fderiv ℝ ff (xx - z) = 0 := fderiv_eq_zero_of_radius hR hnxz
        simp [gradient, hf0, cross]
  ext ii
  rw [PiLp.zero_apply, ← inner_basisVec_left ii]
  change (innerSL ℝ (basisVec ii)) (∫ zz, (‖zz‖ ^ 3)⁻¹ • cross (∇ ff (xx - zz)) zz) = 0
  rw [← (innerSL ℝ (basisVec ii)).integral_comp_comm hvec_int]
  let H : ℝ → E3 → ℝ := fun tt zz =>
    (‖zz‖ ^ 3)⁻¹ * (-⟪∇ ff (xx - rotAxisFun ii tt zz), cross (basisVec ii) (rotAxisFun ii tt zz)⟫)
  let I : ℝ := ∫ zz, H 0 zz
  have hgoal_eq : (∫ zz, (innerSL ℝ (basisVec ii)) ((‖zz‖ ^ 3)⁻¹ • cross (∇ ff (xx - zz)) zz)) = I := by
    congr 1; ext z
    simp only [H, innerSL_apply_apply, real_inner_smul_right, rotAxisFun_zero, inner_basisVec_cross]
  rw [hgoal_eq]
  have hconst_t : ∀ tt : ℝ, ∫ zz, H tt zz = I := by
    intro tt
    have hmp := measurePreserving_rotAxis ii tt
    have heq : (fun zz => H tt zz) = (fun w => H 0 w) ∘ rotAxisEquiv ii tt := by
      ext z
      simp only [H, Function.comp_apply, rotAxisFun_zero]
      change (‖z‖ ^ 3)⁻¹ * _ = (‖rotAxisEquiv ii tt z‖ ^ 3)⁻¹ * _
      rw [(rotAxisEquiv ii tt).norm_map]
      rfl
    rw [heq]
    exact hmp.integral_comp (rotAxisEquiv ii tt).toHomeomorph.measurableEmbedding (fun w => H 0 w)
  let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  haveI : IsFiniteMeasure μI := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hprod_int : Integrable (Function.uncurry H) (μI.prod volume) := by
    let gdom : E3 → ℝ := (Metric.closedBall (0 : E3) Rbig).indicator (fun z => M * (‖z‖ ^ 2)⁻¹)
    have hgdom_meas : Measurable gdom :=
      (measurable_const.mul ((continuous_norm.pow 2).measurable.inv)).indicator
        measurableSet_closedBall
    have hlin_gdom : ∫⁻ z : E3, ENNReal.ofReal (gdom z) < ⊤ := by
      calc ∫⁻ z : E3, ENNReal.ofReal (gdom z)
          = ∫⁻ z in Metric.closedBall (0 : E3) Rbig, ENNReal.ofReal (M * (‖z‖ ^ 2)⁻¹) := by
            rw [← lintegral_indicator measurableSet_closedBall]
            congr 1; funext z
            by_cases hz : z ∈ Metric.closedBall (0 : E3) Rbig <;> simp [gdom, hz]
        _ = ∫⁻ z in Metric.closedBall (0 : E3) Rbig,
              ENNReal.ofReal M * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) := by
            congr 1; funext z
            exact ENNReal.ofReal_mul hM0
        _ = ENNReal.ofReal M * ∫⁻ z in Metric.closedBall (0 : E3) Rbig,
              ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) :=
            lintegral_const_mul _
              (ENNReal.continuous_ofReal.measurable.comp ((continuous_norm.pow 2).measurable.inv))
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (lintegral_inv_norm_sq_closedBall_lt_top Rbig hRbig)
    have hdom_prod : Integrable (fun p : ℝ × E3 => gdom p.2) (μI.prod volume) := by
      refine ⟨(hgdom_meas.comp measurable_snd).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hle : ∫⁻ p : ℝ × E3, ‖gdom p.2‖ₑ ∂(μI.prod volume) ≤
          ∫⁻ p : ℝ × E3, ENNReal.ofReal (gdom p.2) ∂(μI.prod volume) :=
        lintegral_mono fun p =>
          enorm_le_ofReal (le_of_eq (Real.norm_of_nonneg
            (Set.indicator_nonneg (fun _ _ => by positivity) _)))
      refine lt_of_le_of_lt hle ?_
      rw [lintegral_prod (fun p : ℝ × E3 => ENNReal.ofReal (gdom p.2))
        (ENNReal.continuous_ofReal.measurable.comp (hgdom_meas.comp measurable_snd)).aemeasurable]
      simp only [lintegral_const]
      exact ENNReal.mul_lt_top hlin_gdom (measure_lt_top μI univ)
    refine hdom_prod.mono' ?_ (ae_of_all _ fun p => ?_)
    · have hrot := continuous_rotAxisFun ii
      have hgrad_comp : Continuous (fun p : ℝ × E3 => ∇ ff (xx - rotAxisFun ii p.1 p.2)) :=
        hgrad_cont.comp (continuous_const.sub hrot)
      have hcross_comp : Continuous (fun p : ℝ × E3 => cross (basisVec ii) (rotAxisFun ii p.1 p.2)) :=
        (crossCLM (basisVec ii)).continuous.comp hrot
      exact ((((continuous_norm.comp continuous_snd).pow 3).measurable.inv).mul
        ((hgrad_comp.inner hcross_comp).neg).measurable).aestronglyMeasurable
    · simp only [Function.uncurry, H, gdom]
      by_cases hz : p.2 ∈ Metric.closedBall (0 : E3) Rbig
      · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_nonneg (by positivity)]
        have hcs : |⟪∇ ff (xx - rotAxisFun ii p.1 p.2), cross (basisVec ii) (rotAxisFun ii p.1 p.2)⟫| ≤
            M * ‖p.2‖ := by
          calc |⟪∇ ff (xx - rotAxisFun ii p.1 p.2), cross (basisVec ii) (rotAxisFun ii p.1 p.2)⟫|
              ≤ ‖∇ ff (xx - rotAxisFun ii p.1 p.2)‖ * ‖cross (basisVec ii) (rotAxisFun ii p.1 p.2)‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ M * (‖basisVec ii‖ * ‖rotAxisFun ii p.1 p.2‖) :=
                mul_le_mul (hM _) (norm_cross_le _ _) (norm_nonneg _) hM0
            _ = M * ‖p.2‖ := by rw [norm_basisVec, one_mul, norm_rotAxisFun]
        have h1 : (‖p.2‖ ^ 3)⁻¹ *
            |⟪∇ ff (xx - rotAxisFun ii p.1 p.2), cross (basisVec ii) (rotAxisFun ii p.1 p.2)⟫| ≤
            (‖p.2‖ ^ 3)⁻¹ * (M * ‖p.2‖) := mul_le_mul_of_nonneg_left hcs (by positivity)
        refine h1.trans ?_
        by_cases hz0 : ‖p.2‖ = 0
        · simp [hz0]
        · have heq : (‖p.2‖ ^ 3)⁻¹ * (M * ‖p.2‖) = M * (‖p.2‖ ^ 2)⁻¹ := by field_simp [hz0]
          exact heq.le
      · rw [Set.indicator_of_notMem hz]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
        have hnxz : R + 1 ≤ ‖xx - rotAxisFun ii p.1 p.2‖ := by
          have htri := norm_sub_norm_le (rotAxisFun ii p.1 p.2) xx
          rw [norm_sub_rev, norm_rotAxisFun] at htri
          linarith
        have hf0 : fderiv ℝ ff (xx - rotAxisFun ii p.1 p.2) = 0 := fderiv_eq_zero_of_radius hR hnxz
        simp [gradient, hf0]
  have h2piI : (2 * Real.pi) * I = 0 := by
    have h1 : (2 * Real.pi) * I = ∫ tt, (∫ zz, H tt zz) ∂μI := by
      simp_rw [hconst_t]
      rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
    rw [h1, integral_integral_swap hprod_int]
    have hinner0 : ∀ zz : E3, ∫ tt, H tt zz ∂μI = 0 := by
      intro zz
      change ∫ tt in Ioc (0 : ℝ) (2 * Real.pi), H tt zz = 0
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hderiv : ∀ tt ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t : ℝ => (‖zz‖ ^ 3)⁻¹ * ff (xx - rotAxisFun ii t zz)) (H tt zz) tt := by
        intro tt _
        have hsub : HasDerivAt (fun t => xx - rotAxisFun ii t zz)
            (-cross (basisVec ii) (rotAxisFun ii tt zz)) tt :=
          (hasDerivAt_rotAxisFun ii zz tt).const_sub xx
        have hcomp : HasDerivAt (fun t => ff (xx - rotAxisFun ii t zz))
            (fderiv ℝ ff (xx - rotAxisFun ii tt zz) (-cross (basisVec ii) (rotAxisFun ii tt zz))) tt :=
          ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt tt hsub
        have hmul := hcomp.const_mul (‖zz‖ ^ 3)⁻¹
        convert hmul using 1
        simp only [H, map_neg, inner_gradient_eq_fderiv]
      have hcont : Continuous (fun tt : ℝ => H tt zz) := by
        have hrot_t : Continuous (fun tt : ℝ => rotAxisFun ii tt zz) :=
          (continuous_rotAxisFun ii).comp (continuous_id.prodMk continuous_const)
        exact continuous_const.mul
          (((hgrad_cont.comp (continuous_const.sub hrot_t)).inner
            ((crossCLM (basisVec ii)).continuous.comp hrot_t)).neg)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      rw [rotAxisFun_two_pi, rotAxisFun_zero, sub_self]
    simp_rw [hinner0]
    exact integral_zero _ _
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  exact (mul_eq_zero.mp h2piI).resolve_left h2pi_ne

/-! ### General bilinear kernel integral: decay, derivatives, and smoothness -/

private def kernelInt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] E3 →L[ℝ] E3) (GG : E3 → F) (xx : E3) : E3 :=
  (4 * Real.pi)⁻¹ • ∫ yy, (‖xx - yy‖ ^ 3)⁻¹ • L (GG yy) (xx - yy)

private lemma biotSavart_eq_kernelInt (KK : E3 → E3) :
    biotSavart KK = kernelInt crossCLM KK := rfl

private lemma kernelInt_eq_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] E3 →L[ℝ] E3) (GG : E3 → F) (xx : E3) :
    kernelInt L GG xx = (4 * Real.pi)⁻¹ • ∫ zz, (‖zz‖ ^ 3)⁻¹ • L (GG (xx - zz)) zz := by
  unfold kernelInt
  congr 1
  have h := integral_sub_left_eq_self
    (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ • L (GG (xx - zz)) zz) volume xx
  simpa [sub_sub_cancel] using h

private lemma integrable_kernelInt_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] E3 →L[ℝ] E3) {GG : E3 → F} (hG : Continuous GG) (hc : HasCompactSupport GG)
    (xx : E3) :
    Integrable (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ • L (GG (xx - zz)) zz) volume := by
  obtain ⟨R, _, hR⟩ := exists_radius_of_hasCompactSupport hc
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_hasCompactSupport hG hc
  let Rbig := ‖xx‖ + R + 1
  have hRbig : 0 < Rbig := by linarith [norm_nonneg xx]
  have hdom : Integrable
      ((Metric.closedBall (0 : E3) Rbig).indicator (fun z => ‖L‖ * M * (‖z‖ ^ 2)⁻¹)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      ((integrableOn_inv_norm_sq_closedBall Rbig hRbig).const_mul (‖L‖ * M))
  refine hdom.mono' ?_ (ae_of_all _ fun z => ?_)
  · exact (((continuous_norm.pow 3).measurable.inv).smul
      (((L.continuous.comp (hG.comp (continuous_const.sub continuous_id))).clm_apply
        continuous_id).measurable)).aestronglyMeasurable
  · by_cases hz : z ∈ Metric.closedBall (0 : E3) Rbig
    · rw [Set.indicator_of_mem hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hL : ‖L (GG (xx - z)) z‖ ≤ ‖L‖ * M * ‖z‖ := by
        calc ‖L (GG (xx - z)) z‖
            ≤ ‖L (GG (xx - z))‖ * ‖z‖ := (L (GG (xx - z))).le_opNorm z
          _ ≤ (‖L‖ * ‖GG (xx - z)‖) * ‖z‖ :=
              mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg z)
          _ ≤ (‖L‖ * M) * ‖z‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg L)) (norm_nonneg z)
      have h1 : (‖z‖ ^ 3)⁻¹ * ‖L (GG (xx - z)) z‖ ≤ (‖z‖ ^ 3)⁻¹ * (‖L‖ * M * ‖z‖) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      refine h1.trans ?_
      by_cases hz0 : ‖z‖ = 0
      · simp [hz0]
      · have heq : (‖z‖ ^ 3)⁻¹ * (‖L‖ * M * ‖z‖) = ‖L‖ * M * (‖z‖ ^ 2)⁻¹ := by field_simp [hz0]
        exact heq.le
    · rw [Set.indicator_of_notMem hz]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      have hnxz : R ≤ ‖xx - z‖ := by
        have htri := norm_sub_norm_le z xx
        rw [norm_sub_rev] at htri
        linarith
      simp [hR (xx - z) hnxz]

private lemma exists_kernelInt_decay {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] E3 →L[ℝ] E3) {GG : E3 → F} (hG : Continuous GG) (hc : HasCompactSupport GG) :
    ∃ CC : ℝ, ∀ xx, ‖kernelInt L GG xx‖ ≤ CC / (1 + ‖xx‖) ^ 2 := by
  obtain ⟨R, hR1, hR⟩ := exists_radius_of_hasCompactSupport hc
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_hasCompactSupport hG hc
  have hRpos : 0 < R := by linarith
  let I3R : ℝ := ∫ z in Metric.closedBall (0 : E3) (3 * R), (‖z‖ ^ 2)⁻¹
  have hI3R_nn : 0 ≤ I3R := integral_nonneg fun z => by positivity
  let C1 : ℝ := (4 * Real.pi)⁻¹ * (‖L‖ * M * I3R) * (1 + 2 * R) ^ 2
  let C2 : ℝ := (4 * Real.pi)⁻¹ * (volume.real (Metric.closedBall (0 : E3) R) * (16 * ‖L‖ * M))
  refine ⟨max C1 C2, fun xx => ?_⟩
  by_cases hsmall : ‖xx‖ ≤ 2 * R
  · rw [kernelInt_eq_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hdom : Integrable
        ((Metric.closedBall (0 : E3) (3 * R)).indicator (fun z => ‖L‖ * M * (‖z‖ ^ 2)⁻¹)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).2
        ((integrableOn_inv_norm_sq_closedBall (3 * R) (by linarith)).const_mul (‖L‖ * M))
    have hpt : ∀ z : E3, ‖(‖z‖ ^ 3)⁻¹ • L (GG (xx - z)) z‖ ≤
        (Metric.closedBall (0 : E3) (3 * R)).indicator (fun z => ‖L‖ * M * (‖z‖ ^ 2)⁻¹) z := by
      intro z
      by_cases hz : z ∈ Metric.closedBall (0 : E3) (3 * R)
      · rw [Set.indicator_of_mem hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hL : ‖L (GG (xx - z)) z‖ ≤ ‖L‖ * M * ‖z‖ :=
          le_trans ((L _).le_opNorm z)
            (mul_le_mul_of_nonneg_right
              ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg L)))
              (norm_nonneg z))
        have h1 : (‖z‖ ^ 3)⁻¹ * ‖L (GG (xx - z)) z‖ ≤ (‖z‖ ^ 3)⁻¹ * (‖L‖ * M * ‖z‖) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
        refine h1.trans ?_
        by_cases hz0 : ‖z‖ = 0
        · simp [hz0]
        · have heq : (‖z‖ ^ 3)⁻¹ * (‖L‖ * M * ‖z‖) = ‖L‖ * M * (‖z‖ ^ 2)⁻¹ := by field_simp [hz0]
          exact heq.le
      · rw [Set.indicator_of_notMem hz]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
        have hnxz : R ≤ ‖xx - z‖ := by
          have htri := norm_sub_norm_le z xx
          rw [norm_sub_rev] at htri
          linarith
        simp [hR (xx - z) hnxz]
    have hint_le : ‖∫ z, (‖z‖ ^ 3)⁻¹ • L (GG (xx - z)) z‖ ≤ ‖L‖ * M * I3R := by
      calc ‖∫ z, (‖z‖ ^ 3)⁻¹ • L (GG (xx - z)) z‖
          ≤ ∫ z, ‖(‖z‖ ^ 3)⁻¹ • L (GG (xx - z)) z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z, (Metric.closedBall (0 : E3) (3 * R)).indicator (fun z => ‖L‖ * M * (‖z‖ ^ 2)⁻¹) z :=
            integral_mono (integrable_kernelInt_sub L hG hc xx).norm hdom hpt
        _ = ∫ z in Metric.closedBall (0 : E3) (3 * R), ‖L‖ * M * (‖z‖ ^ 2)⁻¹ :=
            integral_indicator measurableSet_closedBall
        _ = ‖L‖ * M * I3R := integral_const_mul _ _
    have hdenom : (1 + ‖xx‖) ^ 2 ≤ (1 + 2 * R) ^ 2 :=
      pow_le_pow_left₀ (by linarith [norm_nonneg xx]) (by linarith) 2
    have hbound1 : (4 * Real.pi)⁻¹ * (‖L‖ * M * I3R) ≤ C1 / (1 + ‖xx‖) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hdenom (by positivity)
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans
      (hbound1.trans (div_le_div_of_nonneg_right (le_max_left C1 C2) (by positivity)))
  · push_neg at hsmall
    unfold kernelInt
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hx_pos : 0 < ‖xx‖ := by linarith
    have h1x : 1 + ‖xx‖ ≤ 2 * ‖xx‖ := by linarith
    let c : ℝ := 16 * ‖L‖ * M / (1 + ‖xx‖) ^ 2
    haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E3) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have hdom : Integrable ((Metric.closedBall (0 : E3) R).indicator (fun _ => c)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).2 (integrable_const c)
    have hpt : ∀ yy : E3, ‖(‖xx - yy‖ ^ 3)⁻¹ • L (GG yy) (xx - yy)‖ ≤
        (Metric.closedBall (0 : E3) R).indicator (fun _ => c) yy := by
      intro yy
      by_cases hy : yy ∈ Metric.closedBall (0 : E3) R
      · rw [Set.indicator_of_mem hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        have hxy : ‖xx‖ / 2 ≤ ‖xx - yy‖ := by
          have htri := norm_sub_norm_le xx yy
          linarith
        have hxy_pos : 0 < ‖xx - yy‖ := by linarith
        have hL : ‖L (GG yy) (xx - yy)‖ ≤ ‖L‖ * M * ‖xx - yy‖ :=
          le_trans ((L _).le_opNorm _)
            (mul_le_mul_of_nonneg_right
              ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg L)))
              (norm_nonneg _))
        have h1 : (‖xx - yy‖ ^ 3)⁻¹ * ‖L (GG yy) (xx - yy)‖ ≤ ‖L‖ * M * (‖xx - yy‖ ^ 2)⁻¹ := by
          have h2 : (‖xx - yy‖ ^ 3)⁻¹ * ‖L (GG yy) (xx - yy)‖ ≤
              (‖xx - yy‖ ^ 3)⁻¹ * (‖L‖ * M * ‖xx - yy‖) :=
            mul_le_mul_of_nonneg_left hL (by positivity)
          have heq : (‖xx - yy‖ ^ 3)⁻¹ * (‖L‖ * M * ‖xx - yy‖) = ‖L‖ * M * (‖xx - yy‖ ^ 2)⁻¹ := by
            field_simp [hxy_pos.ne']
          linarith
        have hsq1 : (1 + ‖xx‖) ^ 2 ≤ 16 * ‖xx - yy‖ ^ 2 := by nlinarith
        have hinv : (‖xx - yy‖ ^ 2)⁻¹ ≤ 16 / (1 + ‖xx‖) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have : (1 + ‖xx‖) ^ 2 * (‖xx - yy‖ ^ 2)⁻¹ ≤ 16 * ‖xx - yy‖ ^ 2 * (‖xx - yy‖ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hsq1 (by positivity)
          have hne : ‖xx - yy‖ ^ 2 ≠ 0 := (sq_pos_of_pos hxy_pos).ne'
          field_simp [hne] at this ⊢
          linarith
        calc (‖xx - yy‖ ^ 3)⁻¹ * ‖L (GG yy) (xx - yy)‖
            ≤ ‖L‖ * M * (‖xx - yy‖ ^ 2)⁻¹ := h1
          _ ≤ ‖L‖ * M * (16 / (1 + ‖xx‖) ^ 2) := mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = c := by ring
      · rw [Set.indicator_of_notMem hy]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
        simp [hR yy hy.le]
    have hint_yy : Integrable (fun yy : E3 => (‖xx - yy‖ ^ 3)⁻¹ • L (GG yy) (xx - yy)) volume := by
      have hmeas : AEStronglyMeasurable
          (fun yy : E3 => (‖xx - yy‖ ^ 3)⁻¹ • L (GG yy) (xx - yy)) volume :=
        ((((continuous_const.sub continuous_id).norm.pow 3).measurable.inv).smul
          (((L.continuous.comp hG).clm_apply (continuous_const.sub continuous_id)).measurable)).aestronglyMeasurable
      exact hdom.mono' hmeas (ae_of_all _ hpt)
    have hint_le : ‖∫ yy, (‖xx - yy‖ ^ 3)⁻¹ • L (GG yy) (xx - yy)‖ ≤
        volume.real (Metric.closedBall (0 : E3) R) * c := by
      calc ‖∫ yy, (‖xx - yy‖ ^ 3)⁻¹ • L (GG yy) (xx - yy)‖
          ≤ ∫ yy, ‖(‖xx - yy‖ ^ 3)⁻¹ • L (GG yy) (xx - yy)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ yy, (Metric.closedBall (0 : E3) R).indicator (fun _ => c) yy :=
            integral_mono hint_yy.norm hdom hpt
        _ = ∫ _ in Metric.closedBall (0 : E3) R, c := integral_indicator measurableSet_closedBall
        _ = volume.real (Metric.closedBall (0 : E3) R) * c := by
            rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
              measureReal_def]
    have hbound2 : (4 * Real.pi)⁻¹ * (volume.real (Metric.closedBall (0 : E3) R) * c) =
        C2 / (1 + ‖xx‖) ^ 2 := by
      simp only [C2, c]; ring
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans
      (by rw [hbound2]; exact div_le_div_of_nonneg_right (le_max_right C1 C2) (by positivity))

private lemma exists_fderiv_lipschitz {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {GG : E3 → F} (hG : ContDiff ℝ ∞ GG) (hc : HasCompactSupport GG) :
    ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ y u : E3, ‖fderiv ℝ GG (y + u) - fderiv ℝ GG y‖ ≤ M2 * ‖u‖ := by
  have hGi : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y => fderiv ℝ GG y (basisVec i)) := fun i =>
    (contDiff_fderiv_top hG).clm_apply contDiff_const
  have hGij_bound : ∀ i j : Fin 3, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : E3, ‖fderiv ℝ (fun z => fderiv ℝ GG z (basisVec i)) y (basisVec j)‖ ≤ C := fun i j =>
    exists_bound_of_hasCompactSupport
      ((continuous_fderiv_top (hGi i)).clm_apply continuous_const)
      (hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply hc (basisVec i)) (basisVec j))
  choose C hC0 hC using hGij_bound
  have hstep : ∀ i : Fin 3, ∀ y u : E3,
      ‖fderiv ℝ GG (y + u) (basisVec i) - fderiv ℝ GG y (basisVec i)‖ ≤
        (C i 0 + C i 1 + C i 2) * ‖u‖ := by
    intro i y u
    let g : E3 → F := fun z => fderiv ℝ GG z (basisVec i)
    have hg : ContDiff ℝ ∞ g := hGi i
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => g (y + t • u)) (fderiv ℝ g (y + s • u) u) s := by
      intro s _
      have hline : HasDerivAt (fun t : ℝ => y + t • u) u s := by
        simpa using ((hasDerivAt_id s).smul_const u).const_add y
      exact ((differentiable_of_contDiff hg (y + s • u)).hasFDerivAt).comp_hasDerivAt s hline
    have hcont : Continuous (fun s : ℝ => fderiv ℝ g (y + s • u) u) :=
      ((continuous_fderiv_top hg).comp
        (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, add_zero] at hftc
    change ‖g (y + u) - g y‖ ≤ _
    rw [← hftc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (C i 0 + C i 1 + C i 2) * ‖u‖)
      (a := (0 : ℝ)) (b := 1) (f := fun s => fderiv ℝ g (y + s • u) u) fun s _ => by
        have hu : fderiv ℝ g (y + s • u) u =
            u 0 • fderiv ℝ g (y + s • u) (basisVec 0) +
            u 1 • fderiv ℝ g (y + s • u) (basisVec 1) +
            u 2 • fderiv ℝ g (y + s • u) (basisVec 2) := by
          let L := fderiv ℝ g (y + s • u)
          change L u = u 0 • L (basisVec 0) + u 1 • L (basisVec 1) + u 2 • L (basisVec 2)
          conv_lhs => rw [eq_sum_basisVec u]
          simp only [map_add, map_smul]
        rw [hu]
        have hcoord : ∀ j : Fin 3, ‖u j • fderiv ℝ g (y + s • u) (basisVec j)‖ ≤ C i j * ‖u‖ :=
          fun j => by
            rw [norm_smul, Real.norm_eq_abs]
            calc |u j| * ‖fderiv ℝ g (y + s • u) (basisVec j)‖
                ≤ ‖u‖ * C i j := mul_le_mul (abs_apply_le_norm u j) (hC i j (y + s • u))
                    (norm_nonneg _) (norm_nonneg u)
              _ = C i j * ‖u‖ := mul_comm _ _
        calc ‖u 0 • fderiv ℝ g (y + s • u) (basisVec 0) +
              u 1 • fderiv ℝ g (y + s • u) (basisVec 1) +
              u 2 • fderiv ℝ g (y + s • u) (basisVec 2)‖
            ≤ ‖u 0 • fderiv ℝ g (y + s • u) (basisVec 0) +
                u 1 • fderiv ℝ g (y + s • u) (basisVec 1)‖ +
              ‖u 2 • fderiv ℝ g (y + s • u) (basisVec 2)‖ := norm_add_le _ _
          _ ≤ (‖u 0 • fderiv ℝ g (y + s • u) (basisVec 0)‖ +
                ‖u 1 • fderiv ℝ g (y + s • u) (basisVec 1)‖) +
              ‖u 2 • fderiv ℝ g (y + s • u) (basisVec 2)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ (C i 0 * ‖u‖ + C i 1 * ‖u‖) + C i 2 * ‖u‖ := by
              linarith [hcoord 0, hcoord 1, hcoord 2]
          _ = (C i 0 + C i 1 + C i 2) * ‖u‖ := by ring
    simpa only [sub_zero, abs_one, mul_one] using hle
  let B : Fin 3 → ℝ := fun i => C i 0 + C i 1 + C i 2
  have hB0 : ∀ i, 0 ≤ B i := fun i => by linarith [hC0 i 0, hC0 i 1, hC0 i 2]
  refine ⟨B 0 + B 1 + B 2, by linarith [hB0 0, hB0 1, hB0 2], fun y u => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by linarith [hB0 0, hB0 1, hB0 2]) (norm_nonneg u))
  intro v
  let D : E3 →L[ℝ] F := fderiv ℝ GG (y + u) - fderiv ℝ GG y
  change ‖D v‖ ≤ (B 0 + B 1 + B 2) * ‖u‖ * ‖v‖
  have hv : D v = v 0 • D (basisVec 0) + v 1 • D (basisVec 1) + v 2 • D (basisVec 2) := by
    conv_lhs => rw [eq_sum_basisVec v]
    simp only [map_add, map_smul]
  rw [hv]
  have hd : ∀ i : Fin 3, ‖v i • D (basisVec i)‖ ≤ B i * ‖u‖ * ‖v‖ := fun i => by
    rw [norm_smul, Real.norm_eq_abs]
    have hDi : ‖D (basisVec i)‖ ≤ B i * ‖u‖ := by
      simpa only [D, clm_sub_apply] using hstep i y u
    calc |v i| * ‖D (basisVec i)‖
        ≤ ‖v‖ * (B i * ‖u‖) :=
          mul_le_mul (abs_apply_le_norm v i) hDi (norm_nonneg _) (norm_nonneg v)
      _ = B i * ‖u‖ * ‖v‖ := by ring
  calc ‖v 0 • D (basisVec 0) + v 1 • D (basisVec 1) + v 2 • D (basisVec 2)‖
      ≤ ‖v 0 • D (basisVec 0) + v 1 • D (basisVec 1)‖ + ‖v 2 • D (basisVec 2)‖ := norm_add_le _ _
    _ ≤ (‖v 0 • D (basisVec 0)‖ + ‖v 1 • D (basisVec 1)‖) + ‖v 2 • D (basisVec 2)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (B 0 * ‖u‖ * ‖v‖ + B 1 * ‖u‖ * ‖v‖) + B 2 * ‖u‖ * ‖v‖ := by linarith [hd 0, hd 1, hd 2]
    _ = (B 0 + B 1 + B 2) * ‖u‖ * ‖v‖ := by ring

private lemma exists_taylor_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {GG : E3 → F} (hG : ContDiff ℝ ∞ GG) {M2 : ℝ} (hM20 : 0 ≤ M2)
    (hlip : ∀ y u : E3, ‖fderiv ℝ GG (y + u) - fderiv ℝ GG y‖ ≤ M2 * ‖u‖)
    (y h : E3) : ‖GG (y + h) - GG y - fderiv ℝ GG y h‖ ≤ M2 * ‖h‖ ^ 2 := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => GG (y + t • h) - t • fderiv ℝ GG y h)
        (fderiv ℝ GG (y + s • h) h - fderiv ℝ GG y h) s := by
    intro s _
    have hline : HasDerivAt (fun t : ℝ => y + t • h) h s := by
      simpa using ((hasDerivAt_id s).smul_const h).const_add y
    have h1 : HasDerivAt (fun t : ℝ => GG (y + t • h)) (fderiv ℝ GG (y + s • h) h) s :=
      ((differentiable_of_contDiff hG (y + s • h)).hasFDerivAt).comp_hasDerivAt s hline
    have h2 : HasDerivAt (fun t : ℝ => t • fderiv ℝ GG y h) (fderiv ℝ GG y h) s := by
      simpa using (hasDerivAt_id s).smul_const (fderiv ℝ GG y h)
    exact h1.fun_sub h2
  have hcont : Continuous (fun s : ℝ => fderiv ℝ GG (y + s • h) h - fderiv ℝ GG y h) :=
    (((continuous_fderiv_top hG).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const).sub continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hsub_eq :
      (GG (y + (1 : ℝ) • h) - (1 : ℝ) • fderiv ℝ GG y h) -
        (GG (y + (0 : ℝ) • h) - (0 : ℝ) • fderiv ℝ GG y h) =
      GG (y + h) - GG y - fderiv ℝ GG y h := by
    simp only [one_smul, zero_smul, add_zero, sub_zero]
    abel
  rw [hsub_eq] at hftc
  rw [← hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M2 * ‖h‖ ^ 2)
    (a := (0 : ℝ)) (b := 1) (f := fun s => fderiv ℝ GG (y + s • h) h - fderiv ℝ GG y h)
    fun s hs => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [← clm_sub_apply]
      calc ‖(fderiv ℝ GG (y + s • h) - fderiv ℝ GG y) h‖
          ≤ ‖fderiv ℝ GG (y + s • h) - fderiv ℝ GG y‖ * ‖h‖ :=
            (fderiv ℝ GG (y + s • h) - fderiv ℝ GG y).le_opNorm h
        _ ≤ (M2 * ‖s • h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (hlip y (s • h)) (norm_nonneg h)
        _ = M2 * (|s| * ‖h‖) * ‖h‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ M2 * (1 * ‖h‖) * ‖h‖ := by
            have habs : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right habs (norm_nonneg h)) hM20)
              (norm_nonneg h)
        _ = M2 * ‖h‖ ^ 2 := by ring
  simpa only [sub_zero, abs_one, mul_one] using hle

private def kernelIntDerivCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] E3 →L[ℝ] E3) {GG : E3 → F} (hG : ContDiff ℝ ∞ GG) (hc : HasCompactSupport GG)
    (xx : E3) : E3 →L[ℝ] E3 := by
  let lin : E3 →ₗ[ℝ] E3 :=
    { toFun := fun vv => kernelInt L (fun yy => fderiv ℝ GG yy vv) xx
      map_add' := fun v1 v2 => by
        rw [kernelInt_eq_sub, kernelInt_eq_sub, kernelInt_eq_sub, ← smul_add]
        congr 1
        have h1 := integrable_kernelInt_sub L
          ((continuous_fderiv_top hG).clm_apply continuous_const)
          (hasCompactSupport_fderiv_apply hc v1) xx
        have h2 := integrable_kernelInt_sub L
          ((continuous_fderiv_top hG).clm_apply continuous_const)
          (hasCompactSupport_fderiv_apply hc v2) xx
        rw [← integral_add h1 h2]
        congr 1; funext z
        simp only [map_add, clm_add_apply, smul_add]
      map_smul' := fun c v => by
        rw [kernelInt_eq_sub, kernelInt_eq_sub, RingHom.id_apply, smul_comm]
        congr 1
        rw [← integral_smul]
        congr 1; funext z
        rw [map_smul, map_smul, clm_smul_apply, smul_comm] }
  exact lin.toContinuousLinearMap

private lemma kernelIntDerivCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] E3 →L[ℝ] E3) {GG : E3 → F} (hG : ContDiff ℝ ∞ GG) (hc : HasCompactSupport GG)
    (xx vv : E3) :
    kernelIntDerivCLM L hG hc xx vv = kernelInt L (fun yy => fderiv ℝ GG yy vv) xx := rfl

private lemma hasFDerivAt_kernelInt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    (L : F →L[ℝ] E3 →L[ℝ] E3) {GG : E3 → F} (hG : ContDiff ℝ ∞ GG) (hc : HasCompactSupport GG)
    (xx : E3) : HasFDerivAt (kernelInt L GG) (kernelIntDerivCLM L hG hc xx) xx := by
  obtain ⟨R, _, hR⟩ := exists_radius_of_hasCompactSupport hc
  obtain ⟨M2, hM20, hlip⟩ := exists_fderiv_lipschitz hG hc
  have htaylor := exists_taylor_bound hG hM20 hlip
  let Rbig := ‖xx‖ + R + 3
  have hRbig : 0 < Rbig := by linarith [norm_nonneg xx]
  let Iball : ℝ := ∫ z in Metric.closedBall (0 : E3) Rbig, (‖z‖ ^ 2)⁻¹
  have hIball_nn : 0 ≤ Iball := integral_nonneg fun z => by positivity
  let C : ℝ := (4 * Real.pi)⁻¹ * (‖L‖ * M2 * Iball)
  have hC0 : 0 ≤ C := by positivity
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  rw [Metric.eventually_nhds_iff]
  let δ : ℝ := min 1 (ε / (C + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  refine ⟨δ, hδ, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ < 1 := lt_of_lt_of_le hh (min_le_left _ _)
  have hh2 : ‖h‖ < ε / (C + 1) := lt_of_lt_of_le hh (min_le_right _ _)
  have h1 := integrable_kernelInt_sub L hG.continuous hc (xx + h)
  have h2 := integrable_kernelInt_sub L hG.continuous hc xx
  have h3 := integrable_kernelInt_sub L
    ((continuous_fderiv_top hG).clm_apply continuous_const)
    (hasCompactSupport_fderiv_apply hc h) xx
  have hdiff : kernelInt L GG (xx + h) - kernelInt L GG xx - kernelIntDerivCLM L hG hc xx h =
      (4 * Real.pi)⁻¹ • ∫ z, (‖z‖ ^ 3)⁻¹ •
        L (GG (xx - z + h) - GG (xx - z) - fderiv ℝ GG (xx - z) h) z := by
    rw [kernelIntDerivCLM_apply, kernelInt_eq_sub, kernelInt_eq_sub, kernelInt_eq_sub,
      ← smul_sub, ← smul_sub]
    congr 1
    rw [← integral_sub h1 h2, ← integral_sub (integrable_sub_fun h1 h2) h3]
    congr 1; funext z
    have hsub_add : xx + h - z = xx - z + h := by abel
    rw [hsub_add]
    simp only [map_sub, clm_sub_apply, smul_sub]
  have hdom : Integrable
      ((Metric.closedBall (0 : E3) Rbig).indicator (fun z => ‖L‖ * (M2 * ‖h‖ ^ 2) * (‖z‖ ^ 2)⁻¹))
      volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      ((integrableOn_inv_norm_sq_closedBall Rbig hRbig).const_mul (‖L‖ * (M2 * ‖h‖ ^ 2)))
  have hpt : ∀ z : E3, ‖(‖z‖ ^ 3)⁻¹ •
      L (GG (xx - z + h) - GG (xx - z) - fderiv ℝ GG (xx - z) h) z‖ ≤
      (Metric.closedBall (0 : E3) Rbig).indicator (fun z => ‖L‖ * (M2 * ‖h‖ ^ 2) * (‖z‖ ^ 2)⁻¹) z := by
    intro z
    by_cases hz : z ∈ Metric.closedBall (0 : E3) Rbig
    · rw [Set.indicator_of_mem hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hL : ‖L (GG (xx - z + h) - GG (xx - z) - fderiv ℝ GG (xx - z) h) z‖ ≤
          ‖L‖ * (M2 * ‖h‖ ^ 2) * ‖z‖ :=
        le_trans ((L _).le_opNorm z)
          (mul_le_mul_of_nonneg_right
            ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (htaylor (xx - z) h) (norm_nonneg L)))
            (norm_nonneg z))
      have hle1 : (‖z‖ ^ 3)⁻¹ *
          ‖L (GG (xx - z + h) - GG (xx - z) - fderiv ℝ GG (xx - z) h) z‖ ≤
          (‖z‖ ^ 3)⁻¹ * (‖L‖ * (M2 * ‖h‖ ^ 2) * ‖z‖) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      refine hle1.trans ?_
      by_cases hz0 : ‖z‖ = 0
      · simp [hz0]
      · have heq : (‖z‖ ^ 3)⁻¹ * (‖L‖ * (M2 * ‖h‖ ^ 2) * ‖z‖) =
            ‖L‖ * (M2 * ‖h‖ ^ 2) * (‖z‖ ^ 2)⁻¹ := by field_simp [hz0]
        exact heq.le
    · rw [Set.indicator_of_notMem hz]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      have hxz : R + 2 ≤ ‖xx - z‖ := by
        have htri := norm_sub_norm_le z xx
        rw [norm_sub_rev] at htri
        linarith
      have hxzh : R ≤ ‖xx - z + h‖ := by
        have htri := norm_sub_norm_le (xx - z) (-h)
        rw [sub_neg_eq_add, norm_neg] at htri
        linarith
      have hf0 : fderiv ℝ GG (xx - z) = 0 := fderiv_eq_zero_of_radius hR (by linarith)
      simp [hR (xx - z + h) hxzh, hR (xx - z) (by linarith), hf0]
  have hint_diff : Integrable (fun z : E3 => (‖z‖ ^ 3)⁻¹ •
      L (GG (xx - z + h) - GG (xx - z) - fderiv ℝ GG (xx - z) h) z) volume := by
    have heq : (fun z : E3 => (‖z‖ ^ 3)⁻¹ •
        L (GG (xx - z + h) - GG (xx - z) - fderiv ℝ GG (xx - z) h) z) =
        fun z => ((‖z‖ ^ 3)⁻¹ • L (GG (xx + h - z)) z - (‖z‖ ^ 3)⁻¹ • L (GG (xx - z)) z) -
          (‖z‖ ^ 3)⁻¹ • L (fderiv ℝ GG (xx - z) h) z := by
      funext z
      have hsub_add : xx + h - z = xx - z + h := by abel
      rw [hsub_add]
      simp only [map_sub, clm_sub_apply, smul_sub]
    rw [heq]
    exact integrable_sub_fun (integrable_sub_fun h1 h2) h3
  have hnorm_le : ‖kernelInt L GG (xx + h) - kernelInt L GG xx - kernelIntDerivCLM L hG hc xx h‖ ≤
      C * ‖h‖ ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hint_le : ‖∫ z, (‖z‖ ^ 3)⁻¹ •
        L (GG (xx - z + h) - GG (xx - z) - fderiv ℝ GG (xx - z) h) z‖ ≤
        ‖L‖ * (M2 * ‖h‖ ^ 2) * Iball := by
      calc ‖∫ z, (‖z‖ ^ 3)⁻¹ •
            L (GG (xx - z + h) - GG (xx - z) - fderiv ℝ GG (xx - z) h) z‖
          ≤ ∫ z, ‖(‖z‖ ^ 3)⁻¹ •
            L (GG (xx - z + h) - GG (xx - z) - fderiv ℝ GG (xx - z) h) z‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z, (Metric.closedBall (0 : E3) Rbig).indicator
              (fun z => ‖L‖ * (M2 * ‖h‖ ^ 2) * (‖z‖ ^ 2)⁻¹) z :=
            integral_mono hint_diff.norm hdom hpt
        _ = ∫ z in Metric.closedBall (0 : E3) Rbig, ‖L‖ * (M2 * ‖h‖ ^ 2) * (‖z‖ ^ 2)⁻¹ :=
            integral_indicator measurableSet_closedBall
        _ = ‖L‖ * (M2 * ‖h‖ ^ 2) * Iball := integral_const_mul _ _
    calc (4 * Real.pi)⁻¹ * ‖∫ z, (‖z‖ ^ 3)⁻¹ •
          L (GG (xx - z + h) - GG (xx - z) - fderiv ℝ GG (xx - z) h) z‖
        ≤ (4 * Real.pi)⁻¹ * (‖L‖ * (M2 * ‖h‖ ^ 2) * Iball) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = C * ‖h‖ ^ 2 := by simp only [C]; ring
  have hCh : C * ‖h‖ ≤ ε := by
    have hlt : (C + 1) * ‖h‖ < ε := by
      rw [lt_div_iff₀ (by linarith)] at hh2
      linarith
    nlinarith [norm_nonneg h]
  calc ‖kernelInt L GG (xx + h) - kernelInt L GG xx - kernelIntDerivCLM L hG hc xx h‖
      ≤ C * ‖h‖ ^ 2 := hnorm_le
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hCh (norm_nonneg h)

private lemma fderiv_kernelInt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    (L : F →L[ℝ] E3 →L[ℝ] E3) {GG : E3 → F} (hG : ContDiff ℝ ∞ GG) (hc : HasCompactSupport GG)
    (xx vv : E3) :
    fderiv ℝ (kernelInt L GG) xx vv = kernelInt L (fun yy => fderiv ℝ GG yy vv) xx := by
  rw [(hasFDerivAt_kernelInt L hG hc xx).fderiv, kernelIntDerivCLM_apply]

private lemma contDiff_one_kernelInt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    (L : F →L[ℝ] E3 →L[ℝ] E3) {GG : E3 → F} (hG : ContDiff ℝ ∞ GG) (hc : HasCompactSupport GG) :
    ContDiff ℝ 1 (kernelInt L GG) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun xx => (hasFDerivAt_kernelInt L hG hc xx).differentiableAt, ?_⟩
  have hfderiv_eq : fderiv ℝ (kernelInt L GG) = kernelIntDerivCLM L hG hc := by
    funext xx
    apply ContinuousLinearMap.ext
    intro vv
    exact fderiv_kernelInt L hG hc xx vv
  rw [hfderiv_eq, Metric.continuous_iff]
  intro x0 ε hε
  obtain ⟨R, _, hR⟩ := exists_radius_of_hasCompactSupport hc
  obtain ⟨M2, hM20, hlip⟩ := exists_fderiv_lipschitz hG hc
  let Rbig := ‖x0‖ + R + 3
  have hRbig : 0 < Rbig := by linarith [norm_nonneg x0]
  let Iball : ℝ := ∫ z in Metric.closedBall (0 : E3) Rbig, (‖z‖ ^ 2)⁻¹
  have hIball_nn : 0 ≤ Iball := integral_nonneg fun z => by positivity
  let Clip : ℝ := (4 * Real.pi)⁻¹ * (‖L‖ * M2 * Iball)
  have hClip0 : 0 ≤ Clip := by positivity
  let δ : ℝ := min 1 (ε / (Clip + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  refine ⟨δ, hδ, fun x hx => ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hx1 : ‖x - x0‖ < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : ‖x - x0‖ < ε / (Clip + 1) := lt_of_lt_of_le hx (min_le_right _ _)
  have hop : ‖kernelIntDerivCLM L hG hc x - kernelIntDerivCLM L hG hc x0‖ ≤ Clip * ‖x - x0‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro vv
    have h1 := integrable_kernelInt_sub L
      ((continuous_fderiv_top hG).clm_apply continuous_const)
      (hasCompactSupport_fderiv_apply hc vv) x
    have h0 := integrable_kernelInt_sub L
      ((continuous_fderiv_top hG).clm_apply continuous_const)
      (hasCompactSupport_fderiv_apply hc vv) x0
    have hdiff : (kernelIntDerivCLM L hG hc x - kernelIntDerivCLM L hG hc x0) vv =
        (4 * Real.pi)⁻¹ • ∫ z, (‖z‖ ^ 3)⁻¹ •
          L ((fderiv ℝ GG (x - z) - fderiv ℝ GG (x0 - z)) vv) z := by
      simp only [clm_sub_apply, kernelIntDerivCLM_apply]
      rw [kernelInt_eq_sub, kernelInt_eq_sub, ← smul_sub, ← integral_sub h1 h0]
      congr 1; congr 1; funext z
      simp only [clm_sub_apply, map_sub, smul_sub]
    have hdom : Integrable
        ((Metric.closedBall (0 : E3) Rbig).indicator
          (fun z => ‖L‖ * (M2 * ‖x - x0‖ * ‖vv‖) * (‖z‖ ^ 2)⁻¹)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).2
        ((integrableOn_inv_norm_sq_closedBall Rbig hRbig).const_mul
          (‖L‖ * (M2 * ‖x - x0‖ * ‖vv‖)))
    have hpt : ∀ z : E3, ‖(‖z‖ ^ 3)⁻¹ •
        L ((fderiv ℝ GG (x - z) - fderiv ℝ GG (x0 - z)) vv) z‖ ≤
        (Metric.closedBall (0 : E3) Rbig).indicator
          (fun z => ‖L‖ * (M2 * ‖x - x0‖ * ‖vv‖) * (‖z‖ ^ 2)⁻¹) z := by
      intro z
      by_cases hz : z ∈ Metric.closedBall (0 : E3) Rbig
      · rw [Set.indicator_of_mem hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hstep : ‖(fderiv ℝ GG (x - z) - fderiv ℝ GG (x0 - z)) vv‖ ≤
            M2 * ‖x - x0‖ * ‖vv‖ := by
          have heq : x - z = (x0 - z) + (x - x0) := by abel
          rw [heq]
          exact ((fderiv ℝ GG ((x0 - z) + (x - x0)) - fderiv ℝ GG (x0 - z)).le_opNorm vv).trans
            (mul_le_mul_of_nonneg_right (hlip (x0 - z) (x - x0)) (norm_nonneg vv))
        have hL : ‖L ((fderiv ℝ GG (x - z) - fderiv ℝ GG (x0 - z)) vv) z‖ ≤
            ‖L‖ * (M2 * ‖x - x0‖ * ‖vv‖) * ‖z‖ :=
          le_trans ((L _).le_opNorm z)
            (mul_le_mul_of_nonneg_right
              ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hstep (norm_nonneg L)))
              (norm_nonneg z))
        have hle1 : (‖z‖ ^ 3)⁻¹ * ‖L ((fderiv ℝ GG (x - z) - fderiv ℝ GG (x0 - z)) vv) z‖ ≤
            (‖z‖ ^ 3)⁻¹ * (‖L‖ * (M2 * ‖x - x0‖ * ‖vv‖) * ‖z‖) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
        refine hle1.trans ?_
        by_cases hz0 : ‖z‖ = 0
        · simp [hz0]
        · have heq : (‖z‖ ^ 3)⁻¹ * (‖L‖ * (M2 * ‖x - x0‖ * ‖vv‖) * ‖z‖) =
              ‖L‖ * (M2 * ‖x - x0‖ * ‖vv‖) * (‖z‖ ^ 2)⁻¹ := by field_simp [hz0]
          exact heq.le
      · rw [Set.indicator_of_notMem hz]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
        have hx0z : R + 2 ≤ ‖x0 - z‖ := by
          have htri := norm_sub_norm_le z x0
          rw [norm_sub_rev] at htri
          linarith
        have hxz : R + 1 ≤ ‖x - z‖ := by
          have heq : x - z = (x0 - z) + (x - x0) := by abel
          have htri := norm_sub_norm_le (x0 - z) (-(x - x0))
          rw [sub_neg_eq_add, norm_neg, ← heq] at htri
          linarith
        have hf1 : fderiv ℝ GG (x - z) = 0 := fderiv_eq_zero_of_radius hR hxz
        have hf0 : fderiv ℝ GG (x0 - z) = 0 := fderiv_eq_zero_of_radius hR (by linarith)
        simp [hf1, hf0]
    have hint_diff : Integrable (fun z : E3 => (‖z‖ ^ 3)⁻¹ •
        L ((fderiv ℝ GG (x - z) - fderiv ℝ GG (x0 - z)) vv) z) volume := by
      have heq : (fun z : E3 => (‖z‖ ^ 3)⁻¹ •
          L ((fderiv ℝ GG (x - z) - fderiv ℝ GG (x0 - z)) vv) z) =
          fun z => (‖z‖ ^ 3)⁻¹ • L (fderiv ℝ GG (x - z) vv) z -
            (‖z‖ ^ 3)⁻¹ • L (fderiv ℝ GG (x0 - z) vv) z := by
        funext z; simp only [clm_sub_apply, map_sub, smul_sub]
      rw [heq]
      exact integrable_sub_fun h1 h0
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hint_le : ‖∫ z, (‖z‖ ^ 3)⁻¹ •
        L ((fderiv ℝ GG (x - z) - fderiv ℝ GG (x0 - z)) vv) z‖ ≤
        ‖L‖ * (M2 * ‖x - x0‖ * ‖vv‖) * Iball := by
      calc ‖∫ z, (‖z‖ ^ 3)⁻¹ •
            L ((fderiv ℝ GG (x - z) - fderiv ℝ GG (x0 - z)) vv) z‖
          ≤ ∫ z, ‖(‖z‖ ^ 3)⁻¹ •
            L ((fderiv ℝ GG (x - z) - fderiv ℝ GG (x0 - z)) vv) z‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z, (Metric.closedBall (0 : E3) Rbig).indicator
              (fun z => ‖L‖ * (M2 * ‖x - x0‖ * ‖vv‖) * (‖z‖ ^ 2)⁻¹) z :=
            integral_mono hint_diff.norm hdom hpt
        _ = ∫ z in Metric.closedBall (0 : E3) Rbig,
              ‖L‖ * (M2 * ‖x - x0‖ * ‖vv‖) * (‖z‖ ^ 2)⁻¹ :=
            integral_indicator measurableSet_closedBall
        _ = ‖L‖ * (M2 * ‖x - x0‖ * ‖vv‖) * Iball := integral_const_mul _ _
    calc (4 * Real.pi)⁻¹ * ‖∫ z, (‖z‖ ^ 3)⁻¹ •
          L ((fderiv ℝ GG (x - z) - fderiv ℝ GG (x0 - z)) vv) z‖
        ≤ (4 * Real.pi)⁻¹ * (‖L‖ * (M2 * ‖x - x0‖ * ‖vv‖) * Iball) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = Clip * ‖x - x0‖ * ‖vv‖ := by simp only [Clip]; ring
  have hlt : Clip * ‖x - x0‖ < ε := by
    rw [lt_div_iff₀ (by linarith)] at hx2
    nlinarith [norm_nonneg (x - x0)]
  exact lt_of_le_of_lt hop hlt

/-! ### Theorems 4, 5, 6, 7, 8 -/

/-- The Biot–Savart field of a smooth compactly supported field is continuously differentiable. -/
theorem contDiff_biotSavart {KK : E3 → E3} (hK : ContDiff ℝ ∞ KK) (hc : HasCompactSupport KK) :
    ContDiff ℝ 1 (biotSavart KK) :=
  contDiff_one_kernelInt crossCLM hK hc

/-- Derivatives fall on the field: `∂_v (T K) = T (∂_v K)`. -/
theorem fderiv_biotSavart {KK : E3 → E3} (hK : ContDiff ℝ ∞ KK) (hc : HasCompactSupport KK)
    (xx vv : E3) :
    fderiv ℝ (biotSavart KK) xx vv = biotSavart (fun yy => fderiv ℝ KK yy vv) xx :=
  fderiv_kernelInt crossCLM hK hc xx vv

/-- Decay: `|T K (x)| ≤ C / (1 + |x|)²`. -/
theorem exists_biotSavart_decay {KK : E3 → E3} (hK : Continuous KK) (hc : HasCompactSupport KK) :
    ∃ CC : ℝ, ∀ xx, ‖biotSavart KK xx‖ ≤ CC / (1 + ‖xx‖) ^ 2 :=
  exists_kernelInt_decay crossCLM hK hc

theorem memLp_six_biotSavart {KK : E3 → E3} (hK : ContDiff ℝ ∞ KK) (hc : HasCompactSupport KK)
    (ii : Fin 3) : MemLp (fun xx => biotSavart KK xx ii) 6 volume := by
  have hb_cont : Continuous (fun xx => biotSavart KK xx ii) :=
    (continuous_coord ii).comp (contDiff_biotSavart hK hc).continuous
  obtain ⟨C, hC⟩ := exists_biotSavart_decay hK.continuous hc
  have hdecay : ∃ C' : ℝ, ∀ xx, ‖biotSavart KK xx ii‖ ≤ C' / (1 + ‖xx‖) ^ 2 :=
    ⟨C, fun xx => by
      rw [Real.norm_eq_abs]
      exact (abs_apply_le_norm (biotSavart KK xx) ii).trans (hC xx)⟩
  exact memLp_of_decay (p := 6) (by omega) hb_cont.aestronglyMeasurable hdecay

theorem memLp_two_gradient_biotSavart {KK : E3 → E3} (hK : ContDiff ℝ ∞ KK)
    (hc : HasCompactSupport KK) (ii : Fin 3) :
    MemLp (∇ fun xx => biotSavart KK xx ii) 2 volume := by
  have hb1 : ContDiff ℝ 1 (biotSavart KK) := contDiff_biotSavart hK hc
  have hb_diff : Differentiable ℝ (biotSavart KK) := hb1.differentiable one_ne_zero
  have hbi1 : ContDiff ℝ 1 (fun xx => biotSavart KK xx ii) := by
    have hev : (fun xx => biotSavart KK xx ii) = (innerSL ℝ (basisVec ii)) ∘ biotSavart KK := by
      ext xx; exact (inner_basisVec_left ii _).symm
    rw [hev]
    exact ((innerSL ℝ (basisVec ii)).contDiff (n := 1)).comp hb1
  have hgrad_cont : Continuous (∇ fun xx => biotSavart KK xx ii) := continuous_gradient hbi1
  have hdec : ∀ jj : Fin 3, ∃ C : ℝ, ∀ xx,
      ‖biotSavart (fun yy => fderiv ℝ KK yy (basisVec jj)) xx‖ ≤ C / (1 + ‖xx‖) ^ 2 := fun jj =>
    exists_biotSavart_decay
      ((continuous_fderiv_top hK).clm_apply continuous_const)
      (hasCompactSupport_fderiv_apply hc (basisVec jj))
  obtain ⟨C0, hC0⟩ := hdec 0
  obtain ⟨C1, hC1⟩ := hdec 1
  obtain ⟨C2, hC2⟩ := hdec 2
  have hdecay : ∃ C : ℝ, ∀ xx, ‖∇ (fun yy => biotSavart KK yy ii) xx‖ ≤ C / (1 + ‖xx‖) ^ 2 := by
    refine ⟨C0 + C1 + C2, fun xx => ?_⟩
    have h0 : |(∇ (fun yy => biotSavart KK yy ii) xx) 0| ≤ C0 / (1 + ‖xx‖) ^ 2 := by
      rw [gradient_coord_apply hb_diff ii 0 xx, fderiv_biotSavart hK hc xx (basisVec 0)]
      exact (abs_apply_le_norm _ ii).trans (hC0 xx)
    have h1 : |(∇ (fun yy => biotSavart KK yy ii) xx) 1| ≤ C1 / (1 + ‖xx‖) ^ 2 := by
      rw [gradient_coord_apply hb_diff ii 1 xx, fderiv_biotSavart hK hc xx (basisVec 1)]
      exact (abs_apply_le_norm _ ii).trans (hC1 xx)
    have h2 : |(∇ (fun yy => biotSavart KK yy ii) xx) 2| ≤ C2 / (1 + ‖xx‖) ^ 2 := by
      rw [gradient_coord_apply hb_diff ii 2 xx, fderiv_biotSavart hK hc xx (basisVec 2)]
      exact (abs_apply_le_norm _ ii).trans (hC2 xx)
    calc ‖∇ (fun yy => biotSavart KK yy ii) xx‖
        ≤ |(∇ (fun yy => biotSavart KK yy ii) xx) 0| +
          |(∇ (fun yy => biotSavart KK yy ii) xx) 1| +
          |(∇ (fun yy => biotSavart KK yy ii) xx) 2| := norm_le_sum_abs _
      _ ≤ C0 / (1 + ‖xx‖) ^ 2 + C1 / (1 + ‖xx‖) ^ 2 + C2 / (1 + ‖xx‖) ^ 2 := by linarith
      _ = (C0 + C1 + C2) / (1 + ‖xx‖) ^ 2 := by ring
  exact memLp_of_decay (p := 2) (by omega) hgrad_cont.aestronglyMeasurable hdecay

/-! ### Integration by parts, vector identities, and Theorem 9 -/

private def divVec (FF : E3 → E3) (xx : E3) : ℝ :=
  (fderiv ℝ FF xx (basisVec 0)) 0 + (fderiv ℝ FF xx (basisVec 1)) 1 +
    (fderiv ℝ FF xx (basisVec 2)) 2

private lemma integral_fderiv_eq_zero_of_decay {h : E3 → ℝ} (hh : ContDiff ℝ 1 h)
    (jj : Fin 3) (h_decay : ∃ C : ℝ, ∀ x, |h x| ≤ C / (1 + ‖x‖) ^ 4)
    (h_int : Integrable (fun x => fderiv ℝ h x (basisVec jj)) volume) :
    ∫ x, fderiv ℝ h x (basisVec jj) = 0 := by
  obtain ⟨C, hC⟩ := h_decay
  have hh_int : Integrable h volume := by
    refine ((integrable_one_add_norm_inv_pow 4 le_rfl).const_mul (max C 0)).mono'
      hh.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, ← div_eq_mul_inv]
    exact (hC x).trans (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
  have hres := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : E3 => (1 : ℝ)) (g := h) (v := basisVec jj)
    (by simp)
    (by simpa using h_int)
    (by simpa using hh_int)
    (fun _ _ => differentiableAt_const (1 : ℝ))
    (fun x _ => hh.differentiable one_ne_zero x)
  simpa using hres

private lemma fderiv_comm_of_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E3 → F} (hg : ContDiff ℝ ∞ g) (x v1 v2 : E3) :
    fderiv ℝ (fun y => fderiv ℝ g y v1) x v2 = fderiv ℝ (fun y => fderiv ℝ g y v2) x v1 := by
  have hstep : ∀ v w : E3,
      fderiv ℝ (fun y => fderiv ℝ g y v) x w = fderiv ℝ (fderiv ℝ g) x w v := by
    intro v w
    let ev : (E3 →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
    have heq : (fun y => fderiv ℝ g y v) = ev ∘ fderiv ℝ g := rfl
    have hd : HasFDerivAt (ev ∘ fderiv ℝ g) (ev.comp (fderiv ℝ (fderiv ℝ g) x)) x :=
      ev.hasFDerivAt.comp x
        ((differentiable_of_contDiff (contDiff_fderiv_top hg) x).hasFDerivAt)
    rw [heq, hd.fderiv]
    rfl
  rw [hstep v1 v2, hstep v2 v1]
  apply second_derivative_symmetric
    (fun y => (differentiable_of_contDiff hg y).hasFDerivAt)
    ((differentiable_of_contDiff (contDiff_fderiv_top hg) x).hasFDerivAt)

private lemma integrable_mul_of_decay {f g : E3 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hdf : ∃ C1 : ℝ, ∀ x, |f x| ≤ C1 / (1 + ‖x‖) ^ 2)
    (hdg : ∃ C2 : ℝ, ∀ x, |g x| ≤ C2 / (1 + ‖x‖) ^ 2) :
    Integrable (fun x => f x * g x) volume := by
  obtain ⟨C1, hC1⟩ := hdf
  obtain ⟨C2, hC2⟩ := hdg
  let M1 := max C1 0
  let M2 := max C2 0
  have hM10 : 0 ≤ M1 := le_max_right _ _
  have hM20 : 0 ≤ M2 := le_max_right _ _
  refine ((integrable_one_add_norm_inv_pow 4 le_rfl).const_mul (M1 * M2)).mono'
    (hf.mul hg).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |f x| ≤ M1 / (1 + ‖x‖) ^ 2 :=
    (hC1 x).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have h2 : |g x| ≤ M2 / (1 + ‖x‖) ^ 2 :=
    (hC2 x).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  calc |f x| * |g x|
      ≤ (M1 / (1 + ‖x‖) ^ 2) * (M2 / (1 + ‖x‖) ^ 2) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = M1 * M2 * ((1 + ‖x‖) ^ 4)⁻¹ := by
        rw [div_mul_div_comm, div_eq_mul_inv]
        congr 1; congr 1; ring

private lemma integral_ibp_of_decay {f g : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (jj : Fin 3)
    (hdf : ∃ C : ℝ, ∀ x, |f x| ≤ C / (1 + ‖x‖) ^ 2)
    (hdg : ∃ C : ℝ, ∀ x, |g x| ≤ C / (1 + ‖x‖) ^ 2)
    (hdf' : ∃ C : ℝ, ∀ x, |fderiv ℝ f x (basisVec jj)| ≤ C / (1 + ‖x‖) ^ 2)
    (hdg' : ∃ C : ℝ, ∀ x, |fderiv ℝ g x (basisVec jj)| ≤ C / (1 + ‖x‖) ^ 2) :
    ∫ x, fderiv ℝ f x (basisVec jj) * g x = -∫ x, f x * fderiv ℝ g x (basisVec jj) := by
  have hf'_cont : Continuous (fun x => fderiv ℝ f x (basisVec jj)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg'_cont : Continuous (fun x => fderiv ℝ g x (basisVec jj)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint1 : Integrable (fun x => fderiv ℝ f x (basisVec jj) * g x) volume :=
    integrable_mul_of_decay hf'_cont hg.continuous hdf' hdg
  have hint2 : Integrable (fun x => f x * fderiv ℝ g x (basisVec jj)) volume :=
    integrable_mul_of_decay hf.continuous hg'_cont hdf hdg'
  have hprod_deriv : ∀ x : E3,
      fderiv ℝ (fun y => f y * g y) x (basisVec jj) =
        fderiv ℝ f x (basisVec jj) * g x + f x * fderiv ℝ g x (basisVec jj) := by
    intro x
    have hd := ((hf.differentiable one_ne_zero x).hasFDerivAt).fun_mul
      ((hg.differentiable one_ne_zero x).hasFDerivAt)
    rw [hd.fderiv]
    simp only [clm_add_apply, clm_smul_apply, smul_eq_mul]
    ring
  have hfg_decay : ∃ C : ℝ, ∀ x, |f x * g x| ≤ C / (1 + ‖x‖) ^ 4 := by
    obtain ⟨C1, hC1⟩ := hdf
    obtain ⟨C2, hC2⟩ := hdg
    refine ⟨max C1 0 * max C2 0, fun x => ?_⟩
    rw [abs_mul]
    have h1 : |f x| ≤ max C1 0 / (1 + ‖x‖) ^ 2 :=
      (hC1 x).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    have h2 : |g x| ≤ max C2 0 / (1 + ‖x‖) ^ 2 :=
      (hC2 x).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    calc |f x| * |g x|
        ≤ (max C1 0 / (1 + ‖x‖) ^ 2) * (max C2 0 / (1 + ‖x‖) ^ 2) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = max C1 0 * max C2 0 / (1 + ‖x‖) ^ 4 := by
          rw [div_mul_div_comm]
          congr 1; ring
  have h0 : ∫ x, fderiv ℝ (fun y => f y * g y) x (basisVec jj) = 0 := by
    refine integral_fderiv_eq_zero_of_decay (hf.mul hg) jj hfg_decay ?_
    simpa only [hprod_deriv] using integrable_add_fun hint1 hint2
  have hsum : (∫ x, fderiv ℝ f x (basisVec jj) * g x) +
      (∫ x, f x * fderiv ℝ g x (basisVec jj)) = 0 := by
    rw [← integral_add hint1 hint2]
    simpa only [← hprod_deriv] using h0
  linarith

private lemma divVec_biotSavart_eq_zero {KK : E3 → E3} (hK : ContDiff ℝ ∞ KK)
    (hc : HasCompactSupport KK) (xx : E3) : divVec (biotSavart KK) xx = 0 := by
  have hK_diff : Differentiable ℝ KK := differentiable_of_contDiff hK
  have hK_p_int : ∀ jj : Fin 3, Integrable
      (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ • cross (fderiv ℝ KK (xx - zz) (basisVec jj)) zz) volume :=
    fun jj => integrable_kernelInt_sub crossCLM
      ((continuous_fderiv_top hK).clm_apply continuous_const)
      (hasCompactSupport_fderiv_apply hc (basisVec jj)) xx
  have hcoord : ∀ jj : Fin 3,
      (fderiv ℝ (biotSavart KK) xx (basisVec jj)) jj =
        (4 * Real.pi)⁻¹ * ∫ zz, (‖zz‖ ^ 3)⁻¹ *
          (cross (fderiv ℝ KK (xx - zz) (basisVec jj)) zz) jj := by
    intro jj
    rw [fderiv_biotSavart hK hc xx (basisVec jj), biotSavart_eq_kernelInt, kernelInt_eq_sub,
      PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [← inner_basisVec_left jj]
    change (innerSL ℝ (basisVec jj)) _ = _
    simp_rw [crossCLM_apply]
    rw [← (innerSL ℝ (basisVec jj)).integral_comp_comm (hK_p_int jj)]
    congr 1; ext zz
    simp only [innerSL_apply_apply, real_inner_smul_right, inner_basisVec_left]
  have hint_c : ∀ jj : Fin 3, Integrable
      (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ * (cross (fderiv ℝ KK (xx - zz) (basisVec jj)) zz) jj) volume := by
    intro jj
    have heq : (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ * (cross (fderiv ℝ KK (xx - zz) (basisVec jj)) zz) jj) =
        fun zz => (innerSL ℝ (basisVec jj))
          ((‖zz‖ ^ 3)⁻¹ • cross (fderiv ℝ KK (xx - zz) (basisVec jj)) zz) := by
      ext zz
      simp only [innerSL_apply_apply, real_inner_smul_right, inner_basisVec_left]
    rw [heq]
    exact (innerSL ℝ (basisVec jj)).integrable_comp (hK_p_int jj)
  have hgrad_int : ∀ ii : Fin 3, Integrable
      (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ • cross (∇ (fun yy => KK yy ii) (xx - zz)) zz) volume := by
    intro ii
    have hKi : ContDiff ℝ ∞ (fun yy => KK yy ii) := contDiff_coord hK ii
    exact integrable_kernelInt_sub crossCLM
      (continuous_gradient (contDiff_one_of_top hKi))
      (hasCompactSupport_gradient (hasCompactSupport_coord hc ii)) xx
  have hgrad_c : ∀ ii : Fin 3, Integrable
      (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ * (cross (∇ (fun yy => KK yy ii) (xx - zz)) zz) ii) volume := by
    intro ii
    have heq : (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ * (cross (∇ (fun yy => KK yy ii) (xx - zz)) zz) ii) =
        fun zz => (innerSL ℝ (basisVec ii))
          ((‖zz‖ ^ 3)⁻¹ • cross (∇ (fun yy => KK yy ii) (xx - zz)) zz) := by
      ext zz
      simp only [innerSL_apply_apply, real_inner_smul_right, inner_basisVec_left]
    rw [heq]
    exact (innerSL ℝ (basisVec ii)).integrable_comp (hgrad_int ii)
  have hpt : ∀ zz : E3,
      (‖zz‖ ^ 3)⁻¹ * (cross (fderiv ℝ KK (xx - zz) (basisVec 0)) zz) 0 +
      (‖zz‖ ^ 3)⁻¹ * (cross (fderiv ℝ KK (xx - zz) (basisVec 1)) zz) 1 +
      (‖zz‖ ^ 3)⁻¹ * (cross (fderiv ℝ KK (xx - zz) (basisVec 2)) zz) 2 =
      -(((‖zz‖ ^ 3)⁻¹ * (cross (∇ (fun yy => KK yy 0) (xx - zz)) zz) 0) +
        ((‖zz‖ ^ 3)⁻¹ * (cross (∇ (fun yy => KK yy 1) (xx - zz)) zz) 1) +
        ((‖zz‖ ^ 3)⁻¹ * (cross (∇ (fun yy => KK yy 2) (xx - zz)) zz) 2)) := by
    intro zz
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two,
      gradient_coord_apply hK_diff]
    ring
  have hzero_i : ∀ ii : Fin 3,
      ∫ zz, (‖zz‖ ^ 3)⁻¹ * (cross (∇ (fun yy => KK yy ii) (xx - zz)) zz) ii = 0 := by
    intro ii
    have hKi : ContDiff ℝ ∞ (fun yy => KK yy ii) := contDiff_coord hK ii
    have h0 := integral_cross_gradient_kernel (contDiff_one_of_top hKi)
      (hasCompactSupport_coord hc ii) xx
    have hcomp := (innerSL ℝ (basisVec ii)).integral_comp_comm (hgrad_int ii)
    rw [h0, map_zero] at hcomp
    simpa only [innerSL_apply_apply, real_inner_smul_right, inner_basisVec_left] using hcomp
  unfold divVec
  rw [hcoord 0, hcoord 1, hcoord 2]
  have hsum :
      (∫ zz, (‖zz‖ ^ 3)⁻¹ * (cross (fderiv ℝ KK (xx - zz) (basisVec 0)) zz) 0) +
      (∫ zz, (‖zz‖ ^ 3)⁻¹ * (cross (fderiv ℝ KK (xx - zz) (basisVec 1)) zz) 1) +
      (∫ zz, (‖zz‖ ^ 3)⁻¹ * (cross (fderiv ℝ KK (xx - zz) (basisVec 2)) zz) 2) = 0 := by
    rw [← integral_add (hint_c 0) (hint_c 1),
      ← integral_add (integrable_add_fun (hint_c 0) (hint_c 1)) (hint_c 2)]
    simp_rw [hpt]
    rw [integral_neg, integral_add (integrable_add_fun (hgrad_c 0) (hgrad_c 1)) (hgrad_c 2),
      integral_add (hgrad_c 0) (hgrad_c 1), hzero_i 0, hzero_i 1, hzero_i 2]
    ring
  rw [← mul_add, ← mul_add, hsum, mul_zero]

private lemma curl_biotSavart_eq {KK : E3 → E3} (hK : ContDiff ℝ ∞ KK)
    (hc : HasCompactSupport KK) (xx : E3) :
    curl (biotSavart KK) xx = KK xx - kernelInt smulCLM (divVec KK) xx := by
  have hK_diff : Differentiable ℝ KK := differentiable_of_contDiff hK
  have hdiv_cont : Continuous (divVec KK) := by
    unfold divVec
    have hc_p : ∀ j : Fin 3, Continuous (fun x => (fderiv ℝ KK x (basisVec j)) j) := fun j =>
      (continuous_coord j).comp ((continuous_fderiv_top hK).clm_apply continuous_const)
    exact ((hc_p 0).add (hc_p 1)).add (hc_p 2)
  have hdiv_cs : HasCompactSupport (divVec KK) := by
    obtain ⟨R, _, hR⟩ := exists_radius_of_hasCompactSupport hc
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (R + 1)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push_neg at hgt
    have hf0 : fderiv ℝ KK x = 0 := fderiv_eq_zero_of_radius hR hgt.le
    exact hx (by simp [divVec, hf0])
  have hK_p_int : ∀ jj : Fin 3, Integrable
      (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ • cross (fderiv ℝ KK (xx - zz) (basisVec jj)) zz) volume :=
    fun jj => integrable_kernelInt_sub crossCLM
      ((continuous_fderiv_top hK).clm_apply continuous_const)
      (hasCompactSupport_fderiv_apply hc (basisVec jj)) xx
  have hV_int : Integrable (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ • (divVec KK (xx - zz)) • zz) volume :=
    integrable_kernelInt_sub smulCLM hdiv_cont hdiv_cs xx
  have hcoord : ∀ jj ii : Fin 3,
      (fderiv ℝ (biotSavart KK) xx (basisVec jj)) ii =
        (4 * Real.pi)⁻¹ * ∫ zz, (‖zz‖ ^ 3)⁻¹ *
          (cross (fderiv ℝ KK (xx - zz) (basisVec jj)) zz) ii := by
    intro jj ii
    rw [fderiv_biotSavart hK hc xx (basisVec jj), biotSavart_eq_kernelInt, kernelInt_eq_sub,
      PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [← inner_basisVec_left ii]
    change (innerSL ℝ (basisVec ii)) _ = _
    simp_rw [crossCLM_apply]
    rw [← (innerSL ℝ (basisVec ii)).integral_comp_comm (hK_p_int jj)]
    congr 1; ext zz
    simp only [innerSL_apply_apply, real_inner_smul_right, inner_basisVec_left]
  have hint_c : ∀ jj ii : Fin 3, Integrable
      (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ * (cross (fderiv ℝ KK (xx - zz) (basisVec jj)) zz) ii) volume := by
    intro jj ii
    have heq : (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ * (cross (fderiv ℝ KK (xx - zz) (basisVec jj)) zz) ii) =
        fun zz => (innerSL ℝ (basisVec ii))
          ((‖zz‖ ^ 3)⁻¹ • cross (fderiv ℝ KK (xx - zz) (basisVec jj)) zz) := by
      ext zz
      simp only [innerSL_apply_apply, real_inner_smul_right, inner_basisVec_left]
    rw [heq]
    exact (innerSL ℝ (basisVec ii)).integrable_comp (hK_p_int jj)
  have hV_coord : ∀ ii : Fin 3,
      kernelInt smulCLM (divVec KK) xx ii =
        (4 * Real.pi)⁻¹ * ∫ zz, (‖zz‖ ^ 3)⁻¹ * (divVec KK (xx - zz) * zz ii) := by
    intro ii
    rw [kernelInt_eq_sub, PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [← inner_basisVec_left ii]
    change (innerSL ℝ (basisVec ii)) _ = _
    simp_rw [smulCLM_apply]
    rw [← (innerSL ℝ (basisVec ii)).integral_comp_comm hV_int]
    congr 1; ext zz
    simp only [innerSL_apply_apply, real_inner_smul_right, inner_basisVec_left,
      PiLp.smul_apply, smul_eq_mul]
  have hV_c_int : ∀ ii : Fin 3, Integrable
      (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ * (divVec KK (xx - zz) * zz ii)) volume := by
    intro ii
    have heq : (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ * (divVec KK (xx - zz) * zz ii)) =
        fun zz => (innerSL ℝ (basisVec ii))
          ((‖zz‖ ^ 3)⁻¹ • (divVec KK (xx - zz)) • zz) := by
      ext zz
      simp only [innerSL_apply_apply, real_inner_smul_right, inner_basisVec_left,
        PiLp.smul_apply, smul_eq_mul]
    rw [heq]
    exact (innerSL ℝ (basisVec ii)).integrable_comp hV_int
  have hgrad_rec : ∀ ii : Fin 3,
      (4 * Real.pi)⁻¹ * ∫ zz, (‖zz‖ ^ 3)⁻¹ * ⟪∇ (fun yy => KK yy ii) (xx - zz), zz⟫ = KK xx ii := by
    intro ii
    have hKi : ContDiff ℝ ∞ (fun yy => KK yy ii) := contDiff_coord hK ii
    rw [integral_gradient_kernel (contDiff_one_of_top hKi) (hasCompactSupport_coord hc ii) xx]
    field_simp [Real.pi_ne_zero]
  have hgrad_int : ∀ ii : Fin 3, Integrable
      (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ * ⟪∇ (fun yy => KK yy ii) (xx - zz), zz⟫) volume := by
    intro ii
    have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
    rcases hii with rfl | rfl | rfl
    · have heq : (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ * ⟪∇ (fun yy => KK yy 0) (xx - zz), zz⟫) =
          fun zz => ((‖zz‖ ^ 3)⁻¹ * (cross (fderiv ℝ KK (xx - zz) (basisVec 1)) zz) 2 -
            (‖zz‖ ^ 3)⁻¹ * (cross (fderiv ℝ KK (xx - zz) (basisVec 2)) zz) 1) +
            (‖zz‖ ^ 3)⁻¹ * (divVec KK (xx - zz) * zz 0) := by
        ext zz
        simp only [inner_eq_sum, cross_apply_zero, cross_apply_one, cross_apply_two,
          gradient_coord_apply hK_diff, divVec]
        ring
      rw [heq]
      exact integrable_add_fun (integrable_sub_fun (hint_c 1 2) (hint_c 2 1)) (hV_c_int 0)
    · have heq : (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ * ⟪∇ (fun yy => KK yy 1) (xx - zz), zz⟫) =
          fun zz => ((‖zz‖ ^ 3)⁻¹ * (cross (fderiv ℝ KK (xx - zz) (basisVec 2)) zz) 0 -
            (‖zz‖ ^ 3)⁻¹ * (cross (fderiv ℝ KK (xx - zz) (basisVec 0)) zz) 2) +
            (‖zz‖ ^ 3)⁻¹ * (divVec KK (xx - zz) * zz 1) := by
        ext zz
        simp only [inner_eq_sum, cross_apply_zero, cross_apply_one, cross_apply_two,
          gradient_coord_apply hK_diff, divVec]
        ring
      rw [heq]
      exact integrable_add_fun (integrable_sub_fun (hint_c 2 0) (hint_c 0 2)) (hV_c_int 1)
    · have heq : (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ * ⟪∇ (fun yy => KK yy 2) (xx - zz), zz⟫) =
          fun zz => ((‖zz‖ ^ 3)⁻¹ * (cross (fderiv ℝ KK (xx - zz) (basisVec 0)) zz) 1 -
            (‖zz‖ ^ 3)⁻¹ * (cross (fderiv ℝ KK (xx - zz) (basisVec 1)) zz) 0) +
            (‖zz‖ ^ 3)⁻¹ * (divVec KK (xx - zz) * zz 2) := by
        ext zz
        simp only [inner_eq_sum, cross_apply_zero, cross_apply_one, cross_apply_two,
          gradient_coord_apply hK_diff, divVec]
        ring
      rw [heq]
      exact integrable_add_fun (integrable_sub_fun (hint_c 0 1) (hint_c 1 0)) (hV_c_int 2)
  ext ii
  rw [PiLp.sub_apply, hV_coord ii, ← hgrad_rec ii]
  have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
  rcases hii with rfl | rfl | rfl
  · simp only [curl, vec3_zero]
    rw [hcoord 1 2, hcoord 2 1, ← mul_sub, ← mul_sub]
    congr 1
    rw [← integral_sub (hint_c 1 2) (hint_c 2 1), ← integral_sub (hgrad_int 0) (hV_c_int 0)]
    congr 1; ext zz
    simp only [inner_eq_sum, cross_apply_zero, cross_apply_one, cross_apply_two,
      gradient_coord_apply hK_diff, divVec]
    ring
  · simp only [curl, vec3_one]
    rw [hcoord 2 0, hcoord 0 2, ← mul_sub, ← mul_sub]
    congr 1
    rw [← integral_sub (hint_c 2 0) (hint_c 0 2), ← integral_sub (hgrad_int 1) (hV_c_int 1)]
    congr 1; ext zz
    simp only [inner_eq_sum, cross_apply_zero, cross_apply_one, cross_apply_two,
      gradient_coord_apply hK_diff, divVec]
    ring
  · simp only [curl, vec3_two]
    rw [hcoord 0 1, hcoord 1 0, ← mul_sub, ← mul_sub]
    congr 1
    rw [← integral_sub (hint_c 0 1) (hint_c 1 0), ← integral_sub (hgrad_int 2) (hV_c_int 2)]
    congr 1; ext zz
    simp only [inner_eq_sum, cross_apply_zero, cross_apply_one, cross_apply_two,
      gradient_coord_apply hK_diff, divVec]
    ring

private lemma curl_vecPot_eq_zero {dd : E3 → ℝ} (hd : ContDiff ℝ ∞ dd)
    (hc : HasCompactSupport dd) (xx : E3) :
    curl (kernelInt smulCLM dd) xx = 0 := by
  have hp_int : ∀ jj : Fin 3, Integrable
      (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ • (fderiv ℝ dd (xx - zz) (basisVec jj)) • zz) volume :=
    fun jj => integrable_kernelInt_sub smulCLM
      ((continuous_fderiv_top hd).clm_apply continuous_const)
      (hasCompactSupport_fderiv_apply hc (basisVec jj)) xx
  have hcoord : ∀ jj ii : Fin 3,
      (fderiv ℝ (kernelInt smulCLM dd) xx (basisVec jj)) ii =
        (4 * Real.pi)⁻¹ * ∫ zz, (‖zz‖ ^ 3)⁻¹ * (fderiv ℝ dd (xx - zz) (basisVec jj) * zz ii) := by
    intro jj ii
    rw [fderiv_kernelInt smulCLM hd hc xx (basisVec jj), kernelInt_eq_sub,
      PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [← inner_basisVec_left ii]
    change (innerSL ℝ (basisVec ii)) _ = _
    simp_rw [smulCLM_apply]
    rw [← (innerSL ℝ (basisVec ii)).integral_comp_comm (hp_int jj)]
    congr 1; ext zz
    simp only [innerSL_apply_apply, real_inner_smul_right, inner_basisVec_left,
      PiLp.smul_apply, smul_eq_mul]
  have hint_c : ∀ jj ii : Fin 3, Integrable
      (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ * (fderiv ℝ dd (xx - zz) (basisVec jj) * zz ii)) volume := by
    intro jj ii
    have heq : (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ * (fderiv ℝ dd (xx - zz) (basisVec jj) * zz ii)) =
        fun zz => (innerSL ℝ (basisVec ii))
          ((‖zz‖ ^ 3)⁻¹ • (fderiv ℝ dd (xx - zz) (basisVec jj)) • zz) := by
      ext zz
      simp only [innerSL_apply_apply, real_inner_smul_right, inner_basisVec_left,
        PiLp.smul_apply, smul_eq_mul]
    rw [heq]
    exact (innerSL ℝ (basisVec ii)).integrable_comp (hp_int jj)
  have hcross_int : Integrable (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ • cross (∇ dd (xx - zz)) zz) volume :=
    integrable_kernelInt_sub crossCLM (continuous_gradient (contDiff_one_of_top hd))
      (hasCompactSupport_gradient hc) xx
  have hcross0 : ∀ ii : Fin 3,
      ∫ zz, (‖zz‖ ^ 3)⁻¹ * (cross (∇ dd (xx - zz)) zz) ii = 0 := by
    intro ii
    have h0 := integral_cross_gradient_kernel (contDiff_one_of_top hd) hc xx
    have hcomp := (innerSL ℝ (basisVec ii)).integral_comp_comm hcross_int
    rw [h0, map_zero] at hcomp
    simpa only [innerSL_apply_apply, real_inner_smul_right, inner_basisVec_left] using hcomp
  have hgd : ∀ zz jj, (∇ dd zz) jj = fderiv ℝ dd zz (basisVec jj) := fun zz jj => by
    rw [← inner_basisVec, inner_gradient_eq_fderiv]
  ext ii
  rw [PiLp.zero_apply]
  have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
  rcases hii with rfl | rfl | rfl
  · simp only [curl, vec3_zero]
    rw [hcoord 1 2, hcoord 2 1, ← mul_sub, ← integral_sub (hint_c 1 2) (hint_c 2 1)]
    have heq : (fun zz : E3 =>
        (‖zz‖ ^ 3)⁻¹ * (fderiv ℝ dd (xx - zz) (basisVec 1) * zz 2) -
        (‖zz‖ ^ 3)⁻¹ * (fderiv ℝ dd (xx - zz) (basisVec 2) * zz 1)) =
        fun zz => (‖zz‖ ^ 3)⁻¹ * (cross (∇ dd (xx - zz)) zz) 0 := by
      ext zz; simp only [cross_apply_zero, hgd]; ring
    rw [heq, hcross0 0, mul_zero]
  · simp only [curl, vec3_one]
    rw [hcoord 2 0, hcoord 0 2, ← mul_sub, ← integral_sub (hint_c 2 0) (hint_c 0 2)]
    have heq : (fun zz : E3 =>
        (‖zz‖ ^ 3)⁻¹ * (fderiv ℝ dd (xx - zz) (basisVec 2) * zz 0) -
        (‖zz‖ ^ 3)⁻¹ * (fderiv ℝ dd (xx - zz) (basisVec 0) * zz 2)) =
        fun zz => (‖zz‖ ^ 3)⁻¹ * (cross (∇ dd (xx - zz)) zz) 1 := by
      ext zz; simp only [cross_apply_one, hgd]; ring
    rw [heq, hcross0 1, mul_zero]
  · simp only [curl, vec3_two]
    rw [hcoord 0 1, hcoord 1 0, ← mul_sub, ← integral_sub (hint_c 0 1) (hint_c 1 0)]
    have heq : (fun zz : E3 =>
        (‖zz‖ ^ 3)⁻¹ * (fderiv ℝ dd (xx - zz) (basisVec 0) * zz 1) -
        (‖zz‖ ^ 3)⁻¹ * (fderiv ℝ dd (xx - zz) (basisVec 1) * zz 0)) =
        fun zz => (‖zz‖ ^ 3)⁻¹ * (cross (∇ dd (xx - zz)) zz) 2 := by
      ext zz; simp only [cross_apply_two, hgd]; ring
    rw [heq, hcross0 2, mul_zero]

/-- **The gradient bound** `‖∇ (T K)‖_{L²} ≤ ‖K‖_{L²}`, without any condition on the divergence of
`K`. -/
theorem gradient_biotSavart_le {KK : E3 → E3} (hK : ContDiff ℝ ∞ KK) (hc : HasCompactSupport KK) :
    ∑ ii, ∫ xx, ‖∇ (fun yy => biotSavart KK yy ii) xx‖ ^ 2 ≤ ∫ xx, ‖KK xx‖ ^ 2 := by
  let b : E3 → E3 := biotSavart KK
  let d : E3 → ℝ := divVec KK
  let V : E3 → E3 := kernelInt smulCLM d
  have hb1 : ContDiff ℝ 1 b := contDiff_biotSavart hK hc
  have hb_diff : Differentiable ℝ b := hb1.differentiable one_ne_zero
  have hd_smooth : ContDiff ℝ ∞ d := by
    have hK1 : ContDiff ℝ ∞ (fderiv ℝ KK) := contDiff_fderiv_top hK
    have hterm : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x => (fderiv ℝ KK x (basisVec j)) j) := fun j =>
      contDiff_coord (hK1.clm_apply contDiff_const) j
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  have hd_cs : HasCompactSupport d := by
    obtain ⟨R, _, hR⟩ := exists_radius_of_hasCompactSupport hc
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (R + 1)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push_neg at hgt
    have hf0 : fderiv ℝ KK x = 0 := fderiv_eq_zero_of_radius hR hgt.le
    exact hx (by simp [d, divVec, hf0])
  have hV1 : ContDiff ℝ 1 V := contDiff_one_kernelInt smulCLM hd_smooth hd_cs
  have hV_diff : Differentiable ℝ V := hV1.differentiable one_ne_zero
  -- Smoothness and compact support of first and second partial derivatives of KK
  have hK1 : ContDiff ℝ ∞ (fderiv ℝ KK) := contDiff_fderiv_top hK
  have hKp_smooth : ∀ j : Fin 3, ContDiff ℝ ∞ (fun y => fderiv ℝ KK y (basisVec j)) := fun j =>
    hK1.clm_apply contDiff_const
  have hKp_cs : ∀ j : Fin 3, HasCompactSupport (fun y => fderiv ℝ KK y (basisVec j)) := fun j =>
    hasCompactSupport_fderiv_apply hc (basisVec j)
  -- Partial derivatives of b and V are C¹ and decay as O((1+|x|)⁻²)
  have hbi1 : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => b x i) := fun i => by
    have hev : (fun x => b x i) = (innerSL ℝ (basisVec i)) ∘ b := by
      ext x; exact (inner_basisVec_left i _).symm
    rw [hev]; exact ((innerSL ℝ (basisVec i)).contDiff (n := 1)).comp hb1
  have hVi1 : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => V x i) := fun i => by
    have hev : (fun x => V x i) = (innerSL ℝ (basisVec i)) ∘ V := by
      ext x; exact (inner_basisVec_left i _).symm
    rw [hev]; exact ((innerSL ℝ (basisVec i)).contDiff (n := 1)).comp hV1
  have hbij1 : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => (fderiv ℝ b x (basisVec j)) i) := fun i j => by
    have heq : (fun x => (fderiv ℝ b x (basisVec j)) i) =
        (innerSL ℝ (basisVec i)) ∘ biotSavart (fun y => fderiv ℝ KK y (basisVec j)) := by
      ext x
      rw [Function.comp_apply, innerSL_apply_apply, inner_basisVec_left,
        fderiv_biotSavart hK hc x (basisVec j)]
    rw [heq]
    exact ((innerSL ℝ (basisVec i)).contDiff (n := 1)).comp
      (contDiff_biotSavart (hKp_smooth j) (hKp_cs j))
  have hb_dec : ∀ i : Fin 3, ∃ C : ℝ, ∀ x, |b x i| ≤ C / (1 + ‖x‖) ^ 2 := fun i => by
    obtain ⟨C, hC⟩ := exists_biotSavart_decay hK.continuous hc
    exact ⟨C, fun x => (abs_apply_le_norm (b x) i).trans (hC x)⟩
  have hV_dec : ∀ i : Fin 3, ∃ C : ℝ, ∀ x, |V x i| ≤ C / (1 + ‖x‖) ^ 2 := fun i => by
    obtain ⟨C, hC⟩ := exists_kernelInt_decay smulCLM hd_smooth.continuous hd_cs
    exact ⟨C, fun x => (abs_apply_le_norm (V x) i).trans (hC x)⟩
  have hbp_dec : ∀ i j : Fin 3,
      ∃ C : ℝ, ∀ x, |(fderiv ℝ b x (basisVec j)) i| ≤ C / (1 + ‖x‖) ^ 2 := fun i j => by
    obtain ⟨C, hC⟩ := exists_biotSavart_decay (hKp_smooth j).continuous (hKp_cs j)
    exact ⟨C, fun x => by
      rw [fderiv_biotSavart hK hc x (basisVec j)]
      exact (abs_apply_le_norm _ i).trans (hC x)⟩
  have hVp_dec : ∀ i j : Fin 3,
      ∃ C : ℝ, ∀ x, |(fderiv ℝ V x (basisVec j)) i| ≤ C / (1 + ‖x‖) ^ 2 := fun i j => by
    obtain ⟨C, hC⟩ := exists_kernelInt_decay smulCLM
      ((continuous_fderiv_top hd_smooth).clm_apply continuous_const)
      (hasCompactSupport_fderiv_apply hd_cs (basisVec j))
    exact ⟨C, fun x => by
      rw [fderiv_kernelInt smulCLM hd_smooth hd_cs x (basisVec j)]
      exact (abs_apply_le_norm _ i).trans (hC x)⟩
  have hbpp_eq : ∀ i j k : Fin 3, ∀ x : E3,
      fderiv ℝ (fun y => (fderiv ℝ b y (basisVec j)) i) x (basisVec k) =
        (biotSavart (fun z => fderiv ℝ (fun y => fderiv ℝ KK y (basisVec j)) z (basisVec k)) x) i := by
    intro i j k x
    have heq : (fun y => (fderiv ℝ b y (basisVec j)) i) =
        fun y => (biotSavart (fun z => fderiv ℝ KK z (basisVec j)) y) i := by
      ext y; rw [fderiv_biotSavart hK hc y (basisVec j)]
    rw [heq,
      fderiv_coord ((contDiff_biotSavart (hKp_smooth j) (hKp_cs j)).differentiable one_ne_zero),
      fderiv_biotSavart (hKp_smooth j) (hKp_cs j) x (basisVec k)]
  have hbpp_dec : ∀ i j k : Fin 3,
      ∃ C : ℝ, ∀ x, |fderiv ℝ (fun y => (fderiv ℝ b y (basisVec j)) i) x (basisVec k)| ≤
        C / (1 + ‖x‖) ^ 2 := fun i j k => by
    obtain ⟨C, hC⟩ := exists_biotSavart_decay
      ((continuous_fderiv_top (hKp_smooth j)).clm_apply continuous_const)
      (hasCompactSupport_fderiv_apply (hKp_cs j) (basisVec k))
    exact ⟨C, fun x => by
      rw [hbpp_eq i j k x]
      exact (abs_apply_le_norm _ i).trans (hC x)⟩
  have hbpp_comm : ∀ i j k : Fin 3, ∀ x : E3,
      fderiv ℝ (fun y => (fderiv ℝ b y (basisVec j)) i) x (basisVec k) =
        fderiv ℝ (fun y => (fderiv ℝ b y (basisVec k)) i) x (basisVec j) := by
    intro i j k x
    rw [hbpp_eq i j k x, hbpp_eq i k j x]
    have hfeq :
        (fun z => fderiv ℝ (fun y => fderiv ℝ KK y (basisVec j)) z (basisVec k)) =
        (fun z => fderiv ℝ (fun y => fderiv ℝ KK y (basisVec k)) z (basisVec j)) :=
      funext fun z => fderiv_comm_of_contDiff hK z (basisVec j) (basisVec k)
    rw [hfeq]
  -- Integrability of products of partial derivatives
  have hint_bp : ∀ i j k l : Fin 3,
      Integrable (fun x => (fderiv ℝ b x (basisVec j)) i * (fderiv ℝ b x (basisVec l)) k) volume :=
    fun i j k l => integrable_mul_of_decay (hbij1 i j).continuous (hbij1 k l).continuous
      (hbp_dec i j) (hbp_dec k l)
  -- Double IBP: ∫ (∂_i b_i) (∂_j b_j) = ∫ (∂_j b_i) (∂_i b_j)
  have hcross_ibp : ∀ i j : Fin 3,
      ∫ x, (fderiv ℝ b x (basisVec i)) i * (fderiv ℝ b x (basisVec j)) j =
        ∫ x, (fderiv ℝ b x (basisVec j)) i * (fderiv ℝ b x (basisVec i)) j := by
    intro i j
    have hf1 : ∀ x, fderiv ℝ (fun y => b y i) x (basisVec i) = (fderiv ℝ b x (basisVec i)) i :=
      fun x => fderiv_coord hb_diff i x (basisVec i)
    have hf2 : ∀ x, fderiv ℝ (fun y => b y i) x (basisVec j) = (fderiv ℝ b x (basisVec j)) i :=
      fun x => fderiv_coord hb_diff i x (basisVec j)
    have hstep1 :
        ∫ x, (fderiv ℝ b x (basisVec i)) i * (fderiv ℝ b x (basisVec j)) j =
          -∫ x, b x i * fderiv ℝ (fun y => (fderiv ℝ b y (basisVec j)) j) x (basisVec i) := by
      simp_rw [← hf1]
      exact integral_ibp_of_decay (hbi1 i) (hbij1 j j) i
        (hb_dec i) (hbp_dec j j)
        (by simpa only [hf1] using hbp_dec i i)
        (hbpp_dec j j i)
    have hstep2 :
        ∫ x, (fderiv ℝ b x (basisVec j)) i * (fderiv ℝ b x (basisVec i)) j =
          -∫ x, b x i * fderiv ℝ (fun y => (fderiv ℝ b y (basisVec i)) j) x (basisVec j) := by
      simp_rw [← hf2]
      exact integral_ibp_of_decay (hbi1 i) (hbij1 j i) j
        (hb_dec i) (hbp_dec j i)
        (by simpa only [hf2] using hbp_dec i j)
        (hbpp_dec j i j)
    rw [hstep1, hstep2]
    congr 1; congr 1; ext x
    rw [hbpp_comm j j i x]
  -- Step (d).1: ∑_i ∫ |∇ b_i|² = ∫ |curl b|²
  have hgrad_eq_curl :
      ∑ ii, ∫ xx, ‖∇ (fun yy => b yy ii) xx‖ ^ 2 = ∫ xx, ‖curl b xx‖ ^ 2 := by
    have hnorm_grad : ∀ ii : Fin 3, ∀ xx : E3,
        ‖∇ (fun yy => b yy ii) xx‖ ^ 2 =
          (fderiv ℝ b xx (basisVec 0)) ii * (fderiv ℝ b xx (basisVec 0)) ii +
          (fderiv ℝ b xx (basisVec 1)) ii * (fderiv ℝ b xx (basisVec 1)) ii +
          (fderiv ℝ b xx (basisVec 2)) ii * (fderiv ℝ b xx (basisVec 2)) ii := by
      intro ii xx
      rw [norm_sq_eq_sum, gradient_coord_apply hb_diff ii 0 xx,
        gradient_coord_apply hb_diff ii 1 xx, gradient_coord_apply hb_diff ii 2 xx]
      ring
    have hnorm_curl : ∀ xx : E3,
        ‖curl b xx‖ ^ 2 =
          ((fderiv ℝ b xx (basisVec 1)) 2 - (fderiv ℝ b xx (basisVec 2)) 1) ^ 2 +
          ((fderiv ℝ b xx (basisVec 2)) 0 - (fderiv ℝ b xx (basisVec 0)) 2) ^ 2 +
          ((fderiv ℝ b xx (basisVec 0)) 1 - (fderiv ℝ b xx (basisVec 1)) 0) ^ 2 := by
      intro xx
      rw [norm_sq_eq_sum]
      simp [curl, vec3_zero, vec3_one, vec3_two]
    have hpt_id : ∀ xx : E3,
        ‖curl b xx‖ ^ 2 =
          (‖∇ (fun yy => b yy 0) xx‖ ^ 2 + ‖∇ (fun yy => b yy 1) xx‖ ^ 2 +
            ‖∇ (fun yy => b yy 2) xx‖ ^ 2) +
          2 * (((fderiv ℝ b xx (basisVec 0)) 0 * (fderiv ℝ b xx (basisVec 1)) 1 -
                (fderiv ℝ b xx (basisVec 1)) 0 * (fderiv ℝ b xx (basisVec 0)) 1) +
               ((fderiv ℝ b xx (basisVec 0)) 0 * (fderiv ℝ b xx (basisVec 2)) 2 -
                (fderiv ℝ b xx (basisVec 2)) 0 * (fderiv ℝ b xx (basisVec 0)) 2) +
               ((fderiv ℝ b xx (basisVec 1)) 1 * (fderiv ℝ b xx (basisVec 2)) 2 -
                (fderiv ℝ b xx (basisVec 2)) 1 * (fderiv ℝ b xx (basisVec 1)) 2)) := by
      intro xx
      have hd0 : (fderiv ℝ b xx (basisVec 0)) 0 + (fderiv ℝ b xx (basisVec 1)) 1 +
          (fderiv ℝ b xx (basisVec 2)) 2 = 0 := divVec_biotSavart_eq_zero hK hc xx
      rw [hnorm_curl xx, hnorm_grad 0 xx, hnorm_grad 1 xx, hnorm_grad 2 xx]
      have hsq0 : ((fderiv ℝ b xx (basisVec 0)) 0 + (fderiv ℝ b xx (basisVec 1)) 1 +
          (fderiv ℝ b xx (basisVec 2)) 2) ^ 2 = 0 := by rw [hd0]; ring
      linear_combination -hsq0
    have hg_int : ∀ ii : Fin 3, Integrable (fun xx => ‖∇ (fun yy => b yy ii) xx‖ ^ 2) volume := by
      intro ii
      simp_rw [hnorm_grad ii]
      exact integrable_add_fun (integrable_add_fun (hint_bp ii 0 ii 0) (hint_bp ii 1 ii 1))
        (hint_bp ii 2 ii 2)
    have hdiff_int : ∀ i j : Fin 3, Integrable (fun xx =>
        (fderiv ℝ b xx (basisVec i)) i * (fderiv ℝ b xx (basisVec j)) j -
        (fderiv ℝ b xx (basisVec j)) i * (fderiv ℝ b xx (basisVec i)) j) volume :=
      fun i j => integrable_sub_fun (hint_bp i i j j) (hint_bp i j j i)
    have hdiff_zero : ∀ i j : Fin 3,
        ∫ xx, ((fderiv ℝ b xx (basisVec i)) i * (fderiv ℝ b xx (basisVec j)) j -
          (fderiv ℝ b xx (basisVec j)) i * (fderiv ℝ b xx (basisVec i)) j) = 0 := by
      intro i j
      rw [integral_sub (hint_bp i i j j) (hint_bp i j j i), hcross_ibp i j, sub_self]
    rw [Fin.sum_univ_three]
    simp_rw [hpt_id]
    rw [integral_add (integrable_add_fun (integrable_add_fun (hg_int 0) (hg_int 1)) (hg_int 2))
          ((integrable_add_fun (integrable_add_fun (hdiff_int 0 1) (hdiff_int 0 2))
            (hdiff_int 1 2)).const_mul 2),
      integral_add (integrable_add_fun (hg_int 0) (hg_int 1)) (hg_int 2),
      integral_add (hg_int 0) (hg_int 1),
      integral_const_mul,
      integral_add (integrable_add_fun (hdiff_int 0 1) (hdiff_int 0 2)) (hdiff_int 1 2),
      integral_add (hdiff_int 0 1) (hdiff_int 0 2),
      hdiff_zero 0 1, hdiff_zero 0 2, hdiff_zero 1 2]
    ring
  -- Step (d).2: ∫ ⟪curl b, V⟫ = ∫ ⟪b, curl V⟫ = 0
  have hcurl_orth : ∫ xx, ⟪curl b xx, V xx⟫ = 0 := by
    have hibp : ∀ i j k : Fin 3,
        ∫ x, (fderiv ℝ b x (basisVec j)) i * V x k =
          -∫ x, b x i * (fderiv ℝ V x (basisVec j)) k := by
      intro i j k
      have hfb : ∀ x, fderiv ℝ (fun y => b y i) x (basisVec j) = (fderiv ℝ b x (basisVec j)) i :=
        fun x => fderiv_coord hb_diff i x (basisVec j)
      have hfV : ∀ x, fderiv ℝ (fun y => V y k) x (basisVec j) = (fderiv ℝ V x (basisVec j)) k :=
        fun x => fderiv_coord hV_diff k x (basisVec j)
      simp_rw [← hfb, ← hfV]
      exact integral_ibp_of_decay (hbi1 i) (hVi1 k) j
        (hb_dec i) (hV_dec k)
        (by simpa only [hfb] using hbp_dec i j)
        (by simpa only [hfV] using hVp_dec k j)
    have hVij_cont : ∀ k j : Fin 3, Continuous (fun x => (fderiv ℝ V x (basisVec j)) k) := fun k j =>
      (continuous_coord k).comp ((hV1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hint_bV : ∀ i j k : Fin 3,
        Integrable (fun x => (fderiv ℝ b x (basisVec j)) i * V x k) volume := fun i j k =>
      integrable_mul_of_decay (hbij1 i j).continuous (hVi1 k).continuous (hbp_dec i j) (hV_dec k)
    have hint_bVp : ∀ i j k : Fin 3,
        Integrable (fun x => b x i * (fderiv ℝ V x (basisVec j)) k) volume := fun i j k =>
      integrable_mul_of_decay (hbi1 i).continuous (hVij_cont k j) (hb_dec i) (hVp_dec k j)
    have hexp : ∀ x : E3, ⟪curl b x, V x⟫ =
        ((fderiv ℝ b x (basisVec 1)) 2 * V x 0 - (fderiv ℝ b x (basisVec 2)) 1 * V x 0) +
        ((fderiv ℝ b x (basisVec 2)) 0 * V x 1 - (fderiv ℝ b x (basisVec 0)) 2 * V x 1) +
        ((fderiv ℝ b x (basisVec 0)) 1 * V x 2 - (fderiv ℝ b x (basisVec 1)) 0 * V x 2) := by
      intro x; rw [inner_eq_sum]; simp [curl, vec3_zero, vec3_one, vec3_two]; ring
    have hexpV : ∀ x : E3, ⟪b x, curl V x⟫ =
        (b x 0 * (fderiv ℝ V x (basisVec 1)) 2 - b x 0 * (fderiv ℝ V x (basisVec 2)) 1) +
        (b x 1 * (fderiv ℝ V x (basisVec 2)) 0 - b x 1 * (fderiv ℝ V x (basisVec 0)) 2) +
        (b x 2 * (fderiv ℝ V x (basisVec 0)) 1 - b x 2 * (fderiv ℝ V x (basisVec 1)) 0) := by
      intro x; rw [inner_eq_sum]; simp [curl, vec3_zero, vec3_one, vec3_two]; ring
    have heq_int : ∫ x, ⟪curl b x, V x⟫ = ∫ x, ⟪b x, curl V x⟫ := by
      simp_rw [hexp, hexpV]
      rw [integral_add
            (integrable_add_fun (integrable_sub_fun (hint_bV 2 1 0) (hint_bV 1 2 0))
              (integrable_sub_fun (hint_bV 0 2 1) (hint_bV 2 0 1)))
            (integrable_sub_fun (hint_bV 1 0 2) (hint_bV 0 1 2)),
        integral_add (integrable_sub_fun (hint_bV 2 1 0) (hint_bV 1 2 0))
          (integrable_sub_fun (hint_bV 0 2 1) (hint_bV 2 0 1)),
        integral_sub (hint_bV 2 1 0) (hint_bV 1 2 0),
        integral_sub (hint_bV 0 2 1) (hint_bV 2 0 1),
        integral_sub (hint_bV 1 0 2) (hint_bV 0 1 2),
        integral_add
            (integrable_add_fun (integrable_sub_fun (hint_bVp 0 1 2) (hint_bVp 0 2 1))
              (integrable_sub_fun (hint_bVp 1 2 0) (hint_bVp 1 0 2)))
            (integrable_sub_fun (hint_bVp 2 0 1) (hint_bVp 2 1 0)),
        integral_add (integrable_sub_fun (hint_bVp 0 1 2) (hint_bVp 0 2 1))
          (integrable_sub_fun (hint_bVp 1 2 0) (hint_bVp 1 0 2)),
        integral_sub (hint_bVp 0 1 2) (hint_bVp 0 2 1),
        integral_sub (hint_bVp 1 2 0) (hint_bVp 1 0 2),
        integral_sub (hint_bVp 2 0 1) (hint_bVp 2 1 0),
        hibp 2 1 0, hibp 1 2 0, hibp 0 2 1, hibp 2 0 1, hibp 1 0 2, hibp 0 1 2]
      ring
    rw [heq_int]
    have h0 : ∀ x, ⟪b x, curl V x⟫ = 0 := fun x => by
      change ⟪b x, curl (kernelInt smulCLM d) x⟫ = 0
      rw [curl_vecPot_eq_zero hd_smooth hd_cs x, inner_zero_right]
    simp_rw [h0]
    exact integral_zero _ _
  -- Step (e): ∫ |curl b|² = ∫ ⟪curl b, K⟫ and 0 ≤ ∫ |curl b - K|²
  have hcurl_cont : Continuous (curl b) := by
    have hfun : curl b = fun x =>
        ((fderiv ℝ b x (basisVec 1)) 2 - (fderiv ℝ b x (basisVec 2)) 1) • basisVec 0 +
        ((fderiv ℝ b x (basisVec 2)) 0 - (fderiv ℝ b x (basisVec 0)) 2) • basisVec 1 +
        ((fderiv ℝ b x (basisVec 0)) 1 - (fderiv ℝ b x (basisVec 1)) 0) • basisVec 2 := by
      funext x
      apply ext_E3 <;> simp [curl, vec3_zero, vec3_one, vec3_two, basisVec_apply]
    rw [hfun]
    exact ((((hbij1 2 1).continuous.sub (hbij1 1 2).continuous).smul continuous_const).add
      (((hbij1 0 2).continuous.sub (hbij1 2 0).continuous).smul continuous_const)).add
      (((hbij1 1 0).continuous.sub (hbij1 0 1).continuous).smul continuous_const)
  have hcurl_int_sq : Integrable (fun xx => ‖curl b xx‖ ^ 2) volume := by
    have heq : (fun xx => ‖curl b xx‖ ^ 2) = fun xx =>
        ((fderiv ℝ b xx (basisVec 1)) 2 * (fderiv ℝ b xx (basisVec 1)) 2 -
          2 * ((fderiv ℝ b xx (basisVec 1)) 2 * (fderiv ℝ b xx (basisVec 2)) 1) +
          (fderiv ℝ b xx (basisVec 2)) 1 * (fderiv ℝ b xx (basisVec 2)) 1) +
        ((fderiv ℝ b xx (basisVec 2)) 0 * (fderiv ℝ b xx (basisVec 2)) 0 -
          2 * ((fderiv ℝ b xx (basisVec 2)) 0 * (fderiv ℝ b xx (basisVec 0)) 2) +
          (fderiv ℝ b xx (basisVec 0)) 2 * (fderiv ℝ b xx (basisVec 0)) 2) +
        ((fderiv ℝ b xx (basisVec 0)) 1 * (fderiv ℝ b xx (basisVec 0)) 1 -
          2 * ((fderiv ℝ b xx (basisVec 0)) 1 * (fderiv ℝ b xx (basisVec 1)) 0) +
          (fderiv ℝ b xx (basisVec 1)) 0 * (fderiv ℝ b xx (basisVec 1)) 0) := by
      ext xx; rw [norm_sq_eq_sum]; simp [curl, vec3_zero, vec3_one, vec3_two]; ring
    rw [heq]
    exact integrable_add_fun
      (integrable_add_fun
        (integrable_add_fun (integrable_sub_fun (hint_bp 2 1 2 1) ((hint_bp 2 1 1 2).const_mul 2))
          (hint_bp 1 2 1 2))
        (integrable_add_fun (integrable_sub_fun (hint_bp 0 2 0 2) ((hint_bp 0 2 2 0).const_mul 2))
          (hint_bp 2 0 2 0)))
      (integrable_add_fun (integrable_sub_fun (hint_bp 1 0 1 0) ((hint_bp 1 0 0 1).const_mul 2))
        (hint_bp 0 1 0 1))
  have hK_int_sq : Integrable (fun xx => ‖KK xx‖ ^ 2) volume :=
    (hK.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hc.isCompact fun x hx =>
        subset_closure fun h0 => hx (by simp [h0]))
  have hcurlK_int : Integrable (fun xx => ⟪curl b xx, KK xx⟫) volume :=
    (hcurl_cont.inner hK.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hc.isCompact fun x hx =>
        subset_closure fun h0 => hx (by simp [h0]))
  have hcurlV_int : Integrable (fun xx => ⟪curl b xx, V xx⟫) volume := by
    have heq : (fun xx => ⟪curl b xx, V xx⟫) = fun xx => ⟪curl b xx, KK xx⟫ - ‖curl b xx‖ ^ 2 := by
      ext xx
      have h1 : V xx = KK xx - curl b xx := by
        rw [curl_biotSavart_eq hK hc xx]
        dsimp only [V, d]
        abel
      rw [h1, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [heq]
    exact integrable_sub_fun hcurlK_int hcurl_int_sq
  have hcurl_eq_inner : ∫ xx, ‖curl b xx‖ ^ 2 = ∫ xx, ⟪curl b xx, KK xx⟫ := by
    have hpt : ∀ xx, ‖curl b xx‖ ^ 2 = ⟪curl b xx, KK xx⟫ - ⟪curl b xx, V xx⟫ := by
      intro xx
      calc ‖curl b xx‖ ^ 2 = ⟪curl b xx, curl b xx⟫ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪curl b xx, KK xx - V xx⟫ :=
            congrArg (inner ℝ (curl b xx)) (curl_biotSavart_eq hK hc xx)
        _ = ⟪curl b xx, KK xx⟫ - ⟪curl b xx, V xx⟫ := inner_sub_right _ _ _
    simp_rw [hpt]
    rw [integral_sub hcurlK_int hcurlV_int, hcurl_orth, sub_zero]
  have hnonneg : 0 ≤ ∫ xx, ‖curl b xx - KK xx‖ ^ 2 :=
    integral_nonneg fun xx => sq_nonneg _
  have hexpand : ∀ xx, ‖curl b xx - KK xx‖ ^ 2 =
      ‖curl b xx‖ ^ 2 - 2 * ⟪curl b xx, KK xx⟫ + ‖KK xx‖ ^ 2 := fun xx => by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (KK xx)]
    ring
  simp_rw [hexpand] at hnonneg
  rw [integral_add (integrable_sub_fun hcurl_int_sq (hcurlK_int.const_mul 2)) hK_int_sq,
    integral_sub hcurl_int_sq (hcurlK_int.const_mul 2),
    integral_const_mul] at hnonneg
  rw [hgrad_eq_curl]
  linarith

end DynamoLaws
