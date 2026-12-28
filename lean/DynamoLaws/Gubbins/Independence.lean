-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Defs

/-!
# Independence of the toroidal weight fields modulo gradients
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient

private lemma one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := by
  have h1 : (1 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) := WithTop.coe_one.symm
  rw [h1, WithTop.coe_le_coe]
  exact le_top

private lemma one_add_one_le_infty : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
  have h1 : (1 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) := WithTop.coe_one.symm
  rw [h1, ← WithTop.coe_add, WithTop.coe_le_coe]
  exact le_top

private lemma basisVec_apply (i j : Fin 3) : basisVec i j = if j = i then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

private lemma inner_basisVec_right (x : E3) (i : Fin 3) : inner ℝ x (basisVec i) = x i := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [basisVec_apply, RCLike.inner_apply]

private lemma inner_basisVec_left (i : Fin 3) (x : E3) : inner ℝ (basisVec i) x = x i := by
  rw [real_inner_comm, inner_basisVec_right]

private lemma norm_basisVec (i : Fin 3) : ‖basisVec i‖ = 1 := by
  have h : ‖basisVec i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_basisVec_right, basisVec_apply]
    simp
  nlinarith [norm_nonneg (basisVec i)]

private def coordCLM (i : Fin 3) : E3 →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ E3 (basisVec i)

private lemma coordCLM_apply (i : Fin 3) (x : E3) : coordCLM i x = x i := by
  simp [coordCLM, inner_basisVec_left]

private lemma realPoly_add (p q : MvPolynomial (Fin 3) ℝ) (x : E3) :
    realPoly (p + q) x = realPoly p x + realPoly q x := by
  simp [realPoly]

private lemma realPoly_sub (p q : MvPolynomial (Fin 3) ℝ) (x : E3) :
    realPoly (p - q) x = realPoly p x - realPoly q x := by
  simp [realPoly]

private lemma realPoly_mul (p q : MvPolynomial (Fin 3) ℝ) (x : E3) :
    realPoly (p * q) x = realPoly p x * realPoly q x := by
  simp [realPoly]

private lemma realPoly_smul (c : ℝ) (p : MvPolynomial (Fin 3) ℝ) (x : E3) :
    realPoly (c • p) x = c * realPoly p x := by
  simp [realPoly, Algebra.smul_def, MvPolynomial.algebraMap_eq]

private lemma realPoly_X (i : Fin 3) (x : E3) :
    realPoly (MvPolynomial.X i) x = x i := by
  simp [realPoly]

private lemma realPoly_C (c : ℝ) (x : E3) :
    realPoly (MvPolynomial.C c) x = c := by
  simp [realPoly]

private lemma realPoly_zero (x : E3) : realPoly 0 x = 0 := by
  simp [realPoly]

private lemma realPoly_one (x : E3) : realPoly 1 x = 1 := by
  simp [realPoly]

private lemma realPoly_sum {α : Type*} (s : Finset α) (f : α → MvPolynomial (Fin 3) ℝ) (x : E3) :
    realPoly (∑ a ∈ s, f a) x = ∑ a ∈ s, realPoly (f a) x := by
  simp [realPoly]

private lemma pderiv_X_eq (i j : Fin 3) :
    MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial (Fin 3) ℝ) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne]

private lemma pderiv_mul_X (pp : MvPolynomial (Fin 3) ℝ) (i j : Fin 3) :
    MvPolynomial.pderiv i (pp * MvPolynomial.X j) =
      pp * (if i = j then 1 else 0) + MvPolynomial.X j * MvPolynomial.pderiv i pp := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X_eq]

private lemma pderiv_smul (k : Fin 3) (c : ℝ) (pp : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.pderiv k (c • pp) = c • MvPolynomial.pderiv k pp := by
  rw [Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, Derivation.leibniz]
  simp [smul_eq_mul]

private lemma contDiff_realPoly (pp : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ ∞ (realPoly pp) := by
  induction pp using MvPolynomial.induction_on
  · rename_i a
    have hfun : realPoly (MvPolynomial.C a) = fun _ : E3 => a := by
      ext x; exact realPoly_C a x
    rw [hfun]
    exact contDiff_const
  · rename_i p q hp hq
    have hfun : realPoly (p + q) = fun x : E3 => realPoly p x + realPoly q x := by
      ext x; exact realPoly_add p q x
    rw [hfun]
    exact hp.add hq
  · rename_i p i hp
    have hfun : realPoly (p * MvPolynomial.X i) = fun x : E3 => realPoly p x * coordCLM i x := by
      ext x; simp [realPoly_mul, realPoly_X, coordCLM_apply]
    rw [hfun]
    exact hp.mul (coordCLM i).contDiff

private lemma hasFDerivAt_realPoly (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) :
    HasFDerivAt (realPoly pp)
      (∑ ii : Fin 3, realPoly (MvPolynomial.pderiv ii pp) xx • coordCLM ii) xx := by
  induction pp using MvPolynomial.induction_on
  · rename_i a
    have hfun : realPoly (MvPolynomial.C a) = fun _ : E3 => a := by
      ext x; exact realPoly_C a x
    have h0 : (∑ ii : Fin 3, realPoly (MvPolynomial.pderiv ii (MvPolynomial.C a)) xx • coordCLM ii) = 0 := by
      simp [realPoly_zero]
    rw [hfun, h0]
    exact hasFDerivAt_const a xx
  · rename_i p q hp hq
    have hfun : realPoly (p + q) = realPoly p + realPoly q := by
      ext x; exact realPoly_add p q x
    have hder : (∑ ii : Fin 3, realPoly (MvPolynomial.pderiv ii (p + q)) xx • coordCLM ii) =
        (∑ ii : Fin 3, realPoly (MvPolynomial.pderiv ii p) xx • coordCLM ii) +
        (∑ ii : Fin 3, realPoly (MvPolynomial.pderiv ii q) xx • coordCLM ii) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [realPoly_add, add_smul]
    rw [hfun, hder]
    exact hp.add hq
  · rename_i p j hp
    have hfun : realPoly (p * MvPolynomial.X j) = realPoly p * (coordCLM j : E3 → ℝ) := by
      ext x; simp [realPoly_mul, realPoly_X, coordCLM_apply]
    have hder : (∑ ii : Fin 3, realPoly (MvPolynomial.pderiv ii (p * MvPolynomial.X j)) xx • coordCLM ii) =
        realPoly p xx • coordCLM j + coordCLM j xx •
          (∑ ii : Fin 3, realPoly (MvPolynomial.pderiv ii p) xx • coordCLM ii) := by
      ext v
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
      rcases hj with rfl | rfl | rfl <;>
        simp [Fin.sum_univ_three, pderiv_mul_X, realPoly_add, realPoly_mul, realPoly_X,
          realPoly_one, realPoly_zero, coordCLM_apply] <;>
        ring
    rw [hfun, hder]
    exact hp.mul (coordCLM j).hasFDerivAt

private lemma fderiv_realPoly_basisVec (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) (ii : Fin 3) :
    fderiv ℝ (realPoly pp) xx (basisVec ii) = realPoly (MvPolynomial.pderiv ii pp) xx := by
  rw [(hasFDerivAt_realPoly pp xx).fderiv]
  fin_cases ii <;> simp [Fin.sum_univ_three, coordCLM_apply, basisVec_apply]

private lemma hasGradientAt_realPoly (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) :
    HasGradientAt (realPoly pp)
      (WithLp.toLp 2 fun ii : Fin 3 => realPoly (MvPolynomial.pderiv ii pp) xx) xx := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hder : InnerProductSpace.toDual ℝ E3
        (WithLp.toLp 2 fun ii : Fin 3 => realPoly (MvPolynomial.pderiv ii pp) xx) =
      ∑ ii : Fin 3, realPoly (MvPolynomial.pderiv ii pp) xx • coordCLM ii := by
    ext v
    simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three, coordCLM_apply]
    ring
  rw [hder]
  exact hasFDerivAt_realPoly pp xx

private lemma gradient_realPoly_apply (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) (ii : Fin 3) :
    gradient (realPoly pp) xx ii = realPoly (MvPolynomial.pderiv ii pp) xx := by
  rw [(hasGradientAt_realPoly pp xx).gradient]

private def toroidalPoly (pp : MvPolynomial (Fin 3) ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ
  | 0 => MvPolynomial.pderiv 1 pp * MvPolynomial.X 2 - MvPolynomial.pderiv 2 pp * MvPolynomial.X 1
  | 1 => MvPolynomial.pderiv 2 pp * MvPolynomial.X 0 - MvPolynomial.pderiv 0 pp * MvPolynomial.X 2
  | 2 => MvPolynomial.pderiv 0 pp * MvPolynomial.X 1 - MvPolynomial.pderiv 1 pp * MvPolynomial.X 0

private lemma toroidal_apply (pp : MvPolynomial (Fin 3) ℝ) (xx : E3) (ii : Fin 3) :
    toroidal pp xx ii = realPoly (toroidalPoly pp ii) xx := by
  fin_cases ii <;>
    simp [toroidal, cross, toroidalPoly, gradient_realPoly_apply, realPoly_sub, realPoly_mul,
      realPoly_X]

/-- The toroidal field of a polynomial is continuous. -/
theorem continuous_toroidal (pp : MvPolynomial (Fin 3) ℝ) : Continuous (toroidal pp) := by
  have heq : toroidal pp = fun xx =>
      realPoly (toroidalPoly pp 0) xx • basisVec 0 +
      realPoly (toroidalPoly pp 1) xx • basisVec 1 +
      realPoly (toroidalPoly pp 2) xx • basisVec 2 := by
    ext xx j
    fin_cases j <;> simp [toroidal_apply, basisVec_apply]
  rw [heq]
  exact (((contDiff_realPoly _).continuous.smul continuous_const).add
    ((contDiff_realPoly _).continuous.smul continuous_const)).add
    ((contDiff_realPoly _).continuous.smul continuous_const)

private lemma integrable_sum_aux {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α β μ
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_aux {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_aux s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma hasDerivAt_line (x v : E3) (s : ℝ) :
    HasDerivAt (fun u : ℝ => x + u • v) v s := by
  have h := (hasDerivAt_const s x).fun_add ((hasDerivAt_id s).smul_const v)
  rwa [zero_add, one_smul] at h

private lemma hasDerivAt_line_add (x v w : E3) (s : ℝ) :
    HasDerivAt (fun u : ℝ => x + u • v + w) v s := by
  have h := (hasDerivAt_line x v s).fun_add (hasDerivAt_const s w)
  rwa [add_zero] at h

private lemma fderiv_eq_zero_of_notMem_tsupport {g : E3 → ℝ} {x : E3}
    (hx : x ∉ tsupport g) : fderiv ℝ g x = 0 := by
  have hev : g =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
    by_contra hne
    exact hy (subset_tsupport g (Function.mem_support.mpr hne))
  rw [hev.fderiv_eq]
  exact (hasFDerivAt_const (0 : ℝ) x).fderiv

private lemma hasCompactSupport_fderiv_apply {g : E3 → ℝ} (hsupp : HasCompactSupport g) (v : E3) :
    HasCompactSupport (fun x => fderiv ℝ g x v) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx => ?_
  by_contra hnot
  have h0 : fderiv ℝ g x = 0 := fderiv_eq_zero_of_notMem_tsupport hnot
  exact hx (by simp [h0])

private lemma integral_fderiv_basisVec_eq_zero (g : E3 → ℝ) (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) (i : Fin 3) :
    ∫ x : E3, fderiv ℝ g x (basisVec i) = 0 := by
  have hdf_cont : Continuous (fun y : E3 => fderiv ℝ g y (basisVec i)) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuousOn hdf_cont.continuousOn
  set M : ℝ := max C 0
  have hM_nonneg : 0 ≤ M := le_max_right C 0
  have hM_bound : ∀ y : E3, ‖fderiv ℝ g y (basisVec i)‖ ≤ M := by
    intro y
    by_cases hy : y ∈ tsupport g
    · exact (hC y hy).trans (le_max_left C 0)
    · rw [fderiv_eq_zero_of_notMem_tsupport hy]
      simpa using hM_nonneg
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : E3)
  set R : ℝ := max R₀ 0
  have hR : tsupport g ⊆ Metric.closedBall (0 : E3) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  set K' : Set E3 := Metric.closedBall (0 : E3) (R + 1)
  let t : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have ht_pos : ∀ n, 0 < t n := fun n => by positivity
  have ht_le_one : ∀ n, t n ≤ 1 := by
    intro n
    rw [inv_le_one_iff₀]
    right
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht_tendsto : Tendsto t atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall ht_pos)
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop)
  let F : ℕ → E3 → ℝ := fun n x => ((n : ℝ) + 1) * (g (x + t n • basisVec i) - g x)
  have hF_bound : ∀ n (x : E3), ‖F n x‖ ≤ K'.indicator (fun _ => M) x := by
    intro n x
    by_cases hx : x ∈ K'
    · simp only [Set.indicator_of_mem hx]
      let h : ℝ → ℝ := fun s => g (x + s • basisVec i)
      have hderiv : ∀ s : ℝ, HasDerivAt h (fderiv ℝ g (x + s • basisVec i) (basisVec i)) s := by
        intro s
        exact (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_line x (basisVec i) s)
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h
        (fun s => fderiv ℝ g (x + s • basisVec i) (basisVec i)) (ht_pos n)
        (fun s _ => (hderiv s).continuousAt.continuousWithinAt) (fun s _ => hderiv s)
      have hFeq : F n x = fderiv ℝ g (x + c • basisVec i) (basisVec i) := by
        rw [hc]
        simp only [F, h, t, zero_smul, add_zero, sub_zero, div_inv_eq_mul, mul_comm]
      rw [hFeq]
      exact hM_bound _
    · simp only [Set.indicator, hx, ↓reduceIte]
      have hnorm : R + 1 < ‖x‖ := by
        simpa [K', Metric.mem_closedBall, dist_zero_right] using hx
      have hgx : g x = 0 := by
        by_contra hne
        have hmem : x ∈ Metric.closedBall (0 : E3) R :=
          hR (subset_tsupport g (Function.mem_support.mpr hne))
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        linarith
      have hgv : g (x + t n • basisVec i) = 0 := by
        by_contra hne
        have hmem : x + t n • basisVec i ∈ Metric.closedBall (0 : E3) R :=
          hR (subset_tsupport g (Function.mem_support.mpr hne))
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        have hstep : ‖t n • basisVec i‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos n), norm_basisVec, mul_one]
          exact ht_le_one n
        have htri : ‖x‖ ≤ ‖x + t n • basisVec i‖ + ‖t n • basisVec i‖ := by
          simpa [add_sub_cancel_right] using norm_sub_le (x + t n • basisVec i) (t n • basisVec i)
        linarith
      simp [F, hgx, hgv]
  have hF_lim : ∀ x : E3, Tendsto (fun n => F n x) atTop (𝓝 (fderiv ℝ g x (basisVec i))) := by
    intro x
    let h : ℝ → ℝ := fun s => g (x + s • basisVec i)
    have h0 : HasDerivAt h (fderiv ℝ g x (basisVec i)) 0 := by
      have hfd : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • basisVec i) := by
        rw [zero_smul, add_zero]
        exact (hg.differentiable one_ne_zero x).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 (hasDerivAt_line x (basisVec i) 0)
    have hslope := h0.tendsto_slope_zero_right.comp ht_tendsto
    refine hslope.congr fun n => ?_
    simp only [Function.comp_apply, F, h, t, smul_eq_mul, inv_inv, zero_add, zero_smul, add_zero]
  have hF_int_zero : ∀ n, ∫ x : E3, F n x = 0 := by
    intro n
    have hg_int : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hsupp
    have hg_shift_int : Integrable (fun x : E3 => g (x + t n • basisVec i)) volume :=
      (hg.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
        (hsupp.comp_homeomorph (Homeomorph.addRight (t n • basisVec i)))
    simp only [F]
    rw [integral_const_mul, integral_sub hg_shift_int hg_int,
      integral_add_right_eq_self g (t n • basisVec i), sub_self, mul_zero]
  have hbound_int : Integrable (K'.indicator fun _ => M) (volume : Measure E3) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : E3) (R + 1)))
  have hlim := tendsto_integral_of_dominated_convergence (K'.indicator fun _ => M)
    (fun n => (continuous_const.mul ((hg.continuous.comp (continuous_id.add continuous_const)).sub
      hg.continuous)).aestronglyMeasurable)
    hbound_int
    (fun n => Eventually.of_forall (hF_bound n))
    (Eventually.of_forall hF_lim)
  have hlim0 : Tendsto (fun n => ∫ x : E3, F n x) atTop (𝓝 0) := by
    simpa [hF_int_zero] using tendsto_const_nhds
  exact tendsto_nhds_unique hlim hlim0

private lemma integral_mul_fderiv_basisVec (u v : E3 → ℝ)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hsupp : HasCompactSupport v) (i : Fin 3) :
    ∫ x : E3, u x * fderiv ℝ v x (basisVec i) =
      - ∫ x : E3, fderiv ℝ u x (basisVec i) * v x := by
  have h0 := integral_fderiv_basisVec_eq_zero (fun x => u x * v x) (hu.mul hv) hsupp.mul_left i
  have hprod : (fun x : E3 => fderiv ℝ (fun y => u y * v y) x (basisVec i)) =
      fun x : E3 => u x * fderiv ℝ v x (basisVec i) + fderiv ℝ u x (basisVec i) * v x := by
    ext x
    have hfd := ((hu.differentiable one_ne_zero x).hasFDerivAt.mul
      (hv.differentiable one_ne_zero x).hasFDerivAt).fderiv
    change (fderiv ℝ (u * v) x) (basisVec i) = _
    rw [hfd]
    simp
    ring
  rw [hprod] at h0
  have h1_int : Integrable (fun x : E3 => u x * fderiv ℝ v x (basisVec i)) volume :=
    (hu.continuous.mul
      ((hv.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hsupp (basisVec i)).mul_left
  have h2_int : Integrable (fun x : E3 => fderiv ℝ u x (basisVec i) * v x) volume :=
    (((hu.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hv.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  rw [integral_add h1_int h2_int] at h0
  linarith

private lemma fderiv_swap {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (v w x : E3) :
    fderiv ℝ (fun y => fderiv ℝ φ y w) x v = fderiv ℝ (fun y => fderiv ℝ φ y v) x w := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_infty
  have hφ' : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right one_add_one_le_infty
  have hD1 : ∀ u : E3, ContDiff ℝ 1 (fun y => fderiv ℝ φ y u) := fun u =>
    (ContinuousLinearMap.apply ℝ ℝ u).contDiff.comp hφ'
  have hD2_cont : ∀ u₁ u₂ : E3, Continuous (fun y => fderiv ℝ (fun z => fderiv ℝ φ z u₂) y u₁) :=
    fun u₁ u₂ => ((hD1 u₂).continuous_fderiv (by simp)).clm_apply continuous_const
  have h_mvt : ∀ (u₁ u₂ : E3) (t : ℝ), 0 < t →
      ∃ s ∈ Ioo 0 t, ∃ r ∈ Ioo 0 t,
        fderiv ℝ (fun z => fderiv ℝ φ z u₁) (x + s • u₁ + r • u₂) u₂ =
          (φ (x + t • u₁ + t • u₂) - φ (x + t • u₁) - φ (x + t • u₂) + φ x) / t ^ 2 := by
    intro u₁ u₂ t ht
    let A : ℝ → ℝ := fun s => φ (x + s • u₁ + t • u₂) - φ (x + s • u₁)
    have hA : ∀ s : ℝ, HasDerivAt A
        (fderiv ℝ φ (x + s • u₁ + t • u₂) u₁ - fderiv ℝ φ (x + s • u₁) u₁) s := by
      intro s
      exact ((hφ1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_line_add x u₁ (t • u₂) s)).sub
        ((hφ1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_line x u₁ s))
    obtain ⟨s, hs, hAs⟩ := exists_hasDerivAt_eq_slope A _ ht
      (fun r _ => (hA r).continuousAt.continuousWithinAt) (fun r _ => hA r)
    let B : ℝ → ℝ := fun r => fderiv ℝ φ (x + s • u₁ + r • u₂) u₁
    have hB : ∀ r : ℝ, HasDerivAt B
        (fderiv ℝ (fun z => fderiv ℝ φ z u₁) (x + s • u₁ + r • u₂) u₂) r := by
      intro r
      exact ((hD1 u₁).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_line (x + s • u₁) u₂ r)
    obtain ⟨r, hr, hBr⟩ := exists_hasDerivAt_eq_slope B _ ht
      (fun q _ => (hB q).continuousAt.continuousWithinAt) (fun q _ => hB q)
    refine ⟨s, hs, r, hr, ?_⟩
    rw [hBr]
    have hB0 : B t - B 0 = fderiv ℝ φ (x + s • u₁ + t • u₂) u₁ - fderiv ℝ φ (x + s • u₁) u₁ := by
      simp [B]
    have hA0 : A t - A 0 = φ (x + t • u₁ + t • u₂) - φ (x + t • u₁) - φ (x + t • u₂) + φ x := by
      simp [A]; ring
    rw [hB0, hAs, hA0, sub_zero, div_div, ← sq]
  let t : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have ht_pos : ∀ n, 0 < t n := fun n => by positivity
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop)
  choose s₁ hs₁ r₁ hr₁ heq₁ using fun n => h_mvt w v (t n) (ht_pos n)
  choose s₂ hs₂ r₂ hr₂ heq₂ using fun n => h_mvt v w (t n) (ht_pos n)
  have hlim_seq : ∀ (a : ℕ → ℝ), (∀ n, a n ∈ Ioo 0 (t n)) → Tendsto a atTop (𝓝 0) := by
    intro a ha
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_lim
      (fun n => le_of_lt (ha n).1) (fun n => le_of_lt (ha n).2)
  have hp₁ : Tendsto (fun n => x + s₁ n • w + r₁ n • v) atTop (𝓝 x) := by
    have h := ((tendsto_const_nhds (x := x)).add
      ((hlim_seq s₁ hs₁).smul (tendsto_const_nhds (x := w)))).add
      ((hlim_seq r₁ hr₁).smul (tendsto_const_nhds (x := v)))
    rwa [zero_smul, add_zero, zero_smul, add_zero] at h
  have hp₂ : Tendsto (fun n => x + s₂ n • v + r₂ n • w) atTop (𝓝 x) := by
    have h := ((tendsto_const_nhds (x := x)).add
      ((hlim_seq s₂ hs₂).smul (tendsto_const_nhds (x := v)))).add
      ((hlim_seq r₂ hr₂).smul (tendsto_const_nhds (x := w)))
    rwa [zero_smul, add_zero, zero_smul, add_zero] at h
  have hL : Tendsto (fun n => fderiv ℝ (fun z => fderiv ℝ φ z w) (x + s₁ n • w + r₁ n • v) v)
      atTop (𝓝 (fderiv ℝ (fun z => fderiv ℝ φ z w) x v)) :=
    ((hD2_cont v w).tendsto x).comp hp₁
  have hR : Tendsto (fun n => fderiv ℝ (fun z => fderiv ℝ φ z v) (x + s₂ n • v + r₂ n • w) w)
      atTop (𝓝 (fderiv ℝ (fun z => fderiv ℝ φ z v) x w)) :=
    ((hD2_cont w v).tendsto x).comp hp₂
  have h_same : (fun n => fderiv ℝ (fun z => fderiv ℝ φ z w) (x + s₁ n • w + r₁ n • v) v) =
      (fun n => fderiv ℝ (fun z => fderiv ℝ φ z v) (x + s₂ n • v + r₂ n • w) w) := by
    ext n
    rw [heq₁ n, heq₂ n]
    have hcomm : x + t n • w + t n • v = x + t n • v + t n • w := by abel
    rw [hcomm]
    ring
  rw [h_same] at hL
  exact tendsto_nhds_unique hL hR

private def testField (φ : E3 → ℝ) (i j : Fin 3) (x : E3) : E3 :=
  fderiv ℝ φ x (basisVec j) • basisVec i - fderiv ℝ φ x (basisVec i) • basisVec j

private lemma inner_testField (φ : E3 → ℝ) (i j : Fin 3) (v x : E3) :
    inner ℝ v (testField φ i j x) =
      v i * fderiv ℝ φ x (basisVec j) - v j * fderiv ℝ φ x (basisVec i) := by
  simp [testField, inner_sub_right, real_inner_smul_right, inner_basisVec_right, mul_comm]

private lemma integral_gradSpace_testField {Om : Set E3} {GG : L2V Om} (hG : GG ∈ gradSpace Om)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (htsupp : tsupport φ ⊆ Om)
    (i j : Fin 3) :
    ∫ x in Om, inner ℝ (GG x) (testField φ i j x) = 0 := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_infty
  have hφ' : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right one_add_one_le_infty
  have hD1 : ∀ u : E3, ContDiff ℝ 1 (fun y => fderiv ℝ φ y u) := fun u =>
    (ContinuousLinearMap.apply ℝ ℝ u).contDiff.comp hφ'
  have htest_cont : Continuous (testField φ i j) :=
    (((hφ1.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const).sub
      (((hφ1.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const)
  have htest_zero_out : ∀ x, x ∉ tsupport φ → testField φ i j x = 0 := by
    intro x hx
    simp [testField, fderiv_eq_zero_of_notMem_tsupport hx]
  have htest_sq_supp : HasCompactSupport (fun x => ‖testField φ i j x‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx => ?_
    by_contra hnot
    exact hx (by simp [htest_zero_out x hnot])
  have htest_memLp : MemLp (testField φ i j) 2 ((volume : Measure E3).restrict Om) := by
    have hvol : MemLp (testField φ i j) 2 volume :=
      (memLp_two_iff_integrable_sq_norm htest_cont.aestronglyMeasurable).mpr
        ((htest_cont.norm.pow 2).integrable_of_hasCompactSupport htest_sq_supp)
    exact hvol.mono_measure Measure.restrict_le_self
  let D : L2V Om := htest_memLp.toLp (testField φ i j)
  have hinner_eq : ∀ H : L2V Om, inner ℝ H D = ∫ x in Om, inner ℝ (H x) (testField φ i j x) := by
    intro H
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [htest_memLp.coeFn_toLp] with x hx
    rw [hx]
  have hgradSet : ∀ H ∈ gradSet Om, inner ℝ H D = 0 := by
    rintro H ⟨ψ, hψ, hH_ae⟩
    rw [hinner_eq H]
    have h1 : ∫ x in Om, inner ℝ (H x) (testField φ i j x) =
        ∫ x in Om, inner ℝ (gradient ψ x) (testField φ i j x) := by
      refine integral_congr_ae ?_
      filter_upwards [hH_ae] with x hx
      rw [hx]
    rw [h1]
    have h2 : ∫ x in Om, inner ℝ (gradient ψ x) (testField φ i j x) =
        ∫ x : E3, inner ℝ (gradient ψ x) (testField φ i j x) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [htest_zero_out x (fun hmem => hx (htsupp hmem)), inner_zero_right]
    rw [h2]
    have hgrad : ∀ (x : E3) (k : Fin 3), gradient ψ x k = fderiv ℝ ψ x (basisVec k) := by
      intro x k
      have hg := (hψ.differentiable one_ne_zero x).hasGradientAt
      have hf := hasGradientAt_iff_hasFDerivAt.mp hg
      rw [hf.fderiv]
      exact (inner_basisVec_right (gradient ψ x) k).symm
    have hint_eq : (fun x : E3 => inner ℝ (gradient ψ x) (testField φ i j x)) =
        fun x : E3 => fderiv ℝ ψ x (basisVec i) * fderiv ℝ φ x (basisVec j) -
          fderiv ℝ ψ x (basisVec j) * fderiv ℝ φ x (basisVec i) := by
      ext x
      rw [inner_testField, hgrad x i, hgrad x j]
    rw [hint_eq]
    have hi_int : Integrable (fun x : E3 => fderiv ℝ ψ x (basisVec i) * fderiv ℝ φ x (basisVec j)) volume :=
      (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
        ((hφ1.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply hsupp (basisVec j)).mul_left
    have hj_int : Integrable (fun x : E3 => fderiv ℝ ψ x (basisVec j) * fderiv ℝ φ x (basisVec i)) volume :=
      (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
        ((hφ1.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply hsupp (basisVec i)).mul_left
    rw [integral_sub hi_int hj_int]
    have hibp1 := integral_mul_fderiv_basisVec ψ (fun y => fderiv ℝ φ y (basisVec j)) hψ
      (hD1 (basisVec j)) (hasCompactSupport_fderiv_apply hsupp (basisVec j)) i
    have hibp2 := integral_mul_fderiv_basisVec ψ (fun y => fderiv ℝ φ y (basisVec i)) hψ
      (hD1 (basisVec i)) (hasCompactSupport_fderiv_apply hsupp (basisVec i)) j
    have hsymm : ∫ x : E3, ψ x * fderiv ℝ (fun y => fderiv ℝ φ y (basisVec j)) x (basisVec i) =
        ∫ x : E3, ψ x * fderiv ℝ (fun y => fderiv ℝ φ y (basisVec i)) x (basisVec j) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [fderiv_swap hφ (basisVec i) (basisVec j) x]
    linarith
  have hclosed : IsClosed {H : L2V Om | inner ℝ H D = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : closure (gradSet Om : Set (L2V Om)) ⊆ {H : L2V Om | inner ℝ H D = 0} :=
    closure_minimal (fun H hH => hgradSet H hH) hclosed
  have hGG_mem : GG ∈ closure (gradSet Om : Set (L2V Om)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hG
  exact (hinner_eq GG).symm.trans (hsub hGG_mem)

private lemma realPoly_smul_of_isHomogeneous {pp : MvPolynomial (Fin 3) ℝ} {ℓ : ℕ}
    (h : pp.IsHomogeneous ℓ) (t : ℝ) (x : E3) :
    realPoly pp (t • x) = t ^ ℓ * realPoly pp x := by
  rw [pp.as_sum]
  simp only [realPoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin 3, d i = ℓ := by
    have hd' := h (MvPolynomial.mem_support_iff.mp hd)
    rw [← Finsupp.sum_fintype d (fun _ a => a) (fun _ => rfl)]
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum] using hd'
  simp only [MvPolynomial.eval_monomial, PiLp.smul_apply, smul_eq_mul]
  rw [Finsupp.prod_fintype d (fun i e => (t * x i) ^ e) (fun _ => pow_zero _),
    Finsupp.prod_fintype d (fun i e => x i ^ e) (fun _ => pow_zero _)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private lemma euler_pderiv {pp : MvPolynomial (Fin 3) ℝ} {ℓ : ℕ}
    (h_hom : pp.IsHomogeneous ℓ) (hℓ : 1 ≤ ℓ) (k : Fin 3) (x : E3) :
    ∑ m : Fin 3, x m * realPoly (MvPolynomial.pderiv m (MvPolynomial.pderiv k pp)) x =
      ((ℓ - 1 : ℕ) : ℝ) * realPoly (MvPolynomial.pderiv k pp) x := by
  have hfd : ∀ y : E3, HasFDerivAt (realPoly pp) (fderiv ℝ (realPoly pp) y) y :=
    fun y => (hasFDerivAt_realPoly pp y).differentiableAt.hasFDerivAt
  have hscale : ∀ t : ℝ, t ≠ 0 →
      realPoly (MvPolynomial.pderiv k pp) (t • x) =
        t ^ (ℓ - 1) * realPoly (MvPolynomial.pderiv k pp) x := by
    intro t ht
    have hfun : (fun y : E3 => realPoly pp (t • y)) = fun y : E3 => t ^ ℓ * realPoly pp y := by
      ext y; exact realPoly_smul_of_isHomogeneous h_hom t y
    have hf1 : HasFDerivAt (fun y : E3 => realPoly pp (t • y))
        ((fderiv ℝ (realPoly pp) (t • x)).comp (t • ContinuousLinearMap.id ℝ E3)) x :=
      (hfd (t • x)).comp x ((hasFDerivAt_id x).const_smul t)
    have hf2 : HasFDerivAt (fun y : E3 => t ^ ℓ * realPoly pp y)
        (t ^ ℓ • fderiv ℝ (realPoly pp) x) x :=
      (hfd x).const_mul (t ^ ℓ)
    rw [hfun] at hf1
    have hval := congrArg (fun L => L (basisVec k)) (hf1.unique hf2)
    simp [fderiv_realPoly_basisVec] at hval
    have hpow : t ^ ℓ = t * t ^ (ℓ - 1) := by
      cases ℓ with
      | zero => omega
      | succ m => simp [pow_succ']
    rw [hpow, mul_assoc] at hval
    exact mul_left_cancel₀ ht hval
  let g₁ : ℝ → ℝ := fun t => realPoly (MvPolynomial.pderiv k pp) (t • x)
  let g₂ : ℝ → ℝ := fun t => t ^ (ℓ - 1) * realPoly (MvPolynomial.pderiv k pp) x
  have hev : g₁ =ᶠ[𝓝 (1 : ℝ)] g₂ := by
    filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with t ht
    exact hscale t ht
  have hg₁ : HasDerivAt g₁
      (∑ m : Fin 3, x m * realPoly (MvPolynomial.pderiv m (MvPolynomial.pderiv k pp)) x) 1 := by
    have hlin : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hcomp := (hasFDerivAt_realPoly (MvPolynomial.pderiv k pp) ((1 : ℝ) • x)).comp_hasDerivAt 1 hlin
    have hval : (∑ ii : Fin 3,
        realPoly (MvPolynomial.pderiv ii (MvPolynomial.pderiv k pp)) ((1 : ℝ) • x) • coordCLM ii) x =
        ∑ m : Fin 3, x m * realPoly (MvPolynomial.pderiv m (MvPolynomial.pderiv k pp)) x := by
      simp [Fin.sum_univ_three, coordCLM_apply]
      ring
    rw [hval] at hcomp
    exact hcomp
  have hg₂ : HasDerivAt g₂ (((ℓ - 1 : ℕ) : ℝ) * realPoly (MvPolynomial.pderiv k pp) x) 1 := by
    simpa using (hasDerivAt_pow (ℓ - 1) (1 : ℝ)).mul_const (realPoly (MvPolynomial.pderiv k pp) x)
  exact hg₁.unique (hg₂.congr_of_eventuallyEq hev)

private def cyclicPair : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2)
  | 1 => (2, 0)
  | 2 => (0, 1)

private lemma curl_toroidal_eq {pp : MvPolynomial (Fin 3) ℝ} {ℓ : ℕ}
    (h_hom : pp.IsHomogeneous ℓ) (hℓ : 1 ≤ ℓ) (h_harm : polyLaplacian pp = 0)
    (k : Fin 3) (x : E3) :
    realPoly (MvPolynomial.pderiv (cyclicPair k).1 (toroidalPoly pp (cyclicPair k).2) -
      MvPolynomial.pderiv (cyclicPair k).2 (toroidalPoly pp (cyclicPair k).1)) x =
      ((ℓ : ℝ) + 1) * realPoly (MvPolynomial.pderiv k pp) x := by
  have hharm_x : realPoly (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 pp)) x +
      realPoly (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 pp)) x +
      realPoly (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 pp)) x = 0 := by
    have h0 := congrArg (fun q => realPoly q x) h_harm
    simpa [polyLaplacian, Fin.sum_univ_three, realPoly_add, realPoly_zero] using h0
  have hdeg : ((ℓ - 1 : ℕ) : ℝ) + 2 = (ℓ : ℝ) + 1 := by
    rw [Nat.cast_sub hℓ]
    push_cast
    ring
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> decide
  rcases hk with rfl | rfl | rfl
  · have heuler := euler_pderiv h_hom hℓ 0 x
    rw [Fin.sum_univ_three] at heuler
    simp only [cyclicPair, toroidalPoly, map_sub, pderiv_mul_X, realPoly_sub, realPoly_add,
      realPoly_mul, realPoly_X]
    simp only [Fin.reduceEq, ↓reduceIte, realPoly_one, realPoly_zero, mul_one, mul_zero,
      add_zero, zero_add]
    linear_combination heuler - x 0 * hharm_x + realPoly (MvPolynomial.pderiv 0 pp) x * hdeg
  · have heuler := euler_pderiv h_hom hℓ 1 x
    rw [Fin.sum_univ_three] at heuler
    simp only [cyclicPair, toroidalPoly, map_sub, pderiv_mul_X, realPoly_sub, realPoly_add,
      realPoly_mul, realPoly_X]
    simp only [Fin.reduceEq, ↓reduceIte, realPoly_one, realPoly_zero, mul_one, mul_zero,
      add_zero, zero_add]
    linear_combination heuler - x 1 * hharm_x + realPoly (MvPolynomial.pderiv 1 pp) x * hdeg
  · have heuler := euler_pderiv h_hom hℓ 2 x
    rw [Fin.sum_univ_three] at heuler
    simp only [cyclicPair, toroidalPoly, map_sub, pderiv_mul_X, realPoly_sub, realPoly_add,
      realPoly_mul, realPoly_X]
    simp only [Fin.reduceEq, ↓reduceIte, realPoly_one, realPoly_zero, mul_one, mul_zero,
      add_zero, zero_add]
    linear_combination heuler - x 2 * hharm_x + realPoly (MvPolynomial.pderiv 2 pp) x * hdeg

private lemma integral_toroidal_testField {Om : Set E3} {pp : MvPolynomial (Fin 3) ℝ} {ℓ : ℕ}
    (h_hom : pp.IsHomogeneous ℓ) (hℓ : 1 ≤ ℓ) (h_harm : polyLaplacian pp = 0)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (htsupp : tsupport φ ⊆ Om)
    (k : Fin 3) :
    ∫ x in Om, inner ℝ (toroidal pp x) (testField φ (cyclicPair k).1 (cyclicPair k).2 x) =
      ∫ x in Om, φ x * (((ℓ : ℝ) + 1) * realPoly (MvPolynomial.pderiv k pp) x) := by
  set i := (cyclicPair k).1
  set j := (cyclicPair k).2
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_infty
  have htest_zero_out : ∀ x, x ∉ tsupport φ → testField φ i j x = 0 := by
    intro x hx
    simp [testField, fderiv_eq_zero_of_notMem_tsupport hx]
  have h1 : ∫ x in Om, inner ℝ (toroidal pp x) (testField φ i j x) =
      ∫ x : E3, inner ℝ (toroidal pp x) (testField φ i j x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [htest_zero_out x (fun hmem => hx (htsupp hmem)), inner_zero_right]
  have h2 : ∫ x in Om, φ x * (((ℓ : ℝ) + 1) * realPoly (MvPolynomial.pderiv k pp) x) =
      ∫ x : E3, φ x * (((ℓ : ℝ) + 1) * realPoly (MvPolynomial.pderiv k pp) x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hφ0 : φ x = 0 := by
        by_contra hne
        exact hx (htsupp (subset_tsupport φ (Function.mem_support.mpr hne)))
      rw [hφ0, zero_mul]
  rw [h1, h2]
  have hint_eq : (fun x : E3 => inner ℝ (toroidal pp x) (testField φ i j x)) =
      fun x : E3 => realPoly (toroidalPoly pp i) x * fderiv ℝ φ x (basisVec j) -
        realPoly (toroidalPoly pp j) x * fderiv ℝ φ x (basisVec i) := by
    ext x
    rw [inner_testField, toroidal_apply, toroidal_apply]
  rw [hint_eq]
  have hi_int : Integrable (fun x : E3 => realPoly (toroidalPoly pp i) x * fderiv ℝ φ x (basisVec j)) volume :=
    ((contDiff_realPoly _).continuous.mul
      ((hφ1.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hsupp (basisVec j)).mul_left
  have hj_int : Integrable (fun x : E3 => realPoly (toroidalPoly pp j) x * fderiv ℝ φ x (basisVec i)) volume :=
    ((contDiff_realPoly _).continuous.mul
      ((hφ1.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hsupp (basisVec i)).mul_left
  rw [integral_sub hi_int hj_int,
    integral_mul_fderiv_basisVec _ _ ((contDiff_realPoly _).of_le one_le_infty) hφ1 hsupp j,
    integral_mul_fderiv_basisVec _ _ ((contDiff_realPoly _).of_le one_le_infty) hφ1 hsupp i]
  have hi'_int : Integrable (fun x : E3 => fderiv ℝ (realPoly (toroidalPoly pp i)) x (basisVec j) * φ x) volume :=
    (((((contDiff_realPoly _).of_le one_le_infty).continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hφ1.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  have hj'_int : Integrable (fun x : E3 => fderiv ℝ (realPoly (toroidalPoly pp j)) x (basisVec i) * φ x) volume :=
    (((((contDiff_realPoly _).of_le one_le_infty).continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hφ1.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← integral_sub hj'_int hi'_int]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [fderiv_realPoly_basisVec, fderiv_realPoly_basisVec]
  dsimp only [i, j]
  have hcurl := curl_toroidal_eq h_hom hℓ h_harm k x
  rw [realPoly_sub] at hcurl
  linear_combination φ x * hcurl

private lemma eq_zero_on_of_integral_mul_eq_zero {Om : Set E3} (hO : IsOpen Om)
    {f : E3 → ℝ} (hf : Continuous f)
    (hint : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Om →
      ∫ x in Om, φ x * f x = 0) :
    ∀ x ∈ Om, f x = 0 := by
  have hle : ∀ (g : E3 → ℝ), Continuous g →
      (∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Om →
        ∫ x in Om, φ x * g x = 0) →
      ∀ x ∈ Om, g x ≤ 0 := by
    intro g hg hg_int x₀ hx₀
    by_contra hpos
    push_neg at hpos
    have hopen : IsOpen (Om ∩ {x : E3 | 0 < g x}) := hO.inter (isOpen_lt continuous_const hg)
    obtain ⟨r₂, hr₂, hball⟩ := Metric.isOpen_iff.mp hopen x₀ ⟨hx₀, hpos⟩
    set r : ℝ := r₂ / 2
    have hr : 0 < r := half_pos hr₂
    have hcb : Metric.closedBall x₀ r ⊆ Om ∩ {x : E3 | 0 < g x} :=
      (Metric.closedBall_subset_ball (half_lt_self hr₂)).trans hball
    let B : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    have htsupp : tsupport (B : E3 → ℝ) ⊆ Om := by
      rw [B.tsupport_eq]
      exact hcb.trans Set.inter_subset_left
    have hB_zero : ∀ x : E3, x ∉ Metric.closedBall x₀ r → B x = 0 := by
      intro x hx
      by_contra hne
      have hmem : x ∈ tsupport (B : E3 → ℝ) := subset_tsupport _ (Function.mem_support.mpr hne)
      rw [B.tsupport_eq] at hmem
      exact hx hmem
    have hnonneg : ∀ x : E3, 0 ≤ B x * g x := by
      intro x
      by_cases hx : x ∈ Metric.closedBall x₀ r
      · exact mul_nonneg B.nonneg (le_of_lt (hcb hx).2)
      · rw [hB_zero x hx, zero_mul]
    have hBg_int : Integrable (fun x : E3 => B x * g x) volume :=
      (B.continuous.mul hg).integrable_of_hasCompactSupport B.hasCompactSupport.mul_right
    have hBg_zero : ∫ x : E3, B x * g x = 0 := by
      have h_eq : ∫ x in Om, B x * g x = ∫ x : E3, B x * g x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hB_zero x (fun hmem => hx (hcb hmem).1), zero_mul]
      rw [← h_eq]
      exact hg_int B B.contDiff B.hasCompactSupport htsupp
    have h_ae : (fun x : E3 => B x * g x) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnonneg) hBg_int).mp hBg_zero
    have hBx₀ : B x₀ = 1 :=
      B.one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt B.rIn_pos))
    have hU_open : IsOpen {x : E3 | 0 < B x * g x} :=
      isOpen_lt continuous_const (B.continuous.mul hg)
    have hU_ne : volume {x : E3 | 0 < B x * g x} ≠ 0 :=
      hU_open.measure_ne_zero volume ⟨x₀, by simp [hBx₀, hpos]⟩
    have hU_zero : volume {x : E3 | 0 < B x * g x} = 0 :=
      measure_mono_null (fun x hx => ne_of_gt hx) (ae_iff.mp h_ae)
    exact hU_ne hU_zero
  intro x hx
  have h1 := hle f hf hint x hx
  have h2 := hle (fun y => -f y) hf.neg (fun φ hφ hsupp htsupp => by
    simp only [mul_neg, integral_neg, hint φ hφ hsupp htsupp, neg_zero]) x hx
  linarith

private lemma realPoly_line (q : MvPolynomial (Fin 3) ℝ) (x₀ v : E3) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, realPoly q (x₀ + t • v) = p.eval t := by
  induction q using MvPolynomial.induction_on
  · rename_i a
    exact ⟨Polynomial.C a, fun t => by simp [realPoly_C]⟩
  · rename_i q₁ q₂ h₁ h₂
    rcases h₁ with ⟨p₁, hp₁⟩
    rcases h₂ with ⟨p₂, hp₂⟩
    exact ⟨p₁ + p₂, fun t => by simp [realPoly_add, hp₁ t, hp₂ t]⟩
  · rename_i q₁ i h₁
    rcases h₁ with ⟨p₁, hp₁⟩
    refine ⟨p₁ * (Polynomial.C (x₀ i) + Polynomial.X * Polynomial.C (v i)), fun t => ?_⟩
    simp only [realPoly_mul, realPoly_X, hp₁ t, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma realPoly_eq_zero_of_eq_zero_on_open {q : MvPolynomial (Fin 3) ℝ} {Om : Set E3}
    (hO : IsOpen Om) (hne : Om.Nonempty) (hzero : ∀ x ∈ Om, realPoly q x = 0) (x : E3) :
    realPoly q x = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO x₀ hx₀
  obtain ⟨p, hp⟩ := realPoly_line q x₀ (x - x₀)
  set δ : ℝ := r / (‖x - x₀‖ + 1)
  have hδ_pos : 0 < δ := by positivity
  have hp_zero : ∀ t : ℝ, 0 < t → t < δ → p.eval t = 0 := by
    intro t ht0 htδ
    rw [← hp t]
    apply hzero
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht0]
    have h1 : t * ‖x - x₀‖ < δ * (‖x - x₀‖ + 1) := by
      have hlt : ‖x - x₀‖ < ‖x - x₀‖ + 1 := by linarith
      nlinarith [norm_nonneg (x - x₀)]
    have h2 : δ * (‖x - x₀‖ + 1) = r := div_mul_cancel₀ r (by positivity)
    linarith
  have hp_eq : p = 0 := by
    classical
    by_contra hne_p
    let seq : ℕ → ℝ := fun n => δ / ((n : ℝ) + 2)
    have hinj : Function.Injective seq := by
      intro m n hmn
      have h1 : ((m : ℝ) + 2) ≠ 0 := by positivity
      have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
      have h3 : δ * ((n : ℝ) + 2) = δ * ((m : ℝ) + 2) := (div_eq_div_iff h1 h2).mp hmn
      have h4 : (n : ℝ) + 2 = (m : ℝ) + 2 := mul_left_cancel₀ (ne_of_gt hδ_pos) h3
      exact Nat.cast_injective (by linarith : (m : ℝ) = n)
    have hsub : Set.range seq ⊆ (p.roots.toFinset : Set ℝ) := by
      rintro _ ⟨n, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne_p, Polynomial.IsRoot.def]
      apply hp_zero (seq n) (by positivity)
      exact div_lt_self hδ_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (Set.infinite_range_of_injective hinj) (p.roots.toFinset.finite_toSet.subset hsub)
  have h1 := hp 1
  have hx1 : x₀ + (1 : ℝ) • (x - x₀) = x := by rw [one_smul]; abel
  rw [hx1, hp_eq, Polynomial.eval_zero] at h1
  exact h1

/-- A combination of the toroidal fields of independent multipoles that is a gradient on a
nonempty open set vanishes. -/
theorem toroidal_independent {ι : Type*} [Fintype ι] (SS : MultipoleFamily ι) {Om : Set E3}
    (hO : IsOpen Om) (hne : Om.Nonempty) (lam : ι → ℝ) {GG : L2V Om} (hG : GG ∈ gradSpace Om)
    (h : (fun xx => ∑ al, lam al • toroidal (SS.poly al) xx) =ᵐ[(volume : Measure E3).restrict Om] GG) :
    lam = 0 := by
  let P : MvPolynomial (Fin 3) ℝ := ∑ al : ι, (lam al * ((SS.deg al : ℝ) + 1)) • SS.poly al
  have hP_deriv_zero_Om : ∀ (k : Fin 3), ∀ x ∈ Om, realPoly (MvPolynomial.pderiv k P) x = 0 := by
    intro k
    refine eq_zero_on_of_integral_mul_eq_zero hO (contDiff_realPoly _).continuous ?_
    intro φ hφ hsupp htsupp
    set i := (cyclicPair k).1
    set j := (cyclicPair k).2
    have hGG0 : ∫ x in Om, inner ℝ (GG x) (testField φ i j x) = 0 :=
      integral_gradSpace_testField hG hφ hsupp htsupp i j
    have hsum0 : ∫ x in Om, inner ℝ (∑ al : ι, lam al • toroidal (SS.poly al) x)
        (testField φ i j x) = 0 := by
      rw [← hGG0]
      refine integral_congr_ae ?_
      filter_upwards [h] with x hx
      rw [hx]
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_infty
    have htest_cont : Continuous (testField φ i j) :=
      (((hφ1.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const).sub
        (((hφ1.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const)
    have htest_supp : HasCompactSupport (testField φ i j) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx => ?_
      by_contra hnot
      exact hx (by simp [testField, fderiv_eq_zero_of_notMem_tsupport hnot])
    have hterm_int : ∀ al : ι,
        Integrable (fun x : E3 => lam al * inner ℝ (toroidal (SS.poly al) x) (testField φ i j x))
          ((volume : Measure E3).restrict Om) := by
      intro al
      have hcont : Continuous (fun x : E3 =>
          lam al * inner ℝ (toroidal (SS.poly al) x) (testField φ i j x)) :=
        continuous_const.mul ((continuous_toroidal (SS.poly al)).inner htest_cont)
      have hsupp' : HasCompactSupport (fun x : E3 =>
          lam al * inner ℝ (toroidal (SS.poly al) x) (testField φ i j x)) := by
        refine HasCompactSupport.of_support_subset_isCompact htest_supp fun x hx => ?_
        by_contra hnot
        have h0 : testField φ i j x = 0 := by
          by_contra hne'
          exact hnot (subset_tsupport _ (Function.mem_support.mpr hne'))
        exact hx (by simp [h0])
      exact (hcont.integrable_of_hasCompactSupport hsupp').integrableOn
    have hsum_expand :
        (fun x : E3 => inner ℝ (∑ al : ι, lam al • toroidal (SS.poly al) x) (testField φ i j x)) =
        fun x : E3 => ∑ al : ι, lam al * inner ℝ (toroidal (SS.poly al) x) (testField φ i j x) := by
      ext x
      simp [sum_inner, real_inner_smul_left]
    rw [hsum_expand, integral_sum_aux Finset.univ (fun al _ => hterm_int al)] at hsum0
    simp_rw [integral_const_mul] at hsum0
    have hterm_eq : ∀ al : ι,
        lam al * ∫ x in Om, inner ℝ (toroidal (SS.poly al) x) (testField φ i j x) =
        ∫ x in Om, φ x * (lam al * ((SS.deg al : ℝ) + 1) *
          realPoly (MvPolynomial.pderiv k (SS.poly al)) x) := by
      intro al
      rw [integral_toroidal_testField (SS.homogeneous al) (SS.deg_pos al) (SS.harmonic al)
        hφ hsupp htsupp k, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      ring
    simp_rw [hterm_eq] at hsum0
    have hterm_int2 : ∀ al : ι,
        Integrable (fun x : E3 =>
          φ x * (lam al * ((SS.deg al : ℝ) + 1) *
            realPoly (MvPolynomial.pderiv k (SS.poly al)) x))
          ((volume : Measure E3).restrict Om) := by
      intro al
      have hcont : Continuous (fun x : E3 =>
          φ x * (lam al * ((SS.deg al : ℝ) + 1) *
            realPoly (MvPolynomial.pderiv k (SS.poly al)) x)) :=
        hφ1.continuous.mul (continuous_const.mul (contDiff_realPoly _).continuous)
      exact (hcont.integrable_of_hasCompactSupport hsupp.mul_right).integrableOn
    rw [← integral_sum_aux Finset.univ (fun al _ => hterm_int2 al)] at hsum0
    rw [← hsum0]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [P, map_sum, pderiv_smul, realPoly_sum, realPoly_smul, Finset.mul_sum]
  have hP_deriv_zero : ∀ (k : Fin 3) (x : E3), realPoly (MvPolynomial.pderiv k P) x = 0 :=
    fun k x => realPoly_eq_zero_of_eq_zero_on_open hO hne (hP_deriv_zero_Om k) x
  have hP_const : ∀ x : E3, realPoly P x = realPoly P 0 := by
    intro x
    let g : ℝ → ℝ := fun t => realPoly P (t • x)
    have hg : ∀ t : ℝ, HasDerivAt g 0 t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ => s • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      have hcomp := (hasFDerivAt_realPoly P (t • x)).comp_hasDerivAt t hlin
      have hval : (∑ ii : Fin 3, realPoly (MvPolynomial.pderiv ii P) (t • x) • coordCLM ii) x = 0 := by
        simp [hP_deriv_zero]
      rw [hval] at hcomp
      exact hcomp
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) zero_lt_one
      (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => hg t)
    have hsub : g 1 - g 0 = 0 := by
      simp only [sub_zero, div_one] at hc
      exact hc.symm
    have h1 : g 1 = realPoly P x := by simp [g]
    have h0 : g 0 = realPoly P 0 := by simp [g]
    linarith
  have hP_zero_at_zero : realPoly P 0 = 0 := by
    simp only [P, realPoly_sum, realPoly_smul]
    refine Finset.sum_eq_zero fun al _ => ?_
    have h0 := realPoly_smul_of_isHomogeneous (SS.homogeneous al) 0 0
    have hdeg_ne : SS.deg al ≠ 0 := by have := SS.deg_pos al; omega
    simp only [zero_smul, zero_pow hdeg_ne, zero_mul] at h0
    rw [h0, mul_zero]
  have hP_zero : ∀ x : E3, realPoly P x = 0 := fun x => (hP_const x).trans hP_zero_at_zero
  ext be
  simp only [Pi.zero_apply]
  haveI : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) (1 : ℝ))
  have h_int : ∀ al : ι,
      Integrable (fun ww : S2 => realPoly (SS.poly al) ww * realPoly (SS.poly be) ww) sphereMeasure := by
    intro al
    exact (((contDiff_realPoly _).continuous.comp continuous_subtype_val).mul
      ((contDiff_realPoly _).continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h0 : ∫ ww : S2, (∑ al : ι, (lam al * ((SS.deg al : ℝ) + 1)) *
      (realPoly (SS.poly al) ww * realPoly (SS.poly be) ww)) ∂sphereMeasure = 0 := by
    have heq : (fun ww : S2 => ∑ al : ι, (lam al * ((SS.deg al : ℝ) + 1)) *
        (realPoly (SS.poly al) ww * realPoly (SS.poly be) ww)) = 0 := by
      ext ww
      have hPww := hP_zero ww
      simp only [P, realPoly_sum, realPoly_smul] at hPww
      simp only [Pi.zero_apply]
      calc ∑ al : ι, lam al * ((SS.deg al : ℝ) + 1) *
            (realPoly (SS.poly al) ww * realPoly (SS.poly be) ww)
        _ = (∑ al : ι, lam al * ((SS.deg al : ℝ) + 1) * realPoly (SS.poly al) ww) *
              realPoly (SS.poly be) ww := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun al _ => ?_
            ring
        _ = 0 := by rw [hPww, zero_mul]
    rw [heq]
    simp
  rw [integral_sum_aux Finset.univ (fun al _ => (h_int al).const_mul _)] at h0
  simp_rw [integral_const_mul] at h0
  rw [Finset.sum_eq_single be
    (fun al _ hne => by rw [SS.orthogonal al be hne, mul_zero])
    (fun hnot => absurd (Finset.mem_univ be) hnot)] at h0
  rw [SS.norm_self be] at h0
  have hpos1 : (0 : ℝ) < (SS.deg be : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < 4 * Real.pi / (2 * (SS.deg be : ℝ) + 1) := by
    have := Real.pi_pos
    positivity
  rcases mul_eq_zero.mp h0 with h1 | h2
  · rcases mul_eq_zero.mp h1 with hlam | hdeg
    · exact hlam
    · linarith
  · linarith

end DynamoLaws
