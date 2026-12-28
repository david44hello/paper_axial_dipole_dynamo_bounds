-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Induction.WeakGradient

/-!
# Testing the equation of `g` with `g` itself
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient ENNReal Convolution

/-! ### Coordinates and rotations -/

private lemma tl_ext {xx yy : E3} (h0 : xx 0 = yy 0) (h1 : xx 1 = yy 1) (h2 : xx 2 = yy 2) :
    xx = yy := by
  ext ii
  fin_cases ii
  · exact h0
  · exact h1
  · exact h2

private lemma tl_coord (kk : Fin 3) : Continuous (fun yy : E3 => yy kk) := by fun_prop

private lemma tl_basis (ii jj : Fin 3) : basisVec ii jj = if jj = ii then 1 else 0 := by
  by_cases h : jj = ii
  · subst h; simp [basisVec]
  · simp [basisVec, h]

private lemma tl_inner (xx yy : E3) : ⟪xx, yy⟫ = xx 0 * yy 0 + xx 1 * yy 1 + xx 2 * yy 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private def rotLin (tt : ℝ) : E3 →ₗᵢ[ℝ] E3 where
  toFun := rotZ tt
  map_add' xx yy := by
    apply tl_ext <;> simp [rotZ] <;> ring
  map_smul' cc xx := by
    apply tl_ext <;> simp [rotZ] <;> ring
  norm_map' xx := norm_rotZ tt xx

private def rotEquiv (tt : ℝ) : E3 ≃ₗᵢ[ℝ] E3 := (rotLin tt).toLinearIsometryEquiv rfl

private lemma rotEquiv_apply (tt : ℝ) (xx : E3) : rotEquiv tt xx = rotZ tt xx := rfl

/-- The square of the distance from the axis. -/
private def sq2 (xx : E3) : ℝ := xx 0 ^ 2 + xx 1 ^ 2

/-- The horizontal part of the position. -/
private def hor (xx : E3) : E3 := !₂[xx 0, xx 1, 0]

private lemma sq2_nonneg (xx : E3) : 0 ≤ sq2 xx := by unfold sq2; positivity

private lemma sq2_contDiff {nn : ℕ∞} : ContDiff ℝ nn sq2 := by unfold sq2; fun_prop

private lemma sq2_rot (tt : ℝ) (xx : E3) : sq2 (rotZ tt xx) = sq2 xx := by
  simp only [sq2, rotZ, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (xx 0 ^ 2 + xx 1 ^ 2) * Real.sin_sq_add_cos_sq tt

private lemma hor_cont : Continuous hor := by unfold hor; fun_prop

private lemma inner_hor (xx yy : E3) : ⟪hor xx, yy⟫ = xx 0 * yy 0 + xx 1 * yy 1 := by
  rw [tl_inner]; simp [hor]

private lemma inner_hor_self (xx : E3) : ⟪hor xx, hor xx⟫ = sq2 xx := by
  rw [inner_hor]; simp [hor, sq2]; ring

private lemma azimuthal_ne_iff (xx : E3) : azimuthal xx ≠ 0 ↔ 0 < sq2 xx := by
  have h0 : azimuthal xx 0 = -xx 1 := by simp [azimuthal, cross, basisVec]
  have h1 : azimuthal xx 1 = xx 0 := by simp [azimuthal, cross, basisVec]
  have h2 : azimuthal xx 2 = 0 := by simp [azimuthal, cross, basisVec]
  constructor
  · intro h
    refine lt_of_le_of_ne (sq2_nonneg xx) fun h3 => h ?_
    unfold sq2 at h3
    have a0 : xx 0 = 0 := by nlinarith [sq_nonneg (xx 0), sq_nonneg (xx 1)]
    have a1 : xx 1 = 0 := by nlinarith [sq_nonneg (xx 0), sq_nonneg (xx 1)]
    exact tl_ext (by rw [h0, a1]; simp) (by rw [h1, a0]; simp) (by rw [h2]; simp)
  · intro h h3
    rw [h3] at h0 h1
    simp only [PiLp.zero_apply] at h0 h1
    have a1 : xx 1 = 0 := by linarith
    rw [sq2, a1, ← h1] at h
    simp at h

/-! ### Algebra of gradients -/

private lemma gr_of {ff : E3 → ℝ} (hf : ContDiff ℝ 1 ff) (xx : E3) : HasGradientAt ff (∇ ff xx) xx :=
  (hf.differentiable one_ne_zero xx).hasGradientAt

private lemma gr_mul {ff hh : E3 → ℝ} {f1 h1 : E3} {xx : E3} (hf : HasGradientAt ff f1 xx)
    (hh1 : HasGradientAt hh h1 xx) :
    HasGradientAt (fun yy => ff yy * hh yy) (ff xx • h1 + hh xx • f1) xx := by
  rw [hasGradientAt_iff_hasFDerivAt] at *
  have h2 := hf.mul hh1
  rw [map_add, map_smul, map_smul]
  exact h2

private lemma gr_comp {ff : E3 → ℝ} {f1 : E3} {xx : E3} {ph : ℝ → ℝ} {p1 : ℝ}
    (hp : HasDerivAt ph p1 (ff xx)) (hf : HasGradientAt ff f1 xx) :
    HasGradientAt (fun yy => ph (ff yy)) (p1 • f1) xx := by
  rw [hasGradientAt_iff_hasFDerivAt] at *
  have h2 := hp.comp_hasFDerivAt xx hf
  rw [map_smul]
  exact h2

private lemma gr_sq2 (xx : E3) : HasGradientAt sq2 ((2 : ℝ) • hor xx) xx := by
  have h1 := gr_of (sq2_contDiff (nn := 1)) xx
  convert h1 using 1
  have hk : ∀ kk : Fin 3, HasFDerivAt (fun yy : E3 => yy kk) (EuclideanSpace.proj kk : E3 →L[ℝ] ℝ) xx :=
    fun kk => (EuclideanSpace.proj kk : E3 →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt sq2 _ xx := ((hk 0).pow 2).add ((hk 1).pow 2)
  apply ext_inner_right ℝ
  intro vv
  rw [inner_gradient_left, h2.fderiv, real_inner_smul_left, inner_hor]
  simp
  ring

/-! ### The cut-off function -/

private def th (tt : ℝ) : ℝ := Real.smoothTransition (tt - 1)

private lemma th_contDiff {nn : ℕ∞} : ContDiff ℝ nn th :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private lemma th_zero {tt : ℝ} (h : tt ≤ 1) : th tt = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma th_one {tt : ℝ} (h : 2 ≤ tt) : th tt = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma th_nonneg (tt : ℝ) : 0 ≤ th tt := Real.smoothTransition.nonneg _

private lemma th_le_one (tt : ℝ) : th tt ≤ 1 := Real.smoothTransition.le_one _

private lemma dth_left {tt : ℝ} (h : tt ≤ 1) : deriv th tt = 0 := by
  have h1 : IsLocalMin th tt := .of_forall fun xx => by rw [th_zero h]; exact th_nonneg xx
  exact h1.deriv_eq_zero

private lemma dth_right {tt : ℝ} (h : 2 ≤ tt) : deriv th tt = 0 := by
  have h1 : IsLocalMax th tt := .of_forall fun xx => by rw [th_one h]; exact th_le_one xx
  exact h1.deriv_eq_zero

private lemma th_deriv (tt : ℝ) : HasDerivAt th (deriv th tt) tt :=
  ((th_contDiff (nn := 1)).differentiable one_ne_zero tt).hasDerivAt

private lemma dth_cont : Continuous (deriv th) := (th_contDiff (nn := 1)).continuous_deriv le_rfl

private lemma dth_bdd : ∃ MM : ℝ, 0 ≤ MM ∧ ∀ tt, |deriv th tt| ≤ MM := by
  obtain ⟨MM, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    dth_cont.continuousOn
  refine ⟨max MM 0, le_max_right _ _, fun tt => ?_⟩
  rcases le_total tt 1 with h | h
  · rw [dth_left h]; simp
  rcases le_total 2 tt with h2 | h2
  · rw [dth_right h2]; simp
  · exact (hM tt ⟨h, h2⟩).trans (le_max_left _ _)

/-! ### The cut-off near zero of the values -/

private def be (nn : ℕ) (yy : ℝ) : ℝ := yy * th ((nn + 1) * yy ^ 2)

private def db (nn : ℕ) (yy : ℝ) : ℝ :=
  th ((nn + 1) * yy ^ 2) + 2 * ((nn + 1) * yy ^ 2) * deriv th ((nn + 1) * yy ^ 2)

private lemma be_deriv (nn : ℕ) (yy : ℝ) : HasDerivAt (be nn) (db nn yy) yy := by
  have h1 : HasDerivAt (fun zz : ℝ => ((nn : ℝ) + 1) * zz ^ 2) ((nn + 1) * (2 * yy)) yy := by
    simpa using (hasDerivAt_pow 2 yy).const_mul ((nn : ℝ) + 1)
  have h2 : HasDerivAt (be nn) _ yy := (hasDerivAt_id yy).mul ((th_deriv _).comp yy h1)
  have h3 : db nn yy = 1 * th ((nn + 1) * yy ^ 2)
      + yy * (deriv th ((nn + 1) * yy ^ 2) * ((nn + 1) * (2 * yy))) := by
    unfold db; ring
  rw [h3]
  exact h2

private lemma be_contDiff (nn : ℕ) : ContDiff ℝ 1 (be nn) := by
  unfold be
  exact contDiff_id.mul ((th_contDiff (nn := 1)).comp (by fun_prop))

private lemma db_cont (nn : ℕ) : Continuous (db nn) := by
  have h1 : Continuous th := (th_contDiff (nn := 1)).continuous
  have h2 := dth_cont
  unfold db
  fun_prop

private lemma be_abs (nn : ℕ) (yy : ℝ) : |be nn yy| ≤ |yy| := by
  rw [be, abs_mul, abs_of_nonneg (th_nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (th_le_one _)

private lemma db_bdd : ∃ MM : ℝ, 0 ≤ MM ∧ ∀ nn yy, |db nn yy| ≤ MM := by
  obtain ⟨MM, h0, hM⟩ := dth_bdd
  refine ⟨1 + 4 * MM, by positivity, fun nn yy => ?_⟩
  unfold db
  set tt : ℝ := (nn + 1) * yy ^ 2 with htt
  have ht : 0 ≤ tt := by positivity
  have h1 : |th tt| ≤ 1 := by rw [abs_of_nonneg (th_nonneg _)]; exact th_le_one _
  have h2 : |2 * tt * deriv th tt| ≤ 4 * MM := by
    rcases le_total 2 tt with h | h
    · rw [dth_right h]; simpa using h0
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) (hM tt) (abs_nonneg _) (by norm_num)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma be_event {yy : ℝ} (hy : yy ≠ 0) :
    ∀ᶠ nn : ℕ in atTop, be nn yy = yy ∧ db nn yy = 1 := by
  have hy2 : 0 < yy ^ 2 := by positivity
  obtain ⟨NN, hN⟩ := exists_nat_gt (2 / yy ^ 2)
  filter_upwards [eventually_ge_atTop NN] with nn hn
  have h1 : (2 : ℝ) ≤ (nn + 1) * yy ^ 2 := by
    rw [div_lt_iff₀ hy2] at hN
    have : (NN : ℝ) ≤ nn := by exact_mod_cast hn
    nlinarith
  rw [be, db, th_one h1, dth_right h1]
  simp

private lemma be_zero (nn : ℕ) : be nn 0 = 0 := by simp [be]

private lemma be_small (nn : ℕ) {yy : ℝ} (h : (nn + 1) * yy ^ 2 ≤ 1) : be nn yy = 0 := by
  rw [be, th_zero h, mul_zero]

/-! ### The cut-off near the axis -/

private def rh (aa : ℝ) (xx : E3) : ℝ := th (aa * sq2 xx)

private def kp (aa : ℝ) (xx : E3) : ℝ := aa * deriv th (aa * sq2 xx)

private def qu (aa tt : ℝ) : ℝ := th (aa * tt) / tt

private lemma rh_contDiff (aa : ℝ) {nn : ℕ∞} : ContDiff ℝ nn (rh aa) :=
  th_contDiff.comp (contDiff_const.mul sq2_contDiff)

private lemma kp_cont (aa : ℝ) : Continuous (kp aa) :=
  continuous_const.mul (dth_cont.comp (continuous_const.mul (sq2_contDiff (nn := 1)).continuous))

private lemma rh_grad (aa : ℝ) (xx : E3) : HasGradientAt (rh aa) ((2 * kp aa xx) • hor xx) xx := by
  have h1 : HasDerivAt (fun tt => th (aa * tt)) (deriv th (aa * sq2 xx) * aa) (sq2 xx) := by
    have := (hasDerivAt_id (sq2 xx)).const_mul aa
    simp only [id, mul_one] at this
    exact (th_deriv (aa * sq2 xx)).comp (sq2 xx) this
  have h2 := gr_comp h1 (gr_sq2 xx)
  have h3 : (2 * kp aa xx) • hor xx = (deriv th (aa * sq2 xx) * aa) • (2 : ℝ) • hor xx := by
    rw [smul_smul, kp]
    congr 1
    ring
  rw [h3]
  exact h2

private lemma qu_mul {aa : ℝ} (tt : ℝ) : tt * qu aa tt = th (aa * tt) := by
  unfold qu
  rcases eq_or_ne tt 0 with h | h
  · subst h; simp [th_zero]
  · field_simp

private lemma qu_contDiff {aa : ℝ} (ha : 0 < aa) : ContDiff ℝ 1 (qu aa) := by
  rw [contDiff_iff_contDiffAt]
  intro tt
  rcases eq_or_ne tt 0 with h | h
  · subst h
    have h1 : qu aa =ᶠ[𝓝 0] fun _ => 0 := by
      have : ∀ᶠ tt : ℝ in 𝓝 0, tt < aa⁻¹ := eventually_lt_nhds (by positivity)
      filter_upwards [this] with tt ht
      rw [qu, th_zero, zero_div]
      have := mul_lt_mul_of_pos_left ht ha
      rw [mul_inv_cancel₀ ha.ne'] at this
      exact this.le
    exact contDiffAt_const.congr_of_eventuallyEq h1
  · unfold qu
    exact ((th_contDiff (nn := 1)).comp (contDiff_const.mul contDiff_id)).contDiffAt.div contDiffAt_id h

private lemma qu_deriv {aa : ℝ} (ha : 0 < aa) (tt : ℝ) :
    qu aa tt + tt * deriv (qu aa) tt = aa * deriv th (aa * tt) := by
  have h1 : HasDerivAt (qu aa) (deriv (qu aa) tt) tt :=
    ((qu_contDiff ha).differentiable one_ne_zero tt).hasDerivAt
  have h2 := (hasDerivAt_id tt).mul h1
  have h3 : HasDerivAt (fun zz => th (aa * zz)) (deriv th (aa * tt) * aa) tt := by
    have := (hasDerivAt_id tt).const_mul aa
    simp only [id, mul_one] at this
    exact (th_deriv (aa * tt)).comp tt this
  have h4 : (id * qu aa) = fun zz => th (aa * zz) := by
    funext zz
    exact qu_mul zz
  rw [h4] at h2
  have := h2.unique h3
  simp only [id, one_mul] at this
  linarith

/-! ### Mollification with a radial kernel -/

/-- A radial smooth probability density supported in the ball of radius `rr`. -/
private lemma exists_kernel {rr : ℝ} (hr : 0 < rr) : ∃ ke : E3 → ℝ, ContDiff ℝ ∞ ke ∧
    HasCompactSupport ke ∧ Function.support ke ⊆ Metric.ball 0 rr ∧ (∀ yy, 0 ≤ ke yy) ∧
    (∫ yy, ke yy = 1) ∧ ∀ tt yy, ke (rotZ tt yy) = ke yy := by
  set k0 : E3 → ℝ := fun yy => Real.smoothTransition (1 - ‖yy‖ ^ 2 / rr ^ 2) with hk0
  have c0 : ContDiff ℝ ∞ k0 :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))
  have s0 : Function.support k0 ⊆ Metric.ball 0 rr := by
    intro yy hy
    rw [Metric.mem_ball, dist_zero_right]
    by_contra h
    push Not at h
    apply hy
    apply Real.smoothTransition.zero_of_nonpos
    have : 1 ≤ ‖yy‖ ^ 2 / rr ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have cs : HasCompactSupport k0 := HasCompactSupport.intro (isCompact_closedBall (0 : E3) rr) (by
    intro yy hy
    by_contra h
    exact hy (Metric.ball_subset_closedBall (s0 h)))
  have n0 : ∀ yy, 0 ≤ k0 yy := fun yy => Real.smoothTransition.nonneg _
  have ip : 0 < ∫ yy, k0 yy := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) c0.continuous cs n0 ?_
    simp [hk0]
  refine ⟨fun yy => (∫ zz, k0 zz)⁻¹ * k0 yy, contDiff_const.mul c0, cs.mul_left, ?_, ?_, ?_, ?_⟩
  · intro yy hy
    exact s0 (right_ne_zero_of_mul hy)
  · exact fun yy => mul_nonneg (inv_nonneg.2 ip.le) (n0 yy)
  · rw [integral_const_mul, inv_mul_cancel₀ ip.ne']
  · intro tt yy
    simp only [hk0, norm_rotZ]

private lemma conv_tendsto {VV : Type*} [NormedAddCommGroup VV] [NormedSpace ℝ VV] [CompleteSpace VV]
    {GG : E3 → VV} (hG : Continuous GG) {ke : ℕ → E3 → ℝ} {rr : ℕ → ℝ} (hr : Tendsto rr atTop (𝓝 0))
    (hs : ∀ nn, Function.support (ke nn) ⊆ Metric.ball 0 (rr nn)) (h0 : ∀ nn yy, 0 ≤ ke nn yy)
    (h1 : ∀ nn, ∫ yy, ke nn yy = 1) (xx : E3) :
    Tendsto (fun nn => (ke nn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] GG) xx) atTop (𝓝 (GG xx)) := by
  rw [Metric.tendsto_atTop]
  intro ep hep
  obtain ⟨de, hde, hc⟩ := Metric.continuous_iff.1 hG xx (ep / 2) (by positivity)
  obtain ⟨NN, hN⟩ := eventually_atTop.1 (hr.eventually (eventually_lt_nhds hde))
  refine ⟨NN, fun nn hn => ?_⟩
  refine lt_of_le_of_lt (dist_convolution_le (by positivity) (hs nn) (h0 nn) (h1 nn)
    hG.aestronglyMeasurable (fun yy hy => (hc yy ?_).le)) (half_lt_self hep)
  exact (Metric.mem_ball.1 hy).trans (hN nn hn)

private lemma conv_bound {VV : Type*} [NormedAddCommGroup VV] [NormedSpace ℝ VV] [CompleteSpace VV]
    {GG : E3 → VV} (hG : Continuous GG) {CC : ℝ} (hC : ∀ yy, ‖GG yy‖ ≤ CC) {ke : E3 → ℝ} {rr : ℝ}
    (hs : Function.support ke ⊆ Metric.ball 0 rr) (h0 : ∀ yy, 0 ≤ ke yy)
    (h1 : ∫ yy, ke yy = 1) (xx : E3) :
    ‖(ke ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] GG) xx‖ ≤ CC := by
  rw [← dist_zero_right]
  exact dist_convolution_le ((norm_nonneg _).trans (hC xx)) hs h0 h1 hG.aestronglyMeasurable
    (fun yy _ => by rw [dist_zero_right]; exact hC yy)

private lemma norm_gradient (ff : E3 → ℝ) (xx : E3) : ‖∇ ff xx‖ = ‖fderiv ℝ ff xx‖ :=
  (InnerProductSpace.toDual ℝ E3).symm.norm_map _

private lemma exists_approx {ps : E3 → ℝ} (hp : ContDiff ℝ 1 ps) (hs : HasCompactSupport ps)
    {UU : Set E3} (hU : IsOpen UU) (hsub : tsupport ps ⊆ UU)
    (hax : ∀ tt : ℝ, ∀ xx, ps (rotZ tt xx) = ps xx) :
    ∃ KK : Set E3, IsCompact KK ∧ KK ⊆ UU ∧ ∃ CC : ℝ, ∃ pn : ℕ → E3 → ℝ,
      (∀ nn, ContDiff ℝ ∞ (pn nn) ∧ HasCompactSupport (pn nn) ∧ tsupport (pn nn) ⊆ KK ∧
        (∀ tt : ℝ, ∀ xx, pn nn (rotZ tt xx) = pn nn xx) ∧
        ∀ xx, |pn nn xx| ≤ CC ∧ ‖∇ (pn nn) xx‖ ≤ CC) ∧
      ∀ xx, Tendsto (fun nn => pn nn xx) atTop (𝓝 (ps xx)) ∧
        Tendsto (fun nn => ∇ (pn nn) xx) atTop (𝓝 (∇ ps xx)) := by
  obtain ⟨r0, hr0, hth⟩ := hs.isCompact.exists_cthickening_subset_open hU hsub
  have hK : IsCompact (Metric.cthickening r0 (tsupport ps)) := hs.isCompact.cthickening
  have hrp : ∀ nn : ℕ, 0 < r0 / ((nn : ℝ) + 1) := fun nn => by positivity
  have hrle : ∀ nn : ℕ, r0 / ((nn : ℝ) + 1) ≤ r0 := fun nn =>
    div_le_self hr0.le (by linarith [(Nat.cast_nonneg nn : (0 : ℝ) ≤ nn)])
  have hrl : Tendsto (fun nn : ℕ => r0 / ((nn : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat r0 |>.comp (tendsto_add_atTop_nat 1) |>.congr
      (fun nn => by simp)
  choose ke k1 k2 k3 k4 k5 k6 using fun nn => exists_kernel (hrp nn)
  have cp := hp.continuous
  have cf : Continuous (fderiv ℝ ps) := hp.continuous_fderiv one_ne_zero
  obtain ⟨C1, hC1⟩ := hs.exists_bound_of_continuous cp
  obtain ⟨C2, hC2⟩ := (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous cf
  have hloc : ∀ nn, LocallyIntegrable (ke nn) volume := fun nn => (k1 nn).continuous.locallyIntegrable
  set pn : ℕ → E3 → ℝ := fun nn => ke nn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ps with hpn
  have hfd : ∀ nn xx, fderiv ℝ (pn nn) xx
      = (ke nn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ ps) xx := by
    intro nn xx
    have h1 := hs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (hloc nn) hp xx
    rw [h1.fderiv, convolution_def, convolution_def]
    rfl
  have hsupp : ∀ nn, Function.support (pn nn) ⊆ Metric.cthickening r0 (tsupport ps) := by
    intro nn xx hx
    by_contra h
    apply hx
    rw [hpn]
    simp only [convolution_def]
    apply integral_eq_zero_of_ae
    refine .of_forall fun yy => ?_
    simp only [ContinuousLinearMap.lsmul_apply, Pi.zero_apply, smul_eq_mul]
    by_contra h2
    have h3 := k3 nn (left_ne_zero_of_mul h2)
    have h4 : xx - yy ∈ tsupport ps := subset_tsupport _ (right_ne_zero_of_mul h2)
    refine h (Metric.mem_cthickening_of_dist_le xx (xx - yy) r0 _ h4 ?_)
    rw [dist_eq_norm, sub_sub_cancel]
    rw [Metric.mem_ball, dist_zero_right] at h3
    exact h3.le.trans (hrle nn)
  have hts : ∀ nn, tsupport (pn nn) ⊆ Metric.cthickening r0 (tsupport ps) := fun nn =>
    closure_minimal (hsupp nn) hK.isClosed
  refine ⟨_, hK, hth, max C1 C2, pn, fun nn => ⟨?_, ?_, hts nn, ?_, fun xx => ⟨?_, ?_⟩⟩, fun xx => ⟨?_, ?_⟩⟩
  · exact (k2 nn).contDiff_convolution_left _ (k1 nn) cp.locallyIntegrable
  · exact hK.of_isClosed_subset (isClosed_tsupport _) (hts nn)
  · intro tt xx
    have hme : MeasurableEmbedding (rotEquiv tt) := (rotEquiv tt).toHomeomorph.measurableEmbedding
    simp only [hpn, convolution_def, ContinuousLinearMap.lsmul_apply]
    rw [← (rotEquiv tt).measurePreserving.integral_comp hme]
    refine integral_congr_ae (.of_forall fun yy => ?_)
    simp only
    rw [← rotEquiv_apply, ← map_sub, rotEquiv_apply, rotEquiv_apply, k6, hax]
  · exact (conv_bound cp hC1 (k3 nn) (k4 nn) (k5 nn) xx).trans (le_max_left _ _)
  · rw [norm_gradient, hfd]
    exact (conv_bound cf hC2 (k3 nn) (k4 nn) (k5 nn) xx).trans (le_max_right _ _)
  · exact conv_tendsto cp hrl k3 k4 k5 xx
  · have h1 := conv_tendsto cf hrl k3 k4 k5 xx
    have h2 := ((InnerProductSpace.toDual ℝ E3).symm.continuous.tendsto _).comp h1
    refine h2.congr fun nn => ?_
    simp only [Function.comp, ← hfd]
    rfl

/-! ### Passing to the limit under the integral -/

private lemma lim_mul {mm : Measure E3} {XX ps : E3 → ℝ} (hX : Integrable XX mm) {CC : ℝ}
    {pn : ℕ → E3 → ℝ} (hc : ∀ nn, Continuous (pn nn)) (hC : ∀ nn xx, |pn nn xx| ≤ CC)
    (hl : ∀ᵐ xx ∂mm, Tendsto (fun nn => pn nn xx) atTop (𝓝 (ps xx))) :
    Tendsto (fun nn => ∫ xx, pn nn xx * XX xx ∂mm) atTop (𝓝 (∫ xx, ps xx * XX xx ∂mm)) := by
  refine tendsto_integral_of_dominated_convergence (fun xx => CC * ‖XX xx‖) ?_ (hX.norm.const_mul CC) ?_ ?_
  · exact fun nn => (hc nn).aestronglyMeasurable.mul hX.aestronglyMeasurable
  · refine fun nn => .of_forall fun xx => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC nn xx) (norm_nonneg _)
  · filter_upwards [hl] with xx h
    exact h.mul_const _

private lemma lim_inner {mm : Measure E3} {VV : E3 → E3} {KK : Set E3} (hKm : MeasurableSet KK)
    (hV : IntegrableOn VV KK mm) {CC : ℝ} {pn : ℕ → E3 → ℝ} {ps : E3 → ℝ}
    (h1 : ∀ nn, ContDiff ℝ 1 (pn nn)) (hK : ∀ nn, tsupport (pn nn) ⊆ KK)
    (hC : ∀ nn xx, ‖∇ (pn nn) xx‖ ≤ CC)
    (hl : ∀ xx, Tendsto (fun nn => ∇ (pn nn) xx) atTop (𝓝 (∇ ps xx))) :
    Tendsto (fun nn => ∫ xx, ⟪VV xx, ∇ (pn nn) xx⟫ ∂mm) atTop (𝓝 (∫ xx, ⟪VV xx, ∇ ps xx⟫ ∂mm)) := by
  have hI : Integrable (KK.indicator VV) mm := hV.integrable_indicator hKm
  have he : ∀ nn xx, ⟪VV xx, ∇ (pn nn) xx⟫ = ⟪KK.indicator VV xx, ∇ (pn nn) xx⟫ := by
    intro nn xx
    by_cases hx : xx ∈ KK
    · rw [indicator_of_mem hx]
    · have h2 : ∇ (pn nn) xx = 0 := by
        rw [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hx (hK nn h)), map_zero]
      rw [h2, inner_zero_right, inner_zero_right]
  refine tendsto_integral_of_dominated_convergence (fun xx => ‖KK.indicator VV xx‖ * CC) ?_
    (hI.norm.mul_const CC) ?_ ?_
  · intro nn
    refine (hI.aestronglyMeasurable.inner (continuous_gradient (h1 nn)).aestronglyMeasurable).congr ?_
    exact .of_forall fun xx => (he nn xx).symm
  · refine fun nn => .of_forall fun xx => ?_
    rw [he]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC nn xx) (norm_nonneg _))
  · exact .of_forall fun xx => (tendsto_const_nhds).inner (hl xx)

private lemma int_smul {VV : Type*} [NormedAddCommGroup VV] [NormedSpace ℝ VV] {Om : Set E3}
    (hO : MeasurableSet Om) (hb : Bornology.IsBounded Om) {ff : E3 → ℝ} (hf : Continuous ff) {XX : E3 → VV}
    (hX : IntegrableOn XX Om) : IntegrableOn (fun xx => ff xx • XX xx) Om := by
  obtain ⟨CC, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.mono' (hX.norm.const_mul CC) (hf.aestronglyMeasurable.smul hX.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hO] with xx hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC xx (subset_closure hx)) (norm_nonneg _)

private lemma int_cont {VV : Type*} [NormedAddCommGroup VV] {Om : Set E3}
    (hb : Bornology.IsBounded Om) {XX : E3 → VV} (hX : Continuous XX) : IntegrableOn XX Om :=
  (hX.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

private lemma int_inner {Om : Set E3} (hO : MeasurableSet Om) (hb : Bornology.IsBounded Om) {ff uu : E3 → E3}
    (hf : Continuous ff) (hX : IntegrableOn uu Om) : IntegrableOn (fun xx => ⟪uu xx, ff xx⟫) Om := by
  obtain ⟨CC, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.mono' (hX.norm.mul_const CC) (hX.aestronglyMeasurable.inner hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hO] with xx hx
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hC xx (subset_closure hx)) (norm_nonneg _))

private lemma int_of_memLp {VV : Type*} [NormedAddCommGroup VV] {Om : Set E3}
    (hb : Bornology.IsBounded Om) {XX : E3 → VV} (hX : MemLp XX 2 (volume.restrict Om)) :
    IntegrableOn XX Om := by
  have hfin : IsFiniteMeasure ((volume : Measure E3).restrict Om) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  exact hX.integrable one_le_two

/-! ### The weak equation for `C¹` test functions -/

private lemma weak_C1 {Om : Set E3} (hO : IsOpen Om) (hb : Bornology.IsBounded Om)
    {gg dg QQ : E3 → ℝ} {uu : E3 → E3} {eta : ℝ} (hg : ContDiff ℝ 1 gg)
    (hdg : IntegrableOn dg Om) (hQ : IntegrableOn QQ Om) (hu : IntegrableOn uu Om)
    (hweak : ∀ ps : E3 → ℝ, ContDiff ℝ ∞ ps → HasCompactSupport ps →
      tsupport ps ⊆ Om ∩ {xx | azimuthal xx ≠ 0} → (∀ tt : ℝ, ∀ xx, ps (rotZ tt xx) = ps xx) →
      ∫ xx in Om, ps xx * dg xx
        = -(eta * ∫ xx in Om, (⟪∇ gg xx, ∇ ps xx⟫
              + 2 * gg xx * (xx 0 * ∇ ps xx 0 + xx 1 * ∇ ps xx 1) / (xx 0 ^ 2 + xx 1 ^ 2)))
          + (∫ xx in Om, gg xx * ⟪uu xx, ∇ ps xx⟫) + ∫ xx in Om, ps xx * QQ xx)
    {ps : E3 → ℝ} (hp : ContDiff ℝ 1 ps) (hs : HasCompactSupport ps)
    (hsub : tsupport ps ⊆ Om ∩ {xx | 0 < sq2 xx}) (hpax : ∀ tt : ℝ, ∀ xx, ps (rotZ tt xx) = ps xx) :
    ∫ xx in Om, ps xx * dg xx
      = -(eta * ∫ xx in Om, ⟪∇ gg xx + (2 * gg xx / sq2 xx) • hor xx, ∇ ps xx⟫)
          + (∫ xx in Om, ⟪gg xx • uu xx, ∇ ps xx⟫) + ∫ xx in Om, ps xx * QQ xx := by
  have hsc : Continuous sq2 := (sq2_contDiff (nn := 1)).continuous
  have hU : IsOpen (Om ∩ {xx | 0 < sq2 xx}) := hO.inter (isOpen_lt continuous_const hsc)
  obtain ⟨KK, hK, hKU, CC, pn, h1, h2⟩ := exists_approx hp hs hU hsub hpax
  have a1 : ∀ nn, ContDiff ℝ 1 (pn nn) := fun nn => (h1 nn).1.of_le (by exact_mod_cast le_top)
  have a2 : ∀ nn, tsupport (pn nn) ⊆ KK := fun nn => (h1 nn).2.2.1
  have a3 : ∀ nn xx, ‖∇ (pn nn) xx‖ ≤ CC := fun nn xx => ((h1 nn).2.2.2.2 xx).2
  have a4 : ∀ nn xx, |pn nn xx| ≤ CC := fun nn xx => ((h1 nn).2.2.2.2 xx).1
  have hKm := hK.isClosed.measurableSet
  have hV : IntegrableOn (fun xx => ∇ gg xx + (2 * gg xx / sq2 xx) • hor xx) KK (volume.restrict Om) := by
    have hcK : ContinuousOn (fun xx => ∇ gg xx + (2 * gg xx / sq2 xx) • hor xx) KK := by
      refine (continuous_gradient hg).continuousOn.add (ContinuousOn.fun_smul ?_ hor_cont.continuousOn)
      exact (continuous_const.mul hg.continuous).continuousOn.div hsc.continuousOn
        (fun xx hx => (hKU hx).2.ne')
    exact (hcK.integrableOn_compact hK).mono_measure Measure.restrict_le_self
  have hW : IntegrableOn (fun xx => gg xx • uu xx) KK (volume.restrict Om) :=
    (int_smul hO.measurableSet hb hg.continuous hu).integrableOn
  have t1 := lim_mul (mm := volume.restrict Om) hdg (fun nn => (a1 nn).continuous) a4
    (.of_forall fun xx => (h2 xx).1)
  have t2 := lim_inner (mm := volume.restrict Om) hKm hV a1 a2 a3 (fun xx => (h2 xx).2)
  have t3 := lim_inner (mm := volume.restrict Om) hKm hW a1 a2 a3 (fun xx => (h2 xx).2)
  have t4 := lim_mul (mm := volume.restrict Om) hQ (fun nn => (a1 nn).continuous) a4
    (.of_forall fun xx => (h2 xx).1)
  refine tendsto_nhds_unique t1 ((((t2.const_mul eta).neg.add t3).add t4).congr fun nn => ?_)
  have h3 := hweak (pn nn) (h1 nn).1 (h1 nn).2.1 (fun xx hx =>
    ⟨(hKU (a2 nn hx)).1, (azimuthal_ne_iff xx).2 (hKU (a2 nn hx)).2⟩) (h1 nn).2.2.2.1
  rw [h3]
  have e1 : ∀ xx, ⟪∇ gg xx + (2 * gg xx / sq2 xx) • hor xx, ∇ (pn nn) xx⟫ = ⟪∇ gg xx, ∇ (pn nn) xx⟫
      + 2 * gg xx * (xx 0 * ∇ (pn nn) xx 0 + xx 1 * ∇ (pn nn) xx 1) / (xx 0 ^ 2 + xx 1 ^ 2) := by
    intro xx
    rw [inner_add_left, real_inner_smul_left, inner_hor, sq2]
    ring
  simp only [e1, real_inner_smul_left]

/-! ### Integration by parts with the horizontal field `x_h / s²` -/

private lemma gr_coord (ii : Fin 3) (xx : E3) : HasGradientAt (fun yy : E3 => yy ii) (basisVec ii) xx := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : InnerProductSpace.toDual ℝ E3 (basisVec ii) = (EuclideanSpace.proj ii : E3 →L[ℝ] ℝ) := by
    ext vv
    rw [InnerProductSpace.toDual_apply_apply, basisVec, EuclideanSpace.inner_single_left]
    simp
  rw [h1]
  exact (EuclideanSpace.proj ii : E3 →L[ℝ] ℝ).hasFDerivAt

private lemma ibp_axis {aa : ℝ} (ha : 0 < aa) {FF : E3 → ℝ} (hF : ContDiff ℝ 1 FF)
    (hs : HasCompactSupport FF) :
    ∫ xx, qu aa (sq2 xx) * ⟪hor xx, ∇ FF xx⟫ = -∫ xx, FF xx * (2 * kp aa xx) := by
  have cq : ContDiff ℝ 1 (fun xx => qu aa (sq2 xx)) := (qu_contDiff ha).comp (sq2_contDiff (nn := 1))
  have ca : ∀ ii : Fin 3, ContDiff ℝ 1 (fun xx : E3 => xx ii * qu aa (sq2 xx)) := fun ii =>
    ContDiff.mul (by fun_prop) cq
  have cd : Continuous (deriv (qu aa)) := (qu_contDiff ha).continuous_deriv le_rfl
  have hsc : Continuous sq2 := (sq2_contDiff (nn := 1)).continuous
  have cG := continuous_gradient hF
  have hgr : ∀ ii : Fin 3, (ii = 0 ∨ ii = 1) → ∀ xx, (∇ (fun xx : E3 => xx ii * qu aa (sq2 xx)) xx) ii
      = qu aa (sq2 xx) + 2 * xx ii ^ 2 * deriv (qu aa) (sq2 xx) := by
    intro ii hii xx
    have h1 : HasDerivAt (qu aa) (deriv (qu aa) (sq2 xx)) (sq2 xx) :=
      ((qu_contDiff ha).differentiable one_ne_zero _).hasDerivAt
    have h2 := gr_mul (gr_coord ii xx) (gr_comp h1 (gr_sq2 xx))
    rw [h2.gradient]
    have h3 : hor xx ii = xx ii := by
      rcases hii with h | h <;> subst h <;> simp [hor]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h3, tl_basis, ite_true]
    ring
  have hsG : HasCompactSupport (∇ FF) := (hs.fderiv (𝕜 := ℝ)).comp_left (map_zero _)
  have i1 : ∀ ii : Fin 3, Integrable (fun xx : E3 => xx ii * qu aa (sq2 xx) * (∇ FF xx) ii) := fun ii => by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (ca ii).continuous.mul ((tl_coord ii).comp cG)
    · exact HasCompactSupport.mul_left (hsG.comp_left (g := fun vv : E3 => vv ii) rfl)
  have i2 : ∀ ii : Fin 3, Integrable (fun xx : E3 =>
      (∇ (fun xx : E3 => xx ii * qu aa (sq2 xx)) xx) ii * FF xx) := fun ii => by
    refine Continuous.integrable_of_hasCompactSupport ?_ hs.mul_left
    exact ((tl_coord ii).comp (continuous_gradient (ca ii))).mul hF.continuous
  have w0 := weak_gradient_of_contDiff (ca 0) hF hs 0
  have w1 := weak_gradient_of_contDiff (ca 1) hF hs 1
  have e1 : ∫ xx, qu aa (sq2 xx) * ⟪hor xx, ∇ FF xx⟫
      = (∫ xx : E3, xx 0 * qu aa (sq2 xx) * (∇ FF xx) 0) + ∫ xx : E3, xx 1 * qu aa (sq2 xx) * (∇ FF xx) 1 := by
    rw [← integral_add (i1 0) (i1 1)]
    refine integral_congr_ae (.of_forall fun xx => ?_)
    simp only [inner_hor]
    ring
  rw [e1, w0, w1, ← neg_add, ← integral_add (i2 0) (i2 1)]
  congr 1
  refine integral_congr_ae (.of_forall fun xx => ?_)
  simp only [hgr 0 (Or.inl rfl), hgr 1 (Or.inr rfl)]
  have h5 := qu_deriv ha (sq2 xx)
  rw [kp, ← h5]
  unfold sq2
  ring

/-! ### Cylindrical coordinates and the limit at the axis -/

private def e3ToProd : E3 ≃ᵐ ℝ × (ℝ × ℝ) where
  toFun y := (y 2, (y 0, y 1))
  invFun q := WithLp.toLp 2 ![q.2.1, q.2.2, q.1]
  left_inv y := by
    ext i
    fin_cases i
    all_goals rfl
  right_inv q := rfl
  measurable_toFun :=
    ((tl_coord 2).measurable).prodMk
      (((tl_coord 0).measurable).prodMk (tl_coord 1).measurable)
  measurable_invFun := by
    have hcont : Continuous (fun q : ℝ × (ℝ × ℝ) => (WithLp.toLp 2 ![q.2.1, q.2.2, q.1] : E3)) := by
      have heq : (fun q : ℝ × (ℝ × ℝ) => (WithLp.toLp 2 ![q.2.1, q.2.2, q.1] : E3)) =
          fun q => q.2.1 • basisVec 0 + q.2.2 • basisVec 1 + q.1 • basisVec 2 := by
        funext q
        ext i
        fin_cases i <;> simp [tl_basis]
      rw [heq]
      exact (((continuous_fst.comp continuous_snd).smul continuous_const).add
        ((continuous_snd.comp continuous_snd).smul continuous_const)).add
        (continuous_fst.smul continuous_const)
    exact hcont.measurable

private lemma e3ToProd_apply (y : E3) : e3ToProd y = (y 2, (y 0, y 1)) := rfl

private lemma e3ToProd_mp :
    MeasurePreserving e3ToProd (volume : Measure E3) (volume : Measure (ℝ × (ℝ × ℝ))) := by
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    { toFun := fun f => (f 2, (f 0, f 1))
      invFun := fun q => ![q.2.1, q.2.2, q.1]
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl
      measurable_toFun :=
        (measurable_pi_apply (2 : Fin 3)).prodMk
          ((measurable_pi_apply (0 : Fin 3)).prodMk (measurable_pi_apply (1 : Fin 3)))
      measurable_invFun := by
        rw [measurable_pi_iff]
        intro i
        fin_cases i
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_snd
        · exact measurable_fst }
  have he2_symm : MeasurePreserving e2.symm
      (volume : Measure (ℝ × (ℝ × ℝ))) (volume : Measure (Fin 3 → ℝ)) := by
    refine ⟨e2.symm.measurable, ?_⟩
    have hrect : ∀ s : Fin 3 → Set ℝ, (∀ i, MeasurableSet (s i)) →
        Measure.map e2.symm (volume : Measure (ℝ × (ℝ × ℝ))) (Set.univ.pi s) =
          ∏ i : Fin 3, (volume : Measure ℝ) (s i) := by
      intro s hs
      rw [Measure.map_apply e2.symm.measurable (MeasurableSet.univ_pi hs)]
      have hpre : e2.symm ⁻¹' Set.univ.pi s = s 2 ×ˢ (s 0 ×ˢ s 1) := by
        ext ⟨z, x, y⟩
        simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
        constructor
        · intro h
          exact ⟨h 2, h 0, h 1⟩
        · rintro ⟨h2, h0, h1⟩ i
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
      rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
        Fin.prod_univ_three]
      ac_rfl
    exact (Measure.pi_eq hrect).symm
  have he2 : MeasurePreserving e2
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure (ℝ × (ℝ × ℝ))) := by
    refine ⟨e2.measurable, ?_⟩
    have hid : (e2 : (Fin 3 → ℝ) → ℝ × (ℝ × ℝ)) ∘ e2.symm = id :=
      funext fun q => e2.apply_symm_apply q
    rw [← he2_symm.map_eq, Measure.map_map e2.measurable e2.symm.measurable, hid, Measure.map_id]
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
      (volume : Measure E3) (volume : Measure (Fin 3 → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hmp : MeasurePreserving
      ((e2 : (Fin 3 → ℝ) → ℝ × (ℝ × ℝ)) ∘ (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm)
      (volume : Measure E3) (volume : Measure (ℝ × (ℝ × ℝ))) :=
    he2.comp h1
  have hfun : (e2 : (Fin 3 → ℝ) → ℝ × (ℝ × ℝ)) ∘ (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm =
      (e3ToProd : E3 → ℝ × (ℝ × ℝ)) := by
    funext y
    rfl
  rwa [hfun] at hmp

private lemma integral_split (f1 : ℝ → ℝ) (f2 : ℝ × ℝ → ℝ) :
    ∫ xx : E3, f1 (xx 2) * f2 (xx 0, xx 1) = (∫ zz, f1 zz) * ∫ pp, f2 pp := by
  rw [← integral_prod_mul, ← Measure.volume_eq_prod,
    ← e3ToProd_mp.integral_comp e3ToProd.measurableEmbedding]
  rfl

private lemma integral_dth_disk : ∫ pp : ℝ × ℝ, deriv th (pp.1 ^ 2 + pp.2 ^ 2) = Real.pi := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have h1 : ∀ pp : ℝ × ℝ, pp.1 • deriv th ((polarCoord.symm pp).1 ^ 2 + (polarCoord.symm pp).2 ^ 2)
      = (pp.1 * deriv th (pp.1 ^ 2)) * (fun _ : ℝ => (1 : ℝ)) pp.2 := by
    intro pp
    have h2 : (polarCoord.symm pp).1 ^ 2 + (polarCoord.symm pp).2 ^ 2 = pp.1 ^ 2 := by
      rw [polarCoord_symm_apply]
      linear_combination pp.1 ^ 2 * Real.sin_sq_add_cos_sq pp.2
    rw [h2]
    simp
  simp only [h1]
  rw [Measure.volume_eq_prod]
  refine (setIntegral_prod_mul (fun rr : ℝ => rr * deriv th (rr ^ 2)) (fun _ : ℝ => (1 : ℝ)) _ _).trans ?_
  have h3 : ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    simp; ring
  have h4 : ∀ rr : ℝ, HasDerivAt (fun ss : ℝ => th (ss ^ 2) / 2) (rr * deriv th (rr ^ 2)) rr := by
    intro rr
    have h5 : HasDerivAt (fun ss : ℝ => ss ^ 2) (2 * rr) rr := by simpa using hasDerivAt_pow 2 rr
    have h6 : HasDerivAt (fun ss : ℝ => th (ss ^ 2)) (deriv th (rr ^ 2) * (2 * rr)) rr :=
      HasDerivAt.comp (h₂ := th) (h := fun ss : ℝ => ss ^ 2) rr (th_deriv (rr ^ 2)) h5
    convert h6.div_const 2 using 1
    ring
  have hc : Continuous fun rr : ℝ => rr * deriv th (rr ^ 2) := by
    have := dth_cont
    fun_prop
  have hi : Integrable fun rr : ℝ => rr * deriv th (rr ^ 2) := by
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) ?_)
    intro rr hr
    rw [dth_right, mul_zero]
    by_contra h
    push Not at h
    exact hr ⟨by nlinarith, by nlinarith⟩
  have ht : Tendsto (fun ss : ℝ => th (ss ^ 2) / 2) atTop (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with ss hs
    rw [th_one (by nlinarith)]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun xx _ => h4 xx) hi.integrableOn ht, h3]
  simp [th_zero]

private def scal (bb : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun xx := !₂[bb * xx 0, bb * xx 1, xx 2]
  map_add' xx yy := by
    apply tl_ext <;> simp <;> ring
  map_smul' cc xx := by
    apply tl_ext <;> simp <;> ring

private lemma scal_apply (bb : ℝ) (xx : E3) : scal bb xx = !₂[bb * xx 0, bb * xx 1, xx 2] := rfl

private lemma det_scal (bb : ℝ) : LinearMap.det (scal bb) = bb ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, b, scal]
  ring

private lemma integral_scal {bb : ℝ} (hb : 0 < bb) {GG : E3 → ℝ} (hG : Continuous GG) :
    ∫ xx, GG xx = bb ^ 2 * ∫ xx, GG (scal bb xx) := by
  have hd : LinearMap.det (scal bb) ≠ 0 := by rw [det_scal]; positivity
  have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E3) hd
  have hc : Continuous (scal bb) := (scal bb).continuous_of_finiteDimensional
  have h2 : ∫ xx, GG (scal bb xx) = ∫ xx, GG xx ∂(Measure.map (scal bb) volume) :=
    (integral_map hc.aemeasurable hG.aestronglyMeasurable).symm
  rw [h2, h1, integral_smul_measure, det_scal, abs_of_pos (by positivity),
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- The densities `a k(a s²)` concentrate at the axis. -/
private lemma axis_limit {kk : ℝ → ℝ} (hk : Continuous kk) (hk2 : ∀ tt, 2 ≤ tt → kk tt = 0) {FF : E3 → ℝ}
    (hF : Continuous FF) (hFs : HasCompactSupport FF) :
    Tendsto (fun nn : ℕ => ∫ xx, FF xx * (((nn : ℝ) + 1) ^ 2 * kk (((nn : ℝ) + 1) ^ 2 * sq2 xx))) atTop
      (𝓝 ((∫ zz : ℝ, FF !₂[0, 0, zz]) * ∫ pp : ℝ × ℝ, kk (pp.1 ^ 2 + pp.2 ^ 2))) := by
  have hsc : Continuous sq2 := (sq2_contDiff (nn := 1)).continuous
  have e1 : (∫ zz : ℝ, FF !₂[0, 0, zz]) * ∫ pp : ℝ × ℝ, kk (pp.1 ^ 2 + pp.2 ^ 2)
      = ∫ yy : E3, FF !₂[0, 0, yy 2] * kk (sq2 yy) :=
    (integral_split (fun zz => FF !₂[0, 0, zz]) (fun pp => kk (pp.1 ^ 2 + pp.2 ^ 2))).symm
  have e2 : ∀ nn : ℕ, ∫ xx, FF xx * (((nn : ℝ) + 1) ^ 2 * kk (((nn : ℝ) + 1) ^ 2 * sq2 xx))
      = ∫ yy : E3, FF !₂[((nn : ℝ) + 1)⁻¹ * yy 0, ((nn : ℝ) + 1)⁻¹ * yy 1, yy 2] * kk (sq2 yy) := by
    intro nn
    have hn : (0 : ℝ) < (nn : ℝ) + 1 := by positivity
    rw [integral_scal hn (GG := fun yy => FF !₂[((nn : ℝ) + 1)⁻¹ * yy 0, ((nn : ℝ) + 1)⁻¹ * yy 1, yy 2]
      * kk (sq2 yy)) (by fun_prop), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun xx => ?_)
    have h1 : sq2 (scal ((nn : ℝ) + 1) xx) = ((nn : ℝ) + 1) ^ 2 * sq2 xx := by
      simp [sq2, scal_apply]; ring
    have h2 : (!₂[((nn : ℝ) + 1)⁻¹ * scal ((nn : ℝ) + 1) xx 0, ((nn : ℝ) + 1)⁻¹ * scal ((nn : ℝ) + 1) xx 1,
        scal ((nn : ℝ) + 1) xx 2] : E3) = xx := by
      apply tl_ext <;> simp [scal_apply, inv_mul_cancel_left₀ hn.ne']
    simp only [h1, h2]
    ring
  rw [e1]
  simp only [e2]
  obtain ⟨CF, hCF⟩ := hFs.exists_bound_of_continuous hF
  have hks : HasCompactSupport fun yy : ℝ => kk (yy ^ 2) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) ?_
    intro rr hr
    apply hk2
    by_contra h
    push Not at h
    exact hr ⟨by nlinarith, by nlinarith⟩
  obtain ⟨Ck, hCk⟩ := hks.exists_bound_of_continuous (by fun_prop)
  have hCk' : ∀ yy : E3, ‖kk (sq2 yy)‖ ≤ Ck := fun yy => by
    have := hCk (Real.sqrt (sq2 yy))
    rwa [Real.sq_sqrt (sq2_nonneg yy)] at this
  obtain ⟨RR, hR⟩ := hFs.isCompact.isBounded.subset_closedBall (0 : E3)
  have hRz : ∀ yy : E3, FF yy ≠ 0 → yy 2 ^ 2 ≤ RR ^ 2 := by
    intro yy hy
    have h1 := hR (subset_tsupport _ hy)
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : ‖yy‖ ^ 2 = yy 0 ^ 2 + yy 1 ^ 2 + yy 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, tl_inner]; ring
    have h3 : ‖yy‖ ^ 2 ≤ RR ^ 2 := by nlinarith [norm_nonneg yy]
    nlinarith [sq_nonneg (yy 0), sq_nonneg (yy 1)]
  refine tendsto_integral_of_dominated_convergence
    ((Metric.closedBall (0 : E3) (Real.sqrt (RR ^ 2 + 2))).indicator fun _ => CF * Ck) ?_ ?_ ?_ ?_
  · intro nn
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 ?_
    exact continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
  · refine fun nn => .of_forall fun yy => ?_
    by_cases hy : yy ∈ Metric.closedBall (0 : E3) (Real.sqrt (RR ^ 2 + 2))
    · rw [indicator_of_mem hy, norm_mul]
      exact mul_le_mul (hCF _) (hCk' yy) (norm_nonneg _) ((norm_nonneg _).trans (hCF 0))
    · rw [indicator_of_notMem hy]
      apply le_of_eq
      rw [norm_eq_zero]
      by_contra h
      have h1 := hRz _ (left_ne_zero_of_mul h)
      have h2 : sq2 yy < 2 := by
        by_contra h3
        push Not at h3
        exact right_ne_zero_of_mul h (hk2 _ h3)
      apply hy
      rw [Metric.mem_closedBall, dist_zero_right]
      apply Real.le_sqrt_of_sq_le
      have h4 : ‖yy‖ ^ 2 = sq2 yy + yy 2 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, tl_inner, sq2]; ring
      simp at h1
      linarith
  · refine .of_forall fun yy => ?_
    refine Tendsto.mul_const _ ?_
    have hc : Continuous fun tt : ℝ => FF !₂[tt * yy 0, tt * yy 1, yy 2] := by fun_prop
    have h1 : Tendsto (fun nn : ℕ => ((nn : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun nn : ℕ => FF !₂[((nn : ℝ) + 1)⁻¹ * yy 0, ((nn : ℝ) + 1)⁻¹ * yy 1, yy 2]) atTop
      (𝓝 (FF !₂[0 * yy 0, 0 * yy 1, yy 2])) := (hc.tendsto 0).comp h1
    simpa only [zero_mul] using h2

/-! ### Removing the cut-off in the values -/

/-- Almost everywhere on the zero set of a `C¹` function its gradient vanishes. -/
private lemma grad_zero_ae {gg : E3 → ℝ} (hg : ContDiff ℝ 1 gg) :
    ∀ᵐ xx : E3, gg xx = 0 → ∇ gg xx = 0 := by
  have hsm : MeasurableSet {xx | gg xx = 0} := (isClosed_eq hg.continuous continuous_const).measurableSet
  have h1 : ApproximatesLinearOn (fun xx => gg xx • (basisVec 0 : E3)) (0 : E3 →L[ℝ] E3)
      {xx | gg xx = 0} 0 := by
    intro xx hx yy hy
    simp only [mem_ofPred_eq] at hx hy
    simp [hx, hy]
  have h2 := h1.norm_fderiv_sub_le (μ := volume) hsm
    (fun xx => (fderiv ℝ gg xx).smulRight (basisVec 0 : E3)) (fun xx _ =>
      ((hg.differentiable one_ne_zero xx).hasFDerivAt.smul_const (basisVec 0 : E3)).hasFDerivWithinAt)
  rw [ae_restrict_iff' hsm] at h2
  filter_upwards [h2] with xx h hx
  have h3 := h hx
  have h4 : fderiv ℝ gg xx = 0 ∨ (basisVec 0 : E3) = 0 := by simpa using h3
  have h5 : fderiv ℝ gg xx = 0 := by
    refine h4.resolve_right fun h => ?_
    have h6 := congrArg (fun vv : E3 => vv 0) h
    simp [basisVec] at h6
  rw [gradient, h5, map_zero]

private lemma lim_beta {mm : Measure E3} {gg XX YY : E3 → ℝ} (hg : Continuous gg) {GG : ℝ}
    (hG : ∀ᵐ xx ∂mm, |gg xx| ≤ GG) (hX : Integrable XX mm) (hY : Integrable YY mm)
    (h0 : ∀ᵐ xx ∂mm, gg xx = 0 → XX xx = 0) :
    Tendsto (fun nn => ∫ xx, (db nn (gg xx) * XX xx + be nn (gg xx) * YY xx) ∂mm) atTop
      (𝓝 (∫ xx, (XX xx + gg xx * YY xx) ∂mm)) := by
  obtain ⟨MM, hM0, hM⟩ := db_bdd
  refine tendsto_integral_of_dominated_convergence (fun xx => MM * ‖XX xx‖ + GG * ‖YY xx‖) ?_
    ((hX.norm.const_mul MM).add (hY.norm.const_mul GG)) ?_ ?_
  · intro nn
    exact (((db_cont nn).comp hg).aestronglyMeasurable.mul hX.aestronglyMeasurable).add
      (((be_contDiff nn).continuous.comp hg).aestronglyMeasurable.mul hY.aestronglyMeasurable)
  · intro nn
    filter_upwards [hG] with xx hx
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM nn _) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((be_abs nn _).trans hx) (norm_nonneg _)
  · filter_upwards [h0] with xx hx
    rcases eq_or_ne (gg xx) 0 with h | h
    · simp only [hx h, h, be_zero, mul_zero, zero_mul]
      exact tendsto_const_nhds
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [be_event h] with nn hn
      rw [hn.1, hn.2, one_mul]

private def wn (Om : Set E3) (gg : E3 → ℝ) (nn : ℕ) : E3 → ℝ := Om.indicator fun xx => be nn (gg xx)

private lemma wn_props {Om : Set E3} (hO : IsOpen Om) (hb : Bornology.IsBounded Om) {gg : E3 → ℝ}
    (hg : ContDiff ℝ 1 gg) (hg0 : ∀ xx ∈ frontier Om, gg xx = 0) (nn : ℕ) :
    ContDiff ℝ 1 (wn Om gg nn) ∧ HasCompactSupport (wn Om gg nn) ∧ tsupport (wn Om gg nn) ⊆ Om := by
  set SS : Set E3 := closure Om ∩ {xx | 1 ≤ ((nn : ℝ) + 1) * gg xx ^ 2} with hSS
  have hSc : IsClosed SS := isClosed_closure.inter
    (isClosed_le continuous_const (continuous_const.mul (hg.continuous.pow 2)))
  have hSk : IsCompact SS := hb.isCompact_closure.of_isClosed_subset hSc inter_subset_left
  have hSO : SS ⊆ Om := by
    rintro xx ⟨h1, h2⟩
    by_contra h
    have h3 : xx ∈ frontier Om := by rw [hO.frontier_eq]; exact ⟨h1, h⟩
    simp only [mem_ofPred_eq, hg0 xx h3] at h2
    norm_num at h2
  have hz : ∀ xx, xx ∉ SS → wn Om gg nn xx = 0 := by
    intro xx hx
    by_cases h : xx ∈ Om
    · rw [wn, indicator_of_mem h]
      apply be_small
      by_contra h2
      push Not at h2
      exact hx ⟨subset_closure h, h2.le⟩
    · rw [wn, indicator_of_notMem h]
  have hts : tsupport (wn Om gg nn) ⊆ SS := by
    refine closure_minimal (fun xx hx => ?_) hSc
    by_contra h
    exact hx (hz xx h)
  refine ⟨?_, HasCompactSupport.intro hSk hz, hts.trans hSO⟩
  rw [contDiff_iff_contDiffAt]
  intro xx
  by_cases hx : xx ∈ Om
  · refine ((be_contDiff nn).comp hg).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hx] with yy hy
    rw [wn, indicator_of_mem hy]; rfl
  · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hSc.isOpen_compl.mem_nhds fun h => hx (hSO h)] with yy hy
    exact hz yy hy

private lemma wn_grad {Om : Set E3} (hO : IsOpen Om) {gg : E3 → ℝ} (hg : ContDiff ℝ 1 gg) (nn : ℕ) {xx : E3}
    (hx : xx ∈ Om) : HasGradientAt (wn Om gg nn) (db nn (gg xx) • ∇ gg xx) xx := by
  refine (gr_comp (be_deriv nn (gg xx)) (gr_of hg xx)).congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hx] with yy hy
  rw [wn, indicator_of_mem hy]

private lemma kp_sq (aa : ℝ) (xx : E3) (cc : ℝ) : cc / sq2 xx * (2 * kp aa xx * sq2 xx) = 2 * cc * kp aa xx := by
  rcases eq_or_ne (sq2 xx) 0 with h | h
  · rw [kp, h, mul_zero aa, dth_left zero_le_one]; simp
  · field_simp

private lemma qu_sq2_cont {aa : ℝ} (ha : 0 < aa) : Continuous fun xx => qu aa (sq2 xx) :=
  (qu_contDiff ha).continuous.comp (sq2_contDiff (nn := 1)).continuous

private lemma g_bdd {Om : Set E3} (hO : IsOpen Om) (hb : Bornology.IsBounded Om) {gg : E3 → ℝ}
    (hg : Continuous gg) : ∃ GG : ℝ, ∀ᵐ xx ∂(volume : Measure E3).restrict Om, |gg xx| ≤ GG := by
  obtain ⟨GG, hG⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨GG, ?_⟩
  filter_upwards [ae_restrict_mem hO.measurableSet] with xx hx using hG xx (subset_closure hx)

/-- `∫_Ω ρ x_h·∇(g²)/s² = -∫_Ω g² x_h·∇ρ/s²`. -/
private lemma ibp_g {Om : Set E3} (hO : IsOpen Om) (hb : Bornology.IsBounded Om) {gg : E3 → ℝ}
    (hg : ContDiff ℝ 1 gg) (hg0 : ∀ xx ∈ frontier Om, gg xx = 0) {aa : ℝ} (ha : 0 < aa) :
    ∫ xx in Om, 2 * (gg xx * (qu aa (sq2 xx) * ⟪hor xx, ∇ gg xx⟫))
      = -∫ xx in Om, 2 * (gg xx ^ 2 * kp aa xx) := by
  obtain ⟨GG, hG⟩ := g_bdd hO hb hg.continuous
  have cg := hg.continuous
  have cG := continuous_gradient hg
  have cq := qu_sq2_cont ha
  have ck := kp_cont aa
  have ch := hor_cont
  have hgz := ae_restrict_of_ae (s := Om) (grad_zero_ae hg)
  have t1 := lim_beta (mm := volume.restrict Om) (XX := fun xx => gg xx * (qu aa (sq2 xx) * ⟪hor xx, ∇ gg xx⟫))
    (YY := fun xx => qu aa (sq2 xx) * ⟪hor xx, ∇ gg xx⟫) cg hG
    (int_cont hb (cg.mul (cq.mul (ch.inner cG)))) (int_cont hb (cq.mul (ch.inner cG)))
    (.of_forall fun xx h => by rw [h, zero_mul])
  have t2 := lim_beta (mm := volume.restrict Om) (XX := fun _ => 0) (YY := fun xx => gg xx * (2 * kp aa xx))
    cg hG (integrable_zero _ _ _) (int_cont hb (cg.mul (continuous_const.mul ck))) (.of_forall fun _ _ => rfl)
  have h3 := tendsto_nhds_unique (t1.congr fun nn => ?_) t2.neg
  · calc _ = ∫ xx in Om, (gg xx * (qu aa (sq2 xx) * ⟪hor xx, ∇ gg xx⟫)
          + gg xx * (qu aa (sq2 xx) * ⟪hor xx, ∇ gg xx⟫)) := by
          refine integral_congr_ae (.of_forall fun xx => ?_)
          simp only
          ring
      _ = _ := h3
      _ = _ := by
          congr 1
          refine integral_congr_ae (.of_forall fun xx => ?_)
          simp only
          ring
  · obtain ⟨w1, w2, w3⟩ := wn_props hO hb hg hg0 nn
    have hF : ContDiff ℝ 1 fun xx => wn Om gg nn xx * gg xx := w1.mul hg
    have hFs : HasCompactSupport fun xx => wn Om gg nn xx * gg xx := w2.mul_right
    have hFt : tsupport (fun xx => wn Om gg nn xx * gg xx) ⊆ Om := (tsupport_mul_subset_left).trans w3
    have h1 := ibp_axis ha hF hFs
    have e1 : ∫ xx, qu aa (sq2 xx) * ⟪hor xx, ∇ (fun xx => wn Om gg nn xx * gg xx) xx⟫
        = ∫ xx in Om, (db nn (gg xx) * (gg xx * (qu aa (sq2 xx) * ⟪hor xx, ∇ gg xx⟫))
          + be nn (gg xx) * (qu aa (sq2 xx) * ⟪hor xx, ∇ gg xx⟫)) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Om)]
      · refine setIntegral_congr_fun hO.measurableSet fun xx hx => ?_
        have h4 := (gr_mul (wn_grad hO hg nn hx) (gr_of hg xx)).gradient
        simp only [h4, inner_add_right, real_inner_smul_right]
        rw [wn, indicator_of_mem hx]
        ring
      · intro xx hx
        rw [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hx (hFt h)), map_zero, inner_zero_right,
          mul_zero]
    have e2 : ∫ xx, wn Om gg nn xx * gg xx * (2 * kp aa xx)
        = ∫ xx in Om, (db nn (gg xx) * 0 + be nn (gg xx) * (gg xx * (2 * kp aa xx))) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Om)]
      · refine setIntegral_congr_fun hO.measurableSet fun xx hx => ?_
        rw [wn, indicator_of_mem hx]
        ring
      · intro xx hx
        rw [wn, indicator_of_notMem hx]; simp
    rw [← e1, h1, e2]

/-- The energy identity with the cut-off `ρ = θ(a s²)` near the axis. -/
private lemma step_fixed {Om : Set E3} (hO : IsOpen Om) (hb : Bornology.IsBounded Om)
    {gg dg QQ : E3 → ℝ} {uu : E3 → E3} {eta : ℝ}
    (hg : ContDiff ℝ 1 gg) (hgax : ∀ tt : ℝ, ∀ xx, gg (rotZ tt xx) = gg xx)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om)
    (hg0 : ∀ xx ∈ frontier Om, gg xx = 0)
    (hdg : IntegrableOn dg Om) (hQ : IntegrableOn QQ Om) (hu : IntegrableOn uu Om)
    (hdiv : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → ∫ xx in Om, ⟪uu xx, ∇ ph xx⟫ = 0)
    (hweak : ∀ ps : E3 → ℝ, ContDiff ℝ 1 ps → HasCompactSupport ps →
      tsupport ps ⊆ Om ∩ {xx | 0 < sq2 xx} → (∀ tt : ℝ, ∀ xx, ps (rotZ tt xx) = ps xx) →
      ∫ xx in Om, ps xx * dg xx
        = -(eta * ∫ xx in Om, ⟪∇ gg xx + (2 * gg xx / sq2 xx) • hor xx, ∇ ps xx⟫)
          + (∫ xx in Om, ⟪gg xx • uu xx, ∇ ps xx⟫) + ∫ xx in Om, ps xx * QQ xx)
    {aa : ℝ} (ha : 0 < aa) :
    ∫ xx in Om, rh aa xx * (gg xx * dg xx)
      = -(eta * ((∫ xx in Om, rh aa xx * ‖∇ gg xx‖ ^ 2)
          + (∫ xx in Om, 2 * (gg xx * kp aa xx * ⟪hor xx, ∇ gg xx⟫))
          + ∫ xx in Om, 2 * (gg xx ^ 2 * kp aa xx)))
        - (∫ xx in Om, rh aa xx * (gg xx * ⟪uu xx, ∇ gg xx⟫))
        + ∫ xx in Om, rh aa xx * (gg xx * QQ xx) := by
  obtain ⟨GG, hG⟩ := g_bdd hO hb hg.continuous
  have hOm := hO.measurableSet
  have cg := hg.continuous
  have cG := continuous_gradient hg
  have cq := qu_sq2_cont ha
  have ck := kp_cont aa
  have ch := hor_cont
  have cr : Continuous (rh aa) := (rh_contDiff aa (nn := 1)).continuous
  have iu : IntegrableOn (fun xx => ⟪uu xx, ∇ gg xx⟫) Om := int_inner hOm hb cG hu
  have ih : IntegrableOn (fun xx => ⟪uu xx, hor xx⟫) Om := int_inner hOm hb ch hu
  have hgz := ae_restrict_of_ae (s := Om) (grad_zero_ae hg)
  have t1 := lim_beta (mm := volume.restrict Om) (XX := fun _ => 0) (YY := fun xx => rh aa xx • dg xx)
    cg hG (integrable_zero _ _ _) (int_smul hOm hb cr hdg) (.of_forall fun _ _ => rfl)
  have t4 := lim_beta (mm := volume.restrict Om) (XX := fun _ => 0) (YY := fun xx => rh aa xx • QQ xx)
    cg hG (integrable_zero _ _ _) (int_smul hOm hb cr hQ) (.of_forall fun _ _ => rfl)
  have t2 := lim_beta (mm := volume.restrict Om)
    (XX := fun xx => rh aa xx * ‖∇ gg xx‖ ^ 2 + 2 * (gg xx * (qu aa (sq2 xx) * ⟪hor xx, ∇ gg xx⟫)))
    (YY := fun xx => 2 * (kp aa xx * ⟪hor xx, ∇ gg xx⟫) + 4 * (gg xx * kp aa xx)) cg hG
    (int_cont hb (by fun_prop)) (int_cont hb (by fun_prop))
    (by filter_upwards [hgz] with xx hx h; rw [hx h, h]; simp)
  have t3 := lim_beta (mm := volume.restrict Om)
    (XX := fun xx => (rh aa xx * gg xx) • ⟪uu xx, ∇ gg xx⟫)
    (YY := fun xx => (2 * (gg xx * kp aa xx)) • ⟪uu xx, hor xx⟫) cg hG
    (int_smul hOm hb (cr.mul cg) iu) (int_smul hOm hb (by fun_prop) ih)
    (.of_forall fun xx h => by simp [h])
  have key := tendsto_nhds_unique t1 ((((t2.const_mul eta).neg.add t3).add t4).congr fun nn => ?_)
  · have a1 : ∫ xx in Om, rh aa xx * (gg xx * dg xx) = ∫ xx in Om, (0 + gg xx * (rh aa xx • dg xx)) := by
      refine integral_congr_ae (.of_forall fun xx => ?_)
      simp only [smul_eq_mul]; ring
    have a4 : ∫ xx in Om, rh aa xx * (gg xx * QQ xx) = ∫ xx in Om, (0 + gg xx * (rh aa xx • QQ xx)) := by
      refine integral_congr_ae (.of_forall fun xx => ?_)
      simp only [smul_eq_mul]; ring
    have i1 : IntegrableOn (fun xx => rh aa xx * ‖∇ gg xx‖ ^ 2) Om := int_cont hb (by fun_prop)
    have i2 : IntegrableOn (fun xx => 2 * (gg xx * kp aa xx * ⟪hor xx, ∇ gg xx⟫)) Om :=
      int_cont hb (by fun_prop)
    have i3 : IntegrableOn (fun xx => 2 * (gg xx ^ 2 * kp aa xx)) Om := int_cont hb (by fun_prop)
    have i4 : IntegrableOn (fun xx => 2 * (gg xx * (qu aa (sq2 xx) * ⟪hor xx, ∇ gg xx⟫))) Om :=
      int_cont hb (by fun_prop)
    have a2 : ∫ xx in Om, (rh aa xx * ‖∇ gg xx‖ ^ 2 + 2 * (gg xx * (qu aa (sq2 xx) * ⟪hor xx, ∇ gg xx⟫))
          + gg xx * (2 * (kp aa xx * ⟪hor xx, ∇ gg xx⟫) + 4 * (gg xx * kp aa xx)))
        = (∫ xx in Om, rh aa xx * ‖∇ gg xx‖ ^ 2)
          + (∫ xx in Om, 2 * (gg xx * kp aa xx * ⟪hor xx, ∇ gg xx⟫))
          + ∫ xx in Om, 2 * (gg xx ^ 2 * kp aa xx) := by
      have b1 := ibp_g hO hb hg hg0 ha
      have b2 : ∫ xx in Om, (rh aa xx * ‖∇ gg xx‖ ^ 2 + 2 * (gg xx * (qu aa (sq2 xx) * ⟪hor xx, ∇ gg xx⟫))
          + gg xx * (2 * (kp aa xx * ⟪hor xx, ∇ gg xx⟫) + 4 * (gg xx * kp aa xx)))
          = ∫ xx in Om, (((rh aa xx * ‖∇ gg xx‖ ^ 2 + 2 * (gg xx * kp aa xx * ⟪hor xx, ∇ gg xx⟫))
            + 2 * (gg xx * (qu aa (sq2 xx) * ⟪hor xx, ∇ gg xx⟫)))
            + (2 * (gg xx ^ 2 * kp aa xx) + 2 * (gg xx ^ 2 * kp aa xx))) := by
        refine integral_congr_ae (.of_forall fun xx => ?_)
        simp only
        ring
      have i12 := Integrable.fun_add i1 i2
      rw [b2, integral_add (Integrable.fun_add i12 i4) (Integrable.fun_add i3 i3), integral_add i12 i4,
        integral_add i1 i2, integral_add i3 i3, b1]
      ring
    have a3 : ∫ xx in Om, ((rh aa xx * gg xx) • ⟪uu xx, ∇ gg xx⟫
          + gg xx * ((2 * (gg xx * kp aa xx)) • ⟪uu xx, hor xx⟫))
        = -∫ xx in Om, rh aa xx * (gg xx * ⟪uu xx, ∇ gg xx⟫) := by
      have b1 := hdiv (fun xx => rh aa xx * (gg xx * gg xx)) ((rh_contDiff aa (nn := 1)).mul (hg.mul hg))
      have j1 : IntegrableOn (fun xx => (rh aa xx * gg xx) • ⟪uu xx, ∇ gg xx⟫
          + gg xx • ((2 * (gg xx * kp aa xx)) • ⟪uu xx, hor xx⟫)) Om :=
        (int_smul hOm hb (cr.mul cg) iu).add (int_smul hOm hb cg (int_smul hOm hb (by fun_prop) ih))
      have j2 : IntegrableOn (fun xx => (rh aa xx * gg xx) • ⟪uu xx, ∇ gg xx⟫) Om :=
        int_smul hOm hb (cr.mul cg) iu
      have b2 : ∫ xx in Om, ⟪uu xx, ∇ (fun xx => rh aa xx * (gg xx * gg xx)) xx⟫
          = ∫ xx in Om, (((rh aa xx * gg xx) • ⟪uu xx, ∇ gg xx⟫
            + gg xx • ((2 * (gg xx * kp aa xx)) • ⟪uu xx, hor xx⟫))
            + (rh aa xx * gg xx) • ⟪uu xx, ∇ gg xx⟫) := by
        refine integral_congr_ae (.of_forall fun xx => ?_)
        have h4 := (gr_mul (rh_grad aa xx) (gr_mul (gr_of hg xx) (gr_of hg xx))).gradient
        simp only [h4, inner_add_right, real_inner_smul_right, smul_eq_mul]
        ring
      rw [b2, integral_add j1 j2] at b1
      simp only [smul_eq_mul] at b1 ⊢
      have b3 : ∫ xx in Om, rh aa xx * (gg xx * ⟪uu xx, ∇ gg xx⟫)
          = ∫ xx in Om, rh aa xx * gg xx * ⟪uu xx, ∇ gg xx⟫ :=
        integral_congr_ae (.of_forall fun xx => by simp only; ring)
      rw [b3]
      linarith
    rw [a2, a3] at key
    rw [a1, a4, key]
    ring
  · obtain ⟨w1, w2, w3⟩ := wn_props hO hb hg hg0 nn
    have hF : ContDiff ℝ 1 fun xx => wn Om gg nn xx * rh aa xx := w1.mul (rh_contDiff aa (nn := 1))
    have hFs : HasCompactSupport fun xx => wn Om gg nn xx * rh aa xx := w2.mul_right
    have hsc : Continuous sq2 := (sq2_contDiff (nn := 1)).continuous
    have hr : tsupport (rh aa) ⊆ {xx | 0 < sq2 xx} := by
      have h1 : tsupport (rh aa) ⊆ {xx | 1 ≤ aa * sq2 xx} := by
        refine closure_minimal (fun xx hx => ?_) (isClosed_le continuous_const (continuous_const.mul hsc))
        by_contra h
        simp only [mem_ofPred_eq, not_le] at h
        exact hx (th_zero h.le)
      intro xx hx
      have h2 : 1 ≤ aa * sq2 xx := h1 hx
      have h3 : 0 < aa * sq2 xx := by linarith
      exact (mul_pos_iff_of_pos_left ha).1 h3
    have hFt : tsupport (fun xx => wn Om gg nn xx * rh aa xx) ⊆ Om ∩ {xx | 0 < sq2 xx} := fun xx hx =>
      ⟨w3 (tsupport_mul_subset_left hx), hr (tsupport_mul_subset_right hx)⟩
    have hFax : ∀ tt : ℝ, ∀ xx, wn Om gg nn (rotZ tt xx) * rh aa (rotZ tt xx) = wn Om gg nn xx * rh aa xx := by
      intro tt xx
      have h1 : rh aa (rotZ tt xx) = rh aa xx := by rw [rh, rh, sq2_rot]
      have h2 : wn Om gg nn (rotZ tt xx) = wn Om gg nn xx := by
        by_cases hx : xx ∈ Om
        · rw [wn, indicator_of_mem hx, indicator_of_mem ((hax tt xx).2 hx), hgax]
        · rw [wn, indicator_of_notMem hx, indicator_of_notMem fun h => hx ((hax tt xx).1 h)]
      rw [h1, h2]
    have h1 := hweak _ hF hFs hFt hFax
    have hgr : ∀ xx ∈ Om, ∇ (fun xx => wn Om gg nn xx * rh aa xx) xx
        = be nn (gg xx) • (2 * kp aa xx) • hor xx + rh aa xx • db nn (gg xx) • ∇ gg xx := by
      intro xx hx
      rw [(gr_mul (wn_grad hO hg nn hx) (rh_grad aa xx)).gradient, wn, indicator_of_mem hx]
    have e1 : ∀ XX : E3 → ℝ, ∫ xx in Om, wn Om gg nn xx * rh aa xx * XX xx
        = ∫ xx in Om, (db nn (gg xx) * 0 + be nn (gg xx) * (rh aa xx • XX xx)) := by
      intro XX
      refine setIntegral_congr_fun hOm fun xx hx => ?_
      rw [wn, indicator_of_mem hx, smul_eq_mul]
      ring
    have e2 : ∫ xx in Om, ⟪∇ gg xx + (2 * gg xx / sq2 xx) • hor xx,
          ∇ (fun xx => wn Om gg nn xx * rh aa xx) xx⟫
        = ∫ xx in Om, (db nn (gg xx) * (rh aa xx * ‖∇ gg xx‖ ^ 2
              + 2 * (gg xx * (qu aa (sq2 xx) * ⟪hor xx, ∇ gg xx⟫)))
            + be nn (gg xx) * (2 * (kp aa xx * ⟪hor xx, ∇ gg xx⟫) + 4 * (gg xx * kp aa xx))) := by
      refine setIntegral_congr_fun hOm fun xx hx => ?_
      have h5 := kp_sq aa xx (2 * gg xx)
      have h6 : qu aa (sq2 xx) = rh aa xx / sq2 xx := rfl
      have h7 : ‖hor xx‖ ^ 2 = sq2 xx := by rw [← real_inner_self_eq_norm_sq, inner_hor_self]
      simp only [hgr xx hx, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm (hor xx) (∇ gg xx), h6, h7]
      linear_combination be nn (gg xx) * h5
    have e3 : ∫ xx in Om, ⟪gg xx • uu xx, ∇ (fun xx => wn Om gg nn xx * rh aa xx) xx⟫
        = ∫ xx in Om, (db nn (gg xx) * ((rh aa xx * gg xx) • ⟪uu xx, ∇ gg xx⟫)
            + be nn (gg xx) * ((2 * (gg xx * kp aa xx)) • ⟪uu xx, hor xx⟫)) := by
      refine setIntegral_congr_fun hOm fun xx hx => ?_
      simp only [hgr xx hx, inner_add_right, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
      ring
    rw [e1, e1, e2, e3] at h1
    exact h1.symm

/-! ### The cut-off tends to the axis -/

private lemma lim_rh {Om : Set E3} {XX : E3 → ℝ} (hX : IntegrableOn XX Om)
    (hnull : ∀ᵐ xx : E3, 0 < sq2 xx) :
    Tendsto (fun nn : ℕ => ∫ xx in Om, rh (((nn : ℝ) + 1) ^ 2) xx * XX xx) atTop (𝓝 (∫ xx in Om, XX xx)) := by
  have h1 := lim_mul (mm := volume.restrict Om) (ps := fun _ => 1) hX (CC := 1)
    (pn := fun nn : ℕ => rh (((nn : ℝ) + 1) ^ 2))
    (fun nn => (rh_contDiff _ (nn := 1)).continuous)
    (fun nn xx => by rw [rh, abs_of_nonneg (th_nonneg _)]; exact th_le_one _) (by
      filter_upwards [ae_restrict_of_ae (s := Om) hnull] with xx hx
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨NN, hN⟩ := exists_nat_gt (2 / sq2 xx)
      filter_upwards [eventually_ge_atTop NN] with nn hn
      rw [rh, th_one]
      rw [div_lt_iff₀ hx] at hN
      have h2 : (NN : ℝ) ≤ nn := by exact_mod_cast hn
      have h3 : (NN : ℝ) ≤ ((nn : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg nn : (0 : ℝ) ≤ nn)]
      nlinarith)
  simpa only [one_mul] using h1

private lemma sq2_pos_ae : ∀ᵐ xx : E3, 0 < sq2 xx := by
  have h1 : ContDiff ℝ 1 fun xx : E3 => xx 0 := by fun_prop
  filter_upwards [grad_zero_ae h1] with xx hx
  have h2 : xx 0 ≠ 0 := by
    intro h
    have h3 := hx h
    rw [(gr_coord 0 xx).gradient] at h3
    have h4 := congrArg (fun vv : E3 => vv 0) h3
    simp [basisVec] at h4
  unfold sq2
  positivity

private lemma lim_line {Om : Set E3} (hO : IsOpen Om) (hb : Bornology.IsBounded Om) {gg : E3 → ℝ}
    (hg : ContDiff ℝ 1 gg) (hg0 : ∀ xx ∈ frontier Om, gg xx = 0) :
    Tendsto (fun nn : ℕ => ∫ xx in Om, 2 * (gg xx ^ 2 * kp (((nn : ℝ) + 1) ^ 2) xx)) atTop
      (𝓝 (2 * Real.pi * ∫ zz in {zz : ℝ | (!₂[0, 0, zz] : E3) ∈ Om}, gg !₂[0, 0, zz] ^ 2)) := by
  have cg := hg.continuous
  have hF : Continuous (Om.indicator fun xx => gg xx ^ 2) :=
    continuous_indicator (fun xx hx => by rw [hg0 xx hx]; simp) (by fun_prop)
  have hFs : HasCompactSupport (Om.indicator fun xx => gg xx ^ 2) :=
    HasCompactSupport.intro hb.isCompact_closure fun xx hx =>
      indicator_of_notMem (fun h => hx (subset_closure h)) _
  have h1 := (axis_limit dth_cont (fun _ h => dth_right h) hF hFs).const_mul 2
  have hS : MeasurableSet {zz : ℝ | (!₂[0, 0, zz] : E3) ∈ Om} :=
    (hO.preimage (f := fun zz : ℝ => (!₂[0, 0, zz] : E3)) (by fun_prop)).measurableSet
  have h2 : ∫ zz : ℝ, Om.indicator (fun xx => gg xx ^ 2) !₂[0, 0, zz]
      = ∫ zz in {zz : ℝ | (!₂[0, 0, zz] : E3) ∈ Om}, gg !₂[0, 0, zz] ^ 2 := by
    rw [← integral_indicator hS]
    rfl
  rw [h2, integral_dth_disk] at h1
  have h3 : 2 * Real.pi * ∫ zz in {zz : ℝ | (!₂[0, 0, zz] : E3) ∈ Om}, gg !₂[0, 0, zz] ^ 2
      = 2 * ((∫ zz in {zz : ℝ | (!₂[0, 0, zz] : E3) ∈ Om}, gg !₂[0, 0, zz] ^ 2) * Real.pi) := by ring
  rw [h3]
  refine h1.congr fun nn => ?_
  rw [integral_const_mul, ← integral_indicator hO.measurableSet]
  congr 1
  refine integral_congr_ae (.of_forall fun xx => ?_)
  by_cases hx : xx ∈ Om
  · simp only [indicator_of_mem hx, kp]
  · simp only [indicator_of_notMem hx, zero_mul]

private lemma lim_cross {Om : Set E3} (hO : IsOpen Om) (hb : Bornology.IsBounded Om) {gg : E3 → ℝ}
    (hg : ContDiff ℝ 1 gg) :
    Tendsto (fun nn : ℕ => ∫ xx in Om, 2 * (gg xx * kp (((nn : ℝ) + 1) ^ 2) xx * ⟪hor xx, ∇ gg xx⟫)) atTop
      (𝓝 0) := by
  have cg := hg.continuous
  have cG := continuous_gradient hg
  have ch := hor_cont
  have hsc : Continuous sq2 := (sq2_contDiff (nn := 1)).continuous
  have cd := dth_cont
  obtain ⟨CC, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
    (f := fun xx => (2 * gg xx) • ∇ gg xx) (by fun_prop)
  obtain ⟨RR, hR⟩ := hb.subset_closedBall (0 : E3)
  set F0 : E3 → ℝ := fun xx => |CC| * (‖hor xx‖ * max 0 (RR + 1 - ‖xx‖)) with hF0
  have c0 : Continuous F0 := by fun_prop
  have s0 : HasCompactSupport F0 := HasCompactSupport.intro (isCompact_closedBall (0 : E3) (RR + 1)) (by
    intro xx hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    simp only [hF0]
    rw [max_eq_left (by linarith), mul_zero, mul_zero])
  have n0 : ∀ xx, 0 ≤ F0 xx := fun xx => by positivity
  have h1 := axis_limit (kk := fun tt => |deriv th tt|) dth_cont.abs
    (fun tt h => by rw [dth_right h, abs_zero]) c0 s0
  have h2 : ∫ zz : ℝ, F0 !₂[0, 0, zz] = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun zz => ?_)
    have h3 : hor (!₂[0, 0, zz] : E3) = 0 := by apply tl_ext <;> simp [hor]
    simp only [hF0, h3, norm_zero, zero_mul, mul_zero, Pi.zero_apply]
  rw [h2, zero_mul] at h1
  refine squeeze_zero_norm (fun nn => ?_) h1
  set aa : ℝ := ((nn : ℝ) + 1) ^ 2 with haa
  have ha : 0 < aa := by positivity
  have ci : Integrable fun xx => F0 xx * (aa * |deriv th (aa * sq2 xx)|) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) s0.mul_right
  refine (norm_integral_le_of_norm_le ci.integrableOn ?_).trans
    (setIntegral_le_integral ci (.of_forall fun xx => mul_nonneg (n0 xx) (by positivity)))
  filter_upwards [ae_restrict_mem hO.measurableSet] with xx hx
  have h4 := hC xx (subset_closure hx)
  have h5 : ‖xx‖ ≤ RR := by simpa using hR hx
  have h6 : (1 : ℝ) ≤ max 0 (RR + 1 - ‖xx‖) := le_max_of_le_right (by linarith)
  have h7 : 2 * (gg xx * kp aa xx * ⟪hor xx, ∇ gg xx⟫) = kp aa xx * ⟪hor xx, (2 * gg xx) • ∇ gg xx⟫ := by
    rw [real_inner_smul_right]; ring
  have h8 : ‖kp aa xx‖ = aa * |deriv th (aa * sq2 xx)| := by
    rw [kp, Real.norm_eq_abs, abs_mul, abs_of_pos ha]
  rw [h7, norm_mul, h8, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc _ ≤ ‖hor xx‖ * ‖(2 * gg xx) • ∇ gg xx‖ := norm_inner_le_norm _ _
    _ ≤ ‖hor xx‖ * |CC| := mul_le_mul_of_nonneg_left (h4.trans (le_abs_self _)) (norm_nonneg _)
    _ = |CC| * (‖hor xx‖ * 1) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left h6 (norm_nonneg _)

/-- From the weak equation away from the axis to the energy identity: the cut-off near the axis leaves
the line integral `2π ∫_{Ω ∩ {s=0}} g(0,z)² dz`. -/
theorem toroidal_limit {Om : Set E3} (hO : IsOpen Om) (hb : Bornology.IsBounded Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {gg dg QQ : E3 → ℝ} {uu : E3 → E3} {eta : ℝ}
    (hg : ContDiff ℝ 1 gg) (hgax : ∀ tt : ℝ, ∀ xx, gg (rotZ tt xx) = gg xx)
    (hg0 : ∀ xx ∈ frontier Om, gg xx = 0) (hgD : IsDirichlet Om gg)
    (hdg : MemLp dg 2 (volume.restrict Om)) (hQ : IntegrableOn QQ Om) (hu : MemLp uu 2 (volume.restrict Om))
    (hdiv : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → ∫ xx in Om, ⟪uu xx, ∇ ph xx⟫ = 0)
    (hweak : ∀ ps : E3 → ℝ, ContDiff ℝ ∞ ps → HasCompactSupport ps →
      tsupport ps ⊆ Om ∩ {xx | azimuthal xx ≠ 0} → (∀ tt : ℝ, ∀ xx, ps (rotZ tt xx) = ps xx) →
      ∫ xx in Om, ps xx * dg xx
        = -(eta * ∫ xx in Om, (⟪∇ gg xx, ∇ ps xx⟫
              + 2 * gg xx * (xx 0 * ∇ ps xx 0 + xx 1 * ∇ ps xx 1) / (xx 0 ^ 2 + xx 1 ^ 2)))
          + (∫ xx in Om, gg xx * ⟪uu xx, ∇ ps xx⟫) + ∫ xx in Om, ps xx * QQ xx) :
    (∫ xx in Om, gg xx * dg xx) + eta * (∫ xx in Om, ‖∇ gg xx‖ ^ 2)
        + 2 * Real.pi * eta * (∫ zz in {zz : ℝ | (!₂[0, 0, zz] : E3) ∈ Om}, gg !₂[0, 0, zz] ^ 2)
      = ∫ xx in Om, gg xx * QQ xx := by
  have _ := hgD
  have hOm := hO.measurableSet
  have idg := int_of_memLp hb hdg
  have iu := int_of_memLp hb hu
  have cG := continuous_gradient hg
  have iug : IntegrableOn (fun xx => ⟪uu xx, ∇ gg xx⟫) Om := int_inner hOm hb cG iu
  have hst := fun nn : ℕ => step_fixed (eta := eta) hO hb hg hgax hax hg0 idg hQ iu hdiv
    (fun ps hp hs hsub hpax => weak_C1 hO hb hg idg hQ iu hweak hp hs hsub hpax)
    (aa := ((nn : ℝ) + 1) ^ 2) (by positivity)
  have t1 := lim_rh (int_smul hOm hb hg.continuous idg) sq2_pos_ae
  have t2 := lim_rh (int_cont hb (XX := fun xx => ‖∇ gg xx‖ ^ 2) (by fun_prop)) sq2_pos_ae
  have t3 := lim_cross hO hb hg
  have t4 := lim_line hO hb hg hg0
  have t5 := lim_rh (int_smul hOm hb hg.continuous iug) sq2_pos_ae
  have t6 := lim_rh (int_smul hOm hb hg.continuous hQ) sq2_pos_ae
  simp only [smul_eq_mul] at t1 t2 t5 t6
  have hz : ∫ xx in Om, gg xx * ⟪uu xx, ∇ gg xx⟫ = 0 := by
    have h1 := hdiv (fun xx => gg xx * gg xx) (hg.mul hg)
    have h2 : ∫ xx in Om, ⟪uu xx, ∇ (fun xx => gg xx * gg xx) xx⟫
        = ∫ xx in Om, 2 * (gg xx * ⟪uu xx, ∇ gg xx⟫) := by
      refine integral_congr_ae (.of_forall fun xx => ?_)
      simp only [(gr_mul (gr_of hg xx) (gr_of hg xx)).gradient, inner_add_right, real_inner_smul_right]
      ring
    rw [h2, integral_const_mul] at h1
    linarith
  have key := tendsto_nhds_unique t1 (((((t2.add t3).add t4).const_mul eta).neg.sub t5).add t6 |>.congr
    fun nn => (hst nn).symm)
  rw [hz] at key
  linear_combination key

end DynamoLaws
