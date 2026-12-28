-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Riesz.Talenti
public import DynamoLaws.Induction.WeakGradient

/-!
# Scaling and positivity of the weighted Poincaré eigenvalue
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient ENNReal Pointwise

private lemma finrank_E3 : Module.finrank ℝ E3 = 3 := by simp [E3]

private lemma gradient_apply (ff : E3 → ℝ) (hf : Differentiable ℝ ff) (xx : E3) (ii : Fin 3) :
    (∇ ff xx) ii = fderiv ℝ ff xx (basisVec ii) := by
  have h1 := (hf xx).hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt] at h1
  rw [h1.fderiv, InnerProductSpace.toDual_apply_apply, basisVec, EuclideanSpace.inner_single_right]
  simp

/-! ## Scaling -/

private lemma memLp_comp_smul {F : Type*} [NormedAddCommGroup F] {ff : E3 → F} {pp : ℝ≥0∞}
    (hf : MemLp ff pp volume) {aa : ℝ} (ha : 0 < aa) :
    MemLp (fun xx => ff (aa • xx)) pp volume := by
  have h1 : MemLp ff pp (Measure.map (fun xx : E3 => aa • xx) volume) := by
    rw [Measure.map_addHaar_smul volume ha.ne']
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact h1.comp_of_map (measurable_const_smul aa).aemeasurable

private lemma rotZ_smul' (tt aa : ℝ) (xx : E3) : rotZ tt (aa • xx) = aa • rotZ tt xx := by
  ext ii
  fin_cases ii <;> simp [rotZ] <;> ring

private lemma gradient_comp_smul' {ff : E3 → ℝ} (hf : Differentiable ℝ ff) (aa : ℝ) (xx : E3)
    (ii : Fin 3) : (∇ (fun yy => ff (aa • yy)) xx) ii = aa * (∇ ff (aa • xx)) ii := by
  have hd : Differentiable ℝ (fun yy : E3 => ff (aa • yy)) :=
    hf.comp (differentiable_id.const_smul aa)
  rw [gradient_apply _ hd, gradient_apply _ hf]
  have h1 : HasFDerivAt (fun yy : E3 => aa • yy) (aa • ContinuousLinearMap.id ℝ E3) xx :=
    (hasFDerivAt_id xx).const_smul aa
  have h2 := (hf (aa • xx)).hasFDerivAt.comp xx h1
  have h3 : fderiv ℝ (fun yy => ff (aa • yy)) xx
      = (fderiv ℝ ff (aa • xx)).comp (aa • ContinuousLinearMap.id ℝ E3) := h2.fderiv
  rw [h3]
  simp

private lemma trial_scale {ph : E3 → ℝ} {GG : E3 → E3} (h : AxisymmetricTrial ph GG) {aa : ℝ}
    (ha : 0 < aa) :
    AxisymmetricTrial (fun xx => ph (aa • xx)) (fun xx => aa • GG (aa • xx)) where
  memLp := memLp_comp_smul h.memLp ha
  gradient_mem := (memLp_comp_smul h.gradient_mem ha).const_smul aa
  weak_gradient := by
    intro te hte hsupp ii
    let tb : E3 → ℝ := fun yy => te (aa⁻¹ • yy)
    have htb : ContDiff ℝ ∞ tb := hte.comp (contDiff_id.const_smul aa⁻¹)
    have hsb : HasCompactSupport tb :=
      hsupp.comp_homeomorph (Homeomorph.smulOfNeZero aa⁻¹ (inv_ne_zero ha.ne'))
    have hw := h.weak_gradient tb htb hsb ii
    have htd : Differentiable ℝ te := hte.differentiable (by simp)
    have e1 : ∀ xx : E3, aa⁻¹ • aa • xx = xx := fun xx => inv_smul_smul₀ ha.ne' xx
    have h1 : ∀ xx, ph (aa • xx) * (∇ te xx) ii
        = (fun yy => aa * (ph yy * (∇ tb yy) ii)) (aa • xx) := by
      intro xx
      have : (∇ tb (aa • xx)) ii = aa⁻¹ * (∇ te (aa⁻¹ • aa • xx)) ii :=
        gradient_comp_smul' htd aa⁻¹ (aa • xx) ii
      simp only [this, e1]
      field_simp
    have h2 : ∀ xx, (aa • GG (aa • xx)) ii * te xx
        = (fun yy => aa * (GG yy ii * tb yy)) (aa • xx) := by
      intro xx
      simp only [tb, e1, PiLp.smul_apply, smul_eq_mul]
      ring
    have h3 := (integral_congr_ae (ae_of_all volume h1)).trans
      (Measure.integral_comp_smul volume (fun yy => aa * (ph yy * (∇ tb yy) ii)) aa)
    have h4 := (integral_congr_ae (ae_of_all volume h2)).trans
      (Measure.integral_comp_smul volume (fun yy => aa * (GG yy ii * tb yy)) aa)
    rw [h3, h4, integral_const_mul, integral_const_mul, hw]
    simp only [smul_eq_mul]
    ring
  axisymmetric := by
    intro tt
    have h1 := (Measure.quasiMeasurePreserving_smul (volume : Measure E3) ha.ne').ae
      (h.axisymmetric tt)
    filter_upwards [h1] with xx hx
    rw [← rotZ_smul']
    exact hx

private def quotients (DD : Set E3) : Set ℝ :=
  {qq | ∃ ph GG, AxisymmetricTrial ph GG ∧ 0 < ∫ xx in DD, (xx 0 ^ 2 + xx 1 ^ 2) * ph xx ^ 2 ∧
    qq = (∫ xx, ‖GG xx‖ ^ 2) / ∫ xx in DD, (xx 0 ^ 2 + xx 1 ^ 2) * ph xx ^ 2}

private lemma quotients_scale {DD : Set E3} {aa qq : ℝ} (ha : 0 < aa) (h : qq ∈ quotients (aa • DD)) :
    aa ^ 4 * qq ∈ quotients DD := by
  obtain ⟨ph, GG, ht, hpos, rfl⟩ := h
  have e1 : ∫ xx in DD, (xx 0 ^ 2 + xx 1 ^ 2) * ph (aa • xx) ^ 2
      = (aa ^ 5)⁻¹ * ∫ xx in aa • DD, (xx 0 ^ 2 + xx 1 ^ 2) * ph xx ^ 2 := by
    have h1 : ∀ xx : E3, (xx 0 ^ 2 + xx 1 ^ 2) * ph (aa • xx) ^ 2
        = (fun yy : E3 => (aa ^ 2)⁻¹ * ((yy 0 ^ 2 + yy 1 ^ 2) * ph yy ^ 2)) (aa • xx) := by
      intro xx
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp
    have h2 := (integral_congr_ae (ae_of_all (volume.restrict DD) h1)).trans
      (Measure.setIntegral_comp_smul_of_pos volume
        (fun yy : E3 => (aa ^ 2)⁻¹ * ((yy 0 ^ 2 + yy 1 ^ 2) * ph yy ^ 2)) DD ha)
    rw [h2, integral_const_mul, finrank_E3, smul_eq_mul]
    field_simp
  have e2 : ∫ xx, ‖aa • GG (aa • xx)‖ ^ 2 = aa⁻¹ * ∫ xx, ‖GG xx‖ ^ 2 := by
    have h1 : ∀ xx : E3, ‖aa • GG (aa • xx)‖ ^ 2
        = (fun yy : E3 => aa ^ 2 * ‖GG yy‖ ^ 2) (aa • xx) := by
      intro xx
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h2 := (integral_congr_ae (ae_of_all volume h1)).trans
      (Measure.integral_comp_smul volume (fun yy : E3 => aa ^ 2 * ‖GG yy‖ ^ 2) aa)
    rw [h2, integral_const_mul, finrank_E3, smul_eq_mul,
      abs_of_pos (by positivity)]
    field_simp
  refine ⟨_, _, trial_scale ht ha, ?_, ?_⟩
  · rw [e1]
    positivity
  · rw [e1, e2]
    field_simp

/-- `Λ_{B_r} = c_Λ / r⁴` with `c_Λ = Λ_{B_1}`. -/
theorem cowlingEigenvalue_ball {rr : ℝ} (hr : 0 < rr) :
    cowlingEigenvalue (Metric.ball 0 rr) = cowlingEigenvalue (Metric.ball 0 1) / rr ^ 4 := by
  have hset : quotients (Metric.ball (0 : E3) 1) = rr ^ 4 • quotients (Metric.ball (0 : E3) rr) := by
    ext qq
    rw [Set.mem_smul_set]
    constructor
    · intro hq
      refine ⟨(rr⁻¹) ^ 4 * qq, ?_, ?_⟩
      · apply quotients_scale (inv_pos.mpr hr)
        have : rr⁻¹ • Metric.ball (0 : E3) rr = Metric.ball (0 : E3) 1 := by
          rw [← smul_unitBall_of_pos hr, inv_smul_smul₀ hr.ne']
        rwa [this]
      · rw [smul_eq_mul]
        field_simp
    · rintro ⟨q0, hq0, rfl⟩
      rw [smul_eq_mul]
      apply quotients_scale hr
      rwa [smul_unitBall_of_pos hr]
  have h1 : cowlingEigenvalue (Metric.ball 0 1) = rr ^ 4 * cowlingEigenvalue (Metric.ball 0 rr) := by
    change sInf (quotients (Metric.ball (0 : E3) 1)) = rr ^ 4 * sInf (quotients (Metric.ball (0 : E3) rr))
    rw [hset, Real.sInf_smul_of_nonneg (by positivity), smul_eq_mul]
  rw [h1]
  field_simp

/-! ## Averages by a probability density do not increase `L^p` norms -/

private lemma eLpNorm_average_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ww : E3 → ℝ} (hw : Continuous ww) (h0 : ∀ tt, 0 ≤ ww tt) (hi : Integrable ww volume)
    (h1 : ∫ tt, ww tt = 1) {gg : E3 → F} (hg : AEStronglyMeasurable gg volume)
    {pp : ℝ≥0∞} (hp : 1 ≤ pp) (hpt : pp ≠ ⊤)
    (hm : AEStronglyMeasurable (fun xx => ∫ tt, ww tt • gg (xx - tt)) volume) :
    eLpNorm (fun xx => ∫ tt, ww tt • gg (xx - tt)) pp volume ≤ eLpNorm gg pp volume := by
  have hp0 : pp ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr1 : 1 ≤ pp.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hpt hp
  have hr0 : 0 < pp.toReal := zero_lt_one.trans_le hr1
  let we : E3 → ℝ≥0∞ := fun tt => ENNReal.ofReal (ww tt)
  have hwe : Measurable we := ENNReal.measurable_ofReal.comp hw.measurable
  have hwe1 : ∫⁻ tt, we tt = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), h1, ENNReal.ofReal_one]
  let nu : Measure E3 := volume.withDensity we
  have hnu : IsProbabilityMeasure nu := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hwe1]⟩
  have hac : nu ≪ volume := withDensity_absolutelyContinuous _ _
  have hgx : ∀ xx : E3, AEStronglyMeasurable (fun tt => gg (xx - tt)) volume := fun xx =>
    hg.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left (volume : Measure E3) xx).quasiMeasurePreserving
  have hpt1 : ∀ xx : E3, ‖∫ tt, ww tt • gg (xx - tt)‖ₑ ^ pp.toReal
      ≤ ∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal := by
    intro xx
    have a1 : ‖∫ tt, ww tt • gg (xx - tt)‖ₑ ≤ ∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun tt => ?_))
      rw [eNorm_smul, Real.eNorm_of_nonneg (h0 tt)]
    have a2 := eLpNorm'_le_eLpNorm'_of_exponent_le zero_lt_one hr1 nu ((hgx xx).mono_ac hac)
    rw [eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm] at a2
    simp only [ENNReal.rpow_one, one_div, inv_one] at a2
    have a3 : ∫⁻ tt, ‖gg (xx - tt)‖ₑ ∂nu = ∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ :=
      lintegral_withDensity_eq_lintegral_mul₀ hwe.aemeasurable (hgx xx).eNorm
    have a4 : ∫⁻ tt, ‖gg (xx - tt)‖ₑ ^ pp.toReal ∂nu
        = ∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal :=
      lintegral_withDensity_eq_lintegral_mul₀ hwe.aemeasurable ((hgx xx).eNorm.pow_const _)
    rw [a3, a4] at a2
    calc ‖∫ tt, ww tt • gg (xx - tt)‖ₑ ^ pp.toReal
        ≤ ((∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal) ^ (pp.toReal)⁻¹) ^ pp.toReal :=
          ENNReal.rpow_le_rpow (a1.trans a2) hr0.le
      _ = _ := ENNReal.rpow_inv_rpow hr0.ne' _
  have hprod : AEMeasurable (Function.uncurry fun (xx tt : E3) => we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal)
      ((volume : Measure E3).prod volume) := by
    have b1 : AEStronglyMeasurable (fun zz : E3 × E3 => gg (zz.1 - zz.2))
        ((volume : Measure E3).prod volume) :=
      hg.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant (volume : Measure E3) volume)
    exact (hwe.comp measurable_snd).aemeasurable.mul (b1.eNorm.pow_const _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∫⁻ xx, ‖∫ tt, ww tt • gg (xx - tt)‖ₑ ^ pp.toReal
      ≤ ∫⁻ xx, ∫⁻ tt, we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal := lintegral_mono hpt1
    _ = ∫⁻ tt, ∫⁻ xx, we tt * ‖gg (xx - tt)‖ₑ ^ pp.toReal := lintegral_lintegral_swap hprod
    _ = ∫⁻ tt, we tt * ∫⁻ xx, ‖gg xx‖ₑ ^ pp.toReal := by
        refine lintegral_congr fun tt => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (fun xx => ‖gg xx‖ₑ ^ pp.toReal) tt]
    _ = ∫⁻ xx, ‖gg xx‖ₑ ^ pp.toReal := by
        rw [lintegral_mul_const _ hwe, hwe1, one_mul]

/-! ## The Sobolev inequality for weak gradients -/

private lemma trial_mollify {ph : E3 → ℝ} {GG : E3 → E3} (h : AxisymmetricTrial ph GG)
    (bb : ContDiffBump (0 : E3)) :
    ContDiff ℝ 1 (fun xx => ∫ tt, bb.normed volume tt • ph (xx - tt)) ∧
    ∇ (fun xx => ∫ tt, bb.normed volume tt • ph (xx - tt))
      = fun xx => ∫ tt, bb.normed volume tt • GG (xx - tt) := by
  set ww : E3 → ℝ := bb.normed volume with hww
  have hws : ContDiff ℝ ∞ ww := bb.contDiff_normed
  have hwc : HasCompactSupport ww := bb.hasCompactSupport_normed
  have hphi : LocallyIntegrable ph volume := h.memLp.locallyIntegrable (by norm_num)
  have hGi : LocallyIntegrable GG volume := h.gradient_mem.locallyIntegrable (by norm_num)
  let LL : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hsm : ContDiff ℝ 1 (fun xx => ∫ tt, ww tt • ph (xx - tt)) :=
    hwc.contDiff_convolution_left (n := 1) LL (hws.of_le (by simp)) hphi
  refine ⟨hsm, ?_⟩
  funext xx
  ext ii
  rw [gradient_apply _ (hsm.differentiable one_ne_zero)]
  have hw1 : ContDiff ℝ 1 ww := hws.of_le (by simp)
  have hfd := hwc.hasFDerivAt_convolution_left LL hw1 hphi xx
  have hfd' : fderiv ℝ (fun xx => ∫ tt, ww tt • ph (xx - tt)) xx
      = ∫ tt, (LL.precompL E3) (fderiv ℝ ww tt) (ph (xx - tt)) := hfd.fderiv
  have hint1 : Integrable (fun tt => (LL.precompL E3) (fderiv ℝ ww tt) (ph (xx - tt))) volume :=
    (hwc.fderiv ℝ).convolutionExists_left (LL.precompL E3) (hw1.continuous_fderiv one_ne_zero)
      hphi xx
  have hint2 : Integrable (fun tt => ww tt • GG (xx - tt)) volume :=
    hwc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E3 →L[ℝ] E3)
      hws.continuous hGi xx
  rw [hfd', ContinuousLinearMap.integral_apply hint1]
  let te : E3 → ℝ := fun yy => ww (xx - yy)
  have hte : ContDiff ℝ ∞ te := hws.comp (contDiff_const.sub contDiff_id)
  have htc : HasCompactSupport te := hwc.comp_homeomorph (Homeomorph.subLeft xx)
  have hteg : ∀ yy, (∇ te yy) ii = - fderiv ℝ ww (xx - yy) (basisVec ii) := by
    intro yy
    rw [gradient_apply _ (hte.differentiable (by simp))]
    have c1 : HasFDerivAt (fun yy : E3 => xx - yy) (-ContinuousLinearMap.id ℝ E3) yy :=
      (hasFDerivAt_id yy).const_sub xx
    have c2 := ((hw1.differentiable one_ne_zero (xx - yy)).hasFDerivAt.comp yy c1).fderiv
    have c3 : fderiv ℝ te yy = (fderiv ℝ ww (xx - yy)).comp (-ContinuousLinearMap.id ℝ E3) := c2
    rw [c3]
    simp
  have hweak := h.weak_gradient te hte htc ii
  have d1 : ∫ tt, (LL.precompL E3) (fderiv ℝ ww tt) (ph (xx - tt)) (basisVec ii)
      = -∫ yy, ph yy * (∇ te yy) ii := by
    rw [← integral_sub_left_eq_self _ volume xx, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun yy => ?_)
    simp only [hteg, sub_sub_cancel, ContinuousLinearMap.precompL_apply, LL,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    ring
  have d2 : (∫ tt, ww tt • GG (xx - tt)) ii = ∫ yy, GG yy ii * te yy := by
    have d3 := (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) ii).integral_comp_comm hint2
    have d4 : (∫ tt, ww tt • GG (xx - tt)) ii = ∫ tt, (ww tt • GG (xx - tt)) ii := d3.symm
    rw [d4, ← integral_sub_left_eq_self _ volume xx]
    refine integral_congr_ae (ae_of_all _ fun yy => ?_)
    simp only [sub_sub_cancel, PiLp.smul_apply, smul_eq_mul, te]
    ring
  rw [d1, hweak, d2, neg_neg]

private lemma trial_sobolev (hT : TalentiInequality) {ph : E3 → ℝ} {GG : E3 → E3}
    (h : AxisymmetricTrial ph GG) :
    eLpNorm ph 6 volume ≤ ENNReal.ofReal sobolevS3 * eLpNorm GG 2 volume := by
  have hphi : LocallyIntegrable ph volume := h.memLp.locallyIntegrable (by norm_num)
  let bb : ℕ → ContDiffBump (0 : E3) := fun nn =>
    ⟨1 / (nn + 1 : ℝ), 2 * (1 / (nn + 1 : ℝ)), by positivity, by
      have : (0 : ℝ) < 1 / (nn + 1 : ℝ) := by positivity
      linarith⟩
  let fn : ℕ → E3 → ℝ := fun nn xx => ∫ tt, (bb nn).normed volume tt • ph (xx - tt)
  have hsm : ∀ nn, ContDiff ℝ 1 (fn nn) := fun nn => (trial_mollify h (bb nn)).1
  have hgr : ∀ nn, ∇ (fn nn) = fun xx => ∫ tt, (bb nn).normed volume tt • GG (xx - tt) :=
    fun nn => (trial_mollify h (bb nn)).2
  have h6 : ∀ nn, eLpNorm (fn nn) 6 volume ≤ eLpNorm ph 6 volume := fun nn =>
    eLpNorm_average_le (bb nn).continuous_normed (bb nn).nonneg_normed (bb nn).integrable_normed
      (bb nn).integral_normed h.memLp.aestronglyMeasurable (by norm_num) (by norm_num)
      (hsm nn).continuous.aestronglyMeasurable
  have h2 : ∀ nn, eLpNorm (∇ (fn nn)) 2 volume ≤ eLpNorm GG 2 volume := fun nn => by
    have hc := (continuous_gradient (hsm nn)).aestronglyMeasurable (μ := (volume : Measure E3))
    rw [hgr nn] at hc ⊢
    exact eLpNorm_average_le (bb nn).continuous_normed (bb nn).nonneg_normed
      (bb nn).integrable_normed (bb nn).integral_normed h.gradient_mem.aestronglyMeasurable
      (by norm_num) (by norm_num) hc
  have hle : ∀ nn, eLpNorm (fn nn) 6 volume ≤ ENNReal.ofReal sobolevS3 * eLpNorm GG 2 volume := by
    intro nn
    have m6 : MemLp (fn nn) 6 volume :=
      (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ((h6 nn).trans_lt h.memLp.eLpNorm_lt_top)
    have m2 : MemLp (∇ (fn nn)) 2 volume :=
      (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ((h2 nn).trans_lt h.gradient_mem.eLpNorm_lt_top)
    exact (talenti_of_memLp hT (hsm nn) m6 m2).trans (by gcongr; exact h2 nn)
  have hlim : ∀ᵐ xx, Tendsto (fun nn => fn nn xx) atTop (𝓝 (ph xx)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := bb) (K := 2) ?_
      (Eventually.of_forall fun nn => le_rfl) hphi
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simpa [bb] using this
  exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hle)
    (fun nn => (hsm nn).continuous.aestronglyMeasurable) h.memLp.aestronglyMeasurable hlim

/-! ## Positivity -/

private lemma weighted_le (hT : TalentiInequality) {DD : Set E3} (hD : MeasurableSet DD)
    (hb : Bornology.IsBounded DD) : ∃ KK : ℝ, 0 < KK ∧ ∀ ph GG, AxisymmetricTrial ph GG →
      ∫ xx in DD, (xx 0 ^ 2 + xx 1 ^ 2) * ph xx ^ 2 ≤ KK * ∫ xx, ‖GG xx‖ ^ 2 := by
  obtain ⟨RR, hR⟩ := hb.subset_closedBall 0
  have hfin : IsFiniteMeasure ((volume : Measure E3).restrict DD) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  let MM : ℝ≥0∞ := ENNReal.ofReal sobolevS3 *
    (volume.restrict DD) Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)
  have hM : MM ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _))
    norm_num
  refine ⟨RR ^ 2 * MM.toReal ^ 2 + 1, by positivity, fun ph GG h => ?_⟩
  have hph2 : MemLp ph 2 (volume.restrict DD) :=
    (h.memLp.restrict DD).mono_exponent (by norm_num)
  have hJ : 0 ≤ ∫ xx, ‖GG xx‖ ^ 2 := integral_nonneg fun xx => by positivity
  have h1 : eLpNorm ph 2 (volume.restrict DD) ≤ MM * eLpNorm GG 2 volume := by
    calc eLpNorm ph 2 (volume.restrict DD)
        ≤ eLpNorm ph 6 (volume.restrict DD) *
            (volume.restrict DD) Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hph2.aestronglyMeasurable
      _ ≤ (ENNReal.ofReal sobolevS3 * eLpNorm GG 2 volume) *
            (volume.restrict DD) Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) := by
          gcongr
          exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (trial_sobolev hT h)
      _ = MM * eLpNorm GG 2 volume := by ring
  have h2 : ∫ xx in DD, ph xx ^ 2 ≤ MM.toReal ^ 2 * ∫ xx, ‖GG xx‖ ^ 2 := by
    have a1 := pow_le_pow_left h1 2
    rw [mul_pow, eLpNorm_two_sq hph2, eLpNorm_two_sq h.gradient_mem, ← ENNReal.ofReal_toReal (a := MM) hM,
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at a1
    simpa using a1
  have hI : Integrable (fun xx => ph xx ^ 2) (volume.restrict DD) := hph2.integrable_sq
  have h3 : ∫ xx in DD, (xx 0 ^ 2 + xx 1 ^ 2) * ph xx ^ 2 ≤ ∫ xx in DD, RR ^ 2 * ph xx ^ 2 := by
    refine integral_mono_of_nonneg (ae_of_all _ fun xx => by positivity) (hI.const_mul _) ?_
    filter_upwards [ae_restrict_mem hD] with xx hx
    have hn : ‖xx‖ ≤ RR := by simpa using hR hx
    have hs : ‖xx‖ ^ 2 = xx 0 ^ 2 + xx 1 ^ 2 + xx 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have : xx 0 ^ 2 + xx 1 ^ 2 ≤ RR ^ 2 := by
      nlinarith [norm_nonneg xx, sq_nonneg (xx 2)]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  rw [integral_const_mul] at h3
  calc _ ≤ _ := h3
    _ ≤ RR ^ 2 * (MM.toReal ^ 2 * ∫ xx, ‖GG xx‖ ^ 2) := by gcongr
    _ ≤ _ := by nlinarith

private lemma quotients_nonempty {DD : Set E3} (hD : MeasurableSet DD)
    (hb : Bornology.IsBounded DD) (hne : (interior DD).Nonempty) : (quotients DD).Nonempty := by
  obtain ⟨RR, hR⟩ := hb.subset_closedBall 0
  let ph : E3 → ℝ := fun xx => Real.smoothTransition (RR ^ 2 + 1 - ‖xx‖ ^ 2)
  have hph : ContDiff ℝ 1 ph :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hcs : HasCompactSupport ph := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E3) (RR ^ 2 + 1)) fun xx hx => ?_
    by_contra hcon
    apply hx
    apply Real.smoothTransition.zero_of_nonpos
    have : RR ^ 2 + 1 < ‖xx‖ := by simpa using hcon
    nlinarith [sq_nonneg RR]
  have hgs : HasCompactSupport (∇ ph) := by
    refine (hcs.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E3).symm) (map_zero _)
  have hone : ∀ xx ∈ DD, ph xx = 1 := by
    intro xx hx
    have hn : ‖xx‖ ≤ RR := by simpa using hR hx
    apply Real.smoothTransition.one_of_one_le
    nlinarith [norm_nonneg xx]
  have htrial : AxisymmetricTrial ph (∇ ph) :=
    { memLp := hph.continuous.memLp_of_hasCompactSupport hcs
      gradient_mem := (continuous_gradient hph).memLp_of_hasCompactSupport hgs
      weak_gradient := fun te hte hsupp ii =>
        weak_gradient_of_contDiff hph (hte.of_le (by simp)) hsupp ii
      axisymmetric := fun tt => ae_of_all _ fun xx => by simp only [ph, norm_rotZ] }
  refine ⟨_, ph, ∇ ph, htrial, ?_, rfl⟩
  have e1 : ∫ xx in DD, (xx 0 ^ 2 + xx 1 ^ 2) * ph xx ^ 2 = ∫ xx in DD, (xx 0 ^ 2 + xx 1 ^ 2) := by
    refine setIntegral_congr_fun hD fun xx hx => ?_
    simp only [hone xx hx]
    ring
  rw [e1]
  have hcont : Continuous (fun xx : E3 => xx 0 ^ 2 + xx 1 ^ 2) := by fun_prop
  have hint : IntegrableOn (fun xx : E3 => xx 0 ^ 2 + xx 1 ^ 2) DD volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) RR)).mono_set hR
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun xx => by positivity) hint]
  let HH : Submodule ℝ E3 := LinearMap.ker (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0).toLinearMap
  have hH : volume (HH : Set E3) = 0 := by
    apply Measure.addHaar_submodule
    intro htop
    have : basisVec 0 ∈ HH := by rw [htop]; trivial
    simp [HH, basisVec] at this
  have hpos : 0 < volume (interior DD) := isOpen_interior.measure_pos volume hne
  have hsub : interior DD \ (HH : Set E3)
      ⊆ Function.support (fun xx : E3 => xx 0 ^ 2 + xx 1 ^ 2) ∩ DD := by
    rintro xx ⟨hx, hnx⟩
    refine ⟨?_, interior_subset hx⟩
    have h0 : xx 0 ≠ 0 := fun h0 => hnx (by simpa [HH] using h0)
    have : 0 < xx 0 ^ 2 + xx 1 ^ 2 := by positivity
    exact this.ne'
  calc 0 < volume (interior DD) := hpos
    _ = volume (interior DD \ (HH : Set E3)) := (measure_sdiff_null hH).symm
    _ ≤ _ := measure_mono hsub

/-- `Λ_D > 0` for bounded `D` with nonempty interior. -/
theorem cowlingEigenvalue_pos (hT : TalentiInequality) {DD : Set E3} (hD : MeasurableSet DD)
    (hb : Bornology.IsBounded DD) (hne : (interior DD).Nonempty) : 0 < cowlingEigenvalue DD := by
  obtain ⟨KK, hK, hle⟩ := weighted_le hT hD hb
  refine (inv_pos.mpr hK).trans_le ?_
  change KK⁻¹ ≤ sInf (quotients DD)
  refine le_csInf (quotients_nonempty hD hb hne) ?_
  rintro qq ⟨ph, GG, ht, hpos, rfl⟩
  rw [le_div_iff₀ hpos, inv_mul_le_iff₀ hK]
  exact hle ph GG ht

end DynamoLaws
