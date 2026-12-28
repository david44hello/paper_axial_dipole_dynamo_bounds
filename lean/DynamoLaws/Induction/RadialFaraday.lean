-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Basic

/-!
# The radial component of Faraday's law and radial weights
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient NNReal

private lemma inner_basisVec (vv : E3) (ii : Fin 3) : ⟪vv, basisVec ii⟫ = vv ii := by
  have hreal : ∀ a b : ℝ, ⟪a, b⟫ = a * b := by
    intro a b
    calc ⟪a, b⟫ = ⟪a • (1 : ℝ), b • (1 : ℝ)⟫ := by simp
      _ = a * (b * ⟪(1 : ℝ), (1 : ℝ)⟫) := by
        rw [real_inner_smul_left, real_inner_comm, real_inner_smul_left]
      _ = a * b := by rw [real_inner_self_eq_norm_sq]; simp
  rw [basisVec, PiLp.inner_apply, Fin.sum_univ_three, hreal, hreal, hreal]
  fin_cases ii <;> simp

private lemma toDual_apply_e3 (uu vv : E3) : (InnerProductSpace.toDual ℝ E3 uu) vv = ⟪uu, vv⟫ := by
  simp

private lemma continuous_coord (ii : Fin 3) : Continuous (fun xx : E3 => xx ii) := by
  have h : (fun xx : E3 => xx ii) = fun xx => ⟪xx, basisVec ii⟫ := by
    funext xx
    exact (inner_basisVec xx ii).symm
  rw [h]
  exact continuous_id.inner continuous_const

private lemma continuous_cross {ff gg : E3 → E3} (hf : Continuous ff) (hg : Continuous gg) :
    Continuous (fun xx => cross (ff xx) (gg xx)) := by
  have heq : (fun xx => cross (ff xx) (gg xx)) = fun xx =>
      (ff xx 1 * gg xx 2 - ff xx 2 * gg xx 1) • basisVec 0 +
      (ff xx 2 * gg xx 0 - ff xx 0 * gg xx 2) • basisVec 1 +
      (ff xx 0 * gg xx 1 - ff xx 1 * gg xx 0) • basisVec 2 := by
    funext xx
    ext ii
    fin_cases ii <;> simp [cross, basisVec]
  rw [heq]
  have f0 := (continuous_coord 0).comp hf
  have f1 := (continuous_coord 1).comp hf
  have f2 := (continuous_coord 2).comp hf
  have g0 := (continuous_coord 0).comp hg
  have g1 := (continuous_coord 1).comp hg
  have g2 := (continuous_coord 2).comp hg
  exact ((((f1.mul g2).sub (f2.mul g1)).smul continuous_const).add
    (((f2.mul g0).sub (f0.mul g2)).smul continuous_const)).add
    (((f0.mul g1).sub (f1.mul g0)).smul continuous_const)

private lemma cross_add_left (aa bb cc : E3) :
    cross (aa + bb) cc = cross aa cc + cross bb cc := by
  ext ii
  fin_cases ii <;> simp [cross] <;> ring

private lemma cross_smul_left (rr : ℝ) (aa bb : E3) :
    cross (rr • aa) bb = rr • cross aa bb := by
  ext ii
  fin_cases ii <;> simp [cross] <;> ring

private lemma cross_self (aa : E3) : cross aa aa = 0 := by
  ext ii
  fin_cases ii <;> simp [cross] <;> ring

private lemma hasFDerivAt_norm_sq (xx : E3) :
    HasFDerivAt (fun yy : E3 => ‖yy‖ ^ 2) (InnerProductSpace.toDual ℝ E3 ((2 : ℝ) • xx)) xx := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hsub : (fun hh : E3 => ‖xx + hh‖ ^ 2 - ‖xx‖ ^ 2 -
      InnerProductSpace.toDual ℝ E3 ((2 : ℝ) • xx) hh) = fun hh => ‖hh‖ ^ 2 := by
    funext hh
    rw [norm_add_sq_real, toDual_apply_e3, real_inner_smul_left]
    ring
  rw [hsub, Asymptotics.isLittleO_iff]
  intro cc hc
  filter_upwards [Metric.ball_mem_nhds (0 : E3) hc] with hh hhh
  rw [mem_ball_zero_iff] at hhh
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hhh.le (norm_nonneg _)

private lemma hasFDerivAt_norm_e3 {xx : E3} (hx : xx ≠ 0) :
    HasFDerivAt (norm : E3 → ℝ) (InnerProductSpace.toDual ℝ E3 (‖xx‖⁻¹ • xx)) xx := by
  have hsq_ne : ‖xx‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.2 hx))
  have hcomp := (Real.hasDerivAt_sqrt hsq_ne).comp_hasFDerivAt xx (hasFDerivAt_norm_sq xx)
  have hfun : (Real.sqrt ∘ fun yy : E3 => ‖yy‖ ^ 2) = (norm : E3 → ℝ) := by
    funext yy
    exact Real.sqrt_sq (norm_nonneg yy)
  have hder : (1 / (2 * Real.sqrt (‖xx‖ ^ 2))) • InnerProductSpace.toDual ℝ E3 ((2 : ℝ) • xx) =
      InnerProductSpace.toDual ℝ E3 (‖xx‖⁻¹ • xx) := by
    have hnx : ‖xx‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have hcoeff : (1 / (2 * Real.sqrt (‖xx‖ ^ 2))) • ((2 : ℝ) • xx) = ‖xx‖⁻¹ • xx := by
      rw [smul_smul, Real.sqrt_sq (norm_nonneg xx)]
      congr 1
      field_simp
    simpa using congrArg (InnerProductSpace.toDual ℝ E3) hcoeff
  rwa [hfun, hder] at hcomp

private lemma contDiff_and_grad_radial {hh : ℝ → ℝ} (hh1 : ContDiff ℝ 1 hh)
    (h0 : ∀ᶠ rr in 𝓝 (0 : ℝ), hh rr = hh 0) :
    ContDiff ℝ 1 (fun xx : E3 => hh ‖xx‖) ∧
      ∀ xx : E3, HasGradientAt (fun yy : E3 => hh ‖yy‖) ((deriv hh ‖xx‖ / ‖xx‖) • xx) xx := by
  obtain ⟨dd, hdd, hdd0⟩ := Metric.eventually_nhds_iff.1 h0
  have hderiv0 : ∀ rr : ℝ, |rr| < dd → deriv hh rr = 0 := by
    intro rr hr
    have hev : hh =ᶠ[𝓝 rr] fun _ => hh 0 := by
      have hmem : Metric.ball (0 : ℝ) dd ∈ 𝓝 rr :=
        Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, Real.dist_eq] using hr)
      filter_upwards [hmem] with tt htt
      exact hdd0 htt
    exact ((hasDerivAt_const rr (hh 0)).congr_of_eventuallyEq hev).deriv
  have hF : ∀ xx : E3, HasFDerivAt (fun yy : E3 => hh ‖yy‖)
      (InnerProductSpace.toDual ℝ E3 ((deriv hh ‖xx‖ / ‖xx‖) • xx)) xx := by
    intro xx
    by_cases hx : ‖xx‖ < dd
    · have hmem : Metric.ball (0 : E3) dd ∈ 𝓝 xx :=
        Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hx)
      have hev : (fun yy : E3 => hh ‖yy‖) =ᶠ[𝓝 xx] fun _ => hh 0 := by
        filter_upwards [hmem] with yy hyy
        rw [Metric.mem_ball, dist_zero_right] at hyy
        exact hdd0 (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg yy)] using hyy)
      have hd0 : deriv hh ‖xx‖ = 0 := hderiv0 ‖xx‖ (by rwa [abs_of_nonneg (norm_nonneg xx)])
      have h0der : InnerProductSpace.toDual ℝ E3 ((deriv hh ‖xx‖ / ‖xx‖) • xx) = 0 := by
        simp [hd0]
      rw [h0der]
      exact (hasFDerivAt_const (hh 0) xx).congr_of_eventuallyEq hev
    · have hne : xx ≠ 0 := norm_pos_iff.1 (by linarith)
      have hd : HasDerivAt hh (deriv hh ‖xx‖) ‖xx‖ :=
        ((contDiff_one_iff_deriv.1 hh1).1 ‖xx‖).hasDerivAt
      have hcomp := hd.comp_hasFDerivAt xx (hasFDerivAt_norm_e3 hne)
      have hcoeff : deriv hh ‖xx‖ • (‖xx‖⁻¹ • xx) = (deriv hh ‖xx‖ / ‖xx‖) • xx := by
        rw [smul_smul, div_eq_mul_inv]
      have hder : deriv hh ‖xx‖ • InnerProductSpace.toDual ℝ E3 (‖xx‖⁻¹ • xx) =
          InnerProductSpace.toDual ℝ E3 ((deriv hh ‖xx‖ / ‖xx‖) • xx) := by
        simpa using congrArg (InnerProductSpace.toDual ℝ E3) hcoeff
      rwa [hder] at hcomp
  have hGcont : Continuous (fun xx : E3 => (deriv hh ‖xx‖ / ‖xx‖) • xx) := by
    rw [continuous_iff_continuousAt]
    intro xx
    by_cases hx : ‖xx‖ < dd
    · have hmem : Metric.ball (0 : E3) dd ∈ 𝓝 xx :=
        Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hx)
      have hev : (fun yy : E3 => (deriv hh ‖yy‖ / ‖yy‖) • yy) =ᶠ[𝓝 xx] fun _ => (0 : E3) := by
        filter_upwards [hmem] with yy hyy
        rw [Metric.mem_ball, dist_zero_right] at hyy
        have hd0 : deriv hh ‖yy‖ = 0 := hderiv0 ‖yy‖ (by rwa [abs_of_nonneg (norm_nonneg yy)])
        simp [hd0]
      exact continuousAt_const.congr hev.symm
    · have hnx : ‖xx‖ ≠ 0 := ne_of_gt (by linarith)
      have hdh : ContinuousAt (fun yy : E3 => deriv hh ‖yy‖) xx :=
        ((contDiff_one_iff_deriv.1 hh1).2.comp continuous_norm).continuousAt
      exact (hdh.div continuous_norm.continuousAt hnx).smul continuousAt_id
  refine ⟨contDiff_one_iff_fderiv.2 ⟨fun xx => (hF xx).differentiableAt, ?_⟩,
    fun xx => hasGradientAt_iff_hasFDerivAt.2 (hF xx)⟩
  have hfdeq : fderiv ℝ (fun yy : E3 => hh ‖yy‖) =
      fun xx => InnerProductSpace.toDual ℝ E3 ((deriv hh ‖xx‖ / ‖xx‖) • xx) :=
    funext fun xx => (hF xx).fderiv
  rw [hfdeq]
  exact (InnerProductSpace.toDual ℝ E3).continuous.comp hGcont

private lemma contDiff_and_grad_radial_mul {hh : ℝ → ℝ} (hh1 : ContDiff ℝ 1 hh)
    (h0 : ∀ᶠ rr in 𝓝 (0 : ℝ), hh rr = hh 0) {WW : E3 → ℝ} (hW : ContDiff ℝ 1 WW) :
    ContDiff ℝ 1 (fun xx : E3 => hh ‖xx‖ * WW xx) ∧
      ∀ xx : E3, ∇ (fun yy : E3 => hh ‖yy‖ * WW yy) xx =
        hh ‖xx‖ • ∇ WW xx + (deriv hh ‖xx‖ * WW xx / ‖xx‖) • xx := by
  obtain ⟨hrad_cd, hrad_grad⟩ := contDiff_and_grad_radial hh1 h0
  refine ⟨hrad_cd.mul hW, fun xx => ?_⟩
  have h1 := hasGradientAt_iff_hasFDerivAt.1 (hrad_grad xx)
  have h2 := hasGradientAt_iff_hasFDerivAt.1 (hW.differentiable one_ne_zero xx).hasGradientAt
  have hprod := h1.fun_mul h2
  have hder : hh ‖xx‖ • InnerProductSpace.toDual ℝ E3 (∇ WW xx) +
      WW xx • InnerProductSpace.toDual ℝ E3 ((deriv hh ‖xx‖ / ‖xx‖) • xx) =
      InnerProductSpace.toDual ℝ E3
        (hh ‖xx‖ • ∇ WW xx + (deriv hh ‖xx‖ * WW xx / ‖xx‖) • xx) := by
    have hvec : hh ‖xx‖ • ∇ WW xx + WW xx • ((deriv hh ‖xx‖ / ‖xx‖) • xx) =
        hh ‖xx‖ • ∇ WW xx + (deriv hh ‖xx‖ * WW xx / ‖xx‖) • xx := by
      rw [smul_smul]
      congr 2
      ring
    simpa using congrArg (InnerProductSpace.toDual ℝ E3) hvec
  rw [hder] at hprod
  exact (hasGradientAt_iff_hasFDerivAt.2 hprod).gradient

private lemma curl_smul_id {ff : E3 → ℝ} {xx : E3} (hff : DifferentiableAt ℝ ff xx) :
    curl (fun yy : E3 => ff yy • yy) xx = cross (∇ ff xx) xx := by
  have h := hff.hasFDerivAt.smul (hasFDerivAt_id xx)
  have hfderiv : fderiv ℝ (fun yy : E3 => ff yy • yy) xx =
      ff xx • ContinuousLinearMap.id ℝ E3 + (fderiv ℝ ff xx).smulRight xx := h.fderiv
  have hgrad : fderiv ℝ ff xx = InnerProductSpace.toDual ℝ E3 (∇ ff xx) :=
    (hasGradientAt_iff_hasFDerivAt.1 hff.hasGradientAt).fderiv
  have hpart : ∀ ii : Fin 3, fderiv ℝ ff xx (basisVec ii) = (∇ ff xx) ii := fun ii => by
    rw [hgrad, toDual_apply_e3, inner_basisVec]
  have hval : ∀ ii jj : Fin 3,
      (fderiv ℝ (fun yy : E3 => ff yy • yy) xx (basisVec ii)) jj =
        ff xx * (basisVec ii) jj + (∇ ff xx) ii * xx jj := fun ii jj => by
    rw [hfderiv]
    simp [hpart]
  ext ii
  fin_cases ii <;> simp [curl, cross, hval] <;> simp [basisVec] <;> ring

private lemma integrableOn_inner_of_locallyIntegrable {ff gg : E3 → E3} {ss : Set E3}
    (hf : LocallyIntegrable ff volume) (hs : MeasurableSet ss) (hb : Bornology.IsBounded ss)
    (hg : AEStronglyMeasurable gg (volume.restrict ss)) {MM : ℝ}
    (hM : ∀ xx ∈ ss, ‖gg xx‖ ≤ MM) :
    IntegrableOn (fun xx => ⟪ff xx, gg xx⟫) ss := by
  obtain ⟨RR, hR⟩ := hb.subset_closedBall (0 : E3)
  have hf_s : IntegrableOn ff ss :=
    (hf.integrableOn_isCompact (isCompact_closedBall 0 RR)).mono_set hR
  refine (hf_s.norm.const_mul (max MM 0)).mono'
    (continuous_inner.comp_aestronglyMeasurable (hf_s.aestronglyMeasurable.prodMk hg)) ?_
  filter_upwards [ae_restrict_mem hs] with xx hxx
  calc ‖⟪ff xx, gg xx⟫‖ = |⟪ff xx, gg xx⟫| := Real.norm_eq_abs _
    _ ≤ ‖ff xx‖ * ‖gg xx‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖ff xx‖ * max MM 0 :=
      mul_le_mul_of_nonneg_left ((hM xx hxx).trans (le_max_left _ _)) (norm_nonneg _)
    _ = max MM 0 * ‖ff xx‖ := mul_comm _ _

private lemma integral_radial_eq_zero_of_bump {ri ro : ℝ} (hio : ri < ro)
    {gg : E3 → ℝ} (hgg : IntegrableOn gg {xx : E3 | ri < ‖xx‖ ∧ ‖xx‖ < ro})
    (h0 : ∀ th : ℝ → ℝ, ContDiff ℝ ∞ th → HasCompactSupport th → tsupport th ⊆ Ioo ri ro →
      ∫ xx in {xx : E3 | ri < ‖xx‖ ∧ ‖xx‖ < ro}, th ‖xx‖ * gg xx = 0)
    {rho : ℝ → ℝ} (hr : Measurable rho) {CC : ℝ} (hC : ∀ rr, |rho rr| ≤ CC) :
    ∫ xx in {xx : E3 | ri < ‖xx‖ ∧ ‖xx‖ < ro}, rho ‖xx‖ * gg xx = 0 := by
  set S : Set E3 := {xx : E3 | ri < ‖xx‖ ∧ ‖xx‖ < ro}
  have hS : MeasurableSet S :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  set gg' : E3 → ℝ := hgg.aestronglyMeasurable.mk gg
  have hgg'_meas : Measurable gg' := hgg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgg'_ae : gg =ᵐ[volume.restrict S] gg' := hgg.aestronglyMeasurable.ae_eq_mk
  have hgg'_int : IntegrableOn gg' S := hgg.congr_fun_ae hgg'_ae
  let gp : E3 → ℝ := fun xx => max (gg' xx) 0
  let gm : E3 → ℝ := fun xx => max (-gg' xx) 0
  have hgp_meas : Measurable gp := hgg'_meas.max measurable_const
  have hgm_meas : Measurable gm := hgg'_meas.neg.max measurable_const
  have hgp_nn : ∀ xx, 0 ≤ gp xx := fun xx => le_max_right _ _
  have hgm_nn : ∀ xx, 0 ≤ gm xx := fun xx => le_max_right _ _
  have hgp_int : IntegrableOn gp S := by
    refine hgg'_int.norm.mono' hgp_meas.aestronglyMeasurable (Eventually.of_forall fun xx => ?_)
    rw [Real.norm_of_nonneg (hgp_nn xx), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hgm_int : IntegrableOn gm S := by
    refine hgg'_int.norm.mono' hgm_meas.aestronglyMeasurable (Eventually.of_forall fun xx => ?_)
    rw [Real.norm_of_nonneg (hgm_nn xx), Real.norm_eq_abs]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hsub : ∀ xx, gp xx - gm xx = gg' xx := fun xx => by
    dsimp [gp, gm]
    rcases le_total 0 (gg' xx) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  let μp : Measure E3 := (volume.restrict S).withDensity (fun xx => ENNReal.ofReal (gp xx))
  let μm : Measure E3 := (volume.restrict S).withDensity (fun xx => ENNReal.ofReal (gm xx))
  haveI : IsFiniteMeasure μp := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgp_int (Eventually.of_forall hgp_nn)]
    exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure μm := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgm_int (Eventually.of_forall hgm_nn)]
    exact ENNReal.ofReal_lt_top⟩
  let νp : Measure ℝ := μp.map (norm : E3 → ℝ)
  let νm : Measure ℝ := μm.map (norm : E3 → ℝ)
  haveI : IsFiniteMeasure νp := ⟨by
    rw [Measure.map_apply continuous_norm.measurable MeasurableSet.univ]
    exact measure_lt_top _ _⟩
  haveI : IsFiniteMeasure νm := ⟨by
    rw [Measure.map_apply continuous_norm.measurable MeasurableSet.univ]
    exact measure_lt_top _ _⟩
  have hint_diff : ∀ {ff : ℝ → ℝ} (hfm : Measurable ff) {MM : ℝ} (hfM : ∀ rr, |ff rr| ≤ MM),
      (∫ rr, ff rr ∂νp) - (∫ rr, ff rr ∂νm) = ∫ xx in S, ff ‖xx‖ * gg xx := by
    intro ff hfm MM hfM
    have hM0 : 0 ≤ MM := le_trans (abs_nonneg _) (hfM 0)
    have hfp : ∫ rr, ff rr ∂νp = ∫ xx in S, ff ‖xx‖ * gp xx := by
      dsimp only [νp, μp]
      have hgp_ofReal : Measurable (fun xx => ENNReal.ofReal (gp xx)) :=
        ENNReal.measurable_ofReal.comp hgp_meas
      rw [integral_map continuous_norm.aemeasurable hfm.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hgp_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext xx
      rw [ENNReal.toReal_ofReal (hgp_nn xx), smul_eq_mul, mul_comm]
    have hfm' : ∫ rr, ff rr ∂νm = ∫ xx in S, ff ‖xx‖ * gm xx := by
      dsimp only [νm, μm]
      have hgm_ofReal : Measurable (fun xx => ENNReal.ofReal (gm xx)) :=
        ENNReal.measurable_ofReal.comp hgm_meas
      rw [integral_map continuous_norm.aemeasurable hfm.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hgm_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext xx
      rw [ENNReal.toReal_ofReal (hgm_nn xx), smul_eq_mul, mul_comm]
    have h1 : IntegrableOn (fun xx => ff ‖xx‖ * gp xx) S := by
      refine (hgp_int.const_mul MM).mono'
        ((hfm.comp continuous_norm.measurable).mul hgp_meas).aestronglyMeasurable
        (Eventually.of_forall fun xx => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgp_nn xx)]
      exact mul_le_mul_of_nonneg_right (hfM ‖xx‖) (hgp_nn xx)
    have h2 : IntegrableOn (fun xx => ff ‖xx‖ * gm xx) S := by
      refine (hgm_int.const_mul MM).mono'
        ((hfm.comp continuous_norm.measurable).mul hgm_meas).aestronglyMeasurable
        (Eventually.of_forall fun xx => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgm_nn xx)]
      exact mul_le_mul_of_nonneg_right (hfM ‖xx‖) (hgm_nn xx)
    rw [hfp, hfm', ← integral_sub h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [hgg'_ae] with xx hxx
    rw [hxx, ← mul_sub, hsub]
  have hν_compl_p : νp (Ioo ri ro)ᶜ = 0 := by
    rw [Measure.map_apply continuous_norm.measurable measurableSet_Ioo.compl]
    have hpre : (norm : E3 → ℝ) ⁻¹' (Ioo ri ro)ᶜ = Sᶜ := by ext xx; simp [S]
    rw [hpre, withDensity_apply _ hS.compl]
    simp [Measure.restrict_restrict hS.compl]
  have hν_compl_m : νm (Ioo ri ro)ᶜ = 0 := by
    rw [Measure.map_apply continuous_norm.measurable measurableSet_Ioo.compl]
    have hpre : (norm : E3 → ℝ) ⁻¹' (Ioo ri ro)ᶜ = Sᶜ := by ext xx; simp [S]
    rw [hpre, withDensity_apply _ hS.compl]
    simp [Measure.restrict_restrict hS.compl]
  have hIoo_strict : ∀ aa bb : ℝ, ri < aa → aa < bb → bb < ro → νp (Ioo aa bb) = νm (Ioo aa bb) := by
    intro aa bb hra hab hbr
    set cc : ℝ := (aa + bb) / 2
    set RR : ℝ := (bb - aa) / 2
    have hRR : 0 < RR := by dsimp [RR]; linarith
    let bn : ℕ → ContDiffBump cc := fun nn =>
      ⟨RR * (1 - 1 / ((nn : ℝ) + 2)), RR, by
        have hpos : (0 : ℝ) < (nn : ℝ) + 2 := by positivity
        have hlt : 1 / ((nn : ℝ) + 2) < 1 := by
          rw [div_lt_one hpos]; linarith
        exact mul_pos hRR (sub_pos.2 hlt), by
        have hpos : (0 : ℝ) < 1 / ((nn : ℝ) + 2) := by positivity
        nlinarith⟩
    have hbn_eq : ∀ nn, ∫ rr, (bn nn : ℝ → ℝ) rr ∂νp = ∫ rr, (bn nn : ℝ → ℝ) rr ∂νm := by
      intro nn
      have hts : tsupport (bn nn : ℝ → ℝ) ⊆ Ioo ri ro := by
        rw [(bn nn).tsupport_eq]
        intro rr hrr
        rw [Metric.mem_closedBall, Real.dist_eq] at hrr
        have h1 := abs_le.1 hrr
        dsimp [bn, cc, RR] at h1
        exact ⟨by linarith, by linarith⟩
      have hdiff := hint_diff (bn nn).continuous.measurable (MM := 1) fun rr => by
        rw [abs_of_nonneg (bn nn).nonneg]; exact (bn nn).le_one
      have hzero := h0 (bn nn) (bn nn).contDiff (bn nn).hasCompactSupport hts
      linarith
    have hlim : ∀ rr : ℝ, Tendsto (fun nn => (bn nn : ℝ → ℝ) rr) atTop
        (𝓝 ((Ioo aa bb).indicator (fun _ => (1 : ℝ)) rr)) := by
      intro rr
      by_cases hrr : rr ∈ Ioo aa bb
      · simp only [indicator_of_mem hrr]
        have hdist : |rr - cc| < RR := abs_lt.2
          ⟨by dsimp [cc, RR]; linarith [hrr.1], by dsimp [cc, RR]; linarith [hrr.2]⟩
        have hgap : 0 < RR - |rr - cc| := sub_pos.2 hdist
        obtain ⟨NN, hNN⟩ := exists_nat_gt (RR / (RR - |rr - cc|))
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨NN, fun nn hnn => ?_⟩)
        symm
        apply (bn nn).one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq]
        have hnn' : (NN : ℝ) ≤ nn := Nat.cast_le.2 hnn
        have hden : (0 : ℝ) < (nn : ℝ) + 2 := by positivity
        have hdiv : RR / ((nn : ℝ) + 2) < RR - |rr - cc| := by
          rw [div_lt_iff₀ hden]
          have h1 : RR < (NN : ℝ) * (RR - |rr - cc|) := (div_lt_iff₀ hgap).1 hNN
          nlinarith
        change |rr - cc| ≤ RR * (1 - 1 / ((nn : ℝ) + 2))
        have : RR * (1 - 1 / ((nn : ℝ) + 2)) = RR - RR / ((nn : ℝ) + 2) := by ring
        linarith
      · simp only [indicator_of_notMem hrr]
        have hle : RR ≤ dist rr cc := by
          rw [Real.dist_eq]
          by_contra hlt
          push_neg at hlt
          have h1 := abs_lt.1 hlt
          dsimp [cc, RR] at h1
          exact hrr ⟨by linarith, by linarith⟩
        have hzero : ∀ nn, (bn nn : ℝ → ℝ) rr = 0 := fun nn => (bn nn).zero_of_le_dist hle
        simp [hzero]
    have hbound : ∀ nn rr, ‖(bn nn : ℝ → ℝ) rr‖ ≤ (1 : ℝ) := fun nn rr => by
      rw [Real.norm_eq_abs, abs_of_nonneg (bn nn).nonneg]
      exact (bn nn).le_one
    have htp : Tendsto (fun nn => ∫ rr, (bn nn : ℝ → ℝ) rr ∂νp) atTop
        (𝓝 (∫ rr, (Ioo aa bb).indicator (fun _ => (1 : ℝ)) rr ∂νp)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun nn => (bn nn).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun nn => Eventually.of_forall (hbound nn)) (Eventually.of_forall hlim)
    have htm : Tendsto (fun nn => ∫ rr, (bn nn : ℝ → ℝ) rr ∂νm) atTop
        (𝓝 (∫ rr, (Ioo aa bb).indicator (fun _ => (1 : ℝ)) rr ∂νm)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun nn => (bn nn).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun nn => Eventually.of_forall (hbound nn)) (Eventually.of_forall hlim)
    have htm' : Tendsto (fun nn => ∫ rr, (bn nn : ℝ → ℝ) rr ∂νp) atTop
        (𝓝 (∫ rr, (Ioo aa bb).indicator (fun _ => (1 : ℝ)) rr ∂νm)) := by
      simpa only [hbn_eq] using htm
    have heq := tendsto_nhds_unique htp htm'
    rw [integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at heq
    change (νp (Ioo aa bb)).toReal = (νm (Ioo aa bb)).toReal at heq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top νp _) (measure_ne_top νm _)).1 heq
  have hIoo_ri : ∀ dd : ℝ, ri < dd → dd ≤ ro → νp (Ioo ri dd) = νm (Ioo ri dd) := by
    intro dd hrid hdro
    let fn : ℕ → Set ℝ := fun nn =>
      Ioo (ri + (dd - ri) / ((nn : ℝ) + 3)) (dd - (dd - ri) / ((nn : ℝ) + 3))
    have hmono : Monotone fn := by
      intro m n hmn x hx
      have hmn' : (m : ℝ) + 3 ≤ (n : ℝ) + 3 := by
        have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
        linarith
      have hdiv : (dd - ri) / ((n : ℝ) + 3) ≤ (dd - ri) / ((m : ℝ) + 3) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) hmn'
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hunion : ⋃ nn : ℕ, fn nn = Ioo ri dd := by
      ext xx
      simp only [mem_iUnion, mem_Ioo, fn]
      constructor
      · rintro ⟨nn, h1, h2⟩
        have hpos : (0 : ℝ) < (dd - ri) / ((nn : ℝ) + 3) := by
          apply div_pos <;> linarith
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        set eps : ℝ := min (xx - ri) (dd - xx)
        have heps : 0 < eps := lt_min (by linarith) (by linarith)
        obtain ⟨nn, hnn⟩ := exists_nat_gt ((dd - ri) / eps)
        refine ⟨nn, ?_, ?_⟩
        · have hdiv : (dd - ri) / ((nn : ℝ) + 3) < eps := by
            rw [div_lt_iff₀ (by positivity)]
            have hlt : dd - ri < (nn : ℝ) * eps := (div_lt_iff₀ heps).1 hnn
            nlinarith
          have : eps ≤ xx - ri := min_le_left _ _
          linarith
        · have hdiv : (dd - ri) / ((nn : ℝ) + 3) < eps := by
            rw [div_lt_iff₀ (by positivity)]
            have hlt : dd - ri < (nn : ℝ) * eps := (div_lt_iff₀ heps).1 hnn
            nlinarith
          have : eps ≤ dd - xx := min_le_right _ _
          linarith
    have hfn_eq : ∀ nn, νp (fn nn) = νm (fn nn) := by
      intro nn
      have hpos : (0 : ℝ) < (dd - ri) / ((nn : ℝ) + 3) := div_pos (by linarith) (by positivity)
      have hlt2 : 2 * ((dd - ri) / ((nn : ℝ) + 3)) < dd - ri := by
        have hden : (0 : ℝ) < (nn : ℝ) + 3 := by positivity
        have : 2 * (dd - ri) < (dd - ri) * ((nn : ℝ) + 3) := by nlinarith
        calc 2 * ((dd - ri) / ((nn : ℝ) + 3)) = (2 * (dd - ri)) / ((nn : ℝ) + 3) := by ring
          _ < dd - ri := (div_lt_iff₀ hden).2 this
      exact hIoo_strict _ _ (by linarith) (by linarith) (by linarith)
    have hlim' : ∀ rr : ℝ, Tendsto (fun nn => (fn nn).indicator (fun _ => (1 : ℝ)) rr) atTop
        (𝓝 ((Ioo ri dd).indicator (fun _ => (1 : ℝ)) rr)) := by
      intro rr
      by_cases hrr : rr ∈ Ioo ri dd
      · rw [indicator_of_mem hrr]
        have hmem : rr ∈ ⋃ nn, fn nn := by rwa [hunion]
        obtain ⟨NN, hNN⟩ := mem_iUnion.1 hmem
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨NN, fun nn hnn => ?_⟩)
        symm
        exact indicator_of_mem (hmono hnn hNN) _
      · rw [indicator_of_notMem hrr]
        have hzero : ∀ nn, (fn nn).indicator (fun _ => (1 : ℝ)) rr = 0 := fun nn =>
          indicator_of_notMem (fun h => hrr (by rw [← hunion]; exact mem_iUnion.2 ⟨nn, h⟩)) _
        simp [hzero]
    have hbound' : ∀ nn rr, ‖(fn nn).indicator (fun _ => (1 : ℝ)) rr‖ ≤ (1 : ℝ) := fun nn rr => by
      by_cases h : rr ∈ fn nn
      · simp [indicator_of_mem h]
      · simp [indicator_of_notMem h]
    have hmeas' : ∀ nn, AEStronglyMeasurable ((fn nn).indicator (fun _ => (1 : ℝ))) νp := fun nn =>
      (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
    have hmeas'' : ∀ nn, AEStronglyMeasurable ((fn nn).indicator (fun _ => (1 : ℝ))) νm := fun nn =>
      (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
    have htp' := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hmeas'
      (integrable_const 1) (fun nn => Eventually.of_forall (hbound' nn)) (Eventually.of_forall hlim')
    have htm' := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hmeas''
      (integrable_const 1) (fun nn => Eventually.of_forall (hbound' nn)) (Eventually.of_forall hlim')
    have hint_eq : ∀ nn, ∫ rr, (fn nn).indicator (fun _ => (1 : ℝ)) rr ∂νp =
        ∫ rr, (fn nn).indicator (fun _ => (1 : ℝ)) rr ∂νm := fun nn => by
      rw [integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      change (νp (fn nn)).toReal = (νm (fn nn)).toReal
      rw [hfn_eq nn]
    have htm'' : Tendsto (fun nn => ∫ rr, (fn nn).indicator (fun _ => (1 : ℝ)) rr ∂νp) atTop
        (𝓝 (∫ rr, (Ioo ri dd).indicator (fun _ => (1 : ℝ)) rr ∂νm)) := by
      simpa only [hint_eq] using htm'
    have heq := tendsto_nhds_unique htp' htm''
    rw [integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at heq
    change (νp (Ioo ri dd)).toReal = (νm (Ioo ri dd)).toReal at heq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top νp _) (measure_ne_top νm _)).1 heq
  have hinter_p : ∀ A : Set ℝ, νp A = νp (A ∩ Ioo ri ro) := fun A =>
    le_antisymm (by
      calc νp A ≤ νp ((A ∩ Ioo ri ro) ∪ (Ioo ri ro)ᶜ) :=
            measure_mono fun x hx => by
              by_cases h : x ∈ Ioo ri ro
              · exact Or.inl ⟨hx, h⟩
              · exact Or.inr h
        _ ≤ νp (A ∩ Ioo ri ro) + νp (Ioo ri ro)ᶜ := measure_union_le _ _
        _ = νp (A ∩ Ioo ri ro) := by rw [hν_compl_p, add_zero])
      (measure_mono inter_subset_left)
  have hinter_m : ∀ A : Set ℝ, νm A = νm (A ∩ Ioo ri ro) := fun A =>
    le_antisymm (by
      calc νm A ≤ νm ((A ∩ Ioo ri ro) ∪ (Ioo ri ro)ᶜ) :=
            measure_mono fun x hx => by
              by_cases h : x ∈ Ioo ri ro
              · exact Or.inl ⟨hx, h⟩
              · exact Or.inr h
        _ ≤ νm (A ∩ Ioo ri ro) + νm (Ioo ri ro)ᶜ := measure_union_le _ _
        _ = νm (A ∩ Ioo ri ro) := by rw [hν_compl_m, add_zero])
      (measure_mono inter_subset_left)
  have hIio : ∀ cc : ℝ, νp (Iio cc) = νm (Iio cc) := by
    intro cc
    rw [hinter_p, hinter_m]
    have heq : Iio cc ∩ Ioo ri ro = Ioo ri (min cc ro) := by
      ext xx; simp only [mem_inter_iff, mem_Iio, mem_Ioo, lt_min_iff]; tauto
    rw [heq]
    by_cases hlt : ri < min cc ro
    · exact hIoo_ri (min cc ro) hlt (min_le_right _ _)
    · rw [Ioo_eq_empty hlt, measure_empty, measure_empty]
  have huniv : νp univ = νm univ := by
    rw [hinter_p, hinter_m, univ_inter]
    exact hIoo_ri ro hio le_rfl
  have hν_eq : νp = νm := by
    have hgen : (inferInstance : MeasurableSpace ℝ) =
        MeasurableSpace.generateFrom (Set.range (Iio : ℝ → Set ℝ)) := by
      have hborel : (inferInstance : MeasurableSpace ℝ) = borel ℝ := BorelSpace.measurable_eq
      rw [hborel, borel_eq_generateFrom_Iio]
    have hpi : IsPiSystem (Set.range (Iio : ℝ → Set ℝ)) := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact ⟨min a b, by rw [Iio_inter_Iio]⟩
    refine Measure.ext fun s hs => ?_
    refine MeasurableSpace.induction_on_inter (C := fun t _ => νp t = νm t) hgen hpi
      (by simp)
      (by rintro _ ⟨a, rfl⟩; exact hIio a)
      (fun t ht h => by
        rw [measure_compl ht (measure_ne_top νp t), measure_compl ht (measure_ne_top νm t),
          huniv, h])
      (fun f hdisj hm hf => by
        rw [measure_iUnion hdisj hm, measure_iUnion hdisj hm]
        congr 1; funext i; exact hf i)
      s hs
  rw [← hint_diff hr hC, hν_eq, sub_self]

/-- `∫ ρ(r) (x·∂ₜB) W = -∫ ρ(r) E·(∇W × x)` on every concentric shell and for every bounded radial
weight `ρ`: a radial factor of the test function does not contribute to `∇(ρ W) × x`. -/
theorem integral_rate_radial {ri ro : ℝ} (hi : 0 ≤ ri) (hio : ri < ro) {dB EE : E3 → E3}
    (hd : LocallyIntegrable dB volume) (hE : LocallyIntegrable EE volume)
    (hF : ∀ Ph : E3 → E3, ContDiff ℝ 1 Ph → HasCompactSupport Ph →
      ∫ xx, ⟪dB xx, Ph xx⟫ = -∫ xx, ⟪EE xx, curl Ph xx⟫)
    {WW : E3 → ℝ} (hW : ContDiff ℝ 1 WW) {rho : ℝ → ℝ} (hr : Measurable rho) {CC : ℝ}
    (hC : ∀ rr, |rho rr| ≤ CC) :
    ∫ xx in shell ri ro, rho ‖xx‖ * (⟪xx, dB xx⟫ * WW xx)
      = -∫ xx in shell ri ro, rho ‖xx‖ * ⟪EE xx, cross (∇ WW xx) xx⟫ := by
  set S : Set E3 := {xx : E3 | ri < ‖xx‖ ∧ ‖xx‖ < ro}
  have hS_meas : MeasurableSet S :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hS_sub_ball : S ⊆ Metric.closedBall (0 : E3) ro := fun xx hxx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hxx.2.le
  have hS_bdd : Bornology.IsBounded S := (Metric.isBounded_closedBall).subset hS_sub_ball
  have hS_ae : shell ri ro =ᵐ[volume] S := by
    have h0 : ∀ᵐ xx : E3 ∂volume, xx ≠ 0 := ae_iff.2 (by simpa using measure_singleton (0 : E3))
    filter_upwards [h0] with xx hxx
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2.elim id (fun h => by linarith [norm_pos_iff.2 hxx]), h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, Or.inl h1⟩
  have hcont1 : Continuous (fun xx : E3 => WW xx • xx) := hW.continuous.smul continuous_id
  have hcont2 : Continuous (fun xx : E3 => cross (∇ WW xx) xx) :=
    continuous_cross (continuous_gradient hW) continuous_id
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : E3) ro).exists_bound_of_continuousOn hcont1.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : E3) ro).exists_bound_of_continuousOn hcont2.continuousOn
  have hM1_nn : 0 ≤ max M1 0 := le_max_right _ _
  have hM2_nn : 0 ≤ max M2 0 := le_max_right _ _
  have hC0 : 0 ≤ CC := le_trans (abs_nonneg _) (hC 0)
  have hint_part1 : ∀ {ff : ℝ → ℝ}, Measurable ff → ∀ {MM : ℝ}, (∀ rr, |ff rr| ≤ MM) →
      IntegrableOn (fun xx => ff ‖xx‖ * (⟪xx, dB xx⟫ * WW xx)) S := by
    intro ff hfm MM hfM
    have hM0 : 0 ≤ MM := le_trans (abs_nonneg _) (hfM 0)
    have heq : (fun xx => ff ‖xx‖ * (⟪xx, dB xx⟫ * WW xx)) =
        fun xx => ⟪dB xx, ff ‖xx‖ • (WW xx • xx)⟫ := by
      funext xx
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
      ring
    rw [heq]
    refine integrableOn_inner_of_locallyIntegrable hd hS_meas hS_bdd
      (continuous_smul.comp_aestronglyMeasurable
        ((hfm.comp continuous_norm.measurable).aestronglyMeasurable.prodMk
          hcont1.aestronglyMeasurable))
      (MM := MM * max M1 0) fun xx hxx => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hfM ‖xx‖) ((hM1 xx (hS_sub_ball hxx)).trans (le_max_left _ _))
      (norm_nonneg _) hM0
  have hint_part2 : ∀ {ff : ℝ → ℝ}, Measurable ff → ∀ {MM : ℝ}, (∀ rr, |ff rr| ≤ MM) →
      IntegrableOn (fun xx => ff ‖xx‖ * ⟪EE xx, cross (∇ WW xx) xx⟫) S := by
    intro ff hfm MM hfM
    have hM0 : 0 ≤ MM := le_trans (abs_nonneg _) (hfM 0)
    have heq : (fun xx => ff ‖xx‖ * ⟪EE xx, cross (∇ WW xx) xx⟫) =
        fun xx => ⟪EE xx, ff ‖xx‖ • cross (∇ WW xx) xx⟫ := by
      funext xx
      rw [real_inner_smul_right]
    rw [heq]
    refine integrableOn_inner_of_locallyIntegrable hE hS_meas hS_bdd
      (continuous_smul.comp_aestronglyMeasurable
        ((hfm.comp continuous_norm.measurable).aestronglyMeasurable.prodMk
          hcont2.aestronglyMeasurable))
      (MM := MM * max M2 0) fun xx hxx => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hfM ‖xx‖) ((hM2 xx (hS_sub_ball hxx)).trans (le_max_left _ _))
      (norm_nonneg _) hM0
  let gg : E3 → ℝ := fun xx => ⟪xx, dB xx⟫ * WW xx + ⟪EE xx, cross (∇ WW xx) xx⟫
  have hgg_int : IntegrableOn gg S := by
    have h1 := hint_part1 (ff := fun _ => 1) measurable_const (MM := 1) fun _ => by simp
    have h2 := hint_part2 (ff := fun _ => 1) measurable_const (MM := 1) fun _ => by simp
    simpa [gg] using h1.fun_add h2
  have hbump : ∀ th : ℝ → ℝ, ContDiff ℝ ∞ th → HasCompactSupport th → tsupport th ⊆ Ioo ri ro →
      ∫ xx in S, th ‖xx‖ * gg xx = 0 := by
    intro th hth_cd hth_cs hth_sub
    have h0_notMem : (0 : ℝ) ∉ tsupport th := fun hmem => by
      have := hth_sub hmem
      linarith [this.1]
    have hth0_eq : th 0 = 0 := image_eq_zero_of_notMem_tsupport h0_notMem
    have hth0 : ∀ᶠ rr in 𝓝 (0 : ℝ), th rr = th 0 := by
      have hopen : (tsupport th)ᶜ ∈ 𝓝 (0 : ℝ) :=
        (isClosed_tsupport th).isOpen_compl.mem_nhds h0_notMem
      filter_upwards [hopen] with rr hrr
      rw [hth0_eq]
      exact image_eq_zero_of_notMem_tsupport hrr
    have hth1 : ContDiff ℝ 1 th := hth_cd.of_le (by simp)
    obtain ⟨hff_cd, hff_grad⟩ := contDiff_and_grad_radial_mul hth1 hth0 hW
    let Ph : E3 → E3 := fun xx => (th ‖xx‖ * WW xx) • xx
    have hPh_cd : ContDiff ℝ 1 Ph := hff_cd.smul contDiff_id
    have hPh_zero_out : ∀ xx, xx ∉ S → Ph xx = 0 := by
      intro xx hxx
      have hnr : ‖xx‖ ∉ Ioo ri ro := fun h => hxx h
      have hnt : ‖xx‖ ∉ tsupport th := fun h => hnr (hth_sub h)
      simp [Ph, image_eq_zero_of_notMem_tsupport hnt]
    have hPh_cs : HasCompactSupport Ph :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) ro)
        fun xx hxx => hS_sub_ball (by by_contra h; exact hxx (hPh_zero_out xx h))
    have hcurl : ∀ xx : E3, curl Ph xx = th ‖xx‖ • cross (∇ WW xx) xx := by
      intro xx
      rw [curl_smul_id (hff_cd.differentiable one_ne_zero xx), hff_grad xx,
        cross_add_left, cross_smul_left, cross_smul_left, cross_self, smul_zero, add_zero]
    have hfar := hF Ph hPh_cd hPh_cs
    have h1_eq : ∫ xx, ⟪dB xx, Ph xx⟫ = ∫ xx in S, th ‖xx‖ * (⟪xx, dB xx⟫ * WW xx) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun xx hxx => by
        rw [hPh_zero_out xx hxx, inner_zero_right])]
      refine setIntegral_congr_fun hS_meas fun xx _ => ?_
      dsimp only [Ph]
      rw [real_inner_smul_right, real_inner_comm (dB xx) xx]
      ring
    have h2_eq : ∫ xx, ⟪EE xx, curl Ph xx⟫ = ∫ xx in S, th ‖xx‖ * ⟪EE xx, cross (∇ WW xx) xx⟫ := by
      simp_rw [hcurl, real_inner_smul_right]
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun xx hxx => by
        have hnr : ‖xx‖ ∉ Ioo ri ro := fun h => hxx h
        have hnt : ‖xx‖ ∉ tsupport th := fun h => hnr (hth_sub h)
        simp [image_eq_zero_of_notMem_tsupport hnt]
    rw [h1_eq, h2_eq] at hfar
    obtain ⟨Mth, hMth⟩ := IsCompact.exists_bound_of_continuousOn hth_cs hth_cd.continuous.continuousOn
    have hth_bdd : ∀ rr, |th rr| ≤ max Mth 0 := fun rr => by
      by_cases hmem : rr ∈ tsupport th
      · refine le_trans ?_ (le_max_left _ _)
        simpa [Real.norm_eq_abs] using hMth rr hmem
      · rw [image_eq_zero_of_notMem_tsupport hmem, abs_zero]
        exact le_max_right _ _
    have hi1 := hint_part1 hth_cd.continuous.measurable hth_bdd
    have hi2 := hint_part2 hth_cd.continuous.measurable hth_bdd
    have hsplit : ∫ xx in S, th ‖xx‖ * gg xx =
        (∫ xx in S, th ‖xx‖ * (⟪xx, dB xx⟫ * WW xx)) +
        ∫ xx in S, th ‖xx‖ * ⟪EE xx, cross (∇ WW xx) xx⟫ := by
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_fun hS_meas fun xx _ => ?_
      dsimp [gg]; ring
    linarith
  have hzero := integral_radial_eq_zero_of_bump hio hgg_int hbump hr hC
  have hi1 := hint_part1 hr hC
  have hi2 := hint_part2 hr hC
  have hsplit : ∫ xx in S, rho ‖xx‖ * gg xx =
      (∫ xx in S, rho ‖xx‖ * (⟪xx, dB xx⟫ * WW xx)) +
      ∫ xx in S, rho ‖xx‖ * ⟪EE xx, cross (∇ WW xx) xx⟫ := by
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun hS_meas fun xx _ => ?_
    dsimp [gg]; ring
  rw [setIntegral_congr_set hS_ae, setIntegral_congr_set hS_ae]
  linarith

private lemma abs_deriv_le_of_lipschitz {hh : ℝ → ℝ} {KK : ℝ≥0} (hh1 : LipschitzWith KK hh)
    (rr : ℝ) : |deriv hh rr| ≤ KK := by
  by_cases hd : DifferentiableAt ℝ hh rr
  · have hslope : Tendsto (fun tt => ‖slope hh rr tt‖) (𝓝[≠] rr) (𝓝 ‖deriv hh rr‖) :=
      (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).norm
    have hle : ∀ᶠ tt in 𝓝[≠] rr, ‖slope hh rr tt‖ ≤ (KK : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with tt htt
      rw [slope_def_field, norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
        div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 htt))]
      simpa [Real.dist_eq] using hh1.dist_le_mul tt rr
    simpa [Real.norm_eq_abs] using le_of_tendsto hslope hle
  · simp [deriv_zero_of_not_differentiableAt hd]

private lemma abs_inner_div_norm_le (uu xx : E3) : |⟪uu, xx⟫ / ‖xx‖| ≤ ‖uu‖ := by
  by_cases hx : xx = 0
  · simp [hx]
  · rw [abs_div, abs_of_pos (norm_pos_iff.2 hx), div_le_iff₀ (norm_pos_iff.2 hx)]
    exact abs_real_inner_le_norm uu xx

private lemma exists_continuous_zero_near_zero_integral_sub_le {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ0 : μ {0} = 0) {ff : ℝ → ℝ} (hff : Integrable ff μ)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ gg : ℝ → ℝ, Continuous gg ∧ HasCompactSupport gg ∧ (∀ᶠ rr in 𝓝 (0 : ℝ), gg rr = 0) ∧
      ∫ rr, |ff rr - gg rr| ∂μ ≤ eps := by
  obtain ⟨g0, hg0⟩ := hff.exists_hasCompactSupport_integral_sub_le (half_pos heps)
  have hg0_cs : HasCompactSupport g0 := by tauto
  have hg0_cont : Continuous g0 := by tauto
  have hg0_int : ∫ rr, ‖ff rr - g0 rr‖ ∂μ ≤ eps / 2 := by tauto
  let chi : ℕ → ℝ → ℝ := fun nn rr =>
    min 1 (max 0 ((|rr| - (1 / ((nn : ℝ) + 1))) / (1 / ((nn : ℝ) + 1))))
  let gn : ℕ → ℝ → ℝ := fun nn rr => chi nn rr * g0 rr
  have hchi_cont : ∀ nn, Continuous (chi nn) := fun nn =>
    continuous_const.min
      (continuous_const.max ((continuous_abs.sub continuous_const).div_const _))
  have hchi_nn : ∀ nn rr, 0 ≤ chi nn rr := fun nn rr => le_min zero_le_one (le_max_left _ _)
  have hchi_le : ∀ nn rr, chi nn rr ≤ 1 := fun nn rr => min_le_left _ _
  have hgn_cont : ∀ nn, Continuous (gn nn) := fun nn => (hchi_cont nn).mul hg0_cont
  have hgn_cs : ∀ nn, HasCompactSupport (gn nn) := fun nn =>
    HasCompactSupport.of_support_subset_isCompact hg0_cs fun rr hrr =>
      subset_tsupport g0 fun hg => hrr (by simp [gn, hg])
  have hgn_zero : ∀ nn, ∀ᶠ rr in 𝓝 (0 : ℝ), gn nn rr = 0 := by
    intro nn
    have hδ : (0 : ℝ) < 1 / ((nn : ℝ) + 1) := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with rr hrr
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hrr
    have hle0 : (|rr| - 1 / ((nn : ℝ) + 1)) / (1 / ((nn : ℝ) + 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    have hc0 : chi nn rr = 0 := by
      dsimp only [chi]
      rw [max_eq_left hle0, min_eq_right zero_le_one]
    simp [gn, hc0]
  have hne0 : ∀ᵐ rr ∂μ, rr ≠ 0 := ae_iff.2 (by simpa using hμ0)
  have hlim : ∀ᵐ rr ∂μ, Tendsto (fun nn => |g0 rr - gn nn rr|) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hne0] with rr hrr
    have habs : 0 < |rr| := abs_pos.2 hrr
    obtain ⟨NN, hNN⟩ := exists_nat_gt (2 / |rr|)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨NN, fun nn hnn => ?_⟩)
    have hnn' : (NN : ℝ) ≤ nn := Nat.cast_le.2 hnn
    have hden : (0 : ℝ) < (nn : ℝ) + 1 := by positivity
    have hδ : (0 : ℝ) < 1 / ((nn : ℝ) + 1) := by positivity
    have h2 : 2 * (1 / ((nn : ℝ) + 1)) < |rr| := by
      have hlt : 2 < (NN : ℝ) * |rr| := (div_lt_iff₀ habs).1 hNN
      calc 2 * (1 / ((nn : ℝ) + 1)) = 2 / ((nn : ℝ) + 1) := by ring
        _ < |rr| := (div_lt_iff₀ hden).2 (by nlinarith)
    have hge1 : 1 ≤ (|rr| - 1 / ((nn : ℝ) + 1)) / (1 / ((nn : ℝ) + 1)) := by
      rw [le_div_iff₀ hδ]; linarith
    have hc1 : chi nn rr = 1 := by
      dsimp only [chi]
      rw [max_eq_right (le_trans zero_le_one hge1), min_eq_left hge1]
    simp [gn, hc1]
  have hbound : ∀ nn, ∀ᵐ rr ∂μ, ‖|g0 rr - gn nn rr|‖ ≤ ‖g0 rr‖ := fun nn =>
    Eventually.of_forall fun rr => by
      have heq : g0 rr - gn nn rr = (1 - chi nn rr) * g0 rr := by dsimp [gn]; ring
      rw [heq, Real.norm_of_nonneg (abs_nonneg _), abs_mul,
        abs_of_nonneg (sub_nonneg.2 (hchi_le nn rr)), Real.norm_eq_abs]
      calc (1 - chi nn rr) * |g0 rr| ≤ 1 * |g0 rr| :=
            mul_le_mul_of_nonneg_right (by linarith [hchi_nn nn rr]) (abs_nonneg _)
        _ = |g0 rr| := one_mul _
  have hg0_int' : Integrable (fun rr => ‖g0 rr‖) μ :=
    (hg0_cont.integrable_of_hasCompactSupport hg0_cs).norm
  have htend : Tendsto (fun nn => ∫ rr, |g0 rr - gn nn rr| ∂μ) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_integral_of_dominated_convergence (fun rr => ‖g0 rr‖)
      (fun nn => (hg0_cont.sub (hgn_cont nn)).abs.aestronglyMeasurable)
      hg0_int' hbound hlim
    simpa using h
  obtain ⟨nn, hnn⟩ := ((tendsto_order.1 htend).2 (eps / 2) (half_pos heps)).exists
  refine ⟨gn nn, hgn_cont nn, hgn_cs nn, hgn_zero nn, ?_⟩
  have hg0_int_mu : Integrable g0 μ := hg0_cont.integrable_of_hasCompactSupport hg0_cs
  have hgn_int_mu : Integrable (gn nn) μ := (hgn_cont nn).integrable_of_hasCompactSupport (hgn_cs nn)
  have h1_int : Integrable (fun rr => |ff rr - gn nn rr|) μ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hff.sub hgn_int_mu).norm
  have h2_int : Integrable (fun rr => |ff rr - g0 rr|) μ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hff.sub hg0_int_mu).norm
  have h3_int : Integrable (fun rr => |g0 rr - gn nn rr|) μ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hg0_int_mu.sub hgn_int_mu).norm
  calc ∫ rr, |ff rr - gn nn rr| ∂μ
      ≤ ∫ rr, (|ff rr - g0 rr| + |g0 rr - gn nn rr|) ∂μ :=
        integral_mono h1_int (h2_int.fun_add h3_int) fun rr => abs_sub_le _ _ _
    _ = (∫ rr, |ff rr - g0 rr| ∂μ) + ∫ rr, |g0 rr - gn nn rr| ∂μ := integral_add h2_int h3_int
    _ ≤ eps / 2 + eps / 2 := by
        have hfg : ∫ rr, |ff rr - g0 rr| ∂μ ≤ eps / 2 := by
          simpa [Real.norm_eq_abs] using hg0_int
        linarith
    _ = eps := add_halves eps

/-- A field that is weakly divergence free with vanishing normal component on a bounded set
stays orthogonal to the gradients of `h(|x|) W` for Lipschitz `h`. -/
theorem integral_radial_weight {Om : Set E3} (hO : MeasurableSet Om) (hb : Bornology.IsBounded Om)
    {UU : E3 → E3} (hU : IntegrableOn UU Om)
    (hdiv : ∀ ph : E3 → ℝ, ContDiff ℝ 1 ph → ∫ xx in Om, ⟪UU xx, ∇ ph xx⟫ = 0)
    {WW : E3 → ℝ} (hW : ContDiff ℝ 1 WW) {hh : ℝ → ℝ} {KK : ℝ≥0} (hh1 : LipschitzWith KK hh) :
    ∫ xx in Om, (hh ‖xx‖ * ⟪UU xx, ∇ WW xx⟫ + deriv hh ‖xx‖ * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx) = 0 := by
  obtain ⟨R0, hR0⟩ := hb.subset_closedBall (0 : E3)
  set RR : ℝ := max R0 0 + 1
  have hRR_pos : 0 < RR := by dsimp [RR]; positivity
  have hOm_ball : Om ⊆ Metric.ball (0 : E3) RR := fun xx hxx => by
    have h1 := hR0 hxx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    rw [Metric.mem_ball, dist_zero_right]
    have : R0 ≤ max R0 0 := le_max_left _ _
    dsimp [RR]
    linarith
  have hOm_cball : Om ⊆ Metric.closedBall (0 : E3) RR :=
    hOm_ball.trans Metric.ball_subset_closedBall
  obtain ⟨M_W0, hMW0⟩ :=
    (isCompact_closedBall (0 : E3) RR).exists_bound_of_continuousOn hW.continuous.continuousOn
  obtain ⟨M_gW0, hMgW0⟩ :=
    (isCompact_closedBall (0 : E3) RR).exists_bound_of_continuousOn
      (continuous_gradient hW).continuousOn
  obtain ⟨M_h0, hMh0⟩ :=
    (isCompact_closedBall (0 : E3) RR).exists_bound_of_continuousOn
      (hh1.continuous.comp continuous_norm).continuousOn
  set M_W : ℝ := max M_W0 0
  set M_gW : ℝ := max M_gW0 0
  set M_h : ℝ := max M_h0 0
  have hMW_nn : 0 ≤ M_W := le_max_right _ _
  have hMgW_nn : 0 ≤ M_gW := le_max_right _ _
  have hMh_nn : 0 ≤ M_h := le_max_right _ _
  have hMW : ∀ xx ∈ Om, |WW xx| ≤ M_W := fun xx hxx => by
    refine le_trans ?_ (le_max_left _ _)
    simpa [Real.norm_eq_abs] using hMW0 xx (hOm_cball hxx)
  have hMgW : ∀ xx ∈ Om, ‖∇ WW xx‖ ≤ M_gW := fun xx hxx =>
    (hMgW0 xx (hOm_cball hxx)).trans (le_max_left _ _)
  have hMh : ∀ xx ∈ Om, |hh ‖xx‖| ≤ M_h := fun xx hxx => by
    refine le_trans ?_ (le_max_left _ _)
    simpa [Real.norm_eq_abs] using hMh0 xx (hOm_cball hxx)
  have hK : ∀ rr : ℝ, |deriv hh rr| ≤ (KK : ℝ) := abs_deriv_le_of_lipschitz hh1
  have h_ftc : ∀ rr : ℝ, 0 ≤ rr → hh rr = hh 0 + ∫ tt in (0 : ℝ)..rr, deriv hh tt := by
    intro rr hrr
    have hac : AbsolutelyContinuousOnInterval hh 0 rr :=
      (hh1.lipschitzOnWith (s := _)).absolutelyContinuousOnInterval
    have hsub := hac.integral_deriv_eq_sub
    linarith
  have h_aem_inner_gW : AEStronglyMeasurable (fun xx => ⟪UU xx, ∇ WW xx⟫) (volume.restrict Om) :=
    continuous_inner.comp_aestronglyMeasurable
      (hU.aestronglyMeasurable.prodMk (continuous_gradient hW).aestronglyMeasurable)
  have h_aem_rad : AEStronglyMeasurable (fun xx => ⟪UU xx, xx⟫ / ‖xx‖) (volume.restrict Om) := by
    have h1 : AEStronglyMeasurable (fun xx => ⟪UU xx, xx⟫) (volume.restrict Om) :=
      continuous_inner.comp_aestronglyMeasurable
        (hU.aestronglyMeasurable.prodMk continuous_id.aestronglyMeasurable)
    have h2 : AEStronglyMeasurable (fun xx : E3 => (‖xx‖)⁻¹) (volume.restrict Om) :=
      continuous_norm.measurable.inv.aestronglyMeasurable
    simpa [div_eq_mul_inv] using continuous_mul.comp_aestronglyMeasurable (h1.prodMk h2)
  have h_int_target : IntegrableOn
      (fun xx => hh ‖xx‖ * ⟪UU xx, ∇ WW xx⟫ + deriv hh ‖xx‖ * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx) Om := by
    have hi1 : IntegrableOn (fun xx => hh ‖xx‖ * ⟪UU xx, ∇ WW xx⟫) Om := by
      refine (hU.norm.const_mul (M_h * M_gW)).mono'
        (continuous_mul.comp_aestronglyMeasurable
          ((hh1.continuous.comp continuous_norm).aestronglyMeasurable.prodMk h_aem_inner_gW)) ?_
      filter_upwards [ae_restrict_mem hO] with xx hxx
      rw [Real.norm_eq_abs, abs_mul]
      calc |hh ‖xx‖| * |⟪UU xx, ∇ WW xx⟫|
          ≤ M_h * (‖UU xx‖ * ‖∇ WW xx‖) :=
            mul_le_mul (hMh xx hxx) (abs_real_inner_le_norm _ _) (abs_nonneg _) hMh_nn
        _ ≤ M_h * (‖UU xx‖ * M_gW) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hMgW xx hxx) (norm_nonneg _)) hMh_nn
        _ = M_h * M_gW * ‖UU xx‖ := by ring
    have hdh_meas : Measurable (deriv hh) := measurable_deriv hh
    have hi2 : IntegrableOn (fun xx => deriv hh ‖xx‖ * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx) Om := by
      have hm1 : AEStronglyMeasurable (fun xx => deriv hh ‖xx‖ * (⟪UU xx, xx⟫ / ‖xx‖))
          (volume.restrict Om) :=
        continuous_mul.comp_aestronglyMeasurable
          ((hdh_meas.comp continuous_norm.measurable).aestronglyMeasurable.prodMk h_aem_rad)
      refine (hU.norm.const_mul ((KK : ℝ) * M_W)).mono'
        (continuous_mul.comp_aestronglyMeasurable (hm1.prodMk hW.continuous.aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem hO] with xx hxx
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |deriv hh ‖xx‖| * |⟪UU xx, xx⟫ / ‖xx‖| * |WW xx|
          ≤ (KK : ℝ) * ‖UU xx‖ * M_W :=
            mul_le_mul
              (mul_le_mul (hK ‖xx‖) (abs_inner_div_norm_le _ _) (abs_nonneg _) KK.coe_nonneg)
              (hMW xx hxx) (abs_nonneg _) (mul_nonneg KK.coe_nonneg (norm_nonneg _))
        _ = (KK : ℝ) * M_W * ‖UU xx‖ := by ring
    exact hi1.fun_add hi2
  set UU' : E3 → E3 := hU.aestronglyMeasurable.mk UU
  have hUU'_meas : Measurable UU' := hU.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hUU'_ae : UU =ᵐ[volume.restrict Om] UU' := hU.aestronglyMeasurable.ae_eq_mk
  have hUU'_int : IntegrableOn UU' Om := hU.congr_fun_ae hUU'_ae
  let wt : E3 → ℝ := fun xx => M_W * ‖UU' xx‖
  have hwt_meas : Measurable wt := measurable_const.mul hUU'_meas.norm
  have hwt_nn : ∀ xx, 0 ≤ wt xx := fun xx => mul_nonneg hMW_nn (norm_nonneg _)
  have hwt_int : IntegrableOn wt Om := hUU'_int.norm.const_mul M_W
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 RR)
  let μ_wt : Measure E3 := (volume.restrict Om).withDensity (fun xx => ENNReal.ofReal (wt xx))
  let μ₂ : Measure ℝ := μ_wt.map (norm : E3 → ℝ)
  let μ : Measure ℝ := μ₁ + μ₂
  haveI : IsFiniteMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Icc]⟩
  haveI : IsFiniteMeasure μ_wt := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hwt_int (Eventually.of_forall hwt_nn)]
    exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure μ₂ := ⟨by
    rw [Measure.map_apply continuous_norm.measurable MeasurableSet.univ]
    exact measure_lt_top _ _⟩
  haveI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μ₁ + μ₂))
  have hμ0 : μ {0} = 0 := by
    rw [Measure.add_apply]
    have h1 : μ₁ {0} = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
    have h2 : μ₂ {0} = 0 := by
      rw [Measure.map_apply continuous_norm.measurable (measurableSet_singleton 0)]
      have hpre : (norm : E3 → ℝ) ⁻¹' ({0} : Set ℝ) = {0} := by ext xx; simp
      rw [hpre, withDensity_apply _ (measurableSet_singleton 0)]
      have hzero : (volume.restrict Om).restrict ({0} : Set E3) = 0 := by
        rw [Measure.restrict_eq_zero]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
      rw [hzero]; simp
    simp [h1, h2]
  have hdh_meas : Measurable (deriv hh) := measurable_deriv hh
  have hdh_int : Integrable (deriv hh) μ :=
    (integrable_const (KK : ℝ)).mono' hdh_meas.aestronglyMeasurable
      (Eventually.of_forall fun rr => by simpa [Real.norm_eq_abs] using hK rr)
  set I : ℝ := ∫ xx in Om,
    (hh ‖xx‖ * ⟪UU xx, ∇ WW xx⟫ + deriv hh ‖xx‖ * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx)
  have hbound : ∀ eps : ℝ, 0 < eps →
      |I| ≤ eps * (M_gW * (∫ xx in Om, ‖UU xx‖) + 1) := by
    intro eps heps
    obtain ⟨gg, hgc, hgcs, hg0, hgeps⟩ :=
      exists_continuous_zero_near_zero_integral_sub_le hμ0 hdh_int heps
    let hn : ℝ → ℝ := fun rr => hh 0 + ∫ tt in (0 : ℝ)..rr, gg tt
    have hderiv_hn : ∀ rr, HasDerivAt hn (gg rr) rr := fun rr => by
      have h1 : HasDerivAt (fun uu => ∫ tt in (0 : ℝ)..uu, gg tt) (gg rr) rr :=
        intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 rr)
          (hgc.stronglyMeasurableAtFilter volume (𝓝 rr)) hgc.continuousAt
      exact h1.const_add (hh 0)
    have hderiv_eq : deriv hn = gg := funext fun rr => (hderiv_hn rr).deriv
    have hhn_cd : ContDiff ℝ 1 hn :=
      contDiff_one_iff_deriv.2 ⟨fun rr => (hderiv_hn rr).differentiableAt, by rwa [hderiv_eq]⟩
    have hhn0 : ∀ᶠ rr in 𝓝 (0 : ℝ), hn rr = hn 0 := by
      obtain ⟨dd, hdd, hdd0⟩ := Metric.eventually_nhds_iff.1 hg0
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hdd] with rr hrr
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hrr
      have hzero : ∫ tt in (0 : ℝ)..rr, gg tt = 0 := by
        calc ∫ tt in (0 : ℝ)..rr, gg tt
            = ∫ tt in (0 : ℝ)..rr, (0 : ℝ) := by
              refine intervalIntegral.integral_congr fun tt htt => ?_
              have habs : |tt| ≤ |rr| := by
                rcases le_total 0 rr with hr | hr
                · rw [uIcc_of_le hr] at htt
                  rw [abs_of_nonneg htt.1, abs_of_nonneg hr]
                  exact htt.2
                · rw [uIcc_of_ge hr] at htt
                  rw [abs_of_nonpos htt.2, abs_of_nonpos hr]
                  linarith [htt.1]
              exact hdd0 (by simpa [Real.dist_eq] using lt_of_le_of_lt habs hrr)
          _ = 0 := intervalIntegral.integral_zero
      simp [hn, hzero]
    obtain ⟨hph_cd, hph_grad⟩ := contDiff_and_grad_radial_mul hhn_cd hhn0 hW
    have hdiv_hn : ∫ xx in Om,
        (hn ‖xx‖ * ⟪UU xx, ∇ WW xx⟫ + gg ‖xx‖ * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx) = 0 := by
      have h0 := hdiv (fun xx => hn ‖xx‖ * WW xx) hph_cd
      rw [← h0]
      refine setIntegral_congr_fun hO fun xx _ => ?_
      rw [hph_grad xx, hderiv_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring
    obtain ⟨M_hn0, hMhn0⟩ :=
      (isCompact_closedBall (0 : E3) RR).exists_bound_of_continuousOn
        (hhn_cd.continuous.comp continuous_norm).continuousOn
    obtain ⟨M_g0, hMg0⟩ :=
      IsCompact.exists_bound_of_continuousOn hgcs hgc.continuousOn
    set M_hn : ℝ := max M_hn0 0
    set M_g : ℝ := max M_g0 0
    have hMg_nn : 0 ≤ M_g := le_max_right _ _
    have hMhn_nn : 0 ≤ M_hn := le_max_right _ _
    have hMg : ∀ rr, |gg rr| ≤ M_g := fun rr => by
      by_cases hmem : rr ∈ tsupport gg
      · refine le_trans ?_ (le_max_left _ _)
        simpa [Real.norm_eq_abs] using hMg0 rr hmem
      · rw [image_eq_zero_of_notMem_tsupport hmem, abs_zero]
        exact hMg_nn
    have hMhn : ∀ xx ∈ Om, |hn ‖xx‖| ≤ M_hn := fun xx hxx => by
      refine le_trans ?_ (le_max_left _ _)
      simpa [Real.norm_eq_abs] using hMhn0 xx (hOm_cball hxx)
    have h_int_approx : IntegrableOn
        (fun xx => hn ‖xx‖ * ⟪UU xx, ∇ WW xx⟫ + gg ‖xx‖ * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx) Om := by
      have hi1 : IntegrableOn (fun xx => hn ‖xx‖ * ⟪UU xx, ∇ WW xx⟫) Om := by
        refine (hU.norm.const_mul (M_hn * M_gW)).mono'
          (continuous_mul.comp_aestronglyMeasurable
            ((hhn_cd.continuous.comp continuous_norm).aestronglyMeasurable.prodMk h_aem_inner_gW)) ?_
        filter_upwards [ae_restrict_mem hO] with xx hxx
        rw [Real.norm_eq_abs, abs_mul]
        calc |hn ‖xx‖| * |⟪UU xx, ∇ WW xx⟫|
            ≤ M_hn * (‖UU xx‖ * ‖∇ WW xx‖) :=
              mul_le_mul (hMhn xx hxx) (abs_real_inner_le_norm _ _) (abs_nonneg _) hMhn_nn
          _ ≤ M_hn * (‖UU xx‖ * M_gW) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hMgW xx hxx) (norm_nonneg _)) hMhn_nn
          _ = M_hn * M_gW * ‖UU xx‖ := by ring
      have hi2 : IntegrableOn (fun xx => gg ‖xx‖ * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx) Om := by
        have hm1 : AEStronglyMeasurable (fun xx => gg ‖xx‖ * (⟪UU xx, xx⟫ / ‖xx‖))
            (volume.restrict Om) :=
          continuous_mul.comp_aestronglyMeasurable
            ((hgc.comp continuous_norm).aestronglyMeasurable.prodMk h_aem_rad)
        refine (hU.norm.const_mul (M_g * M_W)).mono'
          (continuous_mul.comp_aestronglyMeasurable (hm1.prodMk hW.continuous.aestronglyMeasurable)) ?_
        filter_upwards [ae_restrict_mem hO] with xx hxx
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |gg ‖xx‖| * |⟪UU xx, xx⟫ / ‖xx‖| * |WW xx|
            ≤ M_g * ‖UU xx‖ * M_W :=
              mul_le_mul
                (mul_le_mul (hMg ‖xx‖) (abs_inner_div_norm_le _ _) (abs_nonneg _) hMg_nn)
                (hMW xx hxx) (abs_nonneg _) (mul_nonneg hMg_nn (norm_nonneg _))
          _ = M_g * M_W * ‖UU xx‖ := by ring
      exact hi1.fun_add hi2
    have hdiff_meas : Measurable (fun rr => |deriv hh rr - gg rr|) :=
      continuous_abs.measurable.comp (hdh_meas.sub hgc.measurable)
    have hdiff_bdd : ∀ rr, |deriv hh rr - gg rr| ≤ (KK : ℝ) + M_g := fun rr =>
      (abs_sub _ _).trans (add_le_add (hK rr) (hMg rr))
    have hdiff_int1 : Integrable (fun rr => |deriv hh rr - gg rr|) μ₁ :=
      (integrable_const ((KK : ℝ) + M_g)).mono' hdiff_meas.aestronglyMeasurable
        (Eventually.of_forall fun rr => by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact hdiff_bdd rr)
    have hdiff_int2 : Integrable (fun rr => |deriv hh rr - gg rr|) μ₂ :=
      (integrable_const ((KK : ℝ) + M_g)).mono' hdiff_meas.aestronglyMeasurable
        (Eventually.of_forall fun rr => by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact hdiff_bdd rr)
    have hμ_split : ∫ rr, |deriv hh rr - gg rr| ∂μ =
        (∫ rr, |deriv hh rr - gg rr| ∂μ₁) + ∫ rr, |deriv hh rr - gg rr| ∂μ₂ :=
      integral_add_measure hdiff_int1 hdiff_int2
    have hμ1_le : ∫ rr in Icc 0 RR, |deriv hh rr - gg rr| ≤ eps := by
      have hnn2 : 0 ≤ ∫ rr, |deriv hh rr - gg rr| ∂μ₂ := integral_nonneg fun _ => abs_nonneg _
      change ∫ rr, |deriv hh rr - gg rr| ∂μ₁ ≤ eps
      linarith
    have hμ2_eq : ∫ xx in Om, |deriv hh ‖xx‖ - gg ‖xx‖| * wt xx =
        ∫ rr, |deriv hh rr - gg rr| ∂μ₂ := by
      symm
      dsimp only [μ₂, μ_wt]
      have hwt_ofReal : Measurable (fun xx => ENNReal.ofReal (wt xx)) :=
        ENNReal.measurable_ofReal.comp hwt_meas
      rw [integral_map continuous_norm.aemeasurable hdiff_meas.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hwt_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext xx
      rw [ENNReal.toReal_ofReal (hwt_nn xx), smul_eq_mul, mul_comm]
    have hμ2_le : ∫ xx in Om, |deriv hh ‖xx‖ - gg ‖xx‖| * wt xx ≤ eps := by
      have hnn1 : 0 ≤ ∫ rr, |deriv hh rr - gg rr| ∂μ₁ := integral_nonneg fun _ => abs_nonneg _
      rw [hμ2_eq]
      linarith
    have hsup : ∀ xx ∈ Om, |hh ‖xx‖ - hn ‖xx‖| ≤ eps := by
      intro xx hxx
      have hlt : ‖xx‖ < RR := by
        have := hOm_ball hxx
        rwa [Metric.mem_ball, dist_zero_right] at this
      have hdh_ii : IntervalIntegrable (deriv hh) volume 0 ‖xx‖ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (norm_nonneg xx)]
        have hsub : Ioc 0 ‖xx‖ ⊆ Icc 0 RR := fun tt htt => ⟨htt.1.le, htt.2.trans hlt.le⟩
        have hKK_int : IntegrableOn (fun _ : ℝ => (KK : ℝ)) (Icc 0 RR) :=
          integrable_const (μ := μ₁) (KK : ℝ)
        have hdh_Icc : IntegrableOn (deriv hh) (Icc 0 RR) :=
          hKK_int.mono' hdh_meas.aestronglyMeasurable
            (Eventually.of_forall fun rr => by simpa [Real.norm_eq_abs] using hK rr)
        exact hdh_Icc.mono_set hsub
      have hsub_eq : hh ‖xx‖ - hn ‖xx‖ = ∫ tt in (0 : ℝ)..‖xx‖, (deriv hh tt - gg tt) := by
        rw [h_ftc ‖xx‖ (norm_nonneg xx), intervalIntegral.integral_sub hdh_ii (hgc.intervalIntegrable 0 ‖xx‖)]
        dsimp [hn]; ring
      rw [hsub_eq]
      calc |∫ tt in (0 : ℝ)..‖xx‖, (deriv hh tt - gg tt)|
          ≤ ∫ tt in (0 : ℝ)..‖xx‖, |deriv hh tt - gg tt| :=
            intervalIntegral.abs_integral_le_integral_abs (norm_nonneg xx)
        _ = ∫ tt in Ioc 0 ‖xx‖, |deriv hh tt - gg tt| :=
            intervalIntegral.integral_of_le (norm_nonneg xx)
        _ ≤ ∫ tt in Icc 0 RR, |deriv hh tt - gg tt| :=
            setIntegral_mono_set hdiff_int1
              (Eventually.of_forall fun _ => abs_nonneg _)
              (Eventually.of_forall fun tt (htt : tt ∈ Ioc 0 ‖xx‖) =>
                (⟨htt.1.le, htt.2.trans hlt.le⟩ : tt ∈ Icc 0 RR))
        _ ≤ eps := hμ1_le
    have hI_sub : I = ∫ xx in Om,
        ((hh ‖xx‖ - hn ‖xx‖) * ⟪UU xx, ∇ WW xx⟫ +
          (deriv hh ‖xx‖ - gg ‖xx‖) * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx) := by
      calc I = I - 0 := by ring
        _ = (∫ xx in Om, (hh ‖xx‖ * ⟪UU xx, ∇ WW xx⟫ + deriv hh ‖xx‖ * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx)) -
              ∫ xx in Om, (hn ‖xx‖ * ⟪UU xx, ∇ WW xx⟫ + gg ‖xx‖ * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx) := by
            rw [hdiv_hn]
        _ = ∫ xx in Om, ((hh ‖xx‖ * ⟪UU xx, ∇ WW xx⟫ + deriv hh ‖xx‖ * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx) -
              (hn ‖xx‖ * ⟪UU xx, ∇ WW xx⟫ + gg ‖xx‖ * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx)) :=
            (integral_sub h_int_target h_int_approx).symm
        _ = ∫ xx in Om, ((hh ‖xx‖ - hn ‖xx‖) * ⟪UU xx, ∇ WW xx⟫ +
              (deriv hh ‖xx‖ - gg ‖xx‖) * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx) := by
            refine setIntegral_congr_fun hO fun xx _ => ?_
            ring
    have h_int_rhs1 : IntegrableOn (fun xx => eps * (M_gW * ‖UU xx‖)) Om :=
      (hU.norm.const_mul M_gW).const_mul eps
    have h_int_rhs2 : IntegrableOn (fun xx => |deriv hh ‖xx‖ - gg ‖xx‖| * wt xx) Om := by
      refine (hwt_int.const_mul ((KK : ℝ) + M_g)).mono'
        ((hdiff_meas.comp continuous_norm.measurable).mul hwt_meas).aestronglyMeasurable
        (Eventually.of_forall fun xx => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (hwt_nn xx)]
      exact mul_le_mul_of_nonneg_right (hdiff_bdd ‖xx‖) (hwt_nn xx)
    have h_int_diff_norm : IntegrableOn
        (fun xx => ‖(hh ‖xx‖ - hn ‖xx‖) * ⟪UU xx, ∇ WW xx⟫ +
          (deriv hh ‖xx‖ - gg ‖xx‖) * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx‖) Om := by
      have h_eq : (fun xx => ‖(hh ‖xx‖ - hn ‖xx‖) * ⟪UU xx, ∇ WW xx⟫ +
            (deriv hh ‖xx‖ - gg ‖xx‖) * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx‖) =
          fun xx => ‖(hh ‖xx‖ * ⟪UU xx, ∇ WW xx⟫ + deriv hh ‖xx‖ * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx) -
            (hn ‖xx‖ * ⟪UU xx, ∇ WW xx⟫ + gg ‖xx‖ * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx)‖ := by
        funext xx; congr 1; ring
      rw [h_eq]
      exact (h_int_target.sub h_int_approx).norm
    calc |I| = ‖I‖ := (Real.norm_eq_abs I).symm
      _ ≤ ∫ xx in Om, ‖(hh ‖xx‖ - hn ‖xx‖) * ⟪UU xx, ∇ WW xx⟫ +
            (deriv hh ‖xx‖ - gg ‖xx‖) * (⟪UU xx, xx⟫ / ‖xx‖) * WW xx‖ := by
          rw [hI_sub]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ xx in Om, (eps * (M_gW * ‖UU xx‖) + |deriv hh ‖xx‖ - gg ‖xx‖| * wt xx) := by
          refine integral_mono_ae h_int_diff_norm (h_int_rhs1.fun_add h_int_rhs2) ?_
          filter_upwards [ae_restrict_mem hO, hUU'_ae] with xx hxx hux
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [Real.norm_eq_abs, abs_mul]
            calc |hh ‖xx‖ - hn ‖xx‖| * |⟪UU xx, ∇ WW xx⟫|
                ≤ eps * (‖UU xx‖ * ‖∇ WW xx‖) :=
                  mul_le_mul (hsup xx hxx) (abs_real_inner_le_norm _ _) (abs_nonneg _) heps.le
              _ ≤ eps * (‖UU xx‖ * M_gW) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (hMgW xx hxx) (norm_nonneg _)) heps.le
              _ = eps * (M_gW * ‖UU xx‖) := by ring
          · rw [Real.norm_eq_abs, abs_mul, abs_mul]
            calc |deriv hh ‖xx‖ - gg ‖xx‖| * |⟪UU xx, xx⟫ / ‖xx‖| * |WW xx|
                ≤ |deriv hh ‖xx‖ - gg ‖xx‖| * ‖UU xx‖ * M_W :=
                  mul_le_mul
                    (mul_le_mul_of_nonneg_left (abs_inner_div_norm_le _ _) (abs_nonneg _))
                    (hMW xx hxx) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
              _ = |deriv hh ‖xx‖ - gg ‖xx‖| * wt xx := by
                  simp only [wt, hux]; ring
      _ = (∫ xx in Om, eps * (M_gW * ‖UU xx‖)) +
            ∫ xx in Om, |deriv hh ‖xx‖ - gg ‖xx‖| * wt xx :=
          integral_add h_int_rhs1 h_int_rhs2
      _ ≤ eps * (M_gW * (∫ xx in Om, ‖UU xx‖)) + eps := by
          rw [integral_const_mul, integral_const_mul]
          linarith
      _ = eps * (M_gW * (∫ xx in Om, ‖UU xx‖) + 1) := by ring
  by_contra hI
  have hpos : 0 < |I| := abs_pos.2 hI
  set C : ℝ := M_gW * (∫ xx in Om, ‖UU xx‖) + 1
  have hC : 0 < C := by
    have hnn : 0 ≤ ∫ xx in Om, ‖UU xx‖ := integral_nonneg fun _ => norm_nonneg _
    dsimp [C]
    nlinarith
  have hle : |I| ≤ |I| / (2 * C) * C := hbound (|I| / (2 * C)) (by positivity)
  have hhalf : |I| / (2 * C) * C = |I| / 2 := by
    calc |I| / (2 * C) * C = |I| / 2 * (C / C) := by ring
      _ = |I| / 2 := by rw [div_self hC.ne', mul_one]
  linarith

end DynamoLaws
