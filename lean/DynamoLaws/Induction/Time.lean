-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Defs
public import DynamoLaws.Basic

/-!
# Energy identities for paths in `L²(Ω)` and long-time averages
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ENNReal

private lemma ae_hasDerivAt_intervalIntegral_of_vitali {v : VitaliFamily (volume : Measure ℝ)}
    {f : ℝ → ℝ} (hf : Integrable f volume)
    (hr : ∀ x, Tendsto (fun y => Icc x y) (𝓝[>] x) (v.filterAt x))
    (hl : ∀ x, Tendsto (fun y => Icc y x) (𝓝[<] x) (v.filterAt x)) :
    ∀ᵐ x ∂volume, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, f s) (f x) x := by
  refine (v.ae_tendsto_average hf.locallyIntegrable).mono fun x hx => ?_
  rw [hasDerivAt_iff_tendsto_slope]
  have hright : Tendsto (slope (fun t => ∫ s in (0 : ℝ)..t, f s) x) (𝓝[>] x) (𝓝 (f x)) := by
    have h1 := hx.comp (hr x)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    have hsub : ∫ s in x..y, f s = (∫ s in (0 : ℝ)..y, f s) - ∫ s in (0 : ℝ)..x, f s :=
      (intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable).symm
    simp only [Function.comp_apply, setAverage_eq, measureReal_def, smul_eq_mul, slope_def_field,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hy.le)]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.le, hsub, inv_mul_eq_div]
  have hleft : Tendsto (slope (fun t => ∫ s in (0 : ℝ)..t, f s) x) (𝓝[<] x) (𝓝 (f x)) := by
    have h1 := hx.comp (hl x)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    have hsub : ∫ s in y..x, f s = (∫ s in (0 : ℝ)..x, f s) - ∫ s in (0 : ℝ)..y, f s :=
      (intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable).symm
    simp only [Function.comp_apply, setAverage_eq, measureReal_def, smul_eq_mul, slope_def_field,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hy.le)]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.le, hsub]
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hy.ne
    have hne' : x - y ≠ 0 := sub_ne_zero.mpr hy.ne'
    rw [inv_mul_eq_div, div_eq_div_iff hne' hne]
    ring
  have hunion : 𝓝[≠] x = 𝓝[<] x ⊔ 𝓝[>] x := by
    rw [← nhdsWithin_union, Iio_union_Ioi]
  rw [hunion]
  exact tendsto_sup.mpr ⟨hleft, hright⟩

private lemma ae_hasDerivAt_intervalIntegral_real {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∀ᵐ x ∂volume, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, f s) (f x) x :=
  ae_hasDerivAt_intervalIntegral_of_vitali hf
    Real.tendsto_Icc_vitaliFamily_right Real.tendsto_Icc_vitaliFamily_left

variable {Om : Set E3} {FF dF : ℝ → E3 → ℝ} {rho : E3 → ℝ}

private lemma memLp_mulRho (hr : Measurable rho) {CC : ℝ} (hb : ∀ xx, |rho xx| ≤ CC)
    (uu : Lp ℝ 2 ((volume : Measure E3).restrict Om)) :
    MemLp (fun xx => rho xx * uu xx) 2 ((volume : Measure E3).restrict Om) := by
  have hC : 0 ≤ CC := le_trans (abs_nonneg (rho 0)) (hb 0)
  refine ((Lp.memLp uu).const_mul CC).mono ?_ ?_
  · exact continuous_mul.comp_aestronglyMeasurable
      (hr.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable uu))
  · filter_upwards with xx
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hb xx) (abs_nonneg _)

private def mulRho (hr : Measurable rho) {CC : ℝ} (hb : ∀ xx, |rho xx| ≤ CC) :
    Lp ℝ 2 ((volume : Measure E3).restrict Om) →L[ℝ] Lp ℝ 2 ((volume : Measure E3).restrict Om) :=
  LinearMap.mkContinuous
    { toFun := fun uu => (memLp_mulRho hr hb uu).toLp (fun xx => rho xx * uu xx)
      map_add' := fun uu vv => by
        apply Lp.ext
        filter_upwards [(memLp_mulRho hr hb (uu + vv)).coeFn_toLp, Lp.coeFn_add uu vv,
          Lp.coeFn_add ((memLp_mulRho hr hb uu).toLp _) ((memLp_mulRho hr hb vv).toLp _),
          (memLp_mulRho hr hb uu).coeFn_toLp, (memLp_mulRho hr hb vv).coeFn_toLp] with
          xx h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, mul_add]
      map_smul' := fun cc uu => by
        apply Lp.ext
        filter_upwards [(memLp_mulRho hr hb (cc • uu)).coeFn_toLp, Lp.coeFn_smul cc uu,
          Lp.coeFn_smul cc ((memLp_mulRho hr hb uu).toLp _),
          (memLp_mulRho hr hb uu).coeFn_toLp] with xx h1 h2 h3 h4
        simp only [RingHom.id_apply, h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4]
        ring }
    CC
    (fun uu => by
      have hC : 0 ≤ CC := le_trans (abs_nonneg (rho 0)) (hb 0)
      let vv : Lp ℝ 2 ((volume : Measure E3).restrict Om) :=
        (memLp_mulRho hr hb uu).toLp (fun xx => rho xx * uu xx)
      change ‖vv‖ ≤ CC * ‖uu‖
      have hv_sq : ‖vv‖ ^ 2 = ∫ xx in Om, (rho xx * uu xx) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_mulRho hr hb uu).coeFn_toLp] with xx hxx
        dsimp only [vv]
        rw [hxx, RCLike.inner_apply, starRingEnd_apply, star_trivial]
        ring
      have hu_sq : ‖uu‖ ^ 2 = ∫ xx in Om, uu xx ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (ae_of_all _ fun xx => ?_)
        dsimp only
        rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
        ring
      have hsq : ‖vv‖ ^ 2 ≤ (CC * ‖uu‖) ^ 2 := by
        rw [hv_sq, mul_pow, hu_sq, ← integral_const_mul]
        refine integral_mono_ae (memLp_mulRho hr hb uu).integrable_sq
          ((Lp.memLp uu).integrable_sq.const_mul (CC ^ 2)) (ae_of_all _ fun xx => ?_)
        dsimp only
        rw [mul_pow]
        have hrho : rho xx ^ 2 ≤ CC ^ 2 := by
          rcases abs_le.mp (hb xx) with ⟨h1, h2⟩
          nlinarith
        exact mul_le_mul_of_nonneg_right hrho (sq_nonneg _)
      by_contra hlt
      push_neg at hlt
      nlinarith [norm_nonneg vv, mul_nonneg hC (norm_nonneg uu)])

private lemma mulRho_coeFn (hr : Measurable rho) {CC : ℝ} (hb : ∀ xx, |rho xx| ≤ CC)
    (uu : Lp ℝ 2 ((volume : Measure E3).restrict Om)) :
    (mulRho hr hb uu : E3 → ℝ) =ᵐ[(volume : Measure E3).restrict Om] fun xx => rho xx * uu xx :=
  (memLp_mulRho hr hb uu).coeFn_toLp

private lemma inner_mulRho (hr : Measurable rho) {CC : ℝ} (hb : ∀ xx, |rho xx| ≤ CC)
    (uu vv : Lp ℝ 2 ((volume : Measure E3).restrict Om)) :
    inner ℝ (mulRho hr hb uu) vv = ∫ xx in Om, rho xx * (uu xx * vv xx) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulRho_coeFn hr hb uu] with xx hxx
  rw [hxx, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

private lemma mulRho_symm (hr : Measurable rho) {CC : ℝ} (hb : ∀ xx, |rho xx| ≤ CC)
    (uu vv : Lp ℝ 2 ((volume : Measure E3).restrict Om)) :
    inner ℝ (mulRho hr hb uu) vv = inner ℝ uu (mulRho hr hb vv) := by
  rw [inner_mulRho hr hb, real_inner_comm, inner_mulRho hr hb]
  refine integral_congr_ae (ae_of_all _ fun xx => by ring)

/-- The weighted energy `½ ∫_Ω ρ F²` of an absolutely continuous path in `L²(Ω)` is absolutely
continuous with derivative `∫_Ω ρ F ∂ₜF`. -/
theorem weighted_energy_derivative (hF : HasTimeDerivative Om FF dF) (hr : Measurable rho)
    {CC : ℝ} (hb : ∀ xx, |rho xx| ≤ CC) :
    (∀ TT, 0 ≤ TT → IntervalIntegrable (fun tt => ∫ xx in Om, rho xx * (FF tt xx * dF tt xx)) volume 0 TT ∧
      (1 / 2) * (∫ xx in Om, rho xx * FF TT xx ^ 2) - (1 / 2) * (∫ xx in Om, rho xx * FF 0 xx ^ 2)
        = ∫ tt in (0 : ℝ)..TT, ∫ xx in Om, rho xx * (FF tt xx * dF tt xx)) ∧
    ∀ᵐ tt, 0 < tt → HasDerivAt (fun ta => (1 / 2) * ∫ xx in Om, rho xx * FF ta xx ^ 2)
      (∫ xx in Om, rho xx * (FF tt xx * dF tt xx)) tt := by
  rcases hF with ⟨YY, dY, hY, hdY, hI⟩
  let S := mulRho (Om := Om) hr hb
  let g : ℝ → ℝ := fun tt => ∫ xx in Om, rho xx * (FF tt xx * dF tt xx)
  let q : ℝ → ℝ := fun ta => (1 / 2) * ∫ xx in Om, rho xx * FF ta xx ^ 2
  have hY_sq : ∀ tt, 0 ≤ tt →
      ∫ xx in Om, rho xx * FF tt xx ^ 2 = inner ℝ (S (YY tt)) (YY tt) := by
    intro tt htt
    rw [inner_mulRho hr hb]
    refine integral_congr_ae ?_
    filter_upwards [hY tt htt] with xx hxx
    rw [hxx]; ring
  have hYdY : ∀ᵐ tt, 0 < tt → g tt = inner ℝ (S (YY tt)) (dY tt) := by
    filter_upwards [hdY] with tt htt hpos
    dsimp only [g]
    rw [inner_mulRho hr hb]
    refine integral_congr_ae ?_
    filter_upwards [hY tt hpos.le, htt hpos] with xx h1 h2
    rw [h1, h2]
  have hPartA : ∀ TT, 0 ≤ TT →
      IntervalIntegrable g volume 0 TT ∧ q TT - q 0 = ∫ tt in (0 : ℝ)..TT, g tt := by
    intro TT hTT
    let ν : Measure ℝ := volume.restrict (Ioc 0 TT)
    haveI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hdY_int : Integrable dY ν :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hTT).mp (hI TT hTT).1
    have hYY_cont : ContinuousOn YY (Icc 0 TT) := by
      have hdY_uIcc : IntegrableOn dY (uIcc 0 TT) volume := by
        rw [uIcc_of_le hTT]
        change Integrable dY (volume.restrict (Icc 0 TT))
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact hdY_int
      have hprim : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, dY t) (Icc 0 TT) := by
        have h := intervalIntegral.continuousOn_primitive_interval hdY_uIcc
        rwa [uIcc_of_le hTT] at h
      exact (continuousOn_const.add hprim).congr fun t ht => (hI t ht.1).2
    have hSY_meas : AEStronglyMeasurable (fun t => S (YY t)) ν :=
      (S.continuous.comp_continuousOn (hYY_cont.mono Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_Ioc
    have hinner_meas : AEStronglyMeasurable (fun t => inner ℝ (S (YY t)) (dY t)) ν :=
      continuous_inner.comp_aestronglyMeasurable (hSY_meas.prodMk hdY_int.aestronglyMeasurable)
    let M : ℝ := ‖S‖ * (‖YY 0‖ + ∫ s in Ioc 0 TT, ‖dY s‖)
    have hinner_int : Integrable (fun t => inner ℝ (S (YY t)) (dY t)) ν := by
      refine (hdY_int.norm.const_mul M).mono' hinner_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hYt : ‖YY t‖ ≤ ‖YY 0‖ + ∫ s in Ioc 0 TT, ‖dY s‖ := by
        rw [(hI t ht.1.le).2, intervalIntegral.integral_of_le ht.1.le]
        calc ‖YY 0 + ∫ s in Ioc 0 t, dY s‖
            ≤ ‖YY 0‖ + ‖∫ s in Ioc 0 t, dY s‖ := norm_add_le _ _
          _ ≤ ‖YY 0‖ + ∫ s in Ioc 0 t, ‖dY s‖ := by
              gcongr; exact norm_integral_le_integral_norm _
          _ ≤ ‖YY 0‖ + ∫ s in Ioc 0 TT, ‖dY s‖ := by
              linarith [setIntegral_mono_set hdY_int.norm (ae_of_all _ fun _ => norm_nonneg _)
                (Eventually.of_forall (Ioc_subset_Ioc_right ht.2))]
      calc ‖inner ℝ (S (YY t)) (dY t)‖
          ≤ ‖S (YY t)‖ * ‖dY t‖ := norm_inner_le_norm _ _
        _ ≤ (‖S‖ * ‖YY t‖) * ‖dY t‖ := by gcongr; exact S.le_opNorm _
        _ ≤ M * ‖dY t‖ := by dsimp only [M]; gcongr
    have hae_eq : (fun t => inner ℝ (S (YY t)) (dY t)) =ᵐ[ν] g := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hYdY] with t ht hmem
      exact (ht hmem.1).symm
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hTT).mpr (hinner_int.congr hae_eq), ?_⟩
    let J : ℝ → Lp ℝ 2 ((volume : Measure E3).restrict Om) := fun t => ∫ s in Ioc 0 t, dY s
    have hlhs : inner ℝ (S (YY TT)) (YY TT) - inner ℝ (S (YY 0)) (YY 0)
        = 2 * inner ℝ (S (YY 0)) (J TT) + inner ℝ (S (J TT)) (J TT) := by
      have hYT : YY TT = YY 0 + J TT := by
        rw [(hI TT hTT).2, intervalIntegral.integral_of_le hTT]
      rw [hYT, map_add, inner_add_left, inner_add_right, inner_add_right]
      have hsym : inner ℝ (S (J TT)) (YY 0) = inner ℝ (S (YY 0)) (J TT) := by
        rw [mulRho_symm hr hb, real_inner_comm]
      linarith
    let L0 : Lp ℝ 2 ((volume : Measure E3).restrict Om) →L[ℝ] ℝ := innerSL ℝ (S (YY 0))
    have h1_int : Integrable (fun t => inner ℝ (S (YY 0)) (dY t)) ν := by
      simpa [L0, Function.comp_def] using L0.integrable_comp hdY_int
    have h1_eq : ∫ t, inner ℝ (S (YY 0)) (dY t) ∂ν = inner ℝ (S (YY 0)) (J TT) := by
      simpa [L0, J] using L0.integral_comp_comm hdY_int
    have hsplit : ∀ᵐ t ∂ν, inner ℝ (S (YY t)) (dY t)
        = inner ℝ (S (YY 0)) (dY t) + inner ℝ (S (J t)) (dY t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hYt : YY t = YY 0 + J t := by
        rw [(hI t ht.1.le).2, intervalIntegral.integral_of_le ht.1.le]
      rw [hYt, map_add, inner_add_left]
    have h2_int : Integrable (fun t => inner ℝ (S (J t)) (dY t)) ν := by
      refine (hinner_int.sub h1_int).congr ?_
      filter_upwards [hsplit] with t ht
      change inner ℝ (S (YY t)) (dY t) - inner ℝ (S (YY 0)) (dY t) = inner ℝ (S (J t)) (dY t)
      linarith
    have hrhs_split : ∫ t, inner ℝ (S (YY t)) (dY t) ∂ν
        = inner ℝ (S (YY 0)) (J TT) + ∫ t, inner ℝ (S (J t)) (dY t) ∂ν := by
      rw [integral_congr_ae hsplit, integral_add h1_int h2_int, h1_eq]
    let K : ℝ × ℝ → ℝ := fun p => inner ℝ (S (dY p.1)) (dY p.2)
    have hK_symm : ∀ s t, K (s, t) = K (t, s) := fun s t => by
      dsimp only [K]; rw [mulRho_symm hr hb, real_inner_comm]
    have hK_meas : AEStronglyMeasurable K (ν.prod ν) :=
      continuous_inner.comp_aestronglyMeasurable
        ((S.continuous.comp_aestronglyMeasurable
            (hdY_int.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst)).prodMk
          (hdY_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))
    have hK_int : Integrable K (ν.prod ν) := by
      refine ((hdY_int.norm.const_mul ‖S‖).mul_prod hdY_int.norm).mono' hK_meas ?_
      filter_upwards with ⟨s, t⟩
      dsimp only [K]
      calc ‖inner ℝ (S (dY s)) (dY t)‖
          ≤ ‖S (dY s)‖ * ‖dY t‖ := norm_inner_le_norm _ _
        _ ≤ (‖S‖ * ‖dY s‖) * ‖dY t‖ := by gcongr; exact S.le_opNorm _
    let T : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
    let Tgt : Set (ℝ × ℝ) := {p | p.2 < p.1}
    have hT_int : Integrable (T.indicator K) (ν.prod ν) :=
      hK_int.indicator (isClosed_le continuous_fst continuous_snd).measurableSet
    have hTgt_int : Integrable (Tgt.indicator K) (ν.prod ν) :=
      hK_int.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hsum : (∫ p, T.indicator K p ∂(ν.prod ν)) + (∫ p, Tgt.indicator K p ∂(ν.prod ν))
        = ∫ p, K p ∂(ν.prod ν) := by
      rw [← integral_add hT_int hTgt_int]
      refine integral_congr_ae (ae_of_all _ fun ⟨s, t⟩ => ?_)
      by_cases h : s ≤ t
      · simp [T, Tgt, h, not_lt.mpr h]
      · simp [T, Tgt, h, lt_of_not_ge h]
    have h1_fub : ∫ p, T.indicator K p ∂(ν.prod ν) = ∫ t, ∫ s, T.indicator K (s, t) ∂ν ∂ν :=
      integral_prod_symm _ hT_int
    have h2_fub : ∫ p, Tgt.indicator K p ∂(ν.prod ν) = ∫ t, ∫ s, T.indicator K (s, t) ∂ν ∂ν := by
      rw [integral_prod _ hTgt_int]
      congr 1; ext t
      have hne_ae : ∀ᵐ s ∂ν, s ≠ t := by
        refine ae_restrict_of_ae ?_
        rw [ae_iff]
        simp
      refine integral_congr_ae ?_
      filter_upwards [hne_ae] with s hs
      have hiff : s < t ↔ s ≤ t := lt_iff_le_and_ne.trans (and_iff_left hs)
      simp only [T, Tgt, Set.indicator, Set.mem_setOf_eq, hiff]
      split_ifs
      · exact hK_symm t s
      · rfl
    have h3_fub : ∫ p, K p ∂(ν.prod ν) = ∫ t, ∫ s, K (s, t) ∂ν ∂ν :=
      integral_prod_symm _ hK_int
    have hinner_tri : ∫ t, ∫ s, T.indicator K (s, t) ∂ν ∂ν = ∫ t, inner ℝ (S (J t)) (dY t) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hdY_t : Integrable dY (volume.restrict (Ioc 0 t)) :=
        IntegrableOn.mono_set hdY_int (Ioc_subset_Ioc_right ht.2)
      have hind : ∫ s, T.indicator K (s, t) ∂ν = ∫ s in Ioc 0 t, K (s, t) := by
        have heq : (fun s => T.indicator K (s, t)) = (Iic t).indicator (fun s => K (s, t)) := by
          ext s; simp [T, Set.indicator]
        have hset : Ioc 0 TT ∩ Iic t = Ioc 0 t := by
          ext s
          simp only [mem_inter_iff, mem_Ioc, mem_Iic]
          exact ⟨fun ⟨⟨h0, _⟩, hst⟩ => ⟨h0, hst⟩, fun ⟨h0, hst⟩ => ⟨⟨h0, hst.trans ht.2⟩, hst⟩⟩
        rw [heq, setIntegral_indicator measurableSet_Iic, hset]
      rw [hind]
      have hLt := (innerSL ℝ (S (dY t))).integral_comp_comm hdY_t
      simp only [innerSL_apply_apply] at hLt
      calc ∫ s in Ioc 0 t, K (s, t)
          = ∫ s in Ioc 0 t, inner ℝ (S (dY t)) (dY s) :=
              integral_congr_ae (ae_of_all _ fun s => hK_symm s t)
        _ = inner ℝ (S (dY t)) (J t) := hLt
        _ = inner ℝ (S (J t)) (dY t) := by rw [mulRho_symm hr hb, real_inner_comm]
    have hinner_sq : ∫ t, ∫ s, K (s, t) ∂ν ∂ν = inner ℝ (S (J TT)) (J TT) := by
      have hLTT := (innerSL ℝ (S (J TT))).integral_comp_comm hdY_int
      simp only [innerSL_apply_apply] at hLTT
      calc ∫ t, ∫ s, K (s, t) ∂ν ∂ν
          = ∫ t, inner ℝ (S (J TT)) (dY t) ∂ν := by
              congr 1; ext t
              have hLt := (innerSL ℝ (S (dY t))).integral_comp_comm hdY_int
              simp only [innerSL_apply_apply] at hLt
              calc ∫ s, K (s, t) ∂ν
                  = ∫ s, inner ℝ (S (dY t)) (dY s) ∂ν :=
                      integral_congr_ae (ae_of_all _ fun s => hK_symm s t)
                _ = inner ℝ (S (dY t)) (J TT) := hLt
                _ = inner ℝ (S (J TT)) (dY t) := by rw [mulRho_symm hr hb, real_inner_comm]
        _ = inner ℝ (S (J TT)) (J TT) := hLTT
    have hmain : (1 / 2) * inner ℝ (S (YY TT)) (YY TT) - (1 / 2) * inner ℝ (S (YY 0)) (YY 0)
        = ∫ t, inner ℝ (S (YY t)) (dY t) ∂ν := by
      linarith [hlhs, hrhs_split, hsum, h1_fub, h2_fub, h3_fub, hinner_tri, hinner_sq]
    dsimp only [q]
    rw [hY_sq TT hTT, hY_sq 0 le_rfl, intervalIntegral.integral_of_le hTT,
      ← integral_congr_ae hae_eq]
    exact hmain
  refine ⟨hPartA, ?_⟩
  have hN : ∀ N : ℕ, ∀ᵐ tt ∂volume, tt ∈ Ioo (0 : ℝ) ((N : ℝ) + 1) → HasDerivAt q (g tt) tt := by
    intro N
    have hN0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    let gN : ℝ → ℝ := (Ioc (0 : ℝ) ((N : ℝ) + 1)).indicator g
    have hgN : Integrable gN volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hN0).mp (hPartA ((N : ℝ) + 1) hN0).1)
    filter_upwards [ae_hasDerivAt_intervalIntegral_real hgN] with tt htt hmem
    have hgt : gN tt = g tt :=
      Set.indicator_of_mem (s := Ioc (0 : ℝ) ((N : ℝ) + 1)) ⟨hmem.1, hmem.2.le⟩ g
    have hderiv : HasDerivAt (fun ta => q 0 + ∫ s in (0 : ℝ)..ta, gN s) (g tt) tt := by
      rw [← hgt]
      exact htt.const_add (q 0)
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with ta hta
    have hqeq : q ta = q 0 + ∫ s in (0 : ℝ)..ta, g s := by
      linarith [(hPartA ta hta.1.le).2]
    rw [hqeq, intervalIntegral.integral_of_le hta.1.le, intervalIntegral.integral_of_le hta.1.le]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    exact (Set.indicator_of_mem (s := Ioc (0 : ℝ) ((N : ℝ) + 1))
      ⟨hs.1, hs.2.trans hta.2.le⟩ g).symm
  filter_upwards [ae_all_iff.mpr hN] with tt htt hpos
  exact htt ⌊tt⌋₊ ⟨hpos, Nat.lt_floor_add_one tt⟩

/-- Averaging a differential inequality `A + y' ≤ B` with bounded `y ≥ 0` over long times. No
measurability of `A` and `B` is needed. -/
theorem timeAverage_le {Tk : ℕ → ℝ} (hT : Tendsto Tk atTop atTop) {AA BB : ℝ → ℝ≥0∞} {yy dy : ℝ → ℝ}
    {CC : ℝ} (hy : ∀ TT, 0 ≤ TT → IntervalIntegrable dy volume 0 TT ∧
      yy TT - yy 0 = ∫ tt in (0 : ℝ)..TT, dy tt) (hb : ∀ TT, 0 ≤ TT → |yy TT| ≤ CC)
    (hle : ∀ᵐ tt, 0 < tt → AA tt + ENNReal.ofReal (dy tt) ≤ BB tt + ENNReal.ofReal (-dy tt))
    {LA LB : ℝ≥0∞} (hA : HasTimeAverage Tk AA LA) (hB : HasTimeAverage Tk BB LB) : LA ≤ LB := by
  unfold HasTimeAverage at hA hB
  have hC0 : 0 ≤ CC := le_trans (abs_nonneg (yy 0)) (hb 0 le_rfl)
  have h2C : 0 ≤ 2 * CC := by linarith
  have hbound : ∀ TT, 0 < TT →
      ∫⁻ tt in Ioc 0 TT, AA tt ≤ (∫⁻ tt in Ioc 0 TT, BB tt) + ENNReal.ofReal (2 * CC) := by
    intro TT hTT
    have hint : Integrable dy (volume.restrict (Ioc 0 TT)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hTT.le).mp (hy TT hTT.le).1
    let p : ℝ → ℝ := fun tt => (dy tt + |dy tt|) / 2
    let q : ℝ → ℝ := fun tt => (-dy tt + |dy tt|) / 2
    have hp_nn : ∀ tt, 0 ≤ p tt := fun tt => by
      dsimp only [p]; linarith [neg_le_abs (dy tt)]
    have hq_nn : ∀ tt, 0 ≤ q tt := fun tt => by
      dsimp only [q]; linarith [le_abs_self (dy tt)]
    have hp_ofReal : ∀ tt, ENNReal.ofReal (dy tt) = ENNReal.ofReal (p tt) := fun tt => by
      dsimp only [p]
      rcases le_total (dy tt) 0 with h | h
      · rw [abs_of_nonpos h, show (dy tt + -dy tt) / 2 = 0 by ring,
          ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · rw [abs_of_nonneg h, show (dy tt + dy tt) / 2 = dy tt by ring]
    have hq_ofReal : ∀ tt, ENNReal.ofReal (-dy tt) = ENNReal.ofReal (q tt) := fun tt => by
      dsimp only [q]
      rcases le_total (dy tt) 0 with h | h
      · rw [abs_of_nonpos h, show (-dy tt + -dy tt) / 2 = -dy tt by ring]
      · rw [abs_of_nonneg h, show (-dy tt + dy tt) / 2 = 0 by ring,
          ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), ENNReal.ofReal_zero]
    have hp_int : Integrable p (volume.restrict (Ioc 0 TT)) :=
      ((hint.add hint.abs).div_const 2).congr (ae_of_all _ fun tt => by
        simp only [p, Pi.add_apply])
    have hq_int : Integrable q (volume.restrict (Ioc 0 TT)) :=
      ((hint.neg.add hint.abs).div_const 2).congr (ae_of_all _ fun tt => by
        simp only [q, Pi.add_apply, Pi.neg_apply])
    have hP_eq : ∫⁻ tt in Ioc 0 TT, ENNReal.ofReal (dy tt)
        = ENNReal.ofReal (∫ tt in Ioc 0 TT, p tt) := by
      rw [ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nn)]
      congr 1; ext tt; exact hp_ofReal tt
    have hQ_eq : ∫⁻ tt in Ioc 0 TT, ENNReal.ofReal (-dy tt)
        = ENNReal.ofReal (∫ tt in Ioc 0 TT, q tt) := by
      rw [ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ hq_nn)]
      congr 1; ext tt; exact hq_ofReal tt
    have hq_meas : AEMeasurable (fun tt => ENNReal.ofReal (-dy tt)) (volume.restrict (Ioc 0 TT)) := by
      have heq : (fun tt => ENNReal.ofReal (-dy tt)) = fun tt => ENNReal.ofReal (q tt) :=
        funext hq_ofReal
      rw [heq]
      exact ENNReal.measurable_ofReal.comp_aemeasurable hq_int.aestronglyMeasurable.aemeasurable
    have hle' : ∀ᵐ tt ∂volume.restrict (Ioc 0 TT),
        AA tt + ENNReal.ofReal (dy tt) ≤ BB tt + ENNReal.ofReal (-dy tt) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact hle.mono fun tt ht hmem => ht hmem.1
    have h1 : (∫⁻ tt in Ioc 0 TT, AA tt) + ∫⁻ tt in Ioc 0 TT, ENNReal.ofReal (dy tt)
        ≤ (∫⁻ tt in Ioc 0 TT, BB tt) + ∫⁻ tt in Ioc 0 TT, ENNReal.ofReal (-dy tt) := by
      calc (∫⁻ tt in Ioc 0 TT, AA tt) + ∫⁻ tt in Ioc 0 TT, ENNReal.ofReal (dy tt)
          ≤ ∫⁻ tt in Ioc 0 TT, (AA tt + ENNReal.ofReal (dy tt)) := le_lintegral_add _ _
        _ ≤ ∫⁻ tt in Ioc 0 TT, (BB tt + ENNReal.ofReal (-dy tt)) := lintegral_mono_ae hle'
        _ = (∫⁻ tt in Ioc 0 TT, BB tt) + ∫⁻ tt in Ioc 0 TT, ENNReal.ofReal (-dy tt) :=
            lintegral_add_right' BB hq_meas
    rw [hP_eq, hQ_eq] at h1
    have hPQ : (∫ tt in Ioc 0 TT, p tt) - (∫ tt in Ioc 0 TT, q tt) = yy TT - yy 0 := by
      rw [← integral_sub hp_int hq_int]
      have hsub : (fun tt => p tt - q tt) = dy := funext fun tt => by dsimp only [p, q]; ring
      rw [hsub, ← intervalIntegral.integral_of_le hTT.le]
      exact (hy TT hTT.le).2.symm
    have hP_nn : 0 ≤ ∫ tt in Ioc 0 TT, p tt := integral_nonneg hp_nn
    have hQ_le : ∫ tt in Ioc 0 TT, q tt ≤ (∫ tt in Ioc 0 TT, p tt) + 2 * CC := by
      have hT_bd := abs_le.mp (hb TT hTT.le)
      have h0_bd := abs_le.mp (hb 0 le_rfl)
      linarith
    have h2 : (∫⁻ tt in Ioc 0 TT, AA tt) + ENNReal.ofReal (∫ tt in Ioc 0 TT, p tt)
        ≤ ((∫⁻ tt in Ioc 0 TT, BB tt) + ENNReal.ofReal (2 * CC))
            + ENNReal.ofReal (∫ tt in Ioc 0 TT, p tt) := by
      calc (∫⁻ tt in Ioc 0 TT, AA tt) + ENNReal.ofReal (∫ tt in Ioc 0 TT, p tt)
          ≤ (∫⁻ tt in Ioc 0 TT, BB tt) + ENNReal.ofReal (∫ tt in Ioc 0 TT, q tt) := h1
        _ ≤ (∫⁻ tt in Ioc 0 TT, BB tt) + ENNReal.ofReal ((∫ tt in Ioc 0 TT, p tt) + 2 * CC) := by
            gcongr
        _ = (∫⁻ tt in Ioc 0 TT, BB tt)
            + (ENNReal.ofReal (∫ tt in Ioc 0 TT, p tt) + ENNReal.ofReal (2 * CC)) := by
            rw [ENNReal.ofReal_add hP_nn h2C]
        _ = ((∫⁻ tt in Ioc 0 TT, BB tt) + ENNReal.ofReal (2 * CC))
            + ENNReal.ofReal (∫ tt in Ioc 0 TT, p tt) := by
            ac_rfl
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h2
  have hrem : Tendsto (fun kk => (ENNReal.ofReal (Tk kk))⁻¹ * ENNReal.ofReal (2 * CC))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun kk => (Tk kk)⁻¹ * (2 * CC)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hT).mul_const (2 * CC)
    have h1 : Tendsto (fun kk => ENNReal.ofReal ((Tk kk)⁻¹ * (2 * CC))) atTop (𝓝 0) := by
      have h1' := (ENNReal.continuous_ofReal.tendsto 0).comp h0
      rw [Function.comp_def, ENNReal.ofReal_zero] at h1'
      exact h1'
    refine h1.congr' ?_
    filter_upwards [hT.eventually (eventually_gt_atTop 0)] with kk hk
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hk.le), ENNReal.ofReal_inv_of_pos hk]
  have hB' : Tendsto (fun kk =>
      (ENNReal.ofReal (Tk kk))⁻¹ * (∫⁻ tt in Ioc 0 (Tk kk), BB tt)
        + (ENNReal.ofReal (Tk kk))⁻¹ * ENNReal.ofReal (2 * CC)) atTop (𝓝 LB) := by
    simpa using Tendsto.add hB hrem
  refine le_of_tendsto_of_tendsto hA hB' ?_
  filter_upwards [hT.eventually (eventually_gt_atTop 0)] with kk hk
  calc (ENNReal.ofReal (Tk kk))⁻¹ * ∫⁻ tt in Ioc 0 (Tk kk), AA tt
      ≤ (ENNReal.ofReal (Tk kk))⁻¹ * ((∫⁻ tt in Ioc 0 (Tk kk), BB tt) + ENNReal.ofReal (2 * CC)) := by
        gcongr
        exact hbound (Tk kk) hk
    _ = (ENNReal.ofReal (Tk kk))⁻¹ * (∫⁻ tt in Ioc 0 (Tk kk), BB tt)
        + (ENNReal.ofReal (Tk kk))⁻¹ * ENNReal.ofReal (2 * CC) := mul_add _ _ _

end DynamoLaws
