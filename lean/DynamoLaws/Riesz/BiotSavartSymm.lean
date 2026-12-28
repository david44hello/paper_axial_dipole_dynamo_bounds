-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Basic

/-!
# Symmetry and local bounds of the Biot–Savart integral
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace

private lemma cross_apply_zero (aa bb : E3) : cross aa bb 0 = aa 1 * bb 2 - aa 2 * bb 1 := rfl
private lemma cross_apply_one (aa bb : E3) : cross aa bb 1 = aa 2 * bb 0 - aa 0 * bb 2 := rfl
private lemma cross_apply_two (aa bb : E3) : cross aa bb 2 = aa 0 * bb 1 - aa 1 * bb 0 := rfl

private lemma cross_zero_left (bb : E3) : cross 0 bb = 0 := by
  ext ii
  fin_cases ii <;> simp [cross_apply_zero, cross_apply_one, cross_apply_two]

private lemma norm_cross_le (aa bb : E3) : ‖cross aa bb‖ ≤ ‖aa‖ * ‖bb‖ := by
  have hsq : ‖cross aa bb‖ ^ 2 ≤ (‖aa‖ * ‖bb‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      cross_apply_zero, cross_apply_one, cross_apply_two]
    have hlag : (aa 0 ^ 2 + aa 1 ^ 2 + aa 2 ^ 2) * (bb 0 ^ 2 + bb 1 ^ 2 + bb 2 ^ 2) -
        ((aa 1 * bb 2 - aa 2 * bb 1) ^ 2 + (aa 2 * bb 0 - aa 0 * bb 2) ^ 2 +
          (aa 0 * bb 1 - aa 1 * bb 0) ^ 2) =
        (aa 0 * bb 0 + aa 1 * bb 1 + aa 2 * bb 2) ^ 2 := by ring
    linarith [sq_nonneg (aa 0 * bb 0 + aa 1 * bb 1 + aa 2 * bb 2)]
  nlinarith [norm_nonneg (cross aa bb), mul_nonneg (norm_nonneg aa) (norm_nonneg bb)]

private lemma real_inner_eq_mul (x y : ℝ) : ⟪x, y⟫ = x * y := by
  calc ⟪x, y⟫ = ⟪x • (1 : ℝ), y • (1 : ℝ)⟫ := by simp
    _ = x * (y * ⟪(1 : ℝ), (1 : ℝ)⟫) := by rw [real_inner_smul_left, real_inner_smul_right]
    _ = x * y := by rw [real_inner_self_eq_norm_sq]; simp

private lemma inner_cross_eq (aa bb cc : E3) :
    ⟪cross aa bb, cc⟫ = ⟪aa, cross cc (-bb)⟫ := by
  simp only [PiLp.inner_apply, real_inner_eq_mul, Fin.sum_univ_three,
    cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.neg_apply]
  ring

private lemma continuous_coord (ii : Fin 3) : Continuous (fun xx : E3 => xx ii) := by
  have h : (fun xx : E3 => xx ii) = fun xx => ⟪basisVec ii, xx⟫ := by
    funext xx
    rw [PiLp.inner_apply]
    fin_cases ii <;> simp [basisVec, Fin.sum_univ_three, real_inner_eq_mul]
  rw [h]
  exact continuous_const.inner continuous_id

private lemma cross_eq_sum_basis (aa bb : E3) :
    cross aa bb =
      (aa 1 * bb 2 - aa 2 * bb 1) • basisVec 0 +
      (aa 2 * bb 0 - aa 0 * bb 2) • basisVec 1 +
      (aa 0 * bb 1 - aa 1 * bb 0) • basisVec 2 := by
  ext ii
  fin_cases ii <;> simp [cross_apply_zero, cross_apply_one, cross_apply_two, basisVec]

private lemma continuous_cross : Continuous (fun p : E3 × E3 => cross p.1 p.2) := by
  have h : (fun p : E3 × E3 => cross p.1 p.2) = fun p =>
      (p.1 1 * p.2 2 - p.1 2 * p.2 1) • basisVec 0 +
      (p.1 2 * p.2 0 - p.1 0 * p.2 2) • basisVec 1 +
      (p.1 0 * p.2 1 - p.1 1 * p.2 0) • basisVec 2 := by
    funext p
    exact cross_eq_sum_basis p.1 p.2
  rw [h]
  have hc : ∀ i : Fin 3, Continuous (fun p : E3 × E3 => p.1 i) :=
    fun i => (continuous_coord i).comp continuous_fst
  have hd : ∀ i : Fin 3, Continuous (fun p : E3 × E3 => p.2 i) :=
    fun i => (continuous_coord i).comp continuous_snd
  exact (((((hc 1).mul (hd 2)).sub ((hc 2).mul (hd 1))).smul continuous_const).add
    ((((hc 2).mul (hd 0)).sub ((hc 0).mul (hd 2))).smul continuous_const)).add
    ((((hc 0).mul (hd 1)).sub ((hc 1).mul (hd 0))).smul continuous_const)

private lemma norm_biotSavart_integrand_le (KK : E3 → E3) (xx yy : E3) :
    ‖(‖xx - yy‖ ^ 3)⁻¹ • cross (KK yy) (xx - yy)‖ ≤ ‖KK yy‖ * (‖xx - yy‖ ^ 2)⁻¹ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (‖xx - yy‖ ^ 3)⁻¹ * ‖cross (KK yy) (xx - yy)‖
      ≤ (‖xx - yy‖ ^ 3)⁻¹ * (‖KK yy‖ * ‖xx - yy‖) :=
        mul_le_mul_of_nonneg_left (norm_cross_le _ _) (by positivity)
    _ = ‖KK yy‖ * (‖xx - yy‖ ^ 2)⁻¹ := by
        by_cases h : ‖xx - yy‖ = 0
        · simp [h]
        · field_simp

private lemma aestronglyMeasurable_biotSavart_integrand {KK : E3 → E3}
    (hK : AEStronglyMeasurable KK volume) (xx : E3) :
    AEStronglyMeasurable (fun yy => (‖xx - yy‖ ^ 3)⁻¹ • cross (KK yy) (xx - yy)) volume := by
  have hdiff : AEStronglyMeasurable (fun yy : E3 => xx - yy) volume :=
    (continuous_const.sub continuous_id).aestronglyMeasurable
  have hcross : AEStronglyMeasurable (fun yy => cross (KK yy) (xx - yy)) volume :=
    continuous_cross.comp_aestronglyMeasurable (hK.prodMk hdiff)
  have hcoeff : AEStronglyMeasurable (fun yy : E3 => (‖xx - yy‖ ^ 3)⁻¹) volume :=
    (measurable_inv.comp
      (((continuous_pow 3).comp
        (continuous_norm.comp (continuous_const.sub continuous_id))).measurable)).aestronglyMeasurable
  exact continuous_smul.comp_aestronglyMeasurable (hcoeff.prodMk hcross)

private lemma aestronglyMeasurable_biotSavart_prod {KK : E3 → E3}
    (hK : AEStronglyMeasurable KK volume) :
    AEStronglyMeasurable
      (fun p : E3 × E3 => (‖p.1 - p.2‖ ^ 3)⁻¹ • cross (KK p.2) (p.1 - p.2))
      (volume.prod volume) := by
  have hKsnd : AEStronglyMeasurable (fun p : E3 × E3 => KK p.2) (volume.prod volume) :=
    hK.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hdiff : AEStronglyMeasurable (fun p : E3 × E3 => p.1 - p.2) (volume.prod volume) :=
    (continuous_fst.sub continuous_snd).aestronglyMeasurable
  have hcross : AEStronglyMeasurable
      (fun p : E3 × E3 => cross (KK p.2) (p.1 - p.2)) (volume.prod volume) :=
    continuous_cross.comp_aestronglyMeasurable (hKsnd.prodMk hdiff)
  have hcoeff : AEStronglyMeasurable
      (fun p : E3 × E3 => (‖p.1 - p.2‖ ^ 3)⁻¹) (volume.prod volume) :=
    (measurable_inv.comp
      (((continuous_pow 3).comp
        (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable)).aestronglyMeasurable
  exact continuous_smul.comp_aestronglyMeasurable (hcoeff.prodMk hcross)

private lemma volume_ball_E3 (xx : E3) {RR : ℝ} (hR : 0 ≤ RR) :
    volume (Metric.ball xx RR) = ENNReal.ofReal (4 * Real.pi / 3 * RR ^ 3) := by
  have hlt : volume (Metric.ball xx RR) < ⊤ := measure_ball_lt_top
  rw [← ENNReal.ofReal_toReal hlt.ne]
  congr 1
  rw [EuclideanSpace.volume_ball_fin_three]
  simp [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal, hR, Real.pi_pos.le]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma lintegral_inv_sq_ball {RR : ℝ} (hR : 0 < RR) :
    ∫⁻ zz in Metric.ball (0 : E3) RR, ENNReal.ofReal ((‖zz‖ ^ 2)⁻¹) =
      ENNReal.ofReal (4 * Real.pi * RR) := by
  let S : Set (E3 × ℝ) := {p | p.2 < (‖p.1‖ ^ 2)⁻¹}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_snd
      (measurable_inv.comp (((continuous_pow 2).comp (continuous_norm.comp continuous_fst)).measurable))
  have hswap :
      ∫⁻ zz in Metric.ball (0 : E3) RR,
          ∫⁻ tt in Ioi (0 : ℝ), S.indicator (1 : E3 × ℝ → ℝ≥0∞) (zz, tt) =
        ∫⁻ tt in Ioi (0 : ℝ),
          ∫⁻ zz in Metric.ball (0 : E3) RR, S.indicator (1 : E3 × ℝ → ℝ≥0∞) (zz, tt) :=
    lintegral_lintegral_swap (measurable_const.indicator hS).aemeasurable
  have hlhs :
      ∫⁻ zz in Metric.ball (0 : E3) RR, ENNReal.ofReal ((‖zz‖ ^ 2)⁻¹) =
        ∫⁻ zz in Metric.ball (0 : E3) RR,
          ∫⁻ tt in Ioi (0 : ℝ), S.indicator (1 : E3 × ℝ → ℝ≥0∞) (zz, tt) := by
    refine lintegral_congr fun zz => ?_
    have hEq : (fun tt => S.indicator (1 : E3 × ℝ → ℝ≥0∞) (zz, tt)) =
        (Iio ((‖zz‖ ^ 2)⁻¹)).indicator 1 := by
      funext tt
      by_cases h : tt < (‖zz‖ ^ 2)⁻¹ <;> simp [S, h]
    rw [hEq, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      inter_comm, Ioi_inter_Iio, Real.volume_Ioo, sub_zero]
  rw [hlhs, hswap]
  have hinner : ∀ tt ∈ Ioi (0 : ℝ),
      ∫⁻ zz in Metric.ball (0 : E3) RR, S.indicator (1 : E3 × ℝ → ℝ≥0∞) (zz, tt) =
        ENNReal.ofReal (4 * Real.pi / 3 * (min RR (Real.sqrt tt)⁻¹) ^ 3) := by
    intro tt htt
    have htt' : 0 < tt := htt
    have hEq : (fun zz => S.indicator (1 : E3 × ℝ → ℝ≥0∞) (zz, tt)) =
        ({zz : E3 | tt < (‖zz‖ ^ 2)⁻¹}).indicator 1 := by
      funext zz
      by_cases h : tt < (‖zz‖ ^ 2)⁻¹ <;> simp [S, h]
    have hmeas_set : MeasurableSet {zz : E3 | tt < (‖zz‖ ^ 2)⁻¹} :=
      measurableSet_lt measurable_const
        (measurable_inv.comp (((continuous_pow 2).comp continuous_norm).measurable))
    rw [hEq, lintegral_indicator_one hmeas_set, Measure.restrict_apply hmeas_set]
    have hset : {zz : E3 | tt < (‖zz‖ ^ 2)⁻¹} ∩ Metric.ball (0 : E3) RR =
        Metric.ball (0 : E3) (min RR (Real.sqrt tt)⁻¹) \ {0} := by
      ext zz
      simp only [mem_inter_iff, mem_setOf_eq, Metric.mem_ball, dist_zero_right, mem_diff,
        mem_singleton_iff, lt_min_iff]
      constructor
      · rintro ⟨h1, h2⟩
        have hnz : zz ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at h1
          norm_num at h1
          linarith
        have hn : 0 < ‖zz‖ := norm_pos_iff.2 hnz
        have hsq : ‖zz‖ ^ 2 < tt⁻¹ := (lt_inv_comm₀ htt' (sq_pos_of_pos hn)).1 h1
        have hlt : ‖zz‖ < (Real.sqrt tt)⁻¹ := by
          have hsq' : ‖zz‖ ^ 2 < ((Real.sqrt tt)⁻¹) ^ 2 := by
            rwa [inv_pow, Real.sq_sqrt htt'.le]
          nlinarith [norm_nonneg zz, inv_nonneg.2 (Real.sqrt_nonneg tt)]
        exact ⟨⟨h2, hlt⟩, hnz⟩
      · rintro ⟨⟨h2, hlt⟩, hnz⟩
        have hn : 0 < ‖zz‖ := norm_pos_iff.2 hnz
        have hsq' : ‖zz‖ ^ 2 < ((Real.sqrt tt)⁻¹) ^ 2 := by
          nlinarith [norm_nonneg zz]
        rw [inv_pow, Real.sq_sqrt htt'.le] at hsq'
        have h1 : tt < (‖zz‖ ^ 2)⁻¹ := (lt_inv_comm₀ (sq_pos_of_pos hn) htt').1 hsq'
        exact ⟨h1, h2⟩
    rw [hset, measure_diff_null (measure_singleton (0 : E3))]
    exact volume_ball_E3 0 (le_min hR.le (inv_nonneg.2 (Real.sqrt_nonneg tt)))
  rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hinner)]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (RR ^ 2)⁻¹ ∪ Ioi (RR ^ 2)⁻¹ := by
    ext tt
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro h
      by_cases hle : tt ≤ (RR ^ 2)⁻¹
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr (lt_of_not_ge hle)
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact lt_trans (by positivity) h2
  have hdisj : Disjoint (Ioc (0 : ℝ) (RR ^ 2)⁻¹) (Ioi (RR ^ 2)⁻¹) :=
    Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h1.2 h2
  rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
  have hpart1 :
      ∫⁻ tt in Ioc (0 : ℝ) (RR ^ 2)⁻¹,
        ENNReal.ofReal (4 * Real.pi / 3 * (min RR (Real.sqrt tt)⁻¹) ^ 3) =
          ENNReal.ofReal (4 * Real.pi / 3 * RR) := by
    have hcongr : ∀ tt ∈ Ioc (0 : ℝ) (RR ^ 2)⁻¹,
        ENNReal.ofReal (4 * Real.pi / 3 * (min RR (Real.sqrt tt)⁻¹) ^ 3) =
          ENNReal.ofReal (4 * Real.pi / 3 * RR ^ 3) := by
      intro tt ⟨ht0, htle⟩
      have hsqrt : Real.sqrt tt ≤ RR⁻¹ := by
        calc Real.sqrt tt ≤ Real.sqrt ((RR ^ 2)⁻¹) := Real.sqrt_le_sqrt htle
          _ = (Real.sqrt (RR ^ 2))⁻¹ := Real.sqrt_inv (RR ^ 2)
          _ = RR⁻¹ := by rw [Real.sqrt_sq hR.le]
      have hmin : min RR (Real.sqrt tt)⁻¹ = RR := min_eq_left (by
        have hsp : 0 < Real.sqrt tt := Real.sqrt_pos.2 ht0
        exact (le_inv_comm₀ hR hsp).2 hsqrt)
      rw [hmin]
    rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc hcongr),
      setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hRne : RR ≠ 0 := hR.ne'
    field_simp
  have hpart2 :
      ∫⁻ tt in Ioi (RR ^ 2)⁻¹,
        ENNReal.ofReal (4 * Real.pi / 3 * (min RR (Real.sqrt tt)⁻¹) ^ 3) =
          ENNReal.ofReal (8 * Real.pi / 3 * RR) := by
    have hcongr : ∀ tt ∈ Ioi (RR ^ 2)⁻¹,
        ENNReal.ofReal (4 * Real.pi / 3 * (min RR (Real.sqrt tt)⁻¹) ^ 3) =
          ENNReal.ofReal (4 * Real.pi / 3) * ENNReal.ofReal (tt ^ (-(3 / 2 : ℝ))) := by
      intro tt ht
      have ht0 : 0 < tt := lt_trans (by positivity) ht
      have hsqrt : RR⁻¹ < Real.sqrt tt := by
        calc RR⁻¹ = (Real.sqrt (RR ^ 2))⁻¹ := by rw [Real.sqrt_sq hR.le]
          _ = Real.sqrt ((RR ^ 2)⁻¹) := (Real.sqrt_inv (RR ^ 2)).symm
          _ < Real.sqrt tt := Real.sqrt_lt_sqrt (by positivity) ht
      have hmin : min RR (Real.sqrt tt)⁻¹ = (Real.sqrt tt)⁻¹ := min_eq_right (le_of_lt (by
        have hsp : 0 < Real.sqrt tt := Real.sqrt_pos.2 ht0
        exact (inv_lt_comm₀ hsp hR).2 hsqrt))
      rw [hmin, ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [inv_pow, Real.rpow_neg ht0.le, show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
        Real.rpow_mul ht0.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hcongr),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint : IntegrableOn (fun tt : ℝ => tt ^ (-(3 / 2 : ℝ))) (Ioi (RR ^ 2)⁻¹) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by positivity)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (RR ^ 2)⁻¹)] (fun tt : ℝ => tt ^ (-(3 / 2 : ℝ))) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun tt ht =>
        Real.rpow_nonneg (le_of_lt (lt_trans (by positivity) ht)) _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_Ioi_rpow_of_lt (by norm_num) (by positivity)]
    have hrpow : ((RR ^ 2)⁻¹) ^ (-(3 / 2 : ℝ) + 1) = RR := by
      rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_inv,
        Real.sqrt_sq hR.le, inv_inv]
    rw [hrpow, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hpart1, hpart2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private lemma lintegral_inv_sq_ball_shift {RR : ℝ} (hR : 0 < RR) (xx : E3) :
    ∫⁻ yy in Metric.ball xx RR, ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹) =
      ENNReal.ofReal (4 * Real.pi * RR) := by
  have h1 : ∫⁻ yy in Metric.ball xx RR, ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹) =
      ∫⁻ yy, (Metric.ball (0 : E3) RR).indicator
        (fun zz => ENNReal.ofReal ((‖zz‖ ^ 2)⁻¹)) (xx - yy) := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun yy => ?_
    by_cases h : yy ∈ Metric.ball xx RR
    · have h' : xx - yy ∈ Metric.ball (0 : E3) RR := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using h
      simp [h, h']
    · have h' : xx - yy ∉ Metric.ball (0 : E3) RR := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using h
      simp [h, h']
  rw [h1, lintegral_sub_left_eq_self, lintegral_indicator measurableSet_ball]
  exact lintegral_inv_sq_ball hR

private lemma lintegral_inv_sq_ball_le {RR : ℝ} (hR : 0 < RR) (xx : E3) :
    ∫⁻ yy in Metric.ball (0 : E3) RR, ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹) ≤
      ENNReal.ofReal (4 * Real.pi * RR + 4 * Real.pi / 3 * RR) := by
  have hsplit : Metric.ball (0 : E3) RR =
      (Metric.ball (0 : E3) RR ∩ Metric.ball xx RR) ∪
      (Metric.ball (0 : E3) RR \ Metric.ball xx RR) :=
    (inter_union_diff (Metric.ball (0 : E3) RR) (Metric.ball xx RR)).symm
  have hdisj : Disjoint
      (Metric.ball (0 : E3) RR ∩ Metric.ball xx RR)
      (Metric.ball (0 : E3) RR \ Metric.ball xx RR) :=
    Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.2
  rw [hsplit, lintegral_union (measurableSet_ball.diff measurableSet_ball) hdisj]
  have h1 : ∫⁻ yy in Metric.ball (0 : E3) RR ∩ Metric.ball xx RR,
      ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹) ≤ ENNReal.ofReal (4 * Real.pi * RR) := by
    calc ∫⁻ yy in Metric.ball (0 : E3) RR ∩ Metric.ball xx RR,
          ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹)
        ≤ ∫⁻ yy in Metric.ball xx RR, ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹) :=
          lintegral_mono_set inter_subset_right
      _ = ENNReal.ofReal (4 * Real.pi * RR) := lintegral_inv_sq_ball_shift hR xx
  have h2 : ∫⁻ yy in Metric.ball (0 : E3) RR \ Metric.ball xx RR,
      ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹) ≤ ENNReal.ofReal (4 * Real.pi / 3 * RR) := by
    have hle : ∀ yy ∈ Metric.ball (0 : E3) RR \ Metric.ball xx RR,
        ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹) ≤ ENNReal.ofReal ((RR ^ 2)⁻¹) := by
      intro yy hy
      apply ENNReal.ofReal_le_ofReal
      have hge : RR ≤ ‖xx - yy‖ := by
        have := hy.2
        rw [Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at this
        exact this
      exact inv_anti₀ (sq_pos_of_pos hR) (by nlinarith)
    calc ∫⁻ yy in Metric.ball (0 : E3) RR \ Metric.ball xx RR,
          ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹)
        ≤ ∫⁻ _yy in Metric.ball (0 : E3) RR \ Metric.ball xx RR,
            ENNReal.ofReal ((RR ^ 2)⁻¹) :=
          lintegral_mono_ae
            (ae_restrict_of_forall_mem (measurableSet_ball.diff measurableSet_ball) hle)
      _ = ENNReal.ofReal ((RR ^ 2)⁻¹) * volume (Metric.ball (0 : E3) RR \ Metric.ball xx RR) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((RR ^ 2)⁻¹) * volume (Metric.ball (0 : E3) RR) := by
          gcongr
          exact diff_subset
      _ = ENNReal.ofReal ((RR ^ 2)⁻¹) * ENNReal.ofReal (4 * Real.pi / 3 * RR ^ 3) := by
          rw [volume_ball_E3 0 hR.le]
      _ = ENNReal.ofReal (4 * Real.pi / 3 * RR) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hRne : RR ≠ 0 := hR.ne'
          field_simp
  calc _ ≤ ENNReal.ofReal (4 * Real.pi * RR) + ENNReal.ofReal (4 * Real.pi / 3 * RR) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (4 * Real.pi * RR + 4 * Real.pi / 3 * RR) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- The kernel `|x - y|⁻²` is integrable over bounded sets, uniformly in `x`. -/
theorem integral_inv_sq_le {RR : ℝ} (hR : 0 < RR) (xx : E3) :
    IntegrableOn (fun yy => (‖xx - yy‖ ^ 2)⁻¹) (Metric.ball 0 RR) ∧
      ∫ yy in Metric.ball (0 : E3) RR, (‖xx - yy‖ ^ 2)⁻¹ ≤ 4 * Real.pi * RR + 4 * Real.pi / 3 * RR := by
  have hmeas : AEStronglyMeasurable (fun yy : E3 => (‖xx - yy‖ ^ 2)⁻¹)
      (volume.restrict (Metric.ball (0 : E3) RR)) :=
    (measurable_inv.comp
      (((continuous_pow 2).comp
        (continuous_norm.comp (continuous_const.sub continuous_id))).measurable)).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : E3) RR)] (fun yy : E3 => (‖xx - yy‖ ^ 2)⁻¹) :=
    ae_of_all _ fun _ => by positivity
  have hbound : ∫⁻ yy in Metric.ball (0 : E3) RR, ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹) ≤
      ENNReal.ofReal (4 * Real.pi * RR + 4 * Real.pi / 3 * RR) :=
    lintegral_inv_sq_ball_le hR xx
  have hint : IntegrableOn (fun yy => (‖xx - yy‖ ^ 2)⁻¹) (Metric.ball 0 RR) :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).2 (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact hbound

/-- The Biot–Savart integral of a bounded measurable field with bounded support converges
absolutely at every point and is bounded. -/
theorem biotSavart_bound {KK : E3 → E3} (hm : AEStronglyMeasurable KK volume) {CC RR : ℝ}
    (hR : 0 < RR) (hC : ∀ xx, ‖KK xx‖ ≤ CC) (hs : ∀ xx, RR ≤ ‖xx‖ → KK xx = 0) (xx : E3) :
    Integrable (fun yy => (‖xx - yy‖ ^ 3)⁻¹ • cross (KK yy) (xx - yy)) volume ∧
      ‖biotSavart KK xx‖ ≤ 2 * RR * CC := by
  have hC0 : 0 ≤ CC := le_trans (norm_nonneg (KK 0)) (hC 0)
  let ff : E3 → E3 := fun yy => (‖xx - yy‖ ^ 3)⁻¹ • cross (KK yy) (xx - yy)
  let gg : E3 → ℝ := (Metric.ball (0 : E3) RR).indicator (fun yy => CC * (‖xx - yy‖ ^ 2)⁻¹)
  have hbound : ∀ yy, ‖ff yy‖ ≤ gg yy := by
    intro yy
    by_cases hy : yy ∈ Metric.ball (0 : E3) RR
    · dsimp only [gg]
      rw [indicator_of_mem hy]
      exact le_trans (norm_biotSavart_integrand_le KK xx yy)
        (mul_le_mul_of_nonneg_right (hC yy) (by positivity))
    · have hge : RR ≤ ‖yy‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
      simp [ff, gg, hy, hs yy hge, cross_zero_left]
  have hgg_int : Integrable gg volume :=
    (integrable_indicator_iff measurableSet_ball).2 ((integral_inv_sq_le hR xx).1.const_mul CC)
  have hff_int : Integrable ff volume :=
    hgg_int.mono' (aestronglyMeasurable_biotSavart_integrand hm xx) (ae_of_all _ hbound)
  refine ⟨hff_int, ?_⟩
  unfold biotSavart
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : ‖∫ yy, ff yy‖ ≤ ∫ yy, ‖ff yy‖ := norm_integral_le_integral_norm ff
  have h2 : ∫ yy, ‖ff yy‖ ≤ ∫ yy, gg yy := integral_mono hff_int.norm hgg_int hbound
  have h3 : ∫ yy, gg yy ≤ CC * (4 * Real.pi * RR + 4 * Real.pi / 3 * RR) := by
    simp only [gg]
    rw [integral_indicator measurableSet_ball, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_inv_sq_le hR xx).2 hC0
  have h4 : (4 * Real.pi)⁻¹ * ‖∫ yy, ff yy‖ ≤
      (4 * Real.pi)⁻¹ * (CC * (4 * Real.pi * RR + 4 * Real.pi / 3 * RR)) :=
    mul_le_mul_of_nonneg_left (le_trans h1 (le_trans h2 h3)) (by positivity)
  have h5 : (4 * Real.pi)⁻¹ * (CC * (4 * Real.pi * RR + 4 * Real.pi / 3 * RR)) =
      4 / 3 * RR * CC := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  linarith [mul_nonneg hR.le hC0]

/-- For square integrable fields with bounded support the integral converges absolutely at almost
every point. -/
theorem biotSavart_integrable_ae {KK : E3 → E3} (hK : MemLp KK 2 volume) {RR : ℝ} (hR : 0 < RR)
    (hs : ∀ xx, RR ≤ ‖xx‖ → KK xx = 0) :
    ∀ᵐ xx : E3, Integrable (fun yy => (‖xx - yy‖ ^ 3)⁻¹ • cross (KK yy) (xx - yy)) volume := by
  have hK_int : Integrable KK volume := by
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E3) RR)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hK_on : IntegrableOn KK (Metric.ball (0 : E3) RR) :=
      (hK.restrict (Metric.ball (0 : E3) RR)).integrable (by norm_num)
    have hK_eq : (Metric.ball (0 : E3) RR).indicator KK = KK := by
      funext yy
      by_cases hy : yy ∈ Metric.ball (0 : E3) RR
      · simp [hy]
      · have hge : RR ≤ ‖yy‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
        simp [hy, hs yy hge]
    rw [← hK_eq, integrable_indicator_iff measurableSet_ball]
    exact hK_on
  have hK_fin : ∫⁻ yy, ENNReal.ofReal ‖KK yy‖ < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => norm_nonneg _)).1
      ((hasFiniteIntegral_norm_iff KK).2 hK_int.hasFiniteIntegral)
  have hball : ∀ n : ℕ,
      ∀ᵐ xx : E3, xx ∈ Metric.ball (0 : E3) ((n : ℝ) + 1) →
        ∫⁻ yy, ENNReal.ofReal (‖KK yy‖ * (‖xx - yy‖ ^ 2)⁻¹) < ⊤ := by
    intro n
    set ρ : ℝ := (n : ℝ) + 1
    have hρ : 0 < ρ := by positivity
    let μ := (volume : Measure E3).restrict (Metric.ball (0 : E3) ρ)
    have hF_aem : AEMeasurable
        (fun p : E3 × E3 => ENNReal.ofReal (‖KK p.2‖ * (‖p.1 - p.2‖ ^ 2)⁻¹))
        (μ.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : E3 × E3 => ‖KK p.2‖) (μ.prod volume) :=
        hK.aestronglyMeasurable.norm.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      have h2 : AEStronglyMeasurable (fun p : E3 × E3 => (‖p.1 - p.2‖ ^ 2)⁻¹) (μ.prod volume) :=
        (measurable_inv.comp
          (((continuous_pow 2).comp
            (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable)).aestronglyMeasurable
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        (continuous_mul.comp_aestronglyMeasurable (h1.prodMk h2)).aemeasurable
    have hswap :
        ∫⁻ xx in Metric.ball (0 : E3) ρ,
            ∫⁻ yy, ENNReal.ofReal (‖KK yy‖ * (‖xx - yy‖ ^ 2)⁻¹) =
          ∫⁻ yy,
            ∫⁻ xx in Metric.ball (0 : E3) ρ,
              ENNReal.ofReal (‖KK yy‖ * (‖xx - yy‖ ^ 2)⁻¹) :=
      lintegral_lintegral_swap hF_aem
    have htot :
        ∫⁻ xx in Metric.ball (0 : E3) ρ,
            ∫⁻ yy, ENNReal.ofReal (‖KK yy‖ * (‖xx - yy‖ ^ 2)⁻¹) < ⊤ := by
      rw [hswap]
      calc ∫⁻ yy,
            ∫⁻ xx in Metric.ball (0 : E3) ρ,
              ENNReal.ofReal (‖KK yy‖ * (‖xx - yy‖ ^ 2)⁻¹)
          ≤ ∫⁻ yy, ENNReal.ofReal ‖KK yy‖ *
              ENNReal.ofReal (4 * Real.pi * ρ + 4 * Real.pi / 3 * ρ) := by
            refine lintegral_mono fun yy => ?_
            simp_rw [ENNReal.ofReal_mul (norm_nonneg _)]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
            have hrev : (fun xx => ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹)) =
                fun xx => ENNReal.ofReal ((‖yy - xx‖ ^ 2)⁻¹) := by
              funext xx
              rw [norm_sub_rev]
            rw [hrev]
            exact lintegral_inv_sq_ball_le hρ yy
        _ = (∫⁻ yy, ENNReal.ofReal ‖KK yy‖) *
              ENNReal.ofReal (4 * Real.pi * ρ + 4 * Real.pi / 3 * ρ) := by
            simp_rw [mul_comm _ (ENNReal.ofReal (4 * Real.pi * ρ + 4 * Real.pi / 3 * ρ))]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ < ⊤ := ENNReal.mul_lt_top hK_fin ENNReal.ofReal_lt_top
    exact (ae_restrict_iff' measurableSet_ball).1
      (ae_lt_top' hF_aem.lintegral_prod_right' htot.ne)
  filter_upwards [ae_all_iff.2 hball] with xx hxx
  have hfin : ∫⁻ yy, ENNReal.ofReal (‖KK yy‖ * (‖xx - yy‖ ^ 2)⁻¹) < ⊤ := by
    refine hxx ⌈‖xx‖⌉₊ ?_
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (Nat.le_ceil ‖xx‖) (lt_add_one _)
  have hg_meas : AEStronglyMeasurable (fun yy => ‖KK yy‖ * (‖xx - yy‖ ^ 2)⁻¹) volume :=
    continuous_mul.comp_aestronglyMeasurable
      (hK.aestronglyMeasurable.norm.prodMk
        (measurable_inv.comp
          (((continuous_pow 2).comp
            (continuous_norm.comp (continuous_const.sub continuous_id))).measurable)).aestronglyMeasurable)
  have hg_int : Integrable (fun yy => ‖KK yy‖ * (‖xx - yy‖ ^ 2)⁻¹) volume :=
    ⟨hg_meas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)).2 hfin⟩
  exact hg_int.mono' (aestronglyMeasurable_biotSavart_integrand hK.aestronglyMeasurable xx)
    (ae_of_all _ fun yy => norm_biotSavart_integrand_le KK xx yy)

theorem aestronglyMeasurable_biotSavart {KK : E3 → E3} (hK : AEStronglyMeasurable KK volume) :
    AEStronglyMeasurable (biotSavart KK) volume :=
  (continuous_const_smul (4 * Real.pi)⁻¹).comp_aestronglyMeasurable
    (aestronglyMeasurable_biotSavart_prod hK).integral_prod_right'

/-- **Symmetry** of the Biot–Savart pairing for bounded fields with bounded support. -/
theorem biotSavart_symm {KK LL : E3 → E3} (hKm : AEStronglyMeasurable KK volume)
    (hLm : AEStronglyMeasurable LL volume) {CC RR : ℝ} (hR : 0 < RR) (hK : ∀ xx, ‖KK xx‖ ≤ CC)
    (hL : ∀ xx, ‖LL xx‖ ≤ CC) (hKs : ∀ xx, RR ≤ ‖xx‖ → KK xx = 0)
    (hLs : ∀ xx, RR ≤ ‖xx‖ → LL xx = 0) :
    ∫ xx, ⟪biotSavart KK xx, LL xx⟫ = ∫ xx, ⟪KK xx, biotSavart LL xx⟫ := by
  have hC0 : 0 ≤ CC := le_trans (norm_nonneg (KK 0)) (hK 0)
  let GG : E3 → E3 → ℝ := fun xx yy =>
    (‖xx - yy‖ ^ 3)⁻¹ * ⟪cross (KK yy) (xx - yy), LL xx⟫
  have hGG_meas : AEStronglyMeasurable (Function.uncurry GG) (volume.prod volume) := by
    have hff := aestronglyMeasurable_biotSavart_prod hKm
    have hLfst : AEStronglyMeasurable (fun p : E3 × E3 => LL p.1) (volume.prod volume) :=
      hLm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hEq : (fun p : E3 × E3 =>
        ⟪(‖p.1 - p.2‖ ^ 3)⁻¹ • cross (KK p.2) (p.1 - p.2), LL p.1⟫) = Function.uncurry GG := by
      funext ⟨xx, yy⟩
      exact real_inner_smul_left _ _ _
    rw [← hEq]
    exact continuous_inner.comp_aestronglyMeasurable (hff.prodMk hLfst)
  let H_enn : E3 × E3 → ℝ≥0∞ :=
    (Metric.ball (0 : E3) RR ×ˢ Metric.ball (0 : E3) RR).indicator
      (fun q => ENNReal.ofReal (CC ^ 2 * (‖q.1 - q.2‖ ^ 2)⁻¹))
  have hH_meas : Measurable H_enn :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_const_mul (CC ^ 2)).comp
        (measurable_inv.comp
          (((continuous_pow 2).comp
            (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable)))).indicator
      (measurableSet_ball.prod measurableSet_ball)
  have hpointwise : ∀ p : E3 × E3, ENNReal.ofReal ‖Function.uncurry GG p‖ ≤ H_enn p := by
    rintro ⟨xx, yy⟩
    by_cases hx : xx ∈ Metric.ball (0 : E3) RR
    · by_cases hy : yy ∈ Metric.ball (0 : E3) RR
      · dsimp only [Function.uncurry, GG, H_enn]
        rw [indicator_of_mem (mk_mem_prod hx hy)]
        apply ENNReal.ofReal_le_ofReal
        rw [← real_inner_smul_left]
        calc ‖⟪(‖xx - yy‖ ^ 3)⁻¹ • cross (KK yy) (xx - yy), LL xx⟫‖
            ≤ ‖(‖xx - yy‖ ^ 3)⁻¹ • cross (KK yy) (xx - yy)‖ * ‖LL xx‖ :=
              norm_inner_le_norm _ _
          _ ≤ (‖KK yy‖ * (‖xx - yy‖ ^ 2)⁻¹) * ‖LL xx‖ :=
              mul_le_mul_of_nonneg_right (norm_biotSavart_integrand_le KK xx yy) (norm_nonneg _)
          _ ≤ (CC * (‖xx - yy‖ ^ 2)⁻¹) * CC := by
              gcongr
              · exact hK yy
              · exact hL xx
          _ = CC ^ 2 * (‖xx - yy‖ ^ 2)⁻¹ := by ring
      · have hge : RR ≤ ‖yy‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
        simp [Function.uncurry, GG, hKs yy hge, cross_zero_left]
    · have hge : RR ≤ ‖xx‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [Function.uncurry, GG, hLs xx hge]
  have hH_lt : ∫⁻ p, H_enn p ∂(volume.prod volume) < ⊤ := by
    rw [lintegral_prod _ hH_meas.aemeasurable]
    have hinner : ∀ xx, ∫⁻ yy, H_enn (xx, yy) =
        (Metric.ball (0 : E3) RR).indicator
          (fun xx => ∫⁻ yy in Metric.ball (0 : E3) RR,
            ENNReal.ofReal (CC ^ 2 * (‖xx - yy‖ ^ 2)⁻¹)) xx := by
      intro xx
      by_cases hx : xx ∈ Metric.ball (0 : E3) RR
      · rw [indicator_of_mem hx, ← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun yy => ?_
        by_cases hy : yy ∈ Metric.ball (0 : E3) RR <;> simp [H_enn, hx, hy]
      · simp [H_enn, hx]
    simp_rw [hinner]
    rw [lintegral_indicator measurableSet_ball]
    calc ∫⁻ xx in Metric.ball (0 : E3) RR,
          ∫⁻ yy in Metric.ball (0 : E3) RR, ENNReal.ofReal (CC ^ 2 * (‖xx - yy‖ ^ 2)⁻¹)
        ≤ ∫⁻ _xx in Metric.ball (0 : E3) RR,
            ENNReal.ofReal (CC ^ 2) * ENNReal.ofReal (4 * Real.pi * RR + 4 * Real.pi / 3 * RR) := by
          refine lintegral_mono fun xx => ?_
          simp_rw [ENNReal.ofReal_mul (sq_nonneg CC)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact lintegral_inv_sq_ball_le hR xx
      _ = ENNReal.ofReal (CC ^ 2) * ENNReal.ofReal (4 * Real.pi * RR + 4 * Real.pi / 3 * RR) *
            volume (Metric.ball (0 : E3) RR) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          measure_ball_lt_top
  have hGG_int : Integrable (Function.uncurry GG) (volume.prod volume) :=
    ⟨hGG_meas, (hasFiniteIntegral_norm_iff (Function.uncurry GG)).1 <|
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => norm_nonneg _)).2 <|
        lt_of_le_of_lt (lintegral_mono hpointwise) hH_lt⟩
  have hL_eq : ∀ xx, ⟪biotSavart KK xx, LL xx⟫ = (4 * Real.pi)⁻¹ * ∫ yy, GG xx yy := by
    intro xx
    unfold biotSavart
    rw [real_inner_smul_left]
    congr 1
    have h : ⟪LL xx, ∫ yy, (‖xx - yy‖ ^ 3)⁻¹ • cross (KK yy) (xx - yy)⟫ =
        ∫ yy, (‖xx - yy‖ ^ 3)⁻¹ * ⟪LL xx, cross (KK yy) (xx - yy)⟫ := by
      simpa using
        ((innerSL ℝ (LL xx)).integral_comp_comm (biotSavart_bound hKm hR hK hKs xx).1).symm
    rw [real_inner_comm, h]
    congr 1
    funext yy
    rw [real_inner_comm]
  have hR_eq : ∀ yy, ⟪KK yy, biotSavart LL yy⟫ = (4 * Real.pi)⁻¹ * ∫ xx, GG xx yy := by
    intro yy
    unfold biotSavart
    rw [real_inner_smul_right]
    congr 1
    have h : ⟪KK yy, ∫ xx, (‖yy - xx‖ ^ 3)⁻¹ • cross (LL xx) (yy - xx)⟫ =
        ∫ xx, (‖yy - xx‖ ^ 3)⁻¹ * ⟪KK yy, cross (LL xx) (yy - xx)⟫ := by
      simpa using
        ((innerSL ℝ (KK yy)).integral_comp_comm (biotSavart_bound hLm hR hL hLs yy).1).symm
    rw [h]
    congr 1
    funext xx
    dsimp only [GG]
    rw [norm_sub_rev yy xx, inner_cross_eq, neg_sub]
  simp_rw [hL_eq, hR_eq]
  rw [integral_const_mul, integral_const_mul, integral_integral_swap hGG_int]

end DynamoLaws
