-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Riesz.Interpolation
public import DynamoLaws.Riesz.Talenti
public import DynamoLaws.Riesz.BiotSavart
public import DynamoLaws.Riesz.BiotSavartSymm

/-!
# The vector Biot–Savart operator between Lebesgue spaces

`‖T K‖_{L^q} ≤ S₃ ‖K‖_{L^p}` for `1/p - 1/q = 1/3`, `6/5 ≤ p ≤ 2`, in its bilinear form: the
endpoint `L² → L⁶` from the gradient bound and the Sobolev inequality, the dual endpoint from
symmetry, and complex interpolation between them.
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace Gradient

/-! ### Basic algebraic and analytic helpers -/

private lemma sobolevS3_pos : 0 < sobolevS3 := by
  unfold sobolevS3
  positivity

private lemma ofReal_norm_eq_en {E : Type*} [NormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  simp

private lemma norm_sq_e3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs]

private lemma norm_sq_e3_sum (x : E3) : ‖x‖ ^ 2 = ∑ i : Fin 3, x i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs]

private lemma inner_e3_eq (a b : E3) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

private lemma abs_coord_le_norm_e3 (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg x), norm_sq_e3_sum]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

private lemma basisVec_norm (i : Fin 3) : ‖basisVec i‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_e3]
  fin_cases i <;> simp [basisVec, Pi.single_apply]

private lemma basisVec_expand (w : E3) : w = ∑ p : Fin 3, w p • basisVec p := by
  ext i
  fin_cases i <;> simp [basisVec, Fin.sum_univ_three, Pi.single_apply]

private lemma cross_zero_left (b : E3) : cross 0 b = 0 := by
  ext i
  fin_cases i <;> simp [cross]

private lemma cross_add_left (a1 a2 b : E3) : cross (a1 + a2) b = cross a1 b + cross a2 b := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private lemma cross_sub_left (a1 a2 b : E3) : cross (a1 - a2) b = cross a1 b - cross a2 b := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private lemma cross_smul_left (c : ℝ) (a b : E3) : cross (c • a) b = c • cross a b := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private lemma norm_cross_le (a b : E3) : ‖cross a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hsq : ‖cross a b‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, norm_sq_e3, norm_sq_e3, norm_sq_e3]
    simp [cross]
    nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ ‖a‖ * ‖b‖)]
  exact Real.sqrt_le_sqrt hsq

private lemma norm_biotSavart_integrand_le (v d : E3) :
    ‖(‖d‖ ^ 3)⁻¹ • cross v d‖ ≤ (‖d‖ ^ 2)⁻¹ * ‖v‖ := by
  by_cases hd : d = 0
  · subst hd
    simp
  · have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (‖d‖ ^ 3)⁻¹ * ‖cross v d‖
        ≤ (‖d‖ ^ 3)⁻¹ * (‖v‖ * ‖d‖) := by gcongr; exact norm_cross_le v d
      _ = (‖d‖ ^ 2)⁻¹ * ‖v‖ := by field_simp

private lemma biotSavart_zero (x : E3) : biotSavart (0 : E3 → E3) x = 0 := by
  simp [biotSavart, cross_zero_left]

private lemma biotSavart_add {K1 K2 : E3 → E3} {x : E3}
    (h1 : Integrable (fun y => (‖x - y‖ ^ 3)⁻¹ • cross (K1 y) (x - y)) volume)
    (h2 : Integrable (fun y => (‖x - y‖ ^ 3)⁻¹ • cross (K2 y) (x - y)) volume) :
    biotSavart (fun y => K1 y + K2 y) x = biotSavart K1 x + biotSavart K2 x := by
  simp only [biotSavart, cross_add_left, smul_add]
  rw [integral_add h1 h2, smul_add]

private lemma biotSavart_sub {K1 K2 : E3 → E3} {x : E3}
    (h1 : Integrable (fun y => (‖x - y‖ ^ 3)⁻¹ • cross (K1 y) (x - y)) volume)
    (h2 : Integrable (fun y => (‖x - y‖ ^ 3)⁻¹ • cross (K2 y) (x - y)) volume) :
    biotSavart (fun y => K1 y - K2 y) x = biotSavart K1 x - biotSavart K2 x := by
  simp only [biotSavart, cross_sub_left, smul_sub]
  rw [integral_sub h1 h2, smul_sub]

private lemma biotSavart_smul (c : ℝ) (K : E3 → E3) (x : E3) :
    biotSavart (fun y => c • K y) x = c • biotSavart K x := by
  have heq : (fun y => (‖x - y‖ ^ 3)⁻¹ • cross (c • K y) (x - y)) =
      fun y => c • ((‖x - y‖ ^ 3)⁻¹ • cross (K y) (x - y)) := by
    funext y
    rw [cross_smul_left, smul_comm]
  unfold biotSavart
  rw [heq, integral_smul, smul_comm]

private lemma biotSavart_congr_ae {K1 K2 : E3 → E3} (h : K1 =ᵐ[volume] K2) (x : E3) :
    biotSavart K1 x = biotSavart K2 x := by
  unfold biotSavart
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

private lemma biotSavart_finsetSum {ι : Type*} (s : Finset ι) {K : ι → E3 → E3} {x : E3}
    (hint : ∀ i ∈ s, Integrable (fun y => (‖x - y‖ ^ 3)⁻¹ • cross (K i y) (x - y)) volume) :
    Integrable (fun y => (‖x - y‖ ^ 3)⁻¹ • cross (∑ i ∈ s, K i y) (x - y)) volume ∧
    biotSavart (fun y => ∑ i ∈ s, K i y) x = ∑ i ∈ s, biotSavart (K i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simp [cross_zero_left, integrable_zero]
    · simp [biotSavart, cross_zero_left]
  | @insert a s ha ih =>
    have hfa := hint a (Finset.mem_insert_self a s)
    have ⟨hfs_int, hfs_eq⟩ := ih (fun i hi => hint i (Finset.mem_insert_of_mem hi))
    refine ⟨?_, ?_⟩
    · have heq : (fun y => (‖x - y‖ ^ 3)⁻¹ • cross (∑ i ∈ insert a s, K i y) (x - y)) =
          fun y => (‖x - y‖ ^ 3)⁻¹ • cross (K a y) (x - y) +
            (‖x - y‖ ^ 3)⁻¹ • cross (∑ i ∈ s, K i y) (x - y) := by
        ext y
        rw [Finset.sum_insert ha, cross_add_left, smul_add]
      rw [heq]
      exact hfa.add hfs_int
    · have hsum : (fun y => ∑ i ∈ insert a s, K i y) =
          fun y => K a y + ∑ i ∈ s, K i y := by
        funext y
        rw [Finset.sum_insert ha]
      rw [hsum, biotSavart_add hfa hfs_int, hfs_eq, Finset.sum_insert ha]

private lemma integrable_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x => ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) volume := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa (integrable_sum s hfs), ih hfs]

private lemma lintegral_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫⁻ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma integrable_ball_indicator_const (R c : ℝ) :
    Integrable ((Metric.ball (0 : E3) R).indicator (fun _ => c)) volume := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact (integrable_indicator_iff measurableSet_ball).mpr (integrable_const c)

private lemma integrable_of_bdd_supp {f : E3 → ℝ} (hm : AEStronglyMeasurable f volume)
    {C R : ℝ} (hC : ∀ xx, ‖f xx‖ ≤ C) (hs : ∀ xx, R ≤ ‖xx‖ → f xx = 0) :
    Integrable f volume := by
  refine (integrable_ball_indicator_const R (max C 0)).mono' hm (ae_of_all _ fun xx => ?_)
  by_cases hx : xx ∈ Metric.ball (0 : E3) R
  · simp only [Set.indicator_of_mem hx]
    exact (hC xx).trans (le_max_left C 0)
  · simp only [Set.indicator_of_notMem hx]
    have hR : R ≤ ‖xx‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [hs xx hR, norm_zero]

/-! ### `eLpNorm` and Hölder helpers -/

private lemma eLpNorm_ofReal_eq {E : Type*} [NormedAddCommGroup E] {g : E3 → E}
    (hg : AEStronglyMeasurable g volume) {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) volume = (∫⁻ xx, (ENNReal.ofReal ‖g xx‖) ^ p) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top]
  · simp only [eLpNorm', ENNReal.toReal_ofReal hp.le]
    congr 1
    refine lintegral_congr fun xx => ?_
    rw [ofReal_norm_eq_en]
  · exact hg

private lemma eLpNorm_two_eq {E : Type*} [NormedAddCommGroup E] {g : E3 → E}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 2 volume = (∫⁻ xx, (ENNReal.ofReal ‖g xx‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  simpa using eLpNorm_ofReal_eq hg (by norm_num : (0 : ℝ) < 2)

private lemma eLpNorm_six_eq {E : Type*} [NormedAddCommGroup E] {g : E3 → E}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 6 volume = (∫⁻ xx, (ENNReal.ofReal ‖g xx‖) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
  simpa using eLpNorm_ofReal_eq hg (by norm_num : (0 : ℝ) < 6)

private lemma eLpNorm_ofReal_rpow_eq_lintegral {E : Type*} [NormedAddCommGroup E] {g : E3 → E}
    (hg : AEStronglyMeasurable g volume) {p : ℝ} (hp : 0 < p) :
    (eLpNorm g (ENNReal.ofReal p) volume) ^ p = ∫⁻ xx, (ENNReal.ofReal ‖g xx‖) ^ p := by
  rw [eLpNorm_ofReal_eq hg hp, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

private lemma eLpNorm_ofReal_mono {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E3 → E} {g : E3 → F}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    {p : ℝ} (hp : 0 < p) (h : ∀ xx, ‖f xx‖ ≤ ‖g xx‖) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ eLpNorm g (ENNReal.ofReal p) volume := by
  rw [eLpNorm_ofReal_eq hf hp, eLpNorm_ofReal_eq hg hp]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun xx => ?_) (by positivity)
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h xx)) hp.le

private lemma eLpNorm_two_mono {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E3 → E} {g : E3 → F}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (h : ∀ xx, ‖f xx‖ ≤ ‖g xx‖) :
    eLpNorm f 2 volume ≤ eLpNorm g 2 volume := by
  simpa using eLpNorm_ofReal_mono hf hg (by norm_num : (0 : ℝ) < 2) h

private lemma eLpNorm_two_sq {E : Type*} [NormedAddCommGroup E] {g : E3 → E}
    (hg : MemLp g 2 volume) :
    (eLpNorm g 2 volume) ^ 2 = ENNReal.ofReal (∫ xx, ‖g xx‖ ^ 2) := by
  rw [eLpNorm_two_eq hg.aestronglyMeasurable, ← ENNReal.rpow_natCast,
    show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num,
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  rw [ofReal_integral_eq_lintegral_ofReal hg.norm.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  refine lintegral_congr fun xx => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg (g xx)), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast]

private lemma ennreal_le_of_sq_le_sq {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have h' : (a ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ (b ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast]
    exact h
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_one] at h'

private lemma ennreal_le_of_rpow_le_rpow {a b : ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (h : a ^ p ≤ b ^ p) : a ≤ b := by
  have h' := ENNReal.rpow_le_rpow h (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at h'

private lemma eLpNorm_of_bdd_supp {E : Type*} [NormedAddCommGroup E] {g : E3 → E}
    (hm : AEStronglyMeasurable g volume) {C R p : ℝ} (hp : 0 < p)
    (hC : ∀ xx, ‖g xx‖ ≤ C) (hs : ∀ xx, R ≤ ‖xx‖ → g xx = 0) :
    Integrable (fun xx => ‖g xx‖ ^ p) volume ∧
    eLpNorm g (ENNReal.ofReal p) volume = ENNReal.ofReal ((∫ xx, ‖g xx‖ ^ p) ^ (1 / p)) := by
  have hmeas : AEStronglyMeasurable (fun xx => ‖g xx‖ ^ p) volume :=
    (hm.norm.aemeasurable.pow_const p).aestronglyMeasurable
  have hint : Integrable (fun xx => ‖g xx‖ ^ p) volume := by
    refine integrable_of_bdd_supp hmeas (C := (max C 0) ^ p) (R := R) (fun xx => ?_) (fun xx hx => ?_)
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (g xx)) _)]
      exact Real.rpow_le_rpow (norm_nonneg (g xx)) ((hC xx).trans (le_max_left C 0)) hp.le
    · rw [hs xx hx, norm_zero, Real.zero_rpow hp.ne']
  refine ⟨hint, ?_⟩
  rw [eLpNorm_ofReal_eq hm hp]
  have hlint : ∫⁻ xx, (ENNReal.ofReal ‖g xx‖) ^ p = ENNReal.ofReal (∫ xx, ‖g xx‖ ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun xx => Real.rpow_nonneg (norm_nonneg (g xx)) _)]
    refine lintegral_congr fun xx => ?_
    exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (g xx)) hp.le
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun xx => Real.rpow_nonneg (norm_nonneg (g xx)) _) (by positivity)]

private lemma memLp_of_bdd_supp {E : Type*} [NormedAddCommGroup E] {g : E3 → E}
    (hm : AEStronglyMeasurable g volume) {C R : ℝ}
    (hC : ∀ xx, ‖g xx‖ ≤ C) (hs : ∀ xx, R ≤ ‖xx‖ → g xx = 0) :
    MemLp g 2 volume := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hconst : MemLp (fun _ : E3 => max C 0) 2 (volume.restrict (Metric.ball (0 : E3) R)) :=
    memLp_const (max C 0)
  have hms : MeasurableSet (Metric.ball (0 : E3) R) := measurableSet_ball
  have hball : MemLp ((Metric.ball (0 : E3) R).indicator (fun _ => max C 0)) 2 volume :=
    (memLp_indicator_iff_restrict hms.nullMeasurableSet).mpr hconst
  refine hball.mono' hm (ae_of_all _ fun xx => ?_)
  by_cases hx : xx ∈ Metric.ball (0 : E3) R
  · simp only [Set.indicator_of_mem hx]
    exact (hC xx).trans (le_max_left C 0)
  · simp only [Set.indicator_of_notMem hx]
    have hR : R ≤ ‖xx‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [hs xx hR, norm_zero]

private lemma young_6_65 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ≤ (1 / 6 : ℝ) * x ^ 6 + (5 / 6 : ℝ) * y ^ (6 / 5 : ℝ) := by
  set z : ℝ := y ^ (1 / 5 : ℝ)
  have hz : 0 ≤ z := Real.rpow_nonneg hy _
  have hz5 : z ^ 5 = y := by
    rw [← Real.rpow_natCast, show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num,
      ← Real.rpow_mul hy, show (1 / 5 : ℝ) * 5 = 1 by norm_num, Real.rpow_one]
  have hz6 : z ^ 6 = y ^ (6 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, show ((6 : ℕ) : ℝ) = (6 : ℝ) by norm_num,
      ← Real.rpow_mul hy, show (1 / 5 : ℝ) * 6 = 6 / 5 by norm_num]
  rw [← hz6, ← hz5]
  have hdiff : (1 / 6 : ℝ) * x ^ 6 + (5 / 6 : ℝ) * z ^ 6 - x * z ^ 5 =
      (1 / 6 : ℝ) * (x - z) ^ 2 *
        (x ^ 4 + 2 * x ^ 3 * z + 3 * x ^ 2 * z ^ 2 + 4 * x * z ^ 3 + 5 * z ^ 4) := by ring
  have hnn : 0 ≤ (1 / 6 : ℝ) * (x - z) ^ 2 *
      (x ^ 4 + 2 * x ^ 3 * z + 3 * x ^ 2 * z ^ 2 + 4 * x * z ^ 3 + 5 * z ^ 4) := by positivity
  linarith

private lemma lintegral_mul_le_L6_mul_L65 {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E3 → E} {g : E3 → F}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    ∫⁻ xx, ENNReal.ofReal ‖f xx‖ * ENNReal.ofReal ‖g xx‖
      ≤ eLpNorm f 6 volume * eLpNorm g (ENNReal.ofReal (6 / 5)) volume := by
  set A := eLpNorm f 6 volume
  set B := eLpNorm g (ENNReal.ofReal (6 / 5)) volume
  have hA6 : ∫⁻ xx, (ENNReal.ofReal ‖f xx‖) ^ (6 : ℝ) = A ^ (6 : ℝ) := by
    have := eLpNorm_ofReal_rpow_eq_lintegral hf (by norm_num : (0 : ℝ) < 6)
    simpa [A] using this.symm
  have hB65 : ∫⁻ xx, (ENNReal.ofReal ‖g xx‖) ^ (6 / 5 : ℝ) = B ^ (6 / 5 : ℝ) :=
    (eLpNorm_ofReal_rpow_eq_lintegral hg (by norm_num : (0 : ℝ) < 6 / 5)).symm
  have hf_am : AEMeasurable (fun xx => (ENNReal.ofReal ‖f xx‖) ^ (6 : ℝ)) volume :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (ENNReal.measurable_ofReal.comp_aemeasurable hf.norm.aemeasurable)
  have hg_am : AEMeasurable (fun xx => (ENNReal.ofReal ‖g xx‖) ^ (6 / 5 : ℝ)) volume :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (ENNReal.measurable_ofReal.comp_aemeasurable hg.norm.aemeasurable)
  by_cases hA0 : A = 0
  · have hzero : ∫⁻ xx, (ENNReal.ofReal ‖f xx‖) ^ (6 : ℝ) = 0 := by
      rw [hA6, hA0, ENNReal.zero_rpow_of_pos (by norm_num)]
    have hae : (fun xx => (ENNReal.ofReal ‖f xx‖) ^ (6 : ℝ)) =ᵐ[volume] 0 :=
      (lintegral_eq_zero_iff' hf_am).mp hzero
    have hmul0 : (fun xx => ENNReal.ofReal ‖f xx‖ * ENNReal.ofReal ‖g xx‖) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [hae] with xx hxx
      have hfx : ENNReal.ofReal ‖f xx‖ = 0 := by
        by_contra hne
        have hpos : (0 : ℝ≥0∞) < (ENNReal.ofReal ‖f xx‖) ^ (6 : ℝ) :=
          ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hne) (by norm_num)
        exact hpos.ne' hxx
      simp [hfx]
    rw [lintegral_congr_ae hmul0, lintegral_zero]
    exact zero_le
  by_cases hB0 : B = 0
  · have hzero : ∫⁻ xx, (ENNReal.ofReal ‖g xx‖) ^ (6 / 5 : ℝ) = 0 := by
      rw [hB65, hB0, ENNReal.zero_rpow_of_pos (by norm_num)]
    have hae : (fun xx => (ENNReal.ofReal ‖g xx‖) ^ (6 / 5 : ℝ)) =ᵐ[volume] 0 :=
      (lintegral_eq_zero_iff' hg_am).mp hzero
    have hmul0 : (fun xx => ENNReal.ofReal ‖f xx‖ * ENNReal.ofReal ‖g xx‖) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [hae] with xx hxx
      have hgx : ENNReal.ofReal ‖g xx‖ = 0 := by
        by_contra hne
        have hpos : (0 : ℝ≥0∞) < (ENNReal.ofReal ‖g xx‖) ^ (6 / 5 : ℝ) :=
          ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hne) (by norm_num)
        exact hpos.ne' hxx
      simp [hgx]
    rw [lintegral_congr_ae hmul0, lintegral_zero]
    exact zero_le
  by_cases hAt : A = ⊤
  · rw [hAt, ENNReal.top_mul hB0]
    exact le_top
  by_cases hBt : B = ⊤
  · rw [hBt, ENNReal.mul_top hA0]
    exact le_top
  set Ar := A.toReal
  set Br := B.toReal
  have hAr : 0 < Ar := ENNReal.toReal_pos hA0 hAt
  have hBr : 0 < Br := ENNReal.toReal_pos hB0 hBt
  have hAr_eq : ENNReal.ofReal Ar = A := ENNReal.ofReal_toReal hAt
  have hBr_eq : ENNReal.ofReal Br = B := ENNReal.ofReal_toReal hBt
  have hpt : ∀ xx, ENNReal.ofReal ‖f xx‖ * ENNReal.ofReal ‖g xx‖ ≤
      (A * B) *
        (ENNReal.ofReal ((1 / 6 : ℝ) * (Ar ^ 6)⁻¹) * (ENNReal.ofReal ‖f xx‖) ^ (6 : ℝ) +
         ENNReal.ofReal ((5 / 6 : ℝ) * (Br ^ (6 / 5 : ℝ))⁻¹) *
           (ENNReal.ofReal ‖g xx‖) ^ (6 / 5 : ℝ)) := by
    intro xx
    have hreal : ‖f xx‖ * ‖g xx‖ ≤
        Ar * Br * ((1 / 6 : ℝ) * (Ar ^ 6)⁻¹ * ‖f xx‖ ^ 6 +
          (5 / 6 : ℝ) * (Br ^ (6 / 5 : ℝ))⁻¹ * ‖g xx‖ ^ (6 / 5 : ℝ)) := by
      have hy := young_6_65 (div_nonneg (norm_nonneg (f xx)) hAr.le)
        (div_nonneg (norm_nonneg (g xx)) hBr.le)
      have h1 : (‖f xx‖ / Ar) ^ 6 = (Ar ^ 6)⁻¹ * ‖f xx‖ ^ 6 := by
        rw [div_pow, div_eq_inv_mul]
      have h2 : (‖g xx‖ / Br) ^ (6 / 5 : ℝ) = (Br ^ (6 / 5 : ℝ))⁻¹ * ‖g xx‖ ^ (6 / 5 : ℝ) := by
        rw [Real.div_rpow (norm_nonneg _) hBr.le, div_eq_inv_mul]
      have h3 : ‖f xx‖ * ‖g xx‖ = Ar * Br * ((‖f xx‖ / Ar) * (‖g xx‖ / Br)) := by
        field_simp
      rw [h3]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa only [h1, h2, mul_assoc] using hy
    rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    calc ENNReal.ofReal (‖f xx‖ * ‖g xx‖)
        ≤ ENNReal.ofReal (Ar * Br * ((1 / 6 : ℝ) * (Ar ^ 6)⁻¹ * ‖f xx‖ ^ 6 +
            (5 / 6 : ℝ) * (Br ^ (6 / 5 : ℝ))⁻¹ * ‖g xx‖ ^ (6 / 5 : ℝ))) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = (A * B) * (ENNReal.ofReal ((1 / 6 : ℝ) * (Ar ^ 6)⁻¹) * (ENNReal.ofReal ‖f xx‖) ^ (6 : ℝ) +
            ENNReal.ofReal ((5 / 6 : ℝ) * (Br ^ (6 / 5 : ℝ))⁻¹) *
              (ENNReal.ofReal ‖g xx‖) ^ (6 / 5 : ℝ)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hAr.le, hAr_eq, hBr_eq,
            ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          congr 1
          · have h6 : (ENNReal.ofReal ‖f xx‖) ^ (6 : ℝ) = ENNReal.ofReal (‖f xx‖ ^ 6) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f xx)) (by norm_num : (0 : ℝ) ≤ 6),
                show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            rw [ENNReal.ofReal_mul (by positivity), h6]
          · rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (g xx)) (by norm_num)]
  have hAB_ne : A * B ≠ ⊤ := ENNReal.mul_ne_top hAt hBt
  calc ∫⁻ xx, ENNReal.ofReal ‖f xx‖ * ENNReal.ofReal ‖g xx‖
      ≤ ∫⁻ xx, (A * B) *
          (ENNReal.ofReal ((1 / 6 : ℝ) * (Ar ^ 6)⁻¹) * (ENNReal.ofReal ‖f xx‖) ^ (6 : ℝ) +
           ENNReal.ofReal ((5 / 6 : ℝ) * (Br ^ (6 / 5 : ℝ))⁻¹) *
             (ENNReal.ofReal ‖g xx‖) ^ (6 / 5 : ℝ)) := lintegral_mono hpt
    _ = (A * B) *
          (∫⁻ xx, ENNReal.ofReal ((1 / 6 : ℝ) * (Ar ^ 6)⁻¹) * (ENNReal.ofReal ‖f xx‖) ^ (6 : ℝ) +
           ENNReal.ofReal ((5 / 6 : ℝ) * (Br ^ (6 / 5 : ℝ))⁻¹) *
             (ENNReal.ofReal ‖g xx‖) ^ (6 / 5 : ℝ)) := lintegral_const_mul' (A * B) _ hAB_ne
    _ = (A * B) *
          (ENNReal.ofReal ((1 / 6 : ℝ) * (Ar ^ 6)⁻¹) * A ^ (6 : ℝ) +
           ENNReal.ofReal ((5 / 6 : ℝ) * (Br ^ (6 / 5 : ℝ))⁻¹) * B ^ (6 / 5 : ℝ)) := by
          rw [lintegral_add_left' (hf_am.const_mul _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hA6, hB65]
    _ = (A * B) * 1 := by
          congr 1
          rw [← hAr_eq, ← hBr_eq,
            ENNReal.ofReal_rpow_of_nonneg hAr.le (by norm_num : (0 : ℝ) ≤ 6),
            ENNReal.ofReal_rpow_of_nonneg hBr.le (by norm_num : (0 : ℝ) ≤ 6 / 5),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          have hsum : (1 / 6 : ℝ) * (Ar ^ 6)⁻¹ * Ar ^ (6 : ℝ) +
              (5 / 6 : ℝ) * (Br ^ (6 / 5 : ℝ))⁻¹ * Br ^ (6 / 5 : ℝ) = 1 := by
            have hAr6_eq : Ar ^ (6 : ℝ) = Ar ^ 6 := by
              rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            rw [hAr6_eq]
            have hAr6 : Ar ^ 6 ≠ 0 := by positivity
            have hBr65 : Br ^ (6 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hBr _).ne'
            field_simp
            ring
          rw [hsum, ENNReal.ofReal_one]
    _ = A * B := mul_one _

/-! ### Part 1: Endpoint `L² → L⁶` bound for a pair of fields -/

private lemma sqrt_add_sq_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ x + y := by
  rw [← Real.sqrt_sq (by linarith : 0 ≤ x + y)]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma sqrt_norm_sq_add_triangle (a b c d : E3) :
    Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤
      Real.sqrt (‖c‖ ^ 2 + ‖d‖ ^ 2) + (‖a - c‖ + ‖b - d‖) := by
  have ha : ‖a‖ ≤ ‖c‖ + ‖a - c‖ := by
    calc ‖a‖ = ‖c + (a - c)‖ := by rw [add_sub_cancel]
      _ ≤ ‖c‖ + ‖a - c‖ := norm_add_le c (a - c)
  have hb : ‖b‖ ≤ ‖d‖ + ‖b - d‖ := by
    calc ‖b‖ = ‖d + (b - d)‖ := by rw [add_sub_cancel]
      _ ≤ ‖d‖ + ‖b - d‖ := norm_add_le d (b - d)
  have hcs : ‖c‖ * ‖a - c‖ + ‖d‖ * ‖b - d‖ ≤
      Real.sqrt (‖c‖ ^ 2 + ‖d‖ ^ 2) * Real.sqrt (‖a - c‖ ^ 2 + ‖b - d‖ ^ 2) := by
    have h1 : 0 ≤ ‖c‖ * ‖a - c‖ + ‖d‖ * ‖b - d‖ := by positivity
    rw [← Real.sqrt_sq h1, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (‖c‖ * ‖b - d‖ - ‖d‖ * ‖a - c‖)])
  have hsq : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤
      (Real.sqrt (‖c‖ ^ 2 + ‖d‖ ^ 2) + Real.sqrt (‖a - c‖ ^ 2 + ‖b - d‖ ^ 2)) ^ 2 := by
    have h2 : ‖a‖ ^ 2 ≤ (‖c‖ + ‖a - c‖) ^ 2 := by nlinarith [norm_nonneg a]
    have h3 : ‖b‖ ^ 2 ≤ (‖d‖ + ‖b - d‖) ^ 2 := by nlinarith [norm_nonneg b]
    have hsc : Real.sqrt (‖c‖ ^ 2 + ‖d‖ ^ 2) ^ 2 = ‖c‖ ^ 2 + ‖d‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hsd : Real.sqrt (‖a - c‖ ^ 2 + ‖b - d‖ ^ 2) ^ 2 = ‖a - c‖ ^ 2 + ‖b - d‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith
  have hstep : Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤
      Real.sqrt (‖c‖ ^ 2 + ‖d‖ ^ 2) + Real.sqrt (‖a - c‖ ^ 2 + ‖b - d‖ ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (‖c‖ ^ 2 + ‖d‖ ^ 2) +
      Real.sqrt (‖a - c‖ ^ 2 + ‖b - d‖ ^ 2))]
    exact Real.sqrt_le_sqrt hsq
  linarith [sqrt_add_sq_le_add (norm_nonneg (a - c)) (norm_nonneg (b - d))]

private lemma memLp_sqrt_norm_sq_add {K1 K2 : E3 → E3} (h1 : MemLp K1 2 volume)
    (h2 : MemLp K2 2 volume) :
    MemLp (fun xx => Real.sqrt (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2)) 2 volume := by
  have hm : AEStronglyMeasurable (fun xx => Real.sqrt (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2)) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      ((h1.aestronglyMeasurable.norm.pow 2).add (h2.aestronglyMeasurable.norm.pow 2))
  have hsum : MemLp (fun xx => ‖K1 xx‖ + ‖K2 xx‖) 2 volume :=
    show MemLp ((fun xx => ‖K1 xx‖) + (fun xx => ‖K2 xx‖)) 2 volume from h1.norm.add h2.norm
  refine hsum.mono' hm (ae_of_all _ fun xx => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_add_sq_le_add (norm_nonneg (K1 xx)) (norm_nonneg (K2 xx))

private lemma biotSavart_endpoint_pair_smooth (hT : TalentiInequality) {K1 K2 : E3 → E3}
    (hK1 : ContDiff ℝ ∞ K1) (hc1 : HasCompactSupport K1) (h1 : MemLp K1 2 volume)
    (hK2 : ContDiff ℝ ∞ K2) (hc2 : HasCompactSupport K2) (h2 : MemLp K2 2 volume) :
    eLpNorm (fun xx => Real.sqrt (‖biotSavart K1 xx‖ ^ 2 + ‖biotSavart K2 xx‖ ^ 2)) 6 volume
      ≤ ENNReal.ofReal sobolevS3
        * eLpNorm (fun xx => Real.sqrt (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2)) 2 volume := by
  let ff : Fin 3 ⊕ Fin 3 → E3 → ℝ :=
    Sum.elim (fun ii xx => biotSavart K1 xx ii) (fun ii xx => biotSavart K2 xx ii)
  have hf : ∀ jj, ContDiff ℝ 1 (ff jj) := by
    rintro (ii | ii)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) ii).contDiff.comp (contDiff_biotSavart hK1 hc1)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) ii).contDiff.comp (contDiff_biotSavart hK2 hc2)
  have h6 : ∀ jj, MemLp (ff jj) 6 volume := by
    rintro (ii | ii)
    · exact memLp_six_biotSavart hK1 hc1 ii
    · exact memLp_six_biotSavart hK2 hc2 ii
  have h2g : ∀ jj, MemLp (∇ (ff jj)) 2 volume := by
    rintro (ii | ii)
    · exact memLp_two_gradient_biotSavart hK1 hc1 ii
    · exact memLp_two_gradient_biotSavart hK2 hc2 ii
  have htal := talenti_family hT hf h6 h2g
  have hlhs : (fun xx => Real.sqrt (∑ jj, ff jj xx ^ 2)) =
      fun xx => Real.sqrt (‖biotSavart K1 xx‖ ^ 2 + ‖biotSavart K2 xx‖ ^ 2) := by
    ext xx
    congr 1
    rw [Fintype.sum_sum_type]
    simp only [ff, Sum.elim_inl, Sum.elim_inr, ← norm_sq_e3_sum]
  rw [hlhs] at htal
  have hrhs_sum : ∑ jj, (eLpNorm (∇ (ff jj)) 2 volume) ^ 2 ≤
      (eLpNorm (fun xx => Real.sqrt (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2)) 2 volume) ^ 2 := by
    rw [Fintype.sum_sum_type]
    simp only [ff, Sum.elim_inl, Sum.elim_inr]
    have hsq1 : ∑ ii : Fin 3, (eLpNorm (∇ (fun xx => biotSavart K1 xx ii)) 2 volume) ^ 2 =
        ENNReal.ofReal (∑ ii : Fin 3, ∫ xx, ‖∇ (fun yy => biotSavart K1 yy ii) xx‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun ii _ => ?_
      exact eLpNorm_two_sq (memLp_two_gradient_biotSavart hK1 hc1 ii)
    have hsq2 : ∑ ii : Fin 3, (eLpNorm (∇ (fun xx => biotSavart K2 xx ii)) 2 volume) ^ 2 =
        ENNReal.ofReal (∑ ii : Fin 3, ∫ xx, ‖∇ (fun yy => biotSavart K2 yy ii) xx‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun ii _ => ?_
      exact eLpNorm_two_sq (memLp_two_gradient_biotSavart hK2 hc2 ii)
    rw [hsq1, hsq2, ← ENNReal.ofReal_add
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
    have hle : (∑ ii : Fin 3, ∫ xx, ‖∇ (fun yy => biotSavart K1 yy ii) xx‖ ^ 2) +
        (∑ ii : Fin 3, ∫ xx, ‖∇ (fun yy => biotSavart K2 yy ii) xx‖ ^ 2) ≤
        ∫ xx, ‖Real.sqrt (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2)‖ ^ 2 := by
      calc (∑ ii : Fin 3, ∫ xx, ‖∇ (fun yy => biotSavart K1 yy ii) xx‖ ^ 2) +
            (∑ ii : Fin 3, ∫ xx, ‖∇ (fun yy => biotSavart K2 yy ii) xx‖ ^ 2)
          ≤ (∫ xx, ‖K1 xx‖ ^ 2) + ∫ xx, ‖K2 xx‖ ^ 2 :=
            add_le_add (gradient_biotSavart_le hK1 hc1) (gradient_biotSavart_le hK2 hc2)
        _ = ∫ xx, (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2) :=
            (integral_add h1.norm.integrable_sq h2.norm.integrable_sq).symm
        _ = ∫ xx, ‖Real.sqrt (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2)‖ ^ 2 := by
            refine integral_congr_ae (ae_of_all _ fun xx => ?_)
            dsimp only
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    calc ENNReal.ofReal ((∑ ii : Fin 3, ∫ xx, ‖∇ (fun yy => biotSavart K1 yy ii) xx‖ ^ 2) +
            ∑ ii : Fin 3, ∫ xx, ‖∇ (fun yy => biotSavart K2 yy ii) xx‖ ^ 2)
        ≤ ENNReal.ofReal (∫ xx, ‖Real.sqrt (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2)‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal hle
      _ = (eLpNorm (fun xx => Real.sqrt (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2)) 2 volume) ^ 2 :=
          (eLpNorm_two_sq (memLp_sqrt_norm_sq_add h1 h2)).symm
  refine ennreal_le_of_sq_le_sq ?_
  calc (eLpNorm (fun xx => Real.sqrt (‖biotSavart K1 xx‖ ^ 2 + ‖biotSavart K2 xx‖ ^ 2)) 6 volume) ^ 2
      ≤ ENNReal.ofReal (sobolevS3 ^ 2) * ∑ jj, (eLpNorm (∇ (ff jj)) 2 volume) ^ 2 := htal
    _ ≤ ENNReal.ofReal (sobolevS3 ^ 2) *
          (eLpNorm (fun xx => Real.sqrt (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2)) 2 volume) ^ 2 := by gcongr
    _ = (ENNReal.ofReal sobolevS3 *
          eLpNorm (fun xx => Real.sqrt (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2)) 2 volume) ^ 2 := by
          rw [ENNReal.ofReal_pow sobolevS3_pos.le, mul_pow]

/-- Smooth compactly supported `L²` approximation supported in the ball of radius `2 * RR`. -/
private lemma exists_smooth_approx_L2 {KK : E3 → E3} (hK : MemLp KK 2 volume) {RR : ℝ} (hR : 0 < RR)
    (hs : ∀ xx, RR ≤ ‖xx‖ → KK xx = 0) {eps : ℝ≥0∞} (heps : eps ≠ 0) :
    ∃ GG : E3 → E3, ContDiff ℝ ∞ GG ∧ HasCompactSupport GG ∧
      (∀ xx, 2 * RR ≤ ‖xx‖ → GG xx = 0) ∧ eLpNorm (fun xx => GG xx - KK xx) 2 volume ≤ eps := by
  set e2 : ℝ≥0∞ := min (eps / 2) 1
  have he2_pos : 0 < e2 := lt_min (ENNReal.div_pos heps (by simp)) zero_lt_one
  have he2_ne0 : e2 ≠ 0 := he2_pos.ne'
  have he2_ne_top : e2 ≠ ⊤ := ne_top_of_le_ne_top (by simp) (min_le_right _ _)
  have he2_add : e2 + e2 ≤ eps :=
    (add_le_add (min_le_left _ _) (min_le_left _ _)).trans (ENNReal.add_halves eps).le
  obtain ⟨g, hg_cs, hg_err, hg_cont, _⟩ :=
    hK.exists_hasCompactSupport_eLpNorm_sub_le (by simp : (2 : ℝ≥0∞) ≠ ⊤) he2_ne0
  obtain ⟨Cg, hCg⟩ := IsCompact.exists_bound_of_continuousOn hg_cs hg_cont.continuousOn
  set C : ℝ := max Cg 0
  have hg_bdd : ∀ y : E3, ‖g y‖ ≤ C := fun y => by
    by_cases hy : y ∈ tsupport g
    · exact (hCg y hy).trans (le_max_left Cg 0)
    · have h0 : g y = 0 := by
        by_contra hne
        exact hy (subset_closure hne)
      rw [h0, norm_zero]
      exact le_max_right Cg 0
  let χ : ContDiffBump (0 : E3) := ⟨RR, 2 * RR, hR, by linarith⟩
  have hχ_nn : ∀ x, 0 ≤ χ x := fun _ => χ.nonneg
  have hχ_le : ∀ x, χ x ≤ 1 := fun _ => χ.le_one
  let φ : ℕ → ContDiffBump (0 : E3) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact one_div_lt_one_div_of_lt hn (by linarith)⟩
  have hφ_lim : Tendsto (fun n => (φ n).rOut) atTop (nhds 0) := by
    have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [φ, one_div] using h
  let Gn : ℕ → E3 → E3 := fun n =>
    MeasureTheory.convolution ((φ n).normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hphi_cd : ∀ n, ContDiff ℝ ∞ ((φ n).normed volume) := fun n => (φ n).contDiff_normed
  have hphi_nn : ∀ n t, 0 ≤ (φ n).normed volume t := fun n => (φ n).nonneg_normed
  have hphi_cs : ∀ n, HasCompactSupport ((φ n).normed volume) := fun n => by
    change IsCompact (closure (Function.support ((φ n).normed volume)))
    refine (isCompact_closedBall (0 : E3) (φ n).rOut).of_isClosed_subset isClosed_closure ?_
    rw [(φ n).support_normed_eq]
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hGn_cd : ∀ n, ContDiff ℝ ∞ (Gn n) := fun n =>
    HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hphi_cs n) (hphi_cd n) hg_cont.locallyIntegrable
  have hphi_int : ∀ n, Integrable ((φ n).normed volume) volume := fun n => by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E3) (φ n).rOut).exists_bound_of_continuousOn
      (hphi_cd n).continuous.continuousOn
    refine integrable_of_bdd_supp (hphi_cd n).continuous.aestronglyMeasurable
      (C := max B 0) (R := (φ n).rOut) (fun y => ?_) (fun y hy => ?_)
    · by_cases h : y ∈ Metric.closedBall (0 : E3) (φ n).rOut
      · exact (hB y h).trans (le_max_left B 0)
      · have hnot : y ∉ Function.support ((φ n).normed volume) := by
          rw [(φ n).support_normed_eq]
          exact fun hm => h (Metric.ball_subset_closedBall hm)
        rw [Function.notMem_support.mp hnot, norm_zero]
        exact le_max_right B 0
    · have hnot : y ∉ Function.support ((φ n).normed volume) := by
        rw [(φ n).support_normed_eq]
        simpa [Metric.mem_ball, dist_zero_right] using hy
      exact Function.notMem_support.mp hnot
  have hGn_bdd : ∀ n x, ‖Gn n x‖ ≤ C := fun n x => by
    have hsm : AEStronglyMeasurable (fun t => (φ n).normed volume t • g (x - t)) volume :=
      ((hphi_cd n).continuous.smul (hg_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    have hbound_int : Integrable (fun t => (φ n).normed volume t * C) volume :=
      (hphi_int n).mul_const C
    have hint_norm : Integrable (fun t => ‖(φ n).normed volume t • g (x - t)‖) volume := by
      refine hbound_int.mono' hsm.norm (ae_of_all _ fun t => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (hphi_nn n t)]
      exact mul_le_mul_of_nonneg_left (hg_bdd (x - t)) (hphi_nn n t)
    calc ‖Gn n x‖
        = ‖∫ t, (φ n).normed volume t • g (x - t)‖ := by
          simp only [Gn, MeasureTheory.convolution, ContinuousLinearMap.lsmul_apply]
      _ ≤ ∫ t, ‖(φ n).normed volume t • g (x - t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, (φ n).normed volume t * C := by
          refine integral_mono hint_norm hbound_int fun t => ?_
          rw [norm_smul, Real.norm_of_nonneg (hphi_nn n t)]
          exact mul_le_mul_of_nonneg_left (hg_bdd (x - t)) (hphi_nn n t)
      _ = (∫ t, (φ n).normed volume t) * C := integral_mul_const _ _
      _ = C := by rw [(φ n).integral_normed, one_mul]
  have hGn_lim : ∀ x, Tendsto (fun n => Gn n x) atTop (nhds (g x)) := fun x =>
    ContDiffBump.convolution_tendsto_right_of_continuous hφ_lim hg_cont x
  let D1 : ℕ → E3 → E3 := fun n x => χ x • (Gn n x - g x)
  have hD1_cont : ∀ n, Continuous (D1 n) := fun n =>
    χ.continuous.smul ((hGn_cd n).continuous.sub hg_cont)
  have hD1_bdd : ∀ n x, ‖D1 n x‖ ≤ 2 * C := fun n x => by
    rw [norm_smul, Real.norm_of_nonneg (hχ_nn x)]
    calc χ x * ‖Gn n x - g x‖
        ≤ 1 * (‖Gn n x‖ + ‖g x‖) :=
          mul_le_mul (hχ_le x) (norm_sub_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 2 * C := by linarith [hGn_bdd n x, hg_bdd x]
  have hD1_supp : ∀ n x, 2 * RR ≤ ‖x‖ → D1 n x = 0 := fun n x hx => by
    simp [D1, χ.zero_of_le_dist (by simpa [χ, dist_zero_right] using hx)]
  have hD1_int_lim : Tendsto (fun n => ∫ x, ‖D1 n x‖ ^ 2) atTop (nhds 0) := by
    have h0 : (∫ _ : E3, (0 : ℝ)) = 0 := by simp
    rw [← h0]
    let bound : E3 → ℝ := (Metric.ball (0 : E3) (2 * RR)).indicator (fun _ => (2 * C) ^ 2)
    refine tendsto_integral_of_dominated_convergence bound
      (fun n => ((hD1_cont n).norm.pow 2).aestronglyMeasurable)
      (integrable_ball_indicator_const (2 * RR) _) (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ Metric.ball (0 : E3) (2 * RR)
      · simp only [bound, Set.indicator_of_mem hx]
        have hC0 : 0 ≤ C := le_max_right Cg 0
        nlinarith [hD1_bdd n x, norm_nonneg (D1 n x)]
      · simp only [bound, Set.indicator_of_notMem hx]
        have hRx : 2 * RR ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
        rw [hD1_supp n x hRx, norm_zero, zero_pow (by norm_num)]
    · have h1 : Tendsto (fun n => D1 n x) atTop (nhds (χ x • (g x - g x))) :=
        ((hGn_lim x).sub tendsto_const_nhds).const_smul (χ x)
      rw [sub_self, smul_zero] at h1
      simpa using (h1.norm.pow 2)
  set r : ℝ := e2.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos he2_ne0 he2_ne_top
  have hev : ∀ᶠ n in atTop, ∫ x, ‖D1 n x‖ ^ 2 < r ^ 2 :=
    hD1_int_lim.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := hev.exists
  have hD1_mem : MemLp (D1 N) 2 volume :=
    memLp_of_bdd_supp (hD1_cont N).aestronglyMeasurable (hD1_bdd N) (hD1_supp N)
  have hD1_le : eLpNorm (D1 N) 2 volume ≤ e2 := by
    refine ennreal_le_of_sq_le_sq ?_
    rw [eLpNorm_two_sq hD1_mem, ← ENNReal.ofReal_toReal he2_ne_top,
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hN.le
  let D2 : E3 → E3 := fun x => χ x • g x - KK x
  have hD2_le : eLpNorm D2 2 volume ≤ e2 := by
    have hD2_m : AEStronglyMeasurable D2 volume :=
      (χ.continuous.smul hg_cont).aestronglyMeasurable.sub hK.aestronglyMeasurable
    have hKg_m : AEStronglyMeasurable (KK - g) volume :=
      hK.aestronglyMeasurable.sub hg_cont.aestronglyMeasurable
    refine (eLpNorm_two_mono hD2_m hKg_m fun x => ?_).trans hg_err
    by_cases hx : ‖x‖ ≤ RR
    · have h1 : χ x = 1 :=
        χ.one_of_mem_closedBall (by simpa [χ, Metric.mem_closedBall, dist_zero_right] using hx)
      change ‖χ x • g x - KK x‖ ≤ ‖KK x - g x‖
      rw [h1, one_smul, norm_sub_rev]
    · push_neg at hx
      have hK0 : KK x = 0 := hs x hx.le
      change ‖χ x • g x - KK x‖ ≤ ‖KK x - g x‖
      rw [hK0, sub_zero, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (hχ_nn x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_le x)
  let GG : E3 → E3 := fun x => χ x • Gn N x
  have hGG_supp : ∀ x, 2 * RR ≤ ‖x‖ → GG x = 0 := fun x hx => by
    simp [GG, χ.zero_of_le_dist (by simpa [χ, dist_zero_right] using hx)]
  refine ⟨GG, χ.contDiff.smul (hGn_cd N), ?_, hGG_supp, ?_⟩
  · change IsCompact (closure (Function.support GG))
    refine (isCompact_closedBall (0 : E3) (2 * RR)).of_isClosed_subset isClosed_closure ?_
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push_neg at hlt
    exact hx (hGG_supp x hlt.le)
  · have hsplit : (fun x => GG x - KK x) = D1 N + D2 := by
      funext x
      simp only [Pi.add_apply, GG, D1, D2, smul_sub, sub_add_sub_cancel]
    rw [hsplit]
    exact (eLpNorm_add_le (by norm_num)).trans ((add_le_add hD1_le hD2_le).trans he2_add)

private lemma lintegral_ball_biotSavart_le {HH : E3 → E3} (hHm : AEStronglyMeasurable HH volume)
    {rho : ℝ} (hrho : 0 < rho) :
    ∫⁻ xx in Metric.ball (0 : E3) rho, ENNReal.ofReal ‖biotSavart HH xx‖
      ≤ ENNReal.ofReal (4 / 3 * rho) * ∫⁻ yy, ENNReal.ofReal ‖HH yy‖ := by
  have hpt : ∀ xx : E3, ENNReal.ofReal ‖biotSavart HH xx‖ ≤
      ENNReal.ofReal (4 * Real.pi)⁻¹ *
        ∫⁻ yy, ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹) * ENNReal.ofReal ‖HH yy‖ := by
    intro xx
    by_cases hint : Integrable (fun yy => (‖xx - yy‖ ^ 3)⁻¹ • cross (HH yy) (xx - yy)) volume
    · have h1 : ‖biotSavart HH xx‖ ≤
          (4 * Real.pi)⁻¹ * ∫ yy, ‖(‖xx - yy‖ ^ 3)⁻¹ • cross (HH yy) (xx - yy)‖ := by
        rw [biotSavart, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        gcongr
        exact norm_integral_le_integral_norm _
      calc ENNReal.ofReal ‖biotSavart HH xx‖
          ≤ ENNReal.ofReal ((4 * Real.pi)⁻¹ *
              ∫ yy, ‖(‖xx - yy‖ ^ 3)⁻¹ • cross (HH yy) (xx - yy)‖) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal (4 * Real.pi)⁻¹ *
              ENNReal.ofReal (∫ yy, ‖(‖xx - yy‖ ^ 3)⁻¹ • cross (HH yy) (xx - yy)‖) :=
            ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (4 * Real.pi)⁻¹ *
              ∫⁻ yy, ENNReal.ofReal ‖(‖xx - yy‖ ^ 3)⁻¹ • cross (HH yy) (xx - yy)‖ := by
            rw [ofReal_integral_eq_lintegral_ofReal hint.norm (ae_of_all _ fun _ => norm_nonneg _)]
        _ ≤ ENNReal.ofReal (4 * Real.pi)⁻¹ *
              ∫⁻ yy, ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹) * ENNReal.ofReal ‖HH yy‖ := by
            gcongr with yy
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (norm_biotSavart_integrand_le (HH yy) (xx - yy))
    · rw [biotSavart, integral_undef hint, smul_zero, norm_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hmeas_ker : Measurable (fun p : E3 × E3 => ENNReal.ofReal ((‖p.1 - p.2‖ ^ 2)⁻¹)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_inv.comp (((continuous_fst.sub continuous_snd).norm.pow 2).measurable))
  have hmeas_H : AEMeasurable (fun p : E3 × E3 => ENNReal.ofReal ‖HH p.2‖)
      ((volume.restrict (Metric.ball (0 : E3) rho)).prod volume) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable hHm.norm.aemeasurable).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hswap : ∫⁻ xx in Metric.ball (0 : E3) rho,
        ∫⁻ yy, ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹) * ENNReal.ofReal ‖HH yy‖ =
      ∫⁻ yy, (∫⁻ xx in Metric.ball (0 : E3) rho, ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹)) *
        ENNReal.ofReal ‖HH yy‖ := by
    rw [lintegral_lintegral_swap (hmeas_ker.aemeasurable.mul hmeas_H)]
    refine lintegral_congr fun yy => ?_
    have hm_x : Measurable (fun xx : E3 => ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_inv.comp (((continuous_id.sub continuous_const).norm.pow 2).measurable))
    exact lintegral_mul_const _ hm_x
  have hker_le : ∀ yy : E3,
      ∫⁻ xx in Metric.ball (0 : E3) rho, ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹) ≤
        ENNReal.ofReal (4 * Real.pi * rho + 4 * Real.pi / 3 * rho) := by
    intro yy
    have hinv := integral_inv_sq_le hrho yy
    have heq : (fun xx : E3 => ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹)) =
        fun xx : E3 => ENNReal.ofReal ((‖yy - xx‖ ^ 2)⁻¹) := by
      ext xx
      rw [norm_sub_rev]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hinv.1 (ae_of_all _ fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal hinv.2
  calc ∫⁻ xx in Metric.ball (0 : E3) rho, ENNReal.ofReal ‖biotSavart HH xx‖
      ≤ ∫⁻ xx in Metric.ball (0 : E3) rho, ENNReal.ofReal (4 * Real.pi)⁻¹ *
          ∫⁻ yy, ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹) * ENNReal.ofReal ‖HH yy‖ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (4 * Real.pi)⁻¹ *
          ∫⁻ xx in Metric.ball (0 : E3) rho,
            ∫⁻ yy, ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹) * ENNReal.ofReal ‖HH yy‖ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (4 * Real.pi)⁻¹ *
          ∫⁻ yy, (∫⁻ xx in Metric.ball (0 : E3) rho, ENNReal.ofReal ((‖xx - yy‖ ^ 2)⁻¹)) *
            ENNReal.ofReal ‖HH yy‖ := by rw [hswap]
    _ ≤ ENNReal.ofReal (4 * Real.pi)⁻¹ *
          ∫⁻ yy, ENNReal.ofReal (4 * Real.pi * rho + 4 * Real.pi / 3 * rho) *
            ENNReal.ofReal ‖HH yy‖ := by
        gcongr with yy
        exact hker_le yy
    _ = ENNReal.ofReal (4 * Real.pi)⁻¹ *
          (ENNReal.ofReal (4 * Real.pi * rho + 4 * Real.pi / 3 * rho) *
            ∫⁻ yy, ENNReal.ofReal ‖HH yy‖) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (4 / 3 * rho) * ∫⁻ yy, ENNReal.ofReal ‖HH yy‖ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
        ring

private lemma tendsto_zero_of_tsum_ofReal_ne_top {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (htop : (∑' n, ENNReal.ofReal (a n)) ≠ ⊤) :
    Tendsto a atTop (nhds 0) := by
  have hsum : Summable a := by
    refine summable_of_sum_le ha (c := (∑' n, ENNReal.ofReal (a n)).toReal) fun s => ?_
    have h1 : ENNReal.ofReal (∑ n ∈ s, a n) ≤ ENNReal.ofReal (∑' n, ENNReal.ofReal (a n)).toReal := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => ha n), ENNReal.ofReal_toReal htop]
      exact ENNReal.sum_le_tsum s
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
  exact hsum.tendsto_atTop_zero

private lemma aemeasurable_tsum_ennreal {μ : Measure E3} {f : ℕ → E3 → ℝ≥0∞}
    (hf : ∀ n, AEMeasurable (f n) μ) :
    AEMeasurable (fun x => ∑' n, f n x) μ := by
  let g : ℕ → E3 → ℝ≥0∞ := fun n => (hf n).mk (f n)
  have hg_m : ∀ n, Measurable (g n) := fun n => (hf n).measurable_mk
  have hpart : ∀ N : ℕ, Measurable (fun x => ∑ n ∈ Finset.range N, g n x) := by
    intro N
    induction N with
    | zero => simpa using (measurable_const : Measurable (fun _ : E3 => (0 : ℝ≥0∞)))
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hg_m N)
  have htsum_m : Measurable (fun x => ∑' n, g n x) := by
    have heq : (fun x => ∑' n, g n x) = fun x => ⨆ N : ℕ, ∑ n ∈ Finset.range N, g n x := by
      ext x
      exact ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup hpart
  have hae : (fun x => ∑' n, g n x) =ᵐ[μ] fun x => ∑' n, f n x := by
    have hall : ∀ᵐ x ∂μ, ∀ n, g n x = f n x :=
      ae_all_iff.mpr fun n => (hf n).ae_eq_mk.symm
    filter_upwards [hall] with x hx
    simp_rw [hx]
  exact htsum_m.aemeasurable.congr hae

private lemma biotSavart_tendsto_ae_of_eLpNorm_two_le {G : ℕ → E3 → E3} {K : E3 → E3}
    (hK : MemLp K 2 volume) {R : ℝ} (hR : 0 < R) (hsK : ∀ x, R ≤ ‖x‖ → K x = 0)
    (hGm : ∀ n, MemLp (G n) 2 volume) (hsG : ∀ n x, R ≤ ‖x‖ → G n x = 0)
    (hbound : ∀ n, eLpNorm (fun x => G n x - K x) 2 volume ≤ (2 : ℝ≥0∞)⁻¹ ^ n) :
    ∀ᵐ x : E3, Tendsto (fun n => biotSavart (G n) x) atTop (nhds (biotSavart K x)) := by
  let H : ℕ → E3 → E3 := fun n x => G n x - K x
  have hH_mem : ∀ n, MemLp (H n) 2 volume := fun n =>
    show MemLp (G n - K) 2 volume from (hGm n).sub hK
  have hH_supp : ∀ n x, R ≤ ‖x‖ → H n x = 0 := fun n x hx => by
    simp [H, hsG n x hx, hsK x hx]
  have hL1_le : ∀ n : ℕ, ∫⁻ y, ENNReal.ofReal ‖H n y‖ ≤
      (volume (Metric.ball (0 : E3) R) + 1) * (2 : ℝ≥0∞)⁻¹ ^ n := by
    intro n
    set t : ℝ := (1 / 2 : ℝ) ^ n
    have ht : 0 < t := by positivity
    have hten : ENNReal.ofReal t = (2 : ℝ≥0∞)⁻¹ ^ n := by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    have hpt : ∀ y, ENNReal.ofReal ‖H n y‖ ≤
        (Metric.ball (0 : E3) R).indicator (fun _ => ENNReal.ofReal (t / 2)) y +
        ENNReal.ofReal ((2 * t)⁻¹) * (ENNReal.ofReal ‖H n y‖) ^ (2 : ℝ) := by
      intro y
      by_cases hy : y ∈ Metric.ball (0 : E3) R
      · simp only [Set.indicator_of_mem hy]
        have hreal : ‖H n y‖ ≤ t / 2 + (2 * t)⁻¹ * ‖H n y‖ ^ 2 := by
          have hsq : 0 ≤ (‖H n y‖ - t) ^ 2 := sq_nonneg _
          have h2t : 0 < 2 * t := by positivity
          have : 2 * t * ‖H n y‖ ≤ t ^ 2 + ‖H n y‖ ^ 2 := by nlinarith
          have hdiv := div_le_div_of_nonneg_right this h2t.le
          have heq1 : (2 * t * ‖H n y‖) / (2 * t) = ‖H n y‖ := by field_simp
          have heq2 : (t ^ 2 + ‖H n y‖ ^ 2) / (2 * t) = t / 2 + (2 * t)⁻¹ * ‖H n y‖ ^ 2 := by
            field_simp
          linarith
        calc ENNReal.ofReal ‖H n y‖
            ≤ ENNReal.ofReal (t / 2 + (2 * t)⁻¹ * ‖H n y‖ ^ 2) := ENNReal.ofReal_le_ofReal hreal
          _ = ENNReal.ofReal (t / 2) +
                ENNReal.ofReal (2 * t)⁻¹ * (ENNReal.ofReal ‖H n y‖) ^ (2 : ℝ) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      · have hRy : R ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
        rw [hH_supp n y hRy, norm_zero, ENNReal.ofReal_zero]
        exact zero_le
    have hL2_sq : ∫⁻ y, (ENNReal.ofReal ‖H n y‖) ^ (2 : ℝ) ≤ ENNReal.ofReal (t ^ 2) := by
      have h1 : ∫⁻ y, (ENNReal.ofReal ‖H n y‖) ^ (2 : ℝ) = (eLpNorm (H n) 2 volume) ^ 2 := by
        have h := eLpNorm_ofReal_rpow_eq_lintegral (hH_mem n).aestronglyMeasurable
          (by norm_num : (0 : ℝ) < 2)
        rw [show ENNReal.ofReal (2 : ℝ) = 2 by simp] at h
        rw [← h, ← ENNReal.rpow_natCast]
        norm_num
      rw [h1, ENNReal.ofReal_pow ht.le, hten]
      exact pow_le_pow_left' (hbound n) 2
    calc ∫⁻ y, ENNReal.ofReal ‖H n y‖
        ≤ ∫⁻ y, ((Metric.ball (0 : E3) R).indicator (fun _ => ENNReal.ofReal (t / 2)) y +
            ENNReal.ofReal (2 * t)⁻¹ * (ENNReal.ofReal ‖H n y‖) ^ (2 : ℝ)) := lintegral_mono hpt
      _ = ENNReal.ofReal (t / 2) * volume (Metric.ball (0 : E3) R) +
            ENNReal.ofReal (2 * t)⁻¹ * ∫⁻ y, (ENNReal.ofReal ‖H n y‖) ^ (2 : ℝ) := by
          rw [lintegral_add_left (measurable_const.indicator measurableSet_ball),
            lintegral_indicator measurableSet_ball, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal t * volume (Metric.ball (0 : E3) R) +
            ENNReal.ofReal (2 * t)⁻¹ * ENNReal.ofReal (t ^ 2) := by
          gcongr
          linarith
      _ ≤ ENNReal.ofReal t * volume (Metric.ball (0 : E3) R) + ENNReal.ofReal t := by
          gcongr
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : (2 * t)⁻¹ * t ^ 2 = t / 2 := by field_simp
          linarith
      _ = (volume (Metric.ball (0 : E3) R) + 1) * (2 : ℝ≥0∞)⁻¹ ^ n := by
          rw [hten, add_mul, one_mul, mul_comm]
  have htsum_ae : ∀ m : ℕ, ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) ((m : ℝ) + 1))),
      (∑' n, ENNReal.ofReal ‖biotSavart (H n) x‖) ≠ ⊤ := by
    intro m
    have hlt : ∫⁻ x in Metric.ball (0 : E3) ((m : ℝ) + 1),
        ∑' n, ENNReal.ofReal ‖biotSavart (H n) x‖ < ⊤ := by
      have hm_ae : ∀ n, AEMeasurable (fun x => ENNReal.ofReal ‖biotSavart (H n) x‖)
          (volume.restrict (Metric.ball (0 : E3) ((m : ℝ) + 1))) := fun n =>
        (ENNReal.measurable_ofReal.comp_aemeasurable
          (aestronglyMeasurable_biotSavart (hH_mem n).aestronglyMeasurable).norm.aemeasurable).restrict
      rw [lintegral_tsum hm_ae]
      have hgeo : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n) ≠ ⊤ := by
        rw [ENNReal.tsum_geometric]
        have hlt1 : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
        exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt1).ne'
      set C0 := ENNReal.ofReal (4 / 3 * ((m : ℝ) + 1)) * (volume (Metric.ball (0 : E3) R) + 1)
      have hC0 : C0 ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨measure_ball_lt_top.ne, by simp⟩)
      calc ∑' n : ℕ, ∫⁻ x in Metric.ball (0 : E3) ((m : ℝ) + 1),
              ENNReal.ofReal ‖biotSavart (H n) x‖
          ≤ ∑' n : ℕ, C0 * (2 : ℝ≥0∞)⁻¹ ^ n := by
            refine ENNReal.tsum_le_tsum fun n => ?_
            calc ∫⁻ x in Metric.ball (0 : E3) ((m : ℝ) + 1),
                    ENNReal.ofReal ‖biotSavart (H n) x‖
                ≤ ENNReal.ofReal (4 / 3 * ((m : ℝ) + 1)) * ∫⁻ y, ENNReal.ofReal ‖H n y‖ :=
                  lintegral_ball_biotSavart_le (hH_mem n).aestronglyMeasurable (by positivity)
              _ ≤ ENNReal.ofReal (4 / 3 * ((m : ℝ) + 1)) *
                    ((volume (Metric.ball (0 : E3) R) + 1) * (2 : ℝ≥0∞)⁻¹ ^ n) := by
                  gcongr; exact hL1_le n
              _ = C0 * (2 : ℝ≥0∞)⁻¹ ^ n := by rw [mul_assoc]
        _ = C0 * ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n := ENNReal.tsum_mul_left
        _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC0) (lt_top_iff_ne_top.mpr hgeo)
    filter_upwards [ae_lt_top' (aemeasurable_tsum_ennreal fun n =>
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (aestronglyMeasurable_biotSavart (hH_mem n).aestronglyMeasurable).norm.aemeasurable).restrict)
      hlt.ne] with x hx
    exact hx.ne
  have htsum_all : ∀ᵐ x : E3, (∑' n, ENNReal.ofReal ‖biotSavart (H n) x‖) ≠ ⊤ := by
    have hball : ∀ᵐ x : E3, ∀ m : ℕ, x ∈ Metric.ball (0 : E3) ((m : ℝ) + 1) →
        (∑' n, ENNReal.ofReal ‖biotSavart (H n) x‖) ≠ ⊤ :=
      ae_all_iff.mpr fun m => (ae_restrict_iff' measurableSet_ball).mp (htsum_ae m)
    filter_upwards [hball] with x hx
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact hx m (by simp only [Metric.mem_ball, dist_zero_right]; linarith)
  have hint_all : ∀ᵐ x : E3,
      Integrable (fun y => (‖x - y‖ ^ 3)⁻¹ • cross (K y) (x - y)) volume ∧
      ∀ n, Integrable (fun y => (‖x - y‖ ^ 3)⁻¹ • cross (G n y) (x - y)) volume :=
    (biotSavart_integrable_ae hK hR hsK).and
      (ae_all_iff.mpr fun n => biotSavart_integrable_ae (hGm n) hR (hsG n))
  filter_upwards [htsum_all, hint_all] with x hx_sum ⟨hxK, hxG⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have heq : (fun n => ‖biotSavart (G n) x - biotSavart K x‖) =
      fun n => ‖biotSavart (H n) x‖ := by
    ext n
    rw [← biotSavart_sub (hxG n) hxK]
  rw [heq]
  exact tendsto_zero_of_tsum_ofReal_ne_top (fun _ => norm_nonneg _) hx_sum

private lemma tendsto_const_mul_ennreal_of_ne_top {f : ℕ → ℝ≥0∞} {c a : ℝ≥0∞}
    (hc : c ≠ ⊤) (hf : Tendsto f atTop (nhds a)) :
    Tendsto (fun n => c * f n) atTop (nhds (c * a)) :=
  ENNReal.Tendsto.const_mul hf (Or.inr hc)

/-- The endpoint `L² → L⁶` for a pair of real fields, that is for a complex field. -/
theorem biotSavart_endpoint_pair (hT : TalentiInequality) {K1 K2 : E3 → E3} (h1 : MemLp K1 2 volume)
    (h2 : MemLp K2 2 volume) {RR : ℝ} (hR : 0 < RR) (hs1 : ∀ xx, RR ≤ ‖xx‖ → K1 xx = 0)
    (hs2 : ∀ xx, RR ≤ ‖xx‖ → K2 xx = 0) :
    eLpNorm (fun xx => Real.sqrt (‖biotSavart K1 xx‖ ^ 2 + ‖biotSavart K2 xx‖ ^ 2)) 6 volume
      ≤ ENNReal.ofReal sobolevS3
        * eLpNorm (fun xx => Real.sqrt (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2)) 2 volume := by
  have hex1 : ∀ n : ℕ, ∃ G : E3 → E3, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      (∀ xx, 2 * RR ≤ ‖xx‖ → G xx = 0) ∧
      eLpNorm (fun xx => G xx - K1 xx) 2 volume ≤ (2 : ℝ≥0∞)⁻¹ ^ n :=
    fun n => exists_smooth_approx_L2 h1 hR hs1 (pow_ne_zero n (by simp))
  have hex2 : ∀ n : ℕ, ∃ G : E3 → E3, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      (∀ xx, 2 * RR ≤ ‖xx‖ → G xx = 0) ∧
      eLpNorm (fun xx => G xx - K2 xx) 2 volume ≤ (2 : ℝ≥0∞)⁻¹ ^ n :=
    fun n => exists_smooth_approx_L2 h2 hR hs2 (pow_ne_zero n (by simp))
  choose G1 hG1_cd hG1_cs hG1_supp hG1_err using hex1
  choose G2 hG2_cd hG2_cs hG2_supp hG2_err using hex2
  have hbdd : ∀ {G : E3 → E3}, ContDiff ℝ ∞ G → (∀ xx, 2 * RR ≤ ‖xx‖ → G xx = 0) →
      MemLp G 2 volume := fun {G} hcd hsupp => by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) (2 * RR)).exists_bound_of_continuousOn
      hcd.continuous.continuousOn
    refine memLp_of_bdd_supp hcd.continuous.aestronglyMeasurable (C := max C 0)
      (R := 2 * RR) (fun xx => ?_) hsupp
    by_cases hx : ‖xx‖ ≤ 2 * RR
    · exact (hC xx (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).trans
        (le_max_left C 0)
    · push_neg at hx
      rw [hsupp xx hx.le, norm_zero]
      exact le_max_right C 0
  have hG1_mem : ∀ n, MemLp (G1 n) 2 volume := fun n => hbdd (hG1_cd n) (hG1_supp n)
  have hG2_mem : ∀ n, MemLp (G2 n) 2 volume := fun n => hbdd (hG2_cd n) (hG2_supp n)
  have hconv1 : ∀ᵐ xx : E3, Tendsto (fun n => biotSavart (G1 n) xx) atTop (nhds (biotSavart K1 xx)) :=
    biotSavart_tendsto_ae_of_eLpNorm_two_le h1 (by linarith : 0 < 2 * RR)
      (fun xx hx => hs1 xx (by linarith)) hG1_mem hG1_supp hG1_err
  have hconv2 : ∀ᵐ xx : E3, Tendsto (fun n => biotSavart (G2 n) xx) atTop (nhds (biotSavart K2 xx)) :=
    biotSavart_tendsto_ae_of_eLpNorm_two_le h2 (by linarith : 0 < 2 * RR)
      (fun xx hx => hs2 xx (by linarith)) hG2_mem hG2_supp hG2_err
  let F : ℕ → E3 → ℝ := fun n xx => Real.sqrt (‖biotSavart (G1 n) xx‖ ^ 2 + ‖biotSavart (G2 n) xx‖ ^ 2)
  let F0 : E3 → ℝ := fun xx => Real.sqrt (‖biotSavart K1 xx‖ ^ 2 + ‖biotSavart K2 xx‖ ^ 2)
  have hF_sm : ∀ n, AEStronglyMeasurable (F n) volume := fun n =>
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (((aestronglyMeasurable_biotSavart (hG1_mem n).aestronglyMeasurable).norm.pow 2).add
        ((aestronglyMeasurable_biotSavart (hG2_mem n).aestronglyMeasurable).norm.pow 2))
  have hF0_sm : AEStronglyMeasurable F0 volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (((aestronglyMeasurable_biotSavart h1.aestronglyMeasurable).norm.pow 2).add
        ((aestronglyMeasurable_biotSavart h2.aestronglyMeasurable).norm.pow 2))
  have hF_am : ∀ n, AEMeasurable (fun xx => (ENNReal.ofReal ‖F n xx‖) ^ (6 : ℝ)) volume := fun n =>
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (ENNReal.measurable_ofReal.comp_aemeasurable (hF_sm n).norm.aemeasurable)
  have hF_conv : ∀ᵐ xx : E3, Tendsto (fun n => (ENNReal.ofReal ‖F n xx‖) ^ (6 : ℝ)) atTop
      (nhds ((ENNReal.ofReal ‖F0 xx‖) ^ (6 : ℝ))) := by
    filter_upwards [hconv1, hconv2] with xx hx1 hx2
    have hsq : Tendsto (fun n => F n xx) atTop (nhds (F0 xx)) :=
      ((hx1.norm.pow 2).add (hx2.norm.pow 2)).sqrt
    exact ((ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).comp continuous_norm).tendsto
      (F0 xx) |>.comp hsq
  set M0 : ℝ≥0∞ := eLpNorm (fun xx => Real.sqrt (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2)) 2 volume
  let C : ℕ → ℝ≥0∞ := fun n =>
    (ENNReal.ofReal sobolevS3 * (M0 + (2 : ℝ≥0∞)⁻¹ ^ n + (2 : ℝ≥0∞)⁻¹ ^ n)) ^ (6 : ℝ)
  have hF_le : ∀ n, ∫⁻ xx, (ENNReal.ofReal ‖F n xx‖) ^ (6 : ℝ) ≤ C n := by
    intro n
    have hsm := biotSavart_endpoint_pair_smooth hT (hG1_cd n) (hG1_cs n) (hG1_mem n)
      (hG2_cd n) (hG2_cs n) (hG2_mem n)
    have hM_le : eLpNorm (fun xx => Real.sqrt (‖G1 n xx‖ ^ 2 + ‖G2 n xx‖ ^ 2)) 2 volume ≤
        M0 + (2 : ℝ≥0∞)⁻¹ ^ n + (2 : ℝ≥0∞)⁻¹ ^ n := by
      have hmG : AEStronglyMeasurable (fun xx => Real.sqrt (‖G1 n xx‖ ^ 2 + ‖G2 n xx‖ ^ 2)) volume :=
        Real.continuous_sqrt.comp_aestronglyMeasurable
          (((hG1_mem n).aestronglyMeasurable.norm.pow 2).add
            ((hG2_mem n).aestronglyMeasurable.norm.pow 2))
      have hm0 : AEStronglyMeasurable (fun xx => Real.sqrt (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2)) volume :=
        Real.continuous_sqrt.comp_aestronglyMeasurable
          ((h1.aestronglyMeasurable.norm.pow 2).add (h2.aestronglyMeasurable.norm.pow 2))
      have hm1 : AEStronglyMeasurable (fun xx => ‖G1 n xx - K1 xx‖) volume :=
        ((hG1_mem n).aestronglyMeasurable.sub h1.aestronglyMeasurable).norm
      have hm2 : AEStronglyMeasurable (fun xx => ‖G2 n xx - K2 xx‖) volume :=
        ((hG2_mem n).aestronglyMeasurable.sub h2.aestronglyMeasurable).norm
      calc eLpNorm (fun xx => Real.sqrt (‖G1 n xx‖ ^ 2 + ‖G2 n xx‖ ^ 2)) 2 volume
          ≤ eLpNorm (fun xx => Real.sqrt (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2) +
              (‖G1 n xx - K1 xx‖ + ‖G2 n xx - K2 xx‖)) 2 volume := by
            refine eLpNorm_two_mono hmG (hm0.add (hm1.add hm2)) fun xx => ?_
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
            exact sqrt_norm_sq_add_triangle (G1 n xx) (G2 n xx) (K1 xx) (K2 xx)
        _ ≤ M0 + eLpNorm (fun xx => ‖G1 n xx - K1 xx‖ + ‖G2 n xx - K2 xx‖) 2 volume :=
            show eLpNorm ((fun xx => Real.sqrt (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2)) +
              (fun xx => ‖G1 n xx - K1 xx‖ + ‖G2 n xx - K2 xx‖)) 2 volume ≤ _ from
              eLpNorm_add_le (by norm_num)
        _ ≤ M0 + (eLpNorm (fun xx => ‖G1 n xx - K1 xx‖) 2 volume +
              eLpNorm (fun xx => ‖G2 n xx - K2 xx‖) 2 volume) := by
            gcongr
            exact show eLpNorm ((fun xx => ‖G1 n xx - K1 xx‖) +
              (fun xx => ‖G2 n xx - K2 xx‖)) 2 volume ≤ _ from
              eLpNorm_add_le (by norm_num)
        _ ≤ M0 + ((2 : ℝ≥0∞)⁻¹ ^ n + (2 : ℝ≥0∞)⁻¹ ^ n) := by
            gcongr
            · calc eLpNorm (fun xx => ‖G1 n xx - K1 xx‖) 2 volume
                  ≤ eLpNorm (fun xx => G1 n xx - K1 xx) 2 volume :=
                    eLpNorm_two_mono hm1 ((hG1_mem n).aestronglyMeasurable.sub h1.aestronglyMeasurable)
                      fun xx => by simp
                _ ≤ (2 : ℝ≥0∞)⁻¹ ^ n := hG1_err n
            · calc eLpNorm (fun xx => ‖G2 n xx - K2 xx‖) 2 volume
                  ≤ eLpNorm (fun xx => G2 n xx - K2 xx) 2 volume :=
                    eLpNorm_two_mono hm2 ((hG2_mem n).aestronglyMeasurable.sub h2.aestronglyMeasurable)
                      fun xx => by simp
                _ ≤ (2 : ℝ≥0∞)⁻¹ ^ n := hG2_err n
        _ = M0 + (2 : ℝ≥0∞)⁻¹ ^ n + (2 : ℝ≥0∞)⁻¹ ^ n := by rw [add_assoc]
    have h6_eq : ∫⁻ xx, (ENNReal.ofReal ‖F n xx‖) ^ (6 : ℝ) = (eLpNorm (F n) 6 volume) ^ (6 : ℝ) := by
      have := eLpNorm_ofReal_rpow_eq_lintegral (hF_sm n) (by norm_num : (0 : ℝ) < 6)
      simpa using this.symm
    rw [h6_eq]
    refine ENNReal.rpow_le_rpow (hsm.trans ?_) (by norm_num)
    gcongr
  have hC_lim : Tendsto C atTop (nhds ((ENNReal.ofReal sobolevS3 * M0) ^ (6 : ℝ))) := by
    have hpow : Tendsto (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ n) atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr (by norm_num))
    have hsum : Tendsto (fun n : ℕ => M0 + (2 : ℝ≥0∞)⁻¹ ^ n + (2 : ℝ≥0∞)⁻¹ ^ n) atTop
        (nhds (M0 + 0 + 0)) := (tendsto_const_nhds.add hpow).add hpow
    simp only [add_zero] at hsum
    exact ENNReal.continuous_rpow_const.tendsto _ |>.comp
      (tendsto_const_mul_ennreal_of_ne_top ENNReal.ofReal_ne_top hsum)
  have hfatou : (eLpNorm F0 6 volume) ^ (6 : ℝ) ≤ (ENNReal.ofReal sobolevS3 * M0) ^ (6 : ℝ) := by
    have h0_eq : (eLpNorm F0 6 volume) ^ (6 : ℝ) = ∫⁻ xx, (ENNReal.ofReal ‖F0 xx‖) ^ (6 : ℝ) := by
      have := eLpNorm_ofReal_rpow_eq_lintegral hF0_sm (by norm_num : (0 : ℝ) < 6)
      simpa using this
    rw [h0_eq]
    calc ∫⁻ xx, (ENNReal.ofReal ‖F0 xx‖) ^ (6 : ℝ)
        = ∫⁻ xx, liminf (fun n => (ENNReal.ofReal ‖F n xx‖) ^ (6 : ℝ)) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [hF_conv] with xx hxx
          exact hxx.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ xx, (ENNReal.ofReal ‖F n xx‖) ^ (6 : ℝ)) atTop :=
          lintegral_liminf_le' hF_am
      _ ≤ liminf C atTop := liminf_le_liminf (Eventually.of_forall hF_le)
      _ = (ENNReal.ofReal sobolevS3 * M0) ^ (6 : ℝ) := hC_lim.liminf_eq
  exact ennreal_le_of_rpow_le_rpow (by norm_num : (0 : ℝ) < 6) hfatou

/-! ### Part 2: Complex interpolation for step functions and bounded fields -/

private def c3Re (v : C3) : E3 := WithLp.toLp 2 (fun p : Fin 3 => (v p).re)
private def c3Im (v : C3) : E3 := WithLp.toLp 2 (fun p : Fin 3 => (v p).im)

private lemma complex_norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma norm_sq_c3 (v : C3) : ‖v‖ ^ 2 = ‖c3Re v‖ ^ 2 + ‖c3Im v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, norm_sq_e3_sum, norm_sq_e3_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simpa [c3Re, c3Im] using complex_norm_sq (v p)

private lemma norm_ofReal_add_I_mul (r s : ℝ) :
    ‖(r : ℂ) + Complex.I * (s : ℂ)‖ = Real.sqrt (r ^ 2 + s ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), complex_norm_sq]
  simp

private lemma sq_complex_cauchy_schwarz_e3 (a1 a2 b1 b2 : E3) :
    (⟪a1, b1⟫ - ⟪a2, b2⟫) ^ 2 + (⟪a1, b2⟫ + ⟪a2, b1⟫) ^ 2
      ≤ (‖a1‖ ^ 2 + ‖a2‖ ^ 2) * (‖b1‖ ^ 2 + ‖b2‖ ^ 2) := by
  rw [inner_e3_eq, inner_e3_eq, inner_e3_eq, inner_e3_eq,
    norm_sq_e3, norm_sq_e3, norm_sq_e3, norm_sq_e3]
  have hid :
      ((a1 0 ^ 2 + a1 1 ^ 2 + a1 2 ^ 2) + (a2 0 ^ 2 + a2 1 ^ 2 + a2 2 ^ 2)) *
        ((b1 0 ^ 2 + b1 1 ^ 2 + b1 2 ^ 2) + (b2 0 ^ 2 + b2 1 ^ 2 + b2 2 ^ 2)) -
      (((a1 0 * b1 0 + a1 1 * b1 1 + a1 2 * b1 2) - (a2 0 * b2 0 + a2 1 * b2 1 + a2 2 * b2 2)) ^ 2 +
       ((a1 0 * b2 0 + a1 1 * b2 1 + a1 2 * b2 2) + (a2 0 * b1 0 + a2 1 * b1 1 + a2 2 * b1 2)) ^ 2) =
      ((a1 0 * b1 1 + a2 0 * b2 1) - (a1 1 * b1 0 + a2 1 * b2 0)) ^ 2 +
      ((a2 0 * b1 1 - a1 0 * b2 1) - (a2 1 * b1 0 - a1 1 * b2 0)) ^ 2 +
      ((a1 0 * b1 2 + a2 0 * b2 2) - (a1 2 * b1 0 + a2 2 * b2 0)) ^ 2 +
      ((a2 0 * b1 2 - a1 0 * b2 2) - (a2 2 * b1 0 - a1 2 * b2 0)) ^ 2 +
      ((a1 1 * b1 2 + a2 1 * b2 2) - (a1 2 * b1 1 + a2 2 * b2 1)) ^ 2 +
      ((a2 1 * b1 2 - a1 1 * b2 2) - (a2 2 * b1 1 - a1 2 * b2 1)) ^ 2 := by ring
  have hnn : 0 ≤
      ((a1 0 * b1 1 + a2 0 * b2 1) - (a1 1 * b1 0 + a2 1 * b2 0)) ^ 2 +
      ((a2 0 * b1 1 - a1 0 * b2 1) - (a2 1 * b1 0 - a1 1 * b2 0)) ^ 2 +
      ((a1 0 * b1 2 + a2 0 * b2 2) - (a1 2 * b1 0 + a2 2 * b2 0)) ^ 2 +
      ((a2 0 * b1 2 - a1 0 * b2 2) - (a2 2 * b1 0 - a1 2 * b2 0)) ^ 2 +
      ((a1 1 * b1 2 + a2 1 * b2 2) - (a1 2 * b1 1 + a2 2 * b2 1)) ^ 2 +
      ((a2 1 * b1 2 - a1 1 * b2 2) - (a2 2 * b1 1 - a1 2 * b2 1)) ^ 2 := by positivity
  linarith

private lemma sqrt_integral_pair_le {f g : E3 → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) (hfg : Integrable (fun xx => Real.sqrt (f xx ^ 2 + g xx ^ 2)) volume) :
    Real.sqrt ((∫ xx, f xx) ^ 2 + (∫ xx, g xx) ^ 2) ≤
      ∫ xx, Real.sqrt (f xx ^ 2 + g xx ^ 2) := by
  set A := ∫ xx, f xx
  set B := ∫ xx, g xx
  set R := Real.sqrt (A ^ 2 + B ^ 2)
  by_cases hR0 : R = 0
  · rw [hR0]
    exact integral_nonneg fun _ => Real.sqrt_nonneg _
  · have hRpos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
    have hR2_eq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
    have hRsq : R ^ 2 = ∫ xx, (A * f xx + B * g xx) := by
      rw [hR2_eq, integral_add (hf.const_mul A) (hg.const_mul B),
        integral_const_mul, integral_const_mul]
      ring
    have hle : ∫ xx, (A * f xx + B * g xx) ≤ ∫ xx, R * Real.sqrt (f xx ^ 2 + g xx ^ 2) := by
      refine integral_mono ((hf.const_mul A).add (hg.const_mul B)) (hfg.const_mul R) fun xx => ?_
      by_cases hneg : A * f xx + B * g xx ≤ 0
      · exact hneg.trans (by positivity)
      · push_neg at hneg
        have hsq : (A * f xx + B * g xx) ^ 2 ≤ (R * Real.sqrt (f xx ^ 2 + g xx ^ 2)) ^ 2 := by
          rw [mul_pow, hR2_eq, Real.sq_sqrt (by positivity)]
          nlinarith [sq_nonneg (A * g xx - B * f xx)]
        rw [← Real.sqrt_sq hneg.le,
          ← Real.sqrt_sq (mul_nonneg hRpos.le (Real.sqrt_nonneg _))]
        exact Real.sqrt_le_sqrt hsq
    rw [integral_const_mul] at hle
    have hR2 : R * R ≤ R * ∫ xx, Real.sqrt (f xx ^ 2 + g xx ^ 2) := by
      simpa [sq] using hRsq.trans_le hle
    exact le_of_mul_le_mul_left hR2 hRpos

private lemma step_func_bdd_supp {ι : Type*} [Fintype ι] {A : ι → Set E3} {RR : ℝ}
    (hAm : ∀ ii, MeasurableSet (A ii)) (hAs : ∀ ii, A ii ⊆ Metric.ball (0 : E3) RR)
    (u : ι → E3) :
    Measurable (fun xx => ∑ ii, (A ii).indicator (fun _ => u ii) xx) ∧
    (∀ xx, ‖∑ ii, (A ii).indicator (fun _ => u ii) xx‖ ≤ ∑ ii, ‖u ii‖) ∧
    (∀ xx, RR ≤ ‖xx‖ → ∑ ii, (A ii).indicator (fun _ => u ii) xx = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · classical
    have hms : ∀ s : Finset ι,
        Measurable (fun xx => ∑ ii ∈ s, (A ii).indicator (fun _ => u ii) xx) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [measurable_const]
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (measurable_const.indicator (hAm a)).add ih
    exact hms Finset.univ
  · intro xx
    calc ‖∑ ii, (A ii).indicator (fun _ => u ii) xx‖
        ≤ ∑ ii, ‖(A ii).indicator (fun _ => u ii) xx‖ := norm_sum_le _ _
      _ ≤ ∑ ii, ‖u ii‖ := by
          refine Finset.sum_le_sum fun ii _ => ?_
          by_cases hx : xx ∈ A ii
          · simp [hx]
          · simp [hx]
  · intro xx hxx
    refine Finset.sum_eq_zero fun ii _ => ?_
    have hnot : xx ∉ A ii := fun hx => by
      have hlt : ‖xx‖ < RR := by simpa [Metric.mem_ball, dist_zero_right] using hAs ii hx
      linarith
    simp [hnot]

private lemma biotSavart_step_real_expand {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Set E3} {B : κ → Set E3} {RR : ℝ} (hR : 0 < RR)
    (hAm : ∀ ii, MeasurableSet (A ii)) (hBm : ∀ jj, MeasurableSet (B jj))
    (hAs : ∀ ii, A ii ⊆ Metric.ball (0 : E3) RR) (hBs : ∀ jj, B jj ⊆ Metric.ball (0 : E3) RR)
    (u : ι → E3) (v : κ → E3) :
    ∫ xx, ⟪biotSavart (fun yy => ∑ ii, (A ii).indicator (fun _ => u ii) yy) xx,
            ∑ jj, (B jj).indicator (fun _ => v jj) xx⟫ =
      ∑ ii, ∑ jj, ∑ pp : Fin 3, ∑ qq : Fin 3,
        u ii pp * v jj qq *
          ∫ xx, ⟪biotSavart ((A ii).indicator (fun _ => basisVec pp)) xx,
                  (B jj).indicator (fun _ => basisVec qq) xx⟫ := by
  let eA : ι → Fin 3 → E3 → E3 := fun ii pp => (A ii).indicator (fun _ => basisVec pp)
  let eB : κ → Fin 3 → E3 → E3 := fun jj qq => (B jj).indicator (fun _ => basisVec qq)
  have heA_bdd : ∀ ii pp xx,
      Integrable (fun yy => (‖xx - yy‖ ^ 3)⁻¹ • cross (eA ii pp yy) (xx - yy)) volume ∧
      ‖biotSavart (eA ii pp) xx‖ ≤ 2 * RR * 1 := by
    intro ii pp xx
    refine biotSavart_bound (measurable_const.indicator (hAm ii)).aestronglyMeasurable hR
      (fun yy => ?_) (fun yy hy => ?_) xx
    · by_cases h : yy ∈ A ii
      · simp [eA, h, basisVec_norm]
      · simp [eA, h]
    · have hnot : yy ∉ A ii := fun h => by
        have : ‖yy‖ < RR := by simpa [Metric.mem_ball, dist_zero_right] using hAs ii h
        linarith
      simp [eA, hnot]
  have heB_bdd : ∀ jj qq,
      Measurable (eB jj qq) ∧ (∀ xx, ‖eB jj qq xx‖ ≤ 1) ∧ (∀ xx, RR ≤ ‖xx‖ → eB jj qq xx = 0) := by
    intro jj qq
    refine ⟨measurable_const.indicator (hBm jj), fun xx => ?_, fun xx hx => ?_⟩
    · by_cases h : xx ∈ B jj
      · simp [eB, h, basisVec_norm]
      · simp [eB, h]
    · have hnot : xx ∉ B jj := fun h => by
        have : ‖xx‖ < RR := by simpa [Metric.mem_ball, dist_zero_right] using hBs jj h
        linarith
      simp [eB, hnot]
  have hU_eq : (fun yy => ∑ ii, (A ii).indicator (fun _ => u ii) yy) =
      fun yy => ∑ ii, ∑ pp : Fin 3, u ii pp • eA ii pp yy := by
    funext yy
    refine Finset.sum_congr rfl fun ii _ => ?_
    by_cases h : yy ∈ A ii
    · simp only [eA, Set.indicator_of_mem h]
      exact basisVec_expand (u ii)
    · simp [eA, h]
  have hV_eq : ∀ xx, (∑ jj, (B jj).indicator (fun _ => v jj) xx) =
      ∑ jj, ∑ qq : Fin 3, v jj qq • eB jj qq xx := by
    intro xx
    refine Finset.sum_congr rfl fun jj _ => ?_
    by_cases h : xx ∈ B jj
    · simp only [eB, Set.indicator_of_mem h]
      exact basisVec_expand (v jj)
    · simp [eB, h]
  have hTU : ∀ xx, biotSavart (fun yy => ∑ ii, (A ii).indicator (fun _ => u ii) yy) xx =
      ∑ ii, ∑ pp : Fin 3, u ii pp • biotSavart (eA ii pp) xx := by
    intro xx
    rw [hU_eq]
    have hinner : ∀ ii,
        Integrable (fun yy => (‖xx - yy‖ ^ 3)⁻¹ •
          cross (∑ pp : Fin 3, u ii pp • eA ii pp yy) (xx - yy)) volume ∧
        biotSavart (fun yy => ∑ pp : Fin 3, u ii pp • eA ii pp yy) xx =
          ∑ pp : Fin 3, u ii pp • biotSavart (eA ii pp) xx := by
      intro ii
      have h1 := biotSavart_finsetSum (Finset.univ : Finset (Fin 3))
        (K := fun pp yy => u ii pp • eA ii pp yy) (x := xx) fun pp _ => by
          have heq : (fun yy => (‖xx - yy‖ ^ 3)⁻¹ • cross (u ii pp • eA ii pp yy) (xx - yy)) =
              fun yy => u ii pp • ((‖xx - yy‖ ^ 3)⁻¹ • cross (eA ii pp yy) (xx - yy)) := by
            funext yy; rw [cross_smul_left, smul_comm]
          rw [heq]
          exact (heA_bdd ii pp xx).1.smul (u ii pp)
      refine ⟨h1.1, h1.2.trans ?_⟩
      refine Finset.sum_congr rfl fun pp _ => biotSavart_smul (u ii pp) (eA ii pp) xx
    have h2 := biotSavart_finsetSum (Finset.univ : Finset ι)
      (K := fun ii yy => ∑ pp : Fin 3, u ii pp • eA ii pp yy) (x := xx)
      fun ii _ => (hinner ii).1
    rw [h2.2]
    exact Finset.sum_congr rfl fun ii _ => (hinner ii).2
  have hterm_int : ∀ ii jj pp qq,
      Integrable (fun xx => (u ii pp * v jj qq) * ⟪biotSavart (eA ii pp) xx, eB jj qq xx⟫) volume := by
    intro ii jj pp qq
    have hm : AEStronglyMeasurable (fun xx => ⟪biotSavart (eA ii pp) xx, eB jj qq xx⟫) volume :=
      (aestronglyMeasurable_biotSavart (measurable_const.indicator (hAm ii)).aestronglyMeasurable).inner
        (heB_bdd jj qq).1.aestronglyMeasurable
    refine (integrable_of_bdd_supp hm (C := (2 * RR * 1) * 1) (R := RR) (fun xx => ?_) (fun xx hx => ?_)).const_mul _
    · calc ‖⟪biotSavart (eA ii pp) xx, eB jj qq xx⟫‖
          ≤ ‖biotSavart (eA ii pp) xx‖ * ‖eB jj qq xx‖ := by
            rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
        _ ≤ (2 * RR * 1) * 1 :=
            mul_le_mul (heA_bdd ii pp xx).2 ((heB_bdd jj qq).2.1 xx) (norm_nonneg _) (by positivity)
    · rw [(heB_bdd jj qq).2.2 xx hx, inner_zero_right]
  have hpoint : ∀ xx,
      ⟪biotSavart (fun yy => ∑ ii, (A ii).indicator (fun _ => u ii) yy) xx,
        ∑ jj, (B jj).indicator (fun _ => v jj) xx⟫ =
      ∑ ii, ∑ jj, ∑ pp : Fin 3, ∑ qq : Fin 3,
        (u ii pp * v jj qq) * ⟪biotSavart (eA ii pp) xx, eB jj qq xx⟫ := by
    intro xx
    rw [hTU xx, hV_eq xx, sum_inner]
    refine Finset.sum_congr rfl fun ii _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun jj _ => ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun pp _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun qq _ => ?_
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have hint_qq : ∀ ii jj pp, Integrable (fun xx => ∑ qq : Fin 3,
      (u ii pp * v jj qq) * ⟪biotSavart (eA ii pp) xx, eB jj qq xx⟫) volume := fun ii jj pp =>
    integrable_sum Finset.univ fun qq _ => hterm_int ii jj pp qq
  have hint_pp : ∀ ii jj, Integrable (fun xx => ∑ pp : Fin 3, ∑ qq : Fin 3,
      (u ii pp * v jj qq) * ⟪biotSavart (eA ii pp) xx, eB jj qq xx⟫) volume := fun ii jj =>
    integrable_sum Finset.univ fun pp _ => hint_qq ii jj pp
  have hint_jj : ∀ ii, Integrable (fun xx => ∑ jj, ∑ pp : Fin 3, ∑ qq : Fin 3,
      (u ii pp * v jj qq) * ⟪biotSavart (eA ii pp) xx, eB jj qq xx⟫) volume := fun ii =>
    integrable_sum Finset.univ fun jj _ => hint_pp ii jj
  simp_rw [hpoint]
  rw [integral_sum Finset.univ (fun ii _ => hint_jj ii)]
  refine Finset.sum_congr rfl fun ii _ => ?_
  rw [integral_sum Finset.univ (fun jj _ => hint_pp ii jj)]
  refine Finset.sum_congr rfl fun jj _ => ?_
  rw [integral_sum Finset.univ (fun pp _ => hint_qq ii jj pp)]
  refine Finset.sum_congr rfl fun pp _ => ?_
  rw [integral_sum Finset.univ (fun qq _ => hterm_int ii jj pp qq)]
  refine Finset.sum_congr rfl fun qq _ => integral_const_mul _ _

private lemma eLpNorm_step_complex {ι : Type*} [Fintype ι] {A : ι → Set E3} {RR : ℝ}
    (hAm : ∀ ii, MeasurableSet (A ii)) (hAd : ∀ i1 i2, i1 ≠ i2 → Disjoint (A i1) (A i2))
    (hAs : ∀ ii, A ii ⊆ Metric.ball (0 : E3) RR) (kk : ι → C3) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun xx => Real.sqrt (‖∑ ii, (A ii).indicator (fun _ => c3Re (kk ii)) xx‖ ^ 2 +
      ‖∑ ii, (A ii).indicator (fun _ => c3Im (kk ii)) xx‖ ^ 2)) (ENNReal.ofReal p) volume =
    ENNReal.ofReal ((∑ ii, (volume (A ii)).toReal * ‖kk ii‖ ^ p) ^ (1 / p)) := by
  have hm : AEStronglyMeasurable
      (fun xx => Real.sqrt (‖∑ ii, (A ii).indicator (fun _ => c3Re (kk ii)) xx‖ ^ 2 +
        ‖∑ ii, (A ii).indicator (fun _ => c3Im (kk ii)) xx‖ ^ 2)) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (((step_func_bdd_supp hAm hAs (fun ii => c3Re (kk ii))).1.aestronglyMeasurable.norm.pow 2).add
        ((step_func_bdd_supp hAm hAs (fun ii => c3Im (kk ii))).1.aestronglyMeasurable.norm.pow 2))
  rw [eLpNorm_ofReal_eq hm hp]
  have hpt : ∀ xx,
      (ENNReal.ofReal ‖Real.sqrt (‖∑ ii, (A ii).indicator (fun _ => c3Re (kk ii)) xx‖ ^ 2 +
        ‖∑ ii, (A ii).indicator (fun _ => c3Im (kk ii)) xx‖ ^ 2)‖) ^ p =
      ∑ ii, (A ii).indicator (fun _ => ENNReal.ofReal (‖kk ii‖ ^ p)) xx := by
    intro xx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp.le]
    by_cases hex : ∃ ii, xx ∈ A ii
    · obtain ⟨i0, hi0⟩ := hex
      have hnot : ∀ j, j ≠ i0 → xx ∉ A j := fun j hj =>
        Set.disjoint_left.mp (hAd i0 j hj.symm) hi0
      have hre : (∑ ii, (A ii).indicator (fun _ => c3Re (kk ii)) xx) = c3Re (kk i0) := by
        rw [Finset.sum_eq_single i0 (fun j _ hj => by simp [hnot j hj]) (by simp)]
        simp [hi0]
      have him : (∑ ii, (A ii).indicator (fun _ => c3Im (kk ii)) xx) = c3Im (kk i0) := by
        rw [Finset.sum_eq_single i0 (fun j _ hj => by simp [hnot j hj]) (by simp)]
        simp [hi0]
      rw [hre, him, ← norm_sq_c3, Real.sqrt_sq (norm_nonneg _)]
      rw [Finset.sum_eq_single i0 (fun j _ hj => by simp [hnot j hj]) (by simp)]
      simp [hi0]
    · push_neg at hex
      have hre : (∑ ii, (A ii).indicator (fun _ => c3Re (kk ii)) xx) = 0 :=
        Finset.sum_eq_zero fun ii _ => by simp [hex ii]
      have him : (∑ ii, (A ii).indicator (fun _ => c3Im (kk ii)) xx) = 0 :=
        Finset.sum_eq_zero fun ii _ => by simp [hex ii]
      rw [hre, him, norm_zero, zero_pow (by norm_num), add_zero, Real.sqrt_zero,
        Real.zero_rpow hp.ne', ENNReal.ofReal_zero]
      exact (Finset.sum_eq_zero fun ii _ => by simp [hex ii]).symm
  simp_rw [hpt]
  rw [lintegral_sum Finset.univ (fun ii _ => measurable_const.indicator (hAm ii))]
  have hsum_eq : (∑ ii, ∫⁻ xx, (A ii).indicator (fun _ => ENNReal.ofReal (‖kk ii‖ ^ p)) xx) =
      ENNReal.ofReal (∑ ii, (volume (A ii)).toReal * ‖kk ii‖ ^ p) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun ii _ => mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _))]
    refine Finset.sum_congr rfl fun ii _ => ?_
    have hfin : volume (A ii) ≠ ⊤ :=
      ((measure_mono (hAs ii)).trans_lt measure_ball_lt_top).ne
    rw [lintegral_indicator (hAm ii), setLIntegral_const,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin, mul_comm]
  rw [hsum_eq, ← ENNReal.ofReal_rpow_of_nonneg
    (Finset.sum_nonneg fun ii _ => mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)]

private lemma biotSavart_step_complex_h0 (hT : TalentiInequality)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Set E3} {B : κ → Set E3} {RR : ℝ} (hR : 0 < RR)
    (hAm : ∀ ii, MeasurableSet (A ii)) (hBm : ∀ jj, MeasurableSet (B jj))
    (hAd : ∀ i1 i2, i1 ≠ i2 → Disjoint (A i1) (A i2))
    (hBd : ∀ j1 j2, j1 ≠ j2 → Disjoint (B j1) (B j2))
    (hAs : ∀ ii, A ii ⊆ Metric.ball (0 : E3) RR) (hBs : ∀ jj, B jj ⊆ Metric.ball (0 : E3) RR)
    (kk : ι → C3) (ll : κ → C3) :
    ‖∑ ii, ∑ jj, ∑ pp : Fin 3, ∑ qq : Fin 3,
      kk ii pp * ll jj qq *
        ((∫ xx, ⟪biotSavart ((A ii).indicator (fun _ => basisVec pp)) xx,
                  (B jj).indicator (fun _ => basisVec qq) xx⟫ : ℝ) : ℂ)‖ ≤
    sobolevS3 *
      (∑ ii, (volume (A ii)).toReal * ‖kk ii‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
      (∑ jj, (volume (B jj)).toReal * ‖ll jj‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) := by
  let K1 : E3 → E3 := fun xx => ∑ ii, (A ii).indicator (fun _ => c3Re (kk ii)) xx
  let K2 : E3 → E3 := fun xx => ∑ ii, (A ii).indicator (fun _ => c3Im (kk ii)) xx
  let L1 : E3 → E3 := fun xx => ∑ jj, (B jj).indicator (fun _ => c3Re (ll jj)) xx
  let L2 : E3 → E3 := fun xx => ∑ jj, (B jj).indicator (fun _ => c3Im (ll jj)) xx
  have ⟨hK1m, hK1b, hK1s⟩ := step_func_bdd_supp hAm hAs (fun ii => c3Re (kk ii))
  have ⟨hK2m, hK2b, hK2s⟩ := step_func_bdd_supp hAm hAs (fun ii => c3Im (kk ii))
  have ⟨hL1m, hL1b, hL1s⟩ := step_func_bdd_supp hBm hBs (fun jj => c3Re (ll jj))
  have ⟨hL2m, hL2b, hL2s⟩ := step_func_bdd_supp hBm hBs (fun jj => c3Im (ll jj))
  have hTK1b : ∀ xx, ‖biotSavart K1 xx‖ ≤ 2 * RR * ∑ ii, ‖c3Re (kk ii)‖ :=
    fun xx => (biotSavart_bound hK1m.aestronglyMeasurable hR hK1b hK1s xx).2
  have hTK2b : ∀ xx, ‖biotSavart K2 xx‖ ≤ 2 * RR * ∑ ii, ‖c3Im (kk ii)‖ :=
    fun xx => (biotSavart_bound hK2m.aestronglyMeasurable hR hK2b hK2s xx).2
  have hpair_int : ∀ (U V : E3 → E3) (CU CV : ℝ),
      AEStronglyMeasurable U volume → AEStronglyMeasurable V volume →
      (∀ xx, ‖U xx‖ ≤ CU) → (∀ xx, ‖V xx‖ ≤ CV) → (∀ xx, RR ≤ ‖xx‖ → V xx = 0) →
      Integrable (fun xx => ⟪U xx, V xx⟫) volume := by
    intro U V CU CV hUm hVm hUb hVb hVs
    refine integrable_of_bdd_supp (hUm.inner hVm) (C := max CU 0 * max CV 0) (R := RR)
      (fun xx => ?_) (fun xx hx => by rw [hVs xx hx, inner_zero_right])
    calc ‖⟪U xx, V xx⟫‖ ≤ ‖U xx‖ * ‖V xx‖ := by
          rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
      _ ≤ max CU 0 * max CV 0 :=
          mul_le_mul ((hUb xx).trans (le_max_left _ _)) ((hVb xx).trans (le_max_left _ _))
            (norm_nonneg _) (le_max_right _ _)
  have hI11 : Integrable (fun xx => ⟪biotSavart K1 xx, L1 xx⟫) volume :=
    hpair_int _ _ _ _ (aestronglyMeasurable_biotSavart hK1m.aestronglyMeasurable)
      hL1m.aestronglyMeasurable hTK1b hL1b hL1s
  have hI22 : Integrable (fun xx => ⟪biotSavart K2 xx, L2 xx⟫) volume :=
    hpair_int _ _ _ _ (aestronglyMeasurable_biotSavart hK2m.aestronglyMeasurable)
      hL2m.aestronglyMeasurable hTK2b hL2b hL2s
  have hI12 : Integrable (fun xx => ⟪biotSavart K1 xx, L2 xx⟫) volume :=
    hpair_int _ _ _ _ (aestronglyMeasurable_biotSavart hK1m.aestronglyMeasurable)
      hL2m.aestronglyMeasurable hTK1b hL2b hL2s
  have hI21 : Integrable (fun xx => ⟪biotSavart K2 xx, L1 xx⟫) volume :=
    hpair_int _ _ _ _ (aestronglyMeasurable_biotSavart hK2m.aestronglyMeasurable)
      hL1m.aestronglyMeasurable hTK2b hL1b hL1s
  let f : E3 → ℝ := fun xx => ⟪biotSavart K1 xx, L1 xx⟫ - ⟪biotSavart K2 xx, L2 xx⟫
  let g : E3 → ℝ := fun xx => ⟪biotSavart K1 xx, L2 xx⟫ + ⟪biotSavart K2 xx, L1 xx⟫
  have hz_eq : (∑ ii, ∑ jj, ∑ pp : Fin 3, ∑ qq : Fin 3,
        kk ii pp * ll jj qq *
          ((∫ xx, ⟪biotSavart ((A ii).indicator (fun _ => basisVec pp)) xx,
                    (B jj).indicator (fun _ => basisVec qq) xx⟫ : ℝ) : ℂ)) =
      ((∫ xx, f xx : ℝ) : ℂ) + Complex.I * ((∫ xx, g xx : ℝ) : ℂ) := by
    have hre11 := biotSavart_step_real_expand hR hAm hBm hAs hBs
      (fun ii => c3Re (kk ii)) (fun jj => c3Re (ll jj))
    have hre22 := biotSavart_step_real_expand hR hAm hBm hAs hBs
      (fun ii => c3Im (kk ii)) (fun jj => c3Im (ll jj))
    have hre12 := biotSavart_step_real_expand hR hAm hBm hAs hBs
      (fun ii => c3Re (kk ii)) (fun jj => c3Im (ll jj))
    have hre21 := biotSavart_step_real_expand hR hAm hBm hAs hBs
      (fun ii => c3Im (kk ii)) (fun jj => c3Re (ll jj))
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero, Complex.re_sum,
        mul_zero, sub_self]
      rw [integral_sub hI11 hI22, hre11, hre22]
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ii _ => Finset.sum_congr rfl fun jj _ =>
        Finset.sum_congr rfl fun pp _ => Finset.sum_congr rfl fun qq _ => ?_
      dsimp only [c3Re, c3Im]
      ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add, Complex.im_sum, mul_zero]
      rw [integral_add hI12 hI21, hre12, hre21]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ii _ => Finset.sum_congr rfl fun jj _ =>
        Finset.sum_congr rfl fun pp _ => Finset.sum_congr rfl fun qq _ => ?_
      dsimp only [c3Re, c3Im]
      ring
  rw [hz_eq, norm_ofReal_add_I_mul]
  let F : E3 → ℝ := fun xx => Real.sqrt (‖biotSavart K1 xx‖ ^ 2 + ‖biotSavart K2 xx‖ ^ 2)
  let G : E3 → ℝ := fun xx => Real.sqrt (‖L1 xx‖ ^ 2 + ‖L2 xx‖ ^ 2)
  have hFm : AEStronglyMeasurable F volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (((aestronglyMeasurable_biotSavart hK1m.aestronglyMeasurable).norm.pow 2).add
        ((aestronglyMeasurable_biotSavart hK2m.aestronglyMeasurable).norm.pow 2))
  have hGm : AEStronglyMeasurable G volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      ((hL1m.aestronglyMeasurable.norm.pow 2).add (hL2m.aestronglyMeasurable.norm.pow 2))
  have hFG_int : Integrable (fun xx => F xx * G xx) volume := by
    set CF := 2 * RR * ∑ ii, ‖c3Re (kk ii)‖ + 2 * RR * ∑ ii, ‖c3Im (kk ii)‖
    set CG := ∑ jj, ‖c3Re (ll jj)‖ + ∑ jj, ‖c3Im (ll jj)‖
    refine integrable_of_bdd_supp (hFm.mul hGm) (C := CF * CG) (R := RR) (fun xx => ?_) (fun xx hx => ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      have hFx : F xx ≤ CF :=
        (sqrt_add_sq_le_add (norm_nonneg _) (norm_nonneg _)).trans (add_le_add (hTK1b xx) (hTK2b xx))
      have hGx : G xx ≤ CG :=
        (sqrt_add_sq_le_add (norm_nonneg _) (norm_nonneg _)).trans (add_le_add (hL1b xx) (hL2b xx))
      exact mul_le_mul hFx hGx (Real.sqrt_nonneg _) (by positivity)
    · simp [G, L1, L2, hL1s xx hx, hL2s xx hx]
  have hfg_le_FG : ∀ xx, Real.sqrt (f xx ^ 2 + g xx ^ 2) ≤ F xx * G xx := by
    intro xx
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (sq_complex_cauchy_schwarz_e3 (biotSavart K1 xx) (biotSavart K2 xx)
      (L1 xx) (L2 xx))
  have hfg_int : Integrable (fun xx => Real.sqrt (f xx ^ 2 + g xx ^ 2)) volume := by
    refine hFG_int.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
      (((hI11.aestronglyMeasurable.sub hI22.aestronglyMeasurable).pow 2).add
        ((hI12.aestronglyMeasurable.add hI21.aestronglyMeasurable).pow 2)))
      (ae_of_all _ fun xx => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hfg_le_FG xx
  have hstep1 : Real.sqrt ((∫ xx, f xx) ^ 2 + (∫ xx, g xx) ^ 2) ≤ ∫ xx, F xx * G xx :=
    (sqrt_integral_pair_le (hI11.sub hI22) (hI12.add hI21) hfg_int).trans
      (integral_mono hfg_int hFG_int hfg_le_FG)
  have hK1_L2 : MemLp K1 2 volume := memLp_of_bdd_supp hK1m.aestronglyMeasurable hK1b hK1s
  have hK2_L2 : MemLp K2 2 volume := memLp_of_bdd_supp hK2m.aestronglyMeasurable hK2b hK2s
  have henn : ENNReal.ofReal (Real.sqrt ((∫ xx, f xx) ^ 2 + (∫ xx, g xx) ^ 2)) ≤
      ENNReal.ofReal (sobolevS3 *
        (∑ ii, (volume (A ii)).toReal * ‖kk ii‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∑ jj, (volume (B jj)).toReal * ‖ll jj‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ)) := by
    calc ENNReal.ofReal (Real.sqrt ((∫ xx, f xx) ^ 2 + (∫ xx, g xx) ^ 2))
        ≤ ENNReal.ofReal (∫ xx, F xx * G xx) := ENNReal.ofReal_le_ofReal hstep1
      _ = ∫⁻ xx, ENNReal.ofReal ‖F xx‖ * ENNReal.ofReal ‖G xx‖ := by
          rw [ofReal_integral_eq_lintegral_ofReal hFG_int
            (ae_of_all _ fun xx => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
          refine lintegral_congr fun xx => ?_
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
            ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      _ ≤ eLpNorm F 6 volume * eLpNorm G (ENNReal.ofReal (6 / 5)) volume :=
          lintegral_mul_le_L6_mul_L65 hFm hGm
      _ ≤ (ENNReal.ofReal sobolevS3 *
            eLpNorm (fun xx => Real.sqrt (‖K1 xx‖ ^ 2 + ‖K2 xx‖ ^ 2)) 2 volume) *
            eLpNorm G (ENNReal.ofReal (6 / 5)) volume := by
          gcongr
          exact biotSavart_endpoint_pair hT hK1_L2 hK2_L2 hR hK1s hK2s
      _ = ENNReal.ofReal (sobolevS3 *
            (∑ ii, (volume (A ii)).toReal * ‖kk ii‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∑ jj, (volume (B jj)).toReal * ‖ll jj‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ)) := by
          have hKnorm := eLpNorm_step_complex hAm hAd hAs kk (by norm_num : (0 : ℝ) < 2)
          have hLnorm := eLpNorm_step_complex hBm hBd hBs ll (by norm_num : (0 : ℝ) < 6 / 5)
          simp only [show ENNReal.ofReal (2 : ℝ) = 2 by simp,
            show (1 : ℝ) / (6 / 5 : ℝ) = 5 / 6 by norm_num] at hKnorm hLnorm
          rw [hKnorm, hLnorm, ← ENNReal.ofReal_mul sobolevS3_pos.le,
            ← ENNReal.ofReal_mul (mul_nonneg sobolevS3_pos.le (Real.rpow_nonneg
              (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
                (Real.rpow_nonneg (norm_nonneg _) _)) _))]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg sobolevS3_pos.le
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _)) _))
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _)) _))).mp henn

private lemma biotSavart_bilinear_step (hT : TalentiInequality)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Set E3} {B : κ → Set E3} {RR : ℝ} (hR : 0 < RR)
    (hAm : ∀ ii, MeasurableSet (A ii)) (hBm : ∀ jj, MeasurableSet (B jj))
    (hAd : ∀ i1 i2, i1 ≠ i2 → Disjoint (A i1) (A i2))
    (hBd : ∀ j1 j2, j1 ≠ j2 → Disjoint (B j1) (B j2))
    (hAs : ∀ ii, A ii ⊆ Metric.ball (0 : E3) RR) (hBs : ∀ jj, B jj ⊆ Metric.ball (0 : E3) RR)
    (hAv : ∀ ii, 0 < volume (A ii)) (hBv : ∀ jj, 0 < volume (B jj))
    (u : ι → E3) (v : κ → E3)
    {aa cc : ℝ} (ha : 1 / 2 ≤ aa) (hc : 1 / 2 ≤ cc) (hac : aa + cc = 4 / 3) :
    ENNReal.ofReal |∫ xx, ⟪biotSavart (fun yy => ∑ ii, (A ii).indicator (fun _ => u ii) yy) xx,
                            ∑ jj, (B jj).indicator (fun _ => v jj) xx⟫| ≤
      ENNReal.ofReal sobolevS3
        * eLpNorm (fun yy => ∑ ii, (A ii).indicator (fun _ => u ii) yy) (ENNReal.ofReal (1 / aa)) volume
        * eLpNorm (fun yy => ∑ jj, (B jj).indicator (fun _ => v jj) yy) (ENNReal.ofReal (1 / cc)) volume := by
  let ww : ι → ℝ := fun ii => (volume (A ii)).toReal
  let vv : κ → ℝ := fun jj => (volume (B jj)).toReal
  have hw : ∀ ii, 0 < ww ii := fun ii =>
    ENNReal.toReal_pos (hAv ii).ne' ((measure_mono (hAs ii)).trans_lt measure_ball_lt_top).ne
  have hv : ∀ jj, 0 < vv jj := fun jj =>
    ENNReal.toReal_pos (hBv jj).ne' ((measure_mono (hBs jj)).trans_lt measure_ball_lt_top).ne
  let M : ι → κ → Fin 3 → Fin 3 → ℂ := fun ii jj pp qq =>
    ((∫ xx, ⟪biotSavart ((A ii).indicator (fun _ => basisVec pp)) xx,
              (B jj).indicator (fun _ => basisVec qq) xx⟫ : ℝ) : ℂ)
  have hadd_c3 : ∀ (x y : C3) (p : Fin 3), (x + y) p = x p + y p := fun _ _ _ => by simp
  have hsmul_c3 : ∀ (c : ℂ) (x : C3) (p : Fin 3), (c • x) p = c * x p := fun _ _ _ => by simp
  let bb : (ι → C3) →ₗ[ℂ] (κ → C3) →ₗ[ℂ] ℂ :=
    { toFun := fun kk =>
        { toFun := fun ll =>
            ∑ ii, ∑ jj, ∑ pp : Fin 3, ∑ qq : Fin 3, kk ii pp * ll jj qq * M ii jj pp qq
          map_add' := fun ll1 ll2 => by
            simp only [Pi.add_apply, hadd_c3, mul_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c ll => by
            simp only [Pi.smul_apply, hsmul_c3, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ii _ => Finset.sum_congr rfl fun jj _ =>
              Finset.sum_congr rfl fun pp _ => Finset.sum_congr rfl fun qq _ => ?_
            ring }
      map_add' := fun kk1 kk2 => by
        ext ll
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          Pi.add_apply, hadd_c3, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c kk => by
        ext ll
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          Pi.smul_apply, hsmul_c3, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ii _ => Finset.sum_congr rfl fun jj _ =>
          Finset.sum_congr rfl fun pp _ => Finset.sum_congr rfl fun qq _ => ?_
        ring }
  have h0 : ∀ kk ll, ‖bb kk ll‖ ≤ sobolevS3
      * (∑ ii, ww ii * ‖kk ii‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      * (∑ jj, vv jj * ‖ll jj‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) :=
    fun kk ll => biotSavart_step_complex_h0 hT hR hAm hBm hAd hBd hAs hBs kk ll
  have h1 : ∀ kk ll, ‖bb kk ll‖ ≤ sobolevS3
      * (∑ ii, ww ii * ‖kk ii‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ)
      * (∑ jj, vv jj * ‖ll jj‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    intro kk ll
    have hsymm : bb kk ll = ∑ jj, ∑ ii, ∑ qq : Fin 3, ∑ pp : Fin 3,
        ll jj qq * kk ii pp *
          ((∫ xx, ⟪biotSavart ((B jj).indicator (fun _ => basisVec qq)) xx,
                    (A ii).indicator (fun _ => basisVec pp) xx⟫ : ℝ) : ℂ) := by
      change ∑ ii, ∑ jj, ∑ pp : Fin 3, ∑ qq : Fin 3, kk ii pp * ll jj qq * M ii jj pp qq = _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun jj _ => Finset.sum_congr rfl fun ii _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun qq _ => Finset.sum_congr rfl fun pp _ => ?_
      have hM_symm : ∫ xx, ⟪biotSavart ((A ii).indicator (fun _ => basisVec pp)) xx,
            (B jj).indicator (fun _ => basisVec qq) xx⟫ =
          ∫ xx, ⟪biotSavart ((B jj).indicator (fun _ => basisVec qq)) xx,
            (A ii).indicator (fun _ => basisVec pp) xx⟫ := by
        have hs := biotSavart_symm
          (KK := (A ii).indicator (fun _ => basisVec pp))
          (LL := (B jj).indicator (fun _ => basisVec qq))
          (measurable_const.indicator (hAm ii)).aestronglyMeasurable
          (measurable_const.indicator (hBm jj)).aestronglyMeasurable hR (CC := 1)
          (fun xx => by by_cases h : xx ∈ A ii <;> simp [h, basisVec_norm])
          (fun xx => by by_cases h : xx ∈ B jj <;> simp [h, basisVec_norm])
          (fun xx hx => by
            have hnot : xx ∉ A ii := fun h => by
              have : ‖xx‖ < RR := by simpa [Metric.mem_ball, dist_zero_right] using hAs ii h
              linarith
            simp [hnot])
          (fun xx hx => by
            have hnot : xx ∉ B jj := fun h => by
              have : ‖xx‖ < RR := by simpa [Metric.mem_ball, dist_zero_right] using hBs jj h
              linarith
            simp [hnot])
        rw [hs]
        refine integral_congr_ae (ae_of_all _ fun xx => real_inner_comm _ _)
      simp only [M, hM_symm]
      ring
    rw [hsymm]
    have hsw := biotSavart_step_complex_h0 hT hR hBm hAm hBd hAd hBs hAs ll kk
    linarith [hsw, show sobolevS3 * (∑ jj, vv jj * ‖ll jj‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∑ ii, ww ii * ‖kk ii‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) =
        sobolevS3 * (∑ ii, ww ii * ‖kk ii‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) *
        (∑ jj, vv jj * ‖ll jj‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) by ring]
  let kk : ι → C3 := fun ii => WithLp.toLp 2 (fun p : Fin 3 => (u ii p : ℂ))
  let ll : κ → C3 := fun jj => WithLp.toLp 2 (fun q : Fin 3 => (v jj q : ℂ))
  have hinterp := bilinear_interpolation ww vv hw hv bb sobolevS3_pos.le h0 h1 ha hc hac kk ll
  have hbb_val : bb kk ll =
      ((∫ xx, ⟪biotSavart (fun yy => ∑ ii, (A ii).indicator (fun _ => u ii) yy) xx,
                ∑ jj, (B jj).indicator (fun _ => v jj) xx⟫ : ℝ) : ℂ) := by
    rw [biotSavart_step_real_expand hR hAm hBm hAs hBs u v]
    simp only [bb, M, kk, ll, LinearMap.coe_mk, AddHom.coe_mk,
      Complex.ofReal_sum, Complex.ofReal_mul]
  have hbb_norm : ‖bb kk ll‖ =
      |∫ xx, ⟪biotSavart (fun yy => ∑ ii, (A ii).indicator (fun _ => u ii) yy) xx,
                ∑ jj, (B jj).indicator (fun _ => v jj) xx⟫| := by
    rw [hbb_val, Complex.norm_real, Real.norm_eq_abs]
  have hre_kk : ∀ ii, c3Re (kk ii) = u ii := fun ii => by ext p; simp [c3Re, kk]
  have him_kk : ∀ ii, c3Im (kk ii) = 0 := fun ii => by ext p; simp [c3Im, kk]
  have hre_ll : ∀ jj, c3Re (ll jj) = v jj := fun jj => by ext q; simp [c3Re, ll]
  have him_ll : ∀ jj, c3Im (ll jj) = 0 := fun jj => by ext q; simp [c3Im, ll]
  have hU_norm : eLpNorm (fun yy => ∑ ii, (A ii).indicator (fun _ => u ii) yy)
      (ENNReal.ofReal (1 / aa)) volume =
      ENNReal.ofReal ((∑ ii, ww ii * ‖kk ii‖ ^ (1 / aa)) ^ aa) := by
    have h1a : 0 < 1 / aa := by positivity
    have hUm : AEStronglyMeasurable (fun yy => ∑ ii, (A ii).indicator (fun _ => u ii) yy) volume :=
      (step_func_bdd_supp hAm hAs u).1.aestronglyMeasurable
    have hsc := eLpNorm_step_complex hAm hAd hAs kk h1a
    rw [one_div_one_div] at hsc
    have heq : (fun xx => Real.sqrt (‖∑ ii, (A ii).indicator (fun _ => c3Re (kk ii)) xx‖ ^ 2 +
        ‖∑ ii, (A ii).indicator (fun _ => c3Im (kk ii)) xx‖ ^ 2)) =
        fun xx => ‖∑ ii, (A ii).indicator (fun _ => u ii) xx‖ := by
      ext xx
      simp [hre_kk, him_kk, Real.sqrt_sq (norm_nonneg (∑ ii, (A ii).indicator (fun _ => u ii) xx))]
    rw [heq] at hsc
    calc eLpNorm (fun yy => ∑ ii, (A ii).indicator (fun _ => u ii) yy)
            (ENNReal.ofReal (1 / aa)) volume
        = eLpNorm (fun yy => ‖∑ ii, (A ii).indicator (fun _ => u ii) yy‖)
            (ENNReal.ofReal (1 / aa)) volume := by
          rw [eLpNorm_ofReal_eq hUm h1a, eLpNorm_ofReal_eq hUm.norm h1a]
          simp
      _ = ENNReal.ofReal ((∑ ii, ww ii * ‖kk ii‖ ^ (1 / aa)) ^ aa) := hsc
  have hV_norm : eLpNorm (fun yy => ∑ jj, (B jj).indicator (fun _ => v jj) yy)
      (ENNReal.ofReal (1 / cc)) volume =
      ENNReal.ofReal ((∑ jj, vv jj * ‖ll jj‖ ^ (1 / cc)) ^ cc) := by
    have h1c : 0 < 1 / cc := by positivity
    have hVm : AEStronglyMeasurable (fun yy => ∑ jj, (B jj).indicator (fun _ => v jj) yy) volume :=
      (step_func_bdd_supp hBm hBs v).1.aestronglyMeasurable
    have hsc := eLpNorm_step_complex hBm hBd hBs ll h1c
    rw [one_div_one_div] at hsc
    have heq : (fun xx => Real.sqrt (‖∑ jj, (B jj).indicator (fun _ => c3Re (ll jj)) xx‖ ^ 2 +
        ‖∑ jj, (B jj).indicator (fun _ => c3Im (ll jj)) xx‖ ^ 2)) =
        fun xx => ‖∑ jj, (B jj).indicator (fun _ => v jj) xx‖ := by
      ext xx
      simp [hre_ll, him_ll, Real.sqrt_sq (norm_nonneg (∑ jj, (B jj).indicator (fun _ => v jj) xx))]
    rw [heq] at hsc
    calc eLpNorm (fun yy => ∑ jj, (B jj).indicator (fun _ => v jj) yy)
            (ENNReal.ofReal (1 / cc)) volume
        = eLpNorm (fun yy => ‖∑ jj, (B jj).indicator (fun _ => v jj) yy‖)
            (ENNReal.ofReal (1 / cc)) volume := by
          rw [eLpNorm_ofReal_eq hVm h1c, eLpNorm_ofReal_eq hVm.norm h1c]
          simp
      _ = ENNReal.ofReal ((∑ jj, vv jj * ‖ll jj‖ ^ (1 / cc)) ^ cc) := hsc
  rw [hU_norm, hV_norm, ← ENNReal.ofReal_mul sobolevS3_pos.le,
    ← ENNReal.ofReal_mul (mul_nonneg sobolevS3_pos.le
      (Real.rpow_nonneg (Finset.sum_nonneg fun ii _ => mul_nonneg (hw ii).le
        (Real.rpow_nonneg (norm_nonneg _) _)) _))]
  exact ENNReal.ofReal_le_ofReal (hbb_norm ▸ hinterp)

private lemma exists_step_approx_bdd {KK : E3 → E3} (hKm : StronglyMeasurable KK) {CC RR : ℝ}
    (hR : 0 < RR) (hC0 : 0 ≤ CC) (hK : ∀ xx, ‖KK xx‖ ≤ CC) (hKs : ∀ xx, RR ≤ ‖xx‖ → KK xx = 0)
    (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → Set E3) (u : ι → E3),
      (∀ ii, MeasurableSet (A ii)) ∧
      (∀ i1 i2, i1 ≠ i2 → Disjoint (A i1) (A i2)) ∧
      (∀ ii, A ii ⊆ Metric.ball (0 : E3) RR) ∧
      (∀ ii, 0 < volume (A ii)) ∧
      (∀ xx, ‖(WithLp.toLp 2 (fun p : Fin 3 =>
        ((⌊KK xx p * ((n : ℝ) + 1)⌋ : ℤ) : ℝ) / ((n : ℝ) + 1))) - KK xx‖ ≤ 2 / ((n : ℝ) + 1)) ∧
      ((fun xx => ∑ ii, (A ii).indicator (fun _ => u ii) xx) =ᵐ[volume]
        fun xx => WithLp.toLp 2 (fun p : Fin 3 =>
          ((⌊KK xx p * ((n : ℝ) + 1)⌋ : ℤ) : ℝ) / ((n : ℝ) + 1))) := by
  classical
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  set M : ℤ := ⌈CC * N⌉ + 1
  have hMpos : 0 < M := by
    have : (0 : ℤ) ≤ ⌈CC * N⌉ := Int.ceil_nonneg (by positivity)
    omega
  let S := Fin 3 → Finset.Icc (-M) M
  let val : S → E3 := fun s => WithLp.toLp 2 (fun p : Fin 3 => ((s p : ℤ) : ℝ) / N)
  let Aall : S → Set E3 := fun s => {xx | ∀ p : Fin 3, ⌊KK xx p * N⌋ = (s p : ℤ)}
  let s0 : S := fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let ι := {s : S // s ≠ s0 ∧ 0 < volume (Aall s)}
  have hAm : ∀ s : S, MeasurableSet (Aall s) := fun s => by
    have heq : Aall s = ⋂ p : Fin 3, (fun xx => ⌊KK xx p * N⌋) ⁻¹' {(s p : ℤ)} := by
      ext xx; simp [Aall]
    rw [heq]
    refine MeasurableSet.iInter fun p => ?_
    have hmp : Measurable (fun xx => ⌊KK xx p * N⌋) :=
      Int.floor_mono.measurable.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) p).continuous.measurable.comp hKm.measurable).mul_const N)
    exact hmp (MeasurableSet.singleton _)
  have hAd : ∀ s1 s2 : S, s1 ≠ s2 → Disjoint (Aall s1) (Aall s2) := fun s1 s2 hne => by
    rw [Set.disjoint_left]
    intro xx h1 h2
    apply hne
    ext p
    exact (h1 p).symm.trans (h2 p)
  have hAs : ∀ s : S, s ≠ s0 → Aall s ⊆ Metric.ball (0 : E3) RR := fun s hne xx hx => by
    simp only [Metric.mem_ball, dist_zero_right]
    by_contra hge
    push_neg at hge
    apply hne
    ext p
    have h0 := hx p
    rw [hKs xx hge] at h0
    simpa [s0] using h0.symm
  have hin : ∀ xx (p : Fin 3), ⌊KK xx p * N⌋ ∈ Finset.Icc (-M) M := fun xx p => by
    rw [Finset.mem_Icc]
    have hcoord : |KK xx p| ≤ CC := (abs_coord_le_norm_e3 (KK xx) p).trans (hK xx)
    have ⟨hl, hu⟩ := abs_le.mp hcoord
    have hceil : CC * N ≤ (⌈CC * N⌉ : ℝ) := Int.le_ceil _
    have hfl1 : ((⌊KK xx p * N⌋ : ℤ) : ℝ) ≤ KK xx p * N := Int.floor_le _
    have hfl2 : KK xx p * N - 1 < ((⌊KK xx p * N⌋ : ℤ) : ℝ) := by
      linarith [Int.lt_floor_add_one (KK xx p * N)]
    have hM_cast : (M : ℝ) = (⌈CC * N⌉ : ℝ) + 1 := by simp [M]
    have h1 : ((⌊KK xx p * N⌋ : ℤ) : ℝ) ≤ (M : ℝ) := by
      have : KK xx p * N ≤ CC * N := by nlinarith
      rw [hM_cast]
      linarith
    have h2 : ((-M : ℤ) : ℝ) ≤ ((⌊KK xx p * N⌋ : ℤ) : ℝ) := by
      have : -(CC * N) ≤ KK xx p * N := by nlinarith
      rw [Int.cast_neg, hM_cast]
      linarith
    exact ⟨Int.cast_le.mp h2, Int.cast_le.mp h1⟩
  let Kn : E3 → E3 := fun xx =>
    WithLp.toLp 2 (fun p : Fin 3 => ((⌊KK xx p * N⌋ : ℤ) : ℝ) / N)
  refine ⟨ι, inferInstance, fun i => Aall i.1, fun i => val i.1,
    fun i => hAm i.1, fun i1 i2 hne => hAd i1.1 i2.1 (fun h => hne (Subtype.ext h)),
    fun i => hAs i.1 i.2.1, fun i => i.2.2, ?_, ?_⟩
  · intro xx
    have hsq : ‖Kn xx - KK xx‖ ^ 2 ≤ (2 / N) ^ 2 := by
      rw [norm_sq_e3]
      have hcoord : ∀ p : Fin 3, (((⌊KK xx p * N⌋ : ℤ) : ℝ) / N - KK xx p) ^ 2 ≤ (1 / N) ^ 2 := by
        intro p
        have hfl1 : ((⌊KK xx p * N⌋ : ℤ) : ℝ) ≤ KK xx p * N := Int.floor_le _
        have hfl2 : KK xx p * N < ((⌊KK xx p * N⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
        have hd1 : ((⌊KK xx p * N⌋ : ℤ) : ℝ) / N - KK xx p ≤ 0 := by
          have := div_le_div_of_nonneg_right hfl1 hN.le
          rw [mul_div_cancel_right₀ _ hN.ne'] at this
          linarith
        have hd2 : -(1 / N) ≤ ((⌊KK xx p * N⌋ : ℤ) : ℝ) / N - KK xx p := by
          have : KK xx p * N - 1 ≤ ((⌊KK xx p * N⌋ : ℤ) : ℝ) := by linarith
          have := div_le_div_of_nonneg_right this hN.le
          rw [sub_div, mul_div_cancel_right₀ _ hN.ne'] at this
          linarith
        nlinarith
      have h0 := hcoord 0
      have h1 := hcoord 1
      have h2 := hcoord 2
      have hsub : ∀ p : Fin 3, (Kn xx - KK xx) p = ((⌊KK xx p * N⌋ : ℤ) : ℝ) / N - KK xx p :=
        fun _ => by simp [Kn]
      rw [hsub 0, hsub 1, hsub 2]
      have h34 : 3 * (1 / N) ^ 2 ≤ (2 / N) ^ 2 := by
        have hN2 : 0 < N ^ 2 := by positivity
        rw [div_pow, div_pow, one_pow, mul_one_div]
        exact div_le_div_of_nonneg_right (by norm_num) hN2.le
      linarith
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ 2 / N)]
    exact Real.sqrt_le_sqrt hsq
  · have hnull : volume (⋃ s ∈ {s : S | volume (Aall s) = 0}, Aall s) = 0 :=
      (measure_biUnion_null_iff (Set.to_countable _)).mpr fun s hs => hs
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun xx hxx => ?_) hnull
    simp only [Set.mem_setOf_eq] at hxx
    let sxx : S := fun p => ⟨⌊KK xx p * N⌋, hin xx p⟩
    have hxx_mem : xx ∈ Aall sxx := fun p => rfl
    have hKn_eq : Kn xx = val sxx := rfl
    have hnot_pos : volume (Aall sxx) = 0 := by
      by_contra hne0
      have hpos : 0 < volume (Aall sxx) := pos_iff_ne_zero.mpr hne0
      apply hxx
      change ∑ i : ι, (Aall i.1).indicator (fun _ => val i.1) xx = Kn xx
      by_cases hs0 : sxx = s0
      · have hval0 : val sxx = 0 := by
          ext p
          rw [hs0]
          simp [val, s0]
        rw [hKn_eq, hval0]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnot : xx ∉ Aall i.1 :=
          Set.disjoint_left.mp (hAd sxx i.1 (fun h => i.2.1 (h.symm.trans hs0))) hxx_mem
        simp [hnot]
      · let i0 : ι := ⟨sxx, hs0, hpos⟩
        rw [hKn_eq, Finset.sum_eq_single i0]
        · simp [i0, hxx_mem]
        · intro j _ hj
          have hnot : xx ∉ Aall j.1 :=
            Set.disjoint_left.mp (hAd sxx j.1 (fun h => hj (Subtype.ext h.symm))) hxx_mem
          simp [hnot]
        · simp
    exact Set.mem_biUnion hnot_pos hxx_mem

private lemma biotSavart_bilinear_bounded_sm (hT : TalentiInequality) {KK LL : E3 → E3}
    (hKm : StronglyMeasurable KK) (hLm : StronglyMeasurable LL) {CC RR : ℝ}
    (hR : 0 < RR) (hK : ∀ xx, ‖KK xx‖ ≤ CC) (hL : ∀ xx, ‖LL xx‖ ≤ CC)
    (hKs : ∀ xx, RR ≤ ‖xx‖ → KK xx = 0) (hLs : ∀ xx, RR ≤ ‖xx‖ → LL xx = 0) {aa cc : ℝ}
    (ha : 1 / 2 ≤ aa) (hc : 1 / 2 ≤ cc) (hac : aa + cc = 4 / 3) :
    ENNReal.ofReal |∫ xx, ⟪biotSavart KK xx, LL xx⟫| ≤ ENNReal.ofReal sobolevS3
      * eLpNorm KK (ENNReal.ofReal (1 / aa)) volume * eLpNorm LL (ENNReal.ofReal (1 / cc)) volume := by
  have hC0 : 0 ≤ CC := (norm_nonneg (KK 0)).trans (hK 0)
  have ha0 : 0 < aa := by linarith
  have hc0 : 0 < cc := by linarith
  have h1a : 0 < 1 / aa := by positivity
  have h1c : 0 < 1 / cc := by positivity
  let Kn : ℕ → E3 → E3 := fun n xx =>
    WithLp.toLp 2 (fun p : Fin 3 => ((⌊KK xx p * ((n : ℝ) + 1)⌋ : ℤ) : ℝ) / ((n : ℝ) + 1))
  let Ln : ℕ → E3 → E3 := fun n xx =>
    WithLp.toLp 2 (fun p : Fin 3 => ((⌊LL xx p * ((n : ℝ) + 1)⌋ : ℤ) : ℝ) / ((n : ℝ) + 1))
  have hKn_approx := fun n => exists_step_approx_bdd hKm hR hC0 hK hKs n
  have hLn_approx := fun n => exists_step_approx_bdd hLm hR hC0 hL hLs n
  have hKn_err : ∀ n xx, ‖Kn n xx - KK xx‖ ≤ 2 / ((n : ℝ) + 1) := fun n xx => by
    obtain ⟨_, _, _, _, _, _, _, _, herr, _⟩ := hKn_approx n
    exact herr xx
  have hLn_err : ∀ n xx, ‖Ln n xx - LL xx‖ ≤ 2 / ((n : ℝ) + 1) := fun n xx => by
    obtain ⟨_, _, _, _, _, _, _, _, herr, _⟩ := hLn_approx n
    exact herr xx
  have hKn_bdd : ∀ n xx, ‖Kn n xx‖ ≤ CC + 2 := fun n xx => by
    have h1 : 2 / ((n : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc ‖Kn n xx‖ = ‖(Kn n xx - KK xx) + KK xx‖ := by rw [sub_add_cancel]
      _ ≤ ‖Kn n xx - KK xx‖ + ‖KK xx‖ := norm_add_le _ _
      _ ≤ 2 / ((n : ℝ) + 1) + CC := add_le_add (hKn_err n xx) (hK xx)
      _ ≤ CC + 2 := by linarith
  have hLn_bdd : ∀ n xx, ‖Ln n xx‖ ≤ CC + 2 := fun n xx => by
    have h1 : 2 / ((n : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc ‖Ln n xx‖ = ‖(Ln n xx - LL xx) + LL xx‖ := by rw [sub_add_cancel]
      _ ≤ ‖Ln n xx - LL xx‖ + ‖LL xx‖ := norm_add_le _ _
      _ ≤ 2 / ((n : ℝ) + 1) + CC := add_le_add (hLn_err n xx) (hL xx)
      _ ≤ CC + 2 := by linarith
  have hKn_supp : ∀ n xx, RR ≤ ‖xx‖ → Kn n xx = 0 := fun n xx hx => by
    ext p
    simp [Kn, hKs xx hx]
  have hLn_supp : ∀ n xx, RR ≤ ‖xx‖ → Ln n xx = 0 := fun n xx hx => by
    ext p
    simp [Ln, hLs xx hx]
  have hKn_meas : ∀ n, AEStronglyMeasurable (Kn n) volume := fun n => by
    obtain ⟨_, _, A, u, hAm, _, hAs, _, _, hae⟩ := hKn_approx n
    exact (step_func_bdd_supp hAm hAs u).1.aestronglyMeasurable.congr hae
  have hLn_meas : ∀ n, AEStronglyMeasurable (Ln n) volume := fun n => by
    obtain ⟨_, _, B, v, hBm, _, hBs, _, _, hae⟩ := hLn_approx n
    exact (step_func_bdd_supp hBm hBs v).1.aestronglyMeasurable.congr hae
  have hKn_tendsto : ∀ xx, Tendsto (fun n => Kn n xx) atTop (nhds (KK xx)) := fun xx => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hKn_err n xx) ?_
    have : Tendsto (fun n : ℕ => (2 : ℝ) * ((n : ℝ) + 1)⁻¹) atTop (nhds (2 * 0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul 2
    simpa [div_eq_mul_inv] using this
  have hLn_tendsto : ∀ xx, Tendsto (fun n => Ln n xx) atTop (nhds (LL xx)) := fun xx => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hLn_err n xx) ?_
    have : Tendsto (fun n : ℕ => (2 : ℝ) * ((n : ℝ) + 1)⁻¹) atTop (nhds (2 * 0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul 2
    simpa [div_eq_mul_inv] using this
  have hstep_n : ∀ n,
      |∫ xx, ⟪biotSavart (Kn n) xx, Ln n xx⟫| ≤
        sobolevS3 * (∫ xx, ‖Kn n xx‖ ^ (1 / aa)) ^ aa * (∫ xx, ‖Ln n xx‖ ^ (1 / cc)) ^ cc := by
    intro n
    obtain ⟨ι, _, A, u, hAm, hAd, hAs, hAv, _, haeK⟩ := hKn_approx n
    obtain ⟨κ, _, B, v, hBm, hBd, hBs, hBv, _, haeL⟩ := hLn_approx n
    have hb := biotSavart_bilinear_step hT hR hAm hBm hAd hBd hAs hBs hAv hBv u v ha hc hac
    have hT_eq : ∀ xx, biotSavart (fun yy => ∑ ii, (A ii).indicator (fun _ => u ii) yy) xx =
        biotSavart (Kn n) xx := biotSavart_congr_ae haeK
    have hint_eq : ∫ xx, ⟪biotSavart (fun yy => ∑ ii, (A ii).indicator (fun _ => u ii) yy) xx,
          ∑ jj, (B jj).indicator (fun _ => v jj) xx⟫ =
        ∫ xx, ⟪biotSavart (Kn n) xx, Ln n xx⟫ := by
      refine integral_congr_ae ?_
      filter_upwards [haeL] with xx hxx
      rw [hT_eq xx, hxx]
    rw [hint_eq, eLpNorm_congr_ae haeK, eLpNorm_congr_ae haeL] at hb
    have hK_lp := (eLpNorm_of_bdd_supp (hKn_meas n) h1a (hKn_bdd n) (hKn_supp n)).2
    have hL_lp := (eLpNorm_of_bdd_supp (hLn_meas n) h1c (hLn_bdd n) (hLn_supp n)).2
    rw [one_div_one_div] at hK_lp hL_lp
    rw [hK_lp, hL_lp, ← ENNReal.ofReal_mul sobolevS3_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg sobolevS3_pos.le
        (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _))] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg sobolevS3_pos.le
      (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _))
      (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _))).mp hb
  have hTK_lim : ∀ xx, Tendsto (fun n => biotSavart (Kn n) xx) atTop (nhds (biotSavart KK xx)) := by
    intro xx
    unfold biotSavart
    refine Tendsto.const_smul ?_ (4 * Real.pi)⁻¹
    let bound : E3 → ℝ := (Metric.ball (0 : E3) RR).indicator (fun yy => (‖xx - yy‖ ^ 2)⁻¹ * (CC + 2))
    have hbound_int : Integrable bound volume :=
      (integrable_indicator_iff measurableSet_ball).mpr ((integral_inv_sq_le hR xx).1.mul_const (CC + 2))
    refine tendsto_integral_of_dominated_convergence bound
      (fun n => (biotSavart_bound (hKn_meas n) hR (hKn_bdd n) (hKn_supp n) xx).1.aestronglyMeasurable)
      hbound_int (fun n => ae_of_all _ fun yy => ?_) (ae_of_all _ fun yy => ?_)
    · by_cases hy : yy ∈ Metric.ball (0 : E3) RR
      · simp only [bound, Set.indicator_of_mem hy]
        calc ‖(‖xx - yy‖ ^ 3)⁻¹ • cross (Kn n yy) (xx - yy)‖
            ≤ (‖xx - yy‖ ^ 2)⁻¹ * ‖Kn n yy‖ := norm_biotSavart_integrand_le _ _
          _ ≤ (‖xx - yy‖ ^ 2)⁻¹ * (CC + 2) := by gcongr; exact hKn_bdd n yy
      · simp only [bound, Set.indicator_of_notMem hy]
        have hRy : RR ≤ ‖yy‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
        rw [hKn_supp n yy hRy, cross_zero_left, smul_zero, norm_zero]
    · refine Tendsto.const_smul ?_ (‖xx - yy‖ ^ 3)⁻¹
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun n => ‖Kn n yy - KK yy‖ * ‖xx - yy‖)
        (fun _ => norm_nonneg _) (fun n => ?_) ?_
      · rw [← cross_sub_left]
        exact norm_cross_le (Kn n yy - KK yy) (xx - yy)
      · have h0 := tendsto_iff_norm_sub_tendsto_zero.mp (hKn_tendsto yy)
        simpa using h0.mul_const ‖xx - yy‖
  have hpair_lim : Tendsto (fun n => ∫ xx, ⟪biotSavart (Kn n) xx, Ln n xx⟫) atTop
      (nhds (∫ xx, ⟪biotSavart KK xx, LL xx⟫)) := by
    let bound := (Metric.ball (0 : E3) RR).indicator (fun _ => (2 * RR * (CC + 2)) * (CC + 2))
    refine tendsto_integral_of_dominated_convergence bound
      (fun n => (aestronglyMeasurable_biotSavart (hKn_meas n)).inner (hLn_meas n))
      (integrable_ball_indicator_const RR _) (fun n => ae_of_all _ fun xx => ?_)
      (ae_of_all _ fun xx => (hTK_lim xx).inner (hLn_tendsto xx))
    by_cases hx : xx ∈ Metric.ball (0 : E3) RR
    · simp only [bound, Set.indicator_of_mem hx]
      calc ‖⟪biotSavart (Kn n) xx, Ln n xx⟫‖
          ≤ ‖biotSavart (Kn n) xx‖ * ‖Ln n xx‖ := by
            rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
        _ ≤ (2 * RR * (CC + 2)) * (CC + 2) :=
            mul_le_mul (biotSavart_bound (hKn_meas n) hR (hKn_bdd n) (hKn_supp n) xx).2
              (hLn_bdd n xx) (norm_nonneg _) (by positivity)
    · simp only [bound, Set.indicator_of_notMem hx]
      have hRx : RR ≤ ‖xx‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      rw [hLn_supp n xx hRx, inner_zero_right, norm_zero]
  have hK_int_lim : Tendsto (fun n => ∫ xx, ‖Kn n xx‖ ^ (1 / aa)) atTop
      (nhds (∫ xx, ‖KK xx‖ ^ (1 / aa))) := by
    let bound := (Metric.ball (0 : E3) RR).indicator (fun _ => (CC + 2) ^ (1 / aa))
    refine tendsto_integral_of_dominated_convergence bound
      (fun n => ((hKn_meas n).norm.aemeasurable.pow_const (1 / aa)).aestronglyMeasurable)
      (integrable_ball_indicator_const RR _) (fun n => ae_of_all _ fun xx => ?_)
      (ae_of_all _ fun xx => ((hKn_tendsto xx).norm).rpow_const (Or.inr h1a.le))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (Kn n xx)) _)]
    by_cases hx : xx ∈ Metric.ball (0 : E3) RR
    · simp only [bound, Set.indicator_of_mem hx]
      exact Real.rpow_le_rpow (norm_nonneg _) (hKn_bdd n xx) h1a.le
    · simp only [bound, Set.indicator_of_notMem hx]
      have hRx : RR ≤ ‖xx‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      rw [hKn_supp n xx hRx, norm_zero, Real.zero_rpow h1a.ne']
  have hL_int_lim : Tendsto (fun n => ∫ xx, ‖Ln n xx‖ ^ (1 / cc)) atTop
      (nhds (∫ xx, ‖LL xx‖ ^ (1 / cc))) := by
    let bound := (Metric.ball (0 : E3) RR).indicator (fun _ => (CC + 2) ^ (1 / cc))
    refine tendsto_integral_of_dominated_convergence bound
      (fun n => ((hLn_meas n).norm.aemeasurable.pow_const (1 / cc)).aestronglyMeasurable)
      (integrable_ball_indicator_const RR _) (fun n => ae_of_all _ fun xx => ?_)
      (ae_of_all _ fun xx => ((hLn_tendsto xx).norm).rpow_const (Or.inr h1c.le))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (Ln n xx)) _)]
    by_cases hx : xx ∈ Metric.ball (0 : E3) RR
    · simp only [bound, Set.indicator_of_mem hx]
      exact Real.rpow_le_rpow (norm_nonneg _) (hLn_bdd n xx) h1c.le
    · simp only [bound, Set.indicator_of_notMem hx]
      have hRx : RR ≤ ‖xx‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      rw [hLn_supp n xx hRx, norm_zero, Real.zero_rpow h1c.ne']
  have hreal_lim : |∫ xx, ⟪biotSavart KK xx, LL xx⟫| ≤
      sobolevS3 * (∫ xx, ‖KK xx‖ ^ (1 / aa)) ^ aa * (∫ xx, ‖LL xx‖ ^ (1 / cc)) ^ cc :=
    le_of_tendsto_of_tendsto hpair_lim.abs
      (((hK_int_lim.rpow_const (Or.inr ha0.le)).const_mul sobolevS3).mul
        (hL_int_lim.rpow_const (Or.inr hc0.le)))
      (Eventually.of_forall hstep_n)
  have hK_lp := (eLpNorm_of_bdd_supp hKm.aestronglyMeasurable h1a hK hKs).2
  have hL_lp := (eLpNorm_of_bdd_supp hLm.aestronglyMeasurable h1c hL hLs).2
  rw [one_div_one_div] at hK_lp hL_lp
  rw [hK_lp, hL_lp, ← ENNReal.ofReal_mul sobolevS3_pos.le,
    ← ENNReal.ofReal_mul (mul_nonneg sobolevS3_pos.le
      (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _))]
  exact ENNReal.ofReal_le_ofReal hreal_lim

/-- The interpolated bound for bounded fields with bounded support. -/
theorem biotSavart_bilinear_bounded (hT : TalentiInequality) {KK LL : E3 → E3}
    (hKm : AEStronglyMeasurable KK volume) (hLm : AEStronglyMeasurable LL volume) {CC RR : ℝ}
    (hR : 0 < RR) (hK : ∀ xx, ‖KK xx‖ ≤ CC) (hL : ∀ xx, ‖LL xx‖ ≤ CC)
    (hKs : ∀ xx, RR ≤ ‖xx‖ → KK xx = 0) (hLs : ∀ xx, RR ≤ ‖xx‖ → LL xx = 0) {aa cc : ℝ}
    (ha : 1 / 2 ≤ aa) (hc : 1 / 2 ≤ cc) (hac : aa + cc = 4 / 3) :
    ENNReal.ofReal |∫ xx, ⟪biotSavart KK xx, LL xx⟫| ≤ ENNReal.ofReal sobolevS3
      * eLpNorm KK (ENNReal.ofReal (1 / aa)) volume * eLpNorm LL (ENNReal.ofReal (1 / cc)) volume := by
  have hC0 : 0 ≤ CC := (norm_nonneg (KK 0)).trans (hK 0)
  let sK : Set E3 := Metric.ball (0 : E3) RR ∩ {xx | ‖hKm.mk KK xx‖ ≤ CC}
  let sL : Set E3 := Metric.ball (0 : E3) RR ∩ {xx | ‖hLm.mk LL xx‖ ≤ CC}
  have hsK_m : MeasurableSet sK :=
    measurableSet_ball.inter (measurableSet_le hKm.stronglyMeasurable_mk.measurable.norm measurable_const)
  have hsL_m : MeasurableSet sL :=
    measurableSet_ball.inter (measurableSet_le hLm.stronglyMeasurable_mk.measurable.norm measurable_const)
  let K0 : E3 → E3 := sK.indicator (hKm.mk KK)
  let L0 : E3 → E3 := sL.indicator (hLm.mk LL)
  have hK0_ae : K0 =ᵐ[volume] KK := by
    filter_upwards [hKm.ae_eq_mk] with xx hxx
    by_cases hx : xx ∈ Metric.ball (0 : E3) RR
    · have hmem : xx ∈ sK := ⟨hx, by simp only [Set.mem_setOf_eq]; rw [← hxx]; exact hK xx⟩
      simp [K0, hmem, hxx]
    · have hnot : xx ∉ sK := fun h => hx h.1
      have hRx : RR ≤ ‖xx‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [K0, hnot, hKs xx hRx]
  have hL0_ae : L0 =ᵐ[volume] LL := by
    filter_upwards [hLm.ae_eq_mk] with xx hxx
    by_cases hx : xx ∈ Metric.ball (0 : E3) RR
    · have hmem : xx ∈ sL := ⟨hx, by simp only [Set.mem_setOf_eq]; rw [← hxx]; exact hL xx⟩
      simp [L0, hmem, hxx]
    · have hnot : xx ∉ sL := fun h => hx h.1
      have hRx : RR ≤ ‖xx‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [L0, hnot, hLs xx hRx]
  have h0 := biotSavart_bilinear_bounded_sm hT (KK := K0) (LL := L0) (CC := CC)
    (hKm.stronglyMeasurable_mk.indicator hsK_m) (hLm.stronglyMeasurable_mk.indicator hsL_m) hR
    (fun xx => by
      by_cases h : xx ∈ sK
      · simpa [K0, h] using h.2
      · simp [K0, h, hC0])
    (fun xx => by
      by_cases h : xx ∈ sL
      · simpa [L0, h] using h.2
      · simp [L0, h, hC0])
    (fun xx hx => by
      have hnot : xx ∉ sK := fun h => by
        have : ‖xx‖ < RR := by simpa [Metric.mem_ball, dist_zero_right] using h.1
        linarith
      simp [K0, hnot])
    (fun xx hx => by
      have hnot : xx ∉ sL := fun h => by
        have : ‖xx‖ < RR := by simpa [Metric.mem_ball, dist_zero_right] using h.1
        linarith
      simp [L0, hnot])
    ha hc hac
  have hint_eq : ∫ xx, ⟪biotSavart K0 xx, L0 xx⟫ = ∫ xx, ⟪biotSavart KK xx, LL xx⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [hL0_ae] with xx hxx
    rw [biotSavart_congr_ae hK0_ae xx, hxx]
  rw [hint_eq, eLpNorm_congr_ae hK0_ae, eLpNorm_congr_ae hL0_ae] at h0
  exact h0

/-! ### Part 3: Extension to `K ∈ L²` and `L ∈ L^{6/5}` by truncation -/

private lemma biotSavart_memLp_six (hT : TalentiInequality) {KK : E3 → E3} (hK : MemLp KK 2 volume)
    {RR : ℝ} (hR : 0 < RR) (hKs : ∀ xx, RR ≤ ‖xx‖ → KK xx = 0) :
    eLpNorm (biotSavart KK) 6 volume ≤ ENNReal.ofReal sobolevS3 * eLpNorm KK 2 volume := by
  have h := biotSavart_endpoint_pair hT hK MemLp.zero hR hKs (fun _ _ => rfl)
  have hlhs : (fun xx => Real.sqrt (‖biotSavart KK xx‖ ^ 2 + ‖biotSavart 0 xx‖ ^ 2)) =
      fun xx => ‖biotSavart KK xx‖ := by
    ext xx
    simp [biotSavart_zero, Real.sqrt_sq (norm_nonneg (biotSavart KK xx))]
  have hrhs : (fun xx => Real.sqrt (‖KK xx‖ ^ 2 + ‖(0 : E3 → E3) xx‖ ^ 2)) =
      fun xx => ‖KK xx‖ := by
    ext xx
    simp [Real.sqrt_sq (norm_nonneg (KK xx))]
  rw [hlhs, hrhs] at h
  have hTKm := aestronglyMeasurable_biotSavart hK.aestronglyMeasurable
  have h6 : eLpNorm (biotSavart KK) 6 volume = eLpNorm (fun xx => ‖biotSavart KK xx‖) 6 volume := by
    rw [eLpNorm_six_eq hTKm, eLpNorm_six_eq hTKm.norm]
    simp
  have h2 : eLpNorm (fun xx => ‖KK xx‖) 2 volume = eLpNorm KK 2 volume := by
    rw [eLpNorm_two_eq hK.aestronglyMeasurable.norm, eLpNorm_two_eq hK.aestronglyMeasurable]
    simp
  rw [h6, ← h2]
  exact h

private lemma biotSavart_pairing_integrable_and_le (hT : TalentiInequality) {KK LL : E3 → E3}
    (hK : MemLp KK 2 volume) (hL : MemLp LL (ENNReal.ofReal (6 / 5)) volume)
    {RR : ℝ} (hR : 0 < RR) (hKs : ∀ xx, RR ≤ ‖xx‖ → KK xx = 0) :
    Integrable (fun xx => ⟪biotSavart KK xx, LL xx⟫) volume ∧
    ENNReal.ofReal |∫ xx, ⟪biotSavart KK xx, LL xx⟫| ≤
      ENNReal.ofReal sobolevS3 * eLpNorm KK 2 volume * eLpNorm LL (ENNReal.ofReal (6 / 5)) volume := by
  have hTK_le := biotSavart_memLp_six hT hK hR hKs
  have hlint_le : ∫⁻ xx, ‖⟪biotSavart KK xx, LL xx⟫‖ₑ ≤
      ENNReal.ofReal sobolevS3 * eLpNorm KK 2 volume *
        eLpNorm LL (ENNReal.ofReal (6 / 5)) volume := by
    calc ∫⁻ xx, ‖⟪biotSavart KK xx, LL xx⟫‖ₑ
        ≤ ∫⁻ xx, ENNReal.ofReal ‖biotSavart KK xx‖ * ENNReal.ofReal ‖LL xx‖ := by
          refine lintegral_mono fun xx => ?_
          rw [← ofReal_norm_eq_en, ← ENNReal.ofReal_mul (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.norm_eq_abs]
          exact abs_real_inner_le_norm _ _
      _ ≤ eLpNorm (biotSavart KK) 6 volume * eLpNorm LL (ENNReal.ofReal (6 / 5)) volume :=
          lintegral_mul_le_L6_mul_L65 (aestronglyMeasurable_biotSavart hK.aestronglyMeasurable)
            hL.aestronglyMeasurable
      _ ≤ (ENNReal.ofReal sobolevS3 * eLpNorm KK 2 volume) *
            eLpNorm LL (ENNReal.ofReal (6 / 5)) volume := by gcongr
  have hfin : ∫⁻ xx, ‖⟪biotSavart KK xx, LL xx⟫‖ₑ < ⊤ :=
    hlint_le.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.eLpNorm_lt_top) hL.eLpNorm_lt_top)
  have hint : Integrable (fun xx => ⟪biotSavart KK xx, LL xx⟫) volume :=
    ⟨(aestronglyMeasurable_biotSavart hK.aestronglyMeasurable).inner hL.aestronglyMeasurable, hfin⟩
  refine ⟨hint, ?_⟩
  calc ENNReal.ofReal |∫ xx, ⟪biotSavart KK xx, LL xx⟫|
      ≤ ENNReal.ofReal (∫ xx, ‖⟪biotSavart KK xx, LL xx⟫‖) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ = ∫⁻ xx, ‖⟪biotSavart KK xx, LL xx⟫‖ₑ := by
        rw [ofReal_integral_eq_lintegral_ofReal hint.norm (ae_of_all _ fun _ => norm_nonneg _)]
        exact lintegral_congr fun xx => ofReal_norm_eq_en _
    _ ≤ ENNReal.ofReal sobolevS3 * eLpNorm KK 2 volume *
          eLpNorm LL (ENNReal.ofReal (6 / 5)) volume := hlint_le

private lemma eLpNorm_trunc_sub_tendsto_zero {g : E3 → E3} (hgm : StronglyMeasurable g)
    {p : ℝ} (hp : 0 < p) (hg : MemLp g (ENNReal.ofReal p) volume) :
    Tendsto (fun n : ℕ =>
      eLpNorm (fun xx => (if ‖g xx‖ ≤ (n : ℝ) then g xx else 0) - g xx)
        (ENNReal.ofReal p) volume)
      atTop (nhds 0) := by
  have hind : ∀ n : ℕ, Measurable (fun xx => if ‖g xx‖ ≤ (n : ℝ) then g xx else 0) := fun n => by
    have heq : (fun xx => if ‖g xx‖ ≤ (n : ℝ) then g xx else 0) =
        {xx | ‖g xx‖ ≤ (n : ℝ)}.indicator g := by
      funext xx; by_cases h : ‖g xx‖ ≤ (n : ℝ) <;> simp [h]
    rw [heq]
    exact hgm.measurable.indicator (measurableSet_le hgm.measurable.norm measurable_const)
  have hbound_int : Integrable (fun xx => ‖g xx‖ ^ p) volume := by
    refine ⟨(hgm.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
    change ∫⁻ xx, ‖‖g xx‖ ^ p‖ₑ < ⊤
    have heq : (∫⁻ xx, ‖‖g xx‖ ^ p‖ₑ) = (eLpNorm g (ENNReal.ofReal p) volume) ^ p := by
      rw [eLpNorm_ofReal_rpow_eq_lintegral hgm.aestronglyMeasurable hp]
      refine lintegral_congr fun xx => ?_
      rw [← ofReal_norm_eq_en, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le).symm
    rw [heq, ← ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le]
    exact ENNReal.ofReal_lt_top
  have hdiff_le : ∀ (n : ℕ) xx, ‖(if ‖g xx‖ ≤ (n : ℝ) then g xx else 0) - g xx‖ ^ p ≤ ‖g xx‖ ^ p :=
    fun n xx => by
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
      by_cases h : ‖g xx‖ ≤ (n : ℝ) <;> simp [h]
  have hdiff_int : ∀ n : ℕ, Integrable
      (fun xx => ‖(if ‖g xx‖ ≤ (n : ℝ) then g xx else 0) - g xx‖ ^ p) volume := fun n => by
    refine hbound_int.mono'
      ((((hind n).sub hgm.measurable).aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable)
      (ae_of_all _ fun xx => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hdiff_le n xx
  have hint_lim : Tendsto (fun n : ℕ =>
      ∫ xx, ‖(if ‖g xx‖ ≤ (n : ℝ) then g xx else 0) - g xx‖ ^ p) atTop (nhds 0) := by
    have h0 : (∫ _ : E3, (0 : ℝ)) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun xx => ‖g xx‖ ^ p)
      (fun n => (hdiff_int n).aestronglyMeasurable) hbound_int
      (fun n => ae_of_all _ fun xx => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hdiff_le n xx)
      (ae_of_all _ fun xx => ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge ‖g xx‖
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hle : ‖g xx‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    simp [hle, Real.zero_rpow hp.ne']
  have hlint_lim : Tendsto (fun n : ℕ =>
      ∫⁻ xx, (ENNReal.ofReal ‖(if ‖g xx‖ ≤ (n : ℝ) then g xx else 0) - g xx‖) ^ p)
      atTop (nhds 0) := by
    have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hint_lim
    rw [ENNReal.ofReal_zero] at hof
    refine hof.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [ofReal_integral_eq_lintegral_ofReal (hdiff_int n)
      (ae_of_all _ fun xx => Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun xx => ?_
    exact (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le).symm
  have hrpow : Tendsto (fun n : ℕ =>
      (∫⁻ xx, (ENNReal.ofReal ‖(if ‖g xx‖ ≤ (n : ℝ) then g xx else 0) - g xx‖) ^ p) ^ (1 / p))
      atTop (nhds ((0 : ℝ≥0∞) ^ (1 / p))) :=
    (ENNReal.continuous_rpow_const.tendsto (0 : ℝ≥0∞)).comp hlint_lim
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at hrpow
  refine hrpow.congr fun n => ?_
  exact (eLpNorm_ofReal_eq ((hind n).sub hgm.measurable).aestronglyMeasurable hp).symm

/-- **The interpolated Biot–Savart bound** for `K ∈ L²` and `L ∈ L^{6/5}` with bounded support. -/
theorem biotSavart_bilinear (hT : TalentiInequality) {KK LL : E3 → E3} (hK : MemLp KK 2 volume)
    (hL : MemLp LL (ENNReal.ofReal (6 / 5)) volume) {RR : ℝ} (hR : 0 < RR)
    (hKs : ∀ xx, RR ≤ ‖xx‖ → KK xx = 0) (hLs : ∀ xx, RR ≤ ‖xx‖ → LL xx = 0) {aa cc : ℝ}
    (ha : 1 / 2 ≤ aa) (hc : 1 / 2 ≤ cc) (hac : aa + cc = 4 / 3) :
    Integrable (fun xx => ⟪biotSavart KK xx, LL xx⟫) volume ∧
    ENNReal.ofReal |∫ xx, ⟪biotSavart KK xx, LL xx⟫| ≤ ENNReal.ofReal sobolevS3
      * eLpNorm KK (ENNReal.ofReal (1 / aa)) volume * eLpNorm LL (ENNReal.ofReal (1 / cc)) volume := by
  refine ⟨(biotSavart_pairing_integrable_and_le hT hK hL hR hKs).1, ?_⟩
  let K0 : E3 → E3 := (Metric.ball (0 : E3) RR).indicator (hK.aestronglyMeasurable.mk KK)
  let L0 : E3 → E3 := (Metric.ball (0 : E3) RR).indicator (hL.aestronglyMeasurable.mk LL)
  have hK0_sm : StronglyMeasurable K0 :=
    hK.aestronglyMeasurable.stronglyMeasurable_mk.indicator measurableSet_ball
  have hL0_sm : StronglyMeasurable L0 :=
    hL.aestronglyMeasurable.stronglyMeasurable_mk.indicator measurableSet_ball
  have hK0_ae : K0 =ᵐ[volume] KK := by
    filter_upwards [hK.aestronglyMeasurable.ae_eq_mk] with xx hxx
    by_cases hx : xx ∈ Metric.ball (0 : E3) RR
    · simp [K0, hx, hxx]
    · have hRx : RR ≤ ‖xx‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [K0, hx, hKs xx hRx]
  have hL0_ae : L0 =ᵐ[volume] LL := by
    filter_upwards [hL.aestronglyMeasurable.ae_eq_mk] with xx hxx
    by_cases hx : xx ∈ Metric.ball (0 : E3) RR
    · simp [L0, hx, hxx]
    · have hRx : RR ≤ ‖xx‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [L0, hx, hLs xx hRx]
  have hK0_mem : MemLp K0 2 volume := hK.ae_eq hK0_ae.symm
  have hL0_mem : MemLp L0 (ENNReal.ofReal (6 / 5)) volume := hL.ae_eq hL0_ae.symm
  have hK0_supp : ∀ xx, RR ≤ ‖xx‖ → K0 xx = 0 := fun xx hx => by
    have hnot : xx ∉ Metric.ball (0 : E3) RR := by
      simp only [Metric.mem_ball, dist_zero_right, not_lt]; exact hx
    simp [K0, hnot]
  have hL0_supp : ∀ xx, RR ≤ ‖xx‖ → L0 xx = 0 := fun xx hx => by
    have hnot : xx ∉ Metric.ball (0 : E3) RR := by
      simp only [Metric.mem_ball, dist_zero_right, not_lt]; exact hx
    simp [L0, hnot]
  let Kn : ℕ → E3 → E3 := fun n xx => if ‖K0 xx‖ ≤ (n : ℝ) then K0 xx else 0
  let Ln : ℕ → E3 → E3 := fun n xx => if ‖L0 xx‖ ≤ (n : ℝ) then L0 xx else 0
  have hKn_sm : ∀ n, StronglyMeasurable (Kn n) := fun n => by
    have heq : Kn n = {xx | ‖K0 xx‖ ≤ (n : ℝ)}.indicator K0 := by
      ext xx; by_cases h : ‖K0 xx‖ ≤ (n : ℝ) <;> simp [Kn, h]
    rw [heq]
    exact hK0_sm.indicator (measurableSet_le hK0_sm.measurable.norm measurable_const)
  have hLn_sm : ∀ n, StronglyMeasurable (Ln n) := fun n => by
    have heq : Ln n = {xx | ‖L0 xx‖ ≤ (n : ℝ)}.indicator L0 := by
      ext xx; by_cases h : ‖L0 xx‖ ≤ (n : ℝ) <;> simp [Ln, h]
    rw [heq]
    exact hL0_sm.indicator (measurableSet_le hL0_sm.measurable.norm measurable_const)
  have hKn_le_K0 : ∀ n xx, ‖Kn n xx‖ ≤ ‖K0 xx‖ := fun n xx => by
    by_cases h : ‖K0 xx‖ ≤ (n : ℝ) <;> simp [Kn, h]
  have hLn_le_L0 : ∀ n xx, ‖Ln n xx‖ ≤ ‖L0 xx‖ := fun n xx => by
    by_cases h : ‖L0 xx‖ ≤ (n : ℝ) <;> simp [Ln, h]
  have hKn_supp : ∀ n xx, RR ≤ ‖xx‖ → Kn n xx = 0 := fun n xx hx => by
    simp [Kn, hK0_supp xx hx]
  have hLn_supp : ∀ n xx, RR ≤ ‖xx‖ → Ln n xx = 0 := fun n xx hx => by
    simp [Ln, hL0_supp xx hx]
  have hKn_mem : ∀ n, MemLp (Kn n) 2 volume := fun n =>
    hK0_mem.norm.mono' (hKn_sm n).aestronglyMeasurable (ae_of_all _ (hKn_le_K0 n))
  have hLn_mem : ∀ n, MemLp (Ln n) (ENNReal.ofReal (6 / 5)) volume := fun n =>
    hL0_mem.norm.mono' (hLn_sm n).aestronglyMeasurable (ae_of_all _ (hLn_le_L0 n))
  have h1a : 0 < 1 / aa := by positivity
  have h1c : 0 < 1 / cc := by positivity
  have hbound_n : ∀ n, ENNReal.ofReal |∫ xx, ⟪biotSavart (Kn n) xx, Ln n xx⟫| ≤
      ENNReal.ofReal sobolevS3 * eLpNorm K0 (ENNReal.ofReal (1 / aa)) volume *
        eLpNorm L0 (ENNReal.ofReal (1 / cc)) volume := by
    intro n
    have hb := biotSavart_bilinear_bounded hT (hKn_sm n).aestronglyMeasurable
      (hLn_sm n).aestronglyMeasurable hR (CC := (n : ℝ))
      (fun xx => by
        by_cases h : ‖K0 xx‖ ≤ (n : ℝ)
        · simp [Kn, h]
        · simp [Kn, h, Nat.cast_nonneg])
      (fun xx => by
        by_cases h : ‖L0 xx‖ ≤ (n : ℝ)
        · simp [Ln, h]
        · simp [Ln, h, Nat.cast_nonneg])
      (hKn_supp n) (hLn_supp n) ha hc hac
    refine hb.trans ?_
    gcongr
    · exact eLpNorm_ofReal_mono (hKn_sm n).aestronglyMeasurable hK0_sm.aestronglyMeasurable h1a
        (hKn_le_K0 n)
    · exact eLpNorm_ofReal_mono (hLn_sm n).aestronglyMeasurable hL0_sm.aestronglyMeasurable h1c
        (hLn_le_L0 n)
  have hdiff_le : ∀ n,
      ENNReal.ofReal |(∫ xx, ⟪biotSavart (Kn n) xx, Ln n xx⟫) - ∫ xx, ⟪biotSavart K0 xx, L0 xx⟫| ≤
        ENNReal.ofReal sobolevS3 * eLpNorm (fun yy => Kn n yy - K0 yy) 2 volume *
          eLpNorm L0 (ENNReal.ofReal (6 / 5)) volume +
        ENNReal.ofReal sobolevS3 * eLpNorm K0 2 volume *
          eLpNorm (fun yy => Ln n yy - L0 yy) (ENNReal.ofReal (6 / 5)) volume := by
    intro n
    have hKdiff_mem : MemLp (fun yy => Kn n yy - K0 yy) 2 volume :=
      show MemLp (Kn n - K0) 2 volume from (hKn_mem n).sub hK0_mem
    have hLdiff_mem : MemLp (fun yy => Ln n yy - L0 yy) (ENNReal.ofReal (6 / 5)) volume :=
      show MemLp (Ln n - L0) (ENNReal.ofReal (6 / 5)) volume from (hLn_mem n).sub hL0_mem
    have hKdiff_supp : ∀ xx, RR ≤ ‖xx‖ → Kn n xx - K0 xx = 0 := fun xx hx => by
      simp [hKn_supp n xx hx, hK0_supp xx hx]
    have hI_n := (biotSavart_pairing_integrable_and_le hT (hKn_mem n) (hLn_mem n) hR (hKn_supp n)).1
    have hI_0 := (biotSavart_pairing_integrable_and_le hT hK0_mem hL0_mem hR hK0_supp).1
    have hI_1 := biotSavart_pairing_integrable_and_le hT hKdiff_mem (hLn_mem n) hR hKdiff_supp
    have hI_2 := biotSavart_pairing_integrable_and_le hT hK0_mem hLdiff_mem hR hK0_supp
    have hsplit : (∫ xx, ⟪biotSavart (Kn n) xx, Ln n xx⟫) - ∫ xx, ⟪biotSavart K0 xx, L0 xx⟫ =
        (∫ xx, ⟪biotSavart (fun yy => Kn n yy - K0 yy) xx, Ln n xx⟫) +
          ∫ xx, ⟪biotSavart K0 xx, Ln n xx - L0 xx⟫ := by
      rw [← integral_sub hI_n hI_0, ← integral_add hI_1.1 hI_2.1]
      refine integral_congr_ae ?_
      filter_upwards [biotSavart_integrable_ae (hKn_mem n) hR (hKn_supp n),
        biotSavart_integrable_ae hK0_mem hR hK0_supp] with xx h1 h2
      rw [biotSavart_sub h1 h2, inner_sub_left, inner_sub_right]
      ring
    rw [hsplit]
    calc ENNReal.ofReal |(∫ xx, ⟪biotSavart (fun yy => Kn n yy - K0 yy) xx, Ln n xx⟫) +
            ∫ xx, ⟪biotSavart K0 xx, Ln n xx - L0 xx⟫|
        ≤ ENNReal.ofReal (|∫ xx, ⟪biotSavart (fun yy => Kn n yy - K0 yy) xx, Ln n xx⟫| +
            |∫ xx, ⟪biotSavart K0 xx, Ln n xx - L0 xx⟫|) :=
          ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ = ENNReal.ofReal |∫ xx, ⟪biotSavart (fun yy => Kn n yy - K0 yy) xx, Ln n xx⟫| +
            ENNReal.ofReal |∫ xx, ⟪biotSavart K0 xx, Ln n xx - L0 xx⟫| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ ENNReal.ofReal sobolevS3 * eLpNorm (fun yy => Kn n yy - K0 yy) 2 volume *
            eLpNorm (Ln n) (ENNReal.ofReal (6 / 5)) volume +
          ENNReal.ofReal sobolevS3 * eLpNorm K0 2 volume *
            eLpNorm (fun yy => Ln n yy - L0 yy) (ENNReal.ofReal (6 / 5)) volume :=
          add_le_add hI_1.2 hI_2.2
      _ ≤ ENNReal.ofReal sobolevS3 * eLpNorm (fun yy => Kn n yy - K0 yy) 2 volume *
            eLpNorm L0 (ENNReal.ofReal (6 / 5)) volume +
          ENNReal.ofReal sobolevS3 * eLpNorm K0 2 volume *
            eLpNorm (fun yy => Ln n yy - L0 yy) (ENNReal.ofReal (6 / 5)) volume := by
          gcongr
          exact eLpNorm_ofReal_mono (hLn_sm n).aestronglyMeasurable hL0_sm.aestronglyMeasurable
            (by norm_num) (hLn_le_L0 n)
  have hK_err_lim : Tendsto (fun n => eLpNorm (fun yy => Kn n yy - K0 yy) 2 volume) atTop (nhds 0) := by
    have h := eLpNorm_trunc_sub_tendsto_zero hK0_sm (by norm_num : (0 : ℝ) < 2)
      (by simpa using hK0_mem)
    simpa [Kn] using h
  have hL_err_lim : Tendsto (fun n => eLpNorm (fun yy => Ln n yy - L0 yy) (ENNReal.ofReal (6 / 5)) volume)
      atTop (nhds 0) :=
    eLpNorm_trunc_sub_tendsto_zero hL0_sm (by norm_num : (0 : ℝ) < 6 / 5) hL0_mem
  have hrhs_lim : Tendsto (fun n =>
      ENNReal.ofReal sobolevS3 * eLpNorm (fun yy => Kn n yy - K0 yy) 2 volume *
        eLpNorm L0 (ENNReal.ofReal (6 / 5)) volume +
      ENNReal.ofReal sobolevS3 * eLpNorm K0 2 volume *
        eLpNorm (fun yy => Ln n yy - L0 yy) (ENNReal.ofReal (6 / 5)) volume)
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n =>
        (ENNReal.ofReal sobolevS3 * eLpNorm L0 (ENNReal.ofReal (6 / 5)) volume) *
          eLpNorm (fun yy => Kn n yy - K0 yy) 2 volume) atTop (nhds 0) := by
      have hc1 : ENNReal.ofReal sobolevS3 * eLpNorm L0 (ENNReal.ofReal (6 / 5)) volume ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL0_mem.eLpNorm_lt_top.ne
      simpa using tendsto_const_mul_ennreal_of_ne_top hc1 hK_err_lim
    have h2 : Tendsto (fun n =>
        (ENNReal.ofReal sobolevS3 * eLpNorm K0 2 volume) *
          eLpNorm (fun yy => Ln n yy - L0 yy) (ENNReal.ofReal (6 / 5)) volume) atTop (nhds 0) := by
      have hc2 : ENNReal.ofReal sobolevS3 * eLpNorm K0 2 volume ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK0_mem.eLpNorm_lt_top.ne
      simpa using tendsto_const_mul_ennreal_of_ne_top hc2 hL_err_lim
    have hsum := h1.add h2
    simp only [add_zero] at hsum
    refine hsum.congr fun n => ?_
    congr 1 <;> ac_rfl
  have hdiff_enn_lim : Tendsto (fun n =>
      ENNReal.ofReal |(∫ xx, ⟪biotSavart (Kn n) xx, Ln n xx⟫) - ∫ xx, ⟪biotSavart K0 xx, L0 xx⟫|)
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
      (fun _ => zero_le) hdiff_le
  have hint_lim : Tendsto (fun n => ∫ xx, ⟪biotSavart (Kn n) xx, Ln n xx⟫) atTop
      (nhds (∫ xx, ⟪biotSavart K0 xx, L0 xx⟫)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htoReal := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hdiff_enn_lim
    simp only [ENNReal.toReal_zero] at htoReal
    refine htoReal.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]
  have hK0_lim : ENNReal.ofReal |∫ xx, ⟪biotSavart K0 xx, L0 xx⟫| ≤
      ENNReal.ofReal sobolevS3 * eLpNorm K0 (ENNReal.ofReal (1 / aa)) volume *
        eLpNorm L0 (ENNReal.ofReal (1 / cc)) volume :=
    le_of_tendsto (ENNReal.continuous_ofReal.tendsto _ |>.comp hint_lim.abs)
      (Eventually.of_forall hbound_n)
  have hint_eq : ∫ xx, ⟪biotSavart K0 xx, L0 xx⟫ = ∫ xx, ⟪biotSavart KK xx, LL xx⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [hL0_ae] with xx hxx
    rw [biotSavart_congr_ae hK0_ae xx, hxx]
  rw [hint_eq, eLpNorm_congr_ae hK0_ae, eLpNorm_congr_ae hL0_ae] at hK0_lim
  exact hK0_lim

end DynamoLaws
