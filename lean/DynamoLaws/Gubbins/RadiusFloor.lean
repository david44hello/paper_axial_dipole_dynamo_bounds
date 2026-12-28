-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Defs

/-!
# Monotonicity of radial moments
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient ENNReal

private lemma moment_mono {sg : ℝ → ℝ} (hs : ∀ rr, 0 ≤ sg rr) {rm : ℝ} {n : ℕ}
    (hi : IntervalIntegrable (fun ro => sg ro * ro ^ n) volume 0 rm) :
    MonotoneOn (fun rr => ∫ ro in (0 : ℝ)..rr, sg ro * ro ^ n) (Icc 0 rm) := by
  intro a ha b hb hab
  have h0m : 0 ≤ rm := ha.1.trans ha.2
  have hia : IntervalIntegrable (fun ro => sg ro * ro ^ n) volume 0 a :=
    hi.mono_set (by rw [uIcc_of_le ha.1, uIcc_of_le h0m]; exact Icc_subset_Icc le_rfl ha.2)
  have hab_int : IntervalIntegrable (fun ro => sg ro * ro ^ n) volume a b :=
    hi.mono_set (by rw [uIcc_of_le hab, uIcc_of_le h0m]; exact Icc_subset_Icc ha.1 hb.2)
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals hia hab_int]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hab fun ro hro =>
      mul_nonneg (hs ro) (pow_nonneg (ha.1.trans hro.1) n))

private lemma ennreal_continuous_mul_left {a : ℝ≥0∞} (ha0 : a ≠ 0) (haT : a ≠ ⊤) :
    Continuous (fun y : ℝ≥0∞ => a * y) := by
  let e : ℝ≥0∞ ≃o ℝ≥0∞ :=
    { toFun := fun y => a * y
      invFun := fun y => a⁻¹ * y
      left_inv := fun y => by
        dsimp only
        rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 haT, one_mul]
      right_inv := fun y => by
        dsimp only
        rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 haT, one_mul]
      map_rel_iff' := by
        intro x y
        change a * x ≤ a * y ↔ x ≤ y
        constructor
        · intro h
          have h' : a⁻¹ * (a * x) ≤ a⁻¹ * (a * y) := by gcongr
          rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel ha0 haT, one_mul, one_mul] at h'
        · intro h
          gcongr }
  exact e.continuous

private lemma ennreal_continuous_inv : Continuous (fun y : ℝ≥0∞ => y⁻¹) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    have hax : x < a⁻¹ := by
      by_contra h
      have h1 : x⁻¹ ≤ (a⁻¹)⁻¹ := ENNReal.inv_le_inv.mpr (not_lt.mp h)
      rw [inv_inv] at h1
      exact not_lt_of_ge h1 ha
    filter_upwards [isOpen_Iio.mem_nhds (mem_Iio.mpr hax)] with y hy
    by_contra h
    have h1 : a⁻¹ ≤ (y⁻¹)⁻¹ := ENNReal.inv_le_inv.mpr (not_lt.mp h)
    rw [inv_inv] at h1
    exact not_lt_of_ge h1 (mem_Iio.mp hy)
  · intro a ha
    have hax : a⁻¹ < x := by
      by_contra h
      have h1 : (a⁻¹)⁻¹ ≤ x⁻¹ := ENNReal.inv_le_inv.mpr (not_lt.mp h)
      rw [inv_inv] at h1
      exact not_lt_of_ge h1 ha
    filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hax)] with y hy
    by_contra h
    have h1 : (y⁻¹)⁻¹ ≤ a⁻¹ := ENNReal.inv_le_inv.mpr (not_lt.mp h)
    rw [inv_inv] at h1
    exact not_lt_of_ge h1 (mem_Ioi.mp hy)

private lemma quadrature_continuousOn {ι : Type*} [Fintype ι] {sg : ℝ → ℝ} {rm : ℝ}
    (hr : 0 < rm) {nn : ι → ℕ}
    (hi : ∀ al, IntervalIntegrable (fun ro => sg ro * ro ^ nn al) volume 0 rm)
    (cc : ι → ℝ) : ContinuousOn (quadrature sg cc nn) (Icc 0 rm) := by
  have hterm : ∀ al, ContinuousOn
      (fun rr => ENNReal.ofReal (cc al) / ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al))
      (Icc 0 rm) := by
    intro al
    by_cases hpos : 0 < cc al
    · have ha0 : ENNReal.ofReal (cc al) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
      have hdiv : Continuous (fun x : ℝ => ENNReal.ofReal (cc al) / ENNReal.ofReal x) := by
        simpa only [Function.comp_def, div_eq_mul_inv] using
          ((ennreal_continuous_mul_left ha0 ENNReal.ofReal_ne_top).comp
            ennreal_continuous_inv).comp ENNReal.continuous_ofReal
      have hm : ContinuousOn (fun rr => ∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al) (Icc 0 rm) := by
        have h0_int : IntegrableOn (fun ro => sg ro * ro ^ nn al) {0} volume := by
          rw [IntegrableOn, Measure.restrict_eq_zero.mpr (measure_singleton (0 : ℝ))]
          simp
        have hi_uIcc : IntegrableOn (fun ro => sg ro * ro ^ nn al) (uIcc 0 rm) volume :=
          ((hi al).1.union h0_int).mono_set (by
            rw [uIcc_of_le hr.le]
            intro x hx
            rcases eq_or_lt_of_le hx.1 with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl ⟨hlt, hx.2⟩)
        have h := intervalIntegral.continuousOn_primitive_interval hi_uIcc
        rwa [uIcc_of_le hr.le] at h
      exact hdiv.comp_continuousOn hm
    · have h0 : ENNReal.ofReal (cc al) = 0 := ENNReal.ofReal_eq_zero.mpr (not_lt.mp hpos)
      simp only [h0, div_eq_mul_inv, zero_mul]
      exact continuousOn_const
  have hsum : ∀ s : Finset ι, ContinuousOn
      (fun rr => ∑ al ∈ s,
        ENNReal.ofReal (cc al) / ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al))
      (Icc 0 rm) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuousOn_const
    | cons a s has ih =>
      simp only [Finset.sum_cons]
      exact (hterm a).add ih
  exact hsum Finset.univ

private lemma term_le_quadrature {ι : Type*} [Fintype ι] (sg : ℝ → ℝ) (cc : ι → ℝ) (nn : ι → ℕ)
    (rr : ℝ) (al0 : ι) :
    ENNReal.ofReal (cc al0) / ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al0) ≤
      quadrature sg cc nn rr := by
  classical
  have h :
      quadrature sg cc nn rr =
        ENNReal.ofReal (cc al0) / ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al0) +
        ∑ al ∈ Finset.univ.erase al0,
          ENNReal.ofReal (cc al) / ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al) :=
    (Finset.add_sum_erase Finset.univ
      (fun al => ENNReal.ofReal (cc al) / ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al))
      (Finset.mem_univ al0)).symm
  rw [h]
  refine le_add_of_nonneg_right ?_
  simp

/-- `Φ_min` is nonincreasing in the radius. -/
theorem quadrature_antitone {ι : Type*} [Fintype ι] {sg : ℝ → ℝ} (hs : ∀ rr, 0 ≤ sg rr) {rm : ℝ}
    {nn : ι → ℕ} (hi : ∀ al, IntervalIntegrable (fun ro => sg ro * ro ^ nn al) volume 0 rm)
    (cc : ι → ℝ) : AntitoneOn (quadrature sg cc nn) (Icc 0 rm) := by
  intro a ha b hb hab
  exact Finset.sum_le_sum fun al _ =>
    ENNReal.div_le_div le_rfl (ENNReal.ofReal_le_ofReal (moment_mono hs (hi al) ha hb hab))

/-- If `Φ_min(r) ≤ L < ∞` for some `r ∈ (0, r_max]`, then the infimum `r_min` of these radii is positive
and solves `Φ_min(r) = L`. If `σ > 0` almost everywhere near `r_min`, it is the only solution. -/
theorem quadrature_root {ι : Type*} [Fintype ι] {sg : ℝ → ℝ} (hs : ∀ rr, 0 ≤ sg rr) {rm : ℝ}
    (hr : 0 < rm) {nn : ι → ℕ}
    (hi : ∀ al, IntervalIntegrable (fun ro => sg ro * ro ^ nn al) volume 0 rm)
    {cc : ι → ℝ} (hc : ∀ al, 0 ≤ cc al) (hc0 : ∃ al, 0 < cc al) {LL : ℝ} (hL : 0 < LL)
    (hne : ∃ rr ∈ Ioc 0 rm, quadrature sg cc nn rr ≤ ENNReal.ofReal LL) :
    let r0 := sInf {rr | rr ∈ Ioc 0 rm ∧ quadrature sg cc nn rr ≤ ENNReal.ofReal LL}
    r0 ∈ Ioc 0 rm ∧ quadrature sg cc nn r0 = ENNReal.ofReal LL ∧
      ((∃ ep > 0, ∀ᵐ rr, rr ∈ Ioo (r0 - ep) (r0 + ep) → 0 < sg rr) →
        ∀ rr ∈ Ioc 0 rm, quadrature sg cc nn rr = ENNReal.ofReal LL → rr = r0) := by
  intro r0
  let S : Set ℝ := {rr | rr ∈ Ioc 0 rm ∧ quadrature sg cc nn rr ≤ ENNReal.ofReal LL}
  have hr0_def : r0 = sInf S := rfl
  have hF0 : quadrature sg cc nn 0 = ⊤ := by
    rcases hc0 with ⟨al0, hal0⟩
    refine eq_top_iff.mpr ?_
    calc (⊤ : ℝ≥0∞)
        = ENNReal.ofReal (cc al0) /
            ENNReal.ofReal (∫ ro in (0 : ℝ)..(0 : ℝ), sg ro * ro ^ nn al0) := by
          rw [intervalIntegral.integral_same, ENNReal.ofReal_zero,
            ENNReal.div_zero (ENNReal.ofReal_pos.mpr hal0).ne']
      _ ≤ quadrature sg cc nn 0 :=
          term_le_quadrature sg cc nn 0 al0
  have hS_eq : S = Icc 0 rm ∩ (quadrature sg cc nn) ⁻¹' Iic (ENNReal.ofReal LL) := by
    ext rr
    simp only [S, mem_setOf_eq, mem_inter_iff, mem_Ioc, mem_Icc, mem_preimage, mem_Iic]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1.le, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨lt_of_le_of_ne h1 ?_, h2⟩, h3⟩
      rintro rfl
      rw [hF0] at h3
      exact ENNReal.ofReal_ne_top (top_le_iff.mp h3)
  have hS_ne : S.Nonempty := by
    rcases hne with ⟨rr, hrr, hle⟩
    exact ⟨rr, hrr, hle⟩
  have hS_bdd : BddBelow S := ⟨0, fun rr hrr => hrr.1.1.le⟩
  have hF_cont : ContinuousOn (quadrature sg cc nn) (Icc 0 rm) :=
    quadrature_continuousOn hr hi cc
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact hF_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hr0_mem : r0 ∈ S := by
    rw [hr0_def]
    exact hS_closed.csInf_mem hS_ne hS_bdd
  have hFr0 : quadrature sg cc nn r0 = ENNReal.ofReal LL := by
    refine le_antisymm hr0_mem.2 ?_
    haveI : (𝓝[Ioo 0 r0] r0).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hr0_mem.1.1.ne]; exact ⟨hr0_mem.1.1.le, le_rfl⟩)
    have hsub : Ioo 0 r0 ⊆ Icc 0 rm := fun x hx => ⟨hx.1.le, hx.2.le.trans hr0_mem.1.2⟩
    have htend : Tendsto (quadrature sg cc nn) (𝓝[Ioo 0 r0] r0) (𝓝 (quadrature sg cc nn r0)) :=
      (hF_cont r0 (Ioc_subset_Icc_self hr0_mem.1)).mono_left (nhdsWithin_mono r0 hsub)
    refine ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun rr hrr => ?_)
    by_contra hlt
    push_neg at hlt
    have hmem : rr ∈ S := ⟨⟨hrr.1, hrr.2.le.trans hr0_mem.1.2⟩, hlt.le⟩
    have hle : r0 ≤ rr := by
      rw [hr0_def]
      exact csInf_le hS_bdd hmem
    exact not_lt_of_ge hle hrr.2
  refine ⟨hr0_mem.1, hFr0, ?_⟩
  rintro ⟨ep, hep_pos, hsg_pos⟩ rr hrr hFrr
  have hrr_mem : rr ∈ S := ⟨hrr, hFrr.le⟩
  have hr0_le_rr : r0 ≤ rr := by
    rw [hr0_def]
    exact csInf_le hS_bdd hrr_mem
  rcases hr0_le_rr.eq_or_lt with h_eq | hlt
  · exact h_eq.symm
  · exfalso
    classical
    rcases hc0 with ⟨al0, hal0⟩
    have hm0_nonneg : 0 ≤ ∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al0 :=
      intervalIntegral.integral_nonneg hr0_mem.1.1.le fun ro hro =>
        mul_nonneg (hs ro) (pow_nonneg hro.1 _)
    have hm0_pos : 0 < ∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al0 := by
      refine lt_of_le_of_ne hm0_nonneg fun hzero => ?_
      have htop :
          ENNReal.ofReal (cc al0) /
            ENNReal.ofReal (∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al0) = ⊤ := by
        rw [← hzero, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hal0).ne']
      have hle_top : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal LL := by
        rw [← hFr0, ← htop]
        exact term_le_quadrature sg cc nn r0 al0
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hle_top)
    set r2 := min rr (r0 + ep)
    have hr0_lt_r2 : r0 < r2 := lt_min hlt (lt_add_of_pos_right r0 hep_pos)
    have hr2_le_rr : r2 ≤ rr := min_le_left rr (r0 + ep)
    have hr2_le_rm : r2 ≤ rm := hr2_le_rr.trans hrr.2
    have hi_r0_r2 : IntervalIntegrable (fun ro => sg ro * ro ^ nn al0) volume r0 r2 :=
      (hi al0).mono_set (by
        rw [uIcc_of_le hr0_lt_r2.le, uIcc_of_le hr.le]
        exact Icc_subset_Icc hr0_mem.1.1.le hr2_le_rm)
    have hpos_int : 0 < ∫ ro in r0..r2, sg ro * ro ^ nn al0 := by
      rw [intervalIntegral.integral_of_le hr0_lt_r2.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hnn : 0 ≤ ∫ ro in Ioo r0 r2, sg ro * ro ^ nn al0 :=
        setIntegral_nonneg measurableSet_Ioo fun ro hro =>
          mul_nonneg (hs ro) (pow_nonneg (hr0_mem.1.1.le.trans hro.1.le) _)
      refine lt_of_le_of_ne hnn fun hzero => ?_
      have hfi : IntegrableOn (fun ro => sg ro * ro ^ nn al0) (Ioo r0 r2) volume :=
        hi_r0_r2.1.mono_set Ioo_subset_Ioc_self
      have hnn_ae : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioo r0 r2)] fun ro => sg ro * ro ^ nn al0 :=
        ae_restrict_of_forall_mem measurableSet_Ioo fun ro hro =>
          mul_nonneg (hs ro) (pow_nonneg (hr0_mem.1.1.le.trans hro.1.le) _)
      have hzero_ae : (fun ro => sg ro * ro ^ nn al0) =ᵐ[volume.restrict (Ioo r0 r2)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnn_ae hfi).mp hzero.symm
      have hfalse : ∀ᵐ ro ∂(volume.restrict (Ioo r0 r2)), False := by
        filter_upwards [hzero_ae, ae_restrict_of_ae hsg_pos,
          ae_restrict_mem measurableSet_Ioo] with ro h0 hsg hmem
        have hro_in : ro ∈ Ioo (r0 - ep) (r0 + ep) :=
          ⟨by linarith [hmem.1], lt_of_lt_of_le hmem.2 (min_le_right rr (r0 + ep))⟩
        have hpos_val : 0 < sg ro * ro ^ nn al0 :=
          mul_pos (hsg hro_in) (pow_pos (hr0_mem.1.1.trans hmem.1) _)
        rw [Pi.zero_apply] at h0
        exact hpos_val.ne' h0
      have hvol0 : volume (Ioo r0 r2) = 0 := by
        have h1 := ae_iff.mp hfalse
        simpa [Measure.restrict_apply_univ] using h1
      rw [Real.volume_Ioo] at hvol0
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr0_lt_r2)).ne' hvol0
    have hi_0_r0 : IntervalIntegrable (fun ro => sg ro * ro ^ nn al0) volume 0 r0 :=
      (hi al0).mono_set (by
        rw [uIcc_of_le hr0_mem.1.1.le, uIcc_of_le hr.le]
        exact Icc_subset_Icc le_rfl hr0_mem.1.2)
    have hi_0_r2 : IntervalIntegrable (fun ro => sg ro * ro ^ nn al0) volume 0 r2 :=
      (hi al0).mono_set (by
        rw [uIcc_of_le (hr0_mem.1.1.le.trans hr0_lt_r2.le), uIcc_of_le hr.le]
        exact Icc_subset_Icc le_rfl hr2_le_rm)
    have hi_r2_rr : IntervalIntegrable (fun ro => sg ro * ro ^ nn al0) volume r2 rr :=
      (hi al0).mono_set (by
        rw [uIcc_of_le hr2_le_rr, uIcc_of_le hr.le]
        exact Icc_subset_Icc (hr0_mem.1.1.le.trans hr0_lt_r2.le) hrr.2)
    have hm0_lt :
        ∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al0 < ∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al0 := by
      have h1 :
          (∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al0) + ∫ ro in r0..r2, sg ro * ro ^ nn al0 =
          ∫ ro in (0 : ℝ)..r2, sg ro * ro ^ nn al0 :=
        intervalIntegral.integral_add_adjacent_intervals hi_0_r0 hi_r0_r2
      have h2 :
          (∫ ro in (0 : ℝ)..r2, sg ro * ro ^ nn al0) + ∫ ro in r2..rr, sg ro * ro ^ nn al0 =
          ∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al0 :=
        intervalIntegral.integral_add_adjacent_intervals hi_0_r2 hi_r2_rr
      have hnn2 : 0 ≤ ∫ ro in r2..rr, sg ro * ro ^ nn al0 :=
        intervalIntegral.integral_nonneg hr2_le_rr fun ro hro =>
          mul_nonneg (hs ro) (pow_nonneg ((hr0_mem.1.1.le.trans hr0_lt_r2.le).trans hro.1) _)
      linarith
    have h_ofReal_lt :
        ENNReal.ofReal (∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al0) <
        ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al0) :=
      (ENNReal.ofReal_lt_ofReal_iff (hm0_pos.trans hm0_lt)).mpr hm0_lt
    have hterm_lt :
        ENNReal.ofReal (cc al0) / ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al0) <
        ENNReal.ofReal (cc al0) / ENNReal.ofReal (∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al0) := by
      refine lt_of_le_of_ne (ENNReal.div_le_div le_rfl h_ofReal_lt.le) fun heq => ?_
      rw [div_eq_mul_inv, div_eq_mul_inv] at heq
      have hinv :
          (ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al0))⁻¹ =
          (ENNReal.ofReal (∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al0))⁻¹ := by
        have hmul := congrArg ((ENNReal.ofReal (cc al0))⁻¹ * ·) heq
        simpa only [← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hal0).ne' ENNReal.ofReal_ne_top,
          one_mul] using hmul
      have heq_m :
          ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al0) =
          ENNReal.ofReal (∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al0) := by
        simpa only [inv_inv] using congrArg Inv.inv hinv
      exact h_ofReal_lt.ne' heq_m
    have h1 :
        quadrature sg cc nn rr =
          ENNReal.ofReal (cc al0) / ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al0) +
          ∑ al ∈ Finset.univ.erase al0,
            ENNReal.ofReal (cc al) / ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al) :=
      (Finset.add_sum_erase Finset.univ
        (fun al => ENNReal.ofReal (cc al) / ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al))
        (Finset.mem_univ al0)).symm
    have h2 :
        quadrature sg cc nn r0 =
          ENNReal.ofReal (cc al0) / ENNReal.ofReal (∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al0) +
          ∑ al ∈ Finset.univ.erase al0,
            ENNReal.ofReal (cc al) / ENNReal.ofReal (∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al) :=
      (Finset.add_sum_erase Finset.univ
        (fun al => ENNReal.ofReal (cc al) / ENNReal.ofReal (∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al))
        (Finset.mem_univ al0)).symm
    have hrest_le :
        ∑ al ∈ Finset.univ.erase al0,
          ENNReal.ofReal (cc al) / ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al) ≤
        ∑ al ∈ Finset.univ.erase al0,
          ENNReal.ofReal (cc al) / ENNReal.ofReal (∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al) :=
      Finset.sum_le_sum fun al _ =>
        ENNReal.div_le_div le_rfl (ENNReal.ofReal_le_ofReal
          (moment_mono hs (hi al) (Ioc_subset_Icc_self hr0_mem.1) (Ioc_subset_Icc_self hrr) hlt.le))
    have hrest_ne_top :
        ∑ al ∈ Finset.univ.erase al0,
          ENNReal.ofReal (cc al) / ENNReal.ofReal (∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al) ≠ ⊤ := by
      have hq : quadrature sg cc nn r0 ≠ ⊤ := by rw [hFr0]; exact ENNReal.ofReal_ne_top
      refine ne_top_of_le_ne_top hq ?_
      rw [h2]
      exact le_add_self
    have hsum_lt : quadrature sg cc nn rr < quadrature sg cc nn r0 := by
      calc quadrature sg cc nn rr
          = ENNReal.ofReal (cc al0) / ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al0) +
              ∑ al ∈ Finset.univ.erase al0,
                ENNReal.ofReal (cc al) / ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al) := h1
        _ ≤ ENNReal.ofReal (cc al0) / ENNReal.ofReal (∫ ro in (0 : ℝ)..rr, sg ro * ro ^ nn al0) +
              ∑ al ∈ Finset.univ.erase al0,
                ENNReal.ofReal (cc al) / ENNReal.ofReal (∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al) :=
            add_le_add le_rfl hrest_le
        _ < ENNReal.ofReal (cc al0) / ENNReal.ofReal (∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al0) +
              ∑ al ∈ Finset.univ.erase al0,
                ENNReal.ofReal (cc al) / ENNReal.ofReal (∫ ro in (0 : ℝ)..r0, sg ro * ro ^ nn al) :=
            ENNReal.add_lt_add_right hrest_ne_top hterm_lt
        _ = quadrature sg cc nn r0 := h2.symm
    exact hsum_lt.ne (hFrr.trans hFr0.symm)

end DynamoLaws
