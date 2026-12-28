-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Sphere.ZeroMean
public import DynamoLaws.Induction.RadialOneDim
public import DynamoLaws.Gubbins.Radial

/-!
# The radial eigenvalue inequality for smooth functions
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient ENNReal NNReal

private lemma vec3_zero (a b c : ℝ) : (!₂[a, b, c] : E3) 0 = a := rfl

private lemma vec3_one (a b c : ℝ) : (!₂[a, b, c] : E3) 1 = b := rfl

private lemma vec3_two (a b c : ℝ) : (!₂[a, b, c] : E3) 2 = c := rfl

private lemma inner_e3 (aa bb : E3) :
    ⟪aa, bb⟫ = aa 0 * bb 0 + aa 1 * bb 1 + aa 2 * bb 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three] <;> ring

private lemma norm_sq_e3 (aa : E3) :
    ‖aa‖ ^ 2 = aa 0 ^ 2 + aa 1 ^ 2 + aa 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e3]
  ring

private lemma norm_sq_decomp (vv : E3) (om : S2) :
    ‖vv‖ ^ 2 = ⟪vv, (om : E3)⟫ ^ 2 + ‖cross vv om‖ ^ 2 := by
  have hw : (om : E3) 0 ^ 2 + (om : E3) 1 ^ 2 + (om : E3) 2 ^ 2 = 1 := by
    have h1 := norm_sq_e3 (om : E3)
    rw [norm_eq_of_mem_sphere om, one_pow] at h1
    exact h1.symm
  rw [norm_sq_e3 vv, inner_e3, norm_sq_e3 (cross vv om)]
  simp only [cross, vec3_zero, vec3_one, vec3_two]
  linear_combination (vv 0 ^ 2 + vv 1 ^ 2 + vv 2 ^ 2) * hw.symm

private lemma norm_cross_smul_left_sq (rr : ℝ) (aa bb : E3) :
    ‖cross (rr • aa) bb‖ ^ 2 = rr ^ 2 * ‖cross aa bb‖ ^ 2 := by
  rw [norm_sq_e3, norm_sq_e3]
  simp [cross, vec3_zero, vec3_one, vec3_two]
  ring

private lemma contDiff_one_of_infty {WW : E3 → ℝ} (hW : ContDiff ℝ ∞ WW) :
    ContDiff ℝ 1 WW :=
  hW.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))

private lemma continuous_gradient_of_contDiff {ph : E3 → ℝ} (hph : ContDiff ℝ 1 ph) :
    Continuous (fun xx => ∇ ph xx) :=
  (InnerProductSpace.toDual ℝ E3).symm.continuous.comp (hph.continuous_fderiv (by simp))

private lemma gradient_comp_smul {WW : E3 → ℝ} (hW : ContDiff ℝ 1 WW) (rr : ℝ) (xx : E3) :
    ∇ (fun yy => WW (rr • yy)) xx = rr • ∇ WW (rr • xx) := by
  have hd := (hW.differentiable (by simp) (rr • xx)).hasGradientAt
  have hfd : HasFDerivAt (fun yy : E3 => WW (rr • yy))
      ((InnerProductSpace.toDual ℝ E3 (∇ WW (rr • xx))).comp
        (rr • ContinuousLinearMap.id ℝ E3)) xx :=
    (hasGradientAt_iff_hasFDerivAt.1 hd).comp xx
      ((rr • ContinuousLinearMap.id ℝ E3).hasFDerivAt)
  have hL : (InnerProductSpace.toDual ℝ E3 (∇ WW (rr • xx))).comp
      (rr • ContinuousLinearMap.id ℝ E3) =
      InnerProductSpace.toDual ℝ E3 (rr • ∇ WW (rr • xx)) := by
    ext v
    simp [real_inner_smul_left, real_inner_smul_right]
  rw [hL] at hfd
  exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient

private lemma hasDerivWithinAt_radial {WW : E3 → ℝ} (hW : ContDiff ℝ 1 WW) (om : S2)
    (rr : ℝ) (_ : 0 ≤ rr) :
    HasDerivWithinAt (fun ss : ℝ => WW (ss • (om : E3)))
      ⟪∇ WW (rr • (om : E3)), (om : E3)⟫ (Ici 0) rr := by
  have hd : HasGradientAt WW (∇ WW (rr • (om : E3))) (rr • (om : E3)) :=
    (hW.differentiable (by simp) (rr • (om : E3))).hasGradientAt
  have hline : HasDerivAt (fun ss : ℝ => ss • (om : E3)) (om : E3) rr := by
    simpa using (hasDerivAt_id rr).smul_const (om : E3)
  have hcomp : HasDerivAt (fun ss : ℝ => WW (ss • (om : E3)))
      (InnerProductSpace.toDual ℝ E3 (∇ WW (rr • (om : E3))) (om : E3)) rr :=
    (hasGradientAt_iff_hasFDerivAt.1 hd).comp_hasDerivAt rr hline
  have hwd : HasDerivWithinAt (fun ss : ℝ => WW (ss • (om : E3)))
      (InnerProductSpace.toDual ℝ E3 (∇ WW (rr • (om : E3))) (om : E3)) (Ici 0) rr :=
    hcomp.hasDerivWithinAt
  simpa using hwd

private lemma continuousOn_radial_deriv {WW : E3 → ℝ} (hW : ContDiff ℝ 1 WW) (om : S2) :
    ContinuousOn (fun rr : ℝ => ⟪∇ WW (rr • (om : E3)), (om : E3)⟫) (Ici 0) :=
  (((continuous_gradient_of_contDiff hW).comp (continuous_id.smul continuous_const)).inner
    continuous_const).continuousOn

private lemma integrable_sphere_of_continuous {ff : S2 → ℝ} (hf : Continuous ff) :
    Integrable ff sphereMeasure := by
  haveI : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace ff)

private lemma integrable_prod_Ioc_sphere {F : ℝ × S2 → ℝ} (hF : Continuous F) {a b : ℝ} :
    Integrable F ((volume.restrict (Ioc a b)).prod sphereMeasure) := by
  haveI : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  haveI : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp [Real.volume_Ioc]⟩
  have hK : IsCompact (Icc a b ×ˢ (univ : Set S2)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  have hae : ∀ᵐ p : ℝ × S2 ∂((volume.restrict (Ioc a b)).prod sphereMeasure), p.1 ∈ Ioc a b := by
    rw [ae_iff]
    have hset : {p : ℝ × S2 | ¬ p.1 ∈ Ioc a b} = (Ioc a b)ᶜ ×ˢ (univ : Set S2) := by
      ext p; simp
    rw [hset, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl,
      compl_inter_self, measure_empty, zero_mul]
  refine Integrable.mono' (integrable_const C) hF.aestronglyMeasurable ?_
  filter_upwards [hae] with p hp
  exact hC p ⟨Ioc_subset_Icc_self hp, mem_univ _⟩

private def radIntegrand (WW : E3 → ℝ) (rr : ℝ) (om : S2) : ℝ :=
  rr ^ 2 * ⟪∇ WW (rr • (om : E3)), (om : E3)⟫ ^ 2 + 2 * WW (rr • (om : E3)) ^ 2

private lemma continuous_radIntegrand {WW : E3 → ℝ} (hW : ContDiff ℝ 1 WW) :
    Continuous (fun p : ℝ × S2 => radIntegrand WW p.1 p.2) := by
  have hmap : Continuous (fun p : ℝ × S2 => p.1 • (p.2 : E3)) :=
    continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)
  have hgrad : Continuous (fun p : ℝ × S2 => ∇ WW (p.1 • (p.2 : E3))) :=
    (continuous_gradient_of_contDiff hW).comp hmap
  have hinner : Continuous (fun p : ℝ × S2 => ⟪∇ WW (p.1 • (p.2 : E3)), (p.2 : E3)⟫) :=
    hgrad.inner (continuous_subtypeVal.comp continuous_snd)
  have hWcomp : Continuous (fun p : ℝ × S2 => WW (p.1 • (p.2 : E3))) :=
    hW.continuous.comp hmap
  exact ((continuous_fst.pow 2).mul (hinner.pow 2)).add (continuous_const.mul (hWcomp.pow 2))

private lemma sphere_radial_bound {WW : E3 → ℝ} (hW : ContDiff ℝ 1 WW)
    {rr : ℝ} (h0 : ∫ om : S2, WW (rr • (om : E3)) ∂sphereMeasure = 0) :
    ∫ om : S2, radIntegrand WW rr om ∂sphereMeasure
      ≤ rr ^ 2 * ∫ om : S2, ‖∇ WW (rr • (om : E3))‖ ^ 2 ∂sphereMeasure := by
  have hWr : ContDiff ℝ 1 (fun xx : E3 => WW (rr • xx)) :=
    hW.comp (rr • ContinuousLinearMap.id ℝ E3).contDiff
  have hgap := sphere_zero_mean_gap hWr h0
  have hgap' : 2 * ∫ om : S2, WW (rr • (om : E3)) ^ 2 ∂sphereMeasure
      ≤ rr ^ 2 * ∫ om : S2, ‖cross (∇ WW (rr • (om : E3))) om‖ ^ 2 ∂sphereMeasure := by
    calc 2 * ∫ om : S2, WW (rr • (om : E3)) ^ 2 ∂sphereMeasure
        ≤ ∫ om : S2, ‖cross (∇ (fun yy => WW (rr • yy)) (om : E3)) om‖ ^ 2 ∂sphereMeasure := hgap
      _ = ∫ om : S2, rr ^ 2 * ‖cross (∇ WW (rr • (om : E3))) om‖ ^ 2 ∂sphereMeasure := by
            congr 1; ext om
            rw [gradient_comp_smul hW rr om, norm_cross_smul_left_sq]
      _ = rr ^ 2 * ∫ om : S2, ‖cross (∇ WW (rr • (om : E3))) om‖ ^ 2 ∂sphereMeasure :=
            integral_const_mul (rr ^ 2) _
  have hmap : Continuous (fun om : S2 => rr • (om : E3)) :=
    (rr • ContinuousLinearMap.id ℝ E3).continuous.comp continuous_subtypeVal
  have hgrad : Continuous (fun om : S2 => ∇ WW (rr • (om : E3))) :=
    (continuous_gradient_of_contDiff hW).comp hmap
  have h_int_inner : Integrable (fun om : S2 => ⟪∇ WW (rr • (om : E3)), (om : E3)⟫ ^ 2)
      sphereMeasure :=
    integrable_sphere_of_continuous ((hgrad.inner continuous_subtypeVal).pow 2)
  have h_int_W : Integrable (fun om : S2 => WW (rr • (om : E3)) ^ 2) sphereMeasure :=
    integrable_sphere_of_continuous ((hW.continuous.comp hmap).pow 2)
  have h_int_cross : Integrable (fun om : S2 => ‖cross (∇ WW (rr • (om : E3))) om‖ ^ 2)
      sphereMeasure := by
    have heq : (fun om : S2 => ‖cross (∇ WW (rr • (om : E3))) om‖ ^ 2) =
        fun om : S2 => ‖∇ WW (rr • (om : E3))‖ ^ 2 - ⟪∇ WW (rr • (om : E3)), (om : E3)⟫ ^ 2 := by
      ext om; linarith [norm_sq_decomp (∇ WW (rr • (om : E3))) om]
    rw [heq]
    exact integrable_sphere_of_continuous
      ((hgrad.norm.pow 2).sub ((hgrad.inner continuous_subtypeVal).pow 2))
  calc ∫ om : S2, radIntegrand WW rr om ∂sphereMeasure
      = (∫ om : S2, rr ^ 2 * ⟪∇ WW (rr • (om : E3)), (om : E3)⟫ ^ 2 ∂sphereMeasure) +
          ∫ om : S2, 2 * WW (rr • (om : E3)) ^ 2 ∂sphereMeasure :=
        integral_add (h_int_inner.const_mul (rr ^ 2)) (h_int_W.const_mul 2)
    _ = rr ^ 2 * (∫ om : S2, ⟪∇ WW (rr • (om : E3)), (om : E3)⟫ ^ 2 ∂sphereMeasure) +
          2 * ∫ om : S2, WW (rr • (om : E3)) ^ 2 ∂sphereMeasure := by
        rw [integral_const_mul, integral_const_mul]
    _ ≤ rr ^ 2 * (∫ om : S2, ⟪∇ WW (rr • (om : E3)), (om : E3)⟫ ^ 2 ∂sphereMeasure) +
          rr ^ 2 * ∫ om : S2, ‖cross (∇ WW (rr • (om : E3))) om‖ ^ 2 ∂sphereMeasure := by
        linarith
    _ = rr ^ 2 * ((∫ om : S2, ⟪∇ WW (rr • (om : E3)), (om : E3)⟫ ^ 2 ∂sphereMeasure) +
          ∫ om : S2, ‖cross (∇ WW (rr • (om : E3))) om‖ ^ 2 ∂sphereMeasure) := by
        ring
    _ = rr ^ 2 * ∫ om : S2, (⟪∇ WW (rr • (om : E3)), (om : E3)⟫ ^ 2 +
          ‖cross (∇ WW (rr • (om : E3))) om‖ ^ 2) ∂sphereMeasure := by
        rw [← integral_add h_int_inner h_int_cross]
    _ = rr ^ 2 * ∫ om : S2, ‖∇ WW (rr • (om : E3))‖ ^ 2 ∂sphereMeasure := by
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun om =>
          (norm_sq_decomp (∇ WW (rr • (om : E3))) om).symm)

private lemma radial_smooth_bound_core {WW : E3 → ℝ} (hW : ContDiff ℝ ∞ WW)
    (hi : Integrable (fun xx => ‖∇ WW xx‖ ^ 2))
    (h0 : ∀ rr : ℝ, 0 < rr → ∫ om : S2, WW (rr • (om : E3)) ∂sphereMeasure = 0) :
    (∀ᵐ om ∂sphereMeasure, IntegrableOn (fun rr => radIntegrand WW rr om) (Ioi 0)) ∧
    Integrable (fun om : S2 => ∫ rr in Ioi (0 : ℝ), radIntegrand WW rr om) sphereMeasure ∧
    ∫ om : S2, (∫ rr in Ioi (0 : ℝ), radIntegrand WW rr om) ∂sphereMeasure
      ≤ ∫ xx, ‖∇ WW xx‖ ^ 2 := by
  have hW1 : ContDiff ℝ 1 WW := contDiff_one_of_infty hW
  have hg_cont : Continuous (fun p : ℝ × S2 => radIntegrand WW p.1 p.2) :=
    continuous_radIntegrand hW1
  have hg_nonneg : ∀ rr om, 0 ≤ radIntegrand WW rr om := by
    intro rr om; unfold radIntegrand; positivity
  have h_bound_n : ∀ n : ℕ,
      ∫ om : S2, (∫ rr in Ioc (0 : ℝ) (n : ℝ), radIntegrand WW rr om) ∂sphereMeasure
        ≤ ∫ xx, ‖∇ WW xx‖ ^ 2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [Nat.cast_zero, Ioc_self, Measure.restrict_empty, integral_zero_measure,
        integral_zero]
      exact integral_nonneg (fun _ => sq_nonneg _)
    · have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have h_int_g : Integrable (fun p : ℝ × S2 => radIntegrand WW p.1 p.2)
          ((volume.restrict (Ioc (0 : ℝ) (n : ℝ))).prod sphereMeasure) :=
        integrable_prod_Ioc_sphere hg_cont
      have h_grad_cont : Continuous (fun p : ℝ × S2 =>
          p.1 ^ 2 * ‖∇ WW (p.1 • (p.2 : E3))‖ ^ 2) :=
        (continuous_fst.pow 2).mul
          (((continuous_gradient_of_contDiff hW1).comp
            (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))).norm.pow 2)
      have h_int_grad : Integrable (fun p : ℝ × S2 => p.1 ^ 2 * ‖∇ WW (p.1 • (p.2 : E3))‖ ^ 2)
          ((volume.restrict (Ioc (0 : ℝ) (n : ℝ))).prod sphereMeasure) :=
        integrable_prod_Ioc_sphere h_grad_cont
      have hswap : ∫ om : S2, (∫ rr in Ioc (0 : ℝ) (n : ℝ), radIntegrand WW rr om) ∂sphereMeasure
          = ∫ rr in Ioc (0 : ℝ) (n : ℝ), (∫ om : S2, radIntegrand WW rr om ∂sphereMeasure) :=
        (integral_integral_swap (f := radIntegrand WW) h_int_g).symm
      rw [hswap]
      have h_mono :
          ∫ rr in Ioc (0 : ℝ) (n : ℝ), (∫ om : S2, radIntegrand WW rr om ∂sphereMeasure)
            ≤ ∫ rr in Ioc (0 : ℝ) (n : ℝ),
                (∫ om : S2, rr ^ 2 * ‖∇ WW (rr • (om : E3))‖ ^ 2 ∂sphereMeasure) := by
        refine setIntegral_mono_on h_int_g.integral_prod_left h_int_grad.integral_prod_left
          measurableSet_Ioc fun rr hrr => ?_
        rw [integral_const_mul]
        exact sphere_radial_bound hW1 (h0 rr hrr.1)
      have h_eq_shell :
          ∫ rr in Ioc (0 : ℝ) (n : ℝ),
              (∫ om : S2, rr ^ 2 * ‖∇ WW (rr • (om : E3))‖ ^ 2 ∂sphereMeasure)
            = ∫ xx in shell 0 (n : ℝ), ‖∇ WW xx‖ ^ 2 := by
        simp_rw [integral_const_mul]
        rw [← intervalIntegral.integral_of_le hn.le, ← integral_shell le_rfl hn hi.integrableOn]
      calc ∫ rr in Ioc (0 : ℝ) (n : ℝ), (∫ om : S2, radIntegrand WW rr om ∂sphereMeasure)
          ≤ ∫ rr in Ioc (0 : ℝ) (n : ℝ),
              (∫ om : S2, rr ^ 2 * ‖∇ WW (rr • (om : E3))‖ ^ 2 ∂sphereMeasure) := h_mono
        _ = ∫ xx in shell 0 (n : ℝ), ‖∇ WW xx‖ ^ 2 := h_eq_shell
        _ ≤ ∫ xx, ‖∇ WW xx‖ ^ 2 :=
            setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)
  let G : S2 → ℝ≥0∞ := fun om => ∫⁻ rr in Ioi (0 : ℝ), ENNReal.ofReal (radIntegrand WW rr om)
  let Gn : ℕ → S2 → ℝ≥0∞ :=
    fun n om => ∫⁻ rr in Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (radIntegrand WW rr om)
  have hofReal_meas : Measurable (fun p : ℝ × S2 => ENNReal.ofReal (radIntegrand WW p.1 p.2)) :=
    (ENNReal.continuous_ofReal.comp hg_cont).measurable
  have hG_meas : Measurable G := hofReal_meas.lintegral_prod_left'
  have hGn_meas : ∀ n, Measurable (Gn n) := fun n => hofReal_meas.lintegral_prod_left'
  have hGn_mono : Monotone Gn := fun m n hmn om =>
    lintegral_mono_set (Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn))
  have hG_eq_iSup : ∀ om : S2, G om = ⨆ n : ℕ, Gn n om := by
    intro om
    let fn : ℕ → ℝ → ℝ≥0∞ := fun n =>
      (Ioc (0 : ℝ) (n : ℝ)).indicator (fun rr => ENNReal.ofReal (radIntegrand WW rr om))
    have hfn_meas : ∀ n, Measurable (fn n) := fun n =>
      ((ENNReal.continuous_ofReal.comp
        (hg_cont.comp (continuous_id.prodMk continuous_const))).measurable).indicator
        measurableSet_Ioc
    have hfn_mono : Monotone fn := fun m n hmn rr => by
      simp only [fn, Set.indicator_apply]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn) h1) h2
      · exact zero_le
      · exact le_rfl
    have hfn_sup : (Ioi (0 : ℝ)).indicator (fun rr => ENNReal.ofReal (radIntegrand WW rr om))
        = fun rr => ⨆ n : ℕ, fn n rr := by
      ext rr
      by_cases hr : 0 < rr
      · simp only [Set.indicator_apply, mem_Ioi, if_pos hr]
        refine le_antisymm ?_ (iSup_le fun n => ?_)
        · obtain ⟨N, hN⟩ := exists_nat_ge rr
          have hmem : rr ∈ Ioc (0 : ℝ) (N : ℝ) := ⟨hr, hN⟩
          exact le_iSup_of_le N
            (by simp only [fn, Set.indicator_apply, if_pos hmem, le_rfl])
        · simp only [fn, Set.indicator_apply]
          split_ifs
          · exact le_rfl
          · exact zero_le
      · simp only [Set.indicator_apply, mem_Ioi, if_neg hr]
        refine le_antisymm zero_le (iSup_le fun n => ?_)
        have hnot : rr ∉ Ioc (0 : ℝ) (n : ℝ) := fun h => hr h.1
        simp only [fn, Set.indicator_apply, if_neg hnot, le_rfl]
    calc G om
        = ∫⁻ rr, (Ioi (0 : ℝ)).indicator (fun r => ENNReal.ofReal (radIntegrand WW r om)) rr :=
            (lintegral_indicator measurableSet_Ioi _).symm
      _ = ∫⁻ rr, ⨆ n : ℕ, fn n rr := by rw [hfn_sup]
      _ = ⨆ n : ℕ, ∫⁻ rr, fn n rr := lintegral_iSup hfn_meas hfn_mono
      _ = ⨆ n : ℕ, Gn n om := by
            congr 1; ext n; exact lintegral_indicator measurableSet_Ioc _
  have hG_le : ∫⁻ om : S2, G om ∂sphereMeasure ≤ ENNReal.ofReal (∫ xx, ‖∇ WW xx‖ ^ 2) := by
    have h1 : ∫⁻ om : S2, G om ∂sphereMeasure = ⨆ n : ℕ, ∫⁻ om : S2, Gn n om ∂sphereMeasure := by
      have heq : G = fun om => ⨆ n : ℕ, Gn n om := funext hG_eq_iSup
      rw [heq]
      exact lintegral_iSup hGn_meas hGn_mono
    rw [h1]
    refine iSup_le fun n => ?_
    have h_int_g : Integrable (fun p : ℝ × S2 => radIntegrand WW p.1 p.2)
        ((volume.restrict (Ioc (0 : ℝ) (n : ℝ))).prod sphereMeasure) :=
      integrable_prod_Ioc_sphere hg_cont
    have hGn_eq : ∀ om : S2,
        Gn n om = ENNReal.ofReal (∫ rr in Ioc (0 : ℝ) (n : ℝ), radIntegrand WW rr om) := by
      intro om
      have h_om_int : IntegrableOn (fun rr => radIntegrand WW rr om) (Ioc (0 : ℝ) (n : ℝ)) :=
        ((hg_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      exact (ofReal_integral_eq_lintegral_ofReal h_om_int
        (Eventually.of_forall fun rr => hg_nonneg rr om)).symm
    simp_rw [hGn_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_g.integral_prod_right
      (Eventually.of_forall fun om => integral_nonneg fun rr => hg_nonneg rr om)]
    exact ENNReal.ofReal_le_ofReal (h_bound_n n)
  have hG_fin : ∫⁻ om : S2, G om ∂sphereMeasure ≠ ⊤ :=
    ne_of_lt (hG_le.trans_lt ENNReal.ofReal_lt_top)
  have hG_ae_lt : ∀ᵐ om ∂sphereMeasure, G om < ⊤ :=
    ae_lt_top hG_meas hG_fin
  have h_ae_int : ∀ᵐ om ∂sphereMeasure, IntegrableOn (fun rr => radIntegrand WW rr om) (Ioi 0) := by
    filter_upwards [hG_ae_lt] with om hom
    have hm : AEMeasurable (fun rr => ENNReal.ofReal (radIntegrand WW rr om))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (ENNReal.continuous_ofReal.comp
        (hg_cont.comp (continuous_id.prodMk continuous_const))).measurable.aemeasurable
    have h1 := integrable_toReal_of_lintegral_ne_top hm hom.ne
    exact h1.congr (Eventually.of_forall fun rr => ENNReal.toReal_ofReal (hg_nonneg rr om))
  have h_ae_eq : (fun om : S2 => (G om).toReal) =ᵐ[sphereMeasure]
      (fun om : S2 => ∫ rr in Ioi (0 : ℝ), radIntegrand WW rr om) := by
    filter_upwards [h_ae_int] with om hom
    have heq := ofReal_integral_eq_lintegral_ofReal hom
      (Eventually.of_forall fun rr => hg_nonneg rr om)
    dsimp only [G]
    rw [← heq, ENNReal.toReal_ofReal (integral_nonneg fun rr => hg_nonneg rr om)]
  have h_toReal_int : Integrable (fun om : S2 => (G om).toReal) sphereMeasure :=
    integrable_toReal_of_lintegral_ne_top hG_meas.aemeasurable hG_fin
  refine ⟨h_ae_int, h_toReal_int.congr h_ae_eq, ?_⟩
  rw [← integral_congr_ae h_ae_eq, integral_toReal hG_meas.aemeasurable hG_ae_lt]
  calc (∫⁻ om : S2, G om ∂sphereMeasure).toReal
      ≤ (ENNReal.ofReal (∫ xx, ‖∇ WW xx‖ ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hG_le
    _ = ∫ xx, ‖∇ WW xx‖ ^ 2 :=
        ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)

private lemma integral_shell_sq_eq {WW : E3 → ℝ} (hW : ContDiff ℝ ∞ WW)
    {ri : ℝ} (hri : 0 ≤ ri) (hri1 : ri < 1) :
    ∫ xx in shell ri 1, WW xx ^ 2 =
      ∫ om : S2, (∫ rr in ri..1, rr ^ 2 * WW (rr • (om : E3)) ^ 2) ∂sphereMeasure := by
  have hsub : shell ri 1 ⊆ Metric.closedBall (0 : E3) 1 := by
    intro xx hxx
    exact mem_closedBall_zero_iff.mpr hxx.1.le
  have hW_int : IntegrableOn (fun xx => WW xx ^ 2) (shell ri 1) :=
    ((hW.continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E3) 1)).mono_set hsub
  have hcont : Continuous (fun p : ℝ × S2 => p.1 ^ 2 * WW (p.1 • (p.2 : E3)) ^ 2) :=
    (continuous_fst.pow 2).mul
      ((hW.continuous.comp (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))).pow 2)
  have hprod : Integrable (fun p : ℝ × S2 => p.1 ^ 2 * WW (p.1 • (p.2 : E3)) ^ 2)
      ((volume.restrict (Ioc ri 1)).prod sphereMeasure) :=
    integrable_prod_Ioc_sphere hcont
  calc ∫ xx in shell ri 1, WW xx ^ 2
      = ∫ rr in ri..1, rr ^ 2 * ∫ om : S2, WW (rr • (om : E3)) ^ 2 ∂sphereMeasure :=
          integral_shell hri hri1 hW_int
    _ = ∫ rr in Ioc ri 1, rr ^ 2 * ∫ om : S2, WW (rr • (om : E3)) ^ 2 ∂sphereMeasure :=
          intervalIntegral.integral_of_le hri1.le
    _ = ∫ rr in Ioc ri 1, (∫ om : S2, rr ^ 2 * WW (rr • (om : E3)) ^ 2 ∂sphereMeasure) := by
          congr 1; ext rr; exact (integral_const_mul (rr ^ 2) _).symm
    _ = ∫ om : S2, (∫ rr in Ioc ri 1, rr ^ 2 * WW (rr • (om : E3)) ^ 2) ∂sphereMeasure :=
          integral_integral_swap (f := fun rr (om : S2) => rr ^ 2 * WW (rr • (om : E3)) ^ 2) hprod
    _ = ∫ om : S2, (∫ rr in ri..1, rr ^ 2 * WW (rr • (om : E3)) ^ 2) ∂sphereMeasure := by
          congr 1; ext om; exact (intervalIntegral.integral_of_le hri1.le).symm

private lemma radial_smooth_bound_of_1d {WW : E3 → ℝ} (hW : ContDiff ℝ ∞ WW)
    (hi : Integrable (fun xx => ‖∇ WW xx‖ ^ 2))
    (h0 : ∀ rr : ℝ, 0 < rr → ∫ om : S2, WW (rr • (om : E3)) ∂sphereMeasure = 0)
    {ri cc : ℝ} (hri : 0 ≤ ri) (hri1 : ri < 1)
    (h1d : ∀ om : S2, IntegrableOn (fun rr => radIntegrand WW rr om) (Ioi 0) →
      cc * ∫ rr in ri..1, rr ^ 2 * WW (rr • (om : E3)) ^ 2
        ≤ ∫ rr in Ioi (0 : ℝ), radIntegrand WW rr om) :
    cc * ∫ xx in shell ri 1, WW xx ^ 2 ≤ ∫ xx, ‖∇ WW xx‖ ^ 2 := by
  obtain ⟨h_ae_int, h_int_rhs, h_le⟩ := radial_smooth_bound_core hW hi h0
  rw [integral_shell_sq_eq hW hri hri1, ← integral_const_mul]
  have hcont : Continuous (fun p : ℝ × S2 => p.1 ^ 2 * WW (p.1 • (p.2 : E3)) ^ 2) :=
    (continuous_fst.pow 2).mul
      ((hW.continuous.comp (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))).pow 2)
  have hprod : Integrable (fun p : ℝ × S2 => p.1 ^ 2 * WW (p.1 • (p.2 : E3)) ^ 2)
      ((volume.restrict (Ioc ri 1)).prod sphereMeasure) :=
    integrable_prod_Ioc_sphere hcont
  have h_int_lhs : Integrable
      (fun om : S2 => cc * ∫ rr in ri..1, rr ^ 2 * WW (rr • (om : E3)) ^ 2) sphereMeasure := by
    have h1 := hprod.integral_prod_right.const_mul cc
    simpa only [← intervalIntegral.integral_of_le hri1.le] using h1
  exact (integral_mono_ae h_int_lhs h_int_rhs (h_ae_int.mono fun om hom => h1d om hom)).trans h_le

/-- `π² ∫_{|x|<1} W² ≤ ∫_{ℝ³} |∇W|²` for functions with zero mean on spheres. -/
theorem radial_smooth_bound_ball {WW : E3 → ℝ} (hW : ContDiff ℝ ∞ WW)
    (hi : Integrable (fun xx => ‖∇ WW xx‖ ^ 2))
    (h0 : ∀ rr : ℝ, 0 < rr → ∫ om : S2, WW (rr • (om : E3)) ∂sphereMeasure = 0) :
    Real.pi ^ 2 * ∫ xx in shell 0 1, WW xx ^ 2 ≤ ∫ xx, ‖∇ WW xx‖ ^ 2 := by
  have hW1 : ContDiff ℝ 1 WW := contDiff_one_of_infty hW
  exact radial_smooth_bound_of_1d hW hi h0 le_rfl zero_lt_one fun om hom =>
    radial_ball_inequality (hasDerivWithinAt_radial hW1 om) (continuousOn_radial_deriv hW1 om) hom

/-- `(3/(1-χ) - 9) ∫_{χ<|x|<1} W² ≤ ∫_{ℝ³} |∇W|²` for functions with zero mean on spheres. -/
theorem radial_smooth_bound_shell {WW : E3 → ℝ} (hW : ContDiff ℝ ∞ WW)
    (hi : Integrable (fun xx => ‖∇ WW xx‖ ^ 2))
    (h0 : ∀ rr : ℝ, 0 < rr → ∫ om : S2, WW (rr • (om : E3)) ∂sphereMeasure = 0)
    {ch : ℝ} (hc0 : 0 < ch) (hc1 : ch < 1) :
    (3 / (1 - ch) - 9) * ∫ xx in shell ch 1, WW xx ^ 2 ≤ ∫ xx, ‖∇ WW xx‖ ^ 2 := by
  have hW1 : ContDiff ℝ 1 WW := contDiff_one_of_infty hW
  exact radial_smooth_bound_of_1d hW hi h0 hc0.le hc1 fun om hom =>
    radial_shell_inequality hc0 hc1 (hasDerivWithinAt_radial hW1 om)
      (continuousOn_radial_deriv hW1 om) hom

end DynamoLaws
