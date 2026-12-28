-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Riesz.Bilinear

/-!
# Theorem 4: `σ`-weighted thresholds for sustained dynamos
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

theorem norm_cross_le (aa bb : E3) : ‖cross aa bb‖ ≤ ‖aa‖ * ‖bb‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three, cross, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (aa 0 * bb 0 + aa 1 * bb 1 + aa 2 * bb 2)]

theorem inner_cross_cycle (aa bb cc : E3) : ⟪cross aa bb, cc⟫ = ⟪bb, cross cc aa⟫ := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  ring

theorem sobolevS3_pos : 0 < sobolevS3 := by unfold sobolevS3; positivity

variable {Om : Set E3} {sg : E3 → ℝ}

theorem continuous_cross : Continuous fun pp : E3 × E3 => cross pp.1 pp.2 := by
  unfold cross
  fun_prop

/-- The weighted amplitude `f = σ^{-1/2} |J|` has `L²` norm squared equal to the dissipation. -/
def weightedAmplitude (sg : E3 → ℝ) (JJ : E3 → E3) (xx : E3) : ℝ :=
  (Real.sqrt (sg xx))⁻¹ * ‖JJ xx‖

theorem eLpNorm_weightedAmplitude (hO : MeasurableSet Om) (hs0 : ∀ xx, 0 ≤ sg xx)
    (hsm : Measurable sg) {JJ : E3 → E3} (hJm : AEStronglyMeasurable JJ (volume.restrict Om))
    (hfin : ohmic Om sg JJ ≠ ∞) :
    eLpNorm (weightedAmplitude sg JJ) 2 (volume.restrict Om) ^ 2 = ohmic Om sg JJ ∧
    ∀ᵐ xx ∂volume.restrict Om, sg xx = 0 → JJ xx = 0 := by
  have hm : AEMeasurable (fun xx => ‖JJ xx‖ₑ ^ 2 / ENNReal.ofReal (sg xx)) (volume.restrict Om) :=
    (hJm.eNorm.pow_const 2).div hsm.aemeasurable.ennreal_ofReal
  have hlt := ae_lt_top' hm hfin
  have hz : ∀ᵐ xx ∂volume.restrict Om, sg xx = 0 → JJ xx = 0 := by
    filter_upwards [hlt] with xx hx h0
    by_contra hj
    have h3 : ‖JJ xx‖ₑ ^ 2 ≠ 0 := by simpa using hj
    rw [h0, ENNReal.ofReal_zero, ENNReal.div_zero h3] at hx
    exact lt_irrefl _ hx
  have hwm : AEStronglyMeasurable (weightedAmplitude sg JJ) (volume.restrict Om) :=
    ((Real.continuous_sqrt.measurable.comp hsm).inv.aestronglyMeasurable).mul hJm.norm
  refine ⟨?_, hz⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hwm, ohmic,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  apply lintegral_congr_ae
  filter_upwards [hz] with xx hx
  rcases (hs0 xx).eq_or_lt with h | h
  · simp [weightedAmplitude, ← h, hx h.symm]
  · rw [weightedAmplitude, eNorm_mul, mul_pow, eNorm_norm, mul_comm, div_eq_mul_inv]
    congr 1
    rw [Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_inv_of_pos h, inv_pow, Real.sq_sqrt h.le]

/-- **The trilinear bound**: `|∫ (u × B)·J| ≤ μ₀ S₃ ‖σ^{1/2} u‖_{L^s} ‖σ^{1/2}‖_{L^r} Φ_Ω` for
`B = μ₀ T(J 1_Ω)` and `1/s + 1/r = 1/3`. -/
theorem trilinear_bound (hT : TalentiInequality) {mu0 : ℝ} (hmu : 0 < mu0) (hO : IsOpen Om)
    (hb : Bornology.IsBounded Om) (hs0 : ∀ xx, 0 ≤ sg xx) (hsm : Measurable sg)
    {uu JJ BB : E3 → E3} (hum : AEStronglyMeasurable uu (volume.restrict Om))
    (hJ : MemLp JJ 2 (volume.restrict Om)) (hfin : ohmic Om sg JJ ≠ ∞)
    (hB : BB =ᵐ[volume] fun xx => mu0 • biotSavart (Om.indicator JJ) xx) {ss rr : ℝ≥0∞}
    (hss : 3 ≤ ss) (hrr : 3 ≤ rr) (hsr : ss⁻¹ + rr⁻¹ = 3⁻¹)
    (hu : eLpNorm (fun xx => Real.sqrt (sg xx) • uu xx) ss (volume.restrict Om) ≠ ∞)
    (hsg : eLpNorm (fun xx => Real.sqrt (sg xx)) rr (volume.restrict Om) ≠ ∞) :
    ENNReal.ofReal |∫ xx in Om ∩ {xx | 0 < sg xx}, ⟪cross (uu xx) (BB xx), JJ xx⟫|
      ≤ ENNReal.ofReal (mu0 * sobolevS3)
        * eLpNorm (fun xx => Real.sqrt (sg xx) • uu xx) ss (volume.restrict Om)
        * eLpNorm (fun xx => Real.sqrt (sg xx)) rr (volume.restrict Om) * ohmic Om sg JJ := by
  have hOm := hO.measurableSet
  obtain ⟨hamp, hz⟩ := eLpNorm_weightedAmplitude hOm hs0 hsm hJ.aestronglyMeasurable hfin
  set ff := weightedAmplitude sg JJ with hff
  set muO := (volume : Measure E3).restrict Om with hmuO
  -- the real exponents
  set ia : ℝ := (rr⁻¹).toReal + 1 / 2 with hia
  set ic : ℝ := (ss⁻¹).toReal + 1 / 2 with hic
  have hsi : ss⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by
    intro h; rw [h] at hss; exact absurd hss (by norm_num))
  have hri : rr⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by
    intro h; rw [h] at hrr; exact absurd hrr (by norm_num))
  have hsum : (ss⁻¹).toReal + (rr⁻¹).toReal = 1 / 3 := by
    rw [← ENNReal.toReal_add hsi hri, hsr]; norm_num
  have hac : ia + ic = 4 / 3 := by rw [hia, hic]; linarith
  have ha2 : 1 / 2 ≤ ia := by rw [hia]; linarith [ENNReal.toReal_nonneg (a := rr⁻¹)]
  have hc2 : 1 / 2 ≤ ic := by rw [hic]; linarith [ENNReal.toReal_nonneg (a := ss⁻¹)]
  have hexp : ∀ (tt : ℝ≥0∞), tt⁻¹ ≠ ∞ →
      (ENNReal.ofReal (1 / ((tt⁻¹).toReal + 1 / 2)))⁻¹ = tt⁻¹ + 2⁻¹ := by
    intro tt ht
    rw [one_div, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_inv,
      ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal ht]
    congr 1
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  -- Hölder for `J = σ^{1/2} f`
  have hfm : AEStronglyMeasurable ff muO :=
    ((Real.continuous_sqrt.measurable.comp hsm).inv.aestronglyMeasurable).mul hJ.aestronglyMeasurable.norm
  have hsqm : AEStronglyMeasurable (fun xx => Real.sqrt (sg xx)) muO :=
    (Real.continuous_sqrt.measurable.comp hsm).aestronglyMeasurable
  have hJf : ∀ᵐ xx ∂muO, ‖JJ xx‖ = Real.sqrt (sg xx) * ff xx := by
    filter_upwards [hz] with xx hx
    rcases (hs0 xx).eq_or_lt with h | h
    · rw [hx h.symm]; simp [← h]
    · have h1 : Real.sqrt (sg xx) ≠ 0 := (Real.sqrt_pos.2 h).ne'
      rw [hff, weightedAmplitude, mul_inv_cancel_left₀ h1]
  have hJp : eLpNorm JJ (ENNReal.ofReal (1 / ia)) muO
      ≤ eLpNorm (fun xx => Real.sqrt (sg xx)) rr muO * eLpNorm ff 2 muO := by
    have : ENNReal.HolderTriple rr 2 (ENNReal.ofReal (1 / ia)) := ⟨(hexp rr hri).symm⟩
    calc eLpNorm JJ (ENNReal.ofReal (1 / ia)) muO
        ≤ eLpNorm (fun xx => Real.sqrt (sg xx) • ff xx) (ENNReal.ofReal (1 / ia)) muO := by
          apply eLpNorm_mono_ae hJ.aestronglyMeasurable
          filter_upwards [hJf] with xx h
          rw [h, smul_eq_mul]; exact le_abs_self _
      _ ≤ _ := eLpNorm_smul_le_mul_eLpNorm hsqm hfm
  -- the second factor `L = J × u`
  set LL : E3 → E3 := Om.indicator fun xx => cross (JJ xx) (uu xx) with hLL
  have hLm : AEStronglyMeasurable (fun xx => cross (JJ xx) (uu xx)) muO :=
    continuous_cross.comp_aestronglyMeasurable (hJ.aestronglyMeasurable.prodMk hum)
  have hLp : eLpNorm (fun xx => cross (JJ xx) (uu xx)) (ENNReal.ofReal (1 / ic)) muO
      ≤ eLpNorm (fun xx => Real.sqrt (sg xx) • uu xx) ss muO * eLpNorm ff 2 muO := by
    have : ENNReal.HolderTriple ss 2 (ENNReal.ofReal (1 / ic)) := ⟨(hexp ss hsi).symm⟩
    have : ENNReal.HolderTriple 2 ss (ENNReal.ofReal (1 / ic)) := this.symm
    calc eLpNorm (fun xx => cross (JJ xx) (uu xx)) (ENNReal.ofReal (1 / ic)) muO
        ≤ eLpNorm (fun xx => ff xx • (Real.sqrt (sg xx) • uu xx)) (ENNReal.ofReal (1 / ic)) muO := by
          apply eLpNorm_mono_ae hLm
          filter_upwards [hJf] with xx h
          refine (norm_cross_le _ _).trans (le_of_eq ?_)
          rw [h, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by rw [hff, weightedAmplitude]; positivity)]
          ring
      _ ≤ eLpNorm ff 2 muO * eLpNorm (fun xx => Real.sqrt (sg xx) • uu xx) ss muO :=
          eLpNorm_smul_le_mul_eLpNorm hfm (hsqm.smul hum)
      _ = _ := mul_comm _ _
  -- the supports
  obtain ⟨R0, hR0⟩ := hb.subset_ball (0 : E3)
  set RR : ℝ := max R0 1 with hRR
  have hR : 0 < RR := lt_max_of_lt_right one_pos
  have hout : ∀ xx, RR ≤ ‖xx‖ → xx ∉ Om := by
    intro xx hx hxO
    have := hR0 hxO
    rw [mem_ball_zero_iff] at this
    linarith [le_max_left R0 1]
  have hKs : ∀ xx, RR ≤ ‖xx‖ → Om.indicator JJ xx = 0 := fun xx hx =>
    indicator_of_notMem (hout xx hx) _
  have hLs : ∀ xx, RR ≤ ‖xx‖ → LL xx = 0 := fun xx hx => indicator_of_notMem (hout xx hx) _
  have hK2 : MemLp (Om.indicator JJ) 2 volume := (memLp_indicator_iff_restrict hOm.nullMeasurableSet).2 hJ
  have hff2 : eLpNorm ff 2 muO ≠ ∞ := by
    intro h; rw [h] at hamp; exact hfin (by rw [← hamp]; simp)
  have hfinO : IsFiniteMeasure muO :=
    ⟨by rw [hmuO, Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hLmem : MemLp (fun xx => cross (JJ xx) (uu xx)) (ENNReal.ofReal (1 / ic)) muO :=
    (memLp_iff_eLpNorm_of_ne_zero (by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)).2
      (hLp.trans_lt (ENNReal.mul_lt_top hu.lt_top hff2.lt_top))
  have hL65 : MemLp LL (ENNReal.ofReal (6 / 5)) volume := by
    rw [hLL, memLp_indicator_iff_restrict hOm.nullMeasurableSet]
    refine hLmem.mono_exponent (ENNReal.ofReal_le_ofReal ?_)
    have hic56 : ic ≤ 5 / 6 := by linarith
    rw [le_div_iff₀ (by linarith)]
    linarith
  obtain ⟨-, hmain⟩ := biotSavart_bilinear hT hK2 hL65 hR hKs hLs ha2 hc2 hac
  -- identify the integral
  have hid : ∫ xx in Om ∩ {xx | 0 < sg xx}, ⟪cross (uu xx) (BB xx), JJ xx⟫
      = mu0 * ∫ xx, ⟪biotSavart (Om.indicator JJ) xx, LL xx⟫ := by
    have e1 : ∫ xx in Om ∩ {xx | 0 < sg xx}, ⟪cross (uu xx) (BB xx), JJ xx⟫
        = ∫ xx in Om, ⟪cross (uu xx) (BB xx), JJ xx⟫ := by
      symm
      apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hOm.nullMeasurableSet inter_subset_left
      rw [← ae_restrict_iff' (hOm.diff (hOm.inter (measurableSet_lt measurable_const hsm)))]
      have h1 : ∀ᵐ xx ∂(volume : Measure E3).restrict (Om \ (Om ∩ {xx | 0 < sg xx})),
          sg xx = 0 → JJ xx = 0 := ae_mono (Measure.restrict_mono diff_subset le_rfl) hz
      filter_upwards [h1, ae_restrict_mem
        (hOm.diff (hOm.inter (measurableSet_lt measurable_const hsm)))] with xx h2 h3
      have h4 : sg xx = 0 := le_antisymm (by
        by_contra hcon; push Not at hcon; exact h3.2 ⟨h3.1, hcon⟩) (hs0 xx)
      rw [h2 h4, inner_zero_right]
    rw [e1, ← integral_const_mul, ← integral_indicator hOm]
    apply integral_congr_ae
    filter_upwards [hB] with xx hx
    by_cases hxO : xx ∈ Om
    · rw [indicator_of_mem hxO, hLL, indicator_of_mem hxO, inner_cross_cycle, hx,
        real_inner_smul_left]
    · rw [indicator_of_notMem hxO, hLL, indicator_of_notMem hxO, inner_zero_right, mul_zero]
  rw [hid, abs_mul, abs_of_pos hmu, ENNReal.ofReal_mul hmu.le, ENNReal.ofReal_mul hmu.le, ← hamp]
  have hK' : eLpNorm (Om.indicator JJ) (ENNReal.ofReal (1 / ia)) volume
      = eLpNorm JJ (ENNReal.ofReal (1 / ia)) muO := eLpNorm_indicator_eq_eLpNorm_restrict hOm.nullMeasurableSet
  have hL' : eLpNorm LL (ENNReal.ofReal (1 / ic)) volume
      = eLpNorm (fun xx => cross (JJ xx) (uu xx)) (ENNReal.ofReal (1 / ic)) muO :=
    eLpNorm_indicator_eq_eLpNorm_restrict hOm.nullMeasurableSet
  rw [hK', hL'] at hmain
  calc ENNReal.ofReal mu0 * ENNReal.ofReal |∫ xx, ⟪biotSavart (Om.indicator JJ) xx, LL xx⟫|
      ≤ ENNReal.ofReal mu0 * (ENNReal.ofReal sobolevS3
        * (eLpNorm (fun xx => Real.sqrt (sg xx)) rr muO * eLpNorm ff 2 muO)
        * (eLpNorm (fun xx => Real.sqrt (sg xx) • uu xx) ss muO * eLpNorm ff 2 muO)) := by
        refine mul_le_mul_right (hmain.trans ?_) _
        gcongr
    _ = _ := by ring

end DynamoLaws
