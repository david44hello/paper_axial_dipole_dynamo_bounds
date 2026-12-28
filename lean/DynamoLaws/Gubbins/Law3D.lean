-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Gubbins.Hilbert
public import DynamoLaws.Gubbins.Dual
public import DynamoLaws.Gubbins.Independence

/-!
# Theorem 2(b): the dual law for a uniformly elliptic three-dimensional conductivity
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal RealInnerProductSpace

variable {Om : Set E3} {sg : E3 → ℝ}

/-- Multiplication by a bounded function on `L²(Ω; ℝ³)`. -/
theorem exists_condMul (hO : MeasurableSet Om) (hsm : Measurable sg) {CC : ℝ} (hC : 0 ≤ CC)
    (hb : ∀ xx ∈ Om, |sg xx| ≤ CC) :
    ∃ TT : L2V Om →L[ℝ] L2V Om, ∀ uu, TT uu =ᵐ[volume.restrict Om] fun xx => sg xx • uu xx := by
  have hbd : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, ‖sg xx‖ ≤ CC := by
    filter_upwards [ae_restrict_mem hO] with xx hx using hb xx hx
  have hmem : ∀ uu : L2V Om, MemLp (fun xx => sg xx • uu xx) 2 (volume.restrict Om) := by
    intro uu
    refine ((Lp.memLp uu).const_smul CC).mono
      (hsm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable uu)) ?_
    filter_upwards [hbd] with xx hx
    simp only [Pi.smul_apply, norm_smul]
    rw [Real.norm_eq_abs CC, abs_of_nonneg hC]
    gcongr
  refine ⟨LinearMap.mkContinuous
    { toFun := fun uu => (hmem uu).toLp _
      map_add' := fun uu vv => by
        apply Lp.ext
        filter_upwards [(hmem (uu + vv)).coeFn_toLp, Lp.coeFn_add uu vv,
          Lp.coeFn_add ((hmem uu).toLp _) ((hmem vv).toLp _), (hmem uu).coeFn_toLp,
          (hmem vv).coeFn_toLp] with xx h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, smul_add]
      map_smul' := fun cc uu => by
        apply Lp.ext
        filter_upwards [(hmem (cc • uu)).coeFn_toLp, Lp.coeFn_smul cc uu,
          Lp.coeFn_smul cc ((hmem uu).toLp _), (hmem uu).coeFn_toLp] with xx h1 h2 h3 h4
        rw [h1, h2, RingHom.id_apply, h3, Pi.smul_apply, Pi.smul_apply, h4, smul_comm] }
    CC (fun uu => ?_), fun uu => (hmem uu).coeFn_toLp⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(hmem uu).coeFn_toLp, hbd] with xx h1 h2
  change ‖(hmem uu).toLp _ xx‖ ≤ _
  rw [h1, norm_smul]
  gcongr

theorem inner_condMul {TT : L2V Om →L[ℝ] L2V Om}
    (hT : ∀ uu, TT uu =ᵐ[volume.restrict Om] fun xx => sg xx • uu xx) (uu vv : L2V Om) :
    ⟪TT uu, vv⟫ = ∫ xx in Om, sg xx * ⟪uu xx, vv xx⟫ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hT uu] with xx h
  rw [h, real_inner_smul_left]

theorem memLp_toroidal (hb : Bornology.IsBounded Om) (pp : MvPolynomial (Fin 3) ℝ) :
    MemLp (toroidal pp) 2 ((volume : Measure E3).restrict Om) := by
  have hc : IsCompact (closure Om) := hb.isCompact_closure
  obtain ⟨CC, hC⟩ := hc.exists_bound_of_continuousOn (continuous_toroidal pp).continuousOn
  have : IsFiniteMeasure ((volume : Measure E3).restrict Om) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  refine MemLp.of_bound (continuous_toroidal pp).aestronglyMeasurable CC ?_
  have h1 : ∀ᵐ xx ∂(volume : Measure E3).restrict (closure Om), ‖toroidal pp xx‖ ≤ CC := by
    filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with xx hx using hC xx hx
  exact ae_mono (Measure.restrict_mono subset_closure le_rfl) h1

theorem kappa_pos {mu0 aa : ℝ} (hmu : 0 < mu0) (ha : 0 < aa) (ll : ℕ) : 0 < kappa mu0 aa ll := by
  unfold kappa; positivity

/-- **Theorem 2(b).** Let `Ω` be bounded, open and nonempty and `0 < σmin ≤ σ ≤ σmax` on `Ω`. The
Neumann gradients `∇φ_α` exist uniquely, `M_proj` and `M` are positive definite with
`M_proj ≤ M`, and for all prescribed coefficients `g` the minimal dissipation is
`gᵀ M_proj⁻¹ g`. It is attained by exactly one current, it is the largest value of the dual
problem, and it is at least `gᵀ M⁻¹ g`. -/
theorem theorem_2b {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {mu0 aa : ℝ}
    (hmu : 0 < mu0) (ha : 0 < aa) (SS : MultipoleFamily ι) (hO : IsOpen Om) (hne : Om.Nonempty)
    (hb : Bornology.IsBounded Om) (hsm : Measurable sg) (hs0 : ∀ xx, 0 ≤ sg xx) {smin smax : ℝ}
    (hmin : 0 < smin) (hlo : ∀ xx ∈ Om, smin ≤ sg xx) (hhi : ∀ xx ∈ Om, sg xx ≤ smax) :
    (∀ al, ∃! GG : L2V Om, IsNeumannGradient Om sg (toroidal (SS.poly al)) GG) ∧
    ∀ GG : ι → L2V Om, (∀ al, IsNeumannGradient Om sg (toroidal (SS.poly al)) (GG al)) →
      (gramProj mu0 aa Om sg SS GG).PosDef ∧ (gramMatrix mu0 aa Om sg SS).PosDef ∧
      (gramMatrix mu0 aa Om sg SS - gramProj mu0 aa Om sg SS GG).PosSemidef ∧
      ∀ gg : ι → ℝ,
        IsLeast ((fun JJ : L2V Om => ohmic Om sg JJ) '' admissible mu0 aa Om SS gg)
          (ENNReal.ofReal (gg ⬝ᵥ ((gramProj mu0 aa Om sg SS GG)⁻¹ *ᵥ gg))) ∧
        (∃! JJ : L2V Om, JJ ∈ admissible mu0 aa Om SS gg ∧
          ohmic Om sg JJ = ENNReal.ofReal (gg ⬝ᵥ ((gramProj mu0 aa Om sg SS GG)⁻¹ *ᵥ gg))) ∧
        IsGreatest (dualValues mu0 aa Om sg SS gg)
          (gg ⬝ᵥ ((gramProj mu0 aa Om sg SS GG)⁻¹ *ᵥ gg)) ∧
        gg ⬝ᵥ ((gramMatrix mu0 aa Om sg SS)⁻¹ *ᵥ gg)
          ≤ gg ⬝ᵥ ((gramProj mu0 aa Om sg SS GG)⁻¹ *ᵥ gg) := by
  have hOm := hO.measurableSet
  have hmax : 0 ≤ smax := by
    obtain ⟨xx, hx⟩ := hne
    exact hmin.le.trans ((hlo xx hx).trans (hhi xx hx))
  obtain ⟨TT, hT⟩ := exists_condMul hOm hsm hmax
    (fun xx hx => abs_le.2 ⟨by linarith [hs0 xx], hhi xx hx⟩)
  have hin := inner_condMul hT
  have hsym : ∀ uu vv, ⟪TT uu, vv⟫ = ⟪uu, TT vv⟫ := by
    intro uu vv
    rw [hin, real_inner_comm, hin]
    congr 1; ext xx; rw [real_inner_comm]
  have hint : ∀ uu vv : L2V Om, IntegrableOn (fun xx => sg xx * ⟪uu xx, vv xx⟫) Om := by
    intro uu vv
    have h1 := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (TT uu) vv
    refine h1.congr ?_
    filter_upwards [hT uu] with xx h
    rw [h, real_inner_smul_left]
  have hcoer : ∀ uu : L2V Om, smin * ‖uu‖ ^ 2 ≤ ⟪TT uu, uu⟫ := by
    intro uu
    have e1 : ‖uu‖ ^ 2 = ∫ xx in Om, ⟪uu xx, uu xx⟫ := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    rw [hin, e1, ← integral_const_mul]
    apply integral_mono_ae ((MeasureTheory.L2.integrable_inner (𝕜 := ℝ) uu uu).const_mul _)
      (hint uu uu)
    filter_upwards [ae_restrict_mem hOm] with xx hx
    exact mul_le_mul_of_nonneg_right (hlo xx hx) real_inner_self_nonneg
  have hnn : ∀ uu, 0 ≤ ⟪TT uu, uu⟫ := fun uu => le_trans (by positivity) (hcoer uu)
  -- the classes of the weight fields
  set ww : ι → L2V Om := fun al => (memLp_toroidal hb (SS.poly al)).toLp _ with hww
  have hw : ∀ al, ww al =ᵐ[volume.restrict Om] toroidal (SS.poly al) := fun al =>
    (memLp_toroidal hb (SS.poly al)).coeFn_toLp
  have hNeu : ∀ al (GG : L2V Om), IsNeumannGradient Om sg (toroidal (SS.poly al)) GG ↔
      GG ∈ gradSpace Om ∧ ∀ vv ∈ gradSpace Om, ⟪TT (ww al - GG), vv⟫ = 0 := by
    intro al GG
    refine and_congr_right fun _ => forall₂_congr fun vv _ => ?_
    rw [hin]
    have : ∫ xx in Om, sg xx * ⟪toroidal (SS.poly al) xx - GG xx, vv xx⟫
        = ∫ xx in Om, sg xx * ⟪(ww al - GG) xx, vv xx⟫ := by
      apply integral_congr_ae
      filter_upwards [hw al, Lp.coeFn_sub (ww al) GG] with xx h1 h2
      rw [h2, Pi.sub_apply, h1]
    rw [this]
  have hclosed : IsClosed (gradSpace Om : Set (L2V Om)) := (gradSet Om).isClosed_topologicalClosure
  refine ⟨fun al => ?_, fun GG hGG => ?_⟩
  · simp only [hNeu al]
    exact exists_weighted_proj TT hmin hcoer (gradSpace Om) hclosed (ww al)
  -- abstract reformulation of the matrices
  set kk : ι → ℝ := fun al => kappa mu0 aa (SS.deg al) with hkk
  have hk : ∀ al, 0 < kk al := fun al => kappa_pos hmu ha _
  set zz : ι → L2V Om := fun al => ww al - GG al with hzz
  have hGp : ∀ al, GG al ∈ gradSpace Om := fun al => (hGG al).1
  have hzo : ∀ al, ∀ vv ∈ gradSpace Om, ⟪TT (zz al), vv⟫ = 0 := fun al =>
    ((hNeu al (GG al)).1 (hGG al)).2
  have hMp : gramProj mu0 aa Om sg SS GG = gramOf TT kk zz := by
    ext al be
    simp only [gramProj, gramOf, hin]
    congr 1
    apply integral_congr_ae
    filter_upwards [hw al, hw be, Lp.coeFn_sub (ww al) (GG al), Lp.coeFn_sub (ww be) (GG be)]
      with xx h1 h2 h3 h4
    rw [h3, h4, Pi.sub_apply, Pi.sub_apply, h1, h2]
  have hM : gramMatrix mu0 aa Om sg SS = gramOf TT kk ww := by
    ext al be
    simp only [gramMatrix, gramOf, hin]
    congr 1
    apply integral_congr_ae
    filter_upwards [hw al, hw be] with xx h1 h2
    rw [h1, h2]
  -- combinations
  have hcG : ∀ xx : ι → ℝ, combo kk GG xx ∈ gradSpace Om := fun xx =>
    Submodule.sum_mem _ fun al _ => Submodule.smul_mem _ _ (hGp al)
  have hcz : ∀ xx : ι → ℝ, combo kk zz xx = combo kk ww xx - combo kk GG xx := by
    intro xx
    simp only [combo, hzz, smul_sub, Finset.sum_sub_distrib]
  have hzero : ∀ (xx : ι → ℝ) (g0 : L2V Om), g0 ∈ gradSpace Om → combo kk ww xx - g0 = 0 →
      xx = 0 := by
    intro xx g0 hg0 h0
    have h1 : combo kk ww xx = g0 := sub_eq_zero.1 h0
    have h2 := toroidal_independent SS hO hne (fun al => xx al * (kk al)⁻¹) hg0 (by
      rw [← h1]
      have h3 : ∀ᵐ yy ∂(volume : Measure E3).restrict Om, ∀ al, ww al yy
          = toroidal (SS.poly al) yy := ae_all_iff.2 hw
      have h4 : combo kk ww xx =ᵐ[volume.restrict Om]
          fun yy => ∑ al, (xx al * (kk al)⁻¹) • ww al yy := by
        have h5 := Lp.coeFn_finsetSum (E := E3) (p := 2)
          (μ := (volume : Measure E3).restrict Om) Finset.univ
          (fun al => (xx al * (kk al)⁻¹) • ww al)
        have h6 : ∀ᵐ yy ∂(volume : Measure E3).restrict Om, ∀ al,
            ((xx al * (kk al)⁻¹) • ww al : L2V Om) yy = (xx al * (kk al)⁻¹) • ww al yy :=
          ae_all_iff.2 fun al => Lp.coeFn_smul _ _
        filter_upwards [h5, h6] with yy h7 h8
        rw [combo, h7, Finset.sum_apply]
        exact Finset.sum_congr rfl fun al _ => h8 al
      filter_upwards [h3, h4] with yy h5 h6
      rw [h6]
      exact Finset.sum_congr rfl fun al _ => by rw [h5 al])
    ext al
    have h3 := congrFun h2 al
    simp only [Pi.zero_apply] at h3
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 (inv_ne_zero (hk al).ne')
  have hdef : ∀ uu : L2V Om, ⟪TT uu, uu⟫ = 0 → uu = 0 := by
    intro uu h0
    have h1 := hcoer uu
    rw [h0] at h1
    have h2 : ‖uu‖ ^ 2 = 0 := le_antisymm (by
      by_contra hcon; push Not at hcon; nlinarith [mul_pos hmin hcon]) (sq_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  have hPDp : (gramOf TT kk zz).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (gramOf_isHermitian hsym kk zz) fun xx hx => ?_
    rw [star_trivial, gramOf_form hsym]
    refine (hnn _).lt_of_ne fun h0 => hx ?_
    have h1 := hdef _ h0.symm
    rw [hcz] at h1
    exact hzero xx _ (hcG xx) h1
  have hPD : (gramOf TT kk ww).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (gramOf_isHermitian hsym kk ww) fun xx hx => ?_
    rw [star_trivial, gramOf_form hsym]
    refine (hnn _).lt_of_ne fun h0 => hx ?_
    have h1 := hdef _ h0.symm
    exact hzero xx 0 (Submodule.zero_mem _) (by rw [sub_zero]; exact h1)
  have hzorth : ∀ (xx : ι → ℝ), ∀ vv ∈ gradSpace Om, ⟪TT (combo kk zz xx), vv⟫ = 0 := by
    intro xx vv hv
    rw [hsym, inner_combo_left]
    apply Finset.sum_eq_zero
    intro al _
    rw [← hsym, hzo al vv hv, mul_zero, mul_zero]
  have hPSD : (gramOf TT kk ww - gramOf TT kk zz).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((gramOf_isHermitian hsym kk ww).sub (gramOf_isHermitian hsym kk zz)) fun xx => ?_
    rw [star_trivial, sub_mulVec, dotProduct_sub, gramOf_form hsym, gramOf_form hsym]
    have h1 : combo kk ww xx = combo kk zz xx + combo kk GG xx := by rw [hcz]; abel
    have h2 := hzorth xx _ (hcG xx)
    have h3 : ⟪TT (combo kk GG xx), combo kk zz xx⟫ = 0 := by
      rw [hsym, real_inner_comm]; exact h2
    rw [h1, map_add, inner_add_left, inner_add_right, inner_add_right, h2, h3]
    have := hnn (combo kk GG xx)
    linarith
  rw [hMp, hM]
  refine ⟨hPDp, hPD, hPSD, fun gg => ?_⟩
  -- the optimal field
  set cc : ι → ℝ := (gramOf TT kk zz)⁻¹ *ᵥ gg with hcc
  set VV : ℝ := gg ⬝ᵥ cc with hVV
  have hMc : gramOf TT kk zz *ᵥ cc = gg := by
    rw [hcc, mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
      hPDp.isUnit), one_mulVec]
  set WW : L2V Om := combo kk zz cc with hWW
  have hform : ⟪TT WW, WW⟫ = VV := by
    rw [hWW, ← gramOf_form hsym, hMc, dotProduct_comm]
  have hmom : ∀ JJ ∈ admissible mu0 aa Om SS gg, ⟪JJ, WW⟫ = VV := by
    rintro JJ ⟨hJ1, hJ2⟩
    rw [hWW, inner_combo_right, hVV, dotProduct]
    refine Finset.sum_congr rfl fun al _ => ?_
    have h1 : ⟪JJ, zz al⟫ = kk al * gg al := by
      rw [hzz]
      simp only [inner_sub_right]
      have h2 : ⟪JJ, GG al⟫ = 0 := by
        rw [real_inner_comm]; exact hJ1 _ (hGp al)
      rw [h2, sub_zero, MeasureTheory.L2.inner_def, ← hJ2 al]
      apply integral_congr_ae
      filter_upwards [hw al] with xx h3
      rw [h3]
    rw [h1, inv_mul_cancel_left₀ (hk al).ne', mul_comm]
  have hJst : TT WW ∈ admissible mu0 aa Om SS gg := by
    refine ⟨fun vv hv => by rw [real_inner_comm]; exact hzorth cc vv hv, fun al => ?_⟩
    have h1 := gramOf_mulVec hsym kk zz cc al
    rw [hMc, ← hWW] at h1
    have h2 : ⟪zz al, TT WW⟫ = kk al * gg al := by
      rw [h1, mul_inv_cancel_left₀ (hk al).ne']
    have h3 : ⟪TT WW, ww al⟫ = kk al * gg al := by
      rw [← h2, hzz]
      simp only [inner_sub_left]
      have h5 : ⟪GG al, TT WW⟫ = 0 := by
        rw [real_inner_comm, hWW]; exact hzorth cc _ (hGp al)
      rw [h5, sub_zero, real_inner_comm]
    rw [← hkk] at *
    change _ = kk al * gg al
    rw [← h3, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw al] with xx h4
    rw [h4]
  have hWint : IntegrableOn (fun xx => sg xx * ‖WW xx‖ ^ 2) Om := by
    refine (hint WW WW).congr (.of_forall fun xx => ?_)
    simp only [real_inner_self_eq_norm_sq]
  have hWval : ∫ xx in Om, sg xx * ‖WW xx‖ ^ 2 = VV := by
    rw [← hform, hin]
    simp only [real_inner_self_eq_norm_sq]
  have hJval : ∀ JJ ∈ admissible mu0 aa Om SS gg, ∫ xx in Om, ⟪JJ xx, WW xx⟫ = VV := by
    intro JJ hJ
    rw [← hmom JJ hJ, MeasureTheory.L2.inner_def]
  have hJint : ∀ JJ : L2V Om, IntegrableOn (fun xx => ⟪JJ xx, WW xx⟫) Om := fun JJ =>
    MeasureTheory.L2.integrable_inner (𝕜 := ℝ) JJ WW
  have hatt : ohmic Om sg (TT WW) = ENNReal.ofReal VV := by
    rw [← hWval, ← ohmic_smul hs0 hWint]
    apply lintegral_congr_ae
    filter_upwards [hT WW] with xx h
    rw [h]
  have hlow : ∀ JJ ∈ admissible mu0 aa Om SS gg, ENNReal.ofReal VV ≤ ohmic Om sg JJ :=
    fun JJ hJ => le_ohmic hs0 (hJint JJ) hWint (hJval JJ hJ) hWval
  have hVnn : 0 ≤ VV := by rw [← hform]; exact hnn WW
  -- the dual problem
  have hden : ∀ (lam : ι → ℝ) (g0 : L2V Om),
      ∫ xx in Om, sg xx * ‖∑ al, lam al • toroidal (SS.poly al) xx - g0 xx‖ ^ 2
        = ⟪TT (combo kk ww (fun al => lam al * kk al) - g0),
            combo kk ww (fun al => lam al * kk al) - g0⟫ := by
    intro lam g0
    rw [hin]
    apply integral_congr_ae
    have h3 : ∀ᵐ yy ∂(volume : Measure E3).restrict Om, ∀ al, ww al yy
        = toroidal (SS.poly al) yy := ae_all_iff.2 hw
    have h5 := Lp.coeFn_finsetSum (E := E3) (p := 2)
      (μ := (volume : Measure E3).restrict Om) Finset.univ
      (fun al => (lam al * kk al * (kk al)⁻¹) • ww al)
    have h6 : ∀ᵐ yy ∂(volume : Measure E3).restrict Om, ∀ al,
        ((lam al * kk al * (kk al)⁻¹) • ww al : L2V Om) yy
          = (lam al * kk al * (kk al)⁻¹) • ww al yy :=
      ae_all_iff.2 fun al => Lp.coeFn_smul _ _
    filter_upwards [h3, h5, h6, Lp.coeFn_sub (combo kk ww (fun al => lam al * kk al)) g0]
      with yy a3 a5 a6 a7
    rw [real_inner_self_eq_norm_sq, a7, Pi.sub_apply, combo, a5, Finset.sum_apply]
    congr 4
    refine Finset.sum_congr rfl fun al _ => ?_
    rw [a6 al, a3 al, mul_inv_cancel_right₀ (hk al).ne']
  have hnum : ∀ (lam : ι → ℝ), ∀ g0 ∈ gradSpace Om,
      ∑ al, lam al * kappa mu0 aa (SS.deg al) * gg al
        = ⟪TT WW, combo kk ww (fun al => lam al * kk al) - g0⟫ := by
    intro lam g0 hg0
    rw [inner_sub_right, hWW, hzorth cc _ hg0, sub_zero, inner_combo_right]
    refine Finset.sum_congr rfl fun al _ => ?_
    have h1 := hJst.2 al
    have h3 : ⟪TT (combo kk zz cc), ww al⟫ = kk al * gg al := by
      rw [← hWW, ← show kappa mu0 aa (SS.deg al) = kk al from rfl, ← h1,
        MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hw al] with xx h4
      rw [h4]
    rw [h3, inv_mul_cancel_left₀ (hk al).ne']
  have hub : ∀ tt ∈ dualValues mu0 aa Om sg SS gg, tt ≤ VV := by
    rintro tt ⟨lam, -, g0, hg0, rfl⟩
    rw [hden, hnum lam g0 hg0]
    have h1 := weighted_cauchy_schwarz hsym hnn WW (combo kk ww (fun al => lam al * kk al) - g0)
    rw [hform] at h1
    exact div_le_of_le_mul₀ (hnn _) hVnn h1
  have hmem : VV ∈ dualValues mu0 aa Om sg SS gg := by
    by_cases hg : gg = 0
    · have hV0 : VV = 0 := by rw [hVV, hg, zero_dotProduct]
      refine ⟨fun _ => 1, ?_, 0, Submodule.zero_mem _, ?_⟩
      · intro h; exact one_ne_zero (congrFun h (Classical.arbitrary ι))
      · rw [hV0, hg]; simp
    · have hc0 : cc ≠ 0 := by
        intro h; apply hg; rw [← hMc, h, mulVec_zero]
      refine ⟨fun al => cc al * (kk al)⁻¹, ?_, combo kk GG cc, hcG cc, ?_⟩
      · intro h
        apply hc0; ext al
        have := congrFun h al
        simp only [Pi.zero_apply] at this
        rcases mul_eq_zero.1 this with h4 | h4
        · exact h4
        · exact absurd h4 (inv_ne_zero (hk al).ne')
      · rw [hden, hnum _ _ (hcG cc)]
        have h1 : (fun al => cc al * (kk al)⁻¹ * kk al) = cc := by
          ext al; rw [inv_mul_cancel_right₀ (hk al).ne']
        rw [h1, ← hcz, ← hWW, hform]
        by_cases hV0 : VV = 0
        · rw [hV0]; simp
        · field_simp
  refine ⟨⟨⟨TT WW, hJst, hatt⟩, ?_⟩, ⟨TT WW, ⟨hJst, hatt⟩, ?_⟩, ⟨hmem, hub⟩, ?_⟩
  · rintro _ ⟨JJ, hJ, rfl⟩
    exact hlow JJ hJ
  · rintro JJ ⟨hJ, hJe⟩
    apply Lp.ext
    have h1 := eq_of_ohmic_le hs0 hsm.aestronglyMeasurable (Lp.aestronglyMeasurable JJ)
      (hJint JJ) hWint (hJval JJ hJ) hWval hJe.le
    filter_upwards [h1, hT WW] with xx h2 h3
    rw [h2, h3]
  · -- comparison with the unprojected bound
    set dd : ι → ℝ := (gramOf TT kk ww)⁻¹ *ᵥ gg with hdd
    have hMd : gramOf TT kk ww *ᵥ dd = gg := by
      rw [hdd, mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
        hPD.isUnit), one_mulVec]
    have hfd : ⟪TT (combo kk ww dd), combo kk ww dd⟫ = gg ⬝ᵥ dd := by
      rw [← gramOf_form hsym, hMd, dotProduct_comm]
    have hnd : ⟪TT WW, combo kk ww dd⟫ = gg ⬝ᵥ dd := by
      have h1 := hnum (fun al => dd al * (kk al)⁻¹) 0 (Submodule.zero_mem _)
      have h2 : (fun al => dd al * (kk al)⁻¹ * kk al) = dd := by
        ext al; rw [inv_mul_cancel_right₀ (hk al).ne']
      rw [h2, sub_zero] at h1
      rw [← h1, dotProduct]
      refine Finset.sum_congr rfl fun al _ => ?_
      change dd al * (kk al)⁻¹ * kk al * gg al = gg al * dd al
      rw [inv_mul_cancel_right₀ (hk al).ne', mul_comm]
    have h1 := weighted_cauchy_schwarz hsym hnn WW (combo kk ww dd)
    rw [hform, hfd, hnd] at h1
    have h2 : 0 ≤ gg ⬝ᵥ dd := by rw [← hfd]; exact hnn _
    by_contra hcon
    push Not at hcon
    nlinarith

end DynamoLaws
