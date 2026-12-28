-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Sphere.Defs

/-!
# Rotation invariance of the surface measure and integration by parts on `S²`
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

private lemma ext_E3 {xx yy : E3} (h0 : xx 0 = yy 0) (h1 : xx 1 = yy 1) (h2 : xx 2 = yy 2) :
    xx = yy := by
  ext jj
  fin_cases jj
  · exact h0
  · exact h1
  · exact h2

private lemma vec3_zero (a b c : ℝ) : (!₂[a, b, c] : E3) 0 = a := rfl
private lemma vec3_one (a b c : ℝ) : (!₂[a, b, c] : E3) 1 = b := rfl
private lemma vec3_two (a b c : ℝ) : (!₂[a, b, c] : E3) 2 = c := rfl

private lemma basisVec_apply (ii jj : Fin 3) :
    basisVec ii jj = if jj = ii then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

private lemma cross_basis_zero (xx : E3) :
    cross (basisVec 0) xx = !₂[0, -xx 2, xx 1] := by
  apply ext_E3 <;> simp [cross, basisVec_apply, vec3_zero, vec3_one, vec3_two]

private lemma cross_basis_one (xx : E3) :
    cross (basisVec 1) xx = !₂[xx 2, 0, -xx 0] := by
  apply ext_E3 <;> simp [cross, basisVec_apply, vec3_zero, vec3_one, vec3_two]

private lemma cross_basis_two (xx : E3) :
    cross (basisVec 2) xx = !₂[-xx 1, xx 0, 0] := by
  apply ext_E3 <;> simp [cross, basisVec_apply, vec3_zero, vec3_one, vec3_two]

private def crossLinear (ii : Fin 3) : E3 →ₗ[ℝ] E3 where
  toFun xx := cross (basisVec ii) xx
  map_add' xx yy := by
    apply ext_E3 <;> simp [cross, vec3_zero, vec3_one, vec3_two] <;> ring
  map_smul' cc xx := by
    apply ext_E3 <;> simp [cross, vec3_zero, vec3_one, vec3_two] <;> ring

private def crossCLM (ii : Fin 3) : E3 →L[ℝ] E3 :=
  (crossLinear ii).toContinuousLinearMap

private lemma crossCLM_apply (ii : Fin 3) (xx : E3) :
    crossCLM ii xx = cross (basisVec ii) xx := rfl

private lemma cross_add (ii : Fin 3) (xx yy : E3) :
    cross (basisVec ii) (xx + yy) = cross (basisVec ii) xx + cross (basisVec ii) yy :=
  (crossLinear ii).map_add xx yy

private lemma cross_smul (ii : Fin 3) (cc : ℝ) (xx : E3) :
    cross (basisVec ii) (cc • xx) = cc • cross (basisVec ii) xx :=
  (crossLinear ii).map_smul cc xx

private lemma differentiable_of_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ f :=
  hf.differentiable (by first | simp | exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))

private lemma contDiff_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fderiv ℝ f) :=
  hf.fderiv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))

/-- Rotation of `ℝ³` by the angle `tt` about the coordinate axis `e_ii` (Rodrigues' formula). -/
def rotAxis (ii : Fin 3) (tt : ℝ) (xx : E3) : E3 :=
  xx + Real.sin tt • cross (basisVec ii) xx
    + (1 - Real.cos tt) • cross (basisVec ii) (cross (basisVec ii) xx)

theorem rotAxis_two (tt : ℝ) (xx : E3) : rotAxis 2 tt xx = rotZ tt xx := by
  apply ext_E3 <;>
    simp [rotAxis, rotZ, cross_basis_two, vec3_zero, vec3_one, vec3_two] <;> ring

theorem norm_rotAxis (ii : Fin 3) (tt : ℝ) (xx : E3) : ‖rotAxis ii tt xx‖ = ‖xx‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
  rcases hii with rfl | rfl | rfl
  · simp [rotAxis, cross_basis_zero, vec3_zero, vec3_one, vec3_two]
    linear_combination (xx 1 ^ 2 + xx 2 ^ 2) * Real.sin_sq_add_cos_sq tt
  · simp [rotAxis, cross_basis_one, vec3_zero, vec3_one, vec3_two]
    linear_combination (xx 0 ^ 2 + xx 2 ^ 2) * Real.sin_sq_add_cos_sq tt
  · simp [rotAxis, cross_basis_two, vec3_zero, vec3_one, vec3_two]
    linear_combination (xx 0 ^ 2 + xx 1 ^ 2) * Real.sin_sq_add_cos_sq tt

private lemma rotAxis_neg_left (ii : Fin 3) (tt : ℝ) (xx : E3) :
    rotAxis ii (-tt) (rotAxis ii tt xx) = xx := by
  have hii : ii = 0 ∨ ii = 1 ∨ ii = 2 := by fin_cases ii <;> simp
  rcases hii with rfl | rfl | rfl
  · apply ext_E3
    · simp [rotAxis, cross_basis_zero, vec3_zero, vec3_one, vec3_two] <;> ring
    · simp [rotAxis, cross_basis_zero, vec3_zero, vec3_one, vec3_two, Real.sin_neg, Real.cos_neg]
      linear_combination xx 1 * Real.sin_sq_add_cos_sq tt
    · simp [rotAxis, cross_basis_zero, vec3_zero, vec3_one, vec3_two, Real.sin_neg, Real.cos_neg]
      linear_combination xx 2 * Real.sin_sq_add_cos_sq tt
  · apply ext_E3
    · simp [rotAxis, cross_basis_one, vec3_zero, vec3_one, vec3_two, Real.sin_neg, Real.cos_neg]
      linear_combination xx 0 * Real.sin_sq_add_cos_sq tt
    · simp [rotAxis, cross_basis_one, vec3_zero, vec3_one, vec3_two] <;> ring
    · simp [rotAxis, cross_basis_one, vec3_zero, vec3_one, vec3_two, Real.sin_neg, Real.cos_neg]
      linear_combination xx 2 * Real.sin_sq_add_cos_sq tt
  · apply ext_E3
    · simp [rotAxis, cross_basis_two, vec3_zero, vec3_one, vec3_two, Real.sin_neg, Real.cos_neg]
      linear_combination xx 0 * Real.sin_sq_add_cos_sq tt
    · simp [rotAxis, cross_basis_two, vec3_zero, vec3_one, vec3_two, Real.sin_neg, Real.cos_neg]
      linear_combination xx 1 * Real.sin_sq_add_cos_sq tt
    · simp [rotAxis, cross_basis_two, vec3_zero, vec3_one, vec3_two] <;> ring

private lemma rotAxis_neg_right (ii : Fin 3) (tt : ℝ) (xx : E3) :
    rotAxis ii tt (rotAxis ii (-tt) xx) = xx := by
  simpa using rotAxis_neg_left ii (-tt) xx

private def rotAxisLinear (ii : Fin 3) (tt : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun := rotAxis ii tt
  map_add' xx yy := by
    simp only [rotAxis, cross_add, smul_add]
    abel
  map_smul' cc xx := by
    simp only [rotAxis, cross_smul, smul_add, RingHom.id_apply]
    rw [smul_comm (Real.sin tt) cc, smul_comm (1 - Real.cos tt) cc]

private def rotAxisLIE (ii : Fin 3) (tt : ℝ) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := rotAxis ii tt
  map_add' := (rotAxisLinear ii tt).map_add'
  map_smul' := (rotAxisLinear ii tt).map_smul'
  invFun := rotAxis ii (-tt)
  left_inv := rotAxis_neg_left ii tt
  right_inv := rotAxis_neg_right ii tt
  norm_map' := norm_rotAxis ii tt

/-- The rotation `rotAxis ii tt` as a map of the sphere. -/
def rotAxisS (ii : Fin 3) (tt : ℝ) (ww : S2) : S2 :=
  ⟨rotAxis ii tt ww, by rw [mem_sphere_zero_iff_norm, norm_rotAxis]; exact norm_eq_of_mem_sphere ww⟩

/-- The surface measure of `S²` is invariant under rotations about the coordinate axes. -/
theorem measurePreserving_rotAxisS (ii : Fin 3) (tt : ℝ) :
    MeasurePreserving (rotAxisS ii tt) sphereMeasure sphereMeasure := by
  let gg : E3 ≃ₗᵢ[ℝ] E3 := rotAxisLIE ii tt
  have hgg : MeasurePreserving gg volume volume := gg.measurePreserving
  have hvol : ∀ t : Set E3, volume (gg ⁻¹' t) = volume t := fun t => by
    have he : MeasurableEmbedding gg := gg.toHomeomorph.measurableEmbedding
    rw [← he.map_apply, hgg.map_eq]
  have hcont : Continuous (rotAxisS ii tt) :=
    Continuous.subtype_mk (gg.continuous.comp continuous_subtype_val) _
  have hmeas : Measurable (rotAxisS ii tt) := hcont.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  open scoped Pointwise in
  have hset : Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → E3) '' (rotAxisS ii tt ⁻¹' s)) =
      gg ⁻¹' (Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → E3) '' s)) := by
    ext xx
    simp only [Set.mem_preimage, Set.mem_smul, Set.mem_image]
    constructor
    · rintro ⟨rr, hrr, _, ⟨ww, hww, rfl⟩, rfl⟩
      refine ⟨rr, hrr, (rotAxisS ii tt ww : E3), ⟨rotAxisS ii tt ww, hww, rfl⟩, ?_⟩
      change rr • gg ww.1 = gg (rr • ww.1)
      rw [map_smul]
    · rintro ⟨rr, hrr, _, ⟨vv, hvv, rfl⟩, hxx⟩
      let ww : S2 := ⟨gg.symm vv.1, by
        rw [mem_sphere_zero_iff_norm, gg.symm.norm_map]
        exact norm_eq_of_mem_sphere vv⟩
      have hrot : rotAxisS ii tt ww = vv := by
        apply Subtype.ext
        change gg (gg.symm vv.1) = vv.1
        exact gg.apply_symm_apply vv.1
      refine ⟨rr, hrr, ww.1, ⟨ww, ?_, rfl⟩, ?_⟩
      · simpa [hrot] using hvv
      · apply gg.injective
        rw [map_smul]
        change rr • gg (gg.symm vv.1) = gg xx
        rw [gg.apply_symm_apply, hxx]
  rw [Measure.toSphere_apply']
  · rw [Measure.toSphere_apply']
    · congr 1
      rw [hset]
      exact hvol _
    · exact hs
  · exact hmeas hs

theorem measurePreserving_rotS (tt : ℝ) :
    MeasurePreserving (rotS tt) sphereMeasure sphereMeasure := by
  have heq : rotS tt = rotAxisS 2 tt := by
    funext ww
    exact Subtype.ext (rotAxis_two tt ww).symm
  rw [heq]
  exact measurePreserving_rotAxisS 2 tt

theorem contDiff_rotD (ii : Fin 3) {FF : E3 → ℂ} (hF : ContDiff ℝ ∞ FF) :
    ContDiff ℝ ∞ (rotD ii FF) :=
  (contDiff_fderiv hF).clm_apply (crossCLM ii).contDiff

theorem rotD_mul (ii : Fin 3) {FF GG : E3 → ℂ} (hF : ContDiff ℝ ∞ FF) (hG : ContDiff ℝ ∞ GG)
    (xx : E3) :
    rotD ii (fun yy => FF yy * GG yy) xx = rotD ii FF xx * GG xx + FF xx * rotD ii GG xx := by
  have hdF : DifferentiableAt ℝ FF xx := (differentiable_of_contDiff hF).differentiableAt
  have hdG : DifferentiableAt ℝ GG xx := (differentiable_of_contDiff hG).differentiableAt
  have hmul : HasFDerivAt (fun yy => FF yy * GG yy)
      (FF xx • fderiv ℝ GG xx + GG xx • fderiv ℝ FF xx) xx :=
    hdF.hasFDerivAt.mul hdG.hasFDerivAt
  rw [rotD, rotD, rotD, hmul.fderiv]
  simp <;> ring

theorem rotD_conj (ii : Fin 3) {FF : E3 → ℂ} (hF : ContDiff ℝ ∞ FF) (xx : E3) :
    rotD ii (fun yy => conj (FF yy)) xx = conj (rotD ii FF xx) := by
  have hdF : DifferentiableAt ℝ FF xx := (differentiable_of_contDiff hF).differentiableAt
  have hcomp : HasFDerivAt (fun yy => conj (FF yy))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ FF xx)) xx := by
    simpa [Function.comp_def] using
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp xx hdF.hasFDerivAt
  rw [rotD, rotD, hcomp.fderiv]
  simp

private lemma hasDerivAt_rotAxis (ii : Fin 3) (tt : ℝ) (xx : E3) :
    HasDerivAt (fun s => rotAxis ii s xx)
      (Real.cos tt • cross (basisVec ii) xx
        + Real.sin tt • cross (basisVec ii) (cross (basisVec ii) xx)) tt := by
  have h1 : HasDerivAt (fun s => xx + Real.sin s • cross (basisVec ii) xx)
      (Real.cos tt • cross (basisVec ii) xx) tt :=
    ((Real.hasDerivAt_sin tt).smul_const _).const_add xx
  have h2 : HasDerivAt (fun s => (1 - Real.cos s) • cross (basisVec ii) (cross (basisVec ii) xx))
      (Real.sin tt • cross (basisVec ii) (cross (basisVec ii) xx)) tt := by
    convert (((hasDerivAt_const tt (1 : ℝ)).sub (Real.hasDerivAt_cos tt)).smul_const
      (cross (basisVec ii) (cross (basisVec ii) xx))) using 1
    simp
  exact h1.add h2

/-- The integral over the sphere of a rotational derivative vanishes. -/
theorem integral_rotD (ii : Fin 3) {FF : E3 → ℂ} (hF : ContDiff ℝ ∞ FF) :
    ∫ ww : S2, rotD ii FF ww ∂sphereMeasure = 0 := by
  haveI : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  let F : ℝ → S2 → ℂ := fun tt ww => FF (rotAxis ii tt ww)
  let V : ℝ → S2 → E3 := fun tt ww =>
    Real.cos tt • cross (basisVec ii) ww
      + Real.sin tt • cross (basisVec ii) (cross (basisVec ii) ww)
  let F' : ℝ → S2 → ℂ := fun tt ww => fderiv ℝ FF (rotAxis ii tt ww) (V tt ww)
  have hrot_cont : Continuous (fun p : ℝ × S2 => rotAxis ii p.1 p.2) := by
    have hw : Continuous (fun p : ℝ × S2 => (p.2 : E3)) :=
      continuous_subtype_val.comp continuous_snd
    have hc1 : Continuous (fun p : ℝ × S2 => cross (basisVec ii) p.2) :=
      (crossCLM ii).continuous.comp hw
    have hc2 : Continuous (fun p : ℝ × S2 => cross (basisVec ii) (cross (basisVec ii) p.2)) :=
      (crossCLM ii).continuous.comp hc1
    exact (hw.add ((Real.continuous_sin.comp continuous_fst).smul hc1)).add
      ((continuous_const.sub (Real.continuous_cos.comp continuous_fst)).smul hc2)
  have hV_cont : Continuous (fun p : ℝ × S2 => V p.1 p.2) := by
    have hw : Continuous (fun p : ℝ × S2 => (p.2 : E3)) :=
      continuous_subtype_val.comp continuous_snd
    have hc1 : Continuous (fun p : ℝ × S2 => cross (basisVec ii) p.2) :=
      (crossCLM ii).continuous.comp hw
    have hc2 : Continuous (fun p : ℝ × S2 => cross (basisVec ii) (cross (basisVec ii) p.2)) :=
      (crossCLM ii).continuous.comp hc1
    exact ((Real.continuous_cos.comp continuous_fst).smul hc1).add
      ((Real.continuous_sin.comp continuous_fst).smul hc2)
  have hF'_cont : Continuous (fun p : ℝ × S2 => F' p.1 p.2) := by
    have hdf : Continuous (fderiv ℝ FF) := (contDiff_fderiv hF).continuous
    exact (hdf.comp hrot_cont).clm_apply hV_cont
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ (univ : Set S2)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hconst : ∀ tt : ℝ, ∫ ww : S2, F tt ww ∂sphereMeasure =
      ∫ ww : S2, FF ww ∂sphereMeasure := fun tt => by
    have hmp := measurePreserving_rotAxisS ii tt
    have hFc : Continuous (fun ww : S2 => FF ww) := hF.continuous.comp continuous_subtype_val
    have hmap := integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hFc.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  have hs : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hF_meas : ∀ᶠ tt in 𝓝 (0 : ℝ), AEStronglyMeasurable (F tt) sphereMeasure :=
    Filter.Eventually.of_forall fun tt =>
      (hF.continuous.comp
        (hrot_cont.comp (Continuous.prodMk (continuous_const : Continuous fun _ : S2 => tt)
          continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (F 0) sphereMeasure :=
    (hF.continuous.comp
      (hrot_cont.comp (Continuous.prodMk (continuous_const : Continuous fun _ : S2 => (0 : ℝ))
        continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable (F' 0) sphereMeasure :=
    (hF'_cont.comp (Continuous.prodMk (continuous_const : Continuous fun _ : S2 => (0 : ℝ))
      continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ ww ∂sphereMeasure, ∀ tt ∈ Icc (-1 : ℝ) 1, ‖F' tt ww‖ ≤ (fun _ : S2 => C) ww :=
    Filter.Eventually.of_forall fun ww tt htt => hC (tt, ww) ⟨htt, mem_univ ww⟩
  have h_bound_int : Integrable (fun _ : S2 => C) sphereMeasure := integrable_const C
  have h_diff : ∀ᵐ ww ∂sphereMeasure, ∀ tt ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun s => F s ww) (F' tt ww) tt :=
    Filter.Eventually.of_forall fun ww tt _ =>
      ((differentiable_of_contDiff hF (rotAxis ii tt ww)).hasFDerivAt).comp_hasDerivAt tt
        (hasDerivAt_rotAxis ii tt ww)
  have hderiv : HasDerivAt (fun tt => ∫ ww : S2, F tt ww ∂sphereMeasure)
      (∫ ww : S2, F' 0 ww ∂sphereMeasure) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
      h_bound h_bound_int h_diff).2
  have hderiv0 : HasDerivAt (fun tt => ∫ ww : S2, F tt ww ∂sphereMeasure) 0 0 := by
    have heq : (fun tt => ∫ ww : S2, F tt ww ∂sphereMeasure) =
        fun _ => ∫ ww : S2, FF ww ∂sphereMeasure := funext hconst
    rw [heq]
    exact hasDerivAt_const 0 _
  have hzero : ∫ ww : S2, F' 0 ww ∂sphereMeasure = 0 := hderiv.unique hderiv0
  have hF'0 : ∀ ww : S2, F' 0 ww = rotD ii FF ww := fun ww => by
    simp [F', V, rotAxis, rotD]
  simp_rw [hF'0] at hzero
  exact hzero

/-- Integration by parts on the sphere. -/
theorem integral_rotD_mul (ii : Fin 3) {FF GG : E3 → ℂ} (hF : ContDiff ℝ ∞ FF)
    (hG : ContDiff ℝ ∞ GG) :
    ∫ ww : S2, rotD ii FF ww * GG ww ∂sphereMeasure
      = -∫ ww : S2, FF ww * rotD ii GG ww ∂sphereMeasure := by
  haveI : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  have h0 := integral_rotD ii (hF.mul hG)
  simp_rw [rotD_mul ii hF hG] at h0
  have h1 : Integrable (fun ww : S2 => rotD ii FF ww * GG ww) sphereMeasure :=
    (((contDiff_rotD ii hF).continuous.mul hG.continuous).comp
      continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun ww : S2 => FF ww * rotD ii GG ww) sphereMeasure :=
    ((hF.continuous.mul (contDiff_rotD ii hG).continuous).comp
      continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add h1 h2] at h0
  exact eq_neg_of_add_eq_zero_left h0

private lemma rotD_rotD (ii jj : Fin 3) {FF : E3 → ℂ} (hF : ContDiff ℝ ∞ FF) (xx : E3) :
    rotD ii (rotD jj FF) xx =
      fderiv ℝ (fderiv ℝ FF) xx (cross (basisVec ii) xx) (cross (basisVec jj) xx) +
        fderiv ℝ FF xx (cross (basisVec jj) (cross (basisVec ii) xx)) := by
  have hd1 : DifferentiableAt ℝ (fderiv ℝ FF) xx :=
    (differentiable_of_contDiff (contDiff_fderiv hF)).differentiableAt
  have hcomp := hd1.hasFDerivAt.clm_apply (crossCLM jj).hasFDerivAt
  have hrot : rotD jj FF = fun yy => fderiv ℝ FF yy (crossCLM jj yy) := rfl
  rw [rotD, hrot, hcomp.fderiv]
  simp [crossCLM_apply] <;> ring

private lemma cross_jacobi (xx : E3) :
    cross (basisVec 1) (cross (basisVec 0) xx) - cross (basisVec 0) (cross (basisVec 1) xx) =
      -cross (basisVec 2) xx := by
  apply ext_E3 <;>
    simp [cross_basis_zero, cross_basis_one, cross_basis_two, vec3_zero, vec3_one, vec3_two] <;> ring

/-- The commutator of the first two rotation generators is minus the third one. -/
theorem rotD_commutator {FF : E3 → ℂ} (hF : ContDiff ℝ ∞ FF) (xx : E3) :
    rotD 0 (rotD 1 FF) xx - rotD 1 (rotD 0 FF) xx = -rotD 2 FF xx := by
  rw [rotD_rotD 0 1 hF xx, rotD_rotD 1 0 hF xx]
  have hsymm :
      fderiv ℝ (fderiv ℝ FF) xx (cross (basisVec 0) xx) (cross (basisVec 1) xx) =
        fderiv ℝ (fderiv ℝ FF) xx (cross (basisVec 1) xx) (cross (basisVec 0) xx) :=
    second_derivative_symmetric
      (fun yy => (differentiable_of_contDiff hF yy).hasFDerivAt)
      (differentiable_of_contDiff (contDiff_fderiv hF) xx).hasFDerivAt
      (cross (basisVec 0) xx) (cross (basisVec 1) xx)
  rw [hsymm, add_sub_add_left_eq_sub, ← map_sub, cross_jacobi, map_neg]
  rfl

end DynamoLaws
