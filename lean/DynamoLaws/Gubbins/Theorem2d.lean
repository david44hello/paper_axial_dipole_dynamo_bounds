-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Gubbins.RadiusFloor
public import DynamoLaws.Gubbins.RadialLaw
public import DynamoLaws.Gubbins.Ellipsoid

/-!
# Theorem 2(d): floors for the radius of the current-carrying region
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal NNReal

/-- Integrals over `Ω` of a density that vanishes outside `D` are integrals of the zero extension over `D`. -/
private lemma setIntegral_extension {Om DD : Set E3} (hO : MeasurableSet Om) (hD : MeasurableSet DD)
    {JJ : E3 → E3} (hsupp : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, xx ∉ DD → JJ xx = 0)
    (vv : E3 → E3) :
    ∫ xx in DD, ⟪Om.indicator JJ xx, vv xx⟫ = ∫ xx in Om, ⟪JJ xx, vv xx⟫ := by
  have h1 : ∀ xx, ⟪Om.indicator JJ xx, vv xx⟫ = Om.indicator (fun yy => ⟪JJ yy, vv yy⟫) xx := by
    intro xx
    by_cases hx : xx ∈ Om
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, inner_zero_left]
  have h2 : ∫ xx in Om, ⟪JJ xx, vv xx⟫ = ∫ xx in Om, DD.indicator (fun yy => ⟪JJ yy, vv yy⟫) xx := by
    apply integral_congr_ae
    filter_upwards [hsupp] with xx a1
    by_cases hx : xx ∈ DD
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, a1 hx, inner_zero_left]
  simp only [h1]
  rw [h2, setIntegral_indicator hO, setIntegral_indicator hD, inter_comm]

/-- Zero extension of an admissible current that vanishes outside `D`. -/
private lemma exists_extension {ι : Type*} {mu0 aa : ℝ} {SS : MultipoleFamily ι} {gg : ι → ℝ}
    {Om DD : Set E3} (hO : MeasurableSet Om) (hD : MeasurableSet DD) (hOb : Bornology.IsBounded Om)
    (hDb : Bornology.IsBounded DD) {JJ : L2V Om} (hJ : JJ ∈ admissible mu0 aa Om SS gg)
    (hsupp : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, xx ∉ DD → JJ xx = 0) {sa sg : E3 → ℝ}
    (henv : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, xx ∈ DD → sa xx ≤ sg xx) :
    ∃ KK ∈ admissible mu0 aa DD SS gg, ohmic DD sg KK ≤ ohmic Om sa JJ := by
  have hmem : MemLp (Om.indicator (JJ : E3 → E3)) 2 ((volume : Measure E3).restrict DD) :=
    ((memLp_indicator_iff_restrict hO.nullMeasurableSet).2 (Lp.memLp JJ)).mono_measure Measure.restrict_le_self
  have hK : ∀ vv : E3 → E3, ∫ xx in DD, ⟪hmem.toLp _ xx, vv xx⟫ = ∫ xx in Om, ⟪JJ xx, vv xx⟫ := by
    intro vv
    rw [← setIntegral_extension hO hD hsupp vv]
    apply integral_congr_ae
    filter_upwards [hmem.coeFn_toLp] with xx a1
    rw [a1]
  refine ⟨hmem.toLp _, ⟨?_, fun al => ?_⟩, ?_⟩
  · rw [mem_solenoidal_iff hDb]
    intro ph hph
    rw [hK]
    exact (mem_solenoidal_iff hOb JJ).1 hJ.1 ph hph
  · rw [hK]; exact hJ.2 al
  · have h1 : ohmic DD sg (hmem.toLp _)
        = ∫⁻ xx in DD, Om.indicator (fun yy => ‖JJ yy‖ₑ ^ 2 / ENNReal.ofReal (sg yy)) xx := by
      apply lintegral_congr_ae
      filter_upwards [hmem.coeFn_toLp] with xx a1
      rw [a1]
      by_cases hx : xx ∈ Om
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
    have h2 : ∫⁻ xx in Om, DD.indicator (fun yy => ‖JJ yy‖ₑ ^ 2 / ENNReal.ofReal (sg yy)) xx
        ≤ ohmic Om sa JJ := by
      apply lintegral_mono_ae
      filter_upwards [henv] with xx a1
      by_cases hx : xx ∈ DD
      · rw [indicator_of_mem hx]
        exact ENNReal.div_le_div le_rfl (ENNReal.ofReal_le_ofReal (a1 hx))
      · rw [indicator_of_notMem hx]; exact zero_le
    rw [h1, setLIntegral_indicator hO]
    rwa [setLIntegral_indicator hD, inter_comm] at h2

/-- If a radial moment of `σ ≥ 0` vanishes, then `σ(|x|) = 0` almost everywhere on the ball. -/
private lemma radial_eq_zero {sg : ℝ → ℝ} (hs0 : ∀ rr, 0 ≤ sg rr) {rd : ℝ} (hrd : 0 < rd)
    (hL2 : MemLp (fun xx : E3 => sg ‖xx‖) 2 (volume.restrict (shell 0 rd))) {ll : ℕ}
    (hmom : ∫ rr in (0 : ℝ)..rd, sg rr * rr ^ (2 * ll + 2) = 0) :
    ∀ᵐ xx ∂(volume : Measure E3).restrict (shell 0 rd), sg ‖xx‖ = 0 := by
  have hint : IntegrableOn (fun xx : E3 => sg ‖xx‖ * ‖xx‖ ^ (2 * ll)) (shell 0 rd) :=
    integrable_radial_mul hL2 (continuous_norm.pow _)
  have h1 : ∫ xx in shell 0 rd, sg ‖xx‖ * ‖xx‖ ^ (2 * ll) = 0 := by
    rw [integral_shell le_rfl hrd hint]
    have h2 : ∀ rr ∈ uIoc 0 rd, rr ^ 2 * ∫ ww : S2, sg ‖rr • (ww : E3)‖
        * ‖rr • (ww : E3)‖ ^ (2 * ll) ∂sphereMeasure
        = (sphereMeasure.real univ) * (sg rr * rr ^ (2 * ll + 2)) := by
      intro rr hr
      rw [uIoc_of_le hrd.le] at hr
      have hn : ∀ ww : S2, ‖rr • (ww : E3)‖ = rr := by
        intro ww
        rw [norm_smul, norm_eq_of_mem_sphere ww, mul_one, Real.norm_eq_abs, abs_of_pos hr.1]
      simp only [hn]
      rw [integral_const, smul_eq_mul, pow_add]; ring
    rw [intervalIntegral.integral_congr_ae (.of_forall h2), intervalIntegral.integral_const_mul,
      hmom, mul_zero]
  have h3 := (integral_eq_zero_iff_of_nonneg
    (fun xx : E3 => mul_nonneg (hs0 ‖xx‖) (pow_nonneg (norm_nonneg xx) _)) hint).1 h1
  have h4 : ∀ᵐ xx ∂(volume : Measure E3).restrict (shell 0 rd), xx ≠ 0 :=
    ae_restrict_of_ae (Measure.ae_ne volume 0)
  filter_upwards [h3, h4] with xx a1 a2
  exact (mul_eq_zero.1 a1).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.2 a2))

/-- A current with finite dissipation vanishes where the conductivity does. -/
private lemma current_eq_zero {DD : Set E3} {sg : ℝ → ℝ} (hsm : Measurable sg) {KK : L2V DD}
    (hfin : ohmic DD (fun xx => sg ‖xx‖) KK ≠ ⊤)
    (hz : ∀ᵐ xx ∂(volume : Measure E3).restrict DD, sg ‖xx‖ = 0) :
    ∀ᵐ xx ∂(volume : Measure E3).restrict DD, KK xx = 0 := by
  have hmeas : AEMeasurable (fun xx => ‖KK xx‖ₑ ^ 2 / ENNReal.ofReal (sg ‖xx‖))
      ((volume : Measure E3).restrict DD) :=
    ((Lp.aestronglyMeasurable KK).eNorm.pow_const 2).div
      (hsm.comp measurable_norm).ennreal_ofReal.aemeasurable
  filter_upwards [ae_lt_top' hmeas hfin, hz] with xx a1 a2
  by_contra hne
  rw [a2, ENNReal.ofReal_zero, ENNReal.div_zero (pow_ne_zero 2 (eNorm_ne_zero.2 hne))] at a1
  exact lt_irrefl _ a1

/-- The quadrature as a real number when all moments are positive. -/
private lemma quadrature_eq_ofReal {ι : Type*} [Fintype ι] {mu0 aa : ℝ} (ha : 0 < aa)
    (SS : MultipoleFamily ι) (gg : ι → ℝ) {sg : ℝ → ℝ} {rd : ℝ}
    (hmom : ∀ al, 0 < ∫ rr in (0 : ℝ)..rd, sg rr * rr ^ (2 * SS.deg al + 2)) :
    quadrature sg (quadratureCoefficient mu0 aa SS gg) (fun al => 2 * SS.deg al + 2) rd
      = ENNReal.ofReal (4 * Real.pi / mu0 ^ 2 * ∑ al, ((SS.deg al : ℝ) + 1) * (2 * SS.deg al + 1)
        / SS.deg al * (aa ^ (2 * SS.deg al + 4)
          / ∫ rr in (0 : ℝ)..rd, sg rr * rr ^ (2 * SS.deg al + 2)) * gg al ^ 2) := by
  have hc : ∀ al, 0 ≤ quadratureCoefficient mu0 aa SS gg al := fun al => by
    unfold quadratureCoefficient; positivity
  have h1 : 4 * Real.pi / mu0 ^ 2 * ∑ al, ((SS.deg al : ℝ) + 1) * (2 * SS.deg al + 1)
        / SS.deg al * (aa ^ (2 * SS.deg al + 4)
          / ∫ rr in (0 : ℝ)..rd, sg rr * rr ^ (2 * SS.deg al + 2)) * gg al ^ 2
      = ∑ al, quadratureCoefficient mu0 aa SS gg al
          / ∫ rr in (0 : ℝ)..rd, sg rr * rr ^ (2 * SS.deg al + 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun al _ => ?_
    unfold quadratureCoefficient
    ring
  rw [h1, ENNReal.ofReal_sum_of_nonneg fun al _ => div_nonneg (hc al) (hmom al).le]
  exact Finset.sum_congr rfl fun al _ => (ENNReal.ofReal_div_of_pos (hmom al)).symm

private lemma measurableSet_ellipsoid (aa : Fin 3 → ℝ) : MeasurableSet (ellipsoid aa) := by
  have hc : Continuous fun xx : E3 => ∑ ii, xx ii ^ 2 / aa ii ^ 2 := by fun_prop
  exact (isOpen_lt hc continuous_const).measurableSet

private lemma isBounded_spheroid {ff rr : ℝ} (hf0 : 0 ≤ ff) (hf1 : ff < 1) (hr : 0 < rr) :
    Bornology.IsBounded (ellipsoid ![rr, rr, (1 - ff) * rr]) := by
  refine Metric.isBounded_ball.subset (t := Metric.ball (0 : E3) rr) fun xx hx => ?_
  rw [mem_ball_zero_iff]
  have h0 : 0 < (1 - ff) * rr := mul_pos (by linarith) hr
  have h1 : (1 - ff) * rr ≤ rr := by nlinarith
  have h2 : xx 2 ^ 2 / rr ^ 2 ≤ xx 2 ^ 2 / ((1 - ff) * rr) ^ 2 := by gcongr
  have h3 : xx 0 ^ 2 / rr ^ 2 + xx 1 ^ 2 / rr ^ 2 + xx 2 ^ 2 / ((1 - ff) * rr) ^ 2 < 1 := by
    have := hx
    simpa [ellipsoid, Fin.sum_univ_three] using this
  have h4 : ‖xx‖ ^ 2 = xx 0 ^ 2 + xx 1 ^ 2 + xx 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  have h5 : ‖xx‖ ^ 2 / rr ^ 2 < 1 := by
    rw [h4, add_div, add_div]; linarith
  rw [div_lt_one (by positivity)] at h5
  exact lt_of_pow_lt_pow_left₀ 2 hr.le h5

private lemma spheroid_mono {ff r1 r2 : ℝ} (hf1 : ff < 1) (h1 : 0 < r1) (h12 : r1 ≤ r2) :
    ellipsoid ![r1, r1, (1 - ff) * r1] ⊆ ellipsoid ![r2, r2, (1 - ff) * r2] := by
  intro xx hx
  have hf : 0 < 1 - ff := by linarith
  have h0 : 0 < (1 - ff) * r1 := mul_pos hf h1
  have h3 : xx 0 ^ 2 / r1 ^ 2 + xx 1 ^ 2 / r1 ^ 2 + xx 2 ^ 2 / ((1 - ff) * r1) ^ 2 < 1 := by
    have := hx
    simpa [ellipsoid, Fin.sum_univ_three] using this
  have a0 : xx 0 ^ 2 / r2 ^ 2 ≤ xx 0 ^ 2 / r1 ^ 2 := by gcongr
  have a1 : xx 1 ^ 2 / r2 ^ 2 ≤ xx 1 ^ 2 / r1 ^ 2 := by gcongr
  have a2 : xx 2 ^ 2 / ((1 - ff) * r2) ^ 2 ≤ xx 2 ^ 2 / ((1 - ff) * r1) ^ 2 := by gcongr
  have h4 : xx 0 ^ 2 / r2 ^ 2 + xx 1 ^ 2 / r2 ^ 2 + xx 2 ^ 2 / ((1 - ff) * r2) ^ 2 < 1 := by
    linarith
  simpa [ellipsoid, Fin.sum_univ_three] using h4

/-- **Theorem 2(d).** Let a current `J` in a bounded conductor match the multipoles `g ≠ 0`, vanish outside
the ball of radius `r_d ≤ r_max`, and have dissipation at most `L` for a conductivity `σ' ≤ σ(|x|)`,
with a radial envelope `σ` in `L²(B_{r_max})`. Then `r_d` lies in the set of radii with
`Φ_min[g; σ, B_r] ≤ L`, so `r_d ≥ r_min`, the infimum of this set. By `quadrature_root` `r_min` is a
solution of `Φ_min[g; σ, B_r] = L`, and the only one if `σ > 0` near `r_min`. -/
theorem theorem_2d {ι : Type*} [Fintype ι] {mu0 aa : ℝ} (hmu : 0 < mu0) (ha : 0 < aa)
    (SS : MultipoleFamily ι) {gg : ι → ℝ} (hg : gg ≠ 0) {sg : ℝ → ℝ} (hsm : Measurable sg)
    (hs0 : ∀ rr, 0 ≤ sg rr) {rm : ℝ} (hrm : 0 < rm)
    (hL2 : MemLp (fun xx : E3 => sg ‖xx‖) 2 (volume.restrict (shell 0 rm))) {Om : Set E3}
    (hO : MeasurableSet Om) (hb : Bornology.IsBounded Om) {sa : E3 → ℝ} (hsa : ∀ xx, 0 ≤ sa xx)
    {rd : ℝ} (hrd : rd ∈ Ioc 0 rm) (henv : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, ‖xx‖ < rd → sa xx ≤ sg ‖xx‖)
    {JJ : L2V Om} (hJ : JJ ∈ admissible mu0 aa Om SS gg)
    (hsupp : ∀ᵐ xx ∂(volume : Measure E3).restrict Om, rd ≤ ‖xx‖ → JJ xx = 0) {LL : ℝ} (hLL : 0 < LL)
    (hPhi : ohmic Om sa JJ ≤ ENNReal.ofReal LL) :
    quadrature sg (quadratureCoefficient mu0 aa SS gg) (fun al => 2 * SS.deg al + 2) rd ≤ ENNReal.ofReal LL ∧
      sInf {rr | rr ∈ Ioc 0 rm ∧ quadrature sg (quadratureCoefficient mu0 aa SS gg)
        (fun al => 2 * SS.deg al + 2) rr ≤ ENNReal.ofReal LL} ≤ rd := by
  have hsub : shell 0 rd ⊆ shell 0 rm := fun xx hx => ⟨hx.1.trans_le hrd.2, Or.inr rfl⟩
  have hL2d : MemLp (fun xx : E3 => sg ‖xx‖) 2 (volume.restrict (shell 0 rd)) :=
    hL2.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hout : ∀ xx : E3, xx ∉ shell 0 rd → rd ≤ ‖xx‖ := fun xx hx => by
    by_contra hlt
    exact hx ⟨not_le.1 hlt, Or.inr rfl⟩
  obtain ⟨KK, hK, hle⟩ := exists_extension (sa := sa) (sg := fun xx => sg ‖xx‖) hO
    (isOpen_shell 0 rd).measurableSet hb (isBounded_shell 0 rd) hJ
    (hsupp.mono fun xx a1 hx => a1 (hout xx hx)) (henv.mono fun xx a1 hx => a1 hx.1)
  have hKL : ohmic (shell 0 rd) (fun xx => sg ‖xx‖) KK ≤ ENNReal.ofReal LL := hle.trans hPhi
  have hmom : ∀ al, 0 < ∫ rr in (0 : ℝ)..rd, sg rr * rr ^ (2 * SS.deg al + 2) := by
    intro al
    refine lt_of_le_of_ne (intervalIntegral.integral_nonneg hrd.1.le fun rr hr =>
      mul_nonneg (hs0 rr) (pow_nonneg hr.1 _)) fun hzero => hg ?_
    have h1 := current_eq_zero hsm (hKL.trans_lt ENNReal.ofReal_lt_top).ne
      (radial_eq_zero hs0 hrd.1 hL2d hzero.symm)
    funext be
    have h2 := hK.2 be
    have h3 : ∫ xx in shell 0 rd, ⟪KK xx, toroidal (SS.poly be) xx⟫ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [h1] with xx a1
      rw [a1, inner_zero_left, Pi.zero_apply]
    rw [h3] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (kappa_pos hmu ha _).ne'
  have hq : quadrature sg (quadratureCoefficient mu0 aa SS gg) (fun al => 2 * SS.deg al + 2) rd
      ≤ ENNReal.ofReal LL := by
    rw [quadrature_eq_ofReal ha SS gg hmom]
    exact ((theorem_2a hmu ha SS le_rfl hrd.1 hsm hs0 hL2d hmom gg).1.2 ⟨KK, hK, rfl⟩).trans hKL
  exact ⟨hq, csInf_le ⟨0, fun rr hr => hr.1.1.le⟩ ⟨hrd, hq⟩⟩

/-- **Theorem 2(d), nested sets.** The minimal dissipation for a uniform conductivity does not increase
when the conductor grows; in particular on homologous spheroids `E_{r,r,(1-f)r}`. -/
theorem theorem_2d_nested {ι : Type*} {mu0 aa s0 : ℝ} (SS : MultipoleFamily ι) (gg : ι → ℝ) {O1 O2 : Set E3}
    (h1 : MeasurableSet O1) (h2 : MeasurableSet O2) (hb : Bornology.IsBounded O2) (hsub : O1 ⊆ O2) :
    (⨅ KK ∈ admissible mu0 aa O2 SS gg, ohmic O2 (fun _ => s0) KK)
      ≤ ⨅ KK ∈ admissible mu0 aa O1 SS gg, ohmic O1 (fun _ => s0) KK := by
  refine le_iInf₂ fun JJ hJ => ?_
  obtain ⟨KK, hK, hle⟩ := exists_extension (sa := fun _ => s0) (sg := fun _ => s0) h1 h2
    (hb.subset hsub) hb hJ
    ((ae_restrict_mem h1).mono fun xx hx hn => absurd (hsub hx) hn) (.of_forall fun _ _ => le_rfl)
  exact iInf₂_le_of_le KK hK hle

/-- **Theorem 2(d), homologous spheroids.** A current in the spheroid `E_{r_d,r_d,(1-f)r_d}` with
dissipation at most `L` for the uniform envelope `σ₀` gives `r_d ≥ inf {r : Φ_min[g; σ₀, E_r] ≤ L}`, and
the set of these radii is an up-set. -/
theorem theorem_2d_spheroid {ι : Type*} {mu0 aa s0 ff : ℝ} (hf0 : 0 ≤ ff) (hf1 : ff < 1)
    (SS : MultipoleFamily ι) (gg : ι → ℝ) {LL : ℝ≥0∞} {rd : ℝ} (hrd : 0 < rd)
    {JJ : L2V (ellipsoid ![rd, rd, (1 - ff) * rd])}
    (hJ : JJ ∈ admissible mu0 aa (ellipsoid ![rd, rd, (1 - ff) * rd]) SS gg)
    (hPhi : ohmic (ellipsoid ![rd, rd, (1 - ff) * rd]) (fun _ => s0) JJ ≤ LL) :
    (∀ r1 r2 : ℝ, 0 < r1 → r1 ≤ r2 →
      (⨅ KK ∈ admissible mu0 aa (ellipsoid ![r2, r2, (1 - ff) * r2]) SS gg,
          ohmic (ellipsoid ![r2, r2, (1 - ff) * r2]) (fun _ => s0) KK)
        ≤ ⨅ KK ∈ admissible mu0 aa (ellipsoid ![r1, r1, (1 - ff) * r1]) SS gg,
          ohmic (ellipsoid ![r1, r1, (1 - ff) * r1]) (fun _ => s0) KK) ∧
    sInf {rr : ℝ | 0 < rr ∧ (⨅ KK ∈ admissible mu0 aa (ellipsoid ![rr, rr, (1 - ff) * rr]) SS gg,
        ohmic (ellipsoid ![rr, rr, (1 - ff) * rr]) (fun _ => s0) KK) ≤ LL} ≤ rd := by
  refine ⟨fun r1 r2 h1 h12 => theorem_2d_nested SS gg (measurableSet_ellipsoid _)
    (measurableSet_ellipsoid _) (isBounded_spheroid hf0 hf1 (h1.trans_le h12))
    (spheroid_mono hf1 h1 h12), ?_⟩
  exact csInf_le ⟨0, fun rr hr => hr.1.le⟩ ⟨hrd, iInf₂_le_of_le JJ hJ hPhi⟩

end DynamoLaws
