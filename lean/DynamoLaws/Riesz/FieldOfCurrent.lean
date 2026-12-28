-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Basic
public import DynamoLaws.Riesz.BiotSavart
public import DynamoLaws.Riesz.BiotSavartSymm
public import DynamoLaws.Riesz.Bilinear
public import DynamoLaws.Riesz.TalentiProof
import all DynamoLaws.Riesz.BiotSavart

/-!
# The magnetic field of a current is its Biot–Savart field

A smooth compactly supported test field is `Φ = ∇ × H + ∇q` with `H` its Biot–Savart field and
`q = N * (∇·Φ)`, both of order `|x|⁻²`. Ampère's and Gauss' laws, tested with cut-offs of `H` and `q`,
give `∫ B·Φ = μ₀ ∫_Ω J·H`, and the symmetry of the Biot–Savart pairing gives the theorem.
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Gradient ENNReal NNReal ContDiff

/-! ### The divergence and the curl -/

private lemma contDiff_divVec {FF : E3 → E3} (hF : ContDiff ℝ ∞ FF) : ContDiff ℝ ∞ (divVec FF) := by
  have hterm : ∀ jj : Fin 3, ContDiff ℝ ∞ (fun xx => (fderiv ℝ FF xx (basisVec jj)) jj) := fun jj =>
    contDiff_coord ((contDiff_fderiv_top hF).clm_apply contDiff_const) jj
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

private lemma hasCompactSupport_divVec {FF : E3 → E3} (hc : HasCompactSupport FF) :
    HasCompactSupport (divVec FF) := by
  refine (hc.fderiv (𝕜 := ℝ)).mono fun xx hx => ?_
  rw [Function.mem_support] at hx ⊢
  intro h0
  exact hx (by simp [divVec, h0])

private lemma continuous_curl {FF : E3 → E3} (hF : ContDiff ℝ 1 FF) : Continuous (curl FF) := by
  have hterm : ∀ jj ii : Fin 3, Continuous (fun xx => (fderiv ℝ FF xx (basisVec jj)) ii) := fun jj ii =>
    (continuous_coord ii).comp ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have heq : curl FF = fun xx =>
      ((fderiv ℝ FF xx (basisVec 1)) 2 - (fderiv ℝ FF xx (basisVec 2)) 1) • basisVec 0 +
      ((fderiv ℝ FF xx (basisVec 2)) 0 - (fderiv ℝ FF xx (basisVec 0)) 2) • basisVec 1 +
      ((fderiv ℝ FF xx (basisVec 0)) 1 - (fderiv ℝ FF xx (basisVec 1)) 0) • basisVec 2 := by
    funext xx
    rw [eq_sum_basisVec (curl FF xx)]
    rfl
  rw [heq]
  exact ((((hterm 1 2).sub (hterm 2 1)).smul continuous_const).add
    (((hterm 2 0).sub (hterm 0 2)).smul continuous_const)).add
    (((hterm 0 1).sub (hterm 1 0)).smul continuous_const)

private lemma hasCompactSupport_curl {FF : E3 → E3} (hc : HasCompactSupport FF) :
    HasCompactSupport (curl FF) := by
  refine (hc.fderiv (𝕜 := ℝ)).mono fun xx hx => ?_
  rw [Function.mem_support] at hx ⊢
  intro h0
  refine hx (ext_E3 ?_ ?_ ?_) <;> simp [curl, h0]

private lemma curl_smul {ph : E3 → ℝ} {AA : E3 → E3} {xx : E3} (hp : DifferentiableAt ℝ ph xx)
    (hA : DifferentiableAt ℝ AA xx) :
    curl (fun yy => ph yy • AA yy) xx = ph xx • curl AA xx + cross (∇ ph xx) (AA xx) := by
  have h1 : fderiv ℝ (fun yy => ph yy • AA yy) xx
      = ph xx • fderiv ℝ AA xx + (fderiv ℝ ph xx).smulRight (AA xx) :=
    (hp.hasFDerivAt.fun_smul hA.hasFDerivAt).fderiv
  have h2 : ∀ (vv : E3) (ii : Fin 3), fderiv ℝ (fun yy => ph yy • AA yy) xx vv ii
      = ph xx * fderiv ℝ AA xx vv ii + fderiv ℝ ph xx vv * AA xx ii := fun vv ii => by
    rw [h1]; rfl
  have h3 : ∀ jj : Fin 3, (∇ ph xx) jj = fderiv ℝ ph xx (basisVec jj) := fun jj => by
    rw [← inner_basisVec, inner_gradient_eq_fderiv]
  have k0 : ∀ FF : E3 → E3, curl FF xx 0 = fderiv ℝ FF xx (basisVec 1) 2 - fderiv ℝ FF xx (basisVec 2) 1 :=
    fun _ => rfl
  have k1 : ∀ FF : E3 → E3, curl FF xx 1 = fderiv ℝ FF xx (basisVec 2) 0 - fderiv ℝ FF xx (basisVec 0) 2 :=
    fun _ => rfl
  have k2 : ∀ FF : E3 → E3, curl FF xx 2 = fderiv ℝ FF xx (basisVec 0) 1 - fderiv ℝ FF xx (basisVec 1) 0 :=
    fun _ => rfl
  refine ext_E3 ?_ ?_ ?_ <;>
    simp only [k0, k1, k2, cross_apply_zero, cross_apply_one, cross_apply_two,
      h2, h3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma gradient_mul {ph gg : E3 → ℝ} {xx : E3} (hp : DifferentiableAt ℝ ph xx)
    (hg : DifferentiableAt ℝ gg xx) :
    ∇ (fun yy => ph yy * gg yy) xx = ph xx • ∇ gg xx + gg xx • ∇ ph xx := by
  refine ext_inner_right ℝ fun vv => ?_
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_gradient_eq_fderiv,
    inner_gradient_eq_fderiv, inner_gradient_eq_fderiv, fderiv_fun_mul hp hg]
  simp

/-! ### The scalar potential of the divergence -/

/-- The scalar product `⟪a, z⟫` as a vector on the first axis. -/
private def innerCLM : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun aa zz : E3 => ⟪aa, zz⟫ • basisVec 0)
    (fun a1 a2 zz => by rw [inner_add_left, add_smul])
    (fun cc aa zz => by rw [real_inner_smul_left, mul_smul])
    (fun aa z1 z2 => by rw [inner_add_right, add_smul])
    (fun cc aa zz => by rw [real_inner_smul_right, mul_smul])) 1 (fun aa zz => by
      rw [LinearMap.mk₂_apply, norm_smul, norm_basisVec, mul_one, one_mul]
      exact norm_inner_le_norm aa zz)

private lemma innerCLM_apply (aa zz : E3) : innerCLM aa zz = ⟪aa, zz⟫ • basisVec 0 := rfl

/-- The potential `q = N * (∇·Φ)`, in the form `(4π)⁻¹ ∫ Φ(y)·(x - y)/|x - y|³ dy`. -/
private def pot (Ph : E3 → E3) (xx : E3) : ℝ := kernelInt innerCLM Ph xx 0

private lemma contDiff_pot {Ph : E3 → E3} (hP : ContDiff ℝ ∞ Ph) (hc : HasCompactSupport Ph) :
    ContDiff ℝ 1 (pot Ph) := by
  have hev : pot Ph = (innerSL ℝ (basisVec 0)) ∘ kernelInt innerCLM Ph := by
    ext yy
    exact (inner_basisVec_left 0 _).symm
  rw [hev]
  exact (innerSL ℝ (basisVec 0)).contDiff.comp (contDiff_one_kernelInt innerCLM hP hc)

private lemma exists_pot_decay {Ph : E3 → E3} (hP : ContDiff ℝ ∞ Ph) (hc : HasCompactSupport Ph) :
    ∃ CC : ℝ, ∀ xx, ‖pot Ph xx‖ ≤ CC / (1 + ‖xx‖) ^ 2 := by
  obtain ⟨CC, hC⟩ := exists_kernelInt_decay innerCLM hP.continuous hc
  exact ⟨CC, fun xx => (abs_apply_le_norm _ 0).trans (hC xx)⟩

private lemma gradient_pot {Ph : E3 → E3} (hP : ContDiff ℝ ∞ Ph) (hc : HasCompactSupport Ph) (xx : E3) :
    ∇ (pot Ph) xx = kernelInt smulCLM (divVec Ph) xx := by
  have hd : Differentiable ℝ Ph := differentiable_of_contDiff hP
  ext jj
  have h1 : (∇ (pot Ph) xx) jj = kernelInt innerCLM (fun yy => fderiv ℝ Ph yy (basisVec jj)) xx 0 := by
    rw [← fderiv_kernelInt innerCLM hP hc xx (basisVec jj)]
    exact gradient_coord_apply ((contDiff_one_kernelInt innerCLM hP hc).differentiable one_ne_zero) 0 jj xx
  have i1 := integrable_kernelInt_sub innerCLM
    ((continuous_fderiv_top hP).clm_apply (continuous_const (y := basisVec jj)))
    (hasCompactSupport_fderiv_apply hc (basisVec jj)) xx
  have i2 := integrable_kernelInt_sub smulCLM (contDiff_divVec hP).continuous (hasCompactSupport_divVec hc) xx
  have i3 : ∀ ii : Fin 3, Integrable
      (fun zz : E3 => (‖zz‖ ^ 3)⁻¹ • cross (∇ (fun yy => Ph yy ii) (xx - zz)) zz) volume := fun ii =>
    integrable_kernelInt_sub crossCLM (continuous_gradient (contDiff_one_of_top (contDiff_coord hP ii)))
      (hasCompactSupport_gradient (hasCompactSupport_coord hc ii)) xx
  have j3 : ∀ ii : Fin 3, Integrable (fun zz : E3 => ⟪cross (basisVec jj) (basisVec ii),
      (‖zz‖ ^ 3)⁻¹ • cross (∇ (fun yy => Ph yy ii) (xx - zz)) zz⟫) volume := fun ii =>
    (innerSL ℝ (cross (basisVec jj) (basisVec ii))).integrable_comp (i3 ii)
  have h3 : ∀ ii : Fin 3, ∫ zz : E3, ⟪cross (basisVec jj) (basisVec ii),
      (‖zz‖ ^ 3)⁻¹ • cross (∇ (fun yy => Ph yy ii) (xx - zz)) zz⟫ = 0 := fun ii => by
    have h4 := (innerSL ℝ (cross (basisVec jj) (basisVec ii))).integral_comp_comm (i3 ii)
    rw [integral_cross_gradient_kernel (contDiff_one_of_top (contDiff_coord hP ii))
      (hasCompactSupport_coord hc ii) xx, map_zero] at h4
    exact h4
  have e1 : (∫ zz : E3, (‖zz‖ ^ 3)⁻¹ • innerCLM (fderiv ℝ Ph (xx - zz) (basisVec jj)) zz) 0
      = ∫ zz : E3, ⟪basisVec 0, (‖zz‖ ^ 3)⁻¹ • innerCLM (fderiv ℝ Ph (xx - zz) (basisVec jj)) zz⟫ := by
    rw [← inner_basisVec_left]
    exact ((innerSL ℝ (basisVec 0)).integral_comp_comm i1).symm
  have e2 : (∫ zz : E3, (‖zz‖ ^ 3)⁻¹ • smulCLM (divVec Ph (xx - zz)) zz) jj
      = ∫ zz : E3, ⟪basisVec jj, (‖zz‖ ^ 3)⁻¹ • smulCLM (divVec Ph (xx - zz)) zz⟫ := by
    rw [← inner_basisVec_left]
    exact ((innerSL ℝ (basisVec jj)).integral_comp_comm i2).symm
  have j2 : Integrable (fun zz : E3 => ⟪basisVec jj, (‖zz‖ ^ 3)⁻¹ • smulCLM (divVec Ph (xx - zz)) zz⟫) volume :=
    (innerSL ℝ (basisVec jj)).integrable_comp i2
  have key : ∀ zz : E3, ⟪basisVec 0, (‖zz‖ ^ 3)⁻¹ • innerCLM (fderiv ℝ Ph (xx - zz) (basisVec jj)) zz⟫
      = ⟪basisVec jj, (‖zz‖ ^ 3)⁻¹ • smulCLM (divVec Ph (xx - zz)) zz⟫
        + (⟪cross (basisVec jj) (basisVec 0), (‖zz‖ ^ 3)⁻¹ • cross (∇ (fun yy => Ph yy 0) (xx - zz)) zz⟫
        + ⟪cross (basisVec jj) (basisVec 1), (‖zz‖ ^ 3)⁻¹ • cross (∇ (fun yy => Ph yy 1) (xx - zz)) zz⟫
        + ⟪cross (basisVec jj) (basisVec 2), (‖zz‖ ^ 3)⁻¹ • cross (∇ (fun yy => Ph yy 2) (xx - zz)) zz⟫) := by
    intro zz
    simp only [real_inner_smul_right, innerCLM_apply, smulCLM_apply, inner_basisVec_left]
    rw [inner_eq_sum, inner_eq_sum, inner_eq_sum, inner_eq_sum]
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two, gradient_coord_apply hd, divVec]
    fin_cases jj <;> simp [basisVec_apply] <;> ring
  rw [h1, kernelInt_eq_sub, kernelInt_eq_sub, PiLp.smul_apply, PiLp.smul_apply, e1, e2]
  congr 1
  simp_rw [key]
  rw [integral_add j2 (integrable_add_fun (integrable_add_fun (j3 0) (j3 1)) (j3 2)),
    integral_add (integrable_add_fun (j3 0) (j3 1)) (j3 2),
    integral_add (j3 0) (j3 1), h3 0, h3 1, h3 2]
  ring

/-- `Φ = ∇ × H + ∇q`. -/
private lemma curl_add_gradient_pot {Ph : E3 → E3} (hP : ContDiff ℝ ∞ Ph) (hc : HasCompactSupport Ph)
    (xx : E3) : curl (biotSavart Ph) xx + ∇ (pot Ph) xx = Ph xx := by
  rw [curl_biotSavart_eq hP hc, gradient_pot hP hc, sub_add_cancel]

/-! ### The cut-off -/

private def bumpE : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩

private def cut (TT : ℝ) (xx : E3) : ℝ := bumpE (TT⁻¹ • xx)

private lemma contDiff_cut (TT : ℝ) : ContDiff ℝ 1 (cut TT) :=
  bumpE.contDiff.comp (contDiff_const_smul TT⁻¹)

private lemma cut_eq_one {TT : ℝ} (hT : 0 < TT) {xx : E3} (hx : ‖xx‖ ≤ TT) : cut TT xx = 1 := by
  apply bumpE.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hT, inv_mul_le_iff₀ hT]
  change ‖xx‖ ≤ TT * 1
  linarith

private lemma hasCompactSupport_cut {TT : ℝ} (hT : 0 < TT) : HasCompactSupport (cut TT) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (2 * TT)) fun xx hx => ?_
  rw [mem_closedBall_zero_iff]
  by_contra h
  refine hx (bumpE.zero_of_le_dist ?_)
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hT, le_inv_mul_iff₀ hT]
  change TT * 2 ≤ ‖xx‖
  linarith [not_le.1 h]

private lemma exists_gradient_cut_bound : ∃ CC : ℝ, 0 ≤ CC ∧ ∀ TT : ℝ, 0 < TT → ∀ xx : E3,
    ‖∇ (cut TT) xx‖ ≤ CC / TT := by
  obtain ⟨CC, hC0, hC⟩ := exists_bound_of_hasCompactSupport
    ((bumpE.contDiff (n := 1)).continuous_fderiv one_ne_zero) (bumpE.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨CC, hC0, fun TT hT xx => ?_⟩
  have h1 : fderiv ℝ (cut TT) xx = TT⁻¹ • fderiv ℝ bumpE (TT⁻¹ • xx) := fderiv_comp_smul TT⁻¹
  have h2 : ‖∇ (cut TT) xx‖ = ‖fderiv ℝ (cut TT) xx‖ := by simp [gradient]
  rw [h2, h1, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hT, div_eq_inv_mul]
  gcongr
  exact hC _

/-! ### The pairing of the field with a test field -/

private lemma integrable_inner_of {uu vv : E3 → E3} (hu : MemLp uu 2 volume) (hv : MemLp vv 2 volume) :
    Integrable (fun xx => ⟪uu xx, vv xx⟫) volume := by
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hu.toLp uu) (hv.toLp vv)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with xx h1 h2
  rw [h1, h2]

private lemma pairing_smooth {mu0 : ℝ} {Om : Set E3} (hO : MeasurableSet Om) (hb : Bornology.IsBounded Om)
    {JJ BB : E3 → E3} (hB : MemLp BB 2 volume) (hF : IsFieldOf mu0 Om JJ BB) {Ph : E3 → E3}
    (hP : ContDiff ℝ ∞ Ph) (hc : HasCompactSupport Ph) :
    ∫ xx, ⟪BB xx, Ph xx⟫ = mu0 * ∫ xx in Om, ⟪JJ xx, biotSavart Ph xx⟫ := by
  have hH1 := contDiff_biotSavart hP hc
  have hq1 := contDiff_pot hP hc
  have hH2 : MemLp (biotSavart Ph) 2 volume := by
    exact_mod_cast memLp_of_decay (p := 2) le_rfl hH1.continuous.aestronglyMeasurable
      (exists_biotSavart_decay hP.continuous hc)
  have hq2 : MemLp (pot Ph) 2 volume := by
    exact_mod_cast memLp_of_decay (p := 2) le_rfl hq1.continuous.aestronglyMeasurable (exists_pot_decay hP hc)
  have hP2 : MemLp Ph 2 volume := hP.continuous.memLp_of_hasCompactSupport hc
  obtain ⟨CC, hC0, hC⟩ := exists_gradient_cut_bound
  obtain ⟨R1, hR1⟩ := hb.subset_closedBall (0 : E3)
  obtain ⟨R2, _, hR2⟩ := exists_radius_of_hasCompactSupport hc
  have iW : Integrable (fun xx => ‖BB xx‖ * ‖biotSavart Ph xx‖ + ‖BB xx‖ * ‖pot Ph xx‖) volume :=
    (hB.norm.integrable_mul hH2.norm).add (hB.norm.integrable_mul hq2.norm)
  have iP := integrable_inner_of hB hP2
  set WW : ℝ := ∫ xx, (‖BB xx‖ * ‖biotSavart Ph xx‖ + ‖BB xx‖ * ‖pot Ph xx‖) with hWW
  have key : ∀ TT : ℝ, 0 < TT → R1 ≤ TT → R2 ≤ TT →
      |(∫ xx, ⟪BB xx, Ph xx⟫) - mu0 * ∫ xx in Om, ⟪JJ xx, biotSavart Ph xx⟫| ≤ CC * WW / TT := by
    intro TT h0 h1 h2
    have hcut := contDiff_cut TT
    have hcd := hcut.differentiable one_ne_zero
    have hcs := hasCompactSupport_cut h0
    have c1 : ContDiff ℝ 1 (fun xx => cut TT xx • biotSavart Ph xx) := hcut.smul hH1
    have c2 : ContDiff ℝ 1 (fun xx => cut TT xx * pot Ph xx) := hcut.mul hq1
    have s1 : HasCompactSupport (fun xx => cut TT xx • biotSavart Ph xx) := hcs.smul_right
    have s2 : HasCompactSupport (fun xx => cut TT xx * pot Ph xx) := hcs.mul_right
    have a1 := hF.ampere _ c1 s1
    have a2 := hF.gauss _ c2 s2
    have i1 : Integrable (fun xx => ⟪BB xx, curl (fun yy => cut TT yy • biotSavart Ph yy) xx⟫) volume :=
      integrable_inner_of hB ((continuous_curl c1).memLp_of_hasCompactSupport (hasCompactSupport_curl s1))
    have i2 : Integrable (fun xx => ⟪BB xx, ∇ (fun yy => cut TT yy * pot Ph yy) xx⟫) volume :=
      integrable_inner_of hB ((continuous_gradient c2).memLp_of_hasCompactSupport (hasCompactSupport_gradient s2))
    have a3 : ∫ xx in Om, ⟪JJ xx, cut TT xx • biotSavart Ph xx⟫ = ∫ xx in Om, ⟪JJ xx, biotSavart Ph xx⟫ := by
      refine setIntegral_congr_fun hO fun xx hx => ?_
      have h3 := hR1 hx
      rw [mem_closedBall_zero_iff] at h3
      simp only [cut_eq_one h0 (h3.trans h1), one_smul]
    have a4 : ∀ xx, ⟪BB xx, curl (fun yy => cut TT yy • biotSavart Ph yy) xx⟫
        + ⟪BB xx, ∇ (fun yy => cut TT yy * pot Ph yy) xx⟫ - ⟪BB xx, Ph xx⟫
        = ⟪BB xx, cross (∇ (cut TT) xx) (biotSavart Ph xx) + pot Ph xx • ∇ (cut TT) xx⟫ := fun xx => by
      have h3 : cut TT xx • Ph xx = Ph xx := by
        rcases le_or_gt ‖xx‖ TT with h | h
        · rw [cut_eq_one h0 h, one_smul]
        · rw [hR2 xx (h2.trans h.le), smul_zero]
      rw [curl_smul (hcd xx) (hH1.differentiable one_ne_zero xx),
        gradient_mul (hcd xx) (hq1.differentiable one_ne_zero xx), ← inner_add_right, ← inner_sub_right]
      congr 1
      rw [← curl_add_gradient_pot hP hc xx, smul_add] at h3
      rw [← curl_add_gradient_pot hP hc xx, ← h3]
      abel
    have a5 : ∀ xx, ‖⟪BB xx, cross (∇ (cut TT) xx) (biotSavart Ph xx) + pot Ph xx • ∇ (cut TT) xx⟫‖
        ≤ CC / TT * (‖BB xx‖ * ‖biotSavart Ph xx‖ + ‖BB xx‖ * ‖pot Ph xx‖) := fun xx => by
      calc _ ≤ ‖BB xx‖ * ‖cross (∇ (cut TT) xx) (biotSavart Ph xx) + pot Ph xx • ∇ (cut TT) xx‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖BB xx‖ * (‖∇ (cut TT) xx‖ * ‖biotSavart Ph xx‖ + ‖pot Ph xx‖ * ‖∇ (cut TT) xx‖) := by
            gcongr
            exact (norm_add_le _ _).trans (add_le_add (norm_cross_le _ _) (norm_smul _ _).le)
        _ ≤ ‖BB xx‖ * (CC / TT * ‖biotSavart Ph xx‖ + ‖pot Ph xx‖ * (CC / TT)) := by
            gcongr <;> exact hC TT h0 xx
        _ = _ := by ring
    have a6 : (∫ xx, ⟪BB xx, Ph xx⟫) - mu0 * (∫ xx in Om, ⟪JJ xx, biotSavart Ph xx⟫)
        = -∫ xx, ⟪BB xx, cross (∇ (cut TT) xx) (biotSavart Ph xx) + pot Ph xx • ∇ (cut TT) xx⟫ := by
      simp_rw [← a4]
      rw [integral_sub (integrable_add_fun i1 i2) iP, integral_add i1 i2, a1, a2, a3]
      ring
    rw [a6, abs_neg, ← Real.norm_eq_abs]
    calc _ ≤ ∫ xx, CC / TT * (‖BB xx‖ * ‖biotSavart Ph xx‖ + ‖BB xx‖ * ‖pot Ph xx‖) :=
          norm_integral_le_of_norm_le (iW.const_mul _) (ae_of_all _ a5)
      _ = _ := by rw [integral_const_mul]; ring
  have hlim : Tendsto (fun TT : ℝ => CC * WW / TT) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h1 := ge_of_tendsto hlim (by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop R1, eventually_ge_atTop R2] with TT b1 b2 b3
    exact key TT b1 b2 b3)
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _)))

/-! ### Symmetry of the Biot–Savart pairing for square-integrable currents -/

private lemma inner_cross_neg (aa bb cc : E3) : ⟪cross aa bb, cc⟫ = ⟪aa, cross cc (-bb)⟫ := by
  rw [inner_eq_sum, inner_eq_sum]
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.neg_apply]
  ring

private lemma symm_of_memLp_two {KK LL : E3 → E3} (hK : MemLp KK 2 volume) {RR : ℝ} (hR : 0 < RR)
    (hKs : ∀ xx, RR ≤ ‖xx‖ → KK xx = 0) (hL : Continuous LL) (hc : HasCompactSupport LL) :
    ∫ xx, ⟪biotSavart KK xx, LL xx⟫ = ∫ xx, ⟪KK xx, biotSavart LL xx⟫ := by
  obtain ⟨CC, hC0, hC⟩ := exists_bound_of_hasCompactSupport hL hc
  obtain ⟨RL, hRL, hLs⟩ := exists_radius_of_hasCompactSupport hc
  have hRL0 : 0 < RL := lt_of_lt_of_le one_pos hRL
  have hKm := hK.aestronglyMeasurable
  have hK1 : Integrable KK volume := by
    have h1 : IntegrableOn KK (Metric.closedBall 0 RR) volume :=
      (hK.locallyIntegrable (by norm_num)).integrableOn_isCompact (isCompact_closedBall _ _)
    refine h1.integrable_of_forall_notMem_eq_zero fun xx hx => hKs xx ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact hx.le
  let GG : E3 → E3 → ℝ := fun xx yy => ⟪(‖xx - yy‖ ^ 3)⁻¹ • cross (KK yy) (xx - yy), LL xx⟫
  have hswap : ∀ xx yy, GG xx yy = ⟪KK yy, (‖yy - xx‖ ^ 3)⁻¹ • cross (LL xx) (yy - xx)⟫ := fun xx yy => by
    dsimp only [GG]
    rw [real_inner_smul_left, real_inner_smul_right, inner_cross_neg, neg_sub, norm_sub_rev]
  have hbd : ∀ yy, Integrable (fun xx => (‖yy - xx‖ ^ 3)⁻¹ • cross (LL xx) (yy - xx)) volume := fun yy =>
    (biotSavart_bound hL.aestronglyMeasurable hRL0 hC hLs yy).1
  have hGm : AEStronglyMeasurable (Function.uncurry GG) (volume.prod volume) := by
    have m1 : AEStronglyMeasurable (fun pp : E3 × E3 => crossCLM (KK pp.2) (pp.1 - pp.2)) (volume.prod volume) :=
      crossCLM.continuous₂.comp_aestronglyMeasurable
        ((hKm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).prodMk
          (continuous_fst.sub continuous_snd).aestronglyMeasurable)
    have m2 : AEStronglyMeasurable (fun pp : E3 × E3 => (‖pp.1 - pp.2‖ ^ 3)⁻¹) (volume.prod volume) :=
      (((continuous_fst.sub continuous_snd).norm.pow 3).measurable.inv).aestronglyMeasurable
    exact (m2.smul m1).inner (hL.comp continuous_fst).aestronglyMeasurable
  have hGi : Integrable (Function.uncurry GG) (volume.prod volume) := by
    refine (integrable_prod_iff' hGm).2 ⟨ae_of_all _ fun yy => ?_, ?_⟩
    · change Integrable (fun xx => GG xx yy) volume
      simp_rw [hswap]
      exact (innerSL ℝ (KK yy)).integrable_comp (hbd yy)
    · refine (hK1.norm.mul_const (CC * (4 * Real.pi * RL + 4 * Real.pi / 3 * RL))).mono'
        hGm.norm.prod_swap.integral_prod_right' (ae_of_all _ fun yy => ?_)
      obtain ⟨k1, k2⟩ := integral_inv_sq_le hRL0 yy
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have h1 : ∀ xx, ‖GG xx yy‖
          ≤ (Metric.ball (0 : E3) RL).indicator (fun xx => ‖KK yy‖ * (CC * (‖yy - xx‖ ^ 2)⁻¹)) xx := fun xx => by
        by_cases hx : xx ∈ Metric.ball (0 : E3) RL
        · rw [indicator_of_mem hx, hswap]
          refine (norm_inner_le_norm _ _).trans ?_
          gcongr
          rw [norm_smul, norm_inv, norm_pow, norm_norm]
          calc (‖yy - xx‖ ^ 3)⁻¹ * ‖cross (LL xx) (yy - xx)‖
              ≤ (‖yy - xx‖ ^ 3)⁻¹ * (CC * ‖yy - xx‖) := by
                gcongr
                exact (norm_cross_le _ _).trans (by gcongr; exact hC xx)
            _ = _ := by
                rcases eq_or_ne ‖yy - xx‖ 0 with h | h
                · rw [h]; simp
                · field_simp
        · rw [indicator_of_notMem hx]
          rw [mem_ball_zero_iff, not_lt] at hx
          simp [GG, hLs xx hx]
      calc ∫ xx, ‖GG xx yy‖
          ≤ ∫ xx, (Metric.ball (0 : E3) RL).indicator (fun xx => ‖KK yy‖ * (CC * (‖yy - xx‖ ^ 2)⁻¹)) xx := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ?_ (ae_of_all _ h1)
            exact (integrable_indicator_iff measurableSet_ball).2 ((k1.const_mul CC).const_mul ‖KK yy‖)
        _ = ‖KK yy‖ * (CC * ∫ xx in Metric.ball (0 : E3) RL, (‖yy - xx‖ ^ 2)⁻¹) := by
            rw [integral_indicator measurableSet_ball, integral_const_mul, integral_const_mul]
        _ ≤ _ := by gcongr
  have hLeq : ∀ᵐ xx : E3, ⟪biotSavart KK xx, LL xx⟫ = (4 * Real.pi)⁻¹ * ∫ yy, GG xx yy := by
    filter_upwards [biotSavart_integrable_ae hK hR hKs] with xx hx
    unfold biotSavart
    rw [real_inner_smul_left, real_inner_comm]
    congr 1
    refine ((innerSL ℝ (LL xx)).integral_comp_comm hx).symm.trans (integral_congr_ae (ae_of_all _ fun yy => ?_))
    exact real_inner_comm ((‖xx - yy‖ ^ 3)⁻¹ • cross (KK yy) (xx - yy)) (LL xx)
  have hReq : ∀ yy : E3, ⟪KK yy, biotSavart LL yy⟫ = (4 * Real.pi)⁻¹ * ∫ xx, GG xx yy := fun yy => by
    unfold biotSavart
    rw [real_inner_smul_right]
    congr 1
    simp_rw [hswap]
    exact ((innerSL ℝ (KK yy)).integral_comp_comm (hbd yy)).symm
  rw [integral_congr_ae hLeq]
  simp_rw [hReq]
  rw [integral_const_mul, integral_const_mul, integral_integral_swap hGi]

private lemma locallyIntegrable_biotSavart {KK : E3 → E3} (hK : MemLp KK 2 volume) {RR : ℝ} (hR : 0 < RR)
    (hKs : ∀ xx, RR ≤ ‖xx‖ → KK xx = 0) : LocallyIntegrable (biotSavart KK) volume := by
  have h1 := biotSavart_endpoint_pair talentiInequality hK MemLp.zero hR hKs (fun _ _ => rfl)
  have h2 : (fun xx => Real.sqrt (‖KK xx‖ ^ 2 + ‖(0 : E3 → E3) xx‖ ^ 2)) = fun xx => ‖KK xx‖ := by
    ext xx
    simp [Real.sqrt_sq (norm_nonneg (KK xx))]
  have h3 : (fun xx => Real.sqrt (‖biotSavart KK xx‖ ^ 2 + ‖biotSavart 0 xx‖ ^ 2)) =
      fun xx => ‖biotSavart KK xx‖ := by
    ext xx
    have h4 : biotSavart (0 : E3 → E3) xx = 0 := by
      have h5 : ∀ yy : E3, cross ((0 : E3 → E3) yy) (xx - yy) = 0 := fun yy => by
        rw [← crossCLM_apply]; simp
      unfold biotSavart
      simp only [h5, smul_zero, integral_zero]
    simp [h4, Real.sqrt_sq (norm_nonneg (biotSavart KK xx))]
  rw [h2, h3] at h1
  have hm := aestronglyMeasurable_biotSavart hK.aestronglyMeasurable
  have h6 : MemLp (fun xx => ‖biotSavart KK xx‖) 6 volume :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr
      (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.norm.eLpNorm_lt_top))
  exact ((memLp_norm_iff hm).1 h6).locallyIntegrable (by norm_num)

/-- **Biot–Savart law.** A field `B ∈ L²(ℝ³)` with `∇ × B = μ₀ J 1_Ω` and `∇·B = 0` on `ℝ³` in the weak sense is
the Biot–Savart field of `μ₀ J 1_Ω`. -/
theorem biotSavart_of_isFieldOf {mu0 : ℝ} {Om : Set E3} (hO : MeasurableSet Om) (hb : Bornology.IsBounded Om)
    {JJ BB : E3 → E3} (hJ : MemLp JJ 2 (volume.restrict Om)) (hB : MemLp BB 2 volume)
    (hF : IsFieldOf mu0 Om JJ BB) :
    BB =ᵐ[volume] fun xx => mu0 • biotSavart (Om.indicator JJ) xx := by
  have hK : MemLp (Om.indicator JJ) 2 volume := (memLp_indicator_iff_restrict hO.nullMeasurableSet).2 hJ
  obtain ⟨R1, hR1⟩ := hb.subset_closedBall (0 : E3)
  have hR : 0 < |R1| + 1 := by positivity
  have hKs : ∀ xx, |R1| + 1 ≤ ‖xx‖ → Om.indicator JJ xx = 0 := fun xx hx => by
    refine indicator_of_notMem (fun h => ?_) _
    have h1 := hR1 h
    rw [mem_closedBall_zero_iff] at h1
    linarith [le_abs_self R1]
  have hloc := locallyIntegrable_biotSavart hK hR hKs
  have hBl := hF.locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hBl (hloc.smul mu0) fun gg hg hs => ?_
  have hi1 : Integrable (fun xx => gg xx • BB xx) volume :=
    hBl.integrable_smul_left_of_hasCompactSupport hg.continuous hs
  have hi2 : Integrable (fun xx => gg xx • mu0 • biotSavart (Om.indicator JJ) xx) volume :=
    (hloc.smul mu0).integrable_smul_left_of_hasCompactSupport hg.continuous hs
  ext ii
  have hP : ContDiff ℝ ∞ (fun xx => gg xx • basisVec ii) := hg.smul contDiff_const
  have hPc : HasCompactSupport (fun xx => gg xx • basisVec ii) := hs.smul_right
  have h1 := pairing_smooth hO hb hB hF hP hPc
  have h2 := symm_of_memLp_two hK hR hKs hP.continuous hPc
  have h3 : ∫ xx, ⟪Om.indicator JJ xx, biotSavart (fun xx => gg xx • basisVec ii) xx⟫
      = ∫ xx in Om, ⟪JJ xx, biotSavart (fun xx => gg xx • basisVec ii) xx⟫ := by
    rw [← integral_indicator hO]
    refine integral_congr_ae (ae_of_all _ fun xx => ?_)
    by_cases hx : xx ∈ Om <;> simp [hx]
  rw [← inner_basisVec_left ii, ← inner_basisVec_left ii]
  have e1 : ⟪basisVec ii, ∫ xx, gg xx • BB xx⟫ = ∫ xx, ⟪BB xx, gg xx • basisVec ii⟫ := by
    refine ((innerSL ℝ (basisVec ii)).integral_comp_comm hi1).symm.trans
      (integral_congr_ae (ae_of_all _ fun xx => ?_))
    change ⟪basisVec ii, gg xx • BB xx⟫ = ⟪BB xx, gg xx • basisVec ii⟫
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
  have e2 : ⟪basisVec ii, ∫ xx, gg xx • mu0 • biotSavart (Om.indicator JJ) xx⟫
      = mu0 * ∫ xx, ⟪biotSavart (Om.indicator JJ) xx, gg xx • basisVec ii⟫ := by
    rw [← integral_const_mul]
    refine ((innerSL ℝ (basisVec ii)).integral_comp_comm hi2).symm.trans
      (integral_congr_ae (ae_of_all _ fun xx => ?_))
    change ⟪basisVec ii, gg xx • mu0 • biotSavart (Om.indicator JJ) xx⟫
      = mu0 * ⟪biotSavart (Om.indicator JJ) xx, gg xx • basisVec ii⟫
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm]
    ring
  exact e1.trans (h1.trans ((congrArg (mu0 * ·) (h2.trans h3)).symm.trans e2.symm))

end DynamoLaws
