-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Basic

/-!
# Faraday's law for the poloidal flux
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient ENNReal

/-! ### Basic geometric and coordinate helpers -/

private def disk (R : ℝ) : Set (ℝ × ℝ) := {y | y.1 ^ 2 + y.2 ^ 2 < R ^ 2}

private def cyl (R : ℝ) : Set E3 := {x | x 0 ^ 2 + x 1 ^ 2 < R ^ 2 ∧ |x 2| < R}

private lemma basisVec_apply (j i : Fin 3) : basisVec j i = if i = j then 1 else 0 := by
  simp [basisVec, EuclideanSpace.single, Pi.single_apply]

private lemma vec3_0 (a b c : ℝ) : (!₂[a, b, c] : E3) 0 = a := by simp
private lemma vec3_1 (a b c : ℝ) : (!₂[a, b, c] : E3) 1 = b := by simp
private lemma vec3_2 (a b c : ℝ) : (!₂[a, b, c] : E3) 2 = c := by simp
private lemma mat3_0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma mat3_1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma mat3_2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private lemma vec_eq_sum_basis (a b c : ℝ) :
    !₂[a, b, c] = a • basisVec 0 + b • basisVec 1 + c • basisVec 2 := by
  ext i
  fin_cases i <;> simp [basisVec_apply]

private lemma inner_basisVec (u : E3) (j : Fin 3) : ⟪u, basisVec j⟫ = u j := by
  fin_cases j <;> simp [PiLp.inner_apply, basisVec_apply, Fin.sum_univ_three]

private lemma norm_sq_e3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [Fin.sum_univ_three, sq]

private lemma azimuthal_eq (x : E3) : azimuthal x = !₂[-x 1, x 0, 0] := by
  ext i
  fin_cases i <;> simp [azimuthal, cross, basisVec_apply]

private lemma continuous_azimuthal : Continuous azimuthal := by
  have h : azimuthal = fun x : E3 => (-x 1) • basisVec 0 + (x 0) • basisVec 1 := by
    ext x i
    rw [azimuthal_eq, vec_eq_sum_basis]
    simp
  rw [h]
  exact ((EuclideanSpace.proj (1 : Fin 3)).continuous.neg.smul continuous_const).add
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.smul continuous_const)

private lemma rotZ_cyl (tt r z : ℝ) :
    rotZ tt !₂[r, 0, z] = !₂[r * Real.cos tt, r * Real.sin tt, z] := by
  ext i
  fin_cases i <;> simp [rotZ, mul_comm]

private lemma exists_angle_of_sq_add_sq_pos {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) :
    ∃ φ : ℝ, a = Real.sqrt (a ^ 2 + b ^ 2) * Real.cos φ ∧
      b = Real.sqrt (a ^ 2 + b ^ 2) * Real.sin φ := by
  set s := Real.sqrt (a ^ 2 + b ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs2 : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (le_of_lt h)
  set u := a / s
  set v := b / s
  have huv : u ^ 2 + v ^ 2 = 1 := by
    simp only [u, v, div_pow]
    rw [← add_div, ← hs2, div_self (pow_ne_zero 2 hs_ne)]
  have hu_le : -1 ≤ u := by
    have : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
    nlinarith
  have hu_ge : u ≤ 1 := by
    have : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
    nlinarith
  have hsin_arccos : Real.sin (Real.arccos u) = |v| := by
    rw [Real.sin_arccos]
    have h1 : 1 - u ^ 2 = v ^ 2 := by linarith
    rw [h1, Real.sqrt_sq_eq_abs]
  by_cases hv : 0 ≤ v
  · refine ⟨Real.arccos u, ?_, ?_⟩
    · rw [Real.cos_arccos hu_le hu_ge]
      simp [u, mul_div_cancel₀ _ hs_ne]
    · rw [hsin_arccos, abs_of_nonneg hv]
      simp [v, mul_div_cancel₀ _ hs_ne]
  · refine ⟨-Real.arccos u, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hu_le hu_ge]
      simp [u, mul_div_cancel₀ _ hs_ne]
    · rw [Real.sin_neg, hsin_arccos, abs_of_neg (not_le.mp hv), neg_neg]
      simp [v, mul_div_cancel₀ _ hs_ne]

private lemma isOpen_disk (R : ℝ) : IsOpen (disk R) :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

private lemma measurableSet_disk (R : ℝ) : MeasurableSet (disk R) :=
  (isOpen_disk R).measurableSet

private lemma disk_subset_box {R : ℝ} (hR : 0 < R) : disk R ⊆ Ioo (-R) R ×ˢ Ioo (-R) R := by
  intro y hy
  simp only [disk, mem_setOf_eq] at hy
  have h1 : y.1 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg y.2]
  have h2 : y.2 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg y.1]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

private lemma volume_disk_lt_top (R : ℝ) : volume (disk R) < ⊤ := by
  by_cases hR : 0 < R
  · refine lt_of_le_of_lt (measure_mono (disk_subset_box hR)) ?_
    change (volume.prod volume) _ < ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
  · have hsub : disk R ⊆ Ioo (-|R| - 1) (|R| + 1) ×ˢ Ioo (-|R| - 1) (|R| + 1) := by
      intro y hy
      simp only [disk, mem_setOf_eq] at hy
      have h1 : y.1 ^ 2 < (|R| + 1) ^ 2 := by
        have : R ^ 2 = |R| ^ 2 := (sq_abs R).symm
        nlinarith [sq_nonneg y.2, abs_nonneg R]
      have h2 : y.2 ^ 2 < (|R| + 1) ^ 2 := by
        have : R ^ 2 = |R| ^ 2 := (sq_abs R).symm
        nlinarith [sq_nonneg y.1, abs_nonneg R]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [abs_nonneg R]
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    change (volume.prod volume) _ < ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top

private lemma isOpen_cyl (R : ℝ) : IsOpen (cyl R) := by
  have h0 : Continuous fun x : E3 => x 0 := (EuclideanSpace.proj (0 : Fin 3)).continuous
  have h1 : Continuous fun x : E3 => x 1 := (EuclideanSpace.proj (1 : Fin 3)).continuous
  have h2 : Continuous fun x : E3 => x 2 := (EuclideanSpace.proj (2 : Fin 3)).continuous
  exact (isOpen_lt ((h0.pow 2).add (h1.pow 2)) continuous_const).inter
    (isOpen_lt h2.abs continuous_const)

private lemma measurableSet_cyl (R : ℝ) : MeasurableSet (cyl R) :=
  (isOpen_cyl R).measurableSet

private lemma cyl_subset_closedBall {R : ℝ} (hR : 0 < R) : cyl R ⊆ Metric.closedBall 0 (2 * R) := by
  intro x hx
  simp only [cyl, mem_setOf_eq] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx2 : x 2 ^ 2 < R ^ 2 := by
    have : |x 2| ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (x 2)]) hx.2
    simpa [sq_abs] using this
  have hsq : ‖x‖ ^ 2 ≤ (2 * R) ^ 2 := by
    rw [norm_sq_e3]
    nlinarith
  nlinarith [norm_nonneg x]

private lemma setIntegral_eq_of_subset_of_diff_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) {f : α → ℝ} (h : ∀ x ∈ t \ s, f x = 0) :
    ∫ x in s, f x ∂μ = ∫ x in t, f x ∂μ := by
  rw [← integral_indicator hs, ← integral_indicator ht]
  congr 1
  ext x
  by_cases hxs : x ∈ s
  · simp [hxs, hst hxs]
  · by_cases hxt : x ∈ t
    · simp [hxs, hxt, h x ⟨hxt, hxs⟩]
    · simp [hxs, hxt]

private lemma ofReal_abs_eq_eNorm (x : ℝ) : ENNReal.ofReal |x| = ‖x‖ₑ := by
  change (Real.toNNReal |x| : ℝ≥0∞) = (‖x‖₊ : ℝ≥0∞)
  congr 1
  ext
  simp [abs_nonneg]

private lemma measurable_eNorm_real {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable fun x => ‖f x‖ₑ := by
  have h : (fun x => ‖f x‖ₑ) = fun x => ENNReal.ofReal ‖f x‖ := by
    ext x
    rw [Real.norm_eq_abs, ofReal_abs_eq_eNorm]
  rw [h]
  exact ENNReal.measurable_ofReal.comp hf.norm

private lemma setIntegral_prod_vol {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    (f : α × β → ℝ) {s : Set α} {t : Set β}
    (hf : IntegrableOn f (s ×ˢ t) volume) :
    ∫ z in s ×ˢ t, f z = ∫ x in s, ∫ y in t, f (x, y) :=
  setIntegral_prod f hf

private lemma setIntegral_prod_symm_vol {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    (f : α × β → ℝ) {s : Set α} {t : Set β}
    (hf : IntegrableOn f (s ×ˢ t) volume) :
    ∫ z in s ×ˢ t, f z = ∫ y in t, ∫ x in s, f (x, y) := by
  have hprod : (volume : Measure (α × β)).restrict (s ×ˢ t) =
      (volume.restrict s).prod (volume.restrict t) :=
    (Measure.prod_restrict s t).symm
  rw [IntegrableOn, hprod] at hf
  rw [hprod, integral_prod_symm f hf]

/-! ### Volume-preserving equivalence `E3 ≃ᵐ (ℝ × ℝ) × ℝ` -/

private def e3Equiv : E3 ≃ᵐ (ℝ × ℝ) × ℝ where
  toFun x := ((x 0, x 1), x 2)
  invFun p := !₂[p.1.1, p.1.2, p.2]
  left_inv x := by
    ext i
    fin_cases i <;> simp [vec3_0, vec3_1, vec3_2]
  right_inv p := by
    simp [vec3_0, vec3_1, vec3_2]
  measurable_toFun :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.measurable.prodMk
      (EuclideanSpace.proj (1 : Fin 3)).continuous.measurable).prodMk
      (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable
  measurable_invFun := by
    have hcont : Continuous fun p : (ℝ × ℝ) × ℝ => (!₂[p.1.1, p.1.2, p.2] : E3) := by
      have : (fun p : (ℝ × ℝ) × ℝ => (!₂[p.1.1, p.1.2, p.2] : E3)) =
          fun p => p.1.1 • basisVec 0 + p.1.2 • basisVec 1 + p.2 • basisVec 2 := by
        ext p i; rw [vec_eq_sum_basis]
      rw [this]
      exact (((continuous_fst.comp continuous_fst).smul continuous_const).add
        ((continuous_snd.comp continuous_fst).smul continuous_const)).add
        (continuous_snd.smul continuous_const)
    exact hcont.measurable

private lemma e3Equiv_apply (x : E3) : e3Equiv x = ((x 0, x 1), x 2) := rfl

private lemma e3Equiv_symm_apply (p : (ℝ × ℝ) × ℝ) : e3Equiv.symm p = !₂[p.1.1, p.1.2, p.2] := rfl

private lemma measurePreserving_e3Equiv : MeasurePreserving e3Equiv volume volume := by
  let ψ : (ℝ × ℝ) × ℝ ≃ᵐ (Fin 3 → ℝ) :=
    { toFun := fun p i => match i with
        | ⟨0, _⟩ => p.1.1
        | ⟨1, _⟩ => p.1.2
        | ⟨2, _⟩ => p.2
      invFun := fun f => ((f 0, f 1), f 2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl
      measurable_toFun := by
        rw [measurable_pi_iff]
        intro i
        fin_cases i
        · exact measurable_fst.comp measurable_fst
        · exact measurable_snd.comp measurable_fst
        · exact measurable_snd
      measurable_invFun :=
        ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk (measurable_pi_apply 2) }
  have hψ : MeasurePreserving ψ volume volume := by
    refine ⟨ψ.measurable, ?_⟩
    change Measure.map ψ volume = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply ψ.measurable (MeasurableSet.univ_pi hs)]
    have hpre : ψ ⁻¹' Set.univ.pi s = (s 0 ×ˢ s 1) ×ˢ s 2 := by
      ext ⟨⟨a, b⟩, c⟩
      simp only [mem_preimage, mem_univ_pi, mem_prod, ψ, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · intro h
        exact ⟨⟨h 0, h 1⟩, h 2⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩ i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
    rw [hpre]
    change (((volume : Measure ℝ).prod volume).prod volume) ((s 0 ×ˢ s 1) ×ˢ s 2) = _
    rw [Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three]
  have hψ_symm : MeasurePreserving ψ.symm volume volume :=
    ⟨ψ.symm.measurable, by
      rw [← hψ.map_eq, Measure.map_map ψ.symm.measurable ψ.measurable]
      have hid : ⇑ψ.symm ∘ ⇑ψ = id := funext ψ.left_inv
      rw [hid, Measure.map_id]⟩
  have h1 : MeasurePreserving (WithLp.ofLp : E3 → Fin 3 → ℝ) volume volume :=
    PiLp.volume_preserving_ofLp _
  exact hψ_symm.comp h1

private lemma e3Equiv_preimage_cyl (R : ℝ) :
    e3Equiv ⁻¹' (disk R ×ˢ Ioo (-R) R) = cyl R := by
  ext x
  simp [e3Equiv_apply, disk, cyl, abs_lt]

private lemma integrable_e3_iff {f : E3 → ℝ} :
    Integrable f volume ↔ Integrable (fun p : (ℝ × ℝ) × ℝ => f !₂[p.1.1, p.1.2, p.2]) volume := by
  have h := measurePreserving_e3Equiv.integrable_comp_emb e3Equiv.measurableEmbedding
    (g := fun p : (ℝ × ℝ) × ℝ => f (e3Equiv.symm p))
  have heq : (fun p => f (e3Equiv.symm p)) ∘ e3Equiv = f := by
    ext x
    simp
  rw [heq] at h
  simpa only [e3Equiv_symm_apply] using h

private lemma integral_e3_eq {f : E3 → ℝ} :
    ∫ x, f x = ∫ p : (ℝ × ℝ) × ℝ, f !₂[p.1.1, p.1.2, p.2] := by
  have h := measurePreserving_e3Equiv.integral_comp e3Equiv.measurableEmbedding
    (fun p : (ℝ × ℝ) × ℝ => f (e3Equiv.symm p))
  simpa only [MeasurableEquiv.symm_apply_apply, e3Equiv_symm_apply] using h

private lemma integrableOn_cyl_iff {f : E3 → ℝ} {R : ℝ} :
    IntegrableOn f (cyl R) volume ↔
      IntegrableOn (fun p : (ℝ × ℝ) × ℝ => f !₂[p.1.1, p.1.2, p.2]) (disk R ×ˢ Ioo (-R) R) volume := by
  rw [← integrable_indicator_iff (measurableSet_cyl R),
    ← integrable_indicator_iff ((measurableSet_disk R).prod measurableSet_Ioo)]
  rw [integrable_e3_iff]
  have hfun : (fun p : (ℝ × ℝ) × ℝ => (cyl R).indicator f !₂[p.1.1, p.1.2, p.2]) =
      (disk R ×ˢ Ioo (-R) R).indicator (fun p : (ℝ × ℝ) × ℝ => f !₂[p.1.1, p.1.2, p.2]) := by
    ext p
    by_cases hp : p ∈ disk R ×ˢ Ioo (-R) R
    · have hx : !₂[p.1.1, p.1.2, p.2] ∈ cyl R := by
        rw [← e3Equiv_symm_apply, ← e3Equiv_preimage_cyl]
        simpa using hp
      simp [hp, hx]
    · have hx : !₂[p.1.1, p.1.2, p.2] ∉ cyl R := by
        rw [← e3Equiv_symm_apply, ← e3Equiv_preimage_cyl]
        simpa using hp
      simp [hp, hx]
  rw [hfun]

private lemma setIntegral_cyl_eq {f : E3 → ℝ} {R : ℝ} :
    ∫ x in cyl R, f x = ∫ p in disk R ×ˢ Ioo (-R) R, f !₂[p.1.1, p.1.2, p.2] := by
  rw [← integral_indicator (measurableSet_cyl R),
    ← integral_indicator ((measurableSet_disk R).prod measurableSet_Ioo), integral_e3_eq]
  congr 1
  ext p
  by_cases hp : p ∈ disk R ×ˢ Ioo (-R) R
  · have hx : !₂[p.1.1, p.1.2, p.2] ∈ cyl R := by
      rw [← e3Equiv_symm_apply, ← e3Equiv_preimage_cyl]
      simpa using hp
    simp [hp, hx]
  · have hx : !₂[p.1.1, p.1.2, p.2] ∉ cyl R := by
      rw [← e3Equiv_symm_apply, ← e3Equiv_preimage_cyl]
      simpa using hp
    simp [hp, hx]

/-! ### Polar coordinates: null-set preservation and integrability transfer -/

private lemma continuous_polarCoord_symm' : Continuous polarCoord.symm := by
  have h : polarCoord.symm = fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2) :=
    funext polarCoord_symm_apply
  rw [h]
  exact (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
    (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))

private lemma measurable_polarCoord_symm' : Measurable polarCoord.symm :=
  continuous_polarCoord_symm'.measurable

private lemma measurableSet_polarCoord_target : MeasurableSet polarCoord.target := by
  rw [polarCoord_target]
  exact measurableSet_Ioi.prod measurableSet_Ioo

private lemma polarCoord_symm_sq_norm (p : ℝ × ℝ) :
    (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
  rw [polarCoord_symm_apply]
  have hcs := Real.cos_sq_add_sin_sq p.2
  nlinarith

private lemma ae_polarCoord_symm_not_mem {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (hs0 : volume s = 0) :
    ∀ᵐ p ∂volume.restrict polarCoord.target, polarCoord.symm p ∉ s := by
  have hstep : ∀ n : ℕ,
      ∀ᵐ p ∂volume.restrict polarCoord.target, polarCoord.symm p ∉ s ∩ disk (n : ℝ) := by
    intro n
    set t := s ∩ disk (n : ℝ)
    have ht_meas : MeasurableSet t := hs.inter (measurableSet_disk (n : ℝ))
    have ht0 : volume t = 0 := measure_mono_null inter_subset_left hs0
    set f : ℝ × ℝ → ℝ := t.indicator (fun _ => (1 : ℝ))
    have hf0 : f =ᵐ[volume] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr ht0] with y hy
      exact indicator_of_notMem hy _
    have hint_f : ∫ y, f y = 0 := by
      simp [integral_congr_ae hf0]
    set g : ℝ × ℝ → ℝ := fun p => p.1 * f (polarCoord.symm p)
    have hg_meas : Measurable g :=
      measurable_fst.mul ((measurable_const.indicator ht_meas).comp measurable_polarCoord_symm')
    have hg_nonneg : 0 ≤ᵐ[volume.restrict polarCoord.target] g := by
      filter_upwards [ae_restrict_mem measurableSet_polarCoord_target] with p hp
      rw [polarCoord_target] at hp
      have hf_nn : 0 ≤ f (polarCoord.symm p) := indicator_nonneg (fun _ _ => zero_le_one) _
      exact mul_nonneg (le_of_lt hp.1) hf_nn
    have hrect_fin : volume (Ioo (0 : ℝ) (n : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) < ⊤ := by
      change (volume.prod volume) _ < ⊤
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
    have hg_int : IntegrableOn g polarCoord.target volume := by
      have hdom : IntegrableOn
          ((Ioo (0 : ℝ) (n : ℝ) ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun _ => (n : ℝ)))
          polarCoord.target volume := by
        rw [IntegrableOn, integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)]
        haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (n : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hrect_fin⟩
        exact (integrable_const (n : ℝ)).mono_measure
          (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
      refine hdom.mono' hg_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_polarCoord_target] with p hp
      rw [polarCoord_target] at hp
      by_cases hmem : polarCoord.symm p ∈ t
      · have hp1 : p.1 < (n : ℝ) := by
          have hsq : p.1 ^ 2 < (n : ℝ) ^ 2 := by
            rw [← polarCoord_symm_sq_norm]
            exact hmem.2
          nlinarith [show 0 < p.1 from hp.1, Nat.cast_nonneg (α := ℝ) n]
        have hpr : p ∈ Ioo (0 : ℝ) (n : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hp1⟩, hp.2⟩
        simp only [g, f, indicator_of_mem hmem, indicator_of_mem hpr, mul_one, Real.norm_eq_abs,
          abs_of_pos hp.1]
        exact le_of_lt hp1
      · simp only [g, f, indicator_of_notMem hmem, mul_zero, norm_zero]
        exact indicator_nonneg (fun _ _ => Nat.cast_nonneg n) _
    have hg_zero : ∫ p in polarCoord.target, g p = 0 := by
      have hpol := integral_comp_polarCoord_symm f
      simp only [smul_eq_mul] at hpol
      rw [hpol, hint_f]
    have hgae := (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp hg_zero
    filter_upwards [hgae, ae_restrict_mem measurableSet_polarCoord_target] with p hgp hp
    rw [polarCoord_target] at hp
    intro hmem
    have h1 : p.1 * 1 = 0 := by
      have hgp' : p.1 * f (polarCoord.symm p) = 0 := hgp
      rwa [show f (polarCoord.symm p) = 1 from indicator_of_mem hmem _] at hgp'
    have hp1 : 0 < p.1 := hp.1
    linarith
  filter_upwards [ae_all_iff.mpr hstep] with p hp hmem
  obtain ⟨n, hn⟩ := exists_nat_gt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)
  have hnsq : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 < ((n + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg (polarCoord.symm p).1, sq_nonneg (polarCoord.symm p).2]
  exact hp (n + 1) ⟨hmem, hnsq⟩

private lemma ae_polarCoord_symm_eq {f g : ℝ × ℝ → ℝ} (h : f =ᵐ[volume] g) :
    (fun p => f (polarCoord.symm p)) =ᵐ[volume.restrict polarCoord.target]
      fun p => g (polarCoord.symm p) := by
  obtain ⟨s, hsub, hs_meas, hs0⟩ := exists_measurable_superset_of_null h
  filter_upwards [ae_polarCoord_symm_not_mem hs_meas hs0] with p hp
  by_contra hne
  exact hp (hsub hne)

private lemma lintegral_comp_polarCoord_symm_le' {f : ℝ × ℝ → ℝ} (hf : Integrable f volume) :
    ∫⁻ p in polarCoord.target, ‖p.1 * f (polarCoord.symm p)‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ := by
  set f' := hf.aestronglyMeasurable.mk f
  have hf'_meas : Measurable f' := (hf.aestronglyMeasurable.stronglyMeasurable_mk).measurable
  have hfeq : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'_int : Integrable f' volume := hf.congr hfeq
  have hcongr : (fun p => ‖p.1 * f (polarCoord.symm p)‖ₑ) =ᵐ[volume.restrict polarCoord.target]
      fun p => ‖p.1 * f' (polarCoord.symm p)‖ₑ := by
    filter_upwards [ae_polarCoord_symm_eq hfeq] with p hp
    rw [hp]
  rw [lintegral_congr_ae hcongr]
  have hnorm_eq : ∫⁻ y, ‖f y‖ₑ = ENNReal.ofReal (∫ y, ‖f' y‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf'_int.norm (Eventually.of_forall fun _ => norm_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hfeq] with y hy
    rw [hy, Real.norm_eq_abs, ofReal_abs_eq_eNorm]
  rw [hnorm_eq]
  set g : ℕ → ℝ × ℝ → ℝ := fun n y => (disk (n : ℝ)).indicator (fun y => min ‖f' y‖ (n : ℝ)) y
  set h : ℕ → ℝ × ℝ → ℝ := fun n p => p.1 * g n (polarCoord.symm p)
  set H : ℕ → ℝ × ℝ → ℝ≥0∞ := fun n p =>
    polarCoord.target.indicator (fun p => ENNReal.ofReal (h n p)) p
  have hH_meas : ∀ n, Measurable (H n) := fun n =>
    (ENNReal.measurable_ofReal.comp
      (measurable_fst.mul
        (((hf'_meas.norm.min measurable_const).indicator (measurableSet_disk n)).comp
          measurable_polarCoord_symm'))).indicator measurableSet_polarCoord_target
  have hH_mono : Monotone H := by
    intro m n hmn p
    by_cases hp : p ∈ polarCoord.target
    · simp only [H, indicator_of_mem hp]
      rw [polarCoord_target] at hp
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hp.1)
      by_cases hm : polarCoord.symm p ∈ disk (m : ℝ)
      · have hn : polarCoord.symm p ∈ disk (n : ℝ) := by
          simp only [disk, mem_setOf_eq] at hm ⊢
          have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        simp only [g, indicator_of_mem hm, indicator_of_mem hn]
        exact min_le_min le_rfl (Nat.cast_le.mpr hmn)
      · simp only [g, indicator_of_notMem hm]
        exact indicator_nonneg (fun y _ => le_min (norm_nonneg _) (Nat.cast_nonneg _)) _
    · simp only [H, indicator_of_notMem hp, le_refl]
  have hsup_ae : (fun p => ‖p.1 * f' (polarCoord.symm p)‖ₑ) =ᵐ[volume.restrict polarCoord.target]
      fun p => ⨆ n, H n p := by
    filter_upwards [ae_restrict_mem measurableSet_polarCoord_target] with p hp
    have hrhs : ‖p.1 * f' (polarCoord.symm p)‖ₑ = ENNReal.ofReal (p.1 * ‖f' (polarCoord.symm p)‖) := by
      rw [polarCoord_target] at hp
      rw [← ofReal_abs_eq_eNorm, abs_mul, abs_of_pos hp.1, Real.norm_eq_abs]
    rw [hrhs]
    refine le_antisymm ?_ ?_
    · obtain ⟨n, hn⟩ := exists_nat_gt (max p.1 ‖f' (polarCoord.symm p)‖)
      have hn1 : p.1 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
      have hn2 : ‖f' (polarCoord.symm p)‖ ≤ (n : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hn)
      have hmem : polarCoord.symm p ∈ disk (n : ℝ) := by
        rw [polarCoord_target] at hp
        simp only [disk, mem_setOf_eq, polarCoord_symm_sq_norm]
        nlinarith [show 0 < p.1 from hp.1]
      refine le_iSup_of_le n ?_
      simp only [H, indicator_of_mem hp, h, g, indicator_of_mem hmem, min_eq_left hn2, le_refl]
    · refine iSup_le fun n => ?_
      simp only [H, indicator_of_mem hp]
      rw [polarCoord_target] at hp
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hp.1)
      by_cases hm : polarCoord.symm p ∈ disk (n : ℝ)
      · simp only [g, indicator_of_mem hm]
        exact min_le_left _ _
      · simp only [g, indicator_of_notMem hm]
        exact norm_nonneg _
  rw [lintegral_congr_ae hsup_ae, lintegral_iSup hH_meas hH_mono]
  refine iSup_le fun n => ?_
  have hHn_eq : ∫⁻ p in polarCoord.target, H n p = ∫⁻ p in polarCoord.target, ENNReal.ofReal (h n p) := by
    refine setLIntegral_congr_fun measurableSet_polarCoord_target fun p hp => ?_
    simp only [H, indicator_of_mem hp]
  rw [hHn_eq]
  have hh_nn : 0 ≤ᵐ[volume.restrict polarCoord.target] h n := by
    filter_upwards [ae_restrict_mem measurableSet_polarCoord_target] with p hp
    rw [polarCoord_target] at hp
    exact mul_nonneg (le_of_lt hp.1)
      (indicator_nonneg (fun y _ => le_min (norm_nonneg _) (Nat.cast_nonneg _)) _)
  have hh_int : IntegrableOn (h n) polarCoord.target volume := by
    have hrect_fin : volume (Ioo (0 : ℝ) (n : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) < ⊤ := by
      change (volume.prod volume) _ < ⊤
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
    have hdom : IntegrableOn
        ((Ioo (0 : ℝ) (n : ℝ) ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun _ => (n : ℝ) * (n : ℝ)))
        polarCoord.target volume := by
      rw [IntegrableOn, integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)]
      haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (n : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hrect_fin⟩
      exact (integrable_const ((n : ℝ) * (n : ℝ))).mono_measure
        (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
    have hhm : Measurable (h n) :=
      measurable_fst.mul
        (((hf'_meas.norm.min measurable_const).indicator (measurableSet_disk n)).comp
          measurable_polarCoord_symm')
    refine hdom.mono' hhm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_polarCoord_target] with p hp
    rw [polarCoord_target] at hp
    by_cases hmem : polarCoord.symm p ∈ disk (n : ℝ)
    · have hp1 : p.1 < (n : ℝ) := by
        simp only [disk, mem_setOf_eq, polarCoord_symm_sq_norm] at hmem
        nlinarith [show 0 < p.1 from hp.1, Nat.cast_nonneg (α := ℝ) n]
      have hpr : p ∈ Ioo (0 : ℝ) (n : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hp1⟩, hp.2⟩
      simp only [h, g, indicator_of_mem hmem, indicator_of_mem hpr, Real.norm_eq_abs, abs_mul,
        abs_of_pos hp.1]
      have hmin_nn : 0 ≤ min |f' (polarCoord.symm p)| (n : ℝ) :=
        le_min (abs_nonneg _) (Nat.cast_nonneg _)
      rw [abs_of_nonneg hmin_nn]
      exact mul_le_mul (le_of_lt hp1) (min_le_right _ _) hmin_nn (Nat.cast_nonneg _)
    · simp only [h, g, indicator_of_notMem hmem, mul_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  rw [← ofReal_integral_eq_lintegral_ofReal hh_int hh_nn]
  apply ENNReal.ofReal_le_ofReal
  have hpol := integral_comp_polarCoord_symm (g n)
  simp only [smul_eq_mul] at hpol
  rw [hpol]
  have hg_int : Integrable (g n) volume := by
    refine hf'_int.norm.mono' ((hf'_meas.norm.min measurable_const).indicator (measurableSet_disk n)).aestronglyMeasurable ?_
    filter_upwards with y
    by_cases hy : y ∈ disk (n : ℝ)
    · simp only [g, indicator_of_mem hy, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg _))]
      exact min_le_left _ _
    · simp [g, hy, norm_nonneg]
  refine integral_mono hg_int hf'_int.norm fun y => ?_
  by_cases hy : y ∈ disk (n : ℝ)
  · simp only [g, indicator_of_mem hy]
    exact min_le_left _ _
  · simp [g, hy, norm_nonneg]

private lemma integrableOn_comp_polarCoord_symm {f : ℝ × ℝ → ℝ} (hf : Integrable f volume) :
    IntegrableOn (fun p => p.1 * f (polarCoord.symm p)) polarCoord.target volume := by
  set f' := hf.aestronglyMeasurable.mk f
  have hf'_meas : Measurable f' := (hf.aestronglyMeasurable.stronglyMeasurable_mk).measurable
  have hmeas : AEStronglyMeasurable (fun p => p.1 * f (polarCoord.symm p))
      (volume.restrict polarCoord.target) := by
    refine (measurable_fst.mul (hf'_meas.comp measurable_polarCoord_symm')).aestronglyMeasurable.congr ?_
    filter_upwards [ae_polarCoord_symm_eq hf.aestronglyMeasurable.ae_eq_mk] with p hp
    simp only [Pi.mul_apply, Function.comp_apply, hp, f']
  refine ⟨hmeas, lt_of_le_of_lt (lintegral_comp_polarCoord_symm_le' hf) hf.2⟩

/-! ### Step 1: Disk-integral representation and local integrability of `poloidalFlux` -/

private lemma poloidalFlux_eq_polar_integral (BB : E3 → E3) (xx : E3) :
    poloidalFlux BB xx =
      (2 * Real.pi)⁻¹ * ∫ rr in (0 : ℝ)..Real.sqrt (xx 0 ^ 2 + xx 1 ^ 2),
        rr * ∫ th in (-Real.pi)..Real.pi, BB !₂[rr * Real.cos th, rr * Real.sin th, xx 2] 2 := by
  set s := Real.sqrt (xx 0 ^ 2 + xx 1 ^ 2)
  by_cases hs : s = 0
  · have hsq : xx 0 ^ 2 + xx 1 ^ 2 = 0 :=
      (Real.sqrt_eq_zero (by positivity)).mp hs
    simp [poloidalFlux, hsq, hs]
  · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
    have hsq_pos : 0 < xx 0 ^ 2 + xx 1 ^ 2 := by
      by_contra hle
      have h0 : xx 0 ^ 2 + xx 1 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      exact hs (by simp [s, h0])
    have hs2 : s ^ 2 = xx 0 ^ 2 + xx 1 ^ 2 := Real.sq_sqrt (le_of_lt hsq_pos)
    obtain ⟨φ, hx0, hx1⟩ := exists_angle_of_sq_add_sq_pos hsq_pos
    have hax_eq : ∀ ta : ℝ,
        axMean (fun yy => BB yy 2) !₂[ta * xx 0, ta * xx 1, xx 2] =
          (2 * Real.pi)⁻¹ * ∫ th in (-Real.pi)..Real.pi,
            BB !₂[(ta * s) * Real.cos th, (ta * s) * Real.sin th, xx 2] 2 := by
      intro ta
      unfold axMean
      congr 1
      have hrot : ∀ tt : ℝ,
          rotZ tt !₂[ta * xx 0, ta * xx 1, xx 2] =
            !₂[(ta * s) * Real.cos (tt + φ), (ta * s) * Real.sin (tt + φ), xx 2] := by
        intro tt
        ext i
        fin_cases i
        · simp [rotZ]
          rw [show xx 0 = s * Real.cos φ from hx0, show xx 1 = s * Real.sin φ from hx1,
            Real.cos_add]
          ring
        · simp [rotZ]
          rw [show xx 0 = s * Real.cos φ from hx0, show xx 1 = s * Real.sin φ from hx1,
            Real.sin_add]
          ring
        · simp [rotZ]
      simp_rw [hrot]
      set H : ℝ → ℝ := fun th => BB !₂[(ta * s) * Real.cos th, (ta * s) * Real.sin th, xx 2] 2
      have hper : Function.Periodic H (2 * Real.pi) := by
        intro th
        simp [H, Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [intervalIntegral.integral_comp_add_right H φ]
      rw [zero_add, add_comm (2 * Real.pi) φ]
      rw [hper.intervalIntegral_add_eq φ (-Real.pi)]
      have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
      rw [hpi]
    unfold poloidalFlux
    simp_rw [hax_eq]
    rw [← hs2]
    set F : ℝ → ℝ := fun rr =>
      rr * ∫ th in (-Real.pi)..Real.pi, BB !₂[rr * Real.cos th, rr * Real.sin th, xx 2] 2
    have hinner : (fun ta : ℝ => ta * ((2 * Real.pi)⁻¹ * ∫ th in (-Real.pi)..Real.pi,
        BB !₂[(ta * s) * Real.cos th, (ta * s) * Real.sin th, xx 2] 2)) =
        fun ta : ℝ => ((2 * Real.pi)⁻¹ * s⁻¹) * F (ta * s) := by
      ext ta
      simp only [F]
      field_simp [hs]
    rw [hinner, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_right F hs]
    simp only [zero_mul, one_mul, smul_eq_mul]
    field_simp [hs]

private lemma poloidalFlux_eq_disk_integral {BB : E3 → E3} {z R : ℝ} (hR : 0 < R)
    (hint : IntegrableOn (fun y : ℝ × ℝ => BB !₂[y.1, y.2, z] 2) (disk R) volume)
    {x : ℝ × ℝ} (hx : x ∈ disk R) :
    poloidalFlux BB !₂[x.1, x.2, z] =
      (2 * Real.pi)⁻¹ * ∫ y in disk (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)), BB !₂[y.1, y.2, z] 2 := by
  set s := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_lt : s < R := by
    rw [Real.sqrt_lt' hR]
    exact hx
  have hsub : disk s ⊆ disk R := by
    intro y hy
    simp only [disk, mem_setOf_eq] at hy ⊢
    nlinarith
  have hint_s : Integrable ((disk s).indicator fun y : ℝ × ℝ => BB !₂[y.1, y.2, z] 2) volume :=
    (integrable_indicator_iff (measurableSet_disk s)).mpr (hint.mono_set hsub)
  have hpol_int := integrableOn_comp_polarCoord_symm hint_s
  have hmatch : ∀ p ∈ polarCoord.target,
      p.1 * (disk s).indicator (fun y : ℝ × ℝ => BB !₂[y.1, y.2, z] 2) (polarCoord.symm p) =
        (Ioo 0 s ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun p : ℝ × ℝ => p.1 * BB !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2, z] 2) p := by
    intro p hp
    rw [polarCoord_target] at hp
    by_cases hlt : p.1 < s
    · have hmem1 : polarCoord.symm p ∈ disk s := by
        simp only [disk, mem_setOf_eq, polarCoord_symm_sq_norm]
        nlinarith [show 0 < p.1 from hp.1]
      have hmem2 : p ∈ Ioo 0 s ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hlt⟩, hp.2⟩
      rw [indicator_of_mem hmem1, indicator_of_mem hmem2, polarCoord_symm_apply]
    · have hmem1 : polarCoord.symm p ∉ disk s := by
        simp only [disk, mem_setOf_eq, polarCoord_symm_sq_norm, not_lt]
        nlinarith [show 0 < p.1 from hp.1, not_lt.mp hlt]
      have hmem2 : p ∉ Ioo 0 s ×ˢ Ioo (-Real.pi) Real.pi := fun h => hlt h.1.2
      rw [indicator_of_notMem hmem1, indicator_of_notMem hmem2, mul_zero]
  have hrect_sub : Ioo 0 s ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact prod_mono Ioo_subset_Ioi_self subset_rfl
  have hrect_int : IntegrableOn
      (fun p : ℝ × ℝ => p.1 * BB !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2, z] 2)
      (Ioo 0 s ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    have h1 : IntegrableOn
        ((Ioo 0 s ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun p : ℝ × ℝ => p.1 * BB !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2, z] 2))
        polarCoord.target volume :=
      hpol_int.congr_fun hmatch measurableSet_polarCoord_target
    rw [IntegrableOn, integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo),
      IntegrableOn, Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo),
      inter_eq_self_of_subset_left hrect_sub] at h1
    exact h1
  rw [poloidalFlux_eq_polar_integral]
  simp only [vec3_0, vec3_1, vec3_2, mat3_0, mat3_1, mat3_2]
  congr 1
  rw [← integral_indicator (measurableSet_disk s), ← integral_comp_polarCoord_symm]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_polarCoord_target hmatch]
  rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    inter_eq_self_of_subset_right hrect_sub]
  rw [setIntegral_prod_vol _ hrect_int]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs_nn]
  refine intervalIntegral.integral_congr fun rr _ => ?_
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

private lemma integrableOn_poloidalFlux_cyl {dB : E3 → E3} (hd : LocallyIntegrable dB volume)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (poloidalFlux dB) (cyl R) volume := by
  have hd3_cyl : IntegrableOn (fun x : E3 => dB x 2) (cyl R) volume := by
    have hcomp : IntegrableOn dB (cyl R) volume :=
      (hd.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))).mono_set (cyl_subset_closedBall hR)
    exact (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).integrable_comp hcomp
  have h3 : IntegrableOn (fun p : (ℝ × ℝ) × ℝ => dB !₂[p.1.1, p.1.2, p.2] 2)
      (disk R ×ˢ Ioo (-R) R) volume :=
    integrableOn_cyl_iff.mp hd3_cyl
  rw [integrableOn_cyl_iff]
  set μD : Measure (ℝ × ℝ) := volume.restrict (disk R)
  set μZ : Measure ℝ := volume.restrict (Ioo (-R) R)
  haveI : IsFiniteMeasure μD := ⟨by rw [Measure.restrict_apply_univ]; exact volume_disk_lt_top R⟩
  haveI : IsFiniteMeasure μZ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hprod_eq : (volume : Measure ((ℝ × ℝ) × ℝ)).restrict (disk R ×ˢ Ioo (-R) R) = μD.prod μZ :=
    (Measure.prod_restrict (disk R) (Ioo (-R) R)).symm
  rw [IntegrableOn, hprod_eq] at h3 ⊢
  set h' := h3.aestronglyMeasurable.mk (fun p : (ℝ × ℝ) × ℝ => dB !₂[p.1.1, p.1.2, p.2] 2)
  have hh'_meas : Measurable h' := (h3.aestronglyMeasurable.stronglyMeasurable_mk).measurable
  have hh'_ae : (fun p : (ℝ × ℝ) × ℝ => dB !₂[p.1.1, p.1.2, p.2] 2) =ᵐ[μD.prod μZ] h' :=
    h3.aestronglyMeasurable.ae_eq_mk
  have hh'_ae_z : ∀ᵐ z ∂μZ,
      (fun y : ℝ × ℝ => dB !₂[y.1, y.2, z] 2) =ᵐ[μD] fun y : ℝ × ℝ => h' (y, z) := by
    have hsw := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hh'_ae
    exact Measure.ae_ae_of_ae_prod hsw
  have h3_ae_z : ∀ᵐ z ∂μZ, IntegrableOn (fun y : ℝ × ℝ => dB !₂[y.1, y.2, z] 2) (disk R) volume :=
    h3.prod_left_ae
  set Ψ : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    (2 * Real.pi)⁻¹ * ∫ y,
      (if y.1 ^ 2 + y.2 ^ 2 < p.1.1 ^ 2 + p.1.2 ^ 2 then h' (y, p.2) else 0) ∂μD
  have hΨ_meas : StronglyMeasurable Ψ := by
    refine stronglyMeasurable_const.mul ?_
    have hk : Measurable fun q : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
        if q.2.1 ^ 2 + q.2.2 ^ 2 < q.1.1.1 ^ 2 + q.1.1.2 ^ 2 then h' (q.2, q.1.2) else 0 := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact measurableSet_lt
          ((measurable_fst.comp measurable_snd).pow_const 2 |>.add
            ((measurable_snd.comp measurable_snd).pow_const 2))
          ((measurable_fst.comp (measurable_fst.comp measurable_fst)).pow_const 2 |>.add
            ((measurable_snd.comp (measurable_fst.comp measurable_fst)).pow_const 2))
      · exact hh'_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact hk.stronglyMeasurable.integral_prod_right'
  have hflux_eq_Ψ : (fun p : (ℝ × ℝ) × ℝ => poloidalFlux dB !₂[p.1.1, p.1.2, p.2]) =ᵐ[μD.prod μZ] Ψ := by
    have hz_all : ∀ᵐ p ∂(μD.prod μZ),
        IntegrableOn (fun y : ℝ × ℝ => dB !₂[y.1, y.2, p.2] 2) (disk R) volume ∧
        ((fun y : ℝ × ℝ => dB !₂[y.1, y.2, p.2] 2) =ᵐ[μD] fun y : ℝ × ℝ => h' (y, p.2)) :=
      Measure.quasiMeasurePreserving_snd.ae (h3_ae_z.and hh'_ae_z)
    have hx_mem : ∀ᵐ p ∂(μD.prod μZ), p.1 ∈ disk R := by
      rw [← hprod_eq]
      filter_upwards [ae_restrict_mem ((measurableSet_disk R).prod measurableSet_Ioo)] with p hp
      exact hp.1
    filter_upwards [hz_all, hx_mem] with p ⟨hint_z, heq_z⟩ hx
    rw [poloidalFlux_eq_disk_integral hR hint_z hx]
    simp only [Ψ]
    congr 1
    set s := Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2)
    have hsub : disk s ⊆ disk R := by
      intro y hy
      simp only [disk, mem_setOf_eq] at hy ⊢
      have hs2 : s ^ 2 = p.1.1 ^ 2 + p.1.2 ^ 2 := Real.sq_sqrt (by positivity)
      rw [hs2] at hy
      exact lt_trans hy hx
    have hs_eq : disk s = {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < p.1.1 ^ 2 + p.1.2 ^ 2} := by
      ext y
      simp only [disk, mem_setOf_eq, s, Real.sq_sqrt (by positivity : 0 ≤ p.1.1 ^ 2 + p.1.2 ^ 2)]
    rw [← Measure.restrict_restrict_of_subset hsub, ← integral_indicator (measurableSet_disk s)]
    refine integral_congr_ae ?_
    filter_upwards [heq_z] with y hy
    rw [hs_eq]
    by_cases hy' : y.1 ^ 2 + y.2 ^ 2 < p.1.1 ^ 2 + p.1.2 ^ 2
    · simp [hy', hy]
    · simp [hy']
  have hflux_meas : AEStronglyMeasurable
      (fun p : (ℝ × ℝ) × ℝ => poloidalFlux dB !₂[p.1.1, p.1.2, p.2]) (μD.prod μZ) :=
    hΨ_meas.aestronglyMeasurable.congr hflux_eq_Ψ.symm
  have hdom_z : Integrable (fun z : ℝ => ∫ y, ‖dB !₂[y.1, y.2, z] 2‖ ∂μD) μZ :=
    h3.norm.integral_prod_right
  have hdom : Integrable (fun p : (ℝ × ℝ) × ℝ => (2 * Real.pi)⁻¹ * ∫ y, ‖dB !₂[y.1, y.2, p.2] 2‖ ∂μD)
      (μD.prod μZ) :=
    (integrable_const ((2 * Real.pi)⁻¹)).mul_prod hdom_z
  refine hdom.mono' hflux_meas ?_
  have hz_int : ∀ᵐ p ∂(μD.prod μZ),
      IntegrableOn (fun y : ℝ × ℝ => dB !₂[y.1, y.2, p.2] 2) (disk R) volume :=
    Measure.quasiMeasurePreserving_snd.ae h3_ae_z
  have hx_mem : ∀ᵐ p ∂(μD.prod μZ), p.1 ∈ disk R := by
    rw [← hprod_eq]
    filter_upwards [ae_restrict_mem ((measurableSet_disk R).prod measurableSet_Ioo)] with p hp
    exact hp.1
  filter_upwards [hz_int, hx_mem] with p hint_z hx
  rw [poloidalFlux_eq_disk_integral hR hint_z hx, norm_mul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (by positivity))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
  refine le_trans (norm_integral_le_integral_norm _) ?_
  set s := Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2)
  have hsub : disk s ⊆ disk R := by
    intro y hy
    simp only [disk, mem_setOf_eq, s, Real.sq_sqrt (by positivity : 0 ≤ p.1.1 ^ 2 + p.1.2 ^ 2)] at hy
    exact lt_trans hy hx
  exact setIntegral_mono_set hint_z.norm (Eventually.of_forall fun _ => norm_nonneg _)
    hsub.eventuallySubset

private lemma locallyIntegrable_poloidalFlux {dB : E3 → E3} (hd : LocallyIntegrable dB volume) :
    LocallyIntegrable (poloidalFlux dB) volume := by
  intro x
  set R := ‖x‖ + 1
  have hR : 0 < R := by positivity
  have hx : x ∈ cyl R := by
    simp only [cyl, mem_setOf_eq]
    have hsq := norm_sq_e3 x
    have h2 : |x 2| ≤ ‖x‖ := by
      have : x 2 ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      nlinarith [sq_abs (x 2), abs_nonneg (x 2), norm_nonneg x]
    exact ⟨by nlinarith [sq_nonneg (x 2), norm_nonneg x], by linarith⟩
  exact ⟨cyl R, (isOpen_cyl R).mem_nhds hx, integrableOn_poloidalFlux_cyl hd hR⟩

/-! ### Step 2: Compactly supported `C¹` test potential and its curl -/

private def testF (c : ℝ × ℝ → ℝ) (M : ℝ) (x : E3) : ℝ :=
  (1 / 2 : ℝ) * ∫ u in Ioc (0 : ℝ) (M + 1), c (x 0 ^ 2 + x 1 ^ 2 + u, x 2)

private def cylDerivMap (x : E3) : E3 →L[ℝ] ℝ × ℝ :=
  (2 * x 0) • ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (EuclideanSpace.proj (0 : Fin 3))) +
  (2 * x 1) • ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (EuclideanSpace.proj (1 : Fin 3))) +
  (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (EuclideanSpace.proj (2 : Fin 3))

private lemma cylDerivMap_apply (x v : E3) :
    cylDerivMap x v = (2 * x 0 * v 0 + 2 * x 1 * v 1, v 2) := by
  simp [cylDerivMap, mul_assoc]

private lemma continuous_cylDerivMap : Continuous cylDerivMap := by
  unfold cylDerivMap
  have h0 : Continuous fun x : E3 => 2 * x 0 :=
    continuous_const.mul (EuclideanSpace.proj (0 : Fin 3)).continuous
  have h1 : Continuous fun x : E3 => 2 * x 1 :=
    continuous_const.mul (EuclideanSpace.proj (1 : Fin 3)).continuous
  exact ((h0.smul continuous_const).add (h1.smul continuous_const)).add continuous_const

private lemma hasFDerivAt_cylMap (u : ℝ) (x : E3) :
    HasFDerivAt (fun y : E3 => (y 0 ^ 2 + y 1 ^ 2 + u, y 2)) (cylDerivMap x) x := by
  have h0 : HasFDerivAt (fun y : E3 => y 0) (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp)
  have h1 : HasFDerivAt (fun y : E3 => y 1) (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp)
  have h2 : HasFDerivAt (fun y : E3 => y 2) (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp)
  have h0sq : HasFDerivAt (fun y : E3 => y 0 ^ 2)
      ((2 * x 0) • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)) x := by
    simpa [pow_one] using h0.pow 2
  have h1sq : HasFDerivAt (fun y : E3 => y 1 ^ 2)
      ((2 * x 1) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)) x := by
    simpa [pow_one] using h1.pow 2
  have hsum : HasFDerivAt (fun y : E3 => y 0 ^ 2 + y 1 ^ 2 + u)
      ((2 * x 0) • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) +
        (2 * x 1) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)) x :=
    (h0sq.fun_add h1sq).add_const u
  have hprod := hsum.prodMk h2
  convert hprod using 1
  apply ContinuousLinearMap.ext
  intro v
  refine Prod.ext ?_ ?_
  · simp [cylDerivMap_apply, mul_assoc]
  · simp [cylDerivMap_apply]

private lemma testF_eq_Ioi {c : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hsupp : ∀ p : ℝ × ℝ, M ≤ ‖p‖ → c p = 0) {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    ∫ u in Ioc (0 : ℝ) (M + 1), c (a + u, z) = ∫ b in Ioi a, c (b, z) := by
  rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ M + 1)]
  rw [intervalIntegral.integral_comp_add_left (fun b => c (b, z)) a]
  rw [add_zero, intervalIntegral.integral_of_le (by linarith : a ≤ a + (M + 1))]
  refine setIntegral_eq_of_subset_of_diff_eq_zero measurableSet_Ioc measurableSet_Ioi
    Ioc_subset_Ioi_self fun b hb => ?_
  have hb_gt : a + (M + 1) < b := by
    by_contra hle
    exact hb.2 ⟨hb.1, not_lt.mp hle⟩
  apply hsupp
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : M ≤ |b| := by
    rw [abs_of_pos (by linarith)]
    linarith
  exact le_trans h1 (le_max_left _ _)

private lemma hasCompactSupport_testF {c : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hsupp : ∀ p : ℝ × ℝ, M ≤ ‖p‖ → c p = 0) :
    HasCompactSupport (testF c M) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (M + 1)) ?_
  intro x hx
  by_contra hmem
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem
  have hsq : (M + 1) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [← norm_sq_e3]
    nlinarith [norm_nonneg x]
  have hzero : ∀ u ∈ Ioc (0 : ℝ) (M + 1), c (x 0 ^ 2 + x 1 ^ 2 + u, x 2) = 0 := by
    intro u hu
    apply hsupp
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases h1 : M ≤ x 0 ^ 2 + x 1 ^ 2
    · have hle : M ≤ |x 0 ^ 2 + x 1 ^ 2 + u| := by
        rw [abs_of_pos (by linarith [hu.1, sq_nonneg (x 0), sq_nonneg (x 1)])]
        linarith [hu.1]
      exact le_trans hle (le_max_left _ _)
    · push_neg at h1
      have h2 : M ≤ |x 2| := by
        have hx2 : M ^ 2 < x 2 ^ 2 := by nlinarith
        nlinarith [sq_abs (x 2), abs_nonneg (x 2)]
      exact le_trans h2 (le_max_right _ _)
  have hval : testF c M x = 0 := by
    unfold testF
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero, mul_zero]
  exact hx hval

private def testQ (c : ℝ × ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ u in Ioc (0 : ℝ) (M + 1), c (p.1 + u, p.2)

private def testQDeriv (c : ℝ × ℝ → ℝ) (M : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (∫ u in Ioc (0 : ℝ) (M + 1), fderiv ℝ c (p.1 + u, p.2) (1, 0)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
  (∫ u in Ioc (0 : ℝ) (M + 1), fderiv ℝ c (p.1 + u, p.2) (0, 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma hasFDerivAt_testQ {c : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 < M) (hc : ContDiff ℝ 1 c)
    (p₀ : ℝ × ℝ) :
    HasFDerivAt (testQ c M) (testQDeriv c M p₀) p₀ := by
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (M + 1))
  haveI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hfc_cont : Continuous (fderiv ℝ c) := hc.continuous_fderiv one_ne_zero
  have hint_c : ∀ p : ℝ × ℝ, Integrable (fun u : ℝ => c (p.1 + u, p.2)) μ := fun p =>
    (hc.continuous.comp ((continuous_const.add continuous_id).prodMk continuous_const)).integrableOn_Ioc
  have hint_df : ∀ v : ℝ × ℝ, Integrable (fun u : ℝ => fderiv ℝ c (p₀.1 + u, p₀.2) v) μ := fun v =>
    ((hfc_cont.comp ((continuous_const.add continuous_id).prodMk continuous_const)).clm_apply
      continuous_const).integrableOn_Ioc
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set R := ‖p₀‖ + M + 3
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℝ × ℝ) R).uniformContinuousOn_of_continuous hfc_cont.continuousOn)
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (M + 1)) (by positivity)
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hh_δ : ‖h‖ < δ := lt_of_lt_of_le hh (min_le_left _ _)
  have hh_1 : ‖h‖ < 1 := lt_of_lt_of_le hh (min_le_right _ _)
  have hL_eq : testQDeriv c M p₀ h = ∫ u in Ioc (0 : ℝ) (M + 1), fderiv ℝ c (p₀.1 + u, p₀.2) h := by
    have hv : ∀ u : ℝ, fderiv ℝ c (p₀.1 + u, p₀.2) h =
        h.1 * fderiv ℝ c (p₀.1 + u, p₀.2) (1, 0) + h.2 * fderiv ℝ c (p₀.1 + u, p₀.2) (0, 1) := by
      intro u
      have hh_eq : h = h.1 • ((1 : ℝ), (0 : ℝ)) + h.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hh_eq]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp_rw [hv]
    rw [integral_add ((hint_df (1, 0)).const_mul h.1) ((hint_df (0, 1)).const_mul h.2),
      integral_const_mul, integral_const_mul]
    simp [testQDeriv, mul_comm, μ]
  have hdiff_eq : testQ c M (p₀ + h) - testQ c M p₀ - testQDeriv c M p₀ h =
      ∫ u in Ioc (0 : ℝ) (M + 1), (c (p₀.1 + h.1 + u, p₀.2 + h.2) - c (p₀.1 + u, p₀.2) -
        fderiv ℝ c (p₀.1 + u, p₀.2) h) := by
    unfold testQ
    rw [hL_eq, ← integral_sub (hint_c (p₀ + h)) (hint_c p₀)]
    exact (integral_sub ((hint_c (p₀ + h)).sub (hint_c p₀)) (hint_df h)).symm
  rw [hdiff_eq]
  have hpt : ∀ u ∈ Ioc (0 : ℝ) (M + 1),
      ‖c (p₀.1 + h.1 + u, p₀.2 + h.2) - c (p₀.1 + u, p₀.2) - fderiv ℝ c (p₀.1 + u, p₀.2) h‖ ≤
        (ε / (M + 1)) * ‖h‖ := by
    intro u hu
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => c (p₀.1 + s * h.1 + u, p₀.2 + s * h.2))
          (fderiv ℝ c (p₀.1 + t * h.1 + u, p₀.2 + t * h.2) h) t := by
      intro t _
      have hline : HasDerivAt (fun s : ℝ => (p₀.1 + s * h.1 + u, p₀.2 + s * h.2)) h t := by
        have h1 : HasDerivAt (fun s : ℝ => p₀.1 + s * h.1 + u) h.1 t := by
          simpa using (((hasDerivAt_id t).mul_const h.1).const_add p₀.1).add_const u
        have h2 : HasDerivAt (fun s : ℝ => p₀.2 + s * h.2) h.2 t := by
          simpa using ((hasDerivAt_id t).mul_const h.2).const_add p₀.2
        exact h1.prodMk h2
      have hres := (hc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hline
      exact hres
    have hcont_t : Continuous fun t : ℝ => fderiv ℝ c (p₀.1 + t * h.1 + u, p₀.2 + t * h.2) h := by
      have hline_c : Continuous fun t : ℝ => (p₀.1 + t * h.1 + u, p₀.2 + t * h.2) :=
        ((continuous_const.add (continuous_id.mul continuous_const)).add continuous_const).prodMk
          (continuous_const.add (continuous_id.mul continuous_const))
      exact (hfc_cont.comp hline_c).clm_apply continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_t.intervalIntegrable 0 1)
    simp only [one_mul, zero_mul, add_zero] at hftc
    have hconst : fderiv ℝ c (p₀.1 + u, p₀.2) h =
        ∫ _t in (0 : ℝ)..1, fderiv ℝ c (p₀.1 + u, p₀.2) h := by simp
    have hsub_int : c (p₀.1 + h.1 + u, p₀.2 + h.2) - c (p₀.1 + u, p₀.2) -
        fderiv ℝ c (p₀.1 + u, p₀.2) h =
        ∫ t in (0 : ℝ)..1, (fderiv ℝ c (p₀.1 + t * h.1 + u, p₀.2 + t * h.2) -
          fderiv ℝ c (p₀.1 + u, p₀.2)) h := by
      rw [← hftc, hconst, ← intervalIntegral.integral_sub (hcont_t.intervalIntegrable 0 1)
        intervalIntegrable_const]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp
    rw [hsub_int]
    have hbd_t : ∀ t ∈ uIoc (0 : ℝ) 1,
        ‖(fderiv ℝ c (p₀.1 + t * h.1 + u, p₀.2 + t * h.2) -
          fderiv ℝ c (p₀.1 + u, p₀.2)) h‖ ≤ (ε / (M + 1)) * ‖h‖ := by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have ht0 : 0 ≤ t := le_of_lt ht.1
      have ht1 : t ≤ 1 := ht.2
      have hp0_1 : |p₀.1| ≤ ‖p₀‖ := by
        simpa [Prod.norm_def, Real.norm_eq_abs] using le_max_left |p₀.1| |p₀.2|
      have hp0_2 : |p₀.2| ≤ ‖p₀‖ := by
        simpa [Prod.norm_def, Real.norm_eq_abs] using le_max_right |p₀.1| |p₀.2|
      have hh1_le : |h.1| ≤ ‖h‖ := by
        simpa [Prod.norm_def, Real.norm_eq_abs] using le_max_left |h.1| |h.2|
      have hh2_le : |h.2| ≤ ‖h‖ := by
        simpa [Prod.norm_def, Real.norm_eq_abs] using le_max_right |h.1| |h.2|
      have ht_h1 : t * |h.1| ≤ 1 := by nlinarith [abs_nonneg h.1]
      have ht_h2 : t * |h.2| ≤ 1 := by nlinarith [abs_nonneg h.2]
      have hmem1 : (p₀.1 + t * h.1 + u, p₀.2 + t * h.2) ∈ Metric.closedBall (0 : ℝ × ℝ) R := by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        refine max_le ?_ ?_
        · calc |p₀.1 + t * h.1 + u|
              ≤ |p₀.1 + t * h.1| + |u| := abs_add_le _ _
            _ ≤ |p₀.1| + |t * h.1| + |u| := by linarith [abs_add_le p₀.1 (t * h.1)]
            _ = |p₀.1| + t * |h.1| + u := by rw [abs_mul, abs_of_nonneg ht0, abs_of_pos hu.1]
            _ ≤ ‖p₀‖ + 1 + (M + 1) := by linarith [hu.2]
            _ ≤ R := by simp only [R]; linarith
        · calc |p₀.2 + t * h.2|
              ≤ |p₀.2| + |t * h.2| := abs_add_le _ _
            _ = |p₀.2| + t * |h.2| := by rw [abs_mul, abs_of_nonneg ht0]
            _ ≤ ‖p₀‖ + 1 := by linarith
            _ ≤ R := by simp only [R]; linarith
      have hmem0 : (p₀.1 + u, p₀.2) ∈ Metric.closedBall (0 : ℝ × ℝ) R := by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        refine max_le ?_ ?_
        · calc |p₀.1 + u|
              ≤ |p₀.1| + |u| := abs_add_le _ _
            _ = |p₀.1| + u := by rw [abs_of_pos hu.1]
            _ ≤ ‖p₀‖ + (M + 1) := by linarith [hu.2]
            _ ≤ R := by simp only [R]; linarith
        · simp only [R]; linarith
      have hdist : dist (p₀.1 + t * h.1 + u, p₀.2 + t * h.2) (p₀.1 + u, p₀.2) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have hd1 : |p₀.1 + t * h.1 + u - (p₀.1 + u)| = t * |h.1| := by
          rw [show p₀.1 + t * h.1 + u - (p₀.1 + u) = t * h.1 by ring, abs_mul, abs_of_nonneg ht0]
        have hd2 : |p₀.2 + t * h.2 - p₀.2| = t * |h.2| := by
          rw [show p₀.2 + t * h.2 - p₀.2 = t * h.2 by ring, abs_mul, abs_of_nonneg ht0]
        rw [hd1, hd2]
        refine max_lt ?_ ?_
        · nlinarith [abs_nonneg h.1]
        · nlinarith [abs_nonneg h.2]
      have hdf_dist : ‖fderiv ℝ c (p₀.1 + t * h.1 + u, p₀.2 + t * h.2) -
          fderiv ℝ c (p₀.1 + u, p₀.2)‖ ≤ ε / (M + 1) := by
        rw [← dist_eq_norm]
        exact le_of_lt (hδ _ hmem1 _ hmem0 hdist)
      exact le_trans ((fderiv ℝ c (p₀.1 + t * h.1 + u, p₀.2 + t * h.2) -
        fderiv ℝ c (p₀.1 + u, p₀.2)).le_opNorm h)
        (mul_le_mul_of_nonneg_right hdf_dist (norm_nonneg h))
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd_t
    simpa using hle
  refine le_trans (norm_integral_le_integral_norm _) ?_
  have hle_int : ∫ u in Ioc (0 : ℝ) (M + 1),
      ‖c (p₀.1 + h.1 + u, p₀.2 + h.2) - c (p₀.1 + u, p₀.2) - fderiv ℝ c (p₀.1 + u, p₀.2) h‖ ≤
      ∫ _u in Ioc (0 : ℝ) (M + 1), (ε / (M + 1)) * ‖h‖ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hpt u hu
  refine le_trans hle_int ?_
  rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ M + 1),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hM1 : M + 1 ≠ 0 := by linarith
  rw [← mul_assoc, mul_div_cancel₀ _ hM1]

private lemma continuous_testQDeriv {c : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 < M) (hc : ContDiff ℝ 1 c) :
    Continuous (testQDeriv c M) := by
  have hfc_cont : Continuous (fderiv ℝ c) := hc.continuous_fderiv one_ne_zero
  have hcomp : ∀ v : ℝ × ℝ,
      Continuous fun p : ℝ × ℝ => ∫ u in Ioc (0 : ℝ) (M + 1), fderiv ℝ c (p.1 + u, p.2) v := by
    intro v
    rw [continuous_iff_continuousAt]
    intro p₀
    set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (M + 1))
    haveI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hjoint : Continuous fun q : (ℝ × ℝ) × ℝ => fderiv ℝ c (q.1.1 + q.2, q.1.2) v :=
      (hfc_cont.comp (((continuous_fst.comp continuous_fst).add continuous_snd).prodMk
        (continuous_snd.comp continuous_fst))).clm_apply continuous_const
    obtain ⟨C, hC⟩ := ((isCompact_closedBall p₀ 1).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := M + 1))).exists_bound_of_continuousOn hjoint.continuousOn
    exact continuousAt_of_dominated
      (Eventually.of_forall fun p =>
        (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ zero_lt_one) fun p hp => by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact hC (p, u) ⟨Metric.ball_subset_closedBall hp, Ioc_subset_Icc_self hu⟩)
      (integrable_const C)
      (Eventually.of_forall fun u =>
        (hjoint.comp (continuous_id.prodMk continuous_const)).continuousAt)
  exact ((hcomp (1, 0)).smul continuous_const).add ((hcomp (0, 1)).smul continuous_const)

private lemma contDiff_testQ {c : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 < M) (hc : ContDiff ℝ 1 c) :
    ContDiff ℝ 1 (testQ c M) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p => (hasFDerivAt_testQ hM hc p).differentiableAt, ?_⟩
  have heq : fderiv ℝ (testQ c M) = testQDeriv c M :=
    funext fun p => (hasFDerivAt_testQ hM hc p).fderiv
  rw [heq]
  exact continuous_testQDeriv hM hc

private lemma hasFDerivAt_testF {c : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 < M) (hc : ContDiff ℝ 1 c)
    (x : E3) :
    HasFDerivAt (testF c M)
      ((1 / 2 : ℝ) • ((testQDeriv c M (x 0 ^ 2 + x 1 ^ 2, x 2)).comp (cylDerivMap x))) x := by
  have hmap : HasFDerivAt (fun y : E3 => (y 0 ^ 2 + y 1 ^ 2, y 2)) (cylDerivMap x) x := by
    simpa only [add_zero] using hasFDerivAt_cylMap 0 x
  have hcomp := (hasFDerivAt_testQ hM hc (x 0 ^ 2 + x 1 ^ 2, x 2)).comp x hmap
  exact hcomp.const_mul (1 / 2 : ℝ)

private lemma contDiff_testF {c : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 < M) (hc : ContDiff ℝ 1 c) :
    ContDiff ℝ 1 (testF c M) := by
  have hmap : ContDiff ℝ 1 (fun x : E3 => (x 0 ^ 2 + x 1 ^ 2, x 2)) := by
    have h0 : ContDiff ℝ 1 (fun x : E3 => x 0) := by
      have : (fun x : E3 => x 0) = ⇑(EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) := by
        ext x; simp
      rw [this]
      exact ContinuousLinearMap.contDiff _
    have h1 : ContDiff ℝ 1 (fun x : E3 => x 1) := by
      have : (fun x : E3 => x 1) = ⇑(EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) := by
        ext x; simp
      rw [this]
      exact ContinuousLinearMap.contDiff _
    have h2 : ContDiff ℝ 1 (fun x : E3 => x 2) := by
      have : (fun x : E3 => x 2) = ⇑(EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) := by
        ext x; simp
      rw [this]
      exact ContinuousLinearMap.contDiff _
    exact ((h0.pow 2).add (h1.pow 2)).prodMk h2
  have heq : testF c M = fun x : E3 => (1 / 2 : ℝ) * testQ c M (x 0 ^ 2 + x 1 ^ 2, x 2) := rfl
  rw [heq]
  exact contDiff_const.mul ((contDiff_testQ hM hc).comp hmap)

private lemma fderiv_testF_basis01 {c : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 < M) (hc : ContDiff ℝ 1 c)
    (hsupp : ∀ p : ℝ × ℝ, M ≤ ‖p‖ → c p = 0) (x : E3) :
    fderiv ℝ (testF c M) x (basisVec 0) = -x 0 * c (x 0 ^ 2 + x 1 ^ 2, x 2) ∧
    fderiv ℝ (testF c M) x (basisVec 1) = -x 1 * c (x 0 ^ 2 + x 1 ^ 2, x 2) := by
  have hfd := hasFDerivAt_testF hM hc x
  have hftc : ∫ u in Ioc (0 : ℝ) (M + 1),
      fderiv ℝ c (x 0 ^ 2 + x 1 ^ 2 + u, x 2) (1, 0) = -c (x 0 ^ 2 + x 1 ^ 2, x 2) := by
    rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ M + 1)]
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) (M + 1),
        HasDerivAt (fun t : ℝ => c (x 0 ^ 2 + x 1 ^ 2 + t, x 2))
          (fderiv ℝ c (x 0 ^ 2 + x 1 ^ 2 + u, x 2) (1, 0)) u := by
      intro u _
      have harg : HasDerivAt (fun t : ℝ => (x 0 ^ 2 + x 1 ^ 2 + t, x 2)) ((1 : ℝ), (0 : ℝ)) u :=
        ((hasDerivAt_id u).const_add (x 0 ^ 2 + x 1 ^ 2)).prodMk (hasDerivAt_const u (x 2))
      exact (hc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt u harg
    have hcont : Continuous fun u : ℝ => fderiv ℝ c (x 0 ^ 2 + x 1 ^ 2 + u, x 2) (1, 0) :=
      ((hc.continuous_fderiv one_ne_zero).comp
        ((continuous_const.add continuous_id).prodMk continuous_const)).clm_apply continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hend : c (x 0 ^ 2 + x 1 ^ 2 + (M + 1), x 2) = 0 := by
      apply hsupp
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : M ≤ |x 0 ^ 2 + x 1 ^ 2 + (M + 1)| := by
        rw [abs_of_pos (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact le_trans h1 (le_max_left _ _)
    rw [hend, add_zero, zero_sub]
  constructor
  · rw [hfd.fderiv]
    simp [testQDeriv, cylDerivMap_apply, basisVec_apply, hftc]
    ring
  · rw [hfd.fderiv]
    simp [testQDeriv, cylDerivMap_apply, basisVec_apply, hftc]
    ring

private lemma curl_testF_smul_basisVec {c : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 < M) (hc : ContDiff ℝ 1 c)
    (hsupp : ∀ p : ℝ × ℝ, M ≤ ‖p‖ → c p = 0) (x : E3) :
    curl (fun y => testF c M y • basisVec 2) x = c (x 0 ^ 2 + x 1 ^ 2, x 2) • azimuthal x := by
  have hfd : HasFDerivAt (fun y => testF c M y • basisVec 2)
      ((fderiv ℝ (testF c M) x).smulRight (basisVec 2)) x :=
    ((hasFDerivAt_testF hM hc x).differentiableAt.hasFDerivAt).smul_const (basisVec 2)
  have ⟨h0, h1⟩ := fderiv_testF_basis01 hM hc hsupp x
  ext i
  rw [curl, azimuthal_eq, hfd.fderiv]
  fin_cases i
  · simp [basisVec_apply, h1]
    ring
  · simp [basisVec_apply, h0]
    ring
  · simp [basisVec_apply]

private lemma faraday_testF {dB EE : E3 → E3}
    (hF : ∀ Ph : E3 → E3, ContDiff ℝ 1 Ph → HasCompactSupport Ph →
      ∫ xx, ⟪dB xx, Ph xx⟫ = -∫ xx, ⟪EE xx, curl Ph xx⟫)
    {c : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 < M) (hc : ContDiff ℝ 1 c)
    (hsupp : ∀ p : ℝ × ℝ, M ≤ ‖p‖ → c p = 0) :
    ∫ xx, testF c M xx * dB xx 2 =
      -∫ xx, c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * ⟪EE xx, azimuthal xx⟫ := by
  set Ph : E3 → E3 := fun xx => testF c M xx • basisVec 2
  have hPh_cd : ContDiff ℝ 1 Ph := (contDiff_testF hM hc).smul contDiff_const
  have hPh_supp : HasCompactSupport Ph :=
    HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_testF hM hsupp).isCompact
      fun xx hxx => subset_tsupport _ (fun h0 => hxx (by simp [Ph, h0]))
  have h := hF Ph hPh_cd hPh_supp
  have hlhs : (fun xx => ⟪dB xx, Ph xx⟫) = fun xx => testF c M xx * dB xx 2 := by
    ext xx
    simp [Ph, inner_smul_right, inner_basisVec]
  have hrhs : (fun xx => ⟪EE xx, curl Ph xx⟫) =
      fun xx => c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * ⟪EE xx, azimuthal xx⟫ := by
    ext xx
    rw [curl_testF_smul_basisVec hM hc hsupp xx, inner_smul_right]
  rw [hlhs, hrhs] at h
  exact h

/-! ### Step 3: Fubini identity relating `poloidalFlux` and `testF` -/

private lemma disk_integral_radial_eq_testF {c : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hc : Continuous c) (hsupp : ∀ p : ℝ × ℝ, M ≤ ‖p‖ → c p = 0)
    {y : ℝ × ℝ} (hy : y ∈ disk (M + 1)) (z : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ x in disk (M + 1),
        (if y.1 ^ 2 + y.2 ^ 2 < x.1 ^ 2 + x.2 ^ 2 then c (x.1 ^ 2 + x.2 ^ 2, z) else 0) =
      testF c M !₂[y.1, y.2, z] := by
  set R := M + 1
  set a := y.1 ^ 2 + y.2 ^ 2
  have ha_nn : 0 ≤ a := by positivity
  have hR_pos : 0 < R := by linarith
  have ha_lt : a < R ^ 2 := hy
  have hsqa_le : Real.sqrt a ≤ R := le_of_lt ((Real.sqrt_lt' hR_pos).mpr ha_lt)
  set F : ℝ × ℝ → ℝ :=
    (disk R).indicator fun x => if a < x.1 ^ 2 + x.2 ^ 2 then c (x.1 ^ 2 + x.2 ^ 2, z) else 0
  have hmatch : ∀ p ∈ polarCoord.target,
      p.1 * F (polarCoord.symm p) =
        (Ioo (Real.sqrt a) R ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun p : ℝ × ℝ => p.1 * c (p.1 ^ 2, z)) p := by
    intro p hp
    rw [polarCoord_target] at hp
    by_cases hmem : p ∈ Ioo (Real.sqrt a) R ×ˢ Ioo (-Real.pi) Real.pi
    · have h1 : polarCoord.symm p ∈ disk R := by
        simp only [disk, mem_setOf_eq, polarCoord_symm_sq_norm]
        nlinarith [show 0 < p.1 from hp.1, hmem.1.2]
      have h2 : a < (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 := by
        rw [polarCoord_symm_sq_norm, ← Real.sq_sqrt ha_nn]
        nlinarith [Real.sqrt_nonneg a, hmem.1.1]
      dsimp only [F]
      rw [indicator_of_mem h1, indicator_of_mem hmem, if_pos h2, polarCoord_symm_sq_norm]
    · have hnot : ¬ (polarCoord.symm p ∈ disk R ∧ a < (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) := by
        rintro ⟨h1, h2⟩
        simp only [disk, mem_setOf_eq, polarCoord_symm_sq_norm] at h1
        rw [polarCoord_symm_sq_norm] at h2
        have hltR : p.1 < R := by nlinarith [show 0 < p.1 from hp.1]
        have hgta : Real.sqrt a < p.1 := (Real.sqrt_lt' hp.1).mpr h2
        exact hmem ⟨⟨hgta, hltR⟩, hp.2⟩
      by_cases h1 : polarCoord.symm p ∈ disk R
      · have h2 : ¬ (a < (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) :=
          fun h2 => hnot ⟨h1, h2⟩
        dsimp only [F]
        rw [indicator_of_mem h1, indicator_of_notMem hmem, if_neg h2, mul_zero]
      · dsimp only [F]
        rw [indicator_of_notMem h1, indicator_of_notMem hmem, mul_zero]
  have hrect_sub : Ioo (Real.sqrt a) R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [polarCoord_target]
    refine prod_mono ?_ subset_rfl
    intro r hr
    exact lt_of_le_of_lt (Real.sqrt_nonneg a) hr.1
  have hrect_int : IntegrableOn (fun p : ℝ × ℝ => p.1 * c (p.1 ^ 2, z))
      (Ioo (Real.sqrt a) R ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    have hcont : Continuous fun p : ℝ × ℝ => p.1 * c (p.1 ^ 2, z) :=
      continuous_fst.mul (hc.comp ((continuous_fst.pow 2).prodMk continuous_const))
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [← integral_indicator (measurableSet_disk R)]
  change (2 * Real.pi)⁻¹ * ∫ x, F x = _
  rw [← integral_comp_polarCoord_symm F]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_polarCoord_target hmatch]
  rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    inter_eq_self_of_subset_right hrect_sub]
  rw [setIntegral_prod_vol _ hrect_int]
  have hth : ∀ r : ℝ, ∫ _th in Ioo (-Real.pi) Real.pi, r * c (r ^ 2, z) =
      (2 * Real.pi) * (r * c (r ^ 2, z)) := by
    intro r
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp_rw [hth]
  rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsqa_le]
  have hsubst := intervalIntegral.integral_comp_mul_deriv
    (a := Real.sqrt a) (b := R)
    (f := fun r : ℝ => r ^ 2) (f' := fun r : ℝ => 2 * r)
    (g := fun b : ℝ => (1 / 2 : ℝ) * c (b, z))
    (fun r _ => by simpa [pow_one] using hasDerivAt_pow 2 r)
    ((continuous_const.mul continuous_id).continuousOn)
    (continuous_const.mul (hc.comp (continuous_id.prodMk continuous_const)))
  have hlhs_eq : (fun r : ℝ => r * c (r ^ 2, z)) = fun r : ℝ => (1 / 2 : ℝ) * c (r ^ 2, z) * (2 * r) := by
    ext r; ring
  rw [hlhs_eq]
  refine hsubst.trans ?_
  rw [Real.sq_sqrt ha_nn, intervalIntegral.integral_const_mul]
  unfold testF
  simp only [vec3_0, vec3_1, vec3_2, mat3_0, mat3_1, mat3_2]
  congr 1
  rw [intervalIntegral.integral_of_le (le_of_lt ha_lt)]
  rw [testF_eq_Ioi hM hsupp ha_nn z]
  refine setIntegral_eq_of_subset_of_diff_eq_zero measurableSet_Ioc measurableSet_Ioi
    Ioc_subset_Ioi_self fun b hb => ?_
  have hb_gt : R ^ 2 < b := by
    by_contra hle
    exact hb.2 ⟨hb.1, not_lt.mp hle⟩
  apply hsupp
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hM_lt : M < R ^ 2 := by
    simp only [R]
    nlinarith
  have h1 : M ≤ |b| := by
    rw [abs_of_pos (by linarith)]
    linarith
  exact le_trans h1 (le_max_left _ _)

private lemma integral_mul_poloidalFlux_eq_integral_testF {dB : E3 → E3}
    (hd : LocallyIntegrable dB volume) {c : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hc : Continuous c) (hsupp : ∀ p : ℝ × ℝ, M ≤ ‖p‖ → c p = 0) :
    ∫ xx, c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * poloidalFlux dB xx =
      ∫ xx, testF c M xx * dB xx 2 := by
  set R := M + 1
  have hR : 0 < R := by linarith
  have hMR2 : M < R ^ 2 := by simp only [R]; nlinarith
  have hc_zero_out : ∀ xx : E3, xx ∉ cyl R → c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) = 0 := by
    intro xx hxx
    apply hsupp
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [cyl, mem_setOf_eq, not_and_or, not_lt] at hxx
    rcases hxx with h1 | h2
    · have : M ≤ |xx 0 ^ 2 + xx 1 ^ 2| := by
        rw [abs_of_nonneg (by positivity)]
        linarith
      exact le_trans this (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  have htest_zero_out : ∀ xx : E3, xx ∉ cyl R → testF c M xx = 0 := by
    intro xx hxx
    unfold testF
    have h0 : ∀ u ∈ Ioc (0 : ℝ) (M + 1), c (xx 0 ^ 2 + xx 1 ^ 2 + u, xx 2) = 0 := by
      intro u hu
      apply hsupp
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [cyl, mem_setOf_eq, not_and_or, not_lt] at hxx
      rcases hxx with h1 | h2
      · have : M ≤ |xx 0 ^ 2 + xx 1 ^ 2 + u| := by
          rw [abs_of_pos (by linarith [hu.1, sq_nonneg (xx 0), sq_nonneg (xx 1)])]
          linarith [hu.1]
        exact le_trans this (le_max_left _ _)
      · exact le_trans (by linarith) (le_max_right _ _)
    rw [setIntegral_eq_zero_of_forall_eq_zero h0, mul_zero]
  have hlhs_cyl : ∫ xx, c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * poloidalFlux dB xx =
      ∫ xx in cyl R, c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * poloidalFlux dB xx := by
    rw [← setIntegral_univ]
    symm
    exact setIntegral_eq_of_subset_of_diff_eq_zero (measurableSet_cyl R) MeasurableSet.univ
      (subset_univ _) fun xx hxx => by rw [hc_zero_out xx hxx.2, zero_mul]
  have hrhs_cyl : ∫ xx, testF c M xx * dB xx 2 = ∫ xx in cyl R, testF c M xx * dB xx 2 := by
    rw [← setIntegral_univ]
    symm
    exact setIntegral_eq_of_subset_of_diff_eq_zero (measurableSet_cyl R) MeasurableSet.univ
      (subset_univ _) fun xx hxx => by rw [htest_zero_out xx hxx.2, zero_mul]
  rw [hlhs_cyl, hrhs_cyl, setIntegral_cyl_eq, setIntegral_cyl_eq]
  have hflux_int : IntegrableOn (fun p : (ℝ × ℝ) × ℝ => poloidalFlux dB !₂[p.1.1, p.1.2, p.2])
      (disk R ×ˢ Ioo (-R) R) volume :=
    integrableOn_cyl_iff.mp (integrableOn_poloidalFlux_cyl hd hR)
  have hd3_int : IntegrableOn (fun p : (ℝ × ℝ) × ℝ => dB !₂[p.1.1, p.1.2, p.2] 2)
      (disk R ×ˢ Ioo (-R) R) volume := by
    have hcomp : IntegrableOn dB (cyl R) volume :=
      (hd.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))).mono_set (cyl_subset_closedBall hR)
    exact integrableOn_cyl_iff.mp ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).integrable_comp hcomp)
  obtain ⟨Kc, hKc⟩ := (isCompact_closedBall (0 : ℝ × ℝ) M).exists_bound_of_continuousOn hc.continuousOn
  have hc_bdd : ∀ p : ℝ × ℝ, ‖c p‖ ≤ max Kc 0 := by
    intro p
    by_cases hp : ‖p‖ ≤ M
    · exact le_trans (hKc p (by simpa [Metric.mem_closedBall, dist_zero_right] using hp)) (le_max_left _ _)
    · rw [hsupp p (le_of_not_ge hp), norm_zero]
      exact le_max_right _ _
  have htest_bdd : ∀ p : (ℝ × ℝ) × ℝ, ‖testF c M !₂[p.1.1, p.1.2, p.2]‖ ≤
      (1 / 2 : ℝ) * ((M + 1) * max Kc 0) := by
    intro p
    unfold testF
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine le_trans (norm_integral_le_integral_norm _) ?_
    haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (M + 1))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hle : ∫ u in Ioc (0 : ℝ) (M + 1), ‖c (!₂[p.1.1, p.1.2, p.2] 0 ^ 2 + !₂[p.1.1, p.1.2, p.2] 1 ^ 2 + u, !₂[p.1.1, p.1.2, p.2] 2)‖ ≤
        ∫ _u in Ioc (0 : ℝ) (M + 1), max Kc 0 := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const (max Kc 0))
        (Eventually.of_forall fun u => hc_bdd _)
    refine le_trans hle ?_
    rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ M + 1),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hcont_c : Continuous fun p : (ℝ × ℝ) × ℝ => c (p.1.1 ^ 2 + p.1.2 ^ 2, p.2) :=
    hc.comp (((continuous_fst.comp continuous_fst).pow 2 |>.add
      ((continuous_snd.comp continuous_fst).pow 2)).prodMk continuous_snd)
  have hcont_test : Continuous fun p : (ℝ × ℝ) × ℝ => testF c M !₂[p.1.1, p.1.2, p.2] := by
    have htf0 : Continuous fun x : E3 =>
        ∫ u in Ioc (0 : ℝ) (M + 1), c (x 0 ^ 2 + x 1 ^ 2 + u, x 2) := by
      rw [continuous_iff_continuousAt]
      intro x₀
      haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (M + 1))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      have harg : Continuous fun q : E3 × ℝ => (q.1 0 ^ 2 + q.1 1 ^ 2 + q.2, q.1 2) := by
        have h0 : Continuous fun q : E3 × ℝ => q.1 0 :=
          (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst
        have h1 : Continuous fun q : E3 × ℝ => q.1 1 :=
          (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst
        have h2 : Continuous fun q : E3 × ℝ => q.1 2 :=
          (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_fst
        exact (((h0.pow 2).add (h1.pow 2)).add continuous_snd).prodMk h2
      exact continuousAt_of_dominated
        (Eventually.of_forall fun x =>
          (hc.comp (harg.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
        (Eventually.of_forall fun x => Eventually.of_forall fun u => hc_bdd _)
        (integrable_const (max Kc 0))
        (Eventually.of_forall fun u =>
          (hc.comp (harg.comp (continuous_id.prodMk continuous_const))).continuousAt)
    have htf : Continuous (testF c M) := continuous_const.mul htf0
    have hvec : Continuous fun p : (ℝ × ℝ) × ℝ => (!₂[p.1.1, p.1.2, p.2] : E3) := by
      have : (fun p : (ℝ × ℝ) × ℝ => (!₂[p.1.1, p.1.2, p.2] : E3)) =
          fun p => p.1.1 • basisVec 0 + p.1.2 • basisVec 1 + p.2 • basisVec 2 := by
        ext p i; rw [vec_eq_sum_basis]
      rw [this]
      exact (((continuous_fst.comp continuous_fst).smul continuous_const).add
        ((continuous_snd.comp continuous_fst).smul continuous_const)).add
        (continuous_snd.smul continuous_const)
    exact htf.comp hvec
  have hlhs_int : IntegrableOn
      (fun p : (ℝ × ℝ) × ℝ => c (!₂[p.1.1, p.1.2, p.2] 0 ^ 2 + !₂[p.1.1, p.1.2, p.2] 1 ^ 2, !₂[p.1.1, p.1.2, p.2] 2) *
        poloidalFlux dB !₂[p.1.1, p.1.2, p.2])
      (disk R ×ˢ Ioo (-R) R) volume := by
    have hsimp : (fun p : (ℝ × ℝ) × ℝ => c (!₂[p.1.1, p.1.2, p.2] 0 ^ 2 + !₂[p.1.1, p.1.2, p.2] 1 ^ 2, !₂[p.1.1, p.1.2, p.2] 2) *
        poloidalFlux dB !₂[p.1.1, p.1.2, p.2]) =
        fun p : (ℝ × ℝ) × ℝ => c (p.1.1 ^ 2 + p.1.2 ^ 2, p.2) * poloidalFlux dB !₂[p.1.1, p.1.2, p.2] := by
      ext p; simp
    rw [hsimp]
    refine (hflux_int.norm.const_mul (max Kc 0)).mono'
      (hcont_c.aestronglyMeasurable.mul hflux_int.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc_bdd _) (norm_nonneg _)
  have hrhs_int : IntegrableOn
      (fun p : (ℝ × ℝ) × ℝ => testF c M !₂[p.1.1, p.1.2, p.2] * dB !₂[p.1.1, p.1.2, p.2] 2)
      (disk R ×ˢ Ioo (-R) R) volume := by
    refine (hd3_int.norm.const_mul ((1 / 2 : ℝ) * ((M + 1) * max Kc 0))).mono'
      (hcont_test.aestronglyMeasurable.mul hd3_int.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (htest_bdd p) (norm_nonneg _)
  rw [setIntegral_prod_symm_vol _ hlhs_int, setIntegral_prod_symm_vol _ hrhs_int]
  have hz_int : ∀ᵐ z ∂volume.restrict (Ioo (-R) R),
      IntegrableOn (fun y : ℝ × ℝ => dB !₂[y.1, y.2, z] 2) (disk R) volume := by
    have hprod_eq : (volume : Measure ((ℝ × ℝ) × ℝ)).restrict (disk R ×ˢ Ioo (-R) R) =
        (volume.restrict (disk R)).prod (volume.restrict (Ioo (-R) R)) :=
      (Measure.prod_restrict (disk R) (Ioo (-R) R)).symm
    rw [IntegrableOn, hprod_eq] at hd3_int
    exact hd3_int.prod_left_ae
  refine integral_congr_ae ?_
  filter_upwards [hz_int] with z hint_z
  set μD : Measure (ℝ × ℝ) := volume.restrict (disk R)
  haveI : IsFiniteMeasure μD := ⟨by rw [Measure.restrict_apply_univ]; exact volume_disk_lt_top R⟩
  have hinner_eq : ∀ x ∈ disk R,
      c (!₂[x.1, x.2, z] 0 ^ 2 + !₂[x.1, x.2, z] 1 ^ 2, !₂[x.1, x.2, z] 2) *
        poloidalFlux dB !₂[x.1, x.2, z] =
      (2 * Real.pi)⁻¹ * ∫ y,
        (c (x.1 ^ 2 + x.2 ^ 2, z) *
          (if y.1 ^ 2 + y.2 ^ 2 < x.1 ^ 2 + x.2 ^ 2 then dB !₂[y.1, y.2, z] 2 else 0)) ∂μD := by
    intro x hx
    rw [poloidalFlux_eq_disk_integral hR hint_z hx]
    simp only [vec3_0, vec3_1, vec3_2, mat3_0, mat3_1, mat3_2]
    set s := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
    have hsub : disk s ⊆ disk R := by
      intro y hy
      simp only [disk, mem_setOf_eq, s, Real.sq_sqrt (by positivity : 0 ≤ x.1 ^ 2 + x.2 ^ 2)] at hy
      exact lt_trans hy hx
    have hs_eq : disk s = {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < x.1 ^ 2 + x.2 ^ 2} := by
      ext y
      simp only [disk, mem_setOf_eq, s, Real.sq_sqrt (by positivity : 0 ≤ x.1 ^ 2 + x.2 ^ 2)]
    rw [← Measure.restrict_restrict_of_subset hsub, ← integral_indicator (measurableSet_disk s)]
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    rw [hs_eq]
    by_cases hy : y.1 ^ 2 + y.2 ^ 2 < x.1 ^ 2 + x.2 ^ 2
    · simp [hy]
    · simp [hy]
  rw [setIntegral_congr_fun (measurableSet_disk R) hinner_eq, integral_const_mul]
  set K : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun x y =>
    c (x.1 ^ 2 + x.2 ^ 2, z) *
      (if y.1 ^ 2 + y.2 ^ 2 < x.1 ^ 2 + x.2 ^ 2 then dB !₂[y.1, y.2, z] 2 else 0)
  have hK_int : Integrable (Function.uncurry K) (μD.prod μD) := by
    have hmeas_c : AEStronglyMeasurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => c (q.1.1 ^ 2 + q.1.2 ^ 2, z))
        (μD.prod μD) :=
      (hc.comp (((continuous_fst.comp continuous_fst).pow 2 |>.add
        ((continuous_snd.comp continuous_fst).pow 2)).prodMk continuous_const)).aestronglyMeasurable
    have hmeas_d : AEStronglyMeasurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => dB !₂[q.2.1, q.2.2, z] 2)
        (μD.prod μD) :=
      hint_z.aestronglyMeasurable.comp_snd
    have hset : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | q.2.1 ^ 2 + q.2.2 ^ 2 < q.1.1 ^ 2 + q.1.2 ^ 2} :=
      measurableSet_lt
        (((measurable_fst.comp measurable_snd).pow_const 2).add ((measurable_snd.comp measurable_snd).pow_const 2))
        (((measurable_fst.comp measurable_fst).pow_const 2).add ((measurable_snd.comp measurable_fst).pow_const 2))
    have hmeas_K : AEStronglyMeasurable (Function.uncurry K) (μD.prod μD) := by
      have : Function.uncurry K = fun q => c (q.1.1 ^ 2 + q.1.2 ^ 2, z) *
          {q : (ℝ × ℝ) × (ℝ × ℝ) | q.2.1 ^ 2 + q.2.2 ^ 2 < q.1.1 ^ 2 + q.1.2 ^ 2}.indicator
            (fun q => dB !₂[q.2.1, q.2.2, z] 2) q := by
        ext q
        by_cases hq : q.2.1 ^ 2 + q.2.2 ^ 2 < q.1.1 ^ 2 + q.1.2 ^ 2 <;> simp [Function.uncurry, K, hq]
      rw [this]
      exact hmeas_c.mul (hmeas_d.indicator hset)
    have hdom : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => max Kc 0 * ‖dB !₂[q.2.1, q.2.2, z] 2‖)
        (μD.prod μD) :=
      (integrable_const (max Kc 0)).mul_prod hint_z.norm
    refine hdom.mono' hmeas_K ?_
    filter_upwards with q
    simp only [Function.uncurry, K, norm_mul]
    by_cases hq : q.2.1 ^ 2 + q.2.2 ^ 2 < q.1.1 ^ 2 + q.1.2 ^ 2
    · simp only [if_pos hq]
      exact mul_le_mul_of_nonneg_right (hc_bdd _) (norm_nonneg _)
    · simp only [if_neg hq, norm_zero, mul_zero]
      exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
  rw [integral_integral_swap hK_int, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_disk R) fun y hy => ?_
  have hfactor : ∀ x : ℝ × ℝ, K x y =
      (if y.1 ^ 2 + y.2 ^ 2 < x.1 ^ 2 + x.2 ^ 2 then c (x.1 ^ 2 + x.2 ^ 2, z) else 0) *
        dB !₂[y.1, y.2, z] 2 := by
    intro x
    by_cases hx : y.1 ^ 2 + y.2 ^ 2 < x.1 ^ 2 + x.2 ^ 2 <;> simp [K, hx]
  simp_rw [hfactor]
  rw [integral_mul_const, ← mul_assoc]
  dsimp only [μD, R]
  rw [disk_integral_radial_eq_testF hM hc hsupp hy z]

private lemma integral_c_mul_flux_add_electric_eq_zero {dB EE : E3 → E3}
    (hd : LocallyIntegrable dB volume) (hE : LocallyIntegrable EE volume)
    (hF : ∀ Ph : E3 → E3, ContDiff ℝ 1 Ph → HasCompactSupport Ph →
      ∫ xx, ⟪dB xx, Ph xx⟫ = -∫ xx, ⟪EE xx, curl Ph xx⟫)
    {c : ℝ × ℝ → ℝ} (hc : ContDiff ℝ 1 c) (hcs : HasCompactSupport c) :
    ∫ xx, c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * (poloidalFlux dB xx + ⟪EE xx, azimuthal xx⟫) = 0 := by
  obtain ⟨M0, hM0⟩ := hcs.isCompact.isBounded.subset_ball (0 : ℝ × ℝ)
  set M := max M0 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsupp : ∀ p : ℝ × ℝ, M ≤ ‖p‖ → c p = 0 := by
    intro p hp
    by_contra hne
    have hp_mem : p ∈ Metric.ball (0 : ℝ × ℝ) M0 := hM0 (subset_tsupport c hne)
    rw [Metric.mem_ball, dist_zero_right] at hp_mem
    linarith [le_max_left M0 1]
  have h1 := integral_mul_poloidalFlux_eq_integral_testF hd hM hc.continuous hsupp
  have h2 := faraday_testF hF hM hc hsupp
  have hsum : (∫ xx, c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * poloidalFlux dB xx) +
      ∫ xx, c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * ⟪EE xx, azimuthal xx⟫ = 0 := by
    linarith
  set R := M + 1
  have hR : 0 < R := by linarith
  have hc_zero_out : ∀ xx : E3, xx ∉ cyl R → c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) = 0 := by
    intro xx hxx
    apply hsupp
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [cyl, mem_setOf_eq, not_and_or, not_lt] at hxx
    rcases hxx with h1' | h2'
    · have : M ≤ |xx 0 ^ 2 + xx 1 ^ 2| := by
        rw [abs_of_nonneg (by positivity)]
        have : M < R ^ 2 := by simp only [R]; nlinarith
        linarith
      exact le_trans this (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  have hc_cont : Continuous fun xx : E3 => c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) := by
    have h0 : Continuous fun xx : E3 => xx 0 := (EuclideanSpace.proj (0 : Fin 3)).continuous
    have h1' : Continuous fun xx : E3 => xx 1 := (EuclideanSpace.proj (1 : Fin 3)).continuous
    have h2' : Continuous fun xx : E3 => xx 2 := (EuclideanSpace.proj (2 : Fin 3)).continuous
    exact hc.continuous.comp (((h0.pow 2).add (h1'.pow 2)).prodMk h2')
  have hc_supp : HasCompactSupport fun xx : E3 => c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (2 * R)) ?_
    intro xx hxx
    apply cyl_subset_closedBall hR
    by_contra hnot
    exact hxx (hc_zero_out xx hnot)
  obtain ⟨Kc, hKc⟩ := hc_supp.isCompact.exists_bound_of_continuousOn hc_cont.continuousOn
  have hc_bdd : ∀ xx : E3, ‖c (xx 0 ^ 2 + xx 1 ^ 2, xx 2)‖ ≤ max Kc 0 := by
    intro xx
    by_cases hxx : xx ∈ tsupport (fun x : E3 => c (x 0 ^ 2 + x 1 ^ 2, x 2))
    · exact le_trans (hKc xx hxx) (le_max_left _ _)
    · have h0 : c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) = 0 := by
        by_contra hne; exact hxx (subset_tsupport _ hne)
      rw [h0, norm_zero]
      exact le_max_right _ _
  have hint1 : Integrable (fun xx => c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * poloidalFlux dB xx) volume := by
    have hcyl := integrableOn_poloidalFlux_cyl hd hR
    have heq : (fun xx => c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * poloidalFlux dB xx) =
        (cyl R).indicator (fun xx => c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * poloidalFlux dB xx) := by
      ext xx
      by_cases hxx : xx ∈ cyl R
      · simp [hxx]
      · simp [hxx, hc_zero_out xx hxx]
    rw [heq, integrable_indicator_iff (measurableSet_cyl R)]
    refine (hcyl.norm.const_mul (max Kc 0)).mono'
      (hc_cont.aestronglyMeasurable.mul hcyl.aestronglyMeasurable) ?_
    filter_upwards with xx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc_bdd xx) (norm_nonneg _)
  have hint2 : Integrable (fun xx => c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * ⟪EE xx, azimuthal xx⟫) volume := by
    have hEcyl : IntegrableOn EE (cyl R) volume :=
      (hE.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))).mono_set (cyl_subset_closedBall hR)
    obtain ⟨Ka, hKa⟩ := (isCompact_closedBall (0 : E3) (2 * R)).exists_bound_of_continuousOn
      continuous_azimuthal.continuousOn
    have heq : (fun xx => c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * ⟪EE xx, azimuthal xx⟫) =
        (cyl R).indicator (fun xx => c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * ⟪EE xx, azimuthal xx⟫) := by
      ext xx
      by_cases hxx : xx ∈ cyl R
      · simp [hxx]
      · simp [hxx, hc_zero_out xx hxx]
    rw [heq, integrable_indicator_iff (measurableSet_cyl R)]
    refine (hEcyl.norm.const_mul (max Kc 0 * max Ka 0)).mono'
      (hc_cont.aestronglyMeasurable.mul
        (hEcyl.aestronglyMeasurable.inner continuous_azimuthal.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_cyl R)] with xx hxx
    rw [norm_mul]
    have haz : ‖azimuthal xx‖ ≤ max Ka 0 :=
      le_trans (hKa xx (cyl_subset_closedBall hR hxx)) (le_max_left _ _)
    have hin : ‖⟪EE xx, azimuthal xx⟫‖ ≤ ‖EE xx‖ * max Ka 0 :=
      le_trans (norm_inner_le_norm _ _) (mul_le_mul_of_nonneg_left haz (norm_nonneg _))
    calc ‖c (xx 0 ^ 2 + xx 1 ^ 2, xx 2)‖ * ‖⟪EE xx, azimuthal xx⟫‖
        ≤ max Kc 0 * (‖EE xx‖ * max Ka 0) :=
          mul_le_mul (hc_bdd xx) hin (norm_nonneg _) (le_max_right _ _)
      _ = max Kc 0 * max Ka 0 * ‖EE xx‖ := by ring
  have hsplit : (fun xx => c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * (poloidalFlux dB xx + ⟪EE xx, azimuthal xx⟫)) =
      fun xx => c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * poloidalFlux dB xx +
        c (xx 0 ^ 2 + xx 1 ^ 2, xx 2) * ⟪EE xx, azimuthal xx⟫ := by
    ext xx; ring
  rw [hsplit, integral_add hint1 hint2]
  exact hsum

/-! ### Step 4: Radial-axial density `radAxMean` and vanishing a.e. -/

private def radAxMean (g : E3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * ∫ th in Ioo (-Real.pi) Real.pi, g !₂[p.1 * Real.cos th, p.1 * Real.sin th, p.2]

private lemma integrableOn_radAxMean {g : E3 → ℝ} (hg : LocallyIntegrable g volume)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (radAxMean g) (Ioo 0 R ×ˢ Ioo (-R) R) volume := by
  have hg_cyl : IntegrableOn g (cyl R) volume :=
    (hg.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))).mono_set (cyl_subset_closedBall hR)
  have hF_on : IntegrableOn (fun q : (ℝ × ℝ) × ℝ => g !₂[q.1.1, q.1.2, q.2])
      (disk R ×ˢ Ioo (-R) R) volume :=
    integrableOn_cyl_iff.mp hg_cyl
  set F : (ℝ × ℝ) × ℝ → ℝ :=
    (disk R ×ˢ Ioo (-R) R).indicator fun q => g !₂[q.1.1, q.1.2, q.2]
  have hF : Integrable F volume :=
    (integrable_indicator_iff ((measurableSet_disk R).prod measurableSet_Ioo)).mpr hF_on
  set F' := hF.aestronglyMeasurable.mk F
  have hF'_meas : Measurable F' := (hF.aestronglyMeasurable.stronglyMeasurable_mk).measurable
  have hFeq : F =ᵐ[volume] F' := hF.aestronglyMeasurable.ae_eq_mk
  have hF'_int : Integrable F' volume := hF.congr hFeq
  set μR : Measure ℝ := volume.restrict (Ioo 0 R)
  set μZ : Measure ℝ := volume.restrict (Ioo (-R) R)
  set μT : Measure ℝ := volume.restrict (Ioo (-Real.pi) Real.pi)
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict (Ioo 0 R ×ˢ Ioo (-R) R) = μR.prod μZ :=
    (Measure.prod_restrict (Ioo 0 R) (Ioo (-R) R)).symm
  rw [IntegrableOn, hprod_eq]
  -- Show 3D integrability on (μR.prod μZ).prod μT
  set K : (ℝ × ℝ) × ℝ → ℝ := fun q =>
    q.1.1 * F (polarCoord.symm (q.1.1, q.2), q.1.2)
  set K' : (ℝ × ℝ) × ℝ → ℝ := fun q =>
    q.1.1 * F' (polarCoord.symm (q.1.1, q.2), q.1.2)
  have hK'_meas : Measurable K' :=
    (measurable_fst.comp measurable_fst).mul
      (hF'_meas.comp
        ((measurable_polarCoord_symm'.comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
          (measurable_snd.comp measurable_fst)))
  have hK_eq_K' : K =ᵐ[(μR.prod μZ).prod μT] K' := by
    obtain ⟨S, hS_sub, hS_meas, hS0⟩ := exists_measurable_superset_of_null hFeq
    have hS_ae_z : ∀ᵐ z : ℝ, ∀ᵐ y : ℝ × ℝ, (y, z) ∉ S := by
      have h1 : ∀ᵐ q : (ℝ × ℝ) × ℝ, q ∉ S := compl_mem_ae_iff.mpr hS0
      have hsw := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
      exact Measure.ae_ae_of_ae_prod hsw
    have hS_pol_z : ∀ᵐ z : ℝ, ∀ᵐ p ∂volume.restrict polarCoord.target,
        (polarCoord.symm p, z) ∉ S := by
      filter_upwards [hS_ae_z] with z hz
      have hSz_meas : MeasurableSet {y : ℝ × ℝ | (y, z) ∈ S} :=
        hS_meas.preimage (measurable_id.prodMk measurable_const)
      have hSz0 : volume {y : ℝ × ℝ | (y, z) ∈ S} = 0 := compl_mem_ae_iff.mp hz
      exact ae_polarCoord_symm_not_mem hSz_meas hSz0
    set T : Set ((ℝ × ℝ) × ℝ) := {q | (polarCoord.symm (q.1.1, q.2), q.1.2) ∈ S}
    have hT_meas : MeasurableSet T :=
      hS_meas.preimage
        ((measurable_polarCoord_symm'.comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
          (measurable_snd.comp measurable_fst))
    have hT0 : ((μR.prod μZ).prod μT) T = 0 := by
      rw [← lintegral_indicator_one hT_meas,
        lintegral_prod _ (measurable_one.indicator hT_meas).aemeasurable]
      have hlin : ∀ r z th : ℝ,
          T.indicator (1 : ((ℝ × ℝ) × ℝ) → ℝ≥0∞) ((r, z), th) =
            S.indicator (1 : ((ℝ × ℝ) × ℝ) → ℝ≥0∞) (polarCoord.symm (r, th), z) := by
        intro r z th
        by_cases h : (polarCoord.symm (r, th), z) ∈ S
        · have hT : ((r, z), th) ∈ T := h
          rw [indicator_of_mem hT, indicator_of_mem h]
          rfl
        · have hT : ((r, z), th) ∉ T := h
          rw [indicator_of_notMem hT, indicator_of_notMem h]
      have h1 : (∫⁻ p, ∫⁻ th, T.indicator (1 : ((ℝ × ℝ) × ℝ) → ℝ≥0∞) (p, th) ∂μT ∂(μR.prod μZ)) =
          ∫⁻ r, ∫⁻ z, ∫⁻ th, S.indicator (1 : ((ℝ × ℝ) × ℝ) → ℝ≥0∞) (polarCoord.symm (r, th), z) ∂μT ∂μZ ∂μR := by
        rw [lintegral_prod]
        · refine lintegral_congr fun r => lintegral_congr fun z => lintegral_congr fun th => hlin r z th
        · exact (measurable_const.indicator hT_meas).lintegral_prod_right'.aemeasurable
      rw [h1]
      have h2 : ∀ r : ℝ,
          (∫⁻ z, ∫⁻ th, S.indicator (1 : ((ℝ × ℝ) × ℝ) → ℝ≥0∞) (polarCoord.symm (r, th), z) ∂μT ∂μZ) =
          ∫⁻ th, ∫⁻ z, S.indicator (1 : ((ℝ × ℝ) × ℝ) → ℝ≥0∞) (polarCoord.symm (r, th), z) ∂μZ ∂μT := by
        intro r
        apply lintegral_lintegral_swap
        exact ((measurable_const.indicator hS_meas).comp
          ((measurable_polarCoord_symm'.comp (measurable_const.prodMk measurable_snd)).prodMk
            measurable_fst)).aemeasurable
      simp_rw [h2]
      have h3 : (∫⁻ r, ∫⁻ th, ∫⁻ z, S.indicator (1 : ((ℝ × ℝ) × ℝ) → ℝ≥0∞) (polarCoord.symm (r, th), z) ∂μZ ∂μT ∂μR) =
          ∫⁻ p, ∫⁻ z, S.indicator (1 : ((ℝ × ℝ) × ℝ) → ℝ≥0∞) (polarCoord.symm p, z) ∂μZ ∂(μR.prod μT) := by
        rw [lintegral_prod]
        exact (((measurable_const.indicator hS_meas).comp
          ((measurable_polarCoord_symm'.comp measurable_fst).prodMk measurable_snd)).lintegral_prod_right').aemeasurable
      rw [h3]
      have hm_swap : Measurable fun q : (ℝ × ℝ) × ℝ =>
          S.indicator (1 : ((ℝ × ℝ) × ℝ) → ℝ≥0∞) (polarCoord.symm q.1, q.2) :=
        (measurable_one.indicator hS_meas).comp
          ((measurable_polarCoord_symm'.comp measurable_fst).prodMk measurable_snd)
      rw [lintegral_lintegral_swap
        (f := fun p z => S.indicator (1 : ((ℝ × ℝ) × ℝ) → ℝ≥0∞) (polarCoord.symm p, z))
        hm_swap.aemeasurable]
      refine (lintegral_eq_zero_iff (by
        exact ((measurable_const.indicator hS_meas).comp
          ((measurable_polarCoord_symm'.comp measurable_snd).prodMk measurable_fst)).lintegral_prod_right')).mpr ?_
      have hS_pol_z' : ∀ᵐ z ∂μZ, ∀ᵐ p ∂(μR.prod μT), (polarCoord.symm p, z) ∉ S := by
        filter_upwards [ae_restrict_of_ae hS_pol_z] with z hz
        have hsub : Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
          rw [polarCoord_target]
          exact prod_mono Ioo_subset_Ioi_self subset_rfl
        dsimp only [μR, μT]
        rw [Measure.prod_restrict]
        exact ae_mono (Measure.restrict_mono hsub le_rfl) hz
      filter_upwards [hS_pol_z'] with z hz
      refine (lintegral_eq_zero_iff ((measurable_const.indicator hS_meas).comp
        (measurable_polarCoord_symm'.prodMk measurable_const))).mpr ?_
      filter_upwards [hz] with p hp
      exact indicator_of_notMem hp _
    filter_upwards [compl_mem_ae_iff.mpr hT0] with q hq
    simp only [K, K']
    congr 1
    by_contra hne
    exact hq (hS_sub hne)
  have hK'_fin : HasFiniteIntegral K' ((μR.prod μZ).prod μT) := by
    unfold HasFiniteIntegral
    have hK'_enorm : Measurable fun q : (ℝ × ℝ) × ℝ => ‖K' q‖ₑ := measurable_eNorm_real hK'_meas
    rw [lintegral_prod _ hK'_enorm.aemeasurable]
    rw [lintegral_prod _ hK'_enorm.lintegral_prod_right'.aemeasurable]
    have hswap1 : ∀ r : ℝ,
        (∫⁻ z, ∫⁻ th, ‖r * F' (polarCoord.symm (r, th), z)‖ₑ ∂μT ∂μZ) =
        ∫⁻ th, ∫⁻ z, ‖r * F' (polarCoord.symm (r, th), z)‖ₑ ∂μZ ∂μT := by
      intro r
      apply lintegral_lintegral_swap
      have hm_r : Measurable fun q : ℝ × ℝ => r * F' (polarCoord.symm (r, q.2), q.1) :=
        measurable_const.mul
          (hF'_meas.comp ((measurable_polarCoord_symm'.comp (measurable_const.prodMk measurable_snd)).prodMk
            measurable_fst))
      exact (measurable_eNorm_real hm_r).aemeasurable
    simp_rw [K', hswap1]
    have hm_pz : Measurable fun q : (ℝ × ℝ) × ℝ => q.1.1 * F' (polarCoord.symm q.1, q.2) :=
      (measurable_fst.comp measurable_fst).mul
        (hF'_meas.comp ((measurable_polarCoord_symm'.comp measurable_fst).prodMk measurable_snd))
    have hcomb : (∫⁻ r, ∫⁻ th, ∫⁻ z, ‖r * F' (polarCoord.symm (r, th), z)‖ₑ ∂μZ ∂μT ∂μR) =
        ∫⁻ p, ∫⁻ z, ‖p.1 * F' (polarCoord.symm p, z)‖ₑ ∂μZ ∂(μR.prod μT) := by
      rw [lintegral_prod]
      exact ((measurable_eNorm_real hm_pz).lintegral_prod_right').aemeasurable
    rw [hcomb]
    rw [lintegral_lintegral_swap (measurable_eNorm_real hm_pz).aemeasurable]
    have hsub : Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      rw [polarCoord_target]
      exact prod_mono Ioo_subset_Ioi_self subset_rfl
    have hle_z : ∀ᵐ z ∂μZ,
        (∫⁻ p, ‖p.1 * F' (polarCoord.symm p, z)‖ₑ ∂(μR.prod μT)) ≤ ∫⁻ y, ‖F' (y, z)‖ₑ := by
      filter_upwards [ae_restrict_of_ae hF'_int.prod_left_ae] with z hz
      dsimp only [μR, μT]
      rw [Measure.prod_restrict]
      exact le_trans (lintegral_mono_set hsub) (lintegral_comp_polarCoord_symm_le' hz)
    refine lt_of_le_of_lt (lintegral_mono_ae hle_z) ?_
    dsimp only [μZ]
    refine lt_of_le_of_lt (lintegral_mono_set (subset_univ (Ioo (-R) R))) ?_
    rw [Measure.restrict_univ, ← lintegral_prod_symm _ (measurable_eNorm_real hF'_meas).aemeasurable]
    exact hF'_int.2
  have hK'_int : Integrable K' ((μR.prod μZ).prod μT) := ⟨hK'_meas.aestronglyMeasurable, hK'_fin⟩
  have hK_int : Integrable K ((μR.prod μZ).prod μT) := hK'_int.congr hK_eq_K'.symm
  have hrad_int := hK_int.integral_prod_left
  refine hrad_int.congr ?_
  have hmem : ∀ᵐ p ∂(μR.prod μZ), p ∈ Ioo 0 R ×ˢ Ioo (-R) R := by
    rw [← hprod_eq]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  filter_upwards [hmem] with p hp
  simp only [radAxMean, K, μT, integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun th _ => ?_
  have hdisk : polarCoord.symm (p.1, th) ∈ disk R := by
    simp only [disk, mem_setOf_eq, polarCoord_symm_sq_norm]
    nlinarith [hp.1.1, hp.1.2]
  dsimp only [F]
  rw [indicator_of_mem (show (polarCoord.symm (p.1, th), p.2) ∈ disk R ×ˢ Ioo (-R) R from ⟨hdisk, hp.2⟩),
    polarCoord_symm_apply]

private lemma locallyIntegrableOn_radAxMean {g : E3 → ℝ} (hg : LocallyIntegrable g volume) :
    LocallyIntegrableOn (radAxMean g) (Ioi (0 : ℝ) ×ˢ univ) volume := by
  intro p hp
  set R := max p.1 |p.2| + 1
  have hR : 0 < R := by linarith [le_max_right p.1 |p.2|, abs_nonneg p.2]
  have hp_mem : p ∈ Ioo 0 R ×ˢ Ioo (-R) R := by
    refine ⟨⟨hp.1, lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)⟩, ?_⟩
    have h2 : |p.2| < R := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    exact abs_lt.mp h2
  have hnhds : Ioo 0 R ×ˢ Ioo (-R) R ∈ 𝓝[Ioi (0 : ℝ) ×ˢ univ] p :=
    nhdsWithin_le_nhds ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp_mem)
  exact ⟨Ioo 0 R ×ˢ Ioo (-R) R, hnhds, integrableOn_radAxMean hg hR⟩

private lemma setIntegral_cyl_eq_radAxMean {g : E3 → ℝ} (hg : LocallyIntegrable g volume)
    {R : ℝ} (hR : 0 < R) {w : ℝ × ℝ → ℝ} (hw_meas : Measurable w)
    (hw_bdd : ∃ B : ℝ, ∀ p, ‖w p‖ ≤ B) :
    ∫ x in cyl R, w (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2) * g x =
      ∫ p in Ioo 0 R ×ˢ Ioo (-R) R, w p * radAxMean g p := by
  obtain ⟨B, hB⟩ := hw_bdd
  have hg_cyl : IntegrableOn g (cyl R) volume :=
    (hg.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))).mono_set (cyl_subset_closedBall hR)
  have hg_prod : IntegrableOn (fun q : (ℝ × ℝ) × ℝ => g !₂[q.1.1, q.1.2, q.2])
      (disk R ×ˢ Ioo (-R) R) volume :=
    integrableOn_cyl_iff.mp hg_cyl
  have hw_3d_meas : Measurable fun q : (ℝ × ℝ) × ℝ =>
      w (Real.sqrt (q.1.1 ^ 2 + q.1.2 ^ 2), q.2) :=
    hw_meas.comp
      ((Real.continuous_sqrt.measurable.comp
        (((measurable_fst.comp measurable_fst).pow_const 2).add
          ((measurable_snd.comp measurable_fst).pow_const 2))).prodMk measurable_snd)
  have hwg_prod : IntegrableOn
      (fun q : (ℝ × ℝ) × ℝ => w (Real.sqrt (q.1.1 ^ 2 + q.1.2 ^ 2), q.2) * g !₂[q.1.1, q.1.2, q.2])
      (disk R ×ˢ Ioo (-R) R) volume := by
    refine (hg_prod.norm.const_mul (max B 0)).mono'
      (hw_3d_meas.aestronglyMeasurable.mul hg_prod.aestronglyMeasurable) ?_
    filter_upwards with q
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (le_trans (hB _) (le_max_left _ _)) (norm_nonneg _)
  have hrad_int : IntegrableOn (radAxMean g) (Ioo 0 R ×ˢ Ioo (-R) R) volume :=
    integrableOn_radAxMean hg hR
  have hwrad_int : IntegrableOn (fun p : ℝ × ℝ => w p * radAxMean g p)
      (Ioo 0 R ×ˢ Ioo (-R) R) volume := by
    refine (hrad_int.norm.const_mul (max B 0)).mono'
      (hw_meas.aestronglyMeasurable.mul hrad_int.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (le_trans (hB _) (le_max_left _ _)) (norm_nonneg _)
  rw [setIntegral_cyl_eq]
  have hsimp : (fun q : (ℝ × ℝ) × ℝ =>
      w (Real.sqrt (!₂[q.1.1, q.1.2, q.2] 0 ^ 2 + !₂[q.1.1, q.1.2, q.2] 1 ^ 2), !₂[q.1.1, q.1.2, q.2] 2) *
        g !₂[q.1.1, q.1.2, q.2]) =
      fun q : (ℝ × ℝ) × ℝ => w (Real.sqrt (q.1.1 ^ 2 + q.1.2 ^ 2), q.2) * g !₂[q.1.1, q.1.2, q.2] := by
    ext q; simp
  rw [hsimp, setIntegral_prod_symm_vol _ hwg_prod, setIntegral_prod_symm_vol _ hwrad_int]
  have hz_int : ∀ᵐ z ∂volume.restrict (Ioo (-R) R),
      IntegrableOn (fun y : ℝ × ℝ => w (Real.sqrt (y.1 ^ 2 + y.2 ^ 2), z) * g !₂[y.1, y.2, z])
        (disk R) volume := by
    have hprod_eq : (volume : Measure ((ℝ × ℝ) × ℝ)).restrict (disk R ×ˢ Ioo (-R) R) =
        (volume.restrict (disk R)).prod (volume.restrict (Ioo (-R) R)) :=
      (Measure.prod_restrict (disk R) (Ioo (-R) R)).symm
    rw [IntegrableOn, hprod_eq] at hwg_prod
    exact hwg_prod.prod_left_ae
  refine integral_congr_ae ?_
  filter_upwards [hz_int] with z hint_z
  set fz : ℝ × ℝ → ℝ := (disk R).indicator fun y =>
    w (Real.sqrt (y.1 ^ 2 + y.2 ^ 2), z) * g !₂[y.1, y.2, z]
  have hfz_int : Integrable fz volume :=
    (integrable_indicator_iff (measurableSet_disk R)).mpr hint_z
  have hpol_int := integrableOn_comp_polarCoord_symm hfz_int
  have hmatch : ∀ p ∈ polarCoord.target,
      p.1 * fz (polarCoord.symm p) =
        (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun p : ℝ × ℝ => p.1 * (w (p.1, z) * g !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2, z])) p := by
    intro p hp
    rw [polarCoord_target] at hp
    by_cases hlt : p.1 < R
    · have h1 : polarCoord.symm p ∈ disk R := by
        simp only [disk, mem_setOf_eq, polarCoord_symm_sq_norm]
        nlinarith [show 0 < p.1 from hp.1]
      have h2 : p ∈ Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hlt⟩, hp.2⟩
      dsimp only [fz]
      rw [indicator_of_mem h1, indicator_of_mem h2, polarCoord_symm_sq_norm,
        Real.sqrt_sq (le_of_lt hp.1), polarCoord_symm_apply]
    · have h1 : polarCoord.symm p ∉ disk R := by
        simp only [disk, mem_setOf_eq, polarCoord_symm_sq_norm, not_lt]
        nlinarith [show 0 < p.1 from hp.1, not_lt.mp hlt]
      have h2 : p ∉ Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi := fun h => hlt h.1.2
      dsimp only [fz]
      rw [indicator_of_notMem h1, indicator_of_notMem h2, mul_zero]
  have hrect_sub : Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact prod_mono Ioo_subset_Ioi_self subset_rfl
  have hrect_int : IntegrableOn
      (fun p : ℝ × ℝ => p.1 * (w (p.1, z) * g !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2, z]))
      (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    have h1 := hpol_int.congr_fun hmatch measurableSet_polarCoord_target
    rw [IntegrableOn, integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo),
      IntegrableOn, Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo),
      inter_eq_self_of_subset_left hrect_sub] at h1
    exact h1
  rw [← integral_indicator (measurableSet_disk R)]
  change ∫ y, fz y = _
  rw [← integral_comp_polarCoord_symm fz]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_polarCoord_target hmatch]
  rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    inter_eq_self_of_subset_right hrect_sub]
  rw [setIntegral_prod_vol _ hrect_int]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  simp only [radAxMean]
  have hfac : ∀ th : ℝ, r * (w (r, z) * g !₂[r * Real.cos th, r * Real.sin th, z]) =
      (w (r, z) * r) * g !₂[r * Real.cos th, r * Real.sin th, z] := by
    intro th; ring
  simp_rw [hfac, integral_const_mul]
  ring

private lemma contDiff_comp_sqrt_of_tsupport_subset {φ : ℝ × ℝ → ℝ}
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_tsupp : tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ univ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => φ (Real.sqrt p.1, p.2)) ∧
    HasCompactSupport (fun p : ℝ × ℝ => φ (Real.sqrt p.1, p.2)) := by
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ tsupport φ, δ < p.1 := by
    by_cases hne : (tsupport φ).Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := hφ_supp.isCompact.exists_isMinOn hne continuous_fst.continuousOn
      have hp₀_pos : 0 < p₀.1 := (hφ_tsupp hp₀).1
      refine ⟨p₀.1 / 2, by linarith, fun p hp => ?_⟩
      have : p₀.1 ≤ p.1 := hmin hp
      linarith
    · refine ⟨1, zero_lt_one, fun p hp => absurd ⟨p, hp⟩ hne⟩
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := hδ
  obtain ⟨M0, hM0⟩ := hφ_supp.isCompact.isBounded.subset_ball (0 : ℝ × ℝ)
  set M := max M0 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : 0 < p.1
    · have hsq : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (Real.sqrt q.1, q.2)) p :=
        (contDiffAt_fst.sqrt (ne_of_gt hp)).prodMk contDiffAt_snd
      exact (hφ_cd.contDiffAt).comp p hsq
    · have hmem : p ∈ Iio (δ ^ 2) ×ˢ univ := ⟨lt_of_le_of_lt (not_lt.mp hp) (sq_pos_of_pos hδ_pos), trivial⟩
      have hev : (fun q : ℝ × ℝ => φ (Real.sqrt q.1, q.2)) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        refine Filter.eventually_of_mem ((isOpen_Iio.prod isOpen_univ).mem_nhds hmem) fun q hq => ?_
        have hsq_lt : Real.sqrt q.1 < δ := by
          by_cases hq0 : 0 < q.1
          · exact (Real.sqrt_lt' hδ_pos).mpr hq.1
          · rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hq0)]
            exact hδ_pos
        by_contra hne
        have := hδ_lt (Real.sqrt q.1, q.2) (subset_tsupport φ hne)
        linarith
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) (M ^ 2) ×ˢ Icc (-M) M)) ?_
    intro p hp
    have hmem : (Real.sqrt p.1, p.2) ∈ tsupport φ := subset_tsupport φ hp
    have hgt : δ < Real.sqrt p.1 := hδ_lt _ hmem
    have hp1_pos : 0 < p.1 := by
      by_contra hle
      rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hle)] at hgt
      linarith
    have hball : (Real.sqrt p.1, p.2) ∈ Metric.ball (0 : ℝ × ℝ) M0 := hM0 hmem
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hball
    have h1 : Real.sqrt p.1 < M :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_abs_self _) (le_max_left _ _)) hball) (le_max_left _ _)
    have h2 : |p.2| < M :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hball) (le_max_left _ _)
    refine ⟨⟨le_of_lt hp1_pos, ?_⟩, abs_le.mp (le_of_lt h2)⟩
    rw [← Real.sq_sqrt (le_of_lt hp1_pos)]
    nlinarith [Real.sqrt_nonneg p.1]

private lemma radAxMean_ae_eq_zero {dB EE : E3 → E3}
    (hd : LocallyIntegrable dB volume) (hE : LocallyIntegrable EE volume)
    (hF : ∀ Ph : E3 → E3, ContDiff ℝ 1 Ph → HasCompactSupport Ph →
      ∫ xx, ⟪dB xx, Ph xx⟫ = -∫ xx, ⟪EE xx, curl Ph xx⟫) :
    ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ),
      radAxMean (fun xx => poloidalFlux dB xx + ⟪EE xx, azimuthal xx⟫) p = 0 := by
  set g : E3 → ℝ := fun xx => poloidalFlux dB xx + ⟪EE xx, azimuthal xx⟫
  have hg : LocallyIntegrable g volume := by
    refine (locallyIntegrable_poloidalFlux hd).add ?_
    intro x
    set R := ‖x‖ + 1
    have hR : 0 < R := by positivity
    have hx : x ∈ Metric.ball (0 : E3) R := by simp [Metric.mem_ball, R]
    have hEb : IntegrableOn EE (Metric.ball 0 R) volume :=
      (hE.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
    obtain ⟨Ka, hKa⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
      continuous_azimuthal.continuousOn
    have hint : IntegrableOn (fun y => ⟪EE y, azimuthal y⟫) (Metric.ball 0 R) volume := by
      refine (hEb.norm.const_mul (max Ka 0)).mono'
        (hEb.aestronglyMeasurable.inner continuous_azimuthal.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have haz : ‖azimuthal y‖ ≤ max Ka 0 :=
        le_trans (hKa y (Metric.ball_subset_closedBall hy)) (le_max_left _ _)
      calc ‖⟪EE y, azimuthal y⟫‖
          ≤ ‖EE y‖ * ‖azimuthal y‖ := norm_inner_le_norm _ _
        _ ≤ ‖EE y‖ * max Ka 0 := mul_le_mul_of_nonneg_left haz (norm_nonneg _)
        _ = max Ka 0 * ‖EE y‖ := mul_comm _ _
    exact ⟨Metric.ball 0 R, Metric.isOpen_ball.mem_nhds hx, hint⟩
  rw [ae_restrict_iff' (isOpen_Ioi.prod isOpen_univ).measurableSet]
  refine (isOpen_Ioi.prod isOpen_univ).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (locallyIntegrableOn_radAxMean hg) ?_
  intro φ hφ_cd hφ_supp hφ_tsupp
  have hφ_cd1 : ContDiff ℝ 1 φ := hφ_cd.of_le (mod_cast le_top)
  have ⟨hc_cd, hc_supp⟩ := contDiff_comp_sqrt_of_tsupport_subset hφ_cd1 hφ_supp hφ_tsupp
  have hzero := integral_c_mul_flux_add_electric_eq_zero hd hE hF hc_cd hc_supp
  obtain ⟨R0, hR0⟩ := hφ_supp.isCompact.isBounded.subset_ball (0 : ℝ × ℝ)
  set R := max R0 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_out : ∀ p : ℝ × ℝ, p ∉ Ioo 0 R ×ˢ Ioo (-R) R → φ p = 0 := by
    intro p hp
    by_contra hne
    have hmem : p ∈ tsupport φ := subset_tsupport φ hne
    have hp1 : 0 < p.1 := (hφ_tsupp hmem).1
    have hball : p ∈ Metric.ball (0 : ℝ × ℝ) R0 := hR0 hmem
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hball
    have h1 : p.1 < R :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_abs_self _) (le_max_left _ _)) hball) (le_max_left _ _)
    have h2 : |p.2| < R :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hball) (le_max_left _ _)
    exact hp ⟨⟨hp1, h1⟩, abs_lt.mp h2⟩
  obtain ⟨Kφ, hKφ⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn hφ_cd1.continuous.continuousOn
  have hφ_bdd : ∃ B : ℝ, ∀ p : ℝ × ℝ, ‖φ p‖ ≤ B := by
    refine ⟨max Kφ 0, fun p => ?_⟩
    by_cases hp : p ∈ tsupport φ
    · exact le_trans (hKφ p hp) (le_max_left _ _)
    · have : φ p = 0 := by by_contra hne; exact hp (subset_tsupport φ hne)
      rw [this, norm_zero]
      exact le_max_right _ _
  have hrect_sub : Ioo 0 R ×ˢ Ioo (-R) R ⊆ Ioi (0 : ℝ) ×ˢ univ :=
    prod_mono Ioo_subset_Ioi_self (subset_univ _)
  have h1 : ∫ p, φ p • radAxMean g p = ∫ p in Ioo 0 R ×ˢ Ioo (-R) R, φ p * radAxMean g p := by
    simp only [smul_eq_mul]
    rw [← setIntegral_univ]
    symm
    exact setIntegral_eq_of_subset_of_diff_eq_zero (measurableSet_Ioo.prod measurableSet_Ioo)
      MeasurableSet.univ (subset_univ _) fun p hp => by rw [hφ_out p hp.2, zero_mul]
  rw [h1, ← setIntegral_cyl_eq_radAxMean hg hR hφ_cd1.continuous.measurable hφ_bdd]
  have h2 : ∫ x in cyl R, φ (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2) * g x =
      ∫ x, φ (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2) * g x := by
    refine (setIntegral_eq_of_subset_of_diff_eq_zero (measurableSet_cyl R) MeasurableSet.univ
      (subset_univ _) fun x hx => ?_).trans setIntegral_univ
    have hnot : (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2) ∉ Ioo 0 R ×ˢ Ioo (-R) R := by
      intro hmem
      apply hx.2
      refine ⟨?_, abs_lt.mpr hmem.2⟩
      rw [← Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2)]
      nlinarith [hmem.1.1, hmem.1.2]
    rw [hφ_out _ hnot, zero_mul]
  rw [h2]
  exact hzero

/-! ### Step 5: Main theorem -/

/-- The integrated form of `∂ₜψ = -s Ē_φ` on an axisymmetric set, tested with a continuous
axisymmetric function. -/
theorem integral_flux_rate {Om : Set E3} (hO : MeasurableSet Om) (hb : Bornology.IsBounded Om)
    (hax : ∀ tt : ℝ, ∀ xx, rotZ tt xx ∈ Om ↔ xx ∈ Om) {dB EE : E3 → E3}
    (hd : LocallyIntegrable dB volume) (hE : LocallyIntegrable EE volume)
    (hF : ∀ Ph : E3 → E3, ContDiff ℝ 1 Ph → HasCompactSupport Ph →
      ∫ xx, ⟪dB xx, Ph xx⟫ = -∫ xx, ⟪EE xx, curl Ph xx⟫)
    {XX : E3 → ℝ} (hX : Continuous XX) (hXax : ∀ tt : ℝ, ∀ xx, XX (rotZ tt xx) = XX xx) :
    IntegrableOn (poloidalFlux dB) Om ∧
    ∫ xx in Om, XX xx * poloidalFlux dB xx = -∫ xx in Om, XX xx * ⟪EE xx, azimuthal xx⟫ := by
  obtain ⟨R0, hR0⟩ := hb.subset_ball (0 : E3)
  set R := max R0 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hOm_sub : Om ⊆ cyl R := by
    intro x hx
    have hball : ‖x‖ < R := by
      have hx0 := hR0 hx
      rw [Metric.mem_ball, dist_zero_right] at hx0
      exact lt_of_lt_of_le hx0 (le_max_left _ _)
    have hsq := norm_sq_e3 x
    have h1 : x 0 ^ 2 + x 1 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg (x 2), norm_nonneg x]
    have h2 : |x 2| < R := by
      have : x 2 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), norm_nonneg x]
      nlinarith [sq_abs (x 2), abs_nonneg (x 2)]
    exact ⟨h1, h2⟩
  have hflux_cyl : IntegrableOn (poloidalFlux dB) (cyl R) volume :=
    integrableOn_poloidalFlux_cyl hd hR
  have hflux_Om : IntegrableOn (poloidalFlux dB) Om volume :=
    hflux_cyl.mono_set hOm_sub
  refine ⟨hflux_Om, ?_⟩
  set g : E3 → ℝ := fun xx => poloidalFlux dB xx + ⟪EE xx, azimuthal xx⟫
  have hg : LocallyIntegrable g volume := by
    refine (locallyIntegrable_poloidalFlux hd).add ?_
    intro x
    set R1 := ‖x‖ + 1
    have hR1 : 0 < R1 := by positivity
    have hx : x ∈ Metric.ball (0 : E3) R1 := by simp [Metric.mem_ball, R1]
    have hEb : IntegrableOn EE (Metric.ball 0 R1) volume :=
      (hE.integrableOn_isCompact (isCompact_closedBall 0 R1)).mono_set Metric.ball_subset_closedBall
    obtain ⟨Ka, hKa⟩ := (isCompact_closedBall (0 : E3) R1).exists_bound_of_continuousOn
      continuous_azimuthal.continuousOn
    have hint : IntegrableOn (fun y => ⟪EE y, azimuthal y⟫) (Metric.ball 0 R1) volume := by
      refine (hEb.norm.const_mul (max Ka 0)).mono'
        (hEb.aestronglyMeasurable.inner continuous_azimuthal.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have haz : ‖azimuthal y‖ ≤ max Ka 0 :=
        le_trans (hKa y (Metric.ball_subset_closedBall hy)) (le_max_left _ _)
      calc ‖⟪EE y, azimuthal y⟫‖
          ≤ ‖EE y‖ * ‖azimuthal y‖ := norm_inner_le_norm _ _
        _ ≤ ‖EE y‖ * max Ka 0 := mul_le_mul_of_nonneg_left haz (norm_nonneg _)
        _ = max Ka 0 * ‖EE y‖ := mul_comm _ _
    exact ⟨Metric.ball 0 R1, Metric.isOpen_ball.mem_nhds hx, hint⟩
  have hOm_ball : Om ⊆ Metric.closedBall 0 (2 * R) := hOm_sub.trans (cyl_subset_closedBall hR)
  obtain ⟨KX, hKX⟩ := (isCompact_closedBall (0 : E3) (2 * R)).exists_bound_of_continuousOn
    hX.continuousOn
  set w : ℝ × ℝ → ℝ := fun p => Om.indicator XX !₂[p.1, 0, p.2]
  have hw_meas : Measurable w := by
    have hvec : Continuous fun p : ℝ × ℝ => (!₂[p.1, 0, p.2] : E3) := by
      have : (fun p : ℝ × ℝ => (!₂[p.1, 0, p.2] : E3)) =
          fun p => p.1 • basisVec 0 + p.2 • basisVec 2 := by
        ext p i; rw [vec_eq_sum_basis]; simp
      rw [this]
      exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    exact (hX.measurable.indicator hO).comp hvec.measurable
  have hw_bdd : ∃ B : ℝ, ∀ p : ℝ × ℝ, ‖w p‖ ≤ B := by
    refine ⟨max KX 0, fun p => ?_⟩
    by_cases hp : !₂[p.1, 0, p.2] ∈ Om
    · simp only [w, indicator_of_mem hp]
      exact le_trans (hKX _ (hOm_ball hp)) (le_max_left _ _)
    · simp only [w, indicator_of_notMem hp, norm_zero]
      exact le_max_right _ _
  have hw_eq : ∀ x : E3, w (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2) = Om.indicator XX x := by
    intro x
    set s := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    by_cases hs : 0 < x 0 ^ 2 + x 1 ^ 2
    · obtain ⟨φ, hx0, hx1⟩ := exists_angle_of_sq_add_sq_pos hs
      have hrot : rotZ φ !₂[s, 0, x 2] = x := by
        rw [rotZ_cyl]
        ext i
        fin_cases i
        · simp [vec3_0]; exact hx0.symm
        · simp [vec3_1]; exact hx1.symm
        · simp [vec3_2]
      have hmem : !₂[s, 0, x 2] ∈ Om ↔ x ∈ Om := by
        rw [← hrot]
        exact (hax φ !₂[s, 0, x 2]).symm
      have hval : XX !₂[s, 0, x 2] = XX x := by
        rw [← hrot]
        exact (hXax φ !₂[s, 0, x 2]).symm
      by_cases hx : x ∈ Om
      · dsimp only [w]
        rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx, hval]
      · dsimp only [w]
        rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
    · have h0 : x 0 ^ 2 + x 1 ^ 2 = 0 := le_antisymm (not_lt.mp hs) (by positivity)
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hvec : !₂[s, 0, x 2] = x := by
        ext i
        fin_cases i
        · simp [s, hx0, hx1]
        · simp [vec3_1, hx1]
        · simp [vec3_2]
      simp [w, hvec]
  have htot_zero : ∫ xx in Om, XX xx * g xx = 0 := by
    have h1 : ∫ xx in Om, XX xx * g xx = ∫ xx in cyl R, Om.indicator XX xx * g xx := by
      rw [← Measure.restrict_restrict_of_subset hOm_sub, ← integral_indicator hO]
      congr 1
      ext xx
      by_cases hxx : xx ∈ Om <;> simp [hxx]
    rw [h1]
    simp_rw [← hw_eq]
    rw [setIntegral_cyl_eq_radAxMean hg hR hw_meas hw_bdd]
    have hrect_sub : Ioo 0 R ×ˢ Ioo (-R) R ⊆ Ioi (0 : ℝ) ×ˢ univ :=
      prod_mono Ioo_subset_Ioi_self (subset_univ _)
    have hae0 : ∀ᵐ p ∂volume.restrict (Ioo 0 R ×ˢ Ioo (-R) R), radAxMean g p = 0 :=
      ae_mono (Measure.restrict_mono hrect_sub le_rfl) (radAxMean_ae_eq_zero hd hE hF)
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae0] with p hp
    simp [hp]
  have hint_flux : IntegrableOn (fun xx => XX xx * poloidalFlux dB xx) Om volume := by
    refine (hflux_Om.norm.const_mul (max KX 0)).mono'
      (hX.aestronglyMeasurable.mul hflux_Om.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hO] with xx hxx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (le_trans (hKX xx (hOm_ball hxx)) (le_max_left _ _)) (norm_nonneg _)
  have hint_elec : IntegrableOn (fun xx => XX xx * ⟪EE xx, azimuthal xx⟫) Om volume := by
    have hEOm : IntegrableOn EE Om volume :=
      (hE.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))).mono_set hOm_ball
    obtain ⟨Ka, hKa⟩ := (isCompact_closedBall (0 : E3) (2 * R)).exists_bound_of_continuousOn
      continuous_azimuthal.continuousOn
    refine (hEOm.norm.const_mul (max KX 0 * max Ka 0)).mono'
      (hX.aestronglyMeasurable.mul
        (hEOm.aestronglyMeasurable.inner continuous_azimuthal.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem hO] with xx hxx
    rw [norm_mul]
    have hXle : ‖XX xx‖ ≤ max KX 0 := le_trans (hKX xx (hOm_ball hxx)) (le_max_left _ _)
    have haz : ‖azimuthal xx‖ ≤ max Ka 0 := le_trans (hKa xx (hOm_ball hxx)) (le_max_left _ _)
    have hin : ‖⟪EE xx, azimuthal xx⟫‖ ≤ ‖EE xx‖ * max Ka 0 :=
      le_trans (norm_inner_le_norm _ _) (mul_le_mul_of_nonneg_left haz (norm_nonneg _))
    calc ‖XX xx‖ * ‖⟪EE xx, azimuthal xx⟫‖
        ≤ max KX 0 * (‖EE xx‖ * max Ka 0) :=
          mul_le_mul hXle hin (norm_nonneg _) (le_max_right _ _)
      _ = max KX 0 * max Ka 0 * ‖EE xx‖ := by ring
  have hsplit : (fun xx => XX xx * g xx) =
      fun xx => XX xx * poloidalFlux dB xx + XX xx * ⟪EE xx, azimuthal xx⟫ := by
    ext xx; simp only [g]; ring
  rw [hsplit, integral_add hint_flux hint_elec] at htot_zero
  exact eq_neg_of_add_eq_zero_left htot_zero

end DynamoLaws
