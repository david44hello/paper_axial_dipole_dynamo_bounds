-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Riesz.Talenti

/-!
# The Korn–Sobolev constant `√2 S₃` for incompressible no-slip fields
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

private lemma le_of_sq_le_sq_ennreal {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have h1 := ENNReal.rpow_le_rpow h (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at h1
  exact h1

private lemma integrable_fin3_sum {f : Fin 3 → E3 → ℝ}
    (hf : ∀ ii, Integrable (f ii) volume) :
    Integrable (fun xx => ∑ ii : Fin 3, f ii xx) volume := by
  simp only [Fin.sum_univ_three]
  exact ((hf 0).fun_add (hf 1)).fun_add (hf 2)

private lemma integral_fin3_sum {f : Fin 3 → E3 → ℝ}
    (hf : ∀ ii, Integrable (f ii) volume) :
    ∫ xx, ∑ ii : Fin 3, f ii xx = ∑ ii : Fin 3, ∫ xx, f ii xx := by
  simp only [Fin.sum_univ_three]
  rw [integral_add ((hf 0).fun_add (hf 1)) (hf 2), integral_add (hf 0) (hf 1)]

private lemma tendsto_fin3_sum {f : Fin 3 → ℕ → ℝ} {a : Fin 3 → ℝ}
    (hf : ∀ ii, Tendsto (f ii) atTop (𝓝 (a ii))) :
    Tendsto (fun kk => ∑ ii : Fin 3, f ii kk) atTop (𝓝 (∑ ii : Fin 3, a ii)) := by
  simp only [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

private lemma ofReal_fin3_sum {a : Fin 3 → ℝ} (ha : ∀ ii, 0 ≤ a ii) :
    ENNReal.ofReal (∑ ii : Fin 3, a ii) = ∑ ii : Fin 3, ENNReal.ofReal (a ii) := by
  simp only [Fin.sum_univ_three]
  rw [ENNReal.ofReal_add (add_nonneg (ha 0) (ha 1)) (ha 2), ENNReal.ofReal_add (ha 0) (ha 1)]

private lemma fderiv_eq_zero_of_notMem_tsupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E3 → F} {x : E3} (hx : x ∉ tsupport f) :
    fderiv ℝ f x = 0 := by
  have h0 : f =ᶠ[𝓝 x] fun _ => (0 : F) :=
    Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) fun y hy => by
      by_contra h
      exact hy (subset_closure h)
  rw [h0.fderiv_eq]
  simp

private lemma hasCompactSupport_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E3 → F} (hcs : HasCompactSupport f) :
    HasCompactSupport (fderiv ℝ f) := by
  refine hcs.of_isClosed_subset isClosed_closure ?_
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra hx'
  exact hx (fderiv_eq_zero_of_notMem_tsupport hx')

private lemma hasCompactSupport_pderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E3 → F} (hcs : HasCompactSupport f) (v : E3) :
    HasCompactSupport (fun xx => fderiv ℝ f xx v) :=
  (hasCompactSupport_fderiv hcs).comp_left (g := fun L : E3 →L[ℝ] F => L v) (by simp)

private lemma hasCompactSupport_gradient {f : E3 → ℝ} (hcs : HasCompactSupport f) :
    HasCompactSupport (gradient f) := by
  refine hcs.of_isClosed_subset isClosed_closure ?_
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra hx'
  exact hx (by unfold gradient; rw [fderiv_eq_zero_of_notMem_tsupport hx', map_zero])

private lemma memLp_of_continuous_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {f : E3 → E} {p : ℝ≥0∞} (hf : Continuous f) (hcs : HasCompactSupport f) :
    MemLp f p volume := by
  have hind : (tsupport f).indicator f = f := by
    ext x
    by_cases hx : x ∈ tsupport f
    · simp [hx]
    · simp only [Set.indicator, hx, ↓reduceIte]
      symm
      by_contra h
      exact hx (subset_closure h)
  have hts : MeasurableSet (tsupport f) := isClosed_closure.measurableSet
  rw [← hind, memLp_indicator_iff_restrict hts.nullMeasurableSet]
  haveI : IsFiniteMeasure (volume.restrict (tsupport f)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcs.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' hts).2 (ae_of_all _ hC))

private lemma eLpNorm_two_sq_eq_ofReal_integral {E : Type*} [NormedAddCommGroup E]
    {f : E3 → E} (hf : MemLp f 2 volume) :
    (eLpNorm f 2 volume) ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num), eLpNorm']
  · have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    rw [ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ENNReal.ofReal_pow (norm_nonneg _)]
    simp
  · exact hf.aestronglyMeasurable

private lemma eLpNorm_two_toReal_sq {f : E3 → ℝ} (hf : MemLp f 2 volume) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∫ x, f x ^ 2 := by
  have h := congrArg ENNReal.toReal (eLpNorm_two_sq_eq_ofReal_integral hf)
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]

private lemma memLp_two_of_integrable_sq {f : E3 → ℝ}
    (hf : AEStronglyMeasurable f volume) (hsq : Integrable (fun x => f x ^ 2) volume) :
    MemLp f 2 volume :=
  (memLp_two_iff_integrable_sq hf).2 hsq

private lemma memLp_of_tendsto_eLpNorm_two {E : Type*} [NormedAddCommGroup E]
    {fn : ℕ → E3 → E} {f : E3 → E}
    (hf : AEStronglyMeasurable f volume)
    (hfn : ∀ kk, MemLp (fn kk) 2 volume)
    (hlim : Tendsto (fun kk => eLpNorm (fun xx => fn kk xx - f xx) 2 volume) atTop (𝓝 0)) :
    MemLp f 2 volume := by
  obtain ⟨kk, hkk⟩ := (hlim.eventually (Iio_mem_nhds (by simp : (0 : ℝ≥0∞) < ⊤))).exists
  have hdiff_meas : AEStronglyMeasurable (fun xx => fn kk xx - f xx) volume :=
    (hfn kk).aestronglyMeasurable.fun_sub hf
  have hlt : ∫⁻ x, ‖fn kk x - f x‖ₑ ^ (2 : ℝ) < ⊤ := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num), eLpNorm'] at hkk
    · have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2] at hkk
      have hpow := ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ 2) hkk.ne
      rw [← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one] at hpow
      exact hpow
    · exact hdiff_meas
  have hlint_eq : ∫⁻ x, ‖‖fn kk x - f x‖ ^ 2‖ₑ = ∫⁻ x, ‖fn kk x - f x‖ₑ ^ (2 : ℝ) := by
    refine lintegral_congr fun x => ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    simp [pow_two]
  have hfin : HasFiniteIntegral (fun x => ‖fn kk x - f x‖ ^ 2) volume := by
    rwa [HasFiniteIntegral, hlint_eq]
  have hint : Integrable (fun x => ‖fn kk x - f x‖ ^ 2) volume :=
    ⟨hdiff_meas.norm.pow 2, hfin⟩
  have hdiff : MemLp (fun xx => fn kk xx - f xx) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hdiff_meas).2 hint
  have hsub : MemLp (fn kk - fun xx => fn kk xx - f xx) 2 volume := (hfn kk).sub hdiff
  have heq : (fn kk - fun xx => fn kk xx - f xx) = f := by
    ext xx
    simp [Pi.sub_apply]
  rwa [heq] at hsub

private lemma tendsto_eLpNorm_two_toReal {E : Type*} [NormedAddCommGroup E]
    {fn : ℕ → E3 → E} {f : E3 → E}
    (hfn : ∀ kk, MemLp (fn kk) 2 volume) (hf : MemLp f 2 volume)
    (hlim : Tendsto (fun kk => eLpNorm (fun xx => fn kk xx - f xx) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun kk => (eLpNorm (fn kk) 2 volume).toReal) atTop (𝓝 (eLpNorm f 2 volume).toReal) := by
  have hlim_real : Tendsto (fun kk => (eLpNorm (fun xx => fn kk xx - f xx) 2 volume).toReal)
      atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rw [ENNReal.toReal_zero] at h
    exact h.congr fun _ => rfl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun kk => ?_) hlim_real
  have hdiff_ne : eLpNorm (fn kk - f) 2 volume ≠ ⊤ := ((hfn kk).sub hf).eLpNorm_lt_top.ne
  have h1 : eLpNorm (fn kk) 2 volume ≤ eLpNorm (fn kk - f) 2 volume + eLpNorm f 2 volume := by
    have := eLpNorm_add_le (f := fn kk - f) (g := f) (μ := volume) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rwa [sub_add_cancel] at this
  have h2 : eLpNorm f 2 volume ≤ eLpNorm (fn kk - f) 2 volume + eLpNorm (fn kk) 2 volume := by
    have := eLpNorm_add_le (f := f - fn kk) (g := fn kk) (μ := volume) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rwa [sub_add_cancel, ← neg_sub (fn kk) f, eLpNorm_neg] at this
  have h1' : (eLpNorm (fn kk) 2 volume).toReal ≤
      (eLpNorm (fn kk - f) 2 volume).toReal + (eLpNorm f 2 volume).toReal := by
    calc (eLpNorm (fn kk) 2 volume).toReal
        ≤ (eLpNorm (fn kk - f) 2 volume + eLpNorm f 2 volume).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hdiff_ne, hf.eLpNorm_lt_top.ne⟩) h1
      _ = (eLpNorm (fn kk - f) 2 volume).toReal + (eLpNorm f 2 volume).toReal :=
          ENNReal.toReal_add hdiff_ne hf.eLpNorm_lt_top.ne
  have h2' : (eLpNorm f 2 volume).toReal ≤
      (eLpNorm (fn kk - f) 2 volume).toReal + (eLpNorm (fn kk) 2 volume).toReal := by
    calc (eLpNorm f 2 volume).toReal
        ≤ (eLpNorm (fn kk - f) 2 volume + eLpNorm (fn kk) 2 volume).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hdiff_ne, (hfn kk).eLpNorm_lt_top.ne⟩) h2
      _ = (eLpNorm (fn kk - f) 2 volume).toReal + (eLpNorm (fn kk) 2 volume).toReal :=
          ENNReal.toReal_add hdiff_ne (hfn kk).eLpNorm_lt_top.ne
  have hsub_eq : (fun xx => fn kk xx - f xx) = fn kk - f := by ext xx; rfl
  rw [hsub_eq, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma integrable_mul_of_memLp_two {f g : E3 → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => f x * g x) volume := by
  refine ((hf.integrable_sq.fun_add hg.integrable_sq).div_const 2).mono'
    (hf.aestronglyMeasurable.fun_mul hg.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (f x - g x), sq_nonneg (f x + g x)]

private lemma abs_integral_mul_le_sqrt {f g : E3 → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |∫ x, f x * g x| ≤ Real.sqrt (∫ x, f x ^ 2) * Real.sqrt (∫ x, g x ^ 2) := by
  have hf2 : Integrable (fun x => f x ^ 2) volume := hf.integrable_sq
  have hg2 : Integrable (fun x => g x ^ 2) volume := hg.integrable_sq
  have hfg : Integrable (fun x => f x * g x) volume := integrable_mul_of_memLp_two hf hg
  set A := ∫ x, f x ^ 2
  set B := ∫ x, f x * g x
  set C := ∫ x, g x ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := fun t => by
    have h1 : (fun x => (t * f x - g x) ^ 2) =
        fun x => (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 := by
      ext x
      ring
    have h0 : 0 ≤ ∫ x, (t * f x - g x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hsub_int : Integrable (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) volume :=
      (show (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) =
        (fun x => t ^ 2 * f x ^ 2) - (fun x => 2 * t * (f x * g x)) by ext; rfl) ▸
        (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    rw [h1, integral_add hsub_int hg2,
      integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
    linarith
  have hB2 : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have h := hquad ((C + 1) / (2 * B))
        rw [hA0] at h
        have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hBne
        have hsimp : 2 * B * ((C + 1) / (2 * B)) = C + 1 := mul_div_cancel₀ (C + 1) h2B
        linarith
      rw [hB0, hA0]
      norm_num
    · have h := hquad (B / A)
      have h' : 0 ≤ (A * C - B ^ 2) / A := by
        have : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
          field_simp
          ring
        linarith
      have h'' := mul_nonneg hA h'
      rw [mul_div_cancel₀ _ hA0] at h''
      linarith
  calc |B| = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hB2
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

private lemma tendsto_integral_mul_of_tendsto_eLpNorm_two
    {an bn : ℕ → E3 → ℝ} {a b : E3 → ℝ}
    (han : ∀ kk, MemLp (an kk) 2 volume) (hbn : ∀ kk, MemLp (bn kk) 2 volume)
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume)
    (hlima : Tendsto (fun kk => eLpNorm (fun xx => an kk xx - a xx) 2 volume) atTop (𝓝 0))
    (hlimb : Tendsto (fun kk => eLpNorm (fun xx => bn kk xx - b xx) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun kk => ∫ xx, an kk xx * bn kk xx) atTop (𝓝 (∫ xx, a xx * b xx)) := by
  have hda : Tendsto (fun kk => (eLpNorm (fun xx => an kk xx - a xx) 2 volume).toReal)
      atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlima
    rw [ENNReal.toReal_zero] at h
    exact h.congr fun _ => rfl
  have hdb : Tendsto (fun kk => (eLpNorm (fun xx => bn kk xx - b xx) 2 volume).toReal)
      atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlimb
    rw [ENNReal.toReal_zero] at h
    exact h.congr fun _ => rfl
  have hbn_lim : Tendsto (fun kk => (eLpNorm (bn kk) 2 volume).toReal) atTop
      (𝓝 (eLpNorm b 2 volume).toReal) :=
    tendsto_eLpNorm_two_toReal hbn hb hlimb
  have hrhs_lim : Tendsto (fun kk =>
      (eLpNorm (fun xx => an kk xx - a xx) 2 volume).toReal * (eLpNorm (bn kk) 2 volume).toReal +
        (eLpNorm a 2 volume).toReal * (eLpNorm (fun xx => bn kk xx - b xx) 2 volume).toReal)
      atTop (𝓝 0) := by
    simpa using (hda.mul hbn_lim).add (tendsto_const_nhds.mul hdb)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun kk => ?_) hrhs_lim
  have hdiff_a : MemLp (fun xx => an kk xx - a xx) 2 volume :=
    (show (fun xx => an kk xx - a xx) = an kk - a by ext; rfl) ▸ (han kk).sub ha
  have hdiff_b : MemLp (fun xx => bn kk xx - b xx) 2 volume :=
    (show (fun xx => bn kk xx - b xx) = bn kk - b by ext; rfl) ▸ (hbn kk).sub hb
  have hsplit : (∫ xx, an kk xx * bn kk xx) - ∫ xx, a xx * b xx =
      (∫ xx, (an kk xx - a xx) * bn kk xx) + ∫ xx, a xx * (bn kk xx - b xx) := by
    rw [← integral_sub (integrable_mul_of_memLp_two (han kk) (hbn kk))
          (integrable_mul_of_memLp_two ha hb),
        ← integral_add (integrable_mul_of_memLp_two hdiff_a (hbn kk))
          (integrable_mul_of_memLp_two ha hdiff_b)]
    refine integral_congr_ae (ae_of_all _ fun xx => by ring)
  rw [hsplit, Real.norm_eq_abs]
  have hcs1 := abs_integral_mul_le_sqrt hdiff_a (hbn kk)
  have hcs2 := abs_integral_mul_le_sqrt ha hdiff_b
  rw [← eLpNorm_two_toReal_sq hdiff_a, ← eLpNorm_two_toReal_sq (hbn kk),
    Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_sq ENNReal.toReal_nonneg] at hcs1
  rw [← eLpNorm_two_toReal_sq ha, ← eLpNorm_two_toReal_sq hdiff_b,
    Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_sq ENNReal.toReal_nonneg] at hcs2
  exact (abs_add_le _ _).trans (add_le_add hcs1 hcs2)

private lemma gradient_component_eq_fderiv {vv : E3 → E3} (hv : ContDiff ℝ ∞ vv) (xx : E3)
    (ii jj : Fin 3) :
    gradient (fun yy => vv yy jj) xx ii = fderiv ℝ vv xx (basisVec ii) jj := by
  have hv_diff : DifferentiableAt ℝ vv xx :=
    (hv.of_le (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero xx
  have hproj : HasFDerivAt (fun yy => vv yy jj)
      ((EuclideanSpace.proj jj : E3 →L[ℝ] ℝ).comp (fderiv ℝ vv xx)) xx := by
    have h := (EuclideanSpace.proj jj : E3 →L[ℝ] ℝ).hasFDerivAt.comp xx hv_diff.hasFDerivAt
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hgrad := hproj.differentiableAt.hasGradientAt
  have hfderiv_eq : fderiv ℝ (fun yy => vv yy jj) xx =
      InnerProductSpace.toDual ℝ E3 (gradient (fun yy => vv yy jj) xx) :=
    (hasGradientAt_iff_hasFDerivAt.1 hgrad).fderiv
  have heval : fderiv ℝ (fun yy => vv yy jj) xx (basisVec ii) =
      fderiv ℝ vv xx (basisVec ii) jj := by
    rw [hproj.fderiv]
    rfl
  have hinner_real : ∀ a b : ℝ, inner ℝ a b = a * b := fun a b => by
    have h11 : inner ℝ (1 : ℝ) (1 : ℝ) = 1 := by
      rw [real_inner_self_eq_norm_sq]
      simp
    calc inner ℝ a b = inner ℝ (a • (1 : ℝ)) (b • (1 : ℝ)) := by simp
      _ = a * (b * inner ℝ (1 : ℝ) (1 : ℝ)) := by
        rw [real_inner_smul_left, real_inner_smul_right]
      _ = a * b := by rw [h11, mul_one]
  have hsingle : ∀ k : Fin 3,
      (EuclideanSpace.single ii (1 : ℝ)).ofLp k = if k = ii then (1 : ℝ) else 0 := fun k => by
    by_cases hk : k = ii <;>
      first
      | simp [hk, Pi.single_apply]
      | simp [hk, EuclideanSpace.single, Pi.single_apply]
  rw [← heval, hfderiv_eq]
  generalize gradient (fun yy => vv yy jj) xx = g
  simp [basisVec, PiLp.inner_apply, hinner_real, hsingle]

private lemma talenti_smooth_vec (hT : TalentiInequality) {vv : E3 → E3}
    (hv : ContDiff ℝ ∞ vv) (hcs : HasCompactSupport vv) :
    (eLpNorm vv 6 volume) ^ 2 ≤
      ENNReal.ofReal (sobolevS3 ^ 2) *
        ∑ ii : Fin 3, ∑ jj : Fin 3,
          (eLpNorm (fun xx => fderiv ℝ vv xx (basisVec ii) jj) 2 volume) ^ 2 := by
  let ff : Fin 3 → E3 → ℝ := fun jj xx => vv xx jj
  have hff_smooth : ∀ jj, ContDiff ℝ ∞ (ff jj) := fun jj => by
    have heq : ff jj = (⇑(EuclideanSpace.proj jj : E3 →L[ℝ] ℝ)) ∘ vv := by ext xx; rfl
    rw [heq]
    exact (EuclideanSpace.proj jj : E3 →L[ℝ] ℝ).contDiff.comp hv
  have hff1 : ∀ jj, ContDiff ℝ 1 (ff jj) := fun jj =>
    (hff_smooth jj).of_le (WithTop.coe_le_coe.2 le_top)
  have hff_cs : ∀ jj, HasCompactSupport (ff jj) := fun jj =>
    hcs.comp_left (g := fun y : E3 => y jj) rfl
  have hff6 : ∀ jj, MemLp (ff jj) 6 volume := fun jj =>
    memLp_of_continuous_hasCompactSupport (hff_smooth jj).continuous (hff_cs jj)
  have hgrad_memLp : ∀ jj, MemLp (gradient (ff jj)) 2 volume := fun jj =>
    memLp_of_continuous_hasCompactSupport (continuous_gradient (hff1 jj))
      (hasCompactSupport_gradient (hff_cs jj))
  have htal := talenti_family hT hff1 hff6 hgrad_memLp
  have hnorm_eq : (fun xx => Real.sqrt (∑ jj : Fin 3, ff jj xx ^ 2)) = fun xx => ‖vv xx‖ := by
    ext xx
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun jj _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq] at htal
  rw [eLpNorm_norm] at htal
  on_goal 2 => exact hv.continuous.aestronglyMeasurable
  have hrhs : ∀ jj : Fin 3,
      (eLpNorm (gradient (ff jj)) 2 volume) ^ 2 =
        ∑ ii : Fin 3, (eLpNorm (fun xx => fderiv ℝ vv xx (basisVec ii) jj) 2 volume) ^ 2 := by
    intro jj
    have hcomp_memLp : ∀ ii : Fin 3,
        MemLp (fun xx => fderiv ℝ vv xx (basisVec ii) jj) 2 volume := fun ii => by
      have heq : (fun xx => fderiv ℝ vv xx (basisVec ii) jj) =
          fun xx => gradient (ff jj) xx ii := by
        ext xx
        exact (gradient_component_eq_fderiv hv xx ii jj).symm
      rw [heq]
      exact memLp_of_continuous_hasCompactSupport
        ((EuclideanSpace.proj ii : E3 →L[ℝ] ℝ).continuous.comp (continuous_gradient (hff1 jj)))
        ((hasCompactSupport_gradient (hff_cs jj)).comp_left (g := fun y : E3 => y ii) rfl)
    rw [eLpNorm_two_sq_eq_ofReal_integral (hgrad_memLp jj)]
    have hpt : ∀ xx : E3, ‖gradient (ff jj) xx‖ ^ 2 =
        ∑ ii : Fin 3, (fderiv ℝ vv xx (basisVec ii) jj) ^ 2 := fun xx => by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun ii _ => ?_
      rw [Real.norm_eq_abs, sq_abs, gradient_component_eq_fderiv hv xx ii jj]
    simp_rw [hpt]
    rw [integral_fin3_sum (fun ii => (hcomp_memLp ii).integrable_sq),
      ofReal_fin3_sum (fun ii => integral_nonneg fun _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun ii _ => ?_
    rw [eLpNorm_two_sq_eq_ofReal_integral (hcomp_memLp ii)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun xx => ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
  simp_rw [hrhs] at htal
  rwa [Finset.sum_comm] at htal

private lemma integral_pderiv_eq_zero {h : E3 → ℝ} (hh : ContDiff ℝ 1 h)
    (hcs : HasCompactSupport h) (v : E3) :
    ∫ xx : E3, fderiv ℝ h xx v = 0 := by
  let tn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have htn_pos : ∀ n, 0 < tn n := fun n => by positivity
  have htn_le : ∀ n, tn n ≤ 1 := fun n => by
    dsimp only [tn]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let F : ℕ → E3 → ℝ := fun n xx => (h (xx + tn n • v) - h xx) / tn n
  have h_int : Integrable h volume := hh.continuous.integrable_of_hasCompactSupport hcs
  have hzero : ∀ n, ∫ xx, F n xx = 0 := fun n => by
    dsimp only [F]
    rw [integral_div, integral_sub (h_int.comp_add_right (tn n • v)) h_int,
      integral_add_right_eq_self, sub_self, zero_div]
  have hfd_cont : Continuous (fderiv ℝ h) := by
    have heq : fderiv ℝ h = (InnerProductSpace.toDual ℝ E3) ∘ (gradient h) := by
      ext xx w
      exact congrArg (fun L => L w)
        (hasGradientAt_iff_hasFDerivAt.1 ((hh.differentiable one_ne_zero xx).hasGradientAt)).fderiv
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E3).continuous.comp (continuous_gradient hh)
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuousOn hfd_cont.continuousOn
  let M' : ℝ := max M 0
  have hM'_bound : ∀ xx : E3, ‖fderiv ℝ h xx‖ ≤ M' := fun xx => by
    by_cases hx : xx ∈ tsupport h
    · exact (hM xx hx).trans (le_max_left M 0)
    · rw [fderiv_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right M 0
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : E3)
  let R' : ℝ := max R 0 + ‖v‖
  let B : Set E3 := Metric.closedBall (0 : E3) R'
  have hbound : ∀ n xx, ‖F n xx‖ ≤ B.indicator (fun _ => M' * ‖v‖) xx := fun n xx => by
    by_cases hxB : xx ∈ B
    · simp only [Set.indicator, hxB, ↓reduceIte]
      dsimp only [F]
      rw [norm_div, Real.norm_of_nonneg (htn_pos n).le]
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => hh.differentiable one_ne_zero y) (fun y _ => hM'_bound y)
        convex_univ (mem_univ xx) (mem_univ (xx + tn n • v))
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (htn_pos n).le] at hmvt
      rw [div_le_iff₀ (htn_pos n)]
      linarith
    · simp only [Set.indicator, hxB, ↓reduceIte]
      have hRlt : R' < ‖xx‖ := by
        simpa only [B, Metric.mem_closedBall, dist_zero_right, not_le] using hxB
      have h1 : xx ∉ tsupport h := fun hx => by
        have hle : ‖xx‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
        have : R ≤ R' := le_trans (le_max_left R 0) (le_add_of_nonneg_right (norm_nonneg v))
        linarith
      have h2 : xx + tn n • v ∉ tsupport h := fun hx => by
        have hle : ‖xx + tn n • v‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
        have htri : ‖xx‖ ≤ ‖xx + tn n • v‖ + ‖tn n • v‖ := by
          calc ‖xx‖ = ‖(xx + tn n • v) + -(tn n • v)‖ := by rw [add_neg_cancel_right]
            _ ≤ ‖xx + tn n • v‖ + ‖-(tn n • v)‖ := norm_add_le _ _
            _ = ‖xx + tn n • v‖ + ‖tn n • v‖ := by rw [norm_neg]
        have hsmul : ‖tn n • v‖ ≤ ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg (htn_pos n).le]
          exact mul_le_of_le_one_left (norm_nonneg v) (htn_le n)
        have hRmax : R ≤ max R 0 := le_max_left R 0
        linarith
      have hx0 : h xx = 0 := by
        by_contra hc
        exact h1 (subset_closure hc)
      have hx1 : h (xx + tn n • v) = 0 := by
        by_contra hc
        exact h2 (subset_closure hc)
      simp [F, hx0, hx1]
  have hbound_int : Integrable (B.indicator (fun _ => M' * ‖v‖)) volume := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet, integrableOn_const_iff]
    exact Or.inr measure_closedBall_lt_top
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n =>
    (((hh.continuous.comp (continuous_id.add continuous_const)).sub
      hh.continuous).div_const (tn n)).aestronglyMeasurable
  have htn_nhds : Tendsto tn atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n => ne_of_gt (htn_pos n))
  have hpt : ∀ xx, Tendsto (fun n => F n xx) atTop (𝓝 (fderiv ℝ h xx v)) := fun xx => by
    have hline : HasDerivAt (fun t : ℝ => xx + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xx
    have hcomp : HasDerivAt (h ∘ fun t : ℝ => xx + t • v) (fderiv ℝ h xx v) 0 := by
      have hfd : HasFDerivAt h (fderiv ℝ h xx) (xx + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]
        exact (hh.differentiable one_ne_zero xx).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hline
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hcomp).comp htn_nhds
    refine hslope.congr fun n => ?_
    simp [F, Function.comp_def, smul_eq_mul, inv_mul_eq_div]
  have hlim := tendsto_integral_of_dominated_convergence (B.indicator (fun _ => M' * ‖v‖))
    hF_meas hbound_int (fun n => ae_of_all _ (hbound n)) (ae_of_all _ hpt)
  simp_rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma integral_mul_pderiv_eq_neg {f g : E3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hcsf : HasCompactSupport f) (hcsg : HasCompactSupport g) (v : E3) :
    ∫ xx : E3, f xx * fderiv ℝ g xx v = - ∫ xx : E3, fderiv ℝ f xx v * g xx := by
  have hmul : ContDiff ℝ 1 (fun xx => f xx * g xx) := hf.mul hg
  have hmul_cs : HasCompactSupport (fun xx => f xx * g xx) := hcsf.mul_right
  have h0 := integral_pderiv_eq_zero hmul hmul_cs v
  have hprod : ∀ xx, fderiv ℝ (fun yy => f yy * g yy) xx v =
      f xx * fderiv ℝ g xx v + fderiv ℝ f xx v * g xx := fun xx => by
    have hdf := (hf.differentiable one_ne_zero xx).hasFDerivAt
    have hdg := (hg.differentiable one_ne_zero xx).hasFDerivAt
    have hdm := hdf.fun_mul hdg
    rw [hdm.fderiv]
    simp
    ring
  have hfd_f_cont : Continuous (fun xx => fderiv ℝ f xx v) := by
    have : (fun xx => fderiv ℝ f xx v) =
        fun xx => InnerProductSpace.toDual ℝ E3 (gradient f xx) v := by
      ext xx
      exact congrArg (fun L => L v)
        (hasGradientAt_iff_hasFDerivAt.1 ((hf.differentiable one_ne_zero xx).hasGradientAt)).fderiv
    rw [this]
    exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      ((InnerProductSpace.toDual ℝ E3).continuous.comp (continuous_gradient hf))
  have hfd_g_cont : Continuous (fun xx => fderiv ℝ g xx v) := by
    have : (fun xx => fderiv ℝ g xx v) =
        fun xx => InnerProductSpace.toDual ℝ E3 (gradient g xx) v := by
      ext xx
      exact congrArg (fun L => L v)
        (hasGradientAt_iff_hasFDerivAt.1 ((hg.differentiable one_ne_zero xx).hasGradientAt)).fderiv
    rw [this]
    exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      ((InnerProductSpace.toDual ℝ E3).continuous.comp (continuous_gradient hg))
  have hint1 : Integrable (fun xx => f xx * fderiv ℝ g xx v) volume :=
    (hf.continuous.mul hfd_g_cont).integrable_of_hasCompactSupport hcsf.mul_right
  have hint2 : Integrable (fun xx => fderiv ℝ f xx v * g xx) volume :=
    (hfd_f_cont.mul hg.continuous).integrable_of_hasCompactSupport hcsg.mul_left
  simp_rw [hprod] at h0
  rw [integral_add hint1 hint2] at h0
  linarith

private lemma pderiv_comm {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (xx u w : E3) :
    fderiv ℝ (fun yy => fderiv ℝ f yy w) xx u = fderiv ℝ (fun yy => fderiv ℝ f yy u) xx w := by
  have h1 : ∀ y, HasFDerivAt f (fderiv ℝ f y) y := fun y =>
    ((hf.of_le (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero y).hasFDerivAt
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf.fderiv_right (WithTop.coe_le_coe.2 (le_top : (1 + 1 : ℕ∞) ≤ ⊤))
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) xx) xx :=
    (hf'.differentiable one_ne_zero xx).hasFDerivAt
  have happly : ∀ z : E3,
      fderiv ℝ (fun yy => fderiv ℝ f yy z) xx =
        (ContinuousLinearMap.apply ℝ ℝ z).comp (fderiv ℝ (fderiv ℝ f) xx) := fun z =>
    ((ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp xx h2).fderiv
  rw [happly w, happly u]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact second_derivative_symmetric h1 h2 u w

private lemma integral_cross_pderiv_eq {vv : E3 → E3} (hv : ContDiff ℝ ∞ vv)
    (hcs : HasCompactSupport vv) (ii jj : Fin 3) :
    ∫ xx : E3, fderiv ℝ vv xx (basisVec ii) jj * fderiv ℝ vv xx (basisVec jj) ii =
      ∫ xx : E3, fderiv ℝ vv xx (basisVec ii) ii * fderiv ℝ vv xx (basisVec jj) jj := by
  let ui : E3 → ℝ := fun xx => vv xx ii
  let uj : E3 → ℝ := fun xx => vv xx jj
  have hui : ContDiff ℝ ∞ ui := by
    have heq : ui = (⇑(EuclideanSpace.proj ii : E3 →L[ℝ] ℝ)) ∘ vv := by ext xx; rfl
    rw [heq]
    exact (EuclideanSpace.proj ii : E3 →L[ℝ] ℝ).contDiff.comp hv
  have huj : ContDiff ℝ ∞ uj := by
    have heq : uj = (⇑(EuclideanSpace.proj jj : E3 →L[ℝ] ℝ)) ∘ vv := by ext xx; rfl
    rw [heq]
    exact (EuclideanSpace.proj jj : E3 →L[ℝ] ℝ).contDiff.comp hv
  have huj1 : ContDiff ℝ 1 uj := huj.of_le (WithTop.coe_le_coe.2 le_top)
  have hcsi : HasCompactSupport ui := hcs.comp_left (g := fun y : E3 => y ii) rfl
  have hcsj : HasCompactSupport uj := hcs.comp_left (g := fun y : E3 => y jj) rfl
  have hcomp_deriv : ∀ (kk : Fin 3) (v : E3) (xx : E3),
      fderiv ℝ vv xx v kk = fderiv ℝ (fun yy => vv yy kk) xx v := fun kk v xx => by
    have hdiff := (hv.of_le (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero xx
    have h := ((EuclideanSpace.proj kk : E3 →L[ℝ] ℝ).hasFDerivAt.comp xx hdiff.hasFDerivAt).fderiv
    have heq : (⇑(EuclideanSpace.proj kk : E3 →L[ℝ] ℝ)) ∘ vv = fun yy => vv yy kk := by ext yy; rfl
    rw [heq] at h
    exact (congrArg (fun L => L v) h).symm
  have hdi_ui : ContDiff ℝ 1 (fun xx => fderiv ℝ ui xx (basisVec ii)) :=
    (ContinuousLinearMap.apply ℝ ℝ (basisVec ii)).contDiff.comp
      (hui.fderiv_right (WithTop.coe_le_coe.2 (le_top : (1 + 1 : ℕ∞) ≤ ⊤)))
  have hdj_ui : ContDiff ℝ 1 (fun xx => fderiv ℝ ui xx (basisVec jj)) :=
    (ContinuousLinearMap.apply ℝ ℝ (basisVec jj)).contDiff.comp
      (hui.fderiv_right (WithTop.coe_le_coe.2 (le_top : (1 + 1 : ℕ∞) ≤ ⊤)))
  have hcs_di_ui : HasCompactSupport (fun xx => fderiv ℝ ui xx (basisVec ii)) :=
    hasCompactSupport_pderiv hcsi (basisVec ii)
  have hcs_dj_ui : HasCompactSupport (fun xx => fderiv ℝ ui xx (basisVec jj)) :=
    hasCompactSupport_pderiv hcsi (basisVec jj)
  have hibp1 := integral_mul_pderiv_eq_neg hdj_ui huj1 hcs_dj_ui hcsj (basisVec ii)
  have hibp2 := integral_mul_pderiv_eq_neg hdi_ui huj1 hcs_di_ui hcsj (basisVec jj)
  have hcomm : ∀ xx, fderiv ℝ (fun yy => fderiv ℝ ui yy (basisVec jj)) xx (basisVec ii) * uj xx =
      fderiv ℝ (fun yy => fderiv ℝ ui yy (basisVec ii)) xx (basisVec jj) * uj xx := fun xx => by
    rw [pderiv_comm hui xx (basisVec ii) (basisVec jj)]
  calc ∫ xx, fderiv ℝ vv xx (basisVec ii) jj * fderiv ℝ vv xx (basisVec jj) ii
      = ∫ xx, fderiv ℝ ui xx (basisVec jj) * fderiv ℝ uj xx (basisVec ii) := by
        refine integral_congr_ae (ae_of_all _ fun xx => ?_)
        dsimp only
        rw [hcomp_deriv jj (basisVec ii) xx, hcomp_deriv ii (basisVec jj) xx, mul_comm]
    _ = - ∫ xx, fderiv ℝ (fun yy => fderiv ℝ ui yy (basisVec jj)) xx (basisVec ii) * uj xx := hibp1
    _ = - ∫ xx, fderiv ℝ (fun yy => fderiv ℝ ui yy (basisVec ii)) xx (basisVec jj) * uj xx := by
        congr 1
        exact integral_congr_ae (ae_of_all _ hcomm)
    _ = ∫ xx, fderiv ℝ ui xx (basisVec ii) * fderiv ℝ uj xx (basisVec jj) := hibp2.symm
    _ = ∫ xx, fderiv ℝ vv xx (basisVec ii) ii * fderiv ℝ vv xx (basisVec jj) jj := by
        refine integral_congr_ae (ae_of_all _ fun xx => ?_)
        dsimp only
        rw [hcomp_deriv ii (basisVec ii) xx, hcomp_deriv jj (basisVec jj) xx]

private lemma ae_eq_zero_of_tendsto_eLpNorm_vanish {E : Type*} [NormedAddCommGroup E]
    {Om : Set E3} (hO : IsOpen Om) {ff : E3 → E} (hf : AEStronglyMeasurable ff volume)
    {fn : ℕ → E3 → E} (hfn : ∀ kk xx, xx ∉ Om → fn kk xx = 0)
    (hlim : Tendsto (fun kk => eLpNorm (fun xx => fn kk xx - ff xx) 2 volume) atTop (𝓝 0)) :
    ∀ᵐ xx, xx ∉ Om → ff xx = 0 := by
  have hle : ∀ kk, eLpNorm ff 2 (volume.restrict Omᶜ) ≤
      eLpNorm (fun xx => fn kk xx - ff xx) 2 volume := fun kk => by
    have h1 : eLpNorm ff 2 (volume.restrict Omᶜ) =
        eLpNorm (fun xx => fn kk xx - ff xx) 2 (volume.restrict Omᶜ) := by
      rw [← eLpNorm_neg]
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem hO.measurableSet.compl] with xx hx
      simp [hfn kk xx hx]
    rw [h1]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hzero : eLpNorm ff 2 (volume.restrict Omᶜ) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle) zero_le
  have hae : ff =ᵐ[volume.restrict Omᶜ] 0 := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num), eLpNorm'] at hzero
    · have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2, ENNReal.rpow_eq_zero_iff] at hzero
      have hlint : ∫⁻ x, ‖ff x‖ₑ ^ (2 : ℝ) ∂(volume.restrict Omᶜ) = 0 := by
        rcases hzero with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · norm_num at h
      have hmeas : AEMeasurable (fun x => ‖ff x‖ₑ ^ (2 : ℝ)) (volume.restrict Omᶜ) := by
        have h1 : AEMeasurable (fun x => ENNReal.ofReal (‖ff x‖ ^ 2)) (volume.restrict Omᶜ) :=
          ENNReal.continuous_ofReal.measurable.comp_aemeasurable
            (hf.restrict.norm.pow 2).aemeasurable
        convert h1 using 1
        ext x
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ENNReal.ofReal_pow (norm_nonneg _)]
        simp
      have h0 := (lintegral_eq_zero_iff' hmeas).1 hlint
      filter_upwards [h0] with x hx
      change ‖ff x‖ₑ ^ (2 : ℝ) = 0 at hx
      change ff x = 0
      rw [ENNReal.rpow_eq_zero_iff] at hx
      have h1 : ‖ff x‖ₑ = 0 := by
        rcases hx with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · norm_num at h
      simpa using h1
    · exact hf.restrict
  exact (ae_restrict_iff' hO.measurableSet.compl).1 hae

/-- **Korn–Sobolev inequality** for incompressible fields in `H¹₀(Ω; ℝ³)`:
`‖u‖_{L⁶} ≤ √2 S₃ ‖S(u)‖_{L²}`. -/
theorem noSlip_korn_sobolev (hT : TalentiInequality) {Om : Set E3} {uu : E3 → E3} {GG : GradField}
    (hu : IsNoSlip Om uu GG) (hdiv : ∀ᵐ xx, ∑ ii, GG xx ii ii = 0) :
    eLpNorm uu 6 volume
      ≤ ENNReal.ofReal (Real.sqrt 2 * sobolevS3) * eLpNorm (strainNorm GG) 2 volume := by
  rcases hu with ⟨hu_meas, hG_meas, un, hun, hu_lim, hG_lim⟩
  let d : ℕ → Fin 3 → Fin 3 → E3 → ℝ := fun kk ii jj xx => fderiv ℝ (un kk) xx (basisVec ii) jj
  have hd_memLp : ∀ kk ii jj, MemLp (d kk ii jj) 2 volume := fun kk ii jj => by
    have hff1 : ContDiff ℝ 1 (fun yy => un kk yy jj) := by
      have heq : (fun yy => un kk yy jj) = (⇑(EuclideanSpace.proj jj : E3 →L[ℝ] ℝ)) ∘ un kk := by
        ext yy; rfl
      rw [heq]
      exact ((EuclideanSpace.proj jj : E3 →L[ℝ] ℝ).contDiff.comp (hun kk).1).of_le
        (WithTop.coe_le_coe.2 le_top)
    have hff_cs : HasCompactSupport (fun yy => un kk yy jj) :=
      (hun kk).2.1.comp_left (g := fun y : E3 => y jj) rfl
    have heq : d kk ii jj = fun xx => gradient (fun yy => un kk yy jj) xx ii := by
      ext xx
      exact (gradient_component_eq_fderiv (hun kk).1 xx ii jj).symm
    rw [heq]
    exact memLp_of_continuous_hasCompactSupport
      ((EuclideanSpace.proj ii : E3 →L[ℝ] ℝ).continuous.comp (continuous_gradient hff1))
      ((hasCompactSupport_gradient hff_cs).comp_left (g := fun y : E3 => y ii) rfl)
  have hG_memLp : ∀ ii jj, MemLp (fun xx => GG xx ii jj) 2 volume := fun ii jj =>
    memLp_of_tendsto_eLpNorm_two (hG_meas ii jj) (fun kk => hd_memLp kk ii jj) (hG_lim ii jj)
  have hS_ij : ∀ ii jj, MemLp (fun xx => (GG xx ii jj + GG xx jj ii) / 2) 2 volume := fun ii jj => by
    have h1 : MemLp ((1 / 2 : ℝ) • ((fun xx => GG xx ii jj) + (fun xx => GG xx jj ii))) 2 volume :=
      ((hG_memLp ii jj).add (hG_memLp jj ii)).const_smul (1 / 2 : ℝ)
    convert h1 using 1
    ext xx
    simp [Pi.add_apply, Pi.smul_apply]
    ring
  have hSsq_int :
      Integrable (fun xx => ∑ ii : Fin 3, ∑ jj : Fin 3, ((GG xx ii jj + GG xx jj ii) / 2) ^ 2)
        volume :=
    integrable_fin3_sum fun ii => integrable_fin3_sum fun jj => (hS_ij ii jj).integrable_sq
  have hstrain_sq : ∀ xx, strainNorm GG xx ^ 2 =
      ∑ ii : Fin 3, ∑ jj : Fin 3, ((GG xx ii jj + GG xx jj ii) / 2) ^ 2 := fun xx =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hstrain_meas : AEStronglyMeasurable (strainNorm GG) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hSsq_int.aestronglyMeasurable
  have hstrain_memLp : MemLp (strainNorm GG) 2 volume :=
    memLp_two_of_integrable_sq hstrain_meas (by simpa only [hstrain_sq] using hSsq_int)
  have hcross_eq : ∀ ii jj,
      ∫ xx, GG xx ii jj * GG xx jj ii = ∫ xx, GG xx ii ii * GG xx jj jj := fun ii jj => by
    have hlim1 := tendsto_integral_mul_of_tendsto_eLpNorm_two
      (fun kk => hd_memLp kk ii jj) (fun kk => hd_memLp kk jj ii)
      (hG_memLp ii jj) (hG_memLp jj ii) (hG_lim ii jj) (hG_lim jj ii)
    have hlim2 := tendsto_integral_mul_of_tendsto_eLpNorm_two
      (fun kk => hd_memLp kk ii ii) (fun kk => hd_memLp kk jj jj)
      (hG_memLp ii ii) (hG_memLp jj jj) (hG_lim ii ii) (hG_lim jj jj)
    have heq_n : ∀ kk, ∫ xx, d kk ii jj xx * d kk jj ii xx =
        ∫ xx, d kk ii ii xx * d kk jj jj xx := fun kk =>
      integral_cross_pderiv_eq (hun kk).1 (hun kk).2.1 ii jj
    simp_rw [heq_n] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  have hcross_zero : ∑ ii : Fin 3, ∑ jj : Fin 3, ∫ xx, GG xx ii jj * GG xx jj ii = 0 := by
    calc ∑ ii : Fin 3, ∑ jj : Fin 3, ∫ xx, GG xx ii jj * GG xx jj ii
        = ∑ ii : Fin 3, ∑ jj : Fin 3, ∫ xx, GG xx ii ii * GG xx jj jj :=
          Finset.sum_congr rfl fun ii _ => Finset.sum_congr rfl fun jj _ => hcross_eq ii jj
      _ = ∑ ii : Fin 3, ∫ xx, ∑ jj : Fin 3, GG xx ii ii * GG xx jj jj :=
          Finset.sum_congr rfl fun ii _ =>
            (integral_fin3_sum (fun jj =>
              integrable_mul_of_memLp_two (hG_memLp ii ii) (hG_memLp jj jj))).symm
      _ = ∫ xx, ∑ ii : Fin 3, ∑ jj : Fin 3, GG xx ii ii * GG xx jj jj :=
          (integral_fin3_sum (fun ii => integrable_fin3_sum (fun jj =>
            integrable_mul_of_memLp_two (hG_memLp ii ii) (hG_memLp jj jj)))).symm
      _ = ∫ xx, (∑ ii : Fin 3, GG xx ii ii) ^ 2 := by
          refine integral_congr_ae (ae_of_all _ fun xx => ?_)
          simp only [Fin.sum_univ_three]
          ring
      _ = ∫ xx : E3, (0 : ℝ) := by
          refine integral_congr_ae ?_
          filter_upwards [hdiv] with xx hxx
          rw [hxx]
          ring
      _ = 0 := by simp
  have hkorn_int : ∑ ii : Fin 3, ∑ jj : Fin 3, ∫ xx, GG xx ii jj ^ 2 =
      2 * ∫ xx, strainNorm GG xx ^ 2 := by
    have hpt : ∀ xx, 2 * strainNorm GG xx ^ 2 =
        (∑ ii : Fin 3, ∑ jj : Fin 3, GG xx ii jj ^ 2) +
          (∑ ii : Fin 3, ∑ jj : Fin 3, GG xx ii jj * GG xx jj ii) := fun xx => by
      rw [hstrain_sq xx]
      simp only [Fin.sum_univ_three]
      ring
    have hsq_int : Integrable (fun xx => ∑ ii : Fin 3, ∑ jj : Fin 3, GG xx ii jj ^ 2) volume :=
      integrable_fin3_sum fun ii => integrable_fin3_sum fun jj => (hG_memLp ii jj).integrable_sq
    have hcr_int :
        Integrable (fun xx => ∑ ii : Fin 3, ∑ jj : Fin 3, GG xx ii jj * GG xx jj ii) volume :=
      integrable_fin3_sum fun ii => integrable_fin3_sum fun jj =>
        integrable_mul_of_memLp_two (hG_memLp ii jj) (hG_memLp jj ii)
    have h2int : 2 * ∫ xx, strainNorm GG xx ^ 2 =
        (∑ ii : Fin 3, ∑ jj : Fin 3, ∫ xx, GG xx ii jj ^ 2) +
          (∑ ii : Fin 3, ∑ jj : Fin 3, ∫ xx, GG xx ii jj * GG xx jj ii) := by
      calc 2 * ∫ xx, strainNorm GG xx ^ 2
          = ∫ xx, 2 * strainNorm GG xx ^ 2 := (integral_const_mul 2 _).symm
        _ = ∫ xx, ((∑ ii : Fin 3, ∑ jj : Fin 3, GG xx ii jj ^ 2) +
              (∑ ii : Fin 3, ∑ jj : Fin 3, GG xx ii jj * GG xx jj ii)) :=
            integral_congr_ae (ae_of_all _ hpt)
        _ = (∫ xx, ∑ ii : Fin 3, ∑ jj : Fin 3, GG xx ii jj ^ 2) +
              (∫ xx, ∑ ii : Fin 3, ∑ jj : Fin 3, GG xx ii jj * GG xx jj ii) :=
            integral_add hsq_int hcr_int
        _ = (∑ ii : Fin 3, ∑ jj : Fin 3, ∫ xx, GG xx ii jj ^ 2) +
              (∑ ii : Fin 3, ∑ jj : Fin 3, ∫ xx, GG xx ii jj * GG xx jj ii) := by
            congr 1
            · rw [integral_fin3_sum fun ii => integrable_fin3_sum fun jj =>
                  (hG_memLp ii jj).integrable_sq]
              exact Finset.sum_congr rfl fun ii _ =>
                integral_fin3_sum fun jj => (hG_memLp ii jj).integrable_sq
            · rw [integral_fin3_sum fun ii => integrable_fin3_sum fun jj =>
                  integrable_mul_of_memLp_two (hG_memLp ii jj) (hG_memLp jj ii)]
              exact Finset.sum_congr rfl fun ii _ =>
                integral_fin3_sum fun jj =>
                  integrable_mul_of_memLp_two (hG_memLp ii jj) (hG_memLp jj ii)
    linarith
  let S : ℕ → ℝ := fun kk =>
    sobolevS3 ^ 2 * ∑ ii : Fin 3, ∑ jj : Fin 3, (eLpNorm (d kk ii jj) 2 volume).toReal ^ 2
  let S_lim : ℝ :=
    sobolevS3 ^ 2 * ∑ ii : Fin 3, ∑ jj : Fin 3,
      (eLpNorm (fun xx => GG xx ii jj) 2 volume).toReal ^ 2
  have hS_nonneg : ∀ kk, 0 ≤ S kk := fun kk =>
    mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hle_un : ∀ kk, eLpNorm (un kk) 6 volume ≤ ENNReal.ofReal (Real.sqrt (S kk)) := fun kk => by
    refine le_of_sq_le_sq_ennreal ?_
    calc (eLpNorm (un kk) 6 volume) ^ 2
        ≤ ENNReal.ofReal (sobolevS3 ^ 2) *
            ∑ ii : Fin 3, ∑ jj : Fin 3, (eLpNorm (d kk ii jj) 2 volume) ^ 2 :=
          talenti_smooth_vec hT (hun kk).1 (hun kk).2.1
      _ = ENNReal.ofReal (S kk) := by
          dsimp only [S]
          rw [ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1
          rw [ofReal_fin3_sum fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
          refine Finset.sum_congr rfl fun ii _ => ?_
          rw [ofReal_fin3_sum fun _ => sq_nonneg _]
          refine Finset.sum_congr rfl fun jj _ => ?_
          rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (hd_memLp kk ii jj).eLpNorm_lt_top.ne]
      _ = (ENNReal.ofReal (Real.sqrt (S kk))) ^ 2 := by
          rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hS_nonneg kk)]
  have hS_lim : Tendsto S atTop (𝓝 S_lim) :=
    tendsto_const_nhds.mul
      (tendsto_fin3_sum fun ii => tendsto_fin3_sum fun jj =>
        (tendsto_eLpNorm_two_toReal (fun kk => hd_memLp kk ii jj)
          (hG_memLp ii jj) (hG_lim ii jj)).pow 2)
  have hu_lim' : Tendsto (fun kk => eLpNorm (un kk - uu) 2 volume) atTop (𝓝 0) :=
    hu_lim.congr fun kk => by
      have hsub : (fun xx => un kk xx - uu xx) = un kk - uu := by ext xx; rfl
      rw [hsub]
  have hmeas_lim : TendstoInMeasure volume un atTop uu :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hu_lim'
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_lim.exists_seq_tendsto_ae
  have hfatou : eLpNorm uu 6 volume ≤ liminf (fun n => eLpNorm (un (ns n)) 6 volume) atTop :=
    MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun n => (hun (ns n)).1.continuous.aestronglyMeasurable) uu hu_meas hns_ae
  have hle_liminf : liminf (fun n => eLpNorm (un (ns n)) 6 volume) atTop ≤
      liminf (fun n => ENNReal.ofReal (Real.sqrt (S (ns n)))) atTop :=
    Filter.liminf_le_liminf (Eventually.of_forall fun n => hle_un (ns n))
  have hlim_eq : liminf (fun n => ENNReal.ofReal (Real.sqrt (S (ns n)))) atTop =
      ENNReal.ofReal (Real.sqrt S_lim) :=
    (((ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_sqrt.tendsto _).comp (hS_lim.comp hns_mono.tendsto_atTop))).congr
        fun _ => rfl).liminf_eq
  have hsobolev_nonneg : 0 ≤ sobolevS3 := by
    unfold sobolevS3
    positivity
  have hS_lim_eq : S_lim =
      (Real.sqrt 2 * sobolevS3 * (eLpNorm (strainNorm GG) 2 volume).toReal) ^ 2 := by
    have hG_norm_sq : ∀ ii jj,
        (eLpNorm (fun xx => GG xx ii jj) 2 volume).toReal ^ 2 = ∫ xx, GG xx ii jj ^ 2 :=
      fun ii jj => eLpNorm_two_toReal_sq (hG_memLp ii jj)
    have hstrain_norm_sq :
        (eLpNorm (strainNorm GG) 2 volume).toReal ^ 2 = ∫ xx, strainNorm GG xx ^ 2 :=
      eLpNorm_two_toReal_sq hstrain_memLp
    dsimp only [S_lim]
    simp_rw [hG_norm_sq]
    rw [hkorn_int, ← hstrain_norm_sq]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc sobolevS3 ^ 2 * (2 * (eLpNorm (strainNorm GG) 2 volume).toReal ^ 2)
        = sobolevS3 ^ 2 * (Real.sqrt 2 ^ 2 * (eLpNorm (strainNorm GG) 2 volume).toReal ^ 2) := by
          rw [hsq2]
      _ = (Real.sqrt 2 * sobolevS3 * (eLpNorm (strainNorm GG) 2 volume).toReal) ^ 2 := by ring
  have hfinal : ENNReal.ofReal (Real.sqrt S_lim) =
      ENNReal.ofReal (Real.sqrt 2 * sobolevS3) * eLpNorm (strainNorm GG) 2 volume := by
    rw [hS_lim_eq,
      Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hsobolev_nonneg)
        ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) hsobolev_nonneg),
      ENNReal.ofReal_toReal hstrain_memLp.eLpNorm_lt_top.ne]
  calc eLpNorm uu 6 volume
      ≤ liminf (fun n => eLpNorm (un (ns n)) 6 volume) atTop := hfatou
    _ ≤ liminf (fun n => ENNReal.ofReal (Real.sqrt (S (ns n)))) atTop := hle_liminf
    _ = ENNReal.ofReal (Real.sqrt S_lim) := hlim_eq
    _ = ENNReal.ofReal (Real.sqrt 2 * sobolevS3) * eLpNorm (strainNorm GG) 2 volume := hfinal

/-- A field with the no-slip condition and its gradient vanish almost everywhere outside `Ω`. -/
theorem noSlip_ae_eq_zero {Om : Set E3} (hO : IsOpen Om) {uu : E3 → E3} {GG : GradField}
    (hu : IsNoSlip Om uu GG) : ∀ᵐ xx, xx ∉ Om → uu xx = 0 ∧ ∀ ii jj, GG xx ii jj = 0 := by
  rcases hu with ⟨hu_meas, hG_meas, un, hun, hu_lim, hG_lim⟩
  have hu0 : ∀ᵐ xx, xx ∉ Om → uu xx = 0 :=
    ae_eq_zero_of_tendsto_eLpNorm_vanish hO hu_meas
      (fun kk xx hx => by
        by_contra h
        exact hx ((hun kk).2.2 (subset_closure h)))
      hu_lim
  have hG0 : ∀ ii jj, ∀ᵐ xx, xx ∉ Om → GG xx ii jj = 0 := fun ii jj =>
    ae_eq_zero_of_tendsto_eLpNorm_vanish hO (hG_meas ii jj)
      (fun kk xx hx => by
        have hx' : xx ∉ tsupport (un kk) := fun h => hx ((hun kk).2.2 h)
        rw [fderiv_eq_zero_of_notMem_tsupport hx']
        simp)
      (hG_lim ii jj)
  have hG0' : ∀ᵐ xx, ∀ ii jj, xx ∉ Om → GG xx ii jj = 0 :=
    ae_all_iff.2 fun ii => ae_all_iff.2 fun jj => hG0 ii jj
  filter_upwards [hu0, hG0'] with xx h1 h2 hx using ⟨h1 hx, fun ii jj => h2 ii jj hx⟩

end DynamoLaws
