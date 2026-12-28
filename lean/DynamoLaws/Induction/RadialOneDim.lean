-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Defs

/-!
# One-dimensional inequalities behind the radial eigenvalue
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Gradient ENNReal

private lemma cont_of_hasDerivWithinAt {ff df : ℝ → ℝ}
    (hf : ∀ rr, 0 ≤ rr → HasDerivWithinAt ff (df rr) (Ici 0) rr) :
    ContinuousOn ff (Ici 0) :=
  fun rr hr => (hf rr hr).continuousWithinAt

private lemma hasDerivAt_of_pos {ff df : ℝ → ℝ}
    (hf : ∀ rr, 0 ≤ rr → HasDerivWithinAt ff (df rr) (Ici 0) rr)
    {rr : ℝ} (hr : 0 < rr) : HasDerivAt ff (df rr) rr :=
  (hf rr hr.le).hasDerivAt (Ici_mem_nhds hr)

private lemma intervalIntegrable_of_continuousOn {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) : IntervalIntegrable g volume a b := by
  apply ContinuousOn.intervalIntegrable
  rwa [uIcc_of_le hab]

private lemma setIntegral_Ioi_eq_Ioc_add_Ioi {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntegrableOn g (Ioi a)) :
    ∫ x in Ioi a, g x = (∫ x in Ioc a b, g x) + ∫ x in Ioi b, g x := by
  have hU : Ioi a = Ioc a b ∪ Ioi b := by
    ext x
    simp only [mem_union, mem_Ioi, mem_Ioc]
    constructor
    · intro hx
      by_cases hxb : x ≤ b
      · exact Or.inl ⟨hx, hxb⟩
      · exact Or.inr (lt_of_not_ge hxb)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact lt_of_le_of_lt hab hx
  have hD : Disjoint (Ioc a b) (Ioi b) :=
    Set.disjoint_left.2 fun x hx1 hx2 => not_lt.2 hx1.2 hx2
  have h1 : IntegrableOn g (Ioc a b) := hg.mono_set fun x hx => hx.1
  have h2 : IntegrableOn g (Ioi b) := hg.mono_set fun x hx => lt_of_le_of_lt hab hx
  rw [hU, setIntegral_union hD measurableSet_Ioi h1 h2]

private lemma setIntegral_Ioc_le_Ioi {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntegrableOn g (Ioi a)) (hnn : ∀ x ∈ Ioi a, 0 ≤ g x) :
    ∫ x in Ioc a b, g x ≤ ∫ x in Ioi a, g x := by
  rw [setIntegral_Ioi_eq_Ioc_add_Ioi hab hg]
  have h0 : 0 ≤ ∫ x in Ioi b, g x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx => hnn x (lt_of_le_of_lt hab hx)
  linarith

private lemma setIntegral_Ioc_le_of_nonneg {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hg : IntegrableOn g (Ioc a c)) (hnn : ∀ x ∈ Ioc a c, 0 ≤ g x) :
    ∫ x in Ioc b c, g x ≤ ∫ x in Ioc a c, g x := by
  have hU : Ioc a c = Ioc a b ∪ Ioc b c := by
    ext x
    simp only [mem_union, mem_Ioc]
    constructor
    · intro hx
      by_cases hxb : x ≤ b
      · exact Or.inl ⟨hx.1, hxb⟩
      · exact Or.inr ⟨lt_of_not_ge hxb, hx.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, le_trans h2 hbc⟩
      · exact ⟨lt_of_le_of_lt hab h1, h2⟩
  have hD : Disjoint (Ioc a b) (Ioc b c) :=
    Set.disjoint_left.2 fun x hx1 hx2 => not_lt.2 hx1.2 hx2.1
  have h1 : IntegrableOn g (Ioc a b) := hg.mono_set fun x hx => ⟨hx.1, le_trans hx.2 hbc⟩
  have h2 : IntegrableOn g (Ioc b c) := hg.mono_set fun x hx => ⟨lt_of_le_of_lt hab hx.1, hx.2⟩
  rw [hU, setIntegral_union hD measurableSet_Ioc h1 h2]
  have h0 : 0 ≤ ∫ x in Ioc a b, g x :=
    setIntegral_nonneg measurableSet_Ioc fun x hx => hnn x ⟨hx.1, le_trans hx.2 hbc⟩
  linarith

private lemma hasDerivAt_sq_of_hasDerivAt {g : ℝ → ℝ} {g' r : ℝ}
    (hg : HasDerivAt g g' r) : HasDerivAt (fun x => g x ^ 2) (2 * g r * g') r := by
  have h1 : HasDerivAt (fun x => g x * g x) (g' * g r + g r * g') r := hg.fun_mul hg
  have hfun : (fun x => g x ^ 2) = (fun x => g x * g x) := by ext x; ring
  have hval : g' * g r + g r * g' = 2 * g r * g' := by ring
  rw [hfun, ← hval]
  exact h1

private lemma hasDerivAt_mul_ff_sq {ff df : ℝ → ℝ}
    (hf : ∀ rr, 0 ≤ rr → HasDerivWithinAt ff (df rr) (Ici 0) rr)
    {rr : ℝ} (hr : 0 < rr) :
    HasDerivAt (fun x => x * ff x ^ 2) (ff rr ^ 2 + 2 * rr * ff rr * df rr) rr := by
  have hff := hasDerivAt_of_pos hf hr
  have hsq := hasDerivAt_sq_of_hasDerivAt hff
  have h1 := (hasDerivAt_id' rr).fun_mul hsq
  have hval : 1 * ff rr ^ 2 + rr * (2 * ff rr * df rr) = ff rr ^ 2 + 2 * rr * ff rr * df rr := by
    ring
  rw [← hval]
  exact h1

private lemma exterior_bound {ff df : ℝ → ℝ}
    (hf : ∀ rr, 0 ≤ rr → HasDerivWithinAt ff (df rr) (Ici 0) rr)
    (hc : ContinuousOn df (Ici 0))
    (hi : IntegrableOn (fun rr => rr ^ 2 * df rr ^ 2 + 2 * ff rr ^ 2) (Ioi 0)) :
    2 * ff 1 ^ 2 ≤ ∫ rr in Ioi (1 : ℝ), (rr ^ 2 * df rr ^ 2 + 2 * ff rr ^ 2) := by
  have hfc : ContinuousOn ff (Ici 0) := cont_of_hasDerivWithinAt hf
  set G : ℝ → ℝ := fun rr => rr ^ 2 * df rr ^ 2 + 2 * ff rr ^ 2
  have hi1 : IntegrableOn G (Ioi 1) := hi.mono_set fun x hx => lt_trans zero_lt_one hx
  have hGnn : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ G x := fun x _ => by dsimp only [G]; positivity
  have hGcont : ContinuousOn G (Ici 0) :=
    ((continuousOn_id.pow 2).mul (hc.pow 2)).add (continuousOn_const.mul (hfc.pow 2))
  have hTbound : ∀ T : ℝ, 1 ≤ T → 2 * ff 1 ^ 2 - 2 * T * ff T ^ 2 ≤ ∫ rr in Ioi (1 : ℝ), G rr := by
    intro T hT
    have hsub : Icc (1 : ℝ) T ⊆ Ici 0 := fun x hx => le_trans zero_le_one hx.1
    have hfI := hfc.mono hsub
    have hdI := hc.mono hsub
    have hFcont : ContinuousOn (fun x => (-2 : ℝ) * (x * ff x ^ 2)) (Icc 1 T) :=
      continuousOn_const.mul (continuousOn_id.mul (hfI.pow 2))
    have hF'cont : ContinuousOn (fun x => (-2 : ℝ) * (ff x ^ 2 + 2 * x * ff x * df x)) (Icc 1 T) :=
      continuousOn_const.mul
        ((hfI.pow 2).add (((continuousOn_const.mul continuousOn_id).mul hfI).mul hdI))
    have hFderiv : ∀ x ∈ Ioo (1 : ℝ) T,
        HasDerivAt (fun y => (-2 : ℝ) * (y * ff y ^ 2))
          ((-2 : ℝ) * (ff x ^ 2 + 2 * x * ff x * df x)) x := by
      intro x hx
      exact (hasDerivAt_mul_ff_sq hf (lt_trans zero_lt_one hx.1)).const_mul (-2)
    have hftc : ∫ x in (1 : ℝ)..T, (-2 : ℝ) * (ff x ^ 2 + 2 * x * ff x * df x)
        = (-2 : ℝ) * (T * ff T ^ 2) - (-2 : ℝ) * (1 * ff 1 ^ 2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hFcont hFderiv
        (intervalIntegrable_of_continuousOn hT hF'cont)
    have hmono : ∫ x in (1 : ℝ)..T, (-2 : ℝ) * (ff x ^ 2 + 2 * x * ff x * df x)
        ≤ ∫ x in (1 : ℝ)..T, G x := by
      refine intervalIntegral.integral_mono_on hT
        (intervalIntegrable_of_continuousOn hT hF'cont)
        (intervalIntegrable_of_continuousOn hT (hGcont.mono hsub)) ?_
      intro x _
      dsimp only [G]
      nlinarith [sq_nonneg (x * df x + 2 * ff x)]
    have hle : ∫ x in (1 : ℝ)..T, G x ≤ ∫ rr in Ioi (1 : ℝ), G rr := by
      rw [intervalIntegral.integral_of_le hT]
      exact setIntegral_Ioc_le_Ioi hT hi1 hGnn
    linarith
  by_contra hnot
  set I : ℝ := ∫ rr in Ioi (1 : ℝ), G rr
  have hlt : I < 2 * ff 1 ^ 2 := not_le.1 hnot
  set δ : ℝ := 2 * ff 1 ^ 2 - I
  have hδ : 0 < δ := sub_pos.2 hlt
  have hδne : δ ≠ 0 := ne_of_gt hδ
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi hGnn
  set R : ℝ := Real.exp (I / δ + 1)
  have hR : 1 ≤ R := Real.one_le_exp (by positivity)
  have hsubR : Icc (1 : ℝ) R ⊆ Ici 0 := fun x hx => le_trans zero_le_one hx.1
  have hlogCont : ContinuousOn (fun x => δ * Real.log x) (Icc 1 R) :=
    continuousOn_const.mul
      (Real.continuousOn_log.mono fun x hx =>
        Set.mem_compl_singleton_iff.2 (ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)))
  have hdivCont : ContinuousOn (fun x => δ / x) (Icc 1 R) :=
    continuousOn_const.div continuousOn_id fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)
  have hlogDeriv : ∀ x ∈ Ioo (1 : ℝ) R, HasDerivAt (fun y => δ * Real.log y) (δ / x) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx.1)
    have h1 : HasDerivAt (fun y => δ * Real.log y) (δ * x⁻¹) x :=
      (Real.hasDerivAt_log hx0).const_mul δ
    rwa [← div_eq_mul_inv] at h1
  have hftcLog : ∫ x in (1 : ℝ)..R, δ / x = δ * Real.log R - δ * Real.log 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hlogCont hlogDeriv
      (intervalIntegrable_of_continuousOn hR hdivCont)
  have hlogVal : δ * Real.log R - δ * Real.log 1 = I + δ := by
    simp only [R, Real.log_exp, Real.log_one, mul_zero, sub_zero]
    field_simp <;> ring
  have hmonoLog : ∫ x in (1 : ℝ)..R, δ / x ≤ ∫ x in (1 : ℝ)..R, G x := by
    refine intervalIntegral.integral_mono_on hR
      (intervalIntegrable_of_continuousOn hR hdivCont)
      (intervalIntegrable_of_continuousOn hR (hGcont.mono hsubR)) ?_
    intro x hx
    have hx1 : 1 ≤ x := hx.1
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hxb := hTbound x hx1
    have h1 : δ ≤ 2 * x * ff x ^ 2 := by linarith
    have h2 : δ / x ≤ 2 * ff x ^ 2 := (div_le_iff₀ hxpos).2 (by linarith)
    have h3 : 2 * ff x ^ 2 ≤ G x := by
      dsimp only [G]
      nlinarith [sq_nonneg (x * df x)]
    linarith
  have hleR : ∫ x in (1 : ℝ)..R, G x ≤ I := by
    rw [intervalIntegral.integral_of_le hR]
    exact setIntegral_Ioc_le_Ioi hR hi1 hGnn
  linarith

private lemma sin_sub_mul_cos_pos {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    0 < Real.sin t - t * Real.cos t := by
  let g : ℝ → ℝ := fun s => Real.sin s - s * Real.cos s
  have hgderiv : ∀ s : ℝ, HasDerivAt g (s * Real.sin s) s := by
    intro s
    have h1 : HasDerivAt (fun x => x * Real.cos x) (1 * Real.cos s + s * (-Real.sin s)) s :=
      (hasDerivAt_id' s).fun_mul (Real.hasDerivAt_cos s)
    have h2 : HasDerivAt g (Real.cos s - (1 * Real.cos s + s * (-Real.sin s))) s :=
      (Real.hasDerivAt_sin s).fun_sub h1
    have hval : Real.cos s - (1 * Real.cos s + s * (-Real.sin s)) = s * Real.sin s := by ring
    rw [← hval]
    exact h2
  have hgcont : ContinuousOn g (Icc 0 t) :=
    fun s _ => (hgderiv s).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun s => s * Real.sin s) ht0 hgcont
    (fun s _ => hgderiv s)
  have hsin : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc.1 (lt_of_lt_of_le hc.2 htpi)
  have hpos : 0 < c * Real.sin c := mul_pos hc.1 hsin
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero] at hslope
  have hgt : g t = (c * Real.sin c) * t := by
    have htne : t ≠ 0 := ne_of_gt ht0
    rw [hslope]
    field_simp
  change 0 < g t
  rw [hgt]
  exact mul_pos hpos ht0

private lemma trig_aux_pos {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    0 < (3 - t ^ 2) * Real.sin t - 3 * t * Real.cos t := by
  let h : ℝ → ℝ := fun s => (3 - s ^ 2) * Real.sin s - 3 * s * Real.cos s
  have hhderiv : ∀ s : ℝ, HasDerivAt h (s * (Real.sin s - s * Real.cos s)) s := by
    intro s
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s * 1) s :=
      hasDerivAt_sq_of_hasDerivAt (hasDerivAt_id' s)
    have h3 : HasDerivAt (fun x : ℝ => 3 - x ^ 2) (0 - 2 * s * 1) s :=
      (hasDerivAt_const s (3 : ℝ)).fun_sub hsq
    have ha : HasDerivAt (fun x => (3 - x ^ 2) * Real.sin x)
        ((0 - 2 * s * 1) * Real.sin s + (3 - s ^ 2) * Real.cos s) s :=
      h3.fun_mul (Real.hasDerivAt_sin s)
    have hb : HasDerivAt (fun x => 3 * x * Real.cos x)
        ((3 * 1) * Real.cos s + 3 * s * (-Real.sin s)) s :=
      ((hasDerivAt_id' s).const_mul 3).fun_mul (Real.hasDerivAt_cos s)
    have hab := ha.fun_sub hb
    have hval : ((0 - 2 * s * 1) * Real.sin s + (3 - s ^ 2) * Real.cos s) -
        ((3 * 1) * Real.cos s + 3 * s * (-Real.sin s)) =
        s * (Real.sin s - s * Real.cos s) := by ring
    rw [← hval]
    exact hab
  have hhcont : ContinuousOn h (Icc 0 t) :=
    fun s _ => (hhderiv s).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
    (fun s => s * (Real.sin s - s * Real.cos s)) ht0 hhcont (fun s _ => hhderiv s)
  have hpos : 0 < c * (Real.sin c - c * Real.cos c) :=
    mul_pos hc.1 (sin_sub_mul_cos_pos hc.1 (le_trans hc.2.le htpi))
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0, sub_zero, sub_zero] at hslope
  have hht : h t = (c * (Real.sin c - c * Real.cos c)) * t := by
    have htne : t ≠ 0 := ne_of_gt ht0
    rw [hslope]
    field_simp
  change 0 < h t
  rw [hht]
  exact mul_pos hpos ht0

private def phi (r : ℝ) : ℝ :=
  Real.sin (Real.pi * r) / (Real.pi ^ 2 * r) - Real.cos (Real.pi * r) / Real.pi

private def dphi (r : ℝ) : ℝ :=
  Real.sin (Real.pi * r) - Real.sin (Real.pi * r) / (Real.pi ^ 2 * r ^ 2) +
    Real.cos (Real.pi * r) / (Real.pi * r)

private lemma phi_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) : 0 < phi r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrne : r ≠ 0 := ne_of_gt hr0
  have ht0 : 0 < Real.pi * r := mul_pos hpi hr0
  have ht1 : Real.pi * r ≤ Real.pi := by nlinarith
  have hg := sin_sub_mul_cos_pos ht0 ht1
  have hden : 0 < Real.pi ^ 2 * r := by positivity
  have heq : phi r = (Real.sin (Real.pi * r) - Real.pi * r * Real.cos (Real.pi * r)) /
      (Real.pi ^ 2 * r) := by
    unfold phi
    field_simp <;> ring
  rw [heq]
  exact div_pos hg hden

private lemma r_mul_dphi_le_two_phi {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * dphi r ≤ 2 * phi r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrne : r ≠ 0 := ne_of_gt hr0
  have ht0 : 0 < Real.pi * r := mul_pos hpi hr0
  have ht1 : Real.pi * r ≤ Real.pi := by nlinarith
  have hh := trig_aux_pos ht0 ht1
  have hden : 0 < Real.pi ^ 2 * r := by positivity
  have heq : 2 * phi r - r * dphi r =
      ((3 - (Real.pi * r) ^ 2) * Real.sin (Real.pi * r) -
        3 * (Real.pi * r) * Real.cos (Real.pi * r)) / (Real.pi ^ 2 * r) := by
    unfold phi dphi
    field_simp <;> ring
  have hpos : 0 < 2 * phi r - r * dphi r := by
    rw [heq]
    exact div_pos hh hden
  linarith

private lemma phi_one : phi 1 = 1 / Real.pi := by
  unfold phi
  simp only [mul_one, Real.sin_pi, Real.cos_pi, zero_div, zero_sub]
  ring

private lemma dphi_one : dphi 1 = -1 / Real.pi := by
  unfold dphi
  simp only [mul_one, one_pow, Real.sin_pi, Real.cos_pi, zero_div, sub_zero, zero_add]

private lemma hasDerivAt_sin_pi_mul (r : ℝ) :
    HasDerivAt (fun x => Real.sin (Real.pi * x)) (Real.pi * Real.cos (Real.pi * r)) r := by
  have h1 : HasDerivAt (fun x => Real.pi * x) Real.pi r := by
    simpa using (hasDerivAt_id' r).const_mul Real.pi
  have h2 := (Real.hasDerivAt_sin (Real.pi * r)).comp r h1
  have hval : Real.cos (Real.pi * r) * Real.pi = Real.pi * Real.cos (Real.pi * r) := by ring
  rw [← hval]
  exact h2

private lemma hasDerivAt_cos_pi_mul (r : ℝ) :
    HasDerivAt (fun x => Real.cos (Real.pi * x)) (-Real.pi * Real.sin (Real.pi * r)) r := by
  have h1 : HasDerivAt (fun x => Real.pi * x) Real.pi r := by
    simpa using (hasDerivAt_id' r).const_mul Real.pi
  have h2 := (Real.hasDerivAt_cos (Real.pi * r)).comp r h1
  have hval : -Real.sin (Real.pi * r) * Real.pi = -Real.pi * Real.sin (Real.pi * r) := by ring
  rw [← hval]
  exact h2

private lemma hasDerivAt_phi {r : ℝ} (hr : r ≠ 0) : HasDerivAt phi (dphi r) r := by
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden1 : Real.pi ^ 2 * r ≠ 0 := mul_ne_zero (pow_ne_zero 2 hpi0) hr
  have hd1 : HasDerivAt (fun x => Real.pi ^ 2 * x) (Real.pi ^ 2) r := by
    simpa using (hasDerivAt_id' r).const_mul (Real.pi ^ 2)
  have hterm1 := (hasDerivAt_sin_pi_mul r).fun_div hd1 hden1
  have hterm2 := (hasDerivAt_cos_pi_mul r).div_const Real.pi
  have hsub := hterm1.fun_sub hterm2
  have hval :
      (Real.pi * Real.cos (Real.pi * r) * (Real.pi ^ 2 * r) -
        Real.sin (Real.pi * r) * Real.pi ^ 2) / (Real.pi ^ 2 * r) ^ 2 -
        -Real.pi * Real.sin (Real.pi * r) / Real.pi = dphi r := by
    unfold dphi
    field_simp <;> ring
  rw [← hval]
  exact hsub

private lemma hasDerivAt_dphi {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt dphi ((2 / r ^ 2 - Real.pi ^ 2) * phi r) r := by
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden2 : Real.pi ^ 2 * r ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hpi0) (pow_ne_zero 2 hr)
  have hden3 : Real.pi * r ≠ 0 := mul_ne_zero hpi0 hr
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r * 1) r :=
    hasDerivAt_sq_of_hasDerivAt (hasDerivAt_id' r)
  have hd2 : HasDerivAt (fun x => Real.pi ^ 2 * x ^ 2) (Real.pi ^ 2 * (2 * r * 1)) r :=
    hsq.const_mul (Real.pi ^ 2)
  have hd3 : HasDerivAt (fun x => Real.pi * x) Real.pi r := by
    simpa using (hasDerivAt_id' r).const_mul Real.pi
  have ht1 := hasDerivAt_sin_pi_mul r
  have ht2 := (hasDerivAt_sin_pi_mul r).fun_div hd2 hden2
  have ht3 := (hasDerivAt_cos_pi_mul r).fun_div hd3 hden3
  have hall := (ht1.fun_sub ht2).fun_add ht3
  have hval :
      Real.pi * Real.cos (Real.pi * r) -
        (Real.pi * Real.cos (Real.pi * r) * (Real.pi ^ 2 * r ^ 2) -
          Real.sin (Real.pi * r) * (Real.pi ^ 2 * (2 * r * 1))) / (Real.pi ^ 2 * r ^ 2) ^ 2 +
        (-Real.pi * Real.sin (Real.pi * r) * (Real.pi * r) -
          Real.cos (Real.pi * r) * Real.pi) / (Real.pi * r) ^ 2 =
        (2 / r ^ 2 - Real.pi ^ 2) * phi r := by
    unfold phi
    field_simp <;> ring
  rw [← hval]
  exact hall

private lemma sq_intervalIntegral_le {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, g x) ^ 2 ≤ (b - a) * ∫ x in a..b, g x ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hba : 0 < b - a := sub_pos.2 hlt
    have hbane : b - a ≠ 0 := ne_of_gt hba
    set I1 : ℝ := ∫ x in a..b, g x
    set I2 : ℝ := ∫ x in a..b, g x ^ 2
    set t : ℝ := I1 / (b - a)
    have hnn : 0 ≤ ∫ x in a..b, (g x - t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
    have hexp : ∫ x in a..b, (g x - t) ^ 2 = I2 - 2 * t * I1 + (b - a) * t ^ 2 := by
      have hfun : (fun x => (g x - t) ^ 2) = (fun x => (g x ^ 2 - (2 * t) * g x) + t ^ 2) := by
        ext x; ring
      have hg2 : IntervalIntegrable (fun x => g x ^ 2) volume a b :=
        intervalIntegrable_of_continuousOn hab (hg.pow 2)
      have hgt : IntervalIntegrable (fun x => (2 * t) * g x) volume a b :=
        intervalIntegrable_of_continuousOn hab (continuousOn_const.mul hg)
      have hgsub : IntervalIntegrable (fun x => g x ^ 2 - (2 * t) * g x) volume a b :=
        intervalIntegrable_of_continuousOn hab ((hg.pow 2).sub (continuousOn_const.mul hg))
      have hconst : IntervalIntegrable (fun _ => t ^ 2) volume a b :=
        intervalIntegrable_of_continuousOn hab continuousOn_const
      rw [hfun,
        intervalIntegral.integral_add hgsub hconst,
        intervalIntegral.integral_sub hg2 hgt,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
    have hquad : 0 ≤ I2 - 2 * t * I1 + (b - a) * t ^ 2 := by linarith
    have hmul : 0 ≤ (b - a) * (I2 - 2 * t * I1 + (b - a) * t ^ 2) := mul_nonneg hba.le hquad
    have hval : (b - a) * (I2 - 2 * t * I1 + (b - a) * t ^ 2) = (b - a) * I2 - I1 ^ 2 := by
      dsimp only [t]
      field_simp <;> ring
    linarith

private lemma shell_one_dim_bound {v dv : ℝ → ℝ} {ch : ℝ} (h1 : ch < 1)
    (hv : ∀ x ∈ Ioo ch 1, HasDerivAt v (dv x) x)
    (hvc : ContinuousOn v (Icc ch 1)) (hdvc : ContinuousOn dv (Icc ch 1)) :
    (3 / (1 - ch) - 9) * (∫ x in ch..1, v x ^ 2) ≤
      (∫ x in ch..1, dv x ^ 2) + v 1 ^ 2 + 2 * v ch ^ 2 := by
  set d : ℝ := 1 - ch
  have hd0 : 0 < d := sub_pos.2 h1
  have hdne : d ≠ 0 := ne_of_gt hd0
  set S : ℝ := ∫ x in ch..1, v x ^ 2
  set M : ℝ := ∫ x in ch..1, dv x ^ 2
  have hS0 : 0 ≤ S := intervalIntegral.integral_nonneg h1.le fun x _ => sq_nonneg _
  have hM0 : 0 ≤ M := intervalIntegral.integral_nonneg h1.le fun x _ => sq_nonneg _
  obtain ⟨rstar, hrstar_mem, hrstar_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h1.le) (hvc.pow 2)
  have hS_le : S ≤ d * v rstar ^ 2 := by
    have hmono : S ≤ ∫ _ in ch..1, v rstar ^ 2 :=
      intervalIntegral.integral_mono_on h1.le
        (intervalIntegrable_of_continuousOn h1.le (hvc.pow 2))
        (intervalIntegrable_of_continuousOn h1.le continuousOn_const)
        (fun x hx => hrstar_max hx)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono
  have hA_le : Real.sqrt (S / d) ≤ |v rstar| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((div_le_iff₀ hd0).2 (by linarith))
  have hvar_le : ∀ a b, ch ≤ a → a ≤ b → b ≤ 1 → (v b - v a) ^ 2 ≤ d * M := by
    intro a b ha hab hb
    have hsub : Icc a b ⊆ Icc ch 1 := fun x hx => ⟨le_trans ha hx.1, le_trans hx.2 hb⟩
    have hftc : ∫ x in a..b, dv x = v b - v a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hvc.mono hsub)
        (fun x hx => hv x ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩)
        (intervalIntegrable_of_continuousOn hab (hdvc.mono hsub))
    have hcs := sq_intervalIntegral_le hab (hdvc.mono hsub)
    rw [hftc] at hcs
    have hMsub : ∫ x in a..b, dv x ^ 2 ≤ M := by
      have hsub1 : Icc ch a ⊆ Icc ch 1 := fun x hx => ⟨hx.1, le_trans hx.2 (le_trans hab hb)⟩
      have hsub12 : Icc ch b ⊆ Icc ch 1 := fun x hx => ⟨hx.1, le_trans hx.2 hb⟩
      have hsub3 : Icc b 1 ⊆ Icc ch 1 := fun x hx => ⟨le_trans ha (le_trans hab hx.1), hx.2⟩
      have hi1 : IntervalIntegrable (fun x => dv x ^ 2) volume ch a :=
        intervalIntegrable_of_continuousOn ha ((hdvc.mono hsub1).pow 2)
      have hi2 : IntervalIntegrable (fun x => dv x ^ 2) volume a b :=
        intervalIntegrable_of_continuousOn hab ((hdvc.mono hsub).pow 2)
      have hi12 : IntervalIntegrable (fun x => dv x ^ 2) volume ch b :=
        intervalIntegrable_of_continuousOn (le_trans ha hab) ((hdvc.mono hsub12).pow 2)
      have hi3 : IntervalIntegrable (fun x => dv x ^ 2) volume b 1 :=
        intervalIntegrable_of_continuousOn hb ((hdvc.mono hsub3).pow 2)
      have h12 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have h123 := intervalIntegral.integral_add_adjacent_intervals hi12 hi3
      have hn1 : 0 ≤ ∫ x in ch..a, dv x ^ 2 :=
        intervalIntegral.integral_nonneg ha fun x _ => sq_nonneg _
      have hn3 : 0 ≤ ∫ x in b..1, dv x ^ 2 :=
        intervalIntegral.integral_nonneg hb fun x _ => sq_nonneg _
      dsimp only [M]
      linarith
    have hba_le : b - a ≤ d := by linarith
    have hMsub0 : 0 ≤ ∫ x in a..b, dv x ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
    nlinarith
  have hdiff : ∀ r ∈ Icc ch 1, Real.sqrt (S / d) - Real.sqrt (d * M) ≤ |v r| := by
    intro r hr
    have hsq : (v rstar - v r) ^ 2 ≤ d * M := by
      rcases le_total r rstar with hle | hle
      · exact hvar_le r rstar hr.1 hle hrstar_mem.2
      · rw [show (v rstar - v r) ^ 2 = (v r - v rstar) ^ 2 by ring]
        exact hvar_le rstar r hrstar_mem.1 hle hr.2
    have habs : |v rstar - v r| ≤ Real.sqrt (d * M) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have htri : |v rstar| ≤ |v rstar - v r| + |v r| := by
      have := abs_add_le (v rstar - v r) (v r)
      simpa [sub_add_cancel] using this
    linarith
  set A : ℝ := Real.sqrt (S / d)
  set B : ℝ := Real.sqrt (d * M)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = S / d := Real.sq_sqrt (div_nonneg hS0 hd0.le)
  have hBsq : B ^ 2 = d * M := Real.sq_sqrt (mul_nonneg hd0.le hM0)
  by_cases hAB : B ≤ A
  · have hAB0 : 0 ≤ A - B := sub_nonneg.2 hAB
    have h1le : A - B ≤ |v 1| := hdiff 1 ⟨h1.le, le_rfl⟩
    have hchle : A - B ≤ |v ch| := hdiff ch ⟨le_rfl, h1.le⟩
    have h1sq : (A - B) ^ 2 ≤ v 1 ^ 2 := by
      have hmul := mul_le_mul h1le h1le hAB0 (le_trans hAB0 h1le)
      have hsq : |v 1| ^ 2 = v 1 ^ 2 := sq_abs (v 1)
      nlinarith
    have hchsq : (A - B) ^ 2 ≤ v ch ^ 2 := by
      have hmul := mul_le_mul hchle hchle hAB0 (le_trans hAB0 hchle)
      have hsq : |v ch| ^ 2 = v ch ^ 2 := sq_abs (v ch)
      nlinarith
    have hS_eq : S = d * A ^ 2 := by
      rw [hAsq]
      field_simp
    have hM_eq : M = B ^ 2 / d := by
      rw [hBsq]
      field_simp
    have hid : M + 3 * (A - B) ^ 2 - (3 / d - 9) * S =
        (B - 3 * d * A) ^ 2 / d + 3 * B ^ 2 := by
      rw [hS_eq, hM_eq]
      field_simp <;> ring
    have hnonneg : 0 ≤ (B - 3 * d * A) ^ 2 / d + 3 * B ^ 2 := by positivity
    linarith
  · have hlt : A < B := lt_of_not_ge hAB
    have hAsq_le : A ^ 2 ≤ B ^ 2 := by nlinarith
    have hS_le_M : S / d ^ 2 ≤ M := by
      have hmul := mul_le_mul_of_nonneg_left hAsq_le hd0.le
      rw [hAsq, hBsq] at hmul
      have hlhs : d * (S / d) = S := by field_simp
      have hS_le_d2M : S ≤ d ^ 2 * M := by linarith
      exact (div_le_iff₀ (by positivity : 0 < d ^ 2)).2 (by linarith)
    have hid : S / d ^ 2 - (3 / d - 9) * S = S * ((1 / d - 3 / 2) ^ 2 + 27 / 4) := by
      field_simp <;> ring
    have hnonneg : 0 ≤ S * ((1 / d - 3 / 2) ^ 2 + 27 / 4) := by positivity
    nlinarith [sq_nonneg (v 1), sq_nonneg (v ch)]

/-- `π² ∫₀¹ r² f² ≤ ∫₀^∞ (r² f'² + 2 f²)`. -/
theorem radial_ball_inequality {ff df : ℝ → ℝ} (hf : ∀ rr, 0 ≤ rr → HasDerivWithinAt ff (df rr) (Ici 0) rr)
    (hc : ContinuousOn df (Ici 0))
    (hi : IntegrableOn (fun rr => rr ^ 2 * df rr ^ 2 + 2 * ff rr ^ 2) (Ioi 0)) :
    Real.pi ^ 2 * ∫ rr in (0 : ℝ)..1, rr ^ 2 * ff rr ^ 2
      ≤ ∫ rr in Ioi (0 : ℝ), (rr ^ 2 * df rr ^ 2 + 2 * ff rr ^ 2) := by
  have hfc : ContinuousOn ff (Ici 0) := cont_of_hasDerivWithinAt hf
  set G : ℝ → ℝ := fun rr => rr ^ 2 * df rr ^ 2 + 2 * ff rr ^ 2
  have hGcont : ContinuousOn G (Ici 0) :=
    ((continuousOn_id.pow 2).mul (hc.pow 2)).add (continuousOn_const.mul (hfc.pow 2))
  have hε_bound : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Real.pi ^ 2 * (∫ r in ε..1, r ^ 2 * ff r ^ 2) - 2 * ff 1 ^ 2 - ε * ff ε ^ 2
        ≤ ∫ r in Ioc (0 : ℝ) 1, G r := by
    intro ε hε0 hε1
    have hsub : Icc ε 1 ⊆ Ici 0 := fun x hx => le_trans hε0.le hx.1
    have hfI := hfc.mono hsub
    have hdI := hc.mono hsub
    have hphi_pos : ∀ x ∈ Icc ε 1, 0 < phi x := fun x hx => phi_pos (lt_of_lt_of_le hε0 hx.1) hx.2
    have hphi_ne : ∀ x ∈ Icc ε 1, phi x ≠ 0 := fun x hx => ne_of_gt (hphi_pos x hx)
    have hphi_cont : ContinuousOn phi (Icc ε 1) :=
      fun x hx => (hasDerivAt_phi (ne_of_gt (lt_of_lt_of_le hε0 hx.1))).continuousAt.continuousWithinAt
    have hdphi_cont : ContinuousOn dphi (Icc ε 1) :=
      fun x hx => (hasDerivAt_dphi (ne_of_gt (lt_of_lt_of_le hε0 hx.1))).continuousAt.continuousWithinAt
    have hquot_cont : ContinuousOn (fun x => dphi x / phi x) (Icc ε 1) :=
      hdphi_cont.div hphi_cont hphi_ne
    let W : ℝ → ℝ := fun x => x ^ 2 * ff x ^ 2 * (dphi x / phi x) - x * ff x ^ 2
    let W' : ℝ → ℝ := fun x =>
      G x - Real.pi ^ 2 * (x ^ 2 * ff x ^ 2) -
        (ff x + x * df x - x * ff x * (dphi x / phi x)) ^ 2
    have hWcont : ContinuousOn W (Icc ε 1) :=
      (((continuousOn_id.pow 2).mul (hfI.pow 2)).mul hquot_cont).sub
        (continuousOn_id.mul (hfI.pow 2))
    have hW'cont : ContinuousOn W' (Icc ε 1) :=
      ((hGcont.mono hsub).sub
        (continuousOn_const.mul ((continuousOn_id.pow 2).mul (hfI.pow 2)))).sub
        (((hfI.add (continuousOn_id.mul hdI)).sub
          ((continuousOn_id.mul hfI).mul hquot_cont)).pow 2)
    have hWderiv : ∀ x ∈ Ioo ε 1, HasDerivAt W (W' x) x := by
      intro x hx
      have hx0 : 0 < x := lt_trans hε0 hx.1
      have hxne : x ≠ 0 := ne_of_gt hx0
      have hphine : phi x ≠ 0 := ne_of_gt (phi_pos hx0 hx.2.le)
      have hff := hasDerivAt_of_pos hf hx0
      have hffsq := hasDerivAt_sq_of_hasDerivAt hff
      have hxsq := hasDerivAt_sq_of_hasDerivAt (hasDerivAt_id' x)
      have h1 := hxsq.fun_mul hffsq
      have h2 := (hasDerivAt_dphi hxne).fun_div (hasDerivAt_phi hxne) hphine
      have h3 := hasDerivAt_mul_ff_sq hf hx0
      have hall := (h1.fun_mul h2).fun_sub h3
      have hval :
          (((2 * x * 1) * ff x ^ 2 + x ^ 2 * (2 * ff x * df x)) * (dphi x / phi x) +
            x ^ 2 * ff x ^ 2 *
              (((2 / x ^ 2 - Real.pi ^ 2) * phi x * phi x - dphi x * dphi x) / phi x ^ 2)) -
            (ff x ^ 2 + 2 * x * ff x * df x) =
          W' x := by
        dsimp only [W', G]
        field_simp <;> ring
      rw [← hval]
      exact hall
    have hftc : ∫ x in ε..1, W' x = W 1 - W ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε1.le hWcont hWderiv
        (intervalIntegrable_of_continuousOn hε1.le hW'cont)
    have hW1 : W 1 = -2 * ff 1 ^ 2 := by
      have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
      dsimp only [W]
      rw [phi_one, dphi_one]
      field_simp <;> ring
    have hWε : W ε ≤ ε * ff ε ^ 2 := by
      have hphiε : 0 < phi ε := phi_pos hε0 hε1.le
      have hle := r_mul_dphi_le_two_phi hε0 hε1.le
      have hdiv : ε * dphi ε / phi ε ≤ 2 := (div_le_iff₀ hphiε).2 (by linarith)
      have heq : W ε = (ε * ff ε ^ 2) * (ε * dphi ε / phi ε - 1) := by
        dsimp only [W]
        ring
      have hnn : 0 ≤ ε * ff ε ^ 2 := mul_nonneg hε0.le (sq_nonneg (ff ε))
      rw [heq]
      nlinarith
    have hmono : ∫ x in ε..1, (W' x + Real.pi ^ 2 * (x ^ 2 * ff x ^ 2)) ≤ ∫ x in ε..1, G x := by
      refine intervalIntegral.integral_mono_on hε1.le
        (intervalIntegrable_of_continuousOn hε1.le
          (hW'cont.add (continuousOn_const.mul ((continuousOn_id.pow 2).mul (hfI.pow 2)))))
        (intervalIntegrable_of_continuousOn hε1.le (hGcont.mono hsub)) ?_
      intro x _
      dsimp only [W']
      nlinarith [sq_nonneg (ff x + x * df x - x * ff x * (dphi x / phi x))]
    have hW'int : IntervalIntegrable W' volume ε 1 :=
      intervalIntegrable_of_continuousOn hε1.le hW'cont
    have hpiint : IntervalIntegrable (fun x => Real.pi ^ 2 * (x ^ 2 * ff x ^ 2)) volume ε 1 :=
      intervalIntegrable_of_continuousOn hε1.le
        (continuousOn_const.mul ((continuousOn_id.pow 2).mul (hfI.pow 2)))
    rw [intervalIntegral.integral_add hW'int hpiint,
      intervalIntegral.integral_const_mul] at hmono
    have hleIoc : ∫ x in ε..1, G x ≤ ∫ x in Ioc (0 : ℝ) 1, G x := by
      rw [intervalIntegral.integral_of_le hε1.le]
      exact setIntegral_Ioc_le_of_nonneg hε0.le hε1.le
        (hi.mono_set fun x (hx : x ∈ Ioc (0 : ℝ) 1) => hx.1)
        (fun x _ => by dsimp only [G]; positivity)
    linarith
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hfc.mono (fun x (hx : x ∈ Icc (0 : ℝ) 1) => hx.1))
  have hff_bdd : ∀ x ∈ Icc (0 : ℝ) 1, ff x ^ 2 ≤ C ^ 2 := by
    intro x hx
    have h1 : |ff x| ≤ C := by simpa [Real.norm_eq_abs] using hC x hx
    nlinarith [abs_nonneg (ff x), sq_abs (ff x)]
  have hball : Real.pi ^ 2 * (∫ r in (0 : ℝ)..1, r ^ 2 * ff r ^ 2) - 2 * ff 1 ^ 2
      ≤ ∫ r in Ioc (0 : ℝ) 1, G r := by
    by_contra hnot
    set A : ℝ := Real.pi ^ 2 * (∫ r in (0 : ℝ)..1, r ^ 2 * ff r ^ 2) - 2 * ff 1 ^ 2
    set B : ℝ := ∫ r in Ioc (0 : ℝ) 1, G r
    have hlt : B < A := not_le.1 hnot
    set K : ℝ := (1 + Real.pi ^ 2) * C ^ 2 + 1
    have hK : 0 < K := by positivity
    set ε : ℝ := min (1 / 2) ((A - B) / (2 * K))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.2 hlt) (by positivity))
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hε_le : ε ≤ (A - B) / (2 * K) := min_le_right _ _
    have hK_le : (1 + Real.pi ^ 2) * C ^ 2 ≤ K := by dsimp only [K]; linarith
    have htail : ∫ r in (0 : ℝ)..ε, r ^ 2 * ff r ^ 2 ≤ ε * C ^ 2 := by
      have hsub0 : Icc (0 : ℝ) ε ⊆ Ici 0 := fun x hx => hx.1
      have hmono : ∫ r in (0 : ℝ)..ε, r ^ 2 * ff r ^ 2 ≤ ∫ _ in (0 : ℝ)..ε, C ^ 2 := by
        refine intervalIntegral.integral_mono_on hε0.le
          (intervalIntegrable_of_continuousOn hε0.le
            ((continuousOn_id.pow 2).mul ((hfc.mono hsub0).pow 2)))
          (intervalIntegrable_of_continuousOn hε0.le continuousOn_const) ?_
        intro x hx
        have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, le_trans hx.2 hε1.le⟩
        have hff2 := hff_bdd x hx01
        have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx01.1, hx01.2]
        nlinarith [sq_nonneg (ff x)]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      exact hmono
    have hsub0' : Icc (0 : ℝ) ε ⊆ Ici 0 := fun x hx => hx.1
    have hsub1' : Icc ε 1 ⊆ Ici 0 := fun x hx => le_trans hε0.le hx.1
    have hadj : (∫ r in (0 : ℝ)..ε, r ^ 2 * ff r ^ 2) + (∫ r in ε..1, r ^ 2 * ff r ^ 2) =
        ∫ r in (0 : ℝ)..1, r ^ 2 * ff r ^ 2 :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_continuousOn hε0.le
          ((continuousOn_id.pow 2).mul ((hfc.mono hsub0').pow 2)))
        (intervalIntegrable_of_continuousOn hε1.le
          ((continuousOn_id.pow 2).mul ((hfc.mono hsub1').pow 2)))
    have hεb := hε_bound ε hε0 hε1
    have hffε : ff ε ^ 2 ≤ C ^ 2 := hff_bdd ε ⟨hε0.le, hε1.le⟩
    have hmulK : K * ε ≤ (A - B) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hε_le hK.le
      have heq : K * ((A - B) / (2 * K)) = (A - B) / 2 := by
        have hKne : K ≠ 0 := ne_of_gt hK
        field_simp
      linarith
    have hmulC : (1 + Real.pi ^ 2) * C ^ 2 * ε ≤ K * ε :=
      mul_le_mul_of_nonneg_right hK_le hε0.le
    have h1 : Real.pi ^ 2 * (∫ r in (0 : ℝ)..ε, r ^ 2 * ff r ^ 2) ≤ Real.pi ^ 2 * (ε * C ^ 2) :=
      mul_le_mul_of_nonneg_left htail (sq_nonneg Real.pi)
    have h2 : ε * ff ε ^ 2 ≤ ε * C ^ 2 := mul_le_mul_of_nonneg_left hffε hε0.le
    have hsplit_pi : Real.pi ^ 2 * (∫ r in (0 : ℝ)..1, r ^ 2 * ff r ^ 2) =
        Real.pi ^ 2 * (∫ r in (0 : ℝ)..ε, r ^ 2 * ff r ^ 2) +
          Real.pi ^ 2 * (∫ r in ε..1, r ^ 2 * ff r ^ 2) := by
      rw [← hadj, mul_add]
    have hring : Real.pi ^ 2 * (ε * C ^ 2) + ε * C ^ 2 = (1 + Real.pi ^ 2) * C ^ 2 * ε := by
      ring
    have h3 : A ≤ B + (1 + Real.pi ^ 2) * C ^ 2 * ε := by
      have hAdef : A = Real.pi ^ 2 * (∫ r in (0 : ℝ)..1, r ^ 2 * ff r ^ 2) - 2 * ff 1 ^ 2 := rfl
      linarith
    linarith
  have hext := exterior_bound hf hc hi
  have hsplit := setIntegral_Ioi_eq_Ioc_add_Ioi zero_le_one hi
  linarith

/-- `(3/(1-χ) - 9) ∫_χ¹ r² f² ≤ ∫₀^∞ (r² f'² + 2 f²)`. -/
theorem radial_shell_inequality {ff df : ℝ → ℝ} {ch : ℝ} (h0 : 0 < ch) (h1 : ch < 1)
    (hf : ∀ rr, 0 ≤ rr → HasDerivWithinAt ff (df rr) (Ici 0) rr) (hc : ContinuousOn df (Ici 0))
    (hi : IntegrableOn (fun rr => rr ^ 2 * df rr ^ 2 + 2 * ff rr ^ 2) (Ioi 0)) :
    (3 / (1 - ch) - 9) * ∫ rr in ch..1, rr ^ 2 * ff rr ^ 2
      ≤ ∫ rr in Ioi (0 : ℝ), (rr ^ 2 * df rr ^ 2 + 2 * ff rr ^ 2) := by
  have hfc : ContinuousOn ff (Ici 0) := cont_of_hasDerivWithinAt hf
  set G : ℝ → ℝ := fun rr => rr ^ 2 * df rr ^ 2 + 2 * ff rr ^ 2
  let v : ℝ → ℝ := fun rr => rr * ff rr
  let dv : ℝ → ℝ := fun rr => ff rr + rr * df rr
  have hGcont : ContinuousOn G (Ici 0) :=
    ((continuousOn_id.pow 2).mul (hc.pow 2)).add (continuousOn_const.mul (hfc.pow 2))
  have hF0cont : ContinuousOn (fun x => x * ff x ^ 2) (Ici 0) :=
    continuousOn_id.mul (hfc.pow 2)
  have hF0'cont : ContinuousOn (fun x => ff x ^ 2 + 2 * x * ff x * df x) (Ici 0) :=
    (hfc.pow 2).add (((continuousOn_const.mul continuousOn_id).mul hfc).mul hc)
  have hsub0 : Icc (0 : ℝ) ch ⊆ Ici 0 := fun x hx => hx.1
  have hsub1 : Icc ch 1 ⊆ Ici 0 := fun x hx => le_trans h0.le hx.1
  have hvc : ContinuousOn v (Icc ch 1) := continuousOn_id.mul (hfc.mono hsub1)
  have hdvc : ContinuousOn dv (Icc ch 1) :=
    (hfc.mono hsub1).add (continuousOn_id.mul (hc.mono hsub1))
  have hvderiv : ∀ x ∈ Ioo ch 1, HasDerivAt v (dv x) x := by
    intro x hx
    have hmul := (hasDerivAt_id' x).fun_mul (hasDerivAt_of_pos hf (lt_trans h0 hx.1))
    have hval : 1 * ff x + x * df x = dv x := by dsimp only [dv]; ring
    rw [← hval]
    exact hmul
  have hleft : ch * ff ch ^ 2 ≤ ∫ x in Ioc (0 : ℝ) ch, G x := by
    have hftc0 : ∫ x in (0 : ℝ)..ch, (ff x ^ 2 + 2 * x * ff x * df x) =
        ch * ff ch ^ 2 - 0 * ff 0 ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0.le (hF0cont.mono hsub0)
        (fun x hx => hasDerivAt_mul_ff_sq hf hx.1)
        (intervalIntegrable_of_continuousOn h0.le (hF0'cont.mono hsub0))
    have hmono : ∫ x in (0 : ℝ)..ch, (ff x ^ 2 + 2 * x * ff x * df x) ≤ ∫ x in (0 : ℝ)..ch, G x := by
      refine intervalIntegral.integral_mono_on h0.le
        (intervalIntegrable_of_continuousOn h0.le (hF0'cont.mono hsub0))
        (intervalIntegrable_of_continuousOn h0.le (hGcont.mono hsub0)) ?_
      intro x _
      dsimp only [G]
      nlinarith [sq_nonneg (x * df x - ff x)]
    rw [hftc0, intervalIntegral.integral_of_le h0.le] at hmono
    linarith
  have hmid : (∫ x in ch..1, dv x ^ 2) - (1 * ff 1 ^ 2 - ch * ff ch ^ 2) ≤
      ∫ x in Ioc ch 1, G x := by
    have hftc1 : ∫ x in ch..1, (ff x ^ 2 + 2 * x * ff x * df x) =
        1 * ff 1 ^ 2 - ch * ff ch ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1.le (hF0cont.mono hsub1)
        (fun x hx => hasDerivAt_mul_ff_sq hf (lt_trans h0 hx.1))
        (intervalIntegrable_of_continuousOn h1.le (hF0'cont.mono hsub1))
    have hmono : ∫ x in ch..1, (dv x ^ 2 - (ff x ^ 2 + 2 * x * ff x * df x)) ≤
        ∫ x in ch..1, G x := by
      refine intervalIntegral.integral_mono_on h1.le
        (intervalIntegrable_of_continuousOn h1.le ((hdvc.pow 2).sub (hF0'cont.mono hsub1)))
        (intervalIntegrable_of_continuousOn h1.le (hGcont.mono hsub1)) ?_
      intro x _
      dsimp only [dv, G]
      nlinarith [sq_nonneg (ff x)]
    have hdv2 : IntervalIntegrable (fun x => dv x ^ 2) volume ch 1 :=
      intervalIntegrable_of_continuousOn h1.le (hdvc.pow 2)
    have hF0'int : IntervalIntegrable (fun x => ff x ^ 2 + 2 * x * ff x * df x) volume ch 1 :=
      intervalIntegrable_of_continuousOn h1.le (hF0'cont.mono hsub1)
    rw [intervalIntegral.integral_sub hdv2 hF0'int, hftc1] at hmono
    rw [← intervalIntegral.integral_of_le h1.le]
    exact hmono
  have hext := exterior_bound hf hc hi
  have hsplit1 := setIntegral_Ioi_eq_Ioc_add_Ioi h0.le hi
  have hi_ch : IntegrableOn G (Ioi ch) := hi.mono_set fun x hx => lt_trans h0 hx
  have hsplit2 := setIntegral_Ioi_eq_Ioc_add_Ioi h1.le hi_ch
  have h1d := shell_one_dim_bound h1 hvderiv hvc hdvc
  have hvsq : (fun x => v x ^ 2) = (fun x => x ^ 2 * ff x ^ 2) := by
    ext x; dsimp only [v]; ring
  rw [hvsq] at h1d
  have hv1 : v 1 ^ 2 = ff 1 ^ 2 := by dsimp only [v]; ring
  have hvch : v ch ^ 2 ≤ ch * ff ch ^ 2 := by
    dsimp only [v]
    nlinarith [sq_nonneg (ff ch), h0, h1]
  linarith

end DynamoLaws
