-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DynamoLaws.Sphere.Defs

/-!
# Polynomials on `S²`

Polynomial functions of bounded degree are preserved by the rotation generators and by rotations
about the polar axis, and all polynomial functions together are dense in `L²(S²; ℂ)`.
-/

@[expose] public section

noncomputable section

namespace DynamoLaws

open MeasureTheory Set Filter Topology MvPolynomial
open scoped ContDiff ComplexConjugate

/-- The function on `ℝ³` given by a polynomial with complex coefficients. -/
def polyFun (pp : MvPolynomial (Fin 3) ℂ) (xx : E3) : ℂ :=
  MvPolynomial.eval (fun ii => ((xx ii : ℝ) : ℂ)) pp

private lemma polyFun_C (cc : ℂ) (xx : E3) : polyFun (C cc) xx = cc := by
  simp [polyFun]

private lemma polyFun_X (ii : Fin 3) (xx : E3) : polyFun (X ii) xx = ((xx ii : ℝ) : ℂ) := by
  simp [polyFun]

private lemma polyFun_add (pp qq : MvPolynomial (Fin 3) ℂ) (xx : E3) :
    polyFun (pp + qq) xx = polyFun pp xx + polyFun qq xx := by
  simp [polyFun]

private lemma polyFun_mul (pp qq : MvPolynomial (Fin 3) ℂ) (xx : E3) :
    polyFun (pp * qq) xx = polyFun pp xx * polyFun qq xx := by
  simp [polyFun]

private def coordCLM (ii : Fin 3) : E3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj ii)

private lemma coordCLM_apply (ii : Fin 3) (xx : E3) :
    coordCLM ii xx = ((xx ii : ℝ) : ℂ) := by
  simp [coordCLM]

private lemma sum_smul_coordCLM_apply (f : Fin 3 → ℂ) (v : E3) :
    (∑ jj : Fin 3, f jj • coordCLM jj) v = ∑ jj : Fin 3, f jj * coordCLM jj v := by
  simp [smul_eq_mul]

theorem contDiff_polyFun (pp : MvPolynomial (Fin 3) ℂ) : ContDiff ℝ ∞ (polyFun pp) := by
  induction pp using MvPolynomial.induction_on
  next cc =>
    have h : polyFun (C cc) = fun _ => cc := by ext xx; exact polyFun_C cc xx
    rw [h]
    exact contDiff_const
  next p q hp hq =>
    have h : polyFun (p + q) = fun xx => polyFun p xx + polyFun q xx := by
      ext xx; exact polyFun_add p q xx
    rw [h]
    exact hp.add hq
  next p ii hp =>
    have h : polyFun (p * X ii) = fun xx => polyFun p xx * coordCLM ii xx := by
      ext xx; rw [polyFun_mul, polyFun_X, coordCLM_apply]
    rw [h]
    exact hp.mul (coordCLM ii).contDiff

private lemma pderiv_X_eq (jj kk : Fin 3) :
    pderiv jj (X kk : MvPolynomial (Fin 3) ℂ) = if jj = kk then 1 else 0 := by
  dsimp only [X]
  rw [pderiv_monomial]
  by_cases h : jj = kk
  · subst h
    simp [monomial_zero']
  · simp [Finsupp.single_apply, h, Ne.symm h]

private lemma hasFDerivAt_polyFun (pp : MvPolynomial (Fin 3) ℂ) (xx : E3) :
    HasFDerivAt (polyFun pp) (∑ jj : Fin 3, polyFun (pderiv jj pp) xx • coordCLM jj) xx := by
  induction pp using MvPolynomial.induction_on
  next cc =>
    have hfun : polyFun (C cc) = fun _ => cc := by ext y; exact polyFun_C cc y
    have hder : (∑ jj : Fin 3, polyFun (pderiv jj (C cc)) xx • coordCLM jj) = 0 := by
      ext v
      rw [sum_smul_coordCLM_apply]
      simp [polyFun]
    rw [hfun, hder]
    exact hasFDerivAt_const cc xx
  next p q hp hq =>
    have hfun : polyFun (p + q) = fun y => polyFun p y + polyFun q y := by
      ext y; exact polyFun_add p q y
    have hder : (∑ jj : Fin 3, polyFun (pderiv jj (p + q)) xx • coordCLM jj) =
        (∑ jj : Fin 3, polyFun (pderiv jj p) xx • coordCLM jj) +
        (∑ jj : Fin 3, polyFun (pderiv jj q) xx • coordCLM jj) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun jj _ => ?_
      rw [map_add, polyFun_add]
      ext v
      simp [smul_eq_mul, add_mul]
    rw [hfun, hder]
    exact hp.add hq
  next p kk hp =>
    have hfun : polyFun (p * X kk) = fun y => polyFun p y * coordCLM kk y := by
      ext y; rw [polyFun_mul, polyFun_X, coordCLM_apply]
    rw [hfun]
    have hm := hp.mul (coordCLM kk).hasFDerivAt
    convert hm using 1
    ext v
    have hterm (jj : Fin 3) :
        polyFun (pderiv jj (p * X kk)) xx * coordCLM jj v =
          (if jj = kk then polyFun p xx * coordCLM jj v else 0) +
            coordCLM kk xx * (polyFun (pderiv jj p) xx * coordCLM jj v) := by
      rw [Derivation.leibniz, pderiv_X_eq]
      split_ifs with h
      · simp [polyFun, coordCLM_apply, smul_eq_mul]
        ring
      · simp [polyFun, coordCLM_apply, smul_eq_mul]
        ring
    have hrhs : (polyFun p xx • coordCLM kk +
          coordCLM kk xx • ∑ jj : Fin 3, polyFun (pderiv jj p) xx • coordCLM jj) v =
        polyFun p xx * coordCLM kk v +
          coordCLM kk xx * ∑ jj : Fin 3, polyFun (pderiv jj p) xx * coordCLM jj v := by
      simp [smul_eq_mul]
    rw [sum_smul_coordCLM_apply, hrhs]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp

private lemma fderiv_polyFun_apply (pp : MvPolynomial (Fin 3) ℂ) (xx vv : E3) :
    fderiv ℝ (polyFun pp) xx vv =
      ∑ jj : Fin 3, polyFun (pderiv jj pp) xx * ((vv jj : ℝ) : ℂ) := by
  rw [(hasFDerivAt_polyFun pp xx).fderiv]
  simp [coordCLM_apply]

private lemma toLp_vec3_0 (a b c : ℝ) : (!₂[a, b, c] : E3) 0 = a := by simp

private lemma toLp_vec3_1 (a b c : ℝ) : (!₂[a, b, c] : E3) 1 = b := by
  change (!₂[a, b, c] : E3) (Fin.succ 0) = b; simp

private lemma toLp_vec3_2 (a b c : ℝ) : (!₂[a, b, c] : E3) 2 = c := by
  change (!₂[a, b, c] : E3) (Fin.succ (Fin.succ 0)) = c; simp

private lemma basisVec_apply (ii jj : Fin 3) :
    basisVec ii jj = if ii.val = jj.val then 1 else 0 := by
  by_cases h : ii = jj
  · subst h; simp [basisVec]
  · have hv : ii.val ≠ jj.val := fun hv => h (Fin.ext hv)
    simp [basisVec, h, Ne.symm h, hv]

private def rotDPoly (ii : Fin 3) (pp : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  match ii with
  | 0 => X 1 * pderiv 2 pp - X 2 * pderiv 1 pp
  | 1 => X 2 * pderiv 0 pp - X 0 * pderiv 2 pp
  | 2 => X 0 * pderiv 1 pp - X 1 * pderiv 0 pp

private lemma rotD_polyFun (ii : Fin 3) (pp : MvPolynomial (Fin 3) ℂ) :
    rotD ii (polyFun pp) = polyFun (rotDPoly ii pp) := by
  ext xx
  rw [rotD, fderiv_polyFun_apply, Fin.sum_univ_three]
  fin_cases ii <;>
    simp [rotDPoly, cross, toLp_vec3_0, toLp_vec3_1, toLp_vec3_2, basisVec_apply, polyFun] <;>
    ring

private lemma totalDegree_monomial_le' (t : Fin 3 →₀ ℕ) (a : ℂ) :
    (monomial t a).totalDegree ≤ t.sum (fun _ e => e) := by
  rw [totalDegree]
  refine Finset.sup_le fun u hu => ?_
  rw [mem_support_iff, coeff_monomial] at hu
  split_ifs at hu with h
  · rw [h]
  · exact absurd rfl hu

private lemma totalDegree_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 3) ℂ)
    {n : ℕ} (h : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (totalDegree_add _ _) (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_X_mul_pderiv_monomial_le (jj kk : Fin 3) (s : Fin 3 →₀ ℕ) (c : ℂ) :
    (X jj * pderiv kk (monomial s c)).totalDegree ≤ s.sum (fun _ e => e) := by
  rw [pderiv_monomial]
  by_cases h0 : s kk = 0
  · simp [h0]
  · dsimp only [X]
    rw [monomial_mul]
    refine le_trans (totalDegree_monomial_le' _ _) ?_
    have hle : ∀ i : Fin 3, Finsupp.single kk 1 i ≤ s i := by
      intro i
      by_cases hi : i = kk
      · subst hi; simp [Nat.one_le_iff_ne_zero.mpr h0]
      · simp [Finsupp.single_apply, hi, Ne.symm hi]
    have hsum_single (a : Fin 3) : (∑ i : Fin 3, Finsupp.single a 1 i) = 1 := by
      simp [Finsupp.single_apply]
    have hsub : (∑ i : Fin 3, (s i - Finsupp.single kk 1 i)) + 1 = ∑ i : Fin 3, s i := by
      calc (∑ i : Fin 3, (s i - Finsupp.single kk 1 i)) + 1
          = (∑ i : Fin 3, (s i - Finsupp.single kk 1 i)) + ∑ i : Fin 3, Finsupp.single kk 1 i := by
            rw [hsum_single kk]
        _ = ∑ i : Fin 3, (s i - Finsupp.single kk 1 i + Finsupp.single kk 1 i) :=
            (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin 3, s i := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finset.sum_add_distrib, hsum_single]
    omega

private lemma totalDegree_X_mul_pderiv_le (jj kk : Fin 3) (pp : MvPolynomial (Fin 3) ℂ) :
    (X jj * pderiv kk pp).totalDegree ≤ pp.totalDegree := by
  conv_lhs => rw [pp.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine totalDegree_sum_le _ _ fun s hs => ?_
  refine le_trans (totalDegree_X_mul_pderiv_monomial_le jj kk s _) ?_
  exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ e => e) hs

private lemma totalDegree_rotDPoly_le (ii : Fin 3) (pp : MvPolynomial (Fin 3) ℂ) :
    (rotDPoly ii pp).totalDegree ≤ pp.totalDegree := by
  fin_cases ii <;>
    dsimp only [rotDPoly] <;>
    exact le_trans (totalDegree_sub _ _)
      (max_le (totalDegree_X_mul_pderiv_le _ _ pp) (totalDegree_X_mul_pderiv_le _ _ pp))

/-- The rotation generators act on polynomials without raising the degree. -/
theorem exists_rotD_polyFun (ii : Fin 3) (pp : MvPolynomial (Fin 3) ℂ) :
    ∃ qq : MvPolynomial (Fin 3) ℂ, qq.totalDegree ≤ pp.totalDegree ∧
      rotD ii (polyFun pp) = polyFun qq :=
  ⟨rotDPoly ii pp, totalDegree_rotDPoly_le ii pp, rotD_polyFun ii pp⟩

private def rotZVars (tt : ℝ) : Fin 3 → MvPolynomial (Fin 3) ℂ
  | 0 => C ((Real.cos tt : ℝ) : ℂ) * X 0 - C ((Real.sin tt : ℝ) : ℂ) * X 1
  | 1 => C ((Real.sin tt : ℝ) : ℂ) * X 0 + C ((Real.cos tt : ℝ) : ℂ) * X 1
  | 2 => X 2

private def rotZPoly (tt : ℝ) (pp : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.bind₁ (rotZVars tt) pp

private lemma polyFun_rotZPoly (tt : ℝ) (pp : MvPolynomial (Fin 3) ℂ) (xx : E3) :
    polyFun pp (rotZ tt xx) = polyFun (rotZPoly tt pp) xx := by
  induction pp using MvPolynomial.induction_on
  next cc =>
    simp [rotZPoly, polyFun]
  next p q hp hq =>
    rw [polyFun_add, hp, hq]
    simp only [rotZPoly, map_add, polyFun_add]
  next p ii hp =>
    rw [polyFun_mul, polyFun_X, rotZPoly, map_mul, bind₁_X_right, polyFun_mul]
    rw [show bind₁ (rotZVars tt) p = rotZPoly tt p from rfl, hp]
    congr 1
    fin_cases ii <;>
      simp [rotZ, rotZVars, toLp_vec3_0, toLp_vec3_1, toLp_vec3_2, polyFun]

private lemma totalDegree_rotZVars_le (tt : ℝ) (ii : Fin 3) :
    (rotZVars tt ii).totalDegree ≤ 1 := by
  fin_cases ii
  · dsimp only [rotZVars]
    refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_mul _ _) (by simp [totalDegree_C, totalDegree_X])
    · exact le_trans (totalDegree_mul _ _) (by simp [totalDegree_C, totalDegree_X])
  · dsimp only [rotZVars]
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_mul _ _) (by simp [totalDegree_C, totalDegree_X])
    · exact le_trans (totalDegree_mul _ _) (by simp [totalDegree_C, totalDegree_X])
  · simp [rotZVars, totalDegree_X]

private lemma totalDegree_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 3) ℂ) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (totalDegree_mul _ _) (Nat.add_le_add_left ih _)

private lemma totalDegree_pow_le (p : MvPolynomial (Fin 3) ℂ) (k : ℕ) :
    (p ^ k).totalDegree ≤ k * p.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact le_trans (totalDegree_mul _ _) (Nat.add_le_add_right ih _)

private lemma monomial_eq_C_mul_prod (s : Fin 3 →₀ ℕ) (c : ℂ) :
    monomial s c = C c * ∏ i : Fin 3, (X i : MvPolynomial (Fin 3) ℂ) ^ (s i) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

private lemma monomial_eq_smul_one (s : Fin 3 →₀ ℕ) (c : ℂ) :
    monomial s c = c • monomial s (1 : ℂ) := by
  rw [Algebra.smul_def, algebraMap_eq, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
  simp

private lemma totalDegree_rotZPoly_le (tt : ℝ) (pp : MvPolynomial (Fin 3) ℂ) :
    (rotZPoly tt pp).totalDegree ≤ pp.totalDegree := by
  conv_lhs => rw [pp.as_sum]
  rw [rotZPoly, map_sum]
  refine totalDegree_sum_le _ _ fun s hs => ?_
  refine le_trans ?_ (Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ e => e) hs)
  rw [monomial_eq_C_mul_prod, map_mul, bind₁_C_right, map_prod]
  refine le_trans (totalDegree_mul _ _) ?_
  rw [totalDegree_C, zero_add]
  refine le_trans (totalDegree_prod_le _ _) ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_pow, bind₁_X_right]
  exact le_trans (totalDegree_pow_le _ _)
    (by simpa using Nat.mul_le_mul_left (s i) (totalDegree_rotZVars_le tt i))

/-- Rotations about the polar axis act on polynomials without raising the degree. -/
theorem exists_polyFun_rotZ (tt : ℝ) (pp : MvPolynomial (Fin 3) ℂ) :
    ∃ qq : MvPolynomial (Fin 3) ℂ, qq.totalDegree ≤ pp.totalDegree ∧
      ∀ xx : E3, polyFun pp (rotZ tt xx) = polyFun qq xx :=
  ⟨rotZPoly tt pp, totalDegree_rotZPoly_le tt pp, polyFun_rotZPoly tt pp⟩

theorem memLp_polyFun (pp : MvPolynomial (Fin 3) ℂ) :
    MemLp (fun ww : S2 => polyFun pp ww) 2 sphereMeasure := by
  have hcont : Continuous (fun ww : S2 => polyFun pp ww) :=
    (contDiff_polyFun pp).continuous.comp continuous_subtype_val
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E3) 1).exists_bound_of_continuousOn
    (contDiff_polyFun pp).continuous.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ww => hM ww.1 ww.2)

/-- The class in `L²(S²; ℂ)` of a polynomial, as a linear map. -/
def polyL2 : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] L2S where
  toFun pp := (memLp_polyFun pp).toLp _
  map_add' pp qq := by
    rw [← MemLp.toLp_add]; congr 1; ext ww; simp [polyFun]
  map_smul' cc pp := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; congr 1; ext ww; simp [polyFun]

/-- The finite-dimensional space of polynomials of degree at most `NN` on the sphere. -/
def polySpace (NN : ℕ) : Submodule ℂ L2S :=
  (MvPolynomial.restrictTotalDegree (Fin 3) ℂ NN).map polyL2

private lemma restrictTotalDegree_eq_span (NN : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin 3) ℂ NN =
      Submodule.span ℂ
        ((((Finset.univ : Finset (Fin 3 → Fin (NN + 1))).filter
            (fun f => ∑ i : Fin 3, (f i : ℕ) ≤ NN)).image
          (fun f => monomial (Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ))) (1 : ℂ)) :
          Finset (MvPolynomial (Fin 3) ℂ)) : Set (MvPolynomial (Fin 3) ℂ)) := by
  apply le_antisymm
  · intro p hp
    rw [mem_restrictTotalDegree] at hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hsum : ∑ i : Fin 3, s i ≤ NN := by
      have h1 : s.sum (fun _ e => e) ≤ p.totalDegree :=
        Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ e => e) hs
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
      exact le_trans h1 hp
    rw [monomial_eq_smul_one]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.mem_coe, Finset.mem_image]
    let f : Fin 3 → Fin (NN + 1) := fun i =>
      ⟨s i, Nat.lt_succ_of_le (le_trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hsum)⟩
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hsum⟩, ?_⟩
    congr 1
    ext i
    simp [f]
  · rw [Submodule.span_le]
    intro q hq
    rw [Finset.mem_coe, Finset.mem_image] at hq
    obtain ⟨f, hf, rfl⟩ := hq
    have hsum : ∑ i : Fin 3, (f i : ℕ) ≤ NN := (Finset.mem_filter.mp hf).2
    rw [SetLike.mem_coe, mem_restrictTotalDegree]
    refine le_trans (totalDegree_monomial_le' _ _) ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simpa using hsum

instance finiteDimensional_polySpace (NN : ℕ) : FiniteDimensional ℂ (polySpace NN) := by
  change Module.Finite ℂ (polySpace NN)
  rw [Module.Finite.iff_fg, polySpace, restrictTotalDegree_eq_span NN]
  exact (Submodule.fg_span (Finset.finite_toSet _)).map polyL2

theorem polySpace_mono : Monotone polySpace := by
  intro m n hmn
  refine Submodule.map_mono fun p hp => ?_
  rw [mem_restrictTotalDegree] at hp ⊢
  exact le_trans hp hmn

private def polyCAlgHom : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] C(S2, ℂ) where
  toFun pp := ⟨fun ww => polyFun pp ww, (contDiff_polyFun pp).continuous.comp continuous_subtype_val⟩
  map_one' := by ext ww; simp [polyFun]
  map_mul' p q := by ext ww; simp [polyFun]
  map_zero' := by ext ww; simp [polyFun]
  map_add' p q := by ext ww; simp [polyFun]
  commutes' c := by ext ww; simp [polyFun, algebraMap_eq]

private lemma star_polyCAlgHom (pp : MvPolynomial (Fin 3) ℂ) :
    star (polyCAlgHom pp) = polyCAlgHom (MvPolynomial.map (starRingEnd ℂ) pp) := by
  ext ww
  change star (polyFun pp ww) = polyFun (MvPolynomial.map (starRingEnd ℂ) pp) ww
  induction pp using MvPolynomial.induction_on
  next cc =>
    simp [polyFun, Complex.star_def]
  next p q hp hq =>
    simp only [map_add, polyFun_add, star_add, hp, hq]
  next p ii hp =>
    rw [polyFun_mul, star_mul, hp, map_mul, map_X, polyFun_mul, polyFun_X]
    simp [Complex.star_def, mul_comm]

private def polyStarSubalgebra : StarSubalgebra ℂ C(S2, ℂ) :=
  { polyCAlgHom.range with
    star_mem' := by
      rintro _ ⟨pp, rfl⟩
      exact ⟨MvPolynomial.map (starRingEnd ℂ) pp, (star_polyCAlgHom pp).symm⟩ }

private lemma polyStarSubalgebra_dense : polyStarSubalgebra.topologicalClosure = ⊤ := by
  haveI : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
  intro x y hxy
  have hne : ∃ ii : Fin 3, (x : E3) ii ≠ (y : E3) ii := by
    by_contra h
    push_neg at h
    apply hxy
    apply Subtype.ext
    ext ii
    exact h ii
  obtain ⟨ii, hii⟩ := hne
  have hval : (polyCAlgHom (X ii)) x ≠ (polyCAlgHom (X ii)) y := by
    simp only [polyCAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      ContinuousMap.coe_mk, polyFun_X]
    exact fun h => hii (Complex.ofReal_injective h)
  first
  | exact ⟨_, ⟨polyCAlgHom (X ii), ⟨X ii, rfl⟩, rfl⟩, hval⟩
  | exact ⟨polyCAlgHom (X ii), ⟨X ii, rfl⟩, hval⟩

/-- Polynomials are dense in `L²(S²; ℂ)`. -/
theorem polySpace_dense : (⨆ NN, polySpace NN).topologicalClosure = ⊤ := by
  haveI : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  have hsup : (⨆ NN, polySpace NN) = LinearMap.range polyL2 := by
    apply le_antisymm
    · refine iSup_le fun NN => ?_
      rintro _ ⟨pp, _, rfl⟩
      exact ⟨pp, rfl⟩
    · rintro _ ⟨pp, rfl⟩
      exact le_iSup polySpace pp.totalDegree
        ⟨pp, by rw [SetLike.mem_coe, mem_restrictTotalDegree], rfl⟩
  let T : C(S2, ℂ) →L[ℂ] L2S := ContinuousMap.toLp 2 sphereMeasure ℂ
  have hdenseT : DenseRange T :=
    ContinuousMap.toLp_denseRange ℂ sphereMeasure ℂ (by simp : (2 : ENNReal) ≠ ⊤)
  have hdenseA : Dense (polyStarSubalgebra : Set C(S2, ℂ)) := by
    intro f
    have hf : f ∈ polyStarSubalgebra.topologicalClosure := by
      rw [polyStarSubalgebra_dense]; trivial
    exact hf
  have hdenseImg : Dense (T '' (polyStarSubalgebra : Set C(S2, ℂ))) := by
    rw [dense_iff_closure_eq]
    apply Set.univ_subset_iff.mp
    calc
      Set.univ = closure (Set.range T) := hdenseT.closure_eq.symm
      _ = closure (T '' Set.univ) := by rw [Set.image_univ]
      _ = closure (T '' closure (polyStarSubalgebra : Set C(S2, ℂ))) := by
        rw [hdenseA.closure_eq]
      _ ⊆ closure (closure (T '' (polyStarSubalgebra : Set C(S2, ℂ)))) :=
        closure_mono (image_closure_subset_closure_image T.continuous)
      _ = closure (T '' (polyStarSubalgebra : Set C(S2, ℂ))) := closure_closure
  have hsub : T '' (polyStarSubalgebra : Set C(S2, ℂ)) ⊆ (LinearMap.range polyL2 : Set L2S) := by
    rintro _ ⟨_, ⟨pp, rfl⟩, rfl⟩
    refine ⟨pp, ?_⟩
    symm
    apply MeasureTheory.Lp.ext
    have h1 : (T (polyCAlgHom pp) : S2 → ℂ) =ᵐ[sphereMeasure] polyCAlgHom pp := by
      first
      | exact ContinuousMap.coeFn_toLp sphereMeasure (polyCAlgHom pp)
      | exact ContinuousMap.coeFn_toLp sphereMeasure ℂ (polyCAlgHom pp)
      | exact ContinuousMap.coeFn_toLp sphereMeasure 2 ℂ (polyCAlgHom pp)
      | exact ContinuousMap.coeFn_toLp sphereMeasure 2 (polyCAlgHom pp)
      | exact ContinuousMap.coeFn_toLp sphereMeasure (p := 2) (𝕜 := ℂ) (polyCAlgHom pp)
    filter_upwards [h1, (memLp_polyFun pp).coeFn_toLp] with ww hw1 hw2
    exact hw1.trans hw2.symm
  rw [hsup, eq_top_iff]
  intro x _
  exact closure_mono hsub (hdenseImg x)

end DynamoLaws
