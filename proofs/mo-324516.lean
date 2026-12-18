import OMAStatements.S_mo_324516

open OMA.S_mo_324516

namespace OMA.P_mo_324516

section Regularity

variable {k : Type*} [CommRing k]

private def isolateEquiv (n : ℕ) (i : Fin n) :
    Fin n ≃ Option { r : Fin n // r ≠ i } where
  toFun r := if h : r = i then none else some ⟨r, h⟩
  invFun
    | none => i
    | some r => r.1
  left_inv r := by
    by_cases h : r = i
    · simp [h]
    · simp [h]
  right_inv x := by
    cases x with
    | none => simp
    | some r => simp [r.2]

private noncomputable def isolateVar (n : ℕ) (i : Fin n) :
    PRing k n ≃ₐ[k] Polynomial (MvPolynomial { r : Fin n // r ≠ i } k) :=
  (MvPolynomial.renameEquiv k (isolateEquiv n i)).trans (MvPolynomial.optionEquivLeft k _)

private lemma isolateVar_sVar_self (n : ℕ) (i : Fin n) :
    isolateVar (k := k) n i (sVar k n i) = Polynomial.X := by
  simp [isolateVar, sVar, isolateEquiv, MvPolynomial.optionEquivLeft_X_none]

private lemma isolateVar_sVar_ne (n : ℕ) {i j : Fin n} (h : j ≠ i) :
    isolateVar (k := k) n i (sVar k n j) = Polynomial.C (MvPolynomial.X ⟨j, h⟩) := by
  simp [isolateVar, sVar, isolateEquiv, h, MvPolynomial.optionEquivLeft_X_some]

private lemma isolateVar_C (n : ℕ) (i : Fin n) (c : k) :
    isolateVar (k := k) n i (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  change isolateVar (k := k) n i (algebraMap k (PRing k n) c) = _
  rw [AlgEquiv.commutes]
  rfl

private lemma isRegular_of_algEquiv {A B : Type*} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) {x : A} (hx : IsRegular (e x)) :
    IsRegular x := by
  constructor
  · intro a b hab
    apply e.injective
    apply hx.left
    simpa [map_mul] using congrArg e hab
  · intro a b hab
    apply e.injective
    apply hx.right
    simpa [map_mul] using congrArg e hab

private lemma isRegular_sub_sVar {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsRegular (sVar k n i - sVar k n j) := by
  apply isRegular_of_algEquiv (isolateVar (k := k) n i)
  rw [map_sub, isolateVar_sVar_self, isolateVar_sVar_ne n hij.symm]
  exact (Polynomial.monic_X_sub_C _).isRegular

private lemma isRegular_quad_sVar {n : ℕ} (α β : k) (i : Fin n) :
    IsRegular (sVar k n i ^ 2 + MvPolynomial.C β * sVar k n i + MvPolynomial.C α) := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · constructor
    · intro a b _; exact Subsingleton.elim a b
    · intro a b _; exact Subsingleton.elim a b
  · apply isRegular_of_algEquiv (isolateVar (k := k) n i)
    rw [map_add, map_add, map_pow, map_mul, isolateVar_sVar_self, isolateVar_C, isolateVar_C]
    haveI : Nontrivial (MvPolynomial { r : Fin n // r ≠ i } k) :=
      MvPolynomial.C_injective (σ := { r : Fin n // r ≠ i }) (R := k) |>.nontrivial
    have hmon : Polynomial.Monic
        (Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.C β) * Polynomial.X +
          Polynomial.C (MvPolynomial.C α) :
          Polynomial (MvPolynomial { r : Fin n // r ≠ i } k)) := by
      rw [add_assoc]
      apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
      calc
        (Polynomial.C (MvPolynomial.C β) * Polynomial.X + Polynomial.C (MvPolynomial.C α)).degree
            ≤ max (Polynomial.C (MvPolynomial.C β) * Polynomial.X).degree
                (Polynomial.C (MvPolynomial.C α)).degree := Polynomial.degree_add_le _ _
        _ < (Polynomial.X ^ 2 : Polynomial (MvPolynomial { r : Fin n // r ≠ i } k)).degree := by
          rw [Polynomial.degree_X_pow]
          refine max_lt ?_ ?_
          · calc
              (Polynomial.C (MvPolynomial.C β) * Polynomial.X).degree
                  ≤ (Polynomial.C (MvPolynomial.C β)).degree + Polynomial.X.degree :=
                Polynomial.degree_mul_le _ _
              _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
              _ < 2 := by decide
          · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    exact hmon.isRegular

private lemma diffSubmonoid_le_nonZeroDivisors (n : ℕ) :
    diffSubmonoid k n ≤ nonZeroDivisors (PRing k n) := by
  rw [diffSubmonoid, Submonoid.closure_le]
  rintro _ ⟨i, j, hij, rfl⟩
  exact (isRegular_sub_sVar (k := k) (ne_of_lt hij)).mem_nonZeroDivisors

private lemma algebraMap_PRing_LRing_injective (n : ℕ) :
    Function.Injective (algebraMap (PRing k n) (LRing k n)) :=
  IsLocalization.injective (LRing k n) (diffSubmonoid_le_nonZeroDivisors (k := k) n)

end Regularity

section ValidSpan

variable {k : Type*} [CommRing k]

private def IsValid {n : ℕ} (m : Pair n →₀ ℕ) : Prop :=
  ∀ (i j l : Fin n) (hij : i < j) (hjl : j < l),
    m ⟨(i, l), lt_trans hij hjl⟩ = 0 ∨ m ⟨(j, l), hjl⟩ = 0

private def weight {n : ℕ} (m : Pair n →₀ ℕ) : ℕ :=
  m.sum (fun p e => e * (p.1.2.val + 1))

private lemma weight_add {n : ℕ} (m₁ m₂ : Pair n →₀ ℕ) :
    weight (m₁ + m₂) = weight m₁ + weight m₂ :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma weight_single {n : ℕ} (p : Pair n) (e : ℕ) :
    weight (Finsupp.single p e) = e * (p.1.2.val + 1) :=
  Finsupp.sum_single_index (zero_mul _)

private lemma support_C_mul_subset {n : ℕ} {c : k} {p : XRing k n} {d : Pair n →₀ ℕ}
    (hd : d ∈ (MvPolynomial.C c * p).support) : d ∈ p.support := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hd
  exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hd)

private lemma monomial_congr_valid (α β : k) (n : ℕ) (m : Pair n →₀ ℕ) :
    ∃ f : XRing k n, (∀ d ∈ f.support, IsValid d) ∧
      Ideal.Quotient.mk (subdivIdeal k α β n) (MvPolynomial.monomial m 1) =
        Ideal.Quotient.mk (subdivIdeal k α β n) f := by
  induction hw : weight m using Nat.strong_induction_on generalizing m with
  | h w ih =>
    by_cases hval : IsValid m
    · refine ⟨MvPolynomial.monomial m 1, ?_, rfl⟩
      intro d hd
      have hdm : d = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      rwa [hdm]
    · unfold IsValid at hval
      push_neg at hval
      rcases hval with ⟨i, j, l, hij, hjl, hil_ne, hjl_ne⟩
      set p_il : Pair n := ⟨(i, l), lt_trans hij hjl⟩
      set p_jl : Pair n := ⟨(j, l), hjl⟩
      set p_ij : Pair n := ⟨(i, j), hij⟩
      have hp_ne : p_il ≠ p_jl := by
        intro heq
        have : i = j := congrArg (fun p => p.1.1) heq
        exact ne_of_lt hij this
      set m' : Pair n →₀ ℕ := m - Finsupp.single p_il 1 - Finsupp.single p_jl 1
      have hm_eq : m = m' + Finsupp.single p_il 1 + Finsupp.single p_jl 1 := by
        ext q
        simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        by_cases h1 : p_il = q
        · subst h1
          simp [hp_ne.symm]
          omega
        · by_cases h2 : p_jl = q
          · subst h2
            simp [hp_ne]
            omega
          · simp [h1, h2]
      have hw_eq : w = weight m' + (l.val + 1) + (l.val + 1) := by
        rw [← hw, hm_eq, weight_add, weight_add, weight_single, weight_single]
        simp [p_il, p_jl]
      have hlt1 : weight (m' + Finsupp.single p_ij 1 + Finsupp.single p_jl 1) < w := by
        rw [weight_add, weight_add, weight_single, weight_single, hw_eq]
        simp only [p_ij, p_jl, one_mul]
        have : j.val < l.val := hjl
        omega
      have hlt2 : weight (m' + Finsupp.single p_il 1 + Finsupp.single p_ij 1) < w := by
        rw [weight_add, weight_add, weight_single, weight_single, hw_eq]
        simp only [p_il, p_ij, one_mul]
        have : j.val < l.val := hjl
        omega
      have hlt3 : weight (m' + Finsupp.single p_il 1) < w := by
        rw [weight_add, weight_single, hw_eq]
        simp only [p_il, one_mul]
        omega
      have hlt4 : weight m' < w := by
        rw [hw_eq]
        omega
      obtain ⟨f₁, hf₁, hq₁⟩ := ih _ hlt1 _ rfl
      obtain ⟨f₂, hf₂, hq₂⟩ := ih _ hlt2 _ rfl
      obtain ⟨f₃, hf₃, hq₃⟩ := ih _ hlt3 _ rfl
      obtain ⟨f₄, hf₄, hq₄⟩ := ih _ hlt4 _ rfl
      refine ⟨f₁ - f₂ - MvPolynomial.C β * f₃ - MvPolynomial.C α * f₄, ?_, ?_⟩
      · intro d hd
        have hsub1 := Finsupp.support_sub hd
        rcases Finset.mem_union.mp hsub1 with h123 | h4
        · rcases Finset.mem_union.mp (Finsupp.support_sub h123) with h12 | h3
          · rcases Finset.mem_union.mp (Finsupp.support_sub h12) with h1 | h2
            · exact hf₁ d h1
            · exact hf₂ d h2
          · exact hf₃ d (support_C_mul_subset h3)
        · exact hf₄ d (support_C_mul_subset h4)
      · have hrel_mem : subdivRel k α β n i j l hij hjl ∈ subdivIdeal k α β n :=
          Ideal.subset_span ⟨i, j, l, hij, hjl, rfl⟩
        have hrel_zero :
            Ideal.Quotient.mk (subdivIdeal k α β n) (subdivRel k α β n i j l hij hjl) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hrel_mem
        have hquad :
            Ideal.Quotient.mk (subdivIdeal k α β n)
              (MvPolynomial.monomial (Finsupp.single p_il 1) (1 : k) *
                MvPolynomial.monomial (Finsupp.single p_jl 1) 1) =
            Ideal.Quotient.mk (subdivIdeal k α β n)
              (MvPolynomial.monomial (Finsupp.single p_ij 1) (1 : k) *
                  MvPolynomial.monomial (Finsupp.single p_jl 1) 1 -
                MvPolynomial.monomial (Finsupp.single p_il 1) 1 *
                  MvPolynomial.monomial (Finsupp.single p_ij 1) 1 -
                MvPolynomial.C β * MvPolynomial.monomial (Finsupp.single p_il 1) 1 -
                MvPolynomial.C α) := by
          rw [← sub_eq_zero, ← map_sub]
          have hident :
              MvPolynomial.monomial (Finsupp.single p_il 1) (1 : k) *
                  MvPolynomial.monomial (Finsupp.single p_jl 1) 1 -
                (MvPolynomial.monomial (Finsupp.single p_ij 1) 1 *
                    MvPolynomial.monomial (Finsupp.single p_jl 1) 1 -
                  MvPolynomial.monomial (Finsupp.single p_il 1) 1 *
                    MvPolynomial.monomial (Finsupp.single p_ij 1) 1 -
                  MvPolynomial.C β * MvPolynomial.monomial (Finsupp.single p_il 1) 1 -
                  MvPolynomial.C α) =
              - subdivRel k α β n i j l hij hjl := by
            simp only [subdivRel, xVar, MvPolynomial.X, p_il, p_jl, p_ij]
            ring
          rw [hident, map_neg, hrel_zero, neg_zero]
        have hm_mul :
            MvPolynomial.monomial m (1 : k) =
              MvPolynomial.monomial m' 1 *
                (MvPolynomial.monomial (Finsupp.single p_il 1) 1 *
                  MvPolynomial.monomial (Finsupp.single p_jl 1) 1) := by
          rw [MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, mul_one,
            ← add_assoc, ← hm_eq]
        rw [hm_mul, map_mul, hquad, ← map_mul]
        have hexp :
            MvPolynomial.monomial m' (1 : k) *
              (MvPolynomial.monomial (Finsupp.single p_ij 1) 1 *
                  MvPolynomial.monomial (Finsupp.single p_jl 1) 1 -
                MvPolynomial.monomial (Finsupp.single p_il 1) 1 *
                  MvPolynomial.monomial (Finsupp.single p_ij 1) 1 -
                MvPolynomial.C β * MvPolynomial.monomial (Finsupp.single p_il 1) 1 -
                MvPolynomial.C α) =
            MvPolynomial.monomial (m' + Finsupp.single p_ij 1 + Finsupp.single p_jl 1) 1 -
              MvPolynomial.monomial (m' + Finsupp.single p_il 1 + Finsupp.single p_ij 1) 1 -
              MvPolynomial.C β * MvPolynomial.monomial (m' + Finsupp.single p_il 1) 1 -
              MvPolynomial.C α * MvPolynomial.monomial m' 1 := by
          simp only [mul_sub, mul_left_comm _ (MvPolynomial.C _), ← mul_assoc,
            MvPolynomial.monomial_mul, mul_one, add_assoc]
          ring
        rw [hexp, map_sub, map_sub, map_sub, map_mul, map_mul, hq₁, hq₂, hq₃, hq₄]
        simp only [map_sub, map_mul]

private lemma exists_valid_rep (α β : k) (n : ℕ) (g : XRing k n) :
    ∃ f : XRing k n, (∀ d ∈ f.support, IsValid d) ∧
      Ideal.Quotient.mk (subdivIdeal k α β n) g =
        Ideal.Quotient.mk (subdivIdeal k α β n) f := by
  classical
  have hsum : g = ∑ d ∈ g.support, MvPolynomial.C (g.coeff d) * MvPolynomial.monomial d 1 := by
    conv_lhs => rw [MvPolynomial.as_sum g]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.C_mul_monomial, mul_one]
  choose F hF_val hF_eq using fun d => monomial_congr_valid (k := k) α β n d
  refine ⟨∑ d ∈ g.support, MvPolynomial.C (g.coeff d) * F d, ?_, ?_⟩
  · intro m hm
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨d, _, hmd⟩
    exact hF_val d m (support_C_mul_subset hmd)
  · conv_lhs => rw [hsum]
    simp only [map_sum, map_mul, hF_eq]

end ValidSpan

section LinearIndependence

variable {k : Type*} [CommRing k]

private noncomputable def numP (α β : k) (n : ℕ) (p : Pair n) : PRing k n :=
  sVar k n p.1.1 * sVar k n p.1.2 + MvPolynomial.C β * sVar k n p.1.2 + MvPolynomial.C α

private noncomputable def denP (n : ℕ) (p : Pair n) : PRing k n :=
  sVar k n p.1.1 - sVar k n p.1.2

private lemma denP_mem (n : ℕ) (p : Pair n) :
    denP (k := k) n p ∈ diffSubmonoid k n :=
  Submonoid.subset_closure ⟨p.1.1, p.1.2, p.2, rfl⟩

private lemma imgX_eq_mk (α β : k) (n : ℕ) (p : Pair n) :
    imgX k α β n p = Localization.mk (numP α β n p) ⟨denP n p, denP_mem n p⟩ := rfl

private lemma algebraMap_denP_mul_imgX (α β : k) (n : ℕ) (p : Pair n) :
    algebraMap (PRing k n) (LRing k n) (denP n p) * imgX k α β n p =
      algebraMap (PRing k n) (LRing k n) (numP α β n p) := by
  rw [imgX_eq_mk, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [mul_comm]⟩

private lemma cleared_monomial (α β : k) (n : ℕ) (N : Pair n → ℕ)
    (d : Pair n →₀ ℕ) (hd : ∀ p, d p ≤ N p) :
    algebraMap (PRing k n) (LRing k n) (∏ p : Pair n, (denP n p) ^ (N p)) *
      mapAPre k α β n (MvPolynomial.monomial d 1) =
    algebraMap (PRing k n) (LRing k n)
      (∏ p : Pair n, (numP α β n p) ^ (d p) * (denP n p) ^ (N p - d p)) := by
  rw [mapAPre, MvPolynomial.aeval_monomial, map_one, one_mul]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support) _ (fun _ _ => pow_zero _)]
  simp only [map_prod, map_mul, map_pow]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hsplit : N p = d p + (N p - d p) := (Nat.add_sub_of_le (hd p)).symm
  conv_lhs => rw [hsplit, pow_add, mul_right_comm, ← mul_pow, algebraMap_denP_mul_imgX]

private lemma cleared_poly (α β : k) (n : ℕ) (N : Pair n → ℕ)
    (f : XRing k n) (hf : ∀ d ∈ f.support, ∀ p, d p ≤ N p) :
    algebraMap (PRing k n) (LRing k n) (∏ p : Pair n, (denP n p) ^ (N p)) *
      mapAPre k α β n f =
    algebraMap (PRing k n) (LRing k n)
      (∑ d ∈ f.support, MvPolynomial.C (f.coeff d) *
        ∏ p : Pair n, (numP α β n p) ^ (d p) * (denP n p) ^ (N p - d p)) := by
  have hsum : f = ∑ d ∈ f.support, MvPolynomial.C (f.coeff d) * MvPolynomial.monomial d 1 := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.C_mul_monomial, mul_one]
  conv_lhs => rw [hsum]
  simp only [map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hC : mapAPre k α β n (MvPolynomial.C (f.coeff d)) =
      algebraMap (PRing k n) (LRing k n) (MvPolynomial.C (f.coeff d)) := by
    rw [mapAPre, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply k (PRing k n) (LRing k n),
      MvPolynomial.algebraMap_eq]
  rw [hC, mul_left_comm, cleared_monomial α β n N d (hf d hd)]

private def castPair {n : ℕ} (q : Pair n) : Pair (n + 1) :=
  ⟨(q.1.1.castSucc, q.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr q.2⟩

private lemma castPair_injective (n : ℕ) : Function.Injective (@castPair n) := by
  intro q₁ q₂ h
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.castSucc_injective n (congrArg (fun p => p.1.1) h)
  · exact Fin.castSucc_injective n (congrArg (fun p => p.1.2) h)

private def lastPair {n : ℕ} (i : Fin n) : Pair (n + 1) :=
  ⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩

private lemma lastPair_injective (n : ℕ) : Function.Injective (@lastPair n) := by
  intro i₁ i₂ h
  exact Fin.castSucc_injective n (congrArg (fun p => p.1.1) h)

private lemma castPair_ne_lastPair {n : ℕ} (q : Pair n) (i : Fin n) :
    castPair q ≠ lastPair i := by
  intro h
  have : q.1.2.castSucc = Fin.last n := congrArg (fun p => p.1.2) h
  exact Fin.castSucc_ne_last q.1.2 this

private def pairSplitEquiv (n : ℕ) : Pair n ⊕ Fin n ≃ Pair (n + 1) where
  toFun
    | Sum.inl q => castPair q
    | Sum.inr i => lastPair i
  invFun p :=
    if h : p.1.2 = Fin.last n then
      Sum.inr (p.1.1.castPred (by
        intro h1
        have := p.2
        rw [h, h1] at this
        exact lt_irrefl _ this))
    else
      Sum.inl ⟨(p.1.1.castPred (by
        intro h1
        have := p.2
        rw [h1] at this
        exact not_lt_of_ge (Fin.le_last p.1.2) this), p.1.2.castPred h), by
        have hlt : p.1.1 < p.1.2 := p.2
        rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred, Fin.castSucc_castPred]
        exact hlt⟩
  left_inv x := by
    cases x with
    | inl q =>
      simp only [castPair, Fin.castSucc_ne_last, ↓reduceDIte]
      apply congrArg Sum.inl
      apply Subtype.ext
      apply Prod.ext <;> simp [Fin.castPred_castSucc]
    | inr i =>
      simp only [lastPair, ↓reduceDIte, Fin.castPred_castSucc]
  right_inv p := by
    by_cases h : p.1.2 = Fin.last n
    · simp only [h, ↓reduceDIte, lastPair]
      apply Subtype.ext
      apply Prod.ext
      · exact Fin.castSucc_castPred _ _
      · exact h.symm
    · simp only [h, ↓reduceDIte, castPair]
      apply Subtype.ext
      apply Prod.ext
      · exact Fin.castSucc_castPred _ _
      · exact Fin.castSucc_castPred _ _

private noncomputable def restrictMon {n : ℕ} (d : Pair (n + 1) →₀ ℕ) : Pair n →₀ ℕ :=
  Finsupp.comapDomain castPair d (castPair_injective n).injOn

private lemma restrictMon_apply {n : ℕ} (d : Pair (n + 1) →₀ ℕ) (q : Pair n) :
    restrictMon d q = d (castPair q) := rfl

private lemma isValid_restrictMon {n : ℕ} {d : Pair (n + 1) →₀ ℕ} (hd : IsValid d) :
    IsValid (restrictMon d) := by
  intro i j l hij hjl
  exact hd i.castSucc j.castSucc l.castSucc
    (Fin.castSucc_lt_castSucc_iff.mpr hij) (Fin.castSucc_lt_castSucc_iff.mpr hjl)

private lemma isValid_lastPair_unique {n : ℕ} {d : Pair (n + 1) →₀ ℕ} (hd : IsValid d)
    {i j : Fin n} (hij : i ≠ j) (hi : d (lastPair i) ≠ 0) :
    d (lastPair j) = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · rcases hd i.castSucc j.castSucc (Fin.last n)
        (Fin.castSucc_lt_castSucc_iff.mpr h) (Fin.castSucc_lt_last j) with h1 | h2
    · exact absurd h1 hi
    · exact h2
  · rcases hd j.castSucc i.castSucc (Fin.last n)
        (Fin.castSucc_lt_castSucc_iff.mpr h) (Fin.castSucc_lt_last i) with h1 | h2
    · exact h1
    · exact absurd h2 hi

private lemma prod_pair_succ {M : Type*} [CommMonoid M] (n : ℕ) (g : Pair (n + 1) → M) :
    ∏ p : Pair (n + 1), g p =
      (∏ q : Pair n, g (castPair q)) * (∏ i : Fin n, g (lastPair i)) := by
  rw [← (pairSplitEquiv n).prod_comp, Fintype.prod_sum_type]
  rfl

private noncomputable def evalAt {n : ℕ} (i₀ : Fin n) : PRing k (n + 1) →ₐ[k] PRing k n :=
  MvPolynomial.aeval (Fin.snoc (fun i : Fin n => sVar k n i) (sVar k n i₀))

private lemma evalAt_sVar_castSucc {n : ℕ} (i₀ j : Fin n) :
    evalAt (k := k) i₀ (sVar k (n + 1) j.castSucc) = sVar k n j := by
  simp [evalAt, sVar, Fin.snoc_castSucc]

private lemma evalAt_sVar_last {n : ℕ} (i₀ : Fin n) :
    evalAt (k := k) i₀ (sVar k (n + 1) (Fin.last n)) = sVar k n i₀ := by
  simp [evalAt, sVar, Fin.snoc_last]

private lemma evalAt_C {n : ℕ} (i₀ : Fin n) (c : k) :
    evalAt (k := k) i₀ (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [evalAt, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

private lemma evalAt_numP_castPair (α β : k) {n : ℕ} (i₀ : Fin n) (q : Pair n) :
    evalAt (k := k) i₀ (numP α β (n + 1) (castPair q)) = numP α β n q := by
  simp only [numP, castPair, map_add, map_mul, evalAt_sVar_castSucc, evalAt_C]

private lemma evalAt_denP_castPair {n : ℕ} (i₀ : Fin n) (q : Pair n) :
    evalAt (k := k) i₀ (denP (n + 1) (castPair q)) = denP n q := by
  simp only [denP, castPair, map_sub, evalAt_sVar_castSucc]

private lemma evalAt_numP_lastPair_self (α β : k) {n : ℕ} (i₀ : Fin n) :
    evalAt (k := k) i₀ (numP α β (n + 1) (lastPair i₀)) =
      sVar k n i₀ ^ 2 + MvPolynomial.C β * sVar k n i₀ + MvPolynomial.C α := by
  simp only [numP, lastPair, map_add, map_mul, evalAt_sVar_castSucc, evalAt_sVar_last, evalAt_C,
    sq]

private lemma evalAt_denP_lastPair_self {n : ℕ} (i₀ : Fin n) :
    evalAt (k := k) i₀ (denP (n + 1) (lastPair i₀)) = 0 := by
  simp only [denP, lastPair, map_sub, evalAt_sVar_castSucc, evalAt_sVar_last, sub_self]

private lemma evalAt_denP_lastPair {n : ℕ} (i₀ j : Fin n) :
    evalAt (k := k) i₀ (denP (n + 1) (lastPair j)) = sVar k n j - sVar k n i₀ := by
  simp only [denP, lastPair, map_sub, evalAt_sVar_castSucc, evalAt_sVar_last]

private lemma rename_numP_castPair (α β : k) {n : ℕ} (q : Pair n) :
    MvPolynomial.rename Fin.castSucc (numP α β n q) = numP α β (n + 1) (castPair q) := by
  simp [numP, sVar, castPair]

private lemma rename_denP_castPair {n : ℕ} (q : Pair n) :
    MvPolynomial.rename Fin.castSucc (denP (k := k) n q) = denP (k := k) (n + 1) (castPair q) := by
  simp [denP, sVar, castPair]

private lemma valid_mapAPre_eq_zero (α β : k) :
    ∀ (n : ℕ) (f : XRing k n),
      (∀ d ∈ f.support, IsValid d) → mapAPre k α β n f = 0 → f = 0 := by
  intro n
  induction n with
  | zero =>
    intro f _ hmap
    have hEmpty : IsEmpty (Pair 0) := ⟨fun p => Fin.elim0 p.1.1⟩
    have hSub : Subsingleton (Pair 0 →₀ ℕ) := inferInstance
    have hfC : f = MvPolynomial.C (f.coeff 0) := by
      ext d
      have hd0 : d = 0 := Subsingleton.elim d 0
      subst hd0
      simp
    rw [hfC] at hmap ⊢
    have h0 : algebraMap (PRing k 0) (LRing k 0) (MvPolynomial.C (f.coeff 0)) = 0 := by
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k (PRing k 0) (LRing k 0)]
      simpa [mapAPre, MvPolynomial.aeval_C] using hmap
    have h1 : MvPolynomial.C (f.coeff 0) = (0 : PRing k 0) :=
      algebraMap_PRing_LRing_injective (k := k) 0 (by simpa using h0)
    have h2 : f.coeff 0 = 0 := MvPolynomial.C_injective (Fin 0) k (by simpa using h1)
    simp [h2]
  | succ n ih =>
    classical
    intro f hf hmap
    set N : Pair (n + 1) → ℕ := fun p => f.support.sup (fun d => d p)
    have hN_le : ∀ d ∈ f.support, ∀ p, d p ≤ N p :=
      fun d hd p => Finset.le_sup (f := fun d => d p) hd
    have hcleared_L :
        algebraMap (PRing k (n + 1)) (LRing k (n + 1))
          (∑ d ∈ f.support, MvPolynomial.C (f.coeff d) *
            ∏ p : Pair (n + 1), (numP α β (n + 1) p) ^ (d p) *
              (denP (n + 1) p) ^ (N p - d p)) = 0 := by
      rw [← cleared_poly α β (n + 1) N f hN_le, hmap, mul_zero]
    have hcleared :
        ∑ d ∈ f.support, MvPolynomial.C (f.coeff d) *
          ∏ p : Pair (n + 1), (numP α β (n + 1) p) ^ (d p) *
            (denP (n + 1) p) ^ (N p - d p) = 0 :=
      algebraMap_PRing_LRing_injective (k := k) (n + 1) (by simpa using hcleared_L)
    have hN_last_zero : ∀ i₀ : Fin n, N (lastPair i₀) = 0 := by
      intro i₀
      by_contra hE_ne
      set E := N (lastPair i₀)
      have hE_pos : 0 < E := Nat.pos_of_ne_zero hE_ne
      set S_top := f.support.filter (fun d => d (lastPair i₀) = E)
      have hS_nonempty : S_top.Nonempty := by
        have hf_ne : f.support.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          simp [E, N, hempty] at hE_ne
        obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup f.support hf_ne (fun d => d (lastPair i₀))
        exact ⟨d, Finset.mem_filter.mpr ⟨hd, hdeq.symm⟩⟩
      have hrestrict_inj : Set.InjOn restrictMon (S_top : Set (Pair (n + 1) →₀ ℕ)) := by
        intro d₁ hd₁ d₂ hd₂ hreq
        have hd₁' := Finset.mem_filter.mp hd₁
        have hd₂' := Finset.mem_filter.mp hd₂
        ext p
        rw [← (pairSplitEquiv n).apply_symm_apply p]
        cases hsp : (pairSplitEquiv n).symm p with
        | inl q =>
          change d₁ (castPair q) = d₂ (castPair q)
          exact congrFun (congrArg DFunLike.coe hreq) q
        | inr j =>
          change d₁ (lastPair j) = d₂ (lastPair j)
          by_cases hji : j = i₀
          · subst hji; rw [hd₁'.2, hd₂'.2]
          · have h1 := isValid_lastPair_unique (hf d₁ hd₁'.1) (Ne.symm hji)
              (by rw [hd₁'.2]; exact hE_ne)
            have h2 := isValid_lastPair_unique (hf d₂ hd₂'.1) (Ne.symm hji)
              (by rw [hd₂'.2]; exact hE_ne)
            rw [h1, h2]
      have hev := congrArg (evalAt (k := k) i₀) hcleared
      rw [map_zero, map_sum] at hev
      have hev_filter :
          ∑ d ∈ S_top, evalAt (k := k) i₀ (MvPolynomial.C (f.coeff d) *
            ∏ p : Pair (n + 1), (numP α β (n + 1) p) ^ (d p) *
              (denP (n + 1) p) ^ (N p - d p)) = 0 := by
        rw [← hev]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
        have hlt : d (lastPair i₀) < E := by
          have hle := hN_le d hd (lastPair i₀)
          have hne : d (lastPair i₀) ≠ E := fun heq => hnot (Finset.mem_filter.mpr ⟨hd, heq⟩)
          omega
        rw [map_mul, map_prod, prod_pair_succ]
        have hzero_fac :
            ∏ j : Fin n, evalAt (k := k) i₀
              ((numP α β (n + 1) (lastPair j)) ^ (d (lastPair j)) *
                (denP (n + 1) (lastPair j)) ^ (N (lastPair j) - d (lastPair j))) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i₀)
          rw [map_mul, map_pow, map_pow, evalAt_denP_lastPair_self,
            zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
        rw [hzero_fac, mul_zero, mul_zero]
      have hfactor :
          (sVar k n i₀ ^ 2 + MvPolynomial.C β * sVar k n i₀ + MvPolynomial.C α) ^ E *
            (∏ j ∈ Finset.univ.erase i₀, (sVar k n j - sVar k n i₀) ^ (N (lastPair j))) *
            (∑ d ∈ S_top, MvPolynomial.C (f.coeff d) *
              ∏ q : Pair n, (numP α β n q) ^ (restrictMon d q) *
                (denP n q) ^ (N (castPair q) - restrictMon d q)) = 0 := by
        rw [← hev_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd' := Finset.mem_filter.mp hd
        rw [map_mul, map_prod, prod_pair_succ]
        have hC : evalAt (k := k) i₀ (MvPolynomial.C (f.coeff d)) = MvPolynomial.C (f.coeff d) := by
          simp [evalAt, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        rw [hC]
        have hcast :
            ∏ q : Pair n, evalAt (k := k) i₀
              ((numP α β (n + 1) (castPair q)) ^ (d (castPair q)) *
                (denP (n + 1) (castPair q)) ^ (N (castPair q) - d (castPair q))) =
            ∏ q : Pair n, (numP α β n q) ^ (restrictMon d q) *
              (denP n q) ^ (N (castPair q) - restrictMon d q) := by
          refine Finset.prod_congr rfl fun q _ => ?_
          rw [map_mul, map_pow, map_pow, evalAt_numP_castPair, evalAt_denP_castPair]
          rfl
        have hlast :
            ∏ j : Fin n, evalAt (k := k) i₀
              ((numP α β (n + 1) (lastPair j)) ^ (d (lastPair j)) *
                (denP (n + 1) (lastPair j)) ^ (N (lastPair j) - d (lastPair j))) =
            (sVar k n i₀ ^ 2 + MvPolynomial.C β * sVar k n i₀ + MvPolynomial.C α) ^ E *
              (∏ j ∈ Finset.univ.erase i₀, (sVar k n j - sVar k n i₀) ^ (N (lastPair j))) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          congr 1
          · rw [map_mul, map_pow, map_pow, evalAt_numP_lastPair_self, hd'.2, Nat.sub_self,
              pow_zero, mul_one]
          · refine Finset.prod_congr rfl fun j hj => ?_
            have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
            have hdj : d (lastPair j) = 0 :=
              isValid_lastPair_unique (hf d hd'.1) (Ne.symm hji) (by rw [hd'.2]; exact hE_ne)
            rw [hdj, pow_zero, one_mul, Nat.sub_zero, map_pow, evalAt_denP_lastPair]
        rw [hcast, hlast]
        ring
      have hreg_quad :
          IsRegular ((sVar k n i₀ ^ 2 + MvPolynomial.C β * sVar k n i₀ + MvPolynomial.C α) ^ E) :=
        (isRegular_quad_sVar (k := k) α β i₀).pow E
      have hreg_prod :
          IsRegular (∏ j ∈ Finset.univ.erase i₀, (sVar k n j - sVar k n i₀) ^ (N (lastPair j))) := by
        apply IsRegular.prod
        intro j hj
        exact (isRegular_sub_sVar (k := k) (Finset.mem_erase.mp hj).1).pow _
      have hsum_zero :
          ∑ d ∈ S_top, MvPolynomial.C (f.coeff d) *
            ∏ q : Pair n, (numP α β n q) ^ (restrictMon d q) *
              (denP n q) ^ (N (castPair q) - restrictMon d q) = 0 := by
        apply (hreg_quad.mul hreg_prod).left
        simpa [mul_zero] using hfactor
      set f_top : XRing k n := ∑ d ∈ S_top, MvPolynomial.monomial (restrictMon d) (f.coeff d)
      have hf_top_coeff : ∀ d ∈ S_top, f_top.coeff (restrictMon d) = f.coeff d := by
        intro d hd
        simp only [f_top, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single d]
        · simp
        · intro d' hd' hne
          rw [if_neg]
          intro heq
          exact hne (hrestrict_inj hd' hd heq)
        · intro habs; exact absurd hd habs
      have hf_top_supp : f_top.support = S_top.image restrictMon := by
        ext m
        simp only [MvPolynomial.mem_support_iff, Finset.mem_image]
        constructor
        · intro hm
          have hsub : m ∈ (∑ d ∈ S_top, MvPolynomial.monomial (restrictMon d) (f.coeff d)).support :=
            MvPolynomial.mem_support_iff.mpr hm
          rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hsub) with ⟨d, hd, hmd⟩
          have hmeq : m = restrictMon d := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmd)
          exact ⟨d, hd, hmeq.symm⟩
        · rintro ⟨d, hd, rfl⟩
          rw [hf_top_coeff d hd]
          exact MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hd).1
      have hf_top_valid : ∀ m ∈ f_top.support, IsValid m := by
        intro m hm
        rw [hf_top_supp] at hm
        rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
        exact isValid_restrictMon (hf d (Finset.mem_filter.mp hd).1)
      have hf_top_le : ∀ m ∈ f_top.support, ∀ q, m q ≤ N (castPair q) := by
        intro m hm q
        rw [hf_top_supp] at hm
        rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
        exact hN_le d (Finset.mem_filter.mp hd).1 (castPair q)
      have hcleared_top :
          algebraMap (PRing k n) (LRing k n) (∏ q : Pair n, (denP n q) ^ (N (castPair q))) *
            mapAPre k α β n f_top = 0 := by
        rw [cleared_poly α β n (fun q => N (castPair q)) f_top hf_top_le]
        rw [hf_top_supp, Finset.sum_image hrestrict_inj]
        have hcongr :
            ∑ d ∈ S_top, MvPolynomial.C (f_top.coeff (restrictMon d)) *
              ∏ q : Pair n, (numP α β n q) ^ (restrictMon d q) *
                (denP n q) ^ (N (castPair q) - restrictMon d q) = 0 := by
          rw [← hsum_zero]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [hf_top_coeff d hd]
        rw [hcongr, map_zero]
      have hden_mem : (∏ q : Pair n, (denP n q) ^ (N (castPair q))) ∈ diffSubmonoid k n :=
        Submonoid.prod_mem _ fun q _ => Submonoid.pow_mem _ (denP_mem n q) _
      have hden_unit : IsUnit (algebraMap (PRing k n) (LRing k n)
          (∏ q : Pair n, (denP n q) ^ (N (castPair q)))) :=
        IsLocalization.map_units (LRing k n) ⟨_, hden_mem⟩
      have hf_top_map_zero : mapAPre k α β n f_top = 0 :=
        hden_unit.mul_left_cancel (by simpa using hcleared_top)
      have hf_top_zero : f_top = 0 := ih f_top hf_top_valid hf_top_map_zero
      obtain ⟨d, hd⟩ := hS_nonempty
      have hcoeff0 : f.coeff d = 0 := by
        rw [← hf_top_coeff d hd, hf_top_zero, MvPolynomial.coeff_zero]
      exact MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hd).1 hcoeff0
    -- Now N (lastPair i) = 0 for all i : Fin n
    have hd_last_zero : ∀ d ∈ f.support, ∀ i : Fin n, d (lastPair i) = 0 := by
      intro d hd i
      exact Nat.eq_zero_of_le_zero (by simpa [hN_last_zero i] using hN_le d hd (lastPair i))
    have hrestrict_inj : Set.InjOn restrictMon (f.support : Set (Pair (n + 1) →₀ ℕ)) := by
      intro d₁ hd₁ d₂ hd₂ hreq
      ext p
      rw [← (pairSplitEquiv n).apply_symm_apply p]
      cases hsp : (pairSplitEquiv n).symm p with
      | inl q =>
        change d₁ (castPair q) = d₂ (castPair q)
        exact congrFun (congrArg DFunLike.coe hreq) q
      | inr j =>
        change d₁ (lastPair j) = d₂ (lastPair j)
        rw [hd_last_zero d₁ hd₁ j, hd_last_zero d₂ hd₂ j]
    set f_0 : XRing k n := ∑ d ∈ f.support, MvPolynomial.monomial (restrictMon d) (f.coeff d)
    have hf_0_coeff : ∀ d ∈ f.support, f_0.coeff (restrictMon d) = f.coeff d := by
      intro d hd
      simp only [f_0, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single d]
      · simp
      · intro d' hd' hne
        rw [if_neg]
        intro heq
        exact hne (hrestrict_inj hd' hd heq)
      · intro habs; exact absurd hd habs
    have hf_0_supp : f_0.support = f.support.image restrictMon := by
      ext m
      rw [MvPolynomial.mem_support_iff, Finset.mem_image]
      constructor
      · intro hm
        have hsub : m ∈ (∑ d ∈ f.support, MvPolynomial.monomial (restrictMon d) (f.coeff d)).support :=
          MvPolynomial.mem_support_iff.mpr hm
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hsub) with ⟨d, hd, hmd⟩
        have hmeq : m = restrictMon d := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmd)
        exact ⟨d, hd, hmeq.symm⟩
      · rintro ⟨d, hd, rfl⟩
        rw [hf_0_coeff d hd]
        exact MvPolynomial.mem_support_iff.mp hd
    have hf_0_valid : ∀ m ∈ f_0.support, IsValid m := by
      intro m hm
      rw [hf_0_supp] at hm
      rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
      exact isValid_restrictMon (hf d hd)
    have hf_0_le : ∀ m ∈ f_0.support, ∀ q, m q ≤ N (castPair q) := by
      intro m hm q
      rw [hf_0_supp] at hm
      rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
      exact hN_le d hd (castPair q)
    have hsum_rename :
        MvPolynomial.rename Fin.castSucc
          (∑ d ∈ f.support, MvPolynomial.C (f.coeff d) *
            ∏ q : Pair n, (numP α β n q) ^ (restrictMon d q) *
              (denP n q) ^ (N (castPair q) - restrictMon d q)) = 0 := by
      rw [← hcleared, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [map_mul, MvPolynomial.rename_C, map_prod, prod_pair_succ]
      have hlast1 :
          ∏ i : Fin n, (numP α β (n + 1) (lastPair i)) ^ (d (lastPair i)) *
            (denP (n + 1) (lastPair i)) ^ (N (lastPair i) - d (lastPair i)) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        rw [hd_last_zero d hd i, hN_last_zero i]
        simp
      rw [hlast1, mul_one]
      congr 1
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [map_mul, map_pow, map_pow, rename_numP_castPair, rename_denP_castPair]
      rfl
    have hsum_0 :
        ∑ d ∈ f.support, MvPolynomial.C (f.coeff d) *
          ∏ q : Pair n, (numP α β n q) ^ (restrictMon d q) *
            (denP n q) ^ (N (castPair q) - restrictMon d q) = 0 :=
      MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective n)
        (by simpa using hsum_rename)
    have hcleared_0 :
        algebraMap (PRing k n) (LRing k n) (∏ q : Pair n, (denP n q) ^ (N (castPair q))) *
          mapAPre k α β n f_0 = 0 := by
      rw [cleared_poly α β n (fun q => N (castPair q)) f_0 hf_0_le]
      rw [hf_0_supp, Finset.sum_image hrestrict_inj]
      have hcongr :
          ∑ d ∈ f.support, MvPolynomial.C (f_0.coeff (restrictMon d)) *
            ∏ q : Pair n, (numP α β n q) ^ (restrictMon d q) *
              (denP n q) ^ (N (castPair q) - restrictMon d q) = 0 := by
        rw [← hsum_0]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [hf_0_coeff d hd]
      rw [hcongr, map_zero]
    have hden_mem : (∏ q : Pair n, (denP n q) ^ (N (castPair q))) ∈ diffSubmonoid k n :=
      Submonoid.prod_mem _ fun q _ => Submonoid.pow_mem _ (denP_mem n q) _
    have hden_unit : IsUnit (algebraMap (PRing k n) (LRing k n)
        (∏ q : Pair n, (denP n q) ^ (N (castPair q)))) :=
      IsLocalization.map_units (LRing k n) ⟨_, hden_mem⟩
    have hf_0_map_zero : mapAPre k α β n f_0 = 0 :=
      hden_unit.mul_left_cancel (by simpa using hcleared_0)
    have hf_0_zero : f_0 = 0 := ih f_0 hf_0_valid hf_0_map_zero
    ext d
    by_cases hd : d ∈ f.support
    · rw [← hf_0_coeff d hd, hf_0_zero, MvPolynomial.coeff_zero, MvPolynomial.coeff_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hd, MvPolynomial.coeff_zero]

end LinearIndependence

end OMA.P_mo_324516

theorem OMA.solution : type_of% @OMA.S_mo_324516.main := by
  intro k _ α β n _
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨f, hf_val, hgf⟩ := OMA.P_mo_324516.exists_valid_rep α β n g
  rw [hgf] at hx ⊢
  have hpre : mapAPre k α β n f = 0 := hx
  have hf0 : f = 0 := OMA.P_mo_324516.valid_mapAPre_eq_zero α β n f hf_val hpre
  rw [hf0, map_zero]
