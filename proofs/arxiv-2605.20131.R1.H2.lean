import OMAReductions.R_arxiv_2605_20131_R1

open MvPolynomial Finset

namespace OMAH2

section Gen

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

lemma prodX_eq (s : Multiset σ) :
    ((s.map (X : σ → MvPolynomial σ ℤ)).prod) = monomial (Multiset.toFinsupp s) 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add, map_add,
      Multiset.toFinsupp_singleton, X, monomial_mul, one_mul]

lemma coeff_hsymm (d : σ →₀ ℕ) (k : ℕ) :
    coeff d (hsymm σ ℤ k) = if d.degree = k then 1 else 0 := by
  simp only [hsymm, coeff_sum, prodX_eq, coeff_monomial]
  split_ifs with h
  · have hc : Multiset.card (Finsupp.toMultiset d) = k := by
      rw [Finsupp.card_toMultiset]; exact h
    change (∑ s : Sym σ k, if Multiset.toFinsupp (s : Multiset σ) = d then (1:ℤ) else 0) = 1
    rw [Fintype.sum_eq_single (Sym.mk (Finsupp.toMultiset d) hc)]
    · simp
    · intro s hs
      rw [if_neg]
      intro he
      apply hs
      apply Sym.coe_injective
      simp [← he]
  · apply Finset.sum_eq_zero
    intro s _
    rw [if_neg]
    intro he
    apply h
    rw [← he, Finsupp.degree_apply]
    have := Finsupp.card_toMultiset (Multiset.toFinsupp (s : Multiset σ))
    rw [Multiset.toFinsupp_toMultiset] at this
    rw [Sym.card_coe] at this
    exact this.symm

lemma card_support_le (d : σ →₀ ℕ) : d.support.card ≤ d.degree := by
  rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)

lemma indic_apply (t : Finset σ) (j : σ) :
    (∑ i ∈ t, Finsupp.single i 1 : σ →₀ ℕ) j = if j ∈ t then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

lemma indic_le (t : Finset σ) (d : σ →₀ ℕ) :
    (∑ i ∈ t, Finsupp.single i 1 : σ →₀ ℕ) ≤ d ↔ t ⊆ d.support := by
  constructor
  · intro h j hj
    have := h j
    rw [indic_apply, if_pos hj] at this
    exact Finsupp.mem_support_iff.mpr (by omega)
  · intro h j
    rw [indic_apply]
    split_ifs with hj
    · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (h hj))
    · exact Nat.zero_le _

lemma indic_degree (t : Finset σ) :
    (∑ i ∈ t, Finsupp.single i 1 : σ →₀ ℕ).degree = t.card := by
  rw [map_sum]
  simp

lemma coeff_eh (d : σ →₀ ℕ) (k i : ℕ) (hi : i ≤ k) :
    coeff d (esymm σ ℤ i * hsymm σ ℤ (k - i)) =
      if d.degree = k then ((d.support.card.choose i : ℕ) : ℤ) else 0 := by
  rw [esymm_eq_sum_monomial, Finset.sum_mul, coeff_sum]
  simp only [coeff_monomial_mul', coeff_hsymm, one_mul, indic_le]
  rw [← Finset.sum_subset (Finset.powersetCard_mono (Finset.subset_univ d.support))]
  · have hS := card_support_le d
    have key : ∀ t ∈ powersetCard i d.support,
        (if t ⊆ d.support then
          (if (d - ∑ i ∈ t, Finsupp.single i 1).degree = k - i then (1 : ℤ) else 0) else 0) =
          if d.degree = k then 1 else 0 := by
      intro t ht
      rw [Finset.mem_powersetCard] at ht
      rw [if_pos ht.1]
      have hle := (indic_le t d).mpr ht.1
      have hdeg : (d - ∑ i ∈ t, Finsupp.single i 1).degree + t.card = d.degree := by
        rw [← indic_degree, ← map_add, tsub_add_cancel_of_le hle]
      have htc : t.card ≤ d.support.card := Finset.card_le_card ht.1
      rw [ht.2] at hdeg htc
      by_cases hd : d.degree = k
      · rw [if_pos hd, if_pos (by omega)]
      · rw [if_neg hd, if_neg (by omega)]
    rw [Finset.sum_congr rfl key, Finset.sum_const, Finset.card_powersetCard]
    split_ifs <;> simp
  · intro t _ ht
    rw [if_neg]
    intro h
    exact ht (Finset.mem_powersetCard.mpr ⟨h, (Finset.mem_powersetCard.mp ‹_›).2⟩)

lemma eh_identity (k : ℕ) (hk : 0 < k) :
    ∑ i ∈ Finset.range (k+1), ((-1 : ℤ)^i) • (esymm σ ℤ i * hsymm σ ℤ (k - i)) = 0 := by
  ext d
  rw [coeff_sum, coeff_zero]
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [coeff_smul, coeff_eh d k i (by have := Finset.mem_range.mp hi; omega)])]
  by_cases hd : d.degree = k
  · simp only [if_pos hd, smul_eq_mul]
    have hS := card_support_le d
    have hne : d.support.card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero, Finsupp.support_eq_empty] at h0
      subst h0
      simp at hd
      omega
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (show d.support.card + 1 ≤ k + 1 by omega))]
    · exact Int.alternating_sum_range_choose_of_ne hne
    · intro i _ hi
      rw [Finset.mem_range] at hi
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  · simp [if_neg hd]

lemma esymm_mem_adjoin (k : ℕ) :
    esymm σ ℤ k ∈ Algebra.adjoin ℤ (Set.range (hsymm σ ℤ)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [esymm_zero]; exact Subalgebra.one_mem _
  · have h := eh_identity (σ := σ) k hk
    rw [Finset.sum_range_succ, Nat.sub_self, hsymm_zero, mul_one] at h
    have h2 : ((-1 : ℤ)^k * (-1)^k) = 1 := by rw [← mul_pow]; simp
    have : esymm σ ℤ k = -((-1 : ℤ)^k • ∑ i ∈ Finset.range k,
        ((-1 : ℤ)^i) • (esymm σ ℤ i * hsymm σ ℤ (k - i))) := by
      have h3 := eq_neg_of_add_eq_zero_right h
      calc esymm σ ℤ k = ((-1 : ℤ)^k * (-1)^k) • esymm σ ℤ k := by rw [h2, one_smul]
        _ = (-1 : ℤ)^k • ((-1 : ℤ)^k • esymm σ ℤ k) := mul_smul _ _ _
        _ = _ := by rw [h3, smul_neg]
    rw [this]
    apply neg_mem
    apply Subalgebra.smul_mem
    apply Subalgebra.sum_mem
    intro i hi
    apply Subalgebra.smul_mem
    exact mul_mem (ih i (Finset.mem_range.mp hi)) (Algebra.subset_adjoin ⟨_, rfl⟩)

def unionP {a b : ℕ} (μ : Nat.Partition a) (ν : Nat.Partition b) : Nat.Partition (a+b) where
  parts := μ.parts + ν.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.mp hi with h | h
    exacts [μ.parts_pos h, ν.parts_pos h]
  parts_sum := by rw [Multiset.sum_add, μ.parts_sum, ν.parts_sum]

lemma hsymmPart_union {a b : ℕ} (μ : Nat.Partition a) (ν : Nat.Partition b) :
    hsymmPart σ ℤ (unionP μ ν) = hsymmPart σ ℤ μ * hsymmPart σ ℤ ν := by
  simp [hsymmPart, unionP, Multiset.map_add, Multiset.prod_add]

def hsub : Submonoid (MvPolynomial σ ℤ) where
  carrier := {p | ∃ k, ∃ μ : Nat.Partition k, p = hsymmPart σ ℤ μ}
  one_mem' := ⟨0, .indiscrete 0, (hsymmPart_zero ..).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a, μ, rfl⟩ ⟨b, ν, rfl⟩
    exact ⟨a+b, unionP μ ν, (hsymmPart_union ..).symm⟩

lemma isHom_prodX (s : Multiset σ) :
    IsHomogeneous ((s.map (X : σ → MvPolynomial σ ℤ)).prod) (Multiset.card s) := by
  induction s using Multiset.induction_on with
  | empty => simpa using isHomogeneous_one (σ := σ) (R := ℤ)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm]
    exact (isHomogeneous_X ℤ a).mul ih

lemma isHom_hsymm (k : ℕ) : IsHomogeneous (hsymm σ ℤ k) k := by
  apply IsHomogeneous.sum
  intro s _
  have := isHom_prodX (s : Multiset σ)
  rwa [Sym.card_coe] at this

lemma isHom_hsymmPart_aux (l : Multiset ℕ) :
    IsHomogeneous ((l.map (hsymm σ ℤ)).prod) l.sum := by
  induction l using Multiset.induction_on with
  | empty => simpa using isHomogeneous_one (σ := σ) (R := ℤ)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    exact (isHom_hsymm a).mul ih

lemma isHom_hsymmPart {k : ℕ} (μ : Nat.Partition k) : IsHomogeneous (hsymmPart σ ℤ μ) k := by
  have := isHom_hsymmPart_aux (σ := σ) μ.parts
  rwa [μ.parts_sum] at this

lemma isHom_msymm {k : ℕ} (μ : Nat.Partition k) : IsHomogeneous (msymm σ ℤ μ) k := by
  apply IsHomogeneous.sum
  intro s _
  have := isHom_prodX (s.1 : Multiset σ)
  rwa [Sym.card_coe] at this

end Gen


section Base

lemma msymm_mem_adjoin_h (n : ℕ) (la : Nat.Partition n) :
    msymm (Fin n) ℤ la ∈ Algebra.adjoin ℤ (Set.range (hsymm (Fin n) ℤ)) := by
  obtain ⟨p, hp⟩ := esymmAlgHom_fin_surjective ℤ (le_refl n)
    ⟨msymm (Fin n) ℤ la, msymm_isSymmetric (Fin n) ℤ la⟩
  have h1 := congrArg Subtype.val hp
  rw [esymmAlgHom_apply] at h1
  change _ = msymm (Fin n) ℤ la at h1
  rw [← h1]
  have h2 : aeval (fun i : Fin n => esymm (Fin n) ℤ (i+1)) p ∈
      Algebra.adjoin ℤ (Set.range (fun i : Fin n => esymm (Fin n) ℤ (i+1))) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
  refine Algebra.adjoin_le ?_ h2
  rintro _ ⟨i, rfl⟩
  exact esymm_mem_adjoin _

lemma comp_mem (n : ℕ) (p : MvPolynomial (Fin n) ℤ)
    (hp : p ∈ Algebra.adjoin ℤ (Set.range (hsymm (Fin n) ℤ))) :
    homogeneousComponent n p ∈
      Submodule.span ℤ (Set.range (fun μ : Nat.Partition n => hsymmPart (Fin n) ℤ μ)) := by
  have h1 : p ∈ Submodule.span ℤ ((hsub : Submonoid (MvPolynomial (Fin n) ℤ)) : Set _) := by
    have : p ∈ Subalgebra.toSubmodule (Algebra.adjoin ℤ (Set.range (hsymm (Fin n) ℤ))) := hp
    rw [Algebra.adjoin_eq_span] at this
    refine Submodule.span_mono ?_ this
    apply Submonoid.closure_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨k, .indiscrete k, (hsymmPart_indiscrete ..).symm⟩
  have h2 : Submodule.span ℤ ((hsub : Submonoid (MvPolynomial (Fin n) ℤ)) : Set _) ≤
      (Submodule.span ℤ (Set.range (fun μ : Nat.Partition n => hsymmPart (Fin n) ℤ μ))).comap
        (homogeneousComponent n) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, μ, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (isHom_hsymmPart μ))]
    split_ifs with h
    · subst h; exact Submodule.subset_span ⟨μ, rfl⟩
    · exact zero_mem _
  exact h2 h1

lemma base (n : ℕ) (la : Nat.Partition n) :
    ∃ c : Nat.Partition n → ℤ, ∑ μ, c μ • hsymmPart (Fin n) ℤ μ = msymm (Fin n) ℤ la := by
  have h := comp_mem n _ (msymm_mem_adjoin_h n la)
  rw [homogeneousComponent_eq_self (isHom_msymm la)] at h
  exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp h

end Base

section Transport

variable {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
  {f : σ → τ} (hf : Function.Injective f)
include hf

lemma killCompl_hsymm (k : ℕ) : killCompl hf (hsymm τ ℤ k) = hsymm σ ℤ k := by
  ext d
  rw [coeff_killCompl, coeff_hsymm, coeff_hsymm, Finsupp.degree_mapDomain]

lemma killCompl_hsymmPart {k : ℕ} (μ : Nat.Partition k) :
    killCompl hf (hsymmPart τ ℤ μ) = hsymmPart σ ℤ μ := by
  rw [hsymmPart, hsymmPart, map_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  exact killCompl_hsymm hf x

lemma ofSym_map_inj {n : ℕ} (s : Sym σ n) :
    Nat.Partition.ofSym (s.map f) = Nat.Partition.ofSym s := by
  simp only [Nat.Partition.ofSym, Sym.val_eq_coe, Sym.coe_map, Nat.Partition.mk.injEq]
  rw [Multiset.dedup_map_of_injective hf]
  simp only [Multiset.map_map, Function.comp_apply]
  congr; funext i
  rw [← Multiset.count_map_eq_count' f _ hf]

lemma killCompl_X_mem (x : σ) : killCompl hf (X (f x) : MvPolynomial τ ℤ) = X x := by
  have := killCompl_rename_app hf (X x : MvPolynomial σ ℤ)
  rwa [rename_X] at this

lemma killCompl_X_nmem (y : τ) (hy : y ∉ Set.range f) :
    killCompl hf (X y : MvPolynomial τ ℤ) = 0 := by
  simp only [killCompl, aeval_X]
  rw [dif_neg hy]

omit [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ] in
lemma ms_range (m : Multiset τ) (hm : ∀ x ∈ m, x ∈ Set.range f) :
    ∃ m' : Multiset σ, m'.map f = m := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons a m ih =>
    obtain ⟨m', hm'⟩ := ih (fun x hx => hm x (Multiset.mem_cons_of_mem hx))
    obtain ⟨y, hy⟩ := hm a (Multiset.mem_cons_self a m)
    exact ⟨y ::ₘ m', by rw [Multiset.map_cons, hy, hm']⟩

lemma killCompl_msymm {n : ℕ} (la : Nat.Partition n) :
    killCompl hf (msymm τ ℤ la) = msymm σ ℤ la := by
  rw [msymm, msymm, map_sum]
  symm
  apply Fintype.sum_of_injective (fun t : {a : Sym σ n // Nat.Partition.ofSym a = la} =>
    (⟨t.1.map f, by rw [ofSym_map_inj hf]; exact t.2⟩ : {a : Sym τ n // Nat.Partition.ofSym a = la}))
  · intro a b hab
    apply Subtype.ext
    exact Sym.map_injective hf _ (congrArg Subtype.val hab)
  · intro s hs
    by_cases hall : ∀ x ∈ (s.1 : Multiset τ), x ∈ Set.range f
    · exfalso
      apply hs
      obtain ⟨m', hm'⟩ := ms_range hf _ hall
      have hc : Multiset.card m' = n := by
        rw [← Multiset.card_map f m', hm', Sym.card_coe]
      have hmap : (Sym.mk m' hc).map f = s.1 := by
        apply Sym.coe_injective
        rw [Sym.coe_map]
        exact hm'
      refine ⟨⟨Sym.mk m' hc, ?_⟩, ?_⟩
      · rw [← ofSym_map_inj hf, hmap]; exact s.2
      · apply Subtype.ext
        exact hmap
    · push Not at hall
      obtain ⟨x, hx, hxr⟩ := hall
      rw [map_multiset_prod]
      apply Multiset.prod_eq_zero
      rw [Multiset.map_map]
      exact Multiset.mem_map.mpr ⟨x, hx, killCompl_X_nmem hf x hxr⟩
  · intro t
    simp only [Sym.val_eq_coe, Sym.coe_map]
    rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro x _
    exact (killCompl_X_mem hf x).symm

end Transport

lemma vanish {n A : ℕ} (h : n ≤ A) (p : MvPolynomial (Fin A) ℤ) (hs : p.IsSymmetric)
    (hh : p.IsHomogeneous n) (hk : killCompl (Fin.castLE_injective h) p = 0) : p = 0 := by
  ext d
  rw [coeff_zero]
  by_cases hd : d.degree = n
  swap
  · exact hh.coeff_eq_zero hd
  have hS : d.support.card ≤ n := hd ▸ card_support_le d
  let U : Finset (Fin A) :=
    (Finset.univ : Finset (Fin n)).map ⟨Fin.castLE h, Fin.castLE_injective h⟩
  have hU : U.card = n := by simp [U]
  obtain ⟨T, hTU, hT⟩ := Finset.exists_subset_card_eq (s := U) (n := d.support.card) (by omega)
  let e0 : {x // x ∈ d.support} ≃ {x // x ∈ T} := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hT])
  let e : Equiv.Perm (Fin A) := e0.extendSubtype
  have he : ∀ x ∈ d.support, e x ∈ Set.range (Fin.castLE h) := by
    intro x hx
    have h1 : e x ∈ T := Equiv.extendSubtype_mem e0 x hx
    have h2 := hTU h1
    simp only [U, Finset.mem_map] at h2
    obtain ⟨y, _, hy⟩ := h2
    exact ⟨y, hy⟩
  have hsupp : ((d.mapDomain e).support : Set (Fin A)) ⊆ Set.range (Fin.castLE h) := by
    intro y hy
    have := Finsupp.mapDomain_support hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp this
    exact he x hx
  have h1 : coeff d p = coeff (d.mapDomain e) p := by
    rw [← coeff_rename_mapDomain e e.injective p d, hs e]
  rw [h1, ← Finsupp.mapDomain_comapDomain _ (Fin.castLE_injective h) _ hsupp,
    ← coeff_killCompl (Fin.castLE_injective h), hk, coeff_zero]

lemma hsymmPart_sym {A k : ℕ} (μ : Nat.Partition k) :
    hsymmPart (Fin A) ℤ μ ∈ symmetricSubalgebra (Fin A) ℤ := by
  apply multiset_prod_mem
  intro x hx
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
  exact hsymm_isSymmetric (Fin A) ℤ j

theorem mainH2 : ∀ (n : ℕ) (shape : Nat.Partition n), ∃ weights : Nat.Partition n →₀ ℤ,
    ∀ A : ℕ, MvPolynomial.msymm (Fin A) ℤ shape =
      weights.sum (fun part c => MvPolynomial.C c * MvPolynomial.hsymmPart (Fin A) ℤ part) := by
  intro n la
  obtain ⟨c, hc⟩ := base n la
  refine ⟨Finsupp.equivFunOnFinite.symm c, fun A => ?_⟩
  rw [Finsupp.sum_fintype _ _ (by simp)]
  have key : msymm (Fin A) ℤ la = ∑ μ, c μ • hsymmPart (Fin A) ℤ μ := by
    rcases le_total A n with h | h
    · have := congrArg (killCompl (Fin.castLE_injective h)) hc
      rw [killCompl_msymm, map_sum] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro μ _
      rw [map_zsmul, killCompl_hsymmPart]
    · have hD := vanish h (msymm (Fin A) ℤ la - ∑ μ, c μ • hsymmPart (Fin A) ℤ μ) ?_ ?_ ?_
      · exact sub_eq_zero.mp hD
      · have : msymm (Fin A) ℤ la - ∑ μ, c μ • hsymmPart (Fin A) ℤ μ ∈
            symmetricSubalgebra (Fin A) ℤ := by
          apply Subalgebra.sub_mem _ (msymm_isSymmetric (Fin A) ℤ la)
          apply Subalgebra.sum_mem
          intro μ _
          exact Subalgebra.smul_mem _ (hsymmPart_sym μ) _
        exact this
      · rw [← mem_homogeneousSubmodule]
        apply Submodule.sub_mem _ ((mem_homogeneousSubmodule _ _).mpr (isHom_msymm la))
        apply Submodule.sum_mem
        intro μ _
        exact Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (isHom_hsymmPart μ))
      · rw [map_sub, killCompl_msymm, map_sum, ← hc, sub_eq_zero]
        apply Finset.sum_congr rfl
        intro μ _
        rw [map_zsmul, killCompl_hsymmPart]
  rw [key]
  apply Finset.sum_congr rfl
  intro μ _
  simp [smul_eq_C_mul]

end OMAH2

theorem OMA.solution : OMA.R_arxiv_2605_20131_R1.H2 := OMAH2.mainH2
