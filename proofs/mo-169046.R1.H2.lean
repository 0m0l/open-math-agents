import OMAReductions.R_mo_169046_R1
import Mathlib

open scoped BigOperators Classical
open MvPolynomial Finset



section Part1

private abbrev StrictlyDominated' {d : ℕ} := @OMA.S_mo_169046.StrictlyDominated d

private noncomputable def sampleExp (d : ℕ) (κ : Nat.Partition d) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin d => ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0

private lemma sampleExp_apply {d : ℕ} (κ : Nat.Partition d) (i : Fin d) :
    sampleExp d κ i = ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0 := by
  simp [sampleExp]

private lemma card_parts_le {d : ℕ} (κ : Nat.Partition d) : κ.parts.card ≤ d := by
  calc κ.parts.card = (κ.parts.map fun _ => 1).sum := by simp
    _ ≤ (κ.parts.map id).sum := Multiset.sum_map_le_sum_map _ _ fun x hx => κ.parts_pos hx
    _ = d := by simp [κ.parts_sum]

private lemma sum_getD_eq_list_sum : ∀ (L : List ℕ) (d : ℕ), L.length ≤ d →
    (∑ i : Fin d, (L[i.val]?).getD 0) = L.sum
  | [], d, _ => by simp
  | _ :: _, 0, h => by simp at h
  | a :: L, d + 1, h => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Option.getD_some, Fin.val_succ,
      List.getElem?_cons_succ, List.sum_cons]
    rw [sum_getD_eq_list_sum L d (by simpa using h)]

private lemma multiset_filter_getD : ∀ (L : List ℕ) (d : ℕ), L.length ≤ d → (∀ x ∈ L, x ≠ 0) →
    ((Finset.univ : Finset (Fin d)).val.map fun i : Fin d => (L[i.val]?).getD 0).filter (· ≠ 0) =
      (L : Multiset ℕ)
  | [], d, _, _ => by simp [Multiset.mem_replicate]
  | _ :: _, 0, h, _ => by simp at h
  | a :: L, d + 1, h, hne => by
    have huniv : (Finset.univ : Finset (Fin (d + 1))).val =
        (0 : Fin (d + 1)) ::ₘ (Finset.univ : Finset (Fin d)).val.map Fin.succ := by
      rw [Fin.univ_succ, Finset.cons_val, Finset.map_val]; rfl
    rw [huniv, Multiset.map_cons, Multiset.map_map, Multiset.filter_cons_of_pos]
    · simp only [Fin.val_zero, List.getElem?_cons_zero, Option.getD_some, Function.comp_def,
        Fin.val_succ, List.getElem?_cons_succ]
      rw [multiset_filter_getD L d (by simpa using h) (fun x hx => hne x (List.mem_cons_of_mem _ hx))]
      rfl
    · simpa using hne a List.mem_cons_self

private lemma sampleExp_mem_antidiag {d : ℕ} (κ : Nat.Partition d) :
    sampleExp d κ ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag d := by
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, subset_univ _⟩
  simp only [sampleExp_apply]
  rw [sum_getD_eq_list_sum _ d (by simp [card_parts_le κ])]
  have hsort : ((κ.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = κ.parts := Multiset.sort_eq _ _
  simpa [← Multiset.sum_coe, hsort] using κ.parts_sum

private def expParts {d : ℕ} (e : Fin d →₀ ℕ) : Multiset ℕ :=
  ((Finset.univ : Finset (Fin d)).val.map e).filter (· ≠ 0)

private lemma expParts_sampleExp {d : ℕ} (κ : Nat.Partition d) :
    expParts (sampleExp d κ) = κ.parts := by
  dsimp only [expParts]
  simp only [sampleExp_apply]
  rw [multiset_filter_getD (κ.parts.sort (· ≥ ·)) d (by simp [card_parts_le κ])
    (fun x hx => (κ.parts_pos (by simpa using hx)).ne')]
  exact Multiset.sort_eq _ _

private def shapeOfAntidiag {d : ℕ} (e : Fin d →₀ ℕ)
    (he : e ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag d) : Nat.Partition d :=
  Nat.Partition.ofSums d ((Finset.univ : Finset (Fin d)).val.map e) (by
    rw [Finset.mem_finsuppAntidiag] at he
    rw [Finset.sum_map_val]; exact he.1)

private lemma shapeOfAntidiag_parts {d : ℕ} (e : Fin d →₀ ℕ)
    (he : e ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag d) :
    (shapeOfAntidiag e he).parts = expParts e := rfl

private lemma multiset_eq_of_expParts_eq {d : ℕ} {e₁ e₂ : Fin d →₀ ℕ}
    (hp : expParts e₁ = expParts e₂) :
    (Finset.univ : Finset (Fin d)).val.map e₁ = (Finset.univ : Finset (Fin d)).val.map e₂ := by
  rw [Multiset.ext]
  intro m
  by_cases hm : m = 0
  · subst hm
    have hsplit : ∀ M : Multiset ℕ, M.card = (M.filter (· ≠ 0)).card + M.count 0 := fun M => by
      have h1 := congrArg Multiset.card (Multiset.filter_add_not (· ≠ 0) M).symm
      rw [Multiset.card_add] at h1
      have h0 : M.filter (fun x => ¬ x ≠ 0) = Multiset.replicate (M.count 0) 0 := by
        ext x
        by_cases hx : x = 0
        · subst hx; simp
        · rw [Multiset.count_filter_of_neg (by simpa using hx),
            Multiset.count_replicate, if_neg (Ne.symm hx)]
      rw [h0, Multiset.card_replicate] at h1
      exact h1
    have h1 := hsplit ((Finset.univ : Finset (Fin d)).val.map e₁)
    have h2 := hsplit ((Finset.univ : Finset (Fin d)).val.map e₂)
    simp only [Multiset.card_map, Finset.card_val, card_fin] at h1 h2
    dsimp only [expParts] at hp
    rw [hp] at h1
    omega
  · have := congrArg (Multiset.count m) hp
    simpa [expParts, Multiset.count_filter, hm] using this

private lemma exists_perm_of_multiset_map_eq : ∀ (n : ℕ) {α : Type*} [DecidableEq α]
    (s t : Finset α) (_hs : s.card = n) (_ht : t.card = n) (f g : α → ℕ),
    s.val.map f = t.val.map g → ∃ σ : s ≃ t, ∀ x : s, f x = g (σ x)
  | 0, _, _, s, t, hs, ht, _, _, _ => by
    have hs0 := Finset.card_eq_zero.mp hs
    have ht0 := Finset.card_eq_zero.mp ht
    subst hs0 ht0
    exact ⟨Equiv.refl _, fun x => (Finset.notMem_empty x.1 x.2).elim⟩
  | n + 1, α, _, s, t, hs, ht, f, g, hmap => by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hmem : f a ∈ t.val.map g := by rw [← hmap]; exact Multiset.mem_map_of_mem f ha
    obtain ⟨b, hb, hfab⟩ := Multiset.mem_map.mp hmem
    have hs' : (s.erase a).val.map f = (t.erase b).val.map g := by
      have h1 : s.val = a ::ₘ (s.erase a).val := by rw [Finset.erase_val, Multiset.cons_erase ha]
      have h2 : t.val = b ::ₘ (t.erase b).val := by rw [Finset.erase_val, Multiset.cons_erase hb]
      rw [h1, h2, Multiset.map_cons, Multiset.map_cons, hfab] at hmap
      exact (Multiset.cons_inj_right (f a)).mp hmap
    obtain ⟨σ', hσ'⟩ := exists_perm_of_multiset_map_eq n (s.erase a) (t.erase b)
      (by rw [Finset.card_erase_of_mem ha]; omega)
      (by rw [Finset.card_erase_of_mem hb]; omega) f g hs'
    let eS : s ≃ Option (s.erase a) :=
      { toFun := fun x => if h : x.1 = a then none else some ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩
        invFun := fun o => match o with | none => ⟨a, ha⟩ | some y => ⟨y.1, Finset.erase_subset a s y.2⟩
        left_inv := fun x => by
          by_cases h : x.1 = a
          · simp [h]; ext; exact h.symm
          · simp [h]
        right_inv := fun o => by cases o with | none => simp | some y => simp [(Finset.mem_erase.mp y.2).1] }
    let eT : t ≃ Option (t.erase b) :=
      { toFun := fun x => if h : x.1 = b then none else some ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩
        invFun := fun o => match o with | none => ⟨b, hb⟩ | some y => ⟨y.1, Finset.erase_subset b t y.2⟩
        left_inv := fun x => by
          by_cases h : x.1 = b
          · simp [h]; ext; exact h.symm
          · simp [h]
        right_inv := fun o => by cases o with | none => simp | some y => simp [(Finset.mem_erase.mp y.2).1] }
    refine ⟨eS.trans ((Equiv.optionCongr σ').trans eT.symm), fun x => ?_⟩
    by_cases hxa : x.1 = a
    · subst hxa; simp [eS, eT, hfab]
    · simp [eS, eT, hxa, hσ' ⟨x.1, Finset.mem_erase.mpr ⟨hxa, x.2⟩⟩]

private lemma exists_perm_fin_of_expParts_eq {d : ℕ} {e₁ e₂ : Fin d →₀ ℕ}
    (hp : expParts e₁ = expParts e₂) :
    ∃ σ : Equiv.Perm (Fin d), e₁ = e₂.mapDomain σ := by
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_multiset_map_eq d (Finset.univ : Finset (Fin d)) Finset.univ
    (by simp) (by simp) e₁ e₂ (multiset_eq_of_expParts_eq hp)
  let eU : (Finset.univ : Finset (Fin d)) ≃ Fin d := Equiv.subtypeUnivEquiv mem_univ
  let σ : Equiv.Perm (Fin d) := (eU.symm.trans (σ₀.trans eU)).symm
  refine ⟨σ, ?_⟩
  ext j
  rw [Finsupp.mapDomain_equiv_apply]
  simpa [σ, eU] using hσ₀ ⟨j, mem_univ j⟩

private lemma isSymmetric_coeff_eq_of_expParts_eq {d : ℕ} {f : MvPolynomial (Fin d) ℚ}
    (hsym : f.IsSymmetric) {e₁ e₂ : Fin d →₀ ℕ} (hp : expParts e₁ = expParts e₂) :
    f.coeff e₁ = f.coeff e₂ := by
  obtain ⟨σ, rfl⟩ := exists_perm_fin_of_expParts_eq hp
  rw [← hsym σ, MvPolynomial.coeff_rename_mapDomain σ σ.injective, hsym σ]

private lemma prod_map_X_multiset {d : ℕ} (M : Multiset (Fin d)) :
    (M.map (X : Fin d → MvPolynomial (Fin d) ℚ)).prod =
      monomial (Finsupp.equivFunOnFinite.symm fun i : Fin d => M.count i) 1 := by
  induction M using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.count_zero]
    have h0 : (Finsupp.equivFunOnFinite.symm fun _ : Fin d => 0) = 0 := by ext; simp
    rw [h0, monomial_zero', map_one]
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, X, monomial_mul, one_mul]
    refine congrArg (fun e => monomial e (1 : ℚ)) ?_
    ext i
    have hf : ((Finsupp.equivFunOnFinite.symm fun j : Fin d => M.count j) : Fin d →₀ ℕ) i = M.count i := by simp
    have hf2 : ((Finsupp.equivFunOnFinite.symm fun j : Fin d => (a ::ₘ M).count j) : Fin d →₀ ℕ) i = (a ::ₘ M).count i := by simp
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, hf, hf2]
    by_cases h : a = i
    · subst h; simp [Multiset.count_cons_self, add_comm]
    · simp [h, Ne.symm h, Multiset.count_cons_of_ne]

private lemma msymm_eq_sum_filter_antidiag {d : ℕ} (μ : Nat.Partition d) :
    msymm (Fin d) ℚ μ =
      ∑ e ∈ ((Finset.univ : Finset (Fin d)).finsuppAntidiag d).filter
        (fun e => expParts e = μ.parts), monomial e (1 : ℚ) := by
  rw [msymm]
  let toExp : Sym (Fin d) d ≃ {e : Fin d →₀ ℕ // e ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag d} :=
    { toFun := fun s => ⟨Finsupp.equivFunOnFinite.symm fun i => s.1.count i, by
        rw [Finset.mem_finsuppAntidiag]
        refine ⟨?_, subset_univ _⟩
        have hf : ∀ i : Fin d,
            ((Finsupp.equivFunOnFinite.symm fun j : Fin d => s.1.count j) : Fin d →₀ ℕ) i = s.1.count i :=
          fun i => by simp
        simp_rw [hf]
        have hsub : (∑ i ∈ s.1.toFinset, s.1.count i) = ∑ i : Fin d, s.1.count i :=
          Finset.sum_subset (subset_univ _) fun i _ hi =>
            Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hi)
        rw [← hsub, Multiset.toFinset_sum_count_eq]
        exact s.2⟩
      invFun := fun e => ⟨∑ i : Fin d, Multiset.replicate (e.1 i) i, by
        have he := (Finset.mem_finsuppAntidiag.mp e.2).1
        simpa [Multiset.card_sum] using he⟩
      left_inv := fun s => by ext i; simp [Multiset.count_sum', Multiset.count_replicate]
      right_inv := fun e => by ext i; simp [Multiset.count_sum', Multiset.count_replicate] }
  have hexp : ∀ s : Sym (Fin d) d, expParts (toExp s).1 = (Nat.Partition.ofSym s).parts := by
    intro s
    have hofSym : (Nat.Partition.ofSym s).parts = s.1.dedup.map s.1.count := rfl
    have htoExp : ∀ x : Fin d, (toExp s).1 x = s.1.count x := fun x => by
      change ((Finsupp.equivFunOnFinite.symm fun j : Fin d => s.1.count j) : Fin d →₀ ℕ) x = s.1.count x
      simp
    rw [hofSym, Multiset.ext]
    intro m
    by_cases hm : m = 0
    · subst hm
      have h1 : (expParts (toExp s).1).count 0 = 0 :=
        Multiset.count_eq_zero.mpr fun h => (Multiset.mem_filter.mp h).2 rfl
      have h2 : (s.1.dedup.map s.1.count).count 0 = 0 := by
        rw [← hofSym]
        exact Multiset.count_eq_zero.mpr fun h => ((Nat.Partition.ofSym s).parts_pos h).ne' rfl
      rw [h1, h2]
    · dsimp only [expParts]
      rw [Multiset.count_filter, if_pos hm, Multiset.count_map, Multiset.count_map]
      simp_rw [htoExp]
      congr 1
      ext i
      rw [Multiset.count_filter, Multiset.count_filter]
      by_cases hi : i ∈ s.1
      · have hcu : Multiset.count i (Finset.univ : Finset (Fin d)).val = 1 := by simp
        have hcd : Multiset.count i s.1.dedup = 1 := by
          rw [Multiset.count_dedup, if_pos hi]
        rw [hcu, hcd]
      · have hc0 : s.1.count i = 0 := Multiset.count_eq_zero.mpr hi
        rw [hc0, if_neg hm, if_neg hm]
  refine Finset.sum_bij (fun s _ => (toExp s.1).1)
    (fun s _ => mem_filter.mpr ⟨(toExp s.1).2, (hexp s.1).trans (congrArg Nat.Partition.parts s.2)⟩)
    (fun s₁ _ s₂ _ heq => Subtype.ext (toExp.injective (Subtype.ext heq)))
    (fun e he => ⟨⟨toExp.symm ⟨e, (mem_filter.mp he).1⟩, Nat.Partition.ext <| by
      have h := hexp (toExp.symm ⟨e, (mem_filter.mp he).1⟩)
      rw [toExp.apply_symm_apply] at h
      exact h.symm.trans (mem_filter.mp he).2⟩, mem_univ _,
      congrArg Subtype.val (toExp.apply_symm_apply ⟨e, (mem_filter.mp he).1⟩)⟩)
    (fun s _ => prod_map_X_multiset s.1.1)

private lemma msymm_coeff_antidiag {d : ℕ} (μ : Nat.Partition d) {e : Fin d →₀ ℕ}
    (he : e ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag d) :
    (msymm (Fin d) ℚ μ).coeff e = if expParts e = μ.parts then 1 else 0 := by
  rw [msymm_eq_sum_filter_antidiag μ, coeff_sum]
  simp only [coeff_monomial]
  by_cases hμ : expParts e = μ.parts
  · rw [if_pos hμ, Finset.sum_eq_single e]
    · simp
    · intro b _ hne; rw [if_neg hne]
    · intro hno; exact (hno (mem_filter.mpr ⟨he, hμ⟩)).elim
  · rw [if_neg hμ]
    refine Finset.sum_eq_zero fun b hb => if_neg ?_
    rintro rfl
    exact hμ (mem_filter.mp hb).2

private lemma msymm_coeff_sampleExp {d : ℕ} (μ κ : Nat.Partition d) :
    (msymm (Fin d) ℚ μ).coeff (sampleExp d κ) = if μ = κ then 1 else 0 := by
  rw [msymm_coeff_antidiag μ (sampleExp_mem_antidiag κ), expParts_sampleExp]
  by_cases h : μ = κ
  · subst h; simp
  · have hp : κ.parts ≠ μ.parts := fun hp => h (Nat.Partition.ext hp.symm)
    rw [if_neg hp, if_neg h]

private lemma eq_sum_msymm_of_isHomogeneous_isSymmetric {d : ℕ} {f : MvPolynomial (Fin d) ℚ}
    (hhom : f.IsHomogeneous d) (hsym : f.IsSymmetric) :
    f = ∑ κ : Nat.Partition d, f.coeff (sampleExp d κ) • msymm (Fin d) ℚ κ := by
  ext e
  rw [coeff_sum]
  simp only [coeff_smul, smul_eq_mul]
  by_cases he : e ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag d
  · rw [Finset.sum_eq_single (shapeOfAntidiag e he)]
    · rw [msymm_coeff_antidiag _ he, shapeOfAntidiag_parts, if_pos rfl, mul_one]
      exact isSymmetric_coeff_eq_of_expParts_eq hsym
        ((expParts_sampleExp (shapeOfAntidiag e he)).symm)
    · intro κ _ hne
      have hne_p : expParts e ≠ κ.parts := fun hp => hne (Nat.Partition.ext hp.symm)
      rw [msymm_coeff_antidiag κ he, if_neg hne_p, mul_zero]
    · intro hno; exact (hno (mem_univ _)).elim
  · have hf0 : f.coeff e = 0 := by
      by_contra hne
      apply he
      rw [Finset.mem_finsuppAntidiag]
      refine ⟨?_, subset_univ _⟩
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hhom hne
    rw [hf0]; symm
    refine Finset.sum_eq_zero fun κ _ => ?_
    have hm0 : (msymm (Fin d) ℚ κ).coeff e = 0 := by
      rw [msymm_eq_sum_filter_antidiag, coeff_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [coeff_monomial, if_neg (fun h : b = e => he (h ▸ (mem_filter.mp hb).1))]
    rw [hm0, mul_zero]

private lemma msymm_isHomogeneous {d : ℕ} (μ : Nat.Partition d) :
    (msymm (Fin d) ℚ μ).IsHomogeneous d := by
  rw [msymm_eq_sum_filter_antidiag]
  refine IsHomogeneous.sum _ _ _ fun b hb => isHomogeneous_monomial _ ?_
  have hb_ad := (Finset.mem_finsuppAntidiag.mp (mem_filter.mp hb).1).1
  rw [Finsupp.degree_eq_weight_one]
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hb_ad

private lemma msymm_isSymmetric {d : ℕ} (μ : Nat.Partition d) :
    (msymm (Fin d) ℚ μ).IsSymmetric := by
  intro σ
  rw [msymm, map_sum]
  refine Fintype.sum_equiv (Nat.Partition.ofSymShapeEquiv μ σ) _ _ fun s => ?_
  rw [map_multiset_prod]
  congr 1
  have h1 : (((Nat.Partition.ofSymShapeEquiv μ σ s).1 : Sym (Fin d) d) : Multiset (Fin d)) =
      Multiset.map σ (s.1 : Multiset (Fin d)) :=
    Sym.coe_map s.1 σ
  have h2 : Multiset.map (⇑(rename ⇑σ))
      (Multiset.map (X : Fin d → MvPolynomial (Fin d) ℚ) (s.1 : Multiset (Fin d))) =
      Multiset.map (X : Fin d → MvPolynomial (Fin d) ℚ) (Multiset.map σ (s.1 : Multiset (Fin d))) := by
    rw [Multiset.map_map, Multiset.map_map]
    simp
  exact h2.trans (congrArg (Multiset.map (X : Fin d → MvPolynomial (Fin d) ℚ)) h1.symm)

private lemma psum_prod_isHomogeneous {N : ℕ} (s : Multiset ℕ) :
    ((s.map (psum (Fin N) ℚ)).prod).IsHomogeneous s.sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using isHomogeneous_one (Fin N) ℚ
  | cons n s ih =>
    have hp : (psum (Fin N) ℚ n).IsHomogeneous n :=
      IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i n
    simpa using hp.mul ih

private lemma psumPart_isHomogeneous_rat {N d : ℕ} (ρ : Nat.Partition d) :
    (psumPart (Fin N) ℚ ρ).IsHomogeneous d := by
  simpa only [psumPart, Nat.Partition.parts_sum] using psum_prod_isHomogeneous ρ.parts

private lemma psumPart_isSymmetric {N d : ℕ} (ρ : Nat.Partition d) :
    (psumPart (Fin N) ℚ ρ).IsSymmetric := by
  have h : ∀ s : Multiset ℕ, ((s.map (psum (Fin N) ℚ)).prod).IsSymmetric := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons n s ih => simpa using (psum_isSymmetric (Fin N) ℚ n).mul ih
  exact h ρ.parts

private lemma psum_span_all_hom_symm (d : ℕ) :
    ∀ {f : MvPolynomial (Fin d) ℚ}, f.IsHomogeneous d → f.IsSymmetric →
      f ∈ Submodule.span ℚ (Set.range (psumPart (Fin d) ℚ (n := d))) := by
  let Sset : Set (MvPolynomial (Fin d) ℚ) :=
    {g | ∃ s : Multiset ℕ, (∀ r ∈ s, 1 ≤ r) ∧ g = (s.map (psum (Fin d) ℚ)).prod}
  let S := Submodule.span ℚ Sset
  have h1_S : (1 : MvPolynomial (Fin d) ℚ) ∈ S :=
    Submodule.subset_span ⟨0, fun _ h => (Multiset.notMem_zero _ h).elim, by simp⟩
  have hmul_S : ∀ {a b}, a ∈ S → b ∈ S → a * b ∈ S := by
    intro a b ha hb
    refine Submodule.span_induction (p := fun x _ => x * b ∈ S) ?_ (by simp)
      (fun x y _ _ hx hy => by rw [add_mul]; exact S.add_mem hx hy)
      (fun c x _ hx => by rw [smul_mul_assoc]; exact S.smul_mem c hx) ha
    rintro _ ⟨s₁, hs₁, rfl⟩
    refine Submodule.span_induction (p := fun y _ => (s₁.map (psum (Fin d) ℚ)).prod * y ∈ S) ?_
      (by simp) (fun x y _ _ hx hy => by rw [mul_add]; exact S.add_mem hx hy)
      (fun c x _ hx => by rw [mul_smul_comm]; exact S.smul_mem c hx) hb
    rintro _ ⟨s₂, hs₂, rfl⟩
    refine Submodule.subset_span ⟨s₁ + s₂, fun r hr => ?_, by simp⟩
    rcases Multiset.mem_add.mp hr with h | h
    · exact hs₁ r h
    · exact hs₂ r h
  have hesymm_S : ∀ k : ℕ, esymm (Fin d) ℚ k ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simpa using h1_S
      | succ k =>
        have hnewt := mul_esymm_eq_sum (Fin d) ℚ (k + 1)
        have hsum_mem : ((-1 : MvPolynomial (Fin d) ℚ) ^ (k + 2) *
            ∑ a ∈ antidiagonal (k + 1) with a.1 < k + 1,
              (-1) ^ a.1 * esymm (Fin d) ℚ a.1 * psum (Fin d) ℚ a.2) ∈ S := by
          have hsign : ((-1 : ℚ) ^ (k + 2)) •
              (∑ a ∈ antidiagonal (k + 1) with a.1 < k + 1,
                ((-1 : ℚ) ^ a.1) • (esymm (Fin d) ℚ a.1 * psum (Fin d) ℚ a.2)) ∈ S := by
            refine S.smul_mem _ (S.sum_mem fun a ha => S.smul_mem _ ?_)
            obtain ⟨had, hlt⟩ := mem_filter.mp ha
            have ha2 : 1 ≤ a.2 := by
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at had; omega
            exact hmul_S (ih a.1 hlt) (Submodule.subset_span ⟨{a.2},
              fun r hr => by rw [Multiset.mem_singleton.mp hr]; exact ha2, by simp⟩)
          convert hsign using 1
          simp [Algebra.smul_def, map_pow, map_neg, map_one, mul_assoc]
        have hk_eq : esymm (Fin d) ℚ (k + 1) = ((k + 1 : ℚ)⁻¹) •
            (((k + 1 : ℕ) : MvPolynomial (Fin d) ℚ) * esymm (Fin d) ℚ (k + 1)) := by
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc]
          have hne : ((k + 1 : ℚ)) ≠ 0 := by positivity
          have hcast : ((k + 1 : ℕ) : MvPolynomial (Fin d) ℚ) = C ((k + 1 : ℚ)) := by simp
          rw [hcast, ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul]
        rw [hk_eq, hnewt]
        exact S.smul_mem _ hsum_mem
  have haeval_S : ∀ P : MvPolynomial (Fin d) ℚ,
      aeval (fun i : Fin d => esymm (Fin d) ℚ (i + 1)) P ∈ S := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, Algebra.algebraMap_eq_smul_one]
      exact S.smul_mem c h1_S
    | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact S.add_mem ih₁ ih₂
    | mul_X p₁ i ih₁ => rw [map_mul, aeval_X]; exact hmul_S ih₁ (hesymm_S (i + 1))
  intro f hhom hsym
  obtain ⟨q, hq⟩ := esymmAlgHom_fin_surjective ℚ (le_rfl : d ≤ d) ⟨f, hsym⟩
  have hf_eq : aeval (fun i : Fin d => esymm (Fin d) ℚ (i + 1)) q = f := by
    simpa [esymmAlgHom_apply] using congrArg Subtype.val hq
  have hf_S : f ∈ S := hf_eq ▸ haeval_S q
  rw [← homogeneousComponent_eq_self hhom]
  refine Submodule.span_induction (p := fun g _ =>
      homogeneousComponent d g ∈ Submodule.span ℚ (Set.range (psumPart (Fin d) ℚ (n := d))))
    ?_ (by simp)
    (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hf_S
  rintro _ ⟨s, hs_pos, rfl⟩
  by_cases hsd : s.sum = d
  · have hs_hom_d : ((s.map (psum (Fin d) ℚ)).prod).IsHomogeneous d :=
      hsd ▸ psum_prod_isHomogeneous s
    rw [homogeneousComponent_eq_self hs_hom_d]
    exact Submodule.subset_span ⟨⟨s, fun {_} h => Nat.lt_of_succ_le (hs_pos _ h), hsd⟩, rfl⟩
  · have h0 : homogeneousComponent d ((s.map (psum (Fin d) ℚ)).prod) = 0 := by
      ext e
      rw [coeff_homogeneousComponent, coeff_zero]
      split_ifs with hwe
      · by_contra hne
        rw [Finsupp.degree_eq_weight_one] at hwe
        exact hsd ((psum_prod_isHomogeneous s hne).symm.trans hwe)
      · rfl
    rw [h0]; exact Submodule.zero_mem _

private noncomputable def Pmat (d : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=
  Matrix.of fun ρ κ => (psumPart (Fin d) ℚ ρ).coeff (sampleExp d κ)

private lemma psumPart_eq_sum_Pmat (d : ℕ) (ρ : Nat.Partition d) :
    psumPart (Fin d) ℚ ρ = ∑ κ : Nat.Partition d, Pmat d ρ κ • msymm (Fin d) ℚ κ :=
  eq_sum_msymm_of_isHomogeneous_isSymmetric (psumPart_isHomogeneous_rat ρ) (psumPart_isSymmetric ρ)

private lemma isUnit_Pmat_and_inv (d : ℕ) :
    IsUnit (Pmat d) ∧ IsUnit (Pmat d)⁻¹ ∧
      ∀ lam : Nat.Partition d,
        msymm (Fin d) ℚ lam = ∑ ρ : Nat.Partition d, (Pmat d)⁻¹ lam ρ • psumPart (Fin d) ℚ ρ := by
  have hex : ∀ lam : Nat.Partition d, ∃ c : Nat.Partition d → ℚ,
      ∑ ρ, c ρ • psumPart (Fin d) ℚ ρ = msymm (Fin d) ℚ lam := fun lam =>
    Submodule.mem_span_range_iff_exists_fun ℚ |>.mp
      (psum_span_all_hom_symm d (msymm_isHomogeneous lam) (msymm_isSymmetric lam))
  choose B hB using hex
  let Bmat : Matrix (Nat.Partition d) (Nat.Partition d) ℚ := Matrix.of B
  have hBP : Bmat * Pmat d = 1 := by
    ext lam κ
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hc := congrArg (MvPolynomial.coeff (sampleExp d κ)) (hB lam)
    rw [msymm_coeff_sampleExp, coeff_sum] at hc
    simpa [Bmat, Pmat, coeff_smul, smul_eq_mul] using hc
  have hdet : IsUnit (Pmat d).det := by
    have h1 := congrArg Matrix.det hBP
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact ⟨⟨(Pmat d).det, Bmat.det, (mul_comm (Pmat d).det Bmat.det).trans h1, h1⟩, rfl⟩
  have hunitP : IsUnit (Pmat d) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hinv_eq : (Pmat d)⁻¹ = Bmat := Matrix.inv_eq_left_inv hBP
  refine ⟨hunitP, Matrix.isUnit_nonsing_inv_iff.mpr hunitP, fun lam => ?_⟩
  rw [hinv_eq]; exact (hB lam).symm

-- Robin Hood / Two-Part Squeeze Lemma for StrictlyDominated'
private lemma list_eq_of_perm_sorted_ge : ∀ (L₁ L₂ : List ℕ),
    L₁.Perm L₂ → L₁.Pairwise (· ≥ ·) → L₂.Pairwise (· ≥ ·) → L₁ = L₂
  | [], _, hp, _, _ => hp.nil_eq
  | _ :: _, [], hp, _, _ => hp.symm.nil_eq.symm
  | a :: L₁, b :: L₂, hp, h₁, h₂ => by
    obtain ⟨ha1, hL1⟩ := List.pairwise_cons.mp h₁
    obtain ⟨hb2, hL2⟩ := List.pairwise_cons.mp h₂
    have hab : a = b := by
      have ha_mem := hp.subset List.mem_cons_self
      have hb_mem := hp.symm.subset List.mem_cons_self
      rcases List.mem_cons.mp ha_mem with rfl | haL2
      · rfl
      · rcases List.mem_cons.mp hb_mem with rfl | hbL1
        · rfl
        · exact le_antisymm (hb2 a haL2) (ha1 b hbL1)
    subst hab
    rw [list_eq_of_perm_sorted_ge L₁ L₂ hp.cons_inv hL1 hL2]

private lemma sum_take_append_zero : ∀ (L : List ℕ) (k : ℕ),
    ((L ++ [0]).take k).sum = (L.take k).sum
  | [], 0 => rfl
  | [], _ + 1 => by simp
  | _ :: _, 0 => rfl
  | a :: L, k + 1 => by simp [sum_take_append_zero L k]

private lemma sort_ge_cons_zero (M : Multiset ℕ) :
    (0 ::ₘ M).sort (· ≥ ·) = M.sort (· ≥ ·) ++ [0] := by
  refine list_eq_of_perm_sorted_ge _ _ ?_ (Multiset.pairwise_sort _ (· ≥ ·)) ?_
  · rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.sort_eq]
    ext x
    by_cases hx : x = 0 <;> simp [hx]
  · rw [List.pairwise_append]
    refine ⟨Multiset.pairwise_sort M (· ≥ ·), List.pairwise_singleton _ _, fun x _ y hy => ?_⟩
    rw [List.mem_singleton.mp hy]; exact Nat.zero_le x

private lemma sum_take_sort_filter_ne_zero (M : Multiset ℕ) (k : ℕ) :
    (((M.filter (· ≠ 0)).sort (· ≥ ·)).take k).sum = ((M.sort (· ≥ ·)).take k).sum := by
  have hsplit : M = M.filter (· = 0) + M.filter (· ≠ 0) :=
    (Multiset.filter_add_not (· = 0) M).symm
  have hzeros : ∀ Z : Multiset ℕ, (∀ z ∈ Z, z = 0) → ∀ N : Multiset ℕ,
      (((Z + N).sort (· ≥ ·)).take k).sum = ((N.sort (· ≥ ·)).take k).sum := by
    intro Z
    induction Z using Multiset.induction_on with
    | empty => simp
    | cons z Z ih =>
      intro hz N
      have hz0 : z = 0 := hz z (Multiset.mem_cons_self z Z)
      subst hz0
      rw [Multiset.cons_add, sort_ge_cons_zero, sum_take_append_zero]
      exact ih (fun x hx => hz x (Multiset.mem_cons_of_mem hx)) N
  conv_rhs => rw [hsplit]
  exact (hzeros _ (fun z hz => (Multiset.mem_filter.mp hz).2) _).symm

private lemma submultiset_sum_le_take_list : ∀ (L : List ℕ), L.Pairwise (· ≥ ·) →
    ∀ (k : ℕ) (S : Multiset ℕ), S ≤ (L : Multiset ℕ) → S.card ≤ k → S.sum ≤ (L.take k).sum
  | [], _, _, S, hS, _ => by rw [Multiset.le_zero.mp hS]; simp
  | _, _, 0, S, _, hk => by rw [Multiset.card_eq_zero.mp (Nat.le_zero.mp hk)]; simp
  | a :: L, hp, k + 1, S, hS, hk => by
    obtain ⟨haL, hpL⟩ := List.pairwise_cons.mp hp
    by_cases haS : a ∈ S
    · have hS' : S.erase a ≤ (L : Multiset ℕ) := by
        have := Multiset.cons_erase haS ▸ hS
        exact (Multiset.cons_le_cons_iff a).mp this
      have hc' : (S.erase a).card ≤ k := by
        have hpos : 0 < S.card := Multiset.card_pos.mpr (fun h0 => Multiset.notMem_zero a (h0 ▸ haS))
        rw [Multiset.card_erase_of_mem haS, Nat.pred_eq_sub_one]; omega
      have hsumS : S.sum = a + (S.erase a).sum := by
        conv_lhs => rw [← Multiset.cons_erase haS, Multiset.sum_cons]
      rw [hsumS, List.take_succ_cons, List.sum_cons]
      exact Nat.add_le_add_left (submultiset_sum_le_take_list L hpL k _ hS' hc') a
    · have hSL : S ≤ (L : Multiset ℕ) := by
        rw [Multiset.le_iff_count]
        intro x
        have hx := Multiset.le_iff_count.mp hS x
        by_cases hxa : x = a
        · subst hxa; rw [Multiset.count_eq_zero.mpr haS]; exact Nat.zero_le _
        · rw [← Multiset.cons_coe, Multiset.count_cons_of_ne hxa] at hx
          exact hx
      by_cases hS0 : S = 0
      · subst hS0; simp
      · obtain ⟨x, hxS⟩ := Multiset.exists_mem_of_ne_zero hS0
        have hxa : x ≤ a := haL x (Multiset.mem_coe.mp (Multiset.subset_of_le hSL hxS))
        have hS' : S.erase x ≤ (L : Multiset ℕ) := (Multiset.erase_le x S).trans hSL
        have hc' : (S.erase x).card ≤ k := by
          have hpos : 0 < S.card := Multiset.card_pos.mpr hS0
          rw [Multiset.card_erase_of_mem hxS, Nat.pred_eq_sub_one]; omega
        have hsumS : S.sum = x + (S.erase x).sum := by
          conv_lhs => rw [← Multiset.cons_erase hxS, Multiset.sum_cons]
        rw [hsumS, List.take_succ_cons, List.sum_cons]
        exact Nat.add_le_add hxa (submultiset_sum_le_take_list L hpL k _ hS' hc')

private lemma multiset_le_add_split : ∀ (X Y S : Multiset ℕ), S ≤ X + Y →
    ∃ T U : Multiset ℕ, T ≤ X ∧ U ≤ Y ∧ S = T + U := by
  intro X
  induction X using Multiset.induction_on with
  | empty =>
    intro Y S hS
    exact ⟨0, S, le_rfl, by simpa using hS, by simp⟩
  | cons x X ih =>
    intro Y S hS
    by_cases hx : x ∈ S
    · have hS' : S.erase x ≤ X + Y := by
        rw [Multiset.cons_add] at hS
        exact (Multiset.cons_le_cons_iff x).mp (by rwa [Multiset.cons_erase hx])
      obtain ⟨T, U, hTX, hUY, hTU⟩ := ih Y (S.erase x) hS'
      refine ⟨x ::ₘ T, U, Multiset.cons_le_cons x hTX, hUY, ?_⟩
      rw [Multiset.cons_add, ← hTU, Multiset.cons_erase hx]
    · have hS' : S ≤ X + Y := by
        rw [Multiset.cons_add, Multiset.le_iff_count] at hS
        rw [Multiset.le_iff_count]
        intro z
        by_cases hzx : z = x
        · subst hzx; rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
        · simpa [Multiset.count_cons_of_ne hzx] using hS z
      obtain ⟨T, U, hTX, hUY, hTU⟩ := ih Y S hS'
      exact ⟨T, U, hTX.trans (Multiset.le_cons_self X x), hUY, hTU⟩

private lemma robin_hood_squeeze {d : ℕ} {a b c e : ℕ} (R : Multiset ℕ)
    (hac : a < c) (hae : a < e) (hcb : c < b) (heb : e < b) (hsum : c + e = a + b)
    (hM : (a ::ₘ b ::ₘ R).sum = d) :
    let hM' : (c ::ₘ e ::ₘ R).sum = d := by simpa [← add_assoc, hsum] using hM
    StrictlyDominated' (Nat.Partition.ofSums d (c ::ₘ e ::ₘ R) hM')
      (Nat.Partition.ofSums d (a ::ₘ b ::ₘ R) hM) := by
  intro hM'
  refine ⟨?_, fun k => ?_⟩
  · intro heq
    have hp := congrArg (fun p : Nat.Partition d => (p.parts.filter (b ≤ ·)).card) heq
    simp only [Nat.Partition.ofSums_parts] at hp
    have hb0 : ∀ M : Multiset ℕ, (M.filter (· ≠ 0)).filter (b ≤ ·) = M.filter (b ≤ ·) := fun M => by
      rw [Multiset.filter_filter]
      congr 1; ext x; exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
    rw [hb0, hb0] at hp
    simp only [Multiset.filter_cons, if_neg (show ¬ b ≤ c by omega),
      if_neg (show ¬ b ≤ e by omega), if_neg (show ¬ b ≤ a by omega),
      if_pos (le_rfl : b ≤ b), Multiset.card_add,
      Multiset.card_singleton, zero_add] at hp
    omega
  · simp only [Nat.Partition.ofSums_parts]
    rw [sum_take_sort_filter_ne_zero, sum_take_sort_filter_ne_zero]
    let L' := (c ::ₘ e ::ₘ R).sort (· ≥ ·)
    let S' : Multiset ℕ := (L'.take k : List ℕ)
    have hS'_le : S' ≤ (c ::ₘ e ::ₘ (0 : Multiset ℕ)) + R := by
      have h1 : S' ≤ (L' : Multiset ℕ) := Multiset.coe_le.mpr (List.take_sublist k L').subperm
      rw [Multiset.sort_eq] at h1
      simpa using h1
    have hS'_card : S'.card ≤ k := by simp [S', List.length_take]
    obtain ⟨T, U, hT, hU, hS'_eq⟩ := multiset_le_add_split (c ::ₘ e ::ₘ 0) R S' hS'_le
    have hT_card : T.card ≤ 2 := by simpa using Multiset.card_le_card hT
    have hexS : ∃ V : Multiset ℕ, V ≤ a ::ₘ b ::ₘ (0 : Multiset ℕ) ∧ V.card = T.card ∧ T.sum ≤ V.sum := by
      interval_cases htc : T.card
      · rw [Multiset.card_eq_zero.mp htc]
        exact ⟨0, Multiset.zero_le _, rfl, le_rfl⟩
      · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp htc
        have hx_mem : x ∈ c ::ₘ e ::ₘ (0 : Multiset ℕ) := Multiset.subset_of_le hT (Multiset.mem_singleton_self x)
        have hxb : x ≤ b := by
          simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx_mem
          rcases hx_mem with rfl | rfl <;> omega
        refine ⟨b ::ₘ 0, ?_, by simp, by simpa using hxb⟩
        exact (Multiset.cons_le_cons b (Multiset.zero_le 0)).trans (Multiset.le_cons_self _ a)
      · have heqT : T = c ::ₘ e ::ₘ 0 :=
          Multiset.eq_of_le_of_card_le hT (by simp [htc])
        subst heqT
        exact ⟨a ::ₘ b ::ₘ 0, le_rfl, by simp, by simp; omega⟩
    obtain ⟨V, hV_le, hV_card, hTV_sum⟩ := hexS
    have hVU_le : V + U ≤ ((a ::ₘ b ::ₘ R).sort (· ≥ ·) : Multiset ℕ) := by
      rw [Multiset.sort_eq]
      simpa using add_le_add hV_le hU
    have hVU_card : (V + U).card ≤ k := by
      rw [hS'_eq, Multiset.card_add] at hS'_card
      rw [Multiset.card_add, hV_card]; exact hS'_card
    calc (L'.take k).sum = S'.sum := by simp [S']
      _ = T.sum + U.sum := by rw [hS'_eq, Multiset.sum_add]
      _ ≤ V.sum + U.sum := Nat.add_le_add_right hTV_sum _
      _ = (V + U).sum := (Multiset.sum_add V U).symm
      _ ≤ (((a ::ₘ b ::ₘ R).sort (· ≥ ·)).take k).sum :=
        submultiset_sum_le_take_list _ (Multiset.pairwise_sort _ (· ≥ ·)) k _ hVU_le hVU_card

end Part1



section Part2

private abbrev centralizerFactor' {d : ℕ} := @OMA.S_mo_169046.centralizerFactor d

private lemma centralizerFactor_eq_prod_Icc {d e : ℕ} (hed : e ≤ d) (τ : Nat.Partition e) :
    centralizerFactor' τ =
      ∏ k ∈ Icc 1 d, (k ^ τ.parts.count k * (τ.parts.count k).factorial) := by
  rw [centralizerFactor']
  refine prod_subset (fun k hk => ?_) (fun k _ hk => ?_)
  · have hmem := Multiset.mem_toFinset.mp hk
    exact mem_Icc.mpr ⟨τ.parts_pos hmem, (Nat.Partition.le_of_mem_parts hmem).trans hed⟩
  · have hc0 : τ.parts.count k = 0 := Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hk)
    simp [hc0]

private lemma psumPart_eq_prod_Icc {N d e : ℕ} (hed : e ≤ d) (τ : Nat.Partition e) :
    psumPart (Fin N) ℚ τ = ∏ k ∈ Icc 1 d, psum (Fin N) ℚ k ^ τ.parts.count k := by
  have hm : τ.parts = ∑ k ∈ τ.parts.toFinset, Multiset.replicate (τ.parts.count k) k := by
    ext r; simp [Multiset.count_sum', Multiset.count_replicate, Multiset.mem_toFinset,
      Multiset.count_eq_zero]
  rw [psumPart]
  conv_lhs => rw [hm]
  have hmap_sum : ∀ (s : Finset ℕ) (f : ℕ → Multiset ℕ),
      ((∑ k ∈ s, f k).map (psum (Fin N) ℚ)).prod = ∏ k ∈ s, ((f k).map (psum (Fin N) ℚ)).prod := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [sum_insert ha, prod_insert ha, Multiset.map_add, Multiset.prod_add, ih]
  rw [hmap_sum]
  simp only [Multiset.map_replicate, Multiset.prod_replicate]
  refine prod_subset (fun k hk => ?_) (fun k _ hk => ?_)
  · have hmem := Multiset.mem_toFinset.mp hk
    exact mem_Icc.mpr ⟨τ.parts_pos hmem, (Nat.Partition.le_of_mem_parts hmem).trans hed⟩
  · have hc0 : τ.parts.count k = 0 := Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hk)
    simp [hc0]

private abbrev Idx (d : ℕ) := Σ a : Fin (d + 1), Nat.Partition (d - a.val)

private def weight' (q : ℚ) {e : ℕ} (ρ : Nat.Partition e) : ℚ :=
  q ^ ρ.parts.card * (centralizerFactor' ρ : ℚ)

private def W_idx (q : ℚ) {d : ℕ} (x : Idx d) : ℚ := weight' q x.2

private def Lmat (q : ℚ) (d : ℕ) : Matrix (Idx d) (Idx d) ℚ := Matrix.of fun x y =>
  if x.1 = y.1 then
    if x.2.parts = y.2.parts then (q - 1) * (y.1.val : ℚ) else 0
  else if x.1.val < y.1.val then
    if x.2.parts = (y.1.val - x.1.val) ::ₘ y.2.parts then 1 else 0
  else
    if (x.1.val - y.1.val) ::ₘ x.2.parts = y.2.parts then
      q * ((x.1.val - y.1.val : ℕ) : ℚ) * (y.2.parts.count (x.1.val - y.1.val) : ℚ)
    else 0

private lemma weight_cons_eq (q : ℚ) {d e₁ e₂ : ℕ} (he₁ : e₁ ≤ d) (he₂ : e₂ ≤ d)
    (σ : Nat.Partition e₁) (ρ : Nat.Partition e₂) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (hparts : σ.parts = k ::ₘ ρ.parts) :
    weight' q σ = q * (k : ℚ) * (σ.parts.count k : ℚ) * weight' q ρ := by
  have hcard : σ.parts.card = ρ.parts.card + 1 := by rw [hparts, Multiset.card_cons]
  have hcnt_k : σ.parts.count k = ρ.parts.count k + 1 := by rw [hparts, Multiset.count_cons_self]
  have hk_mem : k ∈ Icc 1 d := mem_Icc.mpr ⟨hk1, hkd⟩
  have hcf_σ := centralizerFactor_eq_prod_Icc he₁ σ
  have hcf_ρ := centralizerFactor_eq_prod_Icc he₂ ρ
  have hcf_rel : centralizerFactor' σ = k * (ρ.parts.count k + 1) * centralizerFactor' ρ := by
    rw [hcf_σ, hcf_ρ, ← mul_prod_erase (Icc 1 d) _ hk_mem, ← mul_prod_erase (Icc 1 d) _ hk_mem]
    have herase : ∏ r ∈ (Icc 1 d).erase k, (r ^ σ.parts.count r * (σ.parts.count r).factorial) =
        ∏ r ∈ (Icc 1 d).erase k, (r ^ ρ.parts.count r * (ρ.parts.count r).factorial) := by
      refine prod_congr rfl fun r hr => ?_
      have hne : r ≠ k := (mem_erase.mp hr).1
      rw [hparts, Multiset.count_cons_of_ne hne]
    rw [herase, hcnt_k, pow_succ', Nat.factorial_succ]
    ring
  dsimp only [weight']
  rw [hcard, pow_succ', hcf_rel, hcnt_k]
  push_cast
  ring

private lemma Lmat_symm (q : ℚ) (d : ℕ) (x y : Idx d) :
    Lmat q d x y * W_idx q x = Lmat q d y x * W_idx q y := by
  have step_lt : ∀ u v : Idx d, u.1.val < v.1.val →
      Lmat q d u v * W_idx q u = Lmat q d v u * W_idx q v := by
    intro u v huv
    have hne_uv : u.1 ≠ v.1 := fun h => (ne_of_lt huv) (congrArg Fin.val h)
    have hnot_vu : ¬ v.1.val < u.1.val := not_lt_of_gt huv
    simp only [Lmat, Matrix.of_apply, W_idx]
    rw [if_neg hne_uv, if_pos huv, if_neg hne_uv.symm, if_neg hnot_vu]
    by_cases hp : u.2.parts = (v.1.val - u.1.val) ::ₘ v.2.parts
    · rw [if_pos hp, if_pos hp.symm, one_mul]
      exact weight_cons_eq q (Nat.sub_le _ _) (Nat.sub_le _ _) u.2 v.2
        (by omega) (by have := v.1.isLt; omega) hp
    · have hp' : (v.1.val - u.1.val) ::ₘ v.2.parts ≠ u.2.parts := Ne.symm hp
      rw [if_neg hp, if_neg hp', zero_mul, zero_mul]
  rcases lt_trichotomy x.1.val y.1.val with hlt | heq | hgt
  · exact step_lt x y hlt
  · have hxy1 : x.1 = y.1 := Fin.ext heq
    simp only [Lmat, Matrix.of_apply, W_idx]
    rw [if_pos hxy1, if_pos hxy1.symm]
    by_cases hp : x.2.parts = y.2.parts
    · rw [if_pos hp, if_pos hp.symm]
      have hw : weight' q x.2 = weight' q y.2 := by
        unfold weight' centralizerFactor' OMA.S_mo_169046.centralizerFactor; rw [hp]
      have hval : (x.1.val : ℚ) = (y.1.val : ℚ) := by exact_mod_cast heq
      rw [hval, hw]
    · rw [if_neg hp, if_neg (Ne.symm hp), zero_mul, zero_mul]
  · exact (step_lt y x hgt).symm

private lemma Lmat_pow_symm (q : ℚ) (d m : ℕ) (x y : Idx d) :
    ((Lmat q d ^ m) x y) * W_idx q x = ((Lmat q d ^ m) y x) * W_idx q y := by
  induction m generalizing x y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  | succ m ih =>
    conv_lhs => rw [pow_succ, Matrix.mul_apply, sum_mul]
    conv_rhs => rw [pow_succ', Matrix.mul_apply, sum_mul]
    refine sum_congr rfl fun z _ => ?_
    calc (Lmat q d ^ m) x z * Lmat q d z y * W_idx q x
        = ((Lmat q d ^ m) x z * W_idx q x) * Lmat q d z y := by ring
      _ = ((Lmat q d ^ m) z x * W_idx q z) * Lmat q d z y := by rw [ih x z]
      _ = (Lmat q d ^ m) z x * (Lmat q d z y * W_idx q z) := by ring
      _ = (Lmat q d ^ m) z x * (Lmat q d y z * W_idx q y) := by rw [Lmat_symm q d z y]
      _ = Lmat q d y z * (Lmat q d ^ m) z x * W_idx q y := by ring

private def idxZero {d : ℕ} (ρ : Nat.Partition d) : Idx d :=
  ⟨⟨0, Nat.zero_lt_succ d⟩, ρ⟩

private def Dsum_NS (q : ℚ) (d m : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=
  Matrix.of fun σ ρ =>
    (d : ℚ) * ((Lmat q d ^ m) (idxZero σ) (idxZero ρ)) +
      ((Lmat q d ^ (m + 1)) (idxZero σ) (idxZero ρ))

private lemma Dsum_NS_symm (q : ℚ) (d m : ℕ) (σ ρ : Nat.Partition d) :
    Dsum_NS q d m σ ρ * weight' q σ = Dsum_NS q d m ρ σ * weight' q ρ := by
  simp only [Dsum_NS, Matrix.of_apply]
  have h1 := Lmat_pow_symm q d m (idxZero σ) (idxZero ρ)
  have h2 := Lmat_pow_symm q d (m + 1) (idxZero σ) (idxZero ρ)
  have hw1 : W_idx q (idxZero σ) = weight' q σ := rfl
  have hw2 : W_idx q (idxZero ρ) = weight' q ρ := rfl
  rw [hw1, hw2] at h1 h2
  linear_combination (d : ℚ) * h1 + h2

-- Divided-difference operator `X j * (F - s_{ij} F) / (X i - X j)` and `Dtilde`
private noncomputable def upd2 {d : ℕ} (e : Fin d →₀ ℕ) (i j : Fin d) (ai aj : ℕ) : Fin d →₀ ℕ :=
  (e.update j aj).update i ai

private lemma upd2_eq_add_rest {d : ℕ} (e : Fin d →₀ ℕ) {i j : Fin d} (hij : i ≠ j) (ai aj : ℕ) :
    upd2 e i j ai aj =
      Finsupp.single i ai + Finsupp.single j aj + (e.erase j).erase i := by
  ext r
  simp only [upd2, Finsupp.coe_update, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
    Finsupp.erase_apply]
  by_cases hri : r = i
  · subst hri; simp [Ne.symm hij]
  · by_cases hrj : r = j
    · subst hrj; simp [hri, Ne.symm hri]
    · simp [hri, hrj, Ne.symm hri, Ne.symm hrj]

private noncomputable def divDiffMon {d : ℕ} (i j : Fin d) (e : Fin d →₀ ℕ) :
    MvPolynomial (Fin d) ℚ :=
  if i = j then 0
  else if e j < e i then
    ∑ t ∈ range (e i - e j), monomial (upd2 e i j (e i - 1 - t) (e j + 1 + t)) 1
  else if e i < e j then
    - ∑ t ∈ range (e j - e i), monomial (upd2 e i j (e j - 1 - t) (e i + 1 + t)) 1
  else 0

private lemma coeff_zero_of_notMem_support {d : ℕ} {F : MvPolynomial (Fin d) ℚ} {e : Fin d →₀ ℕ}
    (he : e ∉ F.support) : F.coeff e = 0 := by
  by_contra hne
  exact he (mem_support_iff.mpr hne)

private noncomputable def divDiffL {d : ℕ} (i j : Fin d) :
    MvPolynomial (Fin d) ℚ →ₗ[ℚ] MvPolynomial (Fin d) ℚ where
  toFun F := ∑ e ∈ F.support, F.coeff e • divDiffMon i j e
  map_add' F G := by
    have hsubF : F.support ⊆ F.support ∪ G.support := subset_union_left
    have hsubG : G.support ⊆ F.support ∪ G.support := subset_union_right
    have hsubFG : (F + G).support ⊆ F.support ∪ G.support := support_add
    rw [sum_subset hsubFG (fun e _ he => by rw [coeff_zero_of_notMem_support he, zero_smul]),
      sum_subset hsubF (fun e _ he => by rw [coeff_zero_of_notMem_support he, zero_smul]),
      sum_subset hsubG (fun e _ he => by rw [coeff_zero_of_notMem_support he, zero_smul]),
      ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [coeff_add, add_smul]
  map_smul' c F := by
    dsimp only [RingHom.id_apply]
    have hsub : (c • F).support ⊆ F.support := support_smul
    rw [sum_subset hsub (fun e _ he => by rw [coeff_zero_of_notMem_support he, zero_smul]), smul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [coeff_smul, smul_eq_mul, mul_smul]

private lemma divDiffL_monomial {d : ℕ} (i j : Fin d) (e : Fin d →₀ ℕ) (c : ℚ) :
    divDiffL i j (monomial e c) = c • divDiffMon i j e := by
  change (∑ x ∈ (monomial e c).support, (monomial e c).coeff x • divDiffMon i j x) = _
  rw [sum_subset support_monomial_subset
    (fun x _ hx => by rw [coeff_zero_of_notMem_support hx, zero_smul])]
  simp [coeff_monomial]

private lemma mul_sub_divDiffMon {d : ℕ} {i j : Fin d} (hij : i ≠ j) (e : Fin d →₀ ℕ) :
    (X i - X j) * divDiffMon i j e =
      X j * (monomial e 1 - rename (Equiv.swap i j) (monomial e 1)) := by
  have htel : ∀ a b : ℕ, a < b →
      (X i - X j) * (∑ t ∈ range (b - a),
        (X i : MvPolynomial (Fin d) ℚ) ^ (b - 1 - t) * X j ^ (a + 1 + t)) =
      X j * (X i ^ b * X j ^ a - X i ^ a * X j ^ b) := by
    intro a b hab
    rw [mul_sum]
    let f (t : ℕ) : MvPolynomial (Fin d) ℚ := X i ^ (b - t) * X j ^ (a + 1 + t)
    have hstep : ∀ t ∈ range (b - a),
        (X i - X j) * (X i ^ (b - 1 - t) * X j ^ (a + 1 + t)) = f t - f (t + 1) := by
      intro t ht
      have hlt := mem_range.mp ht
      have hb1 : b - t = (b - 1 - t) + 1 := by omega
      have hb2 : b - (t + 1) = b - 1 - t := by omega
      have ha2 : a + 1 + (t + 1) = (a + 1 + t) + 1 := by omega
      dsimp only [f]
      rw [hb1, hb2, ha2, pow_succ, pow_succ]; ring
    rw [sum_congr rfl hstep, sum_range_sub' f (b - a)]
    dsimp only [f]
    rw [Nat.sub_zero, add_zero, Nat.sub_sub_self (le_of_lt hab),
      Nat.add_comm a 1, Nat.add_assoc, Nat.add_sub_cancel' (le_of_lt hab), pow_add, pow_add, pow_one]
    ring
  let er := (e.erase j).erase i
  have hmon_u : ∀ ai aj : ℕ,
      monomial (upd2 e i j ai aj) (1 : ℚ) = X i ^ ai * X j ^ aj * monomial er 1 := by
    intro ai aj
    rw [upd2_eq_add_rest e hij ai aj, X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul, monomial_mul, one_mul, one_mul]
  have he_self : monomial e (1 : ℚ) = X i ^ e i * X j ^ e j * monomial er 1 := by
    have hu : upd2 e i j (e i) (e j) = e := by
      ext r; simp only [upd2, Finsupp.coe_update]
      by_cases hri : r = i
      · subst hri; simp
      · by_cases hrj : r = j
        · subst hrj; simp [hri]
        · simp [hri]
    conv_lhs => rw [← hu]
    exact hmon_u (e i) (e j)
  have he_swap : rename (Equiv.swap i j) (monomial e (1 : ℚ)) =
      X i ^ e j * X j ^ e i * monomial er 1 := by
    rw [rename_monomial]
    have hsw : e.mapDomain (Equiv.swap i j) = upd2 e i j (e j) (e i) := by
      ext r
      rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap]
      simp only [upd2, Finsupp.coe_update]
      by_cases hri : r = i
      · subst hri; simp
      · by_cases hrj : r = j
        · subst hrj; simp [hri]
        · simp [hri, hrj, Equiv.swap_apply_of_ne_of_ne hri hrj]
    rw [hsw, hmon_u]
  dsimp only [divDiffMon]
  rw [if_neg hij]
  rcases lt_trichotomy (e j) (e i) with hlt | heq | hgt
  · rw [if_pos hlt]
    have hsum_eq : (∑ t ∈ range (e i - e j), monomial (upd2 e i j (e i - 1 - t) (e j + 1 + t)) (1 : ℚ)) =
        (∑ t ∈ range (e i - e j), X i ^ (e i - 1 - t) * X j ^ (e j + 1 + t)) * monomial er 1 := by
      rw [sum_mul]; exact sum_congr rfl fun t _ => hmon_u _ _
    rw [hsum_eq, ← mul_assoc, htel (e j) (e i) hlt, he_swap, he_self]; ring
  · rw [if_neg (by omega), if_neg (by omega), mul_zero, he_swap, he_self, heq, sub_self, mul_zero]
  · rw [if_neg (not_lt_of_gt hgt), if_pos hgt]
    have hsum_eq : (∑ t ∈ range (e j - e i), monomial (upd2 e i j (e j - 1 - t) (e i + 1 + t)) (1 : ℚ)) =
        (∑ t ∈ range (e j - e i), X i ^ (e j - 1 - t) * X j ^ (e i + 1 + t)) * monomial er 1 := by
      rw [sum_mul]; exact sum_congr rfl fun t _ => hmon_u _ _
    rw [hsum_eq, mul_neg, ← mul_assoc, htel (e i) (e j) hgt, he_swap, he_self]; ring

private lemma mul_sub_divDiffL {d : ℕ} {i j : Fin d} (hij : i ≠ j) (F : MvPolynomial (Fin d) ℚ) :
    (X i - X j) * divDiffL i j F = X j * (F - rename (Equiv.swap i j) F) := by
  induction F using MvPolynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, mul_add, ihp, ihq, map_add]; ring
  | monomial e c =>
    have hm : monomial e c = c • monomial e (1 : ℚ) := by simp [smul_monomial]
    rw [hm, map_smul, divDiffL_monomial, one_smul, map_smul, mul_smul_comm,
      mul_sub_divDiffMon hij e, ← mul_smul_comm, smul_sub]

private lemma X_sub_X_ne_zero {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (X i - X j : MvPolynomial (Fin d) ℚ) ≠ 0 := by
  intro hz
  have hc := congrArg (aeval fun r : Fin d => if r = i then (1 : ℚ) else 0) hz
  simp [hij.symm] at hc

private lemma divDiffL_X_pow_mul_symm {d : ℕ} {i j : Fin d} (hij : i ≠ j) (b : ℕ)
    {g : MvPolynomial (Fin d) ℚ} (hg : g.IsSymmetric) :
    divDiffL i j (X i ^ b * g) = (∑ a ∈ range b, X i ^ a * X j ^ (b - a)) * g := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero hij)
  rw [mul_sub_divDiffL hij]
  have hren : rename (Equiv.swap i j) (X i ^ b * g) = X j ^ b * g := by
    rw [map_mul, map_pow, rename_X, Equiv.swap_apply_left, hg (Equiv.swap i j)]
  rw [hren]
  cases b with
  | zero => simp
  | succ b =>
    let f (a : ℕ) : MvPolynomial (Fin d) ℚ := X i ^ a * X j ^ (b + 2 - a)
    have htel : (X i - X j : MvPolynomial (Fin d) ℚ) *
        ∑ a ∈ range (b + 1), X i ^ a * X j ^ (b + 1 - a) =
        X j * (X i ^ (b + 1) - X j ^ (b + 1)) := by
      rw [mul_sum]
      have hstep : ∀ a ∈ range (b + 1),
          (X i - X j : MvPolynomial (Fin d) ℚ) * (X i ^ a * X j ^ (b + 1 - a)) =
            f (a + 1) - f a := by
        intro a ha
        have hlt := mem_range.mp ha
        have hb1 : b + 2 - (a + 1) = b + 1 - a := by omega
        have hb2 : b + 2 - a = (b + 1 - a) + 1 := by omega
        dsimp only [f]
        rw [hb1, hb2, pow_succ, pow_succ]; ring
      rw [sum_congr rfl hstep, sum_range_sub f (b + 1)]
      dsimp only [f]
      have hsub1 : b + 2 - (b + 1) = 1 := by omega
      rw [hsub1, pow_one, Nat.sub_zero, pow_zero, one_mul, pow_succ (X j) (b + 1)]; ring
    rw [← mul_assoc, htel]; ring

private noncomputable def Dtilde (q : ℚ) {d : ℕ} (i : Fin d) :
    MvPolynomial (Fin d) ℚ →ₗ[ℚ] MvPolynomial (Fin d) ℚ where
  toFun F := q • (X i * pderiv i F) + ∑ j ∈ univ.erase i, divDiffL i j F
  map_add' F G := by simp only [map_add, mul_add, smul_add, sum_add_distrib]; abel
  map_smul' c F := by
    simp only [RingHom.id_apply, LinearMap.map_smul, Derivation.map_smul,
      mul_smul_comm, smul_comm q c, smul_sum, smul_add]

private lemma derivation_prod_finset {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (D : Derivation R A A) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → A) :
    D (∏ k ∈ s, f k) = ∑ k ∈ s, (∏ r ∈ s.erase k, f r) * D (f k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, D.leibniz, ih, sum_insert ha, erase_insert ha, smul_eq_mul, smul_eq_mul,
      mul_sum, add_comm]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hne : a ≠ k := fun h => ha (h ▸ hk)
    have ha' : a ∉ s.erase k := fun h => ha (mem_of_mem_erase h)
    rw [erase_insert_of_ne hne, prod_insert ha', mul_assoc]

private lemma pderiv_psum {d : ℕ} (i : Fin d) {k : ℕ} (hk : 1 ≤ k) :
    pderiv i (psum (Fin d) ℚ k) = (k : ℚ) • X i ^ (k - 1) := by
  rw [psum, map_sum, sum_eq_single i]
  · cases k with
    | zero => omega
    | succ k =>
      clear hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ (X i) (k + 1), Derivation.leibniz, pderiv_X_self, ih]
        simp only [Nat.add_sub_cancel, smul_eq_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq,
          Nat.cast_add, Nat.cast_one, map_add, map_one]
        rw [pow_succ]; ring
  · intro j _ hji
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz, ih, pderiv_X_of_ne hji, smul_zero, smul_zero, add_zero]
  · intro hi; exact (hi (mem_univ i)).elim

private lemma pderiv_pow_apply {d : ℕ} (i : Fin d) (g : MvPolynomial (Fin d) ℚ) :
    ∀ c : ℕ, pderiv i (g ^ c) = (c : ℚ) • (g ^ (c - 1) * pderiv i g)
  | 0 => by simp
  | 1 => by simp
  | c + 2 => by
    have hc2 : c + 2 - 1 = c + 1 := rfl
    rw [hc2, pow_succ g (c + 1), Derivation.leibniz, pderiv_pow_apply i g (c + 1)]
    simp only [Nat.add_sub_cancel, smul_eq_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_one, map_ofNat]
    rw [pow_succ g c]; ring

private lemma psumPart_isSymmetric' {N d : ℕ} (ρ : Nat.Partition d) :
    (psumPart (Fin N) ℚ ρ).IsSymmetric := by
  have h : ∀ s : Multiset ℕ, ((s.map (psum (Fin N) ℚ)).prod).IsSymmetric := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons n s ih => simpa using (psum_isSymmetric (Fin N) ℚ n).mul ih
  exact h ρ.parts

private lemma X_mul_pderiv_X_pow {d : ℕ} (i : Fin d) (m : ℕ) :
    X i * pderiv i ((X i : MvPolynomial (Fin d) ℚ) ^ m) = (m : ℚ) • X i ^ m := by
  rw [pderiv_pow_apply, pderiv_X_self, mul_one, mul_smul_comm]
  cases m with
  | zero => simp
  | succ m => simp [pow_succ']

private lemma idx_ext {d : ℕ} {x y : Idx d} (h1 : x.1.val = y.1.val)
    (h2 : x.2.parts = y.2.parts) : x = y := by
  rcases x with ⟨⟨a, ha⟩, px⟩
  rcases y with ⟨⟨b, hb⟩, py⟩
  dsimp at h1 h2
  subst h1
  congr 1
  exact Nat.Partition.ext h2

private lemma q_X_mul_pderiv_psumPart (q : ℚ) {d : ℕ} (i : Fin d) (y : Idx d) :
    q • (X i ^ y.1.val * (X i * pderiv i (psumPart (Fin d) ℚ y.2))) =
      ∑ x ∈ univ.filter (fun x : Idx d => y.1.val < x.1.val),
        Lmat q d x y • (X i ^ x.1.val * psumPart (Fin d) ℚ x.2) := by
  have hy_sub : d - y.1.val ≤ d := Nat.sub_le d y.1.val
  conv_lhs => rw [psumPart_eq_prod_Icc hy_sub y.2]
  rw [derivation_prod_finset (pderiv i) (Icc 1 d), mul_sum, mul_sum, smul_sum]
  have lhs_term : ∀ k ∈ Icc 1 d,
      q • (X i ^ y.1.val * (X i * ((∏ r ∈ (Icc 1 d).erase k, psum (Fin d) ℚ r ^ y.2.parts.count r) *
        pderiv i (psum (Fin d) ℚ k ^ y.2.parts.count k)))) =
      (q * (k : ℚ) * (y.2.parts.count k : ℚ)) •
        (X i ^ (y.1.val + k) * (psum (Fin d) ℚ k ^ (y.2.parts.count k - 1) *
          ∏ r ∈ (Icc 1 d).erase k, psum (Fin d) ℚ r ^ y.2.parts.count r)) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    rw [pderiv_pow_apply, pderiv_psum i hk1]
    simp only [mul_smul_comm, smul_smul]
    have hpow : (X i : MvPolynomial (Fin d) ℚ) ^ (y.1.val + k) =
        X i ^ y.1.val * X i * X i ^ (k - 1) := by
      have hk_eq : y.1.val + k = y.1.val + 1 + (k - 1) := by omega
      rw [hk_eq, pow_add, pow_add, pow_one]
    congr 1
    · ring
    · rw [hpow]; ring
  rw [sum_congr rfl lhs_term]
  have lhs_filt : (∑ k ∈ Icc 1 d,
      (q * (k : ℚ) * (y.2.parts.count k : ℚ)) •
        (X i ^ (y.1.val + k) * (psum (Fin d) ℚ k ^ (y.2.parts.count k - 1) *
          ∏ r ∈ (Icc 1 d).erase k, psum (Fin d) ℚ r ^ y.2.parts.count r))) =
      ∑ k ∈ (Icc 1 d).filter (fun k => k ∈ y.2.parts),
        (q * (k : ℚ) * (y.2.parts.count k : ℚ)) •
          (X i ^ (y.1.val + k) * (psum (Fin d) ℚ k ^ (y.2.parts.count k - 1) *
            ∏ r ∈ (Icc 1 d).erase k, psum (Fin d) ℚ r ^ y.2.parts.count r)) := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 d) (fun k => k ∈ y.2.parts)]
    suffices h0 : (∑ k ∈ (Icc 1 d).filter (fun k => ¬ k ∈ y.2.parts),
        (q * (k : ℚ) * (y.2.parts.count k : ℚ)) •
          (X i ^ (y.1.val + k) * (psum (Fin d) ℚ k ^ (y.2.parts.count k - 1) *
            ∏ r ∈ (Icc 1 d).erase k, psum (Fin d) ℚ r ^ y.2.parts.count r))) = 0 by
      rw [h0, add_zero]
    refine sum_eq_zero fun k hk => ?_
    have hc0 : y.2.parts.count k = 0 := Multiset.count_eq_zero.mpr (mem_filter.mp hk).2
    simp [hc0]
  have rhs_filt : (∑ x ∈ univ.filter (fun x : Idx d => y.1.val < x.1.val),
        Lmat q d x y • (X i ^ x.1.val * psumPart (Fin d) ℚ x.2)) =
      ∑ x ∈ univ.filter (fun x : Idx d => y.1.val < x.1.val ∧ (x.1.val - y.1.val) ::ₘ x.2.parts = y.2.parts),
        Lmat q d x y • (X i ^ x.1.val * psumPart (Fin d) ℚ x.2) := by
    symm
    refine sum_subset (fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩) fun x hx hnx => ?_
    have hlt : y.1.val < x.1.val := (mem_filter.mp hx).2
    have hnp : (x.1.val - y.1.val) ::ₘ x.2.parts ≠ y.2.parts := fun hp =>
      hnx (mem_filter.mpr ⟨mem_univ x, hlt, hp⟩)
    have hne1 : x.1 ≠ y.1 := fun h => (ne_of_gt hlt) (congrArg Fin.val h)
    simp only [Lmat, Matrix.of_apply]
    rw [if_neg hne1, if_neg (not_lt_of_gt hlt), if_neg hnp, zero_smul]
  rw [lhs_filt, rhs_filt]
  let mkX : ∀ k, k ∈ (Icc 1 d).filter (fun k => k ∈ y.2.parts) → Idx d := fun k hk =>
    let hk_mem : k ∈ y.2.parts := (mem_filter.mp hk).2
    have hkle : k ≤ d - y.1.val := Nat.Partition.le_of_mem_parts hk_mem
    have hy_lt : y.1.val < d + 1 := y.1.isLt
    ⟨⟨y.1.val + k, by omega⟩,
      ⟨y.2.parts.erase k,
        fun {_} hr => y.2.parts_pos (Multiset.mem_of_mem_erase hr),
        by
          dsimp only
          have h1 : k + (y.2.parts.erase k).sum = d - y.1.val := by
            rw [← Multiset.sum_cons, Multiset.cons_erase hk_mem, y.2.parts_sum]
          omega⟩⟩
  refine sum_bij mkX ?_ ?_ ?_ ?_
  · intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp (mem_filter.mp hk).1).1
    have hk_mem : k ∈ y.2.parts := (mem_filter.mp hk).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · dsimp [mkX]; omega
    · dsimp [mkX]; rw [Nat.add_sub_cancel_left, Multiset.cons_erase hk_mem]
  · intro k₁ hk₁ k₂ hk₂ heq
    have hv := congrArg (fun z : Idx d => z.1.val) heq
    dsimp [mkX] at hv; omega
  · intro x hx
    obtain ⟨_, hlt, hparts⟩ := mem_filter.mp hx
    let k := x.1.val - y.1.val
    have hk_in : k ∈ (Icc 1 d).filter (fun k => k ∈ y.2.parts) := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by have := x.1.isLt; omega⟩, ?_⟩
      rw [← hparts]; exact Multiset.mem_cons_self _ _
    refine ⟨k, hk_in, idx_ext ?_ ?_⟩
    · dsimp [mkX, k]; omega
    · dsimp [mkX, k]; rw [← hparts, Multiset.erase_cons_head]
  · intro k hk
    obtain ⟨hk_icc, hk_mem⟩ := mem_filter.mp hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk_icc).1
    have hlt : y.1.val < (mkX k hk).1.val := by dsimp [mkX]; omega
    have hne1 : (mkX k hk).1 ≠ y.1 := fun h => (ne_of_gt hlt) (congrArg Fin.val h)
    have hp_eq : ((mkX k hk).1.val - y.1.val) ::ₘ (mkX k hk).2.parts = y.2.parts := by
      dsimp [mkX]; rw [Nat.add_sub_cancel_left, Multiset.cons_erase hk_mem]
    have hL : Lmat q d (mkX k hk) y = q * (k : ℚ) * (y.2.parts.count k : ℚ) := by
      simp only [Lmat, Matrix.of_apply]
      rw [if_neg hne1, if_neg (not_lt_of_gt hlt), if_pos hp_eq]
      dsimp [mkX]; rw [Nat.add_sub_cancel_left]
    have hp_prod : psumPart (Fin d) ℚ (mkX k hk).2 =
        psum (Fin d) ℚ k ^ (y.2.parts.count k - 1) *
          ∏ r ∈ (Icc 1 d).erase k, psum (Fin d) ℚ r ^ y.2.parts.count r := by
      rw [psumPart_eq_prod_Icc (Nat.sub_le d _) (mkX k hk).2,
        ← mul_prod_erase (Icc 1 d) _ hk_icc]
      dsimp [mkX]
      rw [Multiset.count_erase_self]
      congr 1
      refine prod_congr rfl fun r hr => ?_
      rw [Multiset.count_erase_of_ne (mem_erase.mp hr).1]
    rw [hL, hp_prod]

private lemma sum_lt_Lmat (q : ℚ) {d : ℕ} (i : Fin d) (y : Idx d) :
    (∑ a ∈ range y.1.val, X i ^ a * (psum (Fin d) ℚ (y.1.val - a) * psumPart (Fin d) ℚ y.2)) =
      ∑ x ∈ univ.filter (fun x : Idx d => x.1.val < y.1.val),
        Lmat q d x y • (X i ^ x.1.val * psumPart (Fin d) ℚ x.2) := by
  have rhs_filt : (∑ x ∈ univ.filter (fun x : Idx d => x.1.val < y.1.val),
        Lmat q d x y • (X i ^ x.1.val * psumPart (Fin d) ℚ x.2)) =
      ∑ x ∈ univ.filter (fun x : Idx d => x.1.val < y.1.val ∧ x.2.parts = (y.1.val - x.1.val) ::ₘ y.2.parts),
        Lmat q d x y • (X i ^ x.1.val * psumPart (Fin d) ℚ x.2) := by
    symm
    refine sum_subset (fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩) fun x hx hnx => ?_
    have hlt : x.1.val < y.1.val := (mem_filter.mp hx).2
    have hnp : x.2.parts ≠ (y.1.val - x.1.val) ::ₘ y.2.parts := fun hp =>
      hnx (mem_filter.mpr ⟨mem_univ x, hlt, hp⟩)
    have hne1 : x.1 ≠ y.1 := fun h => (ne_of_lt hlt) (congrArg Fin.val h)
    simp only [Lmat, Matrix.of_apply]
    rw [if_neg hne1, if_pos hlt, if_neg hnp, zero_smul]
  rw [rhs_filt]
  let mkX : ∀ a, a ∈ range y.1.val → Idx d := fun a ha =>
    have hlt : a < y.1.val := mem_range.mp ha
    have hy_lt : y.1.val < d + 1 := y.1.isLt
    ⟨⟨a, lt_trans hlt hy_lt⟩,
      ⟨(y.1.val - a) ::ₘ y.2.parts,
        fun {_} hr => by
          rcases Multiset.mem_cons.mp hr with rfl | hr'
          · omega
          · exact y.2.parts_pos hr',
        by
          dsimp only
          rw [Multiset.sum_cons, y.2.parts_sum]
          omega⟩⟩
  refine sum_bij mkX ?_ ?_ ?_ ?_
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _, mem_range.mp ha, rfl⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    exact congrArg (fun z : Idx d => z.1.val) heq
  · intro x hx
    obtain ⟨_, hlt, hp⟩ := mem_filter.mp hx
    exact ⟨x.1.val, mem_range.mpr hlt, idx_ext rfl hp.symm⟩
  · intro a ha
    have hlt : (mkX a ha).1.val < y.1.val := mem_range.mp ha
    have hne1 : (mkX a ha).1 ≠ y.1 := fun h => (ne_of_lt hlt) (congrArg Fin.val h)
    have hL : Lmat q d (mkX a ha) y = 1 := by
      simp only [Lmat, Matrix.of_apply]
      rw [if_neg hne1, if_pos hlt, if_pos rfl]
    have hp_prod : psumPart (Fin d) ℚ (mkX a ha).2 =
        psum (Fin d) ℚ (y.1.val - a) * psumPart (Fin d) ℚ y.2 := by
      simp [psumPart, mkX]
    rw [hL, one_smul, hp_prod]

private lemma sum_idx_trichotomy {M : Type*} [AddCommMonoid M] {d : ℕ} (b : ℕ) (f : Idx d → M) :
    (∑ x : Idx d, f x) =
      (∑ x ∈ univ.filter (fun x : Idx d => x.1.val < b), f x) +
      (∑ x ∈ univ.filter (fun x : Idx d => x.1.val = b), f x) +
      (∑ x ∈ univ.filter (fun x : Idx d => b < x.1.val), f x) := by
  rw [← sum_filter_add_sum_filter_not univ (fun x : Idx d => x.1.val < b), add_assoc]
  congr 1
  rw [← sum_filter_add_sum_filter_not (univ.filter (fun x : Idx d => ¬ x.1.val < b))
    (fun x : Idx d => x.1.val = b), filter_filter, filter_filter]
  congr 2 <;> (ext x; simp only [mem_filter, mem_univ, true_and]; omega)

private lemma add_group_rearrange {M : Type*} [AddCommGroup M] (A C D E F : M)
    (h : D - E = F) : (D + C) + (A - E) = A + F + C := by
  rw [← h]; abel

private lemma Dtilde_basis (q : ℚ) {d : ℕ} (i : Fin d) (y : Idx d) :
    Dtilde q i (X i ^ y.1.val * psumPart (Fin d) ℚ y.2) =
      ∑ x : Idx d, Lmat q d x y • (X i ^ x.1.val * psumPart (Fin d) ℚ x.2) := by
  change q • (X i * pderiv i (X i ^ y.1.val * psumPart (Fin d) ℚ y.2)) +
      ∑ j ∈ univ.erase i, divDiffL i j (X i ^ y.1.val * psumPart (Fin d) ℚ y.2) = _
  have hp1 : q • (X i * pderiv i (X i ^ y.1.val * psumPart (Fin d) ℚ y.2)) =
      (q * (y.1.val : ℚ)) • (X i ^ y.1.val * psumPart (Fin d) ℚ y.2) +
        q • (X i ^ y.1.val * (X i * pderiv i (psumPart (Fin d) ℚ y.2))) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    have hx : X i * (psumPart (Fin d) ℚ y.2 * pderiv i ((X i : MvPolynomial (Fin d) ℚ) ^ y.1.val)) =
        (y.1.val : ℚ) • (X i ^ y.1.val * psumPart (Fin d) ℚ y.2) := by
      calc X i * (psumPart (Fin d) ℚ y.2 * pderiv i ((X i : MvPolynomial (Fin d) ℚ) ^ y.1.val))
          = (X i * pderiv i ((X i : MvPolynomial (Fin d) ℚ) ^ y.1.val)) * psumPart (Fin d) ℚ y.2 := by ring
        _ = ((y.1.val : ℚ) • X i ^ y.1.val) * psumPart (Fin d) ℚ y.2 := by rw [X_mul_pderiv_X_pow]
        _ = (y.1.val : ℚ) • (X i ^ y.1.val * psumPart (Fin d) ℚ y.2) := smul_mul_assoc _ _ _
    have hy_assoc : X i * (X i ^ y.1.val * pderiv i (psumPart (Fin d) ℚ y.2)) =
        X i ^ y.1.val * (X i * pderiv i (psumPart (Fin d) ℚ y.2)) := by ring
    rw [hx, hy_assoc, smul_add, smul_smul, add_comm]
  have hp2 : (∑ j ∈ univ.erase i, divDiffL i j (X i ^ y.1.val * psumPart (Fin d) ℚ y.2)) =
      (∑ a ∈ range y.1.val, X i ^ a * (psum (Fin d) ℚ (y.1.val - a) * psumPart (Fin d) ℚ y.2)) -
        (y.1.val : ℚ) • (X i ^ y.1.val * psumPart (Fin d) ℚ y.2) := by
    have hj_eq : ∀ j ∈ univ.erase i,
        divDiffL i j (X i ^ y.1.val * psumPart (Fin d) ℚ y.2) =
          (∑ a ∈ range y.1.val, X i ^ a * X j ^ (y.1.val - a)) * psumPart (Fin d) ℚ y.2 :=
      fun j hj => divDiffL_X_pow_mul_symm (Ne.symm (mem_erase.mp hj).1) y.1.val (psumPart_isSymmetric' y.2)
    rw [sum_congr rfl hj_eq, ← sum_mul, sum_comm]
    have ha_eq : ∀ a ∈ range y.1.val,
        (∑ j ∈ univ.erase i, (X i : MvPolynomial (Fin d) ℚ) ^ a * X j ^ (y.1.val - a)) =
          X i ^ a * psum (Fin d) ℚ (y.1.val - a) - X i ^ y.1.val := by
      intro a ha
      have hlt : a < y.1.val := mem_range.mp ha
      rw [← mul_sum]
      have her : (∑ j ∈ univ.erase i, (X j : MvPolynomial (Fin d) ℚ) ^ (y.1.val - a)) =
          psum (Fin d) ℚ (y.1.val - a) - X i ^ (y.1.val - a) := by
        rw [psum, ← add_sum_erase univ (fun j : Fin d => (X j : MvPolynomial (Fin d) ℚ) ^ (y.1.val - a)) (mem_univ i)]
        abel
      have hpow : (X i : MvPolynomial (Fin d) ℚ) ^ a * X i ^ (y.1.val - a) = X i ^ y.1.val := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      rw [her, mul_sub, hpow]
    rw [sum_congr rfl ha_eq, sum_mul]
    simp only [sub_mul, mul_assoc, sum_sub_distrib, sum_const, card_range,
      ← Nat.cast_smul_eq_nsmul ℚ]
  have heq_diag : ∑ x ∈ univ.filter (fun x : Idx d => x.1.val = y.1.val),
      Lmat q d x y • (X i ^ x.1.val * psumPart (Fin d) ℚ x.2) =
      ((q - 1) * (y.1.val : ℚ)) • (X i ^ y.1.val * psumPart (Fin d) ℚ y.2) := by
    rw [sum_eq_single y]
    · simp [Lmat]
    · intro x hx hne
      have hx1 : x.1 = y.1 := Fin.ext (mem_filter.mp hx).2
      have hnp : x.2.parts ≠ y.2.parts := fun hp => hne (idx_ext (mem_filter.mp hx).2 hp)
      simp only [Lmat, Matrix.of_apply]; rw [if_pos hx1, if_neg hnp, zero_smul]
    · intro hny; exact (hny (mem_filter.mpr ⟨mem_univ y, rfl⟩)).elim
  rw [hp1, hp2, q_X_mul_pderiv_psumPart, sum_lt_Lmat,
    sum_idx_trichotomy y.1.val (fun x => Lmat q d x y • (X i ^ x.1.val * psumPart (Fin d) ℚ x.2)),
    heq_diag]
  refine add_group_rearrange _ _ _ _ _ ?_
  rw [← sub_smul]; congr 1; ring

private noncomputable def Phi {d : ℕ} (i : Fin d) (v : Idx d → ℚ) : MvPolynomial (Fin d) ℚ :=
  ∑ x : Idx d, v x • (X i ^ x.1.val * psumPart (Fin d) ℚ x.2)

private lemma Dtilde_Phi (q : ℚ) {d : ℕ} (i : Fin d) (v : Idx d → ℚ) :
    Dtilde q i (Phi i v) = Phi i (Matrix.mulVec (Lmat q d) v) := by
  dsimp only [Phi]
  rw [map_sum]
  simp_rw [LinearMap.map_smul, Dtilde_basis, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec, dotProduct, sum_smul]
  refine sum_congr rfl fun y _ => ?_
  rw [smul_smul, mul_comm]

private lemma Dtilde_iter_psumPart (q : ℚ) {d : ℕ} (i : Fin d) (ρ : Nat.Partition d) (m : ℕ) :
    ((Dtilde q i)^[m]) (psumPart (Fin d) ℚ ρ) =
      Phi i (fun x => (Lmat q d ^ m) x (idxZero ρ)) := by
  induction m with
  | zero =>
    dsimp only [Function.iterate_zero, id_eq, Phi]
    rw [sum_eq_single (idxZero ρ)]
    · simp [idxZero]
    · intro x _ hne
      simp [pow_zero, hne]
    · intro hno; exact (hno (mem_univ _)).elim
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Dtilde_Phi]
    congr 1; ext x
    rw [pow_succ', Matrix.mul_apply]
    rfl

private lemma sum_Phi_eq (q : ℚ) {d : ℕ} (v : Idx d → ℚ) :
    (∑ i : Fin d, Phi i v) =
      ∑ τ : Nat.Partition d,
        ((d : ℚ) * v (idxZero τ) + (Matrix.mulVec (Lmat q d) v) (idxZero τ)) •
          psumPart (Fin d) ℚ τ := by
  dsimp only [Phi]
  rw [sum_comm]
  have hsum_i : ∀ x : Idx d,
      (∑ i : Fin d, v x • ((X i : MvPolynomial (Fin d) ℚ) ^ x.1.val * psumPart (Fin d) ℚ x.2)) =
        v x • ((∑ i : Fin d, (X i : MvPolynomial (Fin d) ℚ) ^ x.1.val) * psumPart (Fin d) ℚ x.2) :=
    fun x => by rw [← smul_sum, ← sum_mul]
  rw [sum_congr rfl (fun x _ => hsum_i x), ← sum_filter_add_sum_filter_not univ (fun x : Idx d => x.1.val = 0)]
  have hzero_part : (∑ x ∈ univ.filter (fun x : Idx d => x.1.val = 0),
        v x • ((∑ i : Fin d, (X i : MvPolynomial (Fin d) ℚ) ^ x.1.val) * psumPart (Fin d) ℚ x.2)) =
      ∑ τ : Nat.Partition d, ((d : ℚ) * v (idxZero τ)) • psumPart (Fin d) ℚ τ := by
    refine sum_bij (fun x hx => ⟨x.2.parts, x.2.parts_pos, by have := (mem_filter.mp hx).2; have hs := x.2.parts_sum; omega⟩)
      (fun _ _ => mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq => idx_ext ((mem_filter.mp hx₁).2.trans (mem_filter.mp hx₂).2.symm)
        (congrArg Nat.Partition.parts heq))
      (fun τ _ => ⟨idxZero τ, mem_filter.mpr ⟨mem_univ _, rfl⟩, Nat.Partition.ext rfl⟩)
      (fun x hx => ?_)
    have hx0 : x.1.val = 0 := (mem_filter.mp hx).2
    let τx : Nat.Partition d := ⟨x.2.parts, x.2.parts_pos, by have hs := x.2.parts_sum; omega⟩
    have hvx : v x = v (idxZero τx) := congrArg v (idx_ext hx0 rfl)
    have hp_eq : psumPart (Fin d) ℚ x.2 = psumPart (Fin d) ℚ τx := rfl
    have hsum1 : (∑ i : Fin d, (X i : MvPolynomial (Fin d) ℚ) ^ x.1.val) =
        (d : MvPolynomial (Fin d) ℚ) := by
      rw [hx0]; simp
    change v x • ((∑ i : Fin d, (X i : MvPolynomial (Fin d) ℚ) ^ x.1.val) * psumPart (Fin d) ℚ x.2) =
      ((d : ℚ) * v (idxZero τx)) • psumPart (Fin d) ℚ τx
    rw [hsum1, hp_eq, hvx, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    have hcast : ((d : ℕ) : MvPolynomial (Fin d) ℚ) = C (d : ℚ) := by simp
    rw [hcast, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
  have hpos_part : (∑ x ∈ univ.filter (fun x : Idx d => ¬ x.1.val = 0),
        v x • ((∑ i : Fin d, (X i : MvPolynomial (Fin d) ℚ) ^ x.1.val) * psumPart (Fin d) ℚ x.2)) =
      ∑ τ : Nat.Partition d, ((Matrix.mulVec (Lmat q d) v) (idxZero τ)) • psumPart (Fin d) ℚ τ := by
    have hrhs : ∀ τ : Nat.Partition d,
        (Matrix.mulVec (Lmat q d) v) (idxZero τ) =
          ∑ x ∈ univ.filter (fun x : Idx d => ¬ x.1.val = 0),
            if τ.parts = x.1.val ::ₘ x.2.parts then v x else 0 := by
      intro τ
      change (∑ x : Idx d, Lmat q d (idxZero τ) x * v x) = _
      rw [← sum_filter_add_sum_filter_not univ (fun x : Idx d => x.1.val = 0)]
      have hz0 : (∑ x ∈ univ.filter (fun x : Idx d => x.1.val = 0), Lmat q d (idxZero τ) x * v x) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have hx1 : (idxZero τ).1 = x.1 := Fin.ext (mem_filter.mp hx).2.symm
        have hx0_q : (x.1.val : ℚ) = 0 := by exact_mod_cast (mem_filter.mp hx).2
        simp only [Lmat, Matrix.of_apply]
        rw [if_pos hx1, hx0_q]
        split_ifs <;> simp
      rw [hz0, zero_add]
      refine sum_congr rfl fun x hx => ?_
      have hxpos : 0 < x.1.val := Nat.pos_of_ne_zero (mem_filter.mp hx).2
      have hlt : (idxZero τ).1.val < x.1.val := hxpos
      have hne1 : (idxZero τ).1 ≠ x.1 := fun h => (ne_of_lt hlt) (congrArg Fin.val h)
      simp only [Lmat, Matrix.of_apply]
      rw [if_neg hne1, if_pos hlt]
      change (if τ.parts = x.1.val ::ₘ x.2.parts then (1 : ℚ) else 0) * v x = _
      split_ifs <;> simp
    simp_rw [hrhs, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    have hxpos : 0 < x.1.val := Nat.pos_of_ne_zero (mem_filter.mp hx).2
    have hx_le : x.1.val ≤ d := Nat.lt_succ_iff.mp x.1.isLt
    let τx : Nat.Partition d :=
      ⟨x.1.val ::ₘ x.2.parts,
        fun {_} hr => by
          rcases Multiset.mem_cons.mp hr with rfl | hr'
          · exact hxpos
          · exact x.2.parts_pos hr',
        by rw [Multiset.sum_cons, x.2.parts_sum]; omega⟩
    rw [sum_eq_single τx]
    · rw [if_pos rfl]
      have hp : psumPart (Fin d) ℚ τx =
          (∑ i : Fin d, (X i : MvPolynomial (Fin d) ℚ) ^ x.1.val) * psumPart (Fin d) ℚ x.2 := by
        simp [psumPart, psum, τx]
      rw [hp]
    · intro τ _ hne
      have hnp : τ.parts ≠ x.1.val ::ₘ x.2.parts := fun hp => hne (Nat.Partition.ext hp)
      rw [if_neg hnp, zero_smul]
    · intro hno; exact (hno (mem_univ _)).elim
  rw [hzero_part, hpos_part, ← sum_add_distrib]
  refine sum_congr rfl fun τ _ => (add_smul _ _ _).symm

private lemma sum_Dtilde_pow_psumPart (q : ℚ) (d m : ℕ) (ρ : Nat.Partition d) :
    (∑ i : Fin d, ((Dtilde q i)^[m]) (psumPart (Fin d) ℚ ρ)) =
      ∑ τ : Nat.Partition d, Dsum_NS q d m τ ρ • psumPart (Fin d) ℚ τ := by
  simp_rw [Dtilde_iter_psumPart]
  rw [sum_Phi_eq q]
  refine sum_congr rfl fun τ _ => ?_
  congr 1
  simp only [Dsum_NS, Matrix.of_apply]
  congr 1
  rw [pow_succ', Matrix.mul_apply]
  exact rfl

end Part2



section Part3Sep

private def lamVec {d : ℕ} (κ : Nat.Partition d) (r : Fin d) : ℕ :=
  ((κ.parts.sort (· ≥ ·))[r.val]?).getD 0

private lemma list_getD_zero_antitone : ∀ (L : List ℕ), L.Pairwise (· ≥ ·) →
    ∀ {i j : ℕ}, i ≤ j → (L[j]?).getD 0 ≤ (L[i]?).getD 0
  | [], _, _, _, _ => le_rfl
  | a :: L, hp, 0, 0, _ => le_rfl
  | a :: L, hp, 0, j + 1, _ => by
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
    cases h : L[j]? with
    | none => exact Nat.zero_le a
    | some x => exact (List.pairwise_cons.mp hp).1 x (List.mem_of_getElem? h)
  | _ :: L, hp, i + 1, j + 1, hij => by
    simp only [List.getElem?_cons_succ]
    exact list_getD_zero_antitone L (List.pairwise_cons.mp hp).2 (Nat.le_of_succ_le_succ hij)

private lemma lamVec_antitone {d : ℕ} (κ : Nat.Partition d) : Antitone (lamVec κ) :=
  fun _ _ hrs => list_getD_zero_antitone _ (Multiset.pairwise_sort _ (· ≥ ·)) hrs

private def M_lam (q : ℚ) {d : ℕ} (κ : Nat.Partition d) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of fun r s =>
    if r = s then q * (lamVec κ r : ℚ) - (r.val : ℚ)
    else if s.val < r.val then 1 else 0

private def eig (q : ℚ) {d : ℕ} (κ : Nat.Partition d) (m : ℕ) : ℚ :=
  ∑ r : Fin d, ((M_lam q κ ^ m).mulVec (fun _ => 1)) r

private def a_diag (q : ℚ) {d : ℕ} (κ : Nat.Partition d) (r : Fin d) : ℚ :=
  q * (lamVec κ r : ℚ) + (d + 1 : ℚ) - (r.val : ℚ)

private lemma a_diag_gt_one {q : ℚ} (hq : 0 < q) {d : ℕ} (κ : Nat.Partition d) (r : Fin d) :
    1 < a_diag q κ r := by
  dsimp only [a_diag]
  have h1 : (0 : ℚ) ≤ q * (lamVec κ r : ℚ) := mul_nonneg hq.le (Nat.cast_nonneg _)
  have h2 : (r.val : ℚ) + 1 ≤ (d : ℚ) := by exact_mod_cast r.isLt
  linarith

private lemma a_diag_strictAnti {q : ℚ} (hq : 0 < q) {d : ℕ} (κ : Nat.Partition d) :
    StrictAnti (a_diag q κ) := by
  intro r s hrs
  dsimp only [a_diag]
  have hle : (lamVec κ s : ℚ) ≤ (lamVec κ r : ℚ) := by
    exact_mod_cast lamVec_antitone κ (le_of_lt hrs)
  have hqle : q * (lamVec κ s : ℚ) ≤ q * (lamVec κ r : ℚ) :=
    mul_le_mul_of_nonneg_left hle hq.le
  have hrlt : (r.val : ℚ) < (s.val : ℚ) := by exact_mod_cast hrs
  linarith

private def M_shift (q : ℚ) {d : ℕ} (κ : Nat.Partition d) : Matrix (Fin d) (Fin d) ℚ :=
  M_lam q κ + (d + 1 : ℚ) • (1 : Matrix (Fin d) (Fin d) ℚ)

private lemma M_shift_apply (q : ℚ) {d : ℕ} (κ : Nat.Partition d) (r s : Fin d) :
    M_shift q κ r s = if r = s then a_diag q κ r else if s.val < r.val then 1 else 0 := by
  simp only [M_shift, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, M_lam,
    Matrix.of_apply, smul_eq_mul]
  by_cases h : r = s
  · subst h; simp [a_diag]; ring
  · simp [h]

private lemma eig_shift_eq {q : ℚ} {d : ℕ} {lam μ : Nat.Partition d}
    (heig : ∀ m : ℕ, eig q lam m = eig q μ m) (m : ℕ) :
    (∑ r : Fin d, ((M_shift q lam ^ m).mulVec (fun _ => 1)) r) =
      ∑ r : Fin d, ((M_shift q μ ^ m).mulVec (fun _ => 1)) r := by
  have expand : ∀ κ : Nat.Partition d,
      (∑ r : Fin d, ((M_shift q κ ^ m).mulVec (fun _ => 1)) r) =
        ∑ k ∈ range (m + 1), (m.choose k : ℚ) * (d + 1 : ℚ) ^ (m - k) * eig q κ k := by
    intro κ
    have hcomm : Commute (M_lam q κ) ((d + 1 : ℚ) • (1 : Matrix (Fin d) (Fin d) ℚ)) :=
      (Commute.one_right _).smul_right _
    have hpow : M_shift q κ ^ m =
        ∑ k ∈ range (m + 1), ((m.choose k : ℚ) * (d + 1 : ℚ) ^ (m - k)) • (M_lam q κ ^ k) := by
      dsimp only [M_shift]
      rw [hcomm.add_pow]
      refine sum_congr rfl fun k _ => ?_
      have hcast_mat : ∀ n : ℕ, ((n : ℕ) : Matrix (Fin d) (Fin d) ℚ) =
          (n : ℚ) • (1 : Matrix (Fin d) (Fin d) ℚ) := fun n => by
        induction n with
        | zero => simp
        | succ n ihn => push_cast; rw [ihn, add_smul, one_smul]
      rw [smul_pow, one_pow, mul_smul_comm, mul_one, hcast_mat (m.choose k),
        mul_smul_comm, mul_one, smul_smul, mul_comm]
    rw [hpow]
    have hmv : ∀ r : Fin d,
        ((∑ k ∈ range (m + 1), ((m.choose k : ℚ) * (d + 1 : ℚ) ^ (m - k)) • (M_lam q κ ^ k)).mulVec
          (fun _ => 1)) r =
        ∑ k ∈ range (m + 1), (m.choose k : ℚ) * (d + 1 : ℚ) ^ (m - k) *
          ((M_lam q κ ^ k).mulVec (fun _ => 1)) r := by
      intro r
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        mul_one, mul_sum, mul_assoc]
      rw [sum_comm]
    simp_rw [hmv]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum]; rfl
  rw [expand lam, expand μ]
  refine sum_congr rfl fun k _ => by rw [heig k]

private noncomputable def Q_poly (q : ℚ) {d : ℕ} (κ : Nat.Partition d) : Polynomial ℚ :=
  ∏ r : Fin d, (1 - Polynomial.C (a_diag q κ r) * Polynomial.X)

private noncomputable def P_poly (q : ℚ) {d : ℕ} (κ : Nat.Partition d) : Polynomial ℚ :=
  ∏ r : Fin d, (1 - Polynomial.C (a_diag q κ r - 1) * Polynomial.X)

private noncomputable def Y_poly (q : ℚ) {d : ℕ} (κ : Nat.Partition d) (r : Fin d) : Polynomial ℚ :=
  (∏ s ∈ univ.filter (· < r), (1 - Polynomial.C (a_diag q κ s - 1) * Polynomial.X)) *
    (∏ s ∈ univ.filter (r < ·), (1 - Polynomial.C (a_diag q κ s) * Polynomial.X))

private lemma Y_poly_telescope (q : ℚ) {d : ℕ} (κ : Nat.Partition d) :
    ∀ k : ℕ, k ≤ d →
      Q_poly q κ + Polynomial.X * (∑ s ∈ univ.filter (fun s : Fin d => s.val < k), Y_poly q κ s) =
        (∏ s ∈ univ.filter (fun s : Fin d => s.val < k),
          (1 - Polynomial.C (a_diag q κ s - 1) * Polynomial.X)) *
        (∏ s ∈ univ.filter (fun s : Fin d => k ≤ s.val),
          (1 - Polynomial.C (a_diag q κ s) * Polynomial.X))
  | 0, _ => by
    have hf1 : univ.filter (fun s : Fin d => s.val < 0) = ∅ := by ext s; simp
    have hf2 : univ.filter (fun s : Fin d => 0 ≤ s.val) = univ := by ext s; simp
    rw [hf1, hf2, sum_empty, mul_zero, add_zero, prod_empty, one_mul]; rfl
  | k + 1, hk => by
    let rk : Fin d := ⟨k, hk⟩
    have ih := Y_poly_telescope q κ k (Nat.le_of_succ_le hk)
    have hlt_ins : univ.filter (fun s : Fin d => s.val < k + 1) =
        insert rk (univ.filter (fun s : Fin d => s.val < k)) := by
      ext s; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, rk]; omega
    have hge_ins : univ.filter (fun s : Fin d => k ≤ s.val) =
        insert rk (univ.filter (fun s : Fin d => k + 1 ≤ s.val)) := by
      ext s; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, rk]; omega
    have hrk_nlt : rk ∉ univ.filter (fun s : Fin d => s.val < k) := by simp [rk]
    have hrk_nge : rk ∉ univ.filter (fun s : Fin d => k + 1 ≤ s.val) := by simp [rk]
    have hY_rk : Y_poly q κ rk =
        (∏ s ∈ univ.filter (fun s : Fin d => s.val < k),
          (1 - Polynomial.C (a_diag q κ s - 1) * Polynomial.X)) *
        (∏ s ∈ univ.filter (fun s : Fin d => k + 1 ≤ s.val),
          (1 - Polynomial.C (a_diag q κ s) * Polynomial.X)) := by
      dsimp only [Y_poly]
      have hf1 : univ.filter (· < rk) = univ.filter (fun s : Fin d => s.val < k) := by
        ext s; simp [Fin.lt_def, rk]
      have hf2 : univ.filter (rk < ·) = univ.filter (fun s : Fin d => k + 1 ≤ s.val) := by
        ext s; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, rk]; omega
      rw [hf1, hf2]
    rw [hlt_ins, sum_insert hrk_nlt, add_comm (Y_poly q κ rk), mul_add, ← add_assoc, ih,
      hge_ins, prod_insert hrk_nge, prod_insert hrk_nlt, hY_rk, map_sub, map_one]
    ring

private lemma Y_poly_row_eq (q : ℚ) {d : ℕ} (κ : Nat.Partition d) (r : Fin d) :
    (1 - Polynomial.C (a_diag q κ r) * Polynomial.X) * Y_poly q κ r -
      Polynomial.X * (∑ s ∈ univ.filter (· < r), Y_poly q κ s) = Q_poly q κ := by
  have htel := Y_poly_telescope q κ r.val (le_of_lt r.isLt)
  have hf_lt : univ.filter (fun s : Fin d => s.val < r.val) = univ.filter (· < r) := rfl
  have hf_ge : univ.filter (fun s : Fin d => r.val ≤ s.val) = insert r (univ.filter (r < ·)) := by
    ext s; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, Fin.lt_def]; omega
  have hr_nmem : r ∉ univ.filter (r < ·) := by simp
  rw [hf_lt, hf_ge, prod_insert hr_nmem] at htel
  have hprod : (∏ s ∈ univ.filter (· < r), (1 - Polynomial.C (a_diag q κ s - 1) * Polynomial.X)) *
      ((1 - Polynomial.C (a_diag q κ r) * Polynomial.X) *
        ∏ x ∈ univ.filter (r < ·), (1 - Polynomial.C (a_diag q κ x) * Polynomial.X)) =
      (1 - Polynomial.C (a_diag q κ r) * Polynomial.X) * Y_poly q κ r := by
    dsimp only [Y_poly]; ring
  rw [hprod] at htel
  linear_combination -htel

private lemma Y_poly_sum_eq (q : ℚ) {d : ℕ} (κ : Nat.Partition d) :
    Q_poly q κ + Polynomial.X * (∑ r : Fin d, Y_poly q κ r) = P_poly q κ := by
  have htel := Y_poly_telescope q κ d le_rfl
  have hf1 : univ.filter (fun s : Fin d => s.val < d) = univ := by ext s; simp
  have hf2 : univ.filter (fun s : Fin d => d ≤ s.val) = ∅ := by
    ext s; simp [not_le_of_gt s.isLt]
  rw [hf1, hf2, prod_empty, mul_one] at htel
  exact htel

private lemma X_pow_dvd_of_mul_one_sub (a : ℚ) :
    ∀ (n : ℕ) {P : Polynomial ℚ},
      Polynomial.X ^ n ∣ (1 - Polynomial.C a * Polynomial.X) * P → Polynomial.X ^ n ∣ P
  | 0, _, _ => by simp
  | n + 1, P, hdvd => by
    have hdvd_n : Polynomial.X ^ n ∣ P :=
      X_pow_dvd_of_mul_one_sub a n (dvd_trans ⟨Polynomial.X, pow_succ _ _⟩ hdvd)
    obtain ⟨R, rfl⟩ := hdvd_n
    have hmul : (1 - Polynomial.C a * Polynomial.X) * (Polynomial.X ^ n * R) =
        Polynomial.X ^ n * ((1 - Polynomial.C a * Polynomial.X) * R) := by ring
    rw [hmul, pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero n Polynomial.X_ne_zero)] at hdvd
    have hR : Polynomial.X ∣ R := by
      have hsub : R = (1 - Polynomial.C a * Polynomial.X) * R +
          Polynomial.X * (Polynomial.C a * R) := by ring
      rw [hsub]
      exact dvd_add hdvd (dvd_mul_right _ _)
    rw [pow_succ]
    exact mul_dvd_mul_left _ hR

private lemma poly_PQ_eq {q : ℚ} {d : ℕ} {lam μ : Nat.Partition d}
    (heig : ∀ m : ℕ, eig q lam m = eig q μ m) :
    P_poly q lam * Q_poly q μ = P_poly q μ * Q_poly q lam := by
  let N := 2 * d + 1
  let U (κ : Nat.Partition d) (r : Fin d) : Polynomial ℚ :=
    ∑ m ∈ range N, Polynomial.C (((M_shift q κ ^ m).mulVec (fun _ => 1)) r) * Polynomial.X ^ m
  let Strunc (κ : Nat.Partition d) : Polynomial ℚ := ∑ r : Fin d, U κ r
  have hStrunc : Strunc lam = Strunc μ := by
    dsimp only [Strunc, U]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [← sum_mul, ← sum_mul, ← map_sum Polynomial.C, ← map_sum Polynomial.C, eig_shift_eq heig m]
  have hK_dvd : ∀ κ : Nat.Partition d,
      Polynomial.X ^ N ∣ (Q_poly q κ * (1 + Polynomial.X * Strunc κ) - P_poly q κ) := by
    intro κ
    have hU_row : ∀ r : Fin d,
        (1 - Polynomial.C (a_diag q κ r) * Polynomial.X) * U κ r -
          Polynomial.X * (∑ s ∈ univ.filter (· < r), U κ s) =
        1 - Polynomial.C (((M_shift q κ ^ N).mulVec (fun _ => 1)) r) * Polynomial.X ^ N := by
      intro r
      have hMV : ∀ m : ℕ,
          ((M_shift q κ ^ (m + 1)).mulVec (fun _ => 1)) r =
            a_diag q κ r * ((M_shift q κ ^ m).mulVec (fun _ => 1)) r +
              ∑ s ∈ univ.filter (· < r), ((M_shift q κ ^ m).mulVec (fun _ => 1)) s := by
        intro m
        have hstep : (M_shift q κ ^ (m + 1)).mulVec (fun _ => 1) =
            (M_shift q κ).mulVec ((M_shift q κ ^ m).mulVec (fun _ => 1)) := by
          rw [pow_succ', Matrix.mulVec_mulVec]
        rw [congrFun hstep r, Matrix.mulVec, dotProduct]
        simp_rw [M_shift_apply]
        rw [← add_sum_erase univ _ (mem_univ r), if_pos rfl]
        congr 1
        rw [← sum_filter_add_sum_filter_not (univ.erase r) (fun s : Fin d => s.val < r.val)]
        have hz : (∑ s ∈ (univ.erase r).filter (fun s : Fin d => ¬ s.val < r.val),
            (if r = s then a_diag q κ r else if s.val < r.val then 1 else 0) *
              ((M_shift q κ ^ m).mulVec (fun _ => 1)) s) = 0 := by
          refine sum_eq_zero fun s hs => ?_
          obtain ⟨her, hnlt⟩ := mem_filter.mp hs
          rw [if_neg (Ne.symm (mem_erase.mp her).1), if_neg hnlt, zero_mul]
        rw [hz, add_zero]
        have hf_eq : (univ.erase r).filter (fun s : Fin d => s.val < r.val) = univ.filter (· < r) := by
          ext s; simp only [mem_filter, mem_erase, mem_univ, true_and, and_true, Fin.lt_def]
          exact ⟨fun h => h.2, fun h => ⟨fun hsr => (ne_of_lt h) (congrArg Fin.val hsr), h⟩⟩
        rw [hf_eq]
        refine sum_congr rfl fun s hs => ?_
        have hlt : s < r := (mem_filter.mp hs).2
        rw [if_neg (ne_of_gt hlt), if_pos (Fin.lt_def.mp hlt), one_mul]
      have htel_U : U κ r -
          Polynomial.X * (Polynomial.C (a_diag q κ r) * U κ r +
            ∑ s ∈ univ.filter (· < r), U κ s) =
          1 - Polynomial.C (((M_shift q κ ^ N).mulVec (fun _ => 1)) r) * Polynomial.X ^ N := by
        have hcomb : Polynomial.X * (Polynomial.C (a_diag q κ r) * U κ r +
            ∑ s ∈ univ.filter (· < r), U κ s) =
            ∑ m ∈ range N,
              Polynomial.C (((M_shift q κ ^ (m + 1)).mulVec (fun _ => 1)) r) *
                Polynomial.X ^ (m + 1) := by
          dsimp only [U]
          rw [mul_add, mul_sum, sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun m _ => ?_
          rw [← sum_mul, ← map_sum Polynomial.C, hMV m, map_add, map_mul]; ring
        rw [hcomb]
        dsimp only [U]
        let g (m : ℕ) : Polynomial ℚ :=
          Polynomial.C (((M_shift q κ ^ m).mulVec (fun _ => 1)) r) * Polynomial.X ^ m
        change (∑ m ∈ range N, g m) - (∑ m ∈ range N, g (m + 1)) = 1 - g N
        have h1 := sum_range_succ' g N
        have h2 := sum_range_succ g N
        have hg0 : g 0 = 1 := by simp [g]
        rw [hg0] at h1
        linear_combination h1 - h2
      linear_combination htel_U
    have hΔ : ∀ k : ℕ, ∀ r : Fin d, r.val = k →
        Polynomial.X ^ N ∣ (Q_poly q κ * U κ r - Y_poly q κ r) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro r hrk
        have hrel : (1 - Polynomial.C (a_diag q κ r) * Polynomial.X) *
            (Q_poly q κ * U κ r - Y_poly q κ r) =
            Polynomial.X * (∑ s ∈ univ.filter (· < r), (Q_poly q κ * U κ s - Y_poly q κ s)) -
              Q_poly q κ * Polynomial.C (((M_shift q κ ^ N).mulVec (fun _ => 1)) r) *
                Polynomial.X ^ N := by
          have h1 := congrArg (Q_poly q κ * ·) (hU_row r)
          have h2 := Y_poly_row_eq q κ r
          rw [sum_sub_distrib, ← mul_sum]
          linear_combination h1 - h2
        apply X_pow_dvd_of_mul_one_sub (a_diag q κ r) N
        rw [hrel]
        refine dvd_sub ?_ (dvd_mul_left _ _)
        refine dvd_mul_of_dvd_right (Finset.dvd_sum fun s hs => ?_) _
        have hlt : s.val < k := hrk ▸ (mem_filter.mp hs).2
        exact ih s.val hlt s rfl
    have hsum_dvd : Polynomial.X ^ N ∣
        ∑ r : Fin d, (Q_poly q κ * U κ r - Y_poly q κ r) :=
      Finset.dvd_sum fun r _ => hΔ r.val r rfl
    have hmulX : Polynomial.X ^ N ∣
        Polynomial.X * ∑ r : Fin d, (Q_poly q κ * U κ r - Y_poly q κ r) :=
      dvd_mul_of_dvd_right hsum_dvd _
    have heq_K : Q_poly q κ * (1 + Polynomial.X * Strunc κ) - P_poly q κ =
        Polynomial.X * ∑ r : Fin d, (Q_poly q κ * U κ r - Y_poly q κ r) := by
      rw [sum_sub_distrib, ← mul_sum]
      dsimp only [Strunc]
      linear_combination Y_poly_sum_eq q κ
    rwa [heq_K]
  have hdvd_diff : Polynomial.X ^ N ∣ (P_poly q lam * Q_poly q μ - P_poly q μ * Q_poly q lam) := by
    have h1 := hK_dvd lam
    have h2 := hK_dvd μ
    rw [hStrunc] at h1
    have hid : P_poly q lam * Q_poly q μ - P_poly q μ * Q_poly q lam =
        Q_poly q lam * (Q_poly q μ * (1 + Polynomial.X * Strunc μ) - P_poly q μ) -
          Q_poly q μ * (Q_poly q lam * (1 + Polynomial.X * Strunc μ) - P_poly q lam) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
  have hdeg_lin : ∀ c : ℚ, (1 - Polynomial.C c * Polynomial.X).natDegree ≤ 1 := fun c => by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hdeg_prod : ∀ f : Fin d → ℚ,
      (∏ r : Fin d, (1 - Polynomial.C (f r) * Polynomial.X)).natDegree ≤ d := fun f =>
    (Polynomial.natDegree_prod_le univ _).trans
      ((sum_le_sum fun r _ => hdeg_lin (f r)).trans (by simp))
  have hdeg_diff : (P_poly q lam * Q_poly q μ - P_poly q μ * Q_poly q lam).natDegree ≤ 2 * d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    ·exact (Polynomial.natDegree_mul_le).trans (by
        have h1 := hdeg_prod (fun r => a_diag q lam r - 1)
        have h2 := hdeg_prod (a_diag q μ)
        dsimp only [P_poly, Q_poly]; omega)
    · exact (Polynomial.natDegree_mul_le).trans (by
        have h1 := hdeg_prod (fun r => a_diag q μ r - 1)
        have h2 := hdeg_prod (a_diag q lam)
        dsimp only [P_poly, Q_poly]; omega)
  by_contra hne_p
  have hsub_ne : P_poly q lam * Q_poly q μ - P_poly q μ * Q_poly q lam ≠ 0 :=
    sub_ne_zero.mpr hne_p
  have hle := Polynomial.natDegree_le_of_dvd hdvd_diff hsub_ne
  rw [Polynomial.natDegree_X_pow] at hle
  omega

private lemma eq_of_strictAnti_image_eq {d : ℕ} {f g : Fin d → ℚ}
    (hf : StrictAnti f) (hg : StrictAnti g)
    (him : univ.image f = univ.image g) : f = g := by
  have step : ∀ {u v : Fin d → ℚ}, StrictAnti u → StrictAnti v →
      univ.image v ⊆ univ.image u → ∀ r : Fin d, v r ≤ u r := by
    intro u v hu hv hsub r
    by_contra hge
    have hlt : u r < v r := lt_of_not_ge hge
    have him_sub : (univ.filter (· ≤ r)).image v ⊆ (univ.filter (· < r)).image u := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
      obtain ⟨t, _, htu⟩ := mem_image.mp (hsub (mem_image_of_mem v (mem_univ s)))
      refine mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ t, ?_⟩, htu⟩
      have hut : u r < u t := lt_of_lt_of_le hlt
        (htu ▸ hv.antitone (mem_filter.mp hs).2)
      by_contra hnotlt
      have hrle : r ≤ t := le_of_not_gt hnotlt
      exact not_le_of_gt hut (hu.antitone hrle)
    have hc1 : ((univ.filter (· ≤ r)).image v).card = (univ.filter (· ≤ r)).card :=
      card_image_of_injective _ hv.injective
    have hc2 : ((univ.filter (· < r)).image u).card ≤ (univ.filter (· < r)).card :=
      card_image_le
    have hc_le : (univ.filter (· ≤ r)).card ≤ (univ.filter (· < r)).card :=
      hc1 ▸ (card_le_card him_sub).trans hc2
    have hins : univ.filter (· ≤ r) = insert r (univ.filter (· < r)) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_iff_val_le_val,
        Fin.lt_def, Fin.ext_iff]
      omega
    have hr_nmem : r ∉ univ.filter (· < r) := by simp
    rw [hins, card_insert_of_notMem hr_nmem] at hc_le
    omega
  ext r
  exact le_antisymm (step hg hf him.le r) (step hf hg him.ge r)

private lemma multiset_filter_lamVec {d : ℕ} (κ : Nat.Partition d) :
    ((univ : Finset (Fin d)).val.map (lamVec κ)).filter (· ≠ 0) = κ.parts := by
  have hcard : κ.parts.card ≤ d := by
    calc κ.parts.card = (κ.parts.map fun _ => 1).sum := by simp
      _ ≤ (κ.parts.map id).sum := Multiset.sum_map_le_sum_map _ _ fun x hx => κ.parts_pos hx
      _ = d := by simp [κ.parts_sum]
  have haux : ∀ (L : List ℕ) (n : ℕ), L.length ≤ n → (∀ x ∈ L, x ≠ 0) →
      ((univ : Finset (Fin n)).val.map fun i : Fin n => (L[i.val]?).getD 0).filter (· ≠ 0) =
        (L : Multiset ℕ) := by
    intro L
    induction L with
    | nil => intro n _ _; simp [Multiset.mem_replicate]
    | cons a L ih =>
      intro n h hne
      cases n with
      | zero => simp at h
      | succ n =>
        have huniv : (univ : Finset (Fin (n + 1))).val =
            (0 : Fin (n + 1)) ::ₘ (univ : Finset (Fin n)).val.map Fin.succ := by
          rw [Fin.univ_succ, Finset.cons_val, Finset.map_val]; rfl
        rw [huniv, Multiset.map_cons, Multiset.map_map, Multiset.filter_cons_of_pos]
        · simp only [Fin.val_zero, List.getElem?_cons_zero, Option.getD_some, Function.comp_def,
            Fin.val_succ, List.getElem?_cons_succ]
          rw [ih n (by simpa using h) (fun x hx => hne x (List.mem_cons_of_mem _ hx))]
          rfl
        · simpa using hne a List.mem_cons_self
  change ((univ : Finset (Fin d)).val.map fun r : Fin d =>
      ((κ.parts.sort (· ≥ ·))[r.val]?).getD 0).filter (· ≠ 0) = κ.parts
  rw [haux (κ.parts.sort (· ≥ ·)) d (by simp [hcard])
    (fun x hx => (κ.parts_pos (by simpa using hx)).ne')]
  exact Multiset.sort_eq _ _

private lemma eig_inj {q : ℚ} (hq : 0 < q) {d : ℕ} {lam μ : Nat.Partition d}
    (heig : ∀ m : ℕ, eig q lam m = eig q μ m) : lam = μ := by
  by_contra hne
  have hPQ := poly_PQ_eq heig
  let S_lam := univ.image (a_diag q lam)
  let S_μ := univ.image (a_diag q μ)
  have hS_ne : S_lam ≠ S_μ := by
    intro hSeq
    have ha_eq := eq_of_strictAnti_image_eq (a_diag_strictAnti hq lam)
      (a_diag_strictAnti hq μ) hSeq
    have hlv : lamVec lam = lamVec μ := by
      ext r
      have hr := congrFun ha_eq r
      dsimp only [a_diag] at hr
      have hmul : q * (lamVec lam r : ℚ) = q * (lamVec μ r : ℚ) := by linarith
      exact_mod_cast mul_left_cancel₀ hq.ne' hmul
    apply hne
    apply Nat.Partition.ext
    rw [← multiset_filter_lamVec lam, ← multiset_filter_lamVec μ, hlv]
  let Dset := (S_lam \ S_μ) ∪ (S_μ \ S_lam)
  have hD_ne : Dset.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, union_eq_empty, sdiff_eq_empty_iff_subset,
      sdiff_eq_empty_iff_subset] at hemp
    exact hS_ne (Subset.antisymm hemp.1 hemp.2)
  let M := Dset.max' hD_ne
  have hM_mem : M ∈ Dset := max'_mem Dset hD_ne
  have hgt_iff : ∀ x : ℚ, M < x → (x ∈ S_lam ↔ x ∈ S_μ) := by
    intro x hx
    constructor
    · intro hxl
      by_contra hxm
      have hxD : x ∈ Dset := mem_union_left _ (mem_sdiff.mpr ⟨hxl, hxm⟩)
      exact not_le_of_gt hx (le_max' Dset x hxD)
    · intro hxm
      by_contra hxl
      have hxD : x ∈ Dset := mem_union_right _ (mem_sdiff.mpr ⟨hxm, hxl⟩)
      exact not_le_of_gt hx (le_max' Dset x hxD)
  have refute_asym : ∀ (κ₁ κ₂ : Nat.Partition d),
      M ∈ univ.image (a_diag q κ₁) → M ∉ univ.image (a_diag q κ₂) →
      (∀ x : ℚ, M < x → (x ∈ univ.image (a_diag q κ₁) ↔ x ∈ univ.image (a_diag q κ₂))) →
      P_poly q κ₁ * Q_poly q κ₂ = P_poly q κ₂ * Q_poly q κ₁ → False := by
    intro κ₁ κ₂ hM₁ hM₂ hgt hPQ'
    obtain ⟨r₀, _, hr₀⟩ := mem_image.mp hM₁
    have hM_gt1 : 1 < M := hr₀ ▸ a_diag_gt_one hq κ₁ r₀
    have hM_ne : M ≠ 0 := by linarith
    have hQ₁_zero : (Q_poly q κ₁).eval (M⁻¹) = 0 := by
      dsimp only [Q_poly]
      rw [Polynomial.eval_prod]
      refine prod_eq_zero (mem_univ r₀) ?_
      simp [hr₀, mul_inv_cancel₀ hM_ne]
    have hQ₂_ne : (Q_poly q κ₂).eval (M⁻¹) ≠ 0 := by
      dsimp only [Q_poly]
      rw [Polynomial.eval_prod]
      refine prod_ne_zero_iff.mpr fun s _ hz => hM₂ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at hz
      have hmul : a_diag q κ₂ s = M := by
        have := congrArg (· * M) (sub_eq_zero.mp hz).symm
        simpa [mul_assoc, inv_mul_cancel₀ hM_ne] using this
      exact mem_image.mpr ⟨s, mem_univ s, hmul⟩
    by_cases hM1 : M + 1 ∈ univ.image (a_diag q κ₁)
    · have hM1_₂ : M + 1 ∈ univ.image (a_diag q κ₂) := (hgt (M + 1) (by linarith)).mp hM1
      obtain ⟨r₁, _, hr₁⟩ := mem_image.mp hM1
      obtain ⟨s₁, _, hs₁⟩ := mem_image.mp hM1_₂
      have hlin_ne : (1 - Polynomial.C M * Polynomial.X : Polynomial ℚ) ≠ 0 := by
        intro hz
        have hc := congrArg (Polynomial.eval 0) hz
        simp at hc
      have hP₁ : P_poly q κ₁ = (1 - Polynomial.C M * Polynomial.X) *
          ∏ r ∈ univ.erase r₁, (1 - Polynomial.C (a_diag q κ₁ r - 1) * Polynomial.X) := by
        dsimp only [P_poly]
        rw [← mul_prod_erase univ _ (mem_univ r₁), hr₁, add_sub_cancel_right]
      have hP₂ : P_poly q κ₂ = (1 - Polynomial.C M * Polynomial.X) *
          ∏ s ∈ univ.erase s₁, (1 - Polynomial.C (a_diag q κ₂ s - 1) * Polynomial.X) := by
        dsimp only [P_poly]
        rw [← mul_prod_erase univ _ (mem_univ s₁), hs₁, add_sub_cancel_right]
      rw [hP₁, hP₂, mul_assoc, mul_assoc] at hPQ'
      have hPQ_canc := mul_left_cancel₀ hlin_ne hPQ'
      have hev := congrArg (Polynomial.eval (M⁻¹)) hPQ_canc
      simp only [Polynomial.eval_mul, hQ₁_zero, mul_zero] at hev
      have hrem_ne : (∏ r ∈ univ.erase r₁,
          (1 - Polynomial.C (a_diag q κ₁ r - 1) * Polynomial.X)).eval (M⁻¹) ≠ 0 := by
        rw [Polynomial.eval_prod]
        refine prod_ne_zero_iff.mpr fun r hr hz => ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X] at hz
        have hmul : a_diag q κ₁ r - 1 = M := by
          have := congrArg (· * M) (sub_eq_zero.mp hz).symm
          simpa [mul_assoc, inv_mul_cancel₀ hM_ne] using this
        have ha_eq : a_diag q κ₁ r = a_diag q κ₁ r₁ := by linarith
        exact (mem_erase.mp hr).1 ((a_diag_strictAnti hq κ₁).injective ha_eq)
      exact mul_ne_zero hrem_ne hQ₂_ne hev
    · have hP₁_ne : (P_poly q κ₁).eval (M⁻¹) ≠ 0 := by
        dsimp only [P_poly]
        rw [Polynomial.eval_prod]
        refine prod_ne_zero_iff.mpr fun r _ hz => hM1 ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X] at hz
        have hmul : a_diag q κ₁ r - 1 = M := by
          have := congrArg (· * M) (sub_eq_zero.mp hz).symm
          simpa [mul_assoc, inv_mul_cancel₀ hM_ne] using this
        exact mem_image.mpr ⟨r, mem_univ r, by linarith⟩
      have hev' := congrArg (Polynomial.eval (M⁻¹)) hPQ'
      simp only [Polynomial.eval_mul, hQ₁_zero, mul_zero] at hev'
      exact mul_ne_zero hP₁_ne hQ₂_ne hev'
  rcases mem_union.mp hM_mem with h1 | h2
  · obtain ⟨hMl, hMm⟩ := mem_sdiff.mp h1
    exact refute_asym lam μ hMl hMm hgt_iff hPQ
  · obtain ⟨hMm, hMl⟩ := mem_sdiff.mp h2
    exact refute_asym μ lam hMm hMl (fun x hx => (hgt_iff x hx).symm) hPQ.symm

end Part3Sep

-- Part 3A + 3C: Dominance Triangularity & Final H2 Orthogonality
-- Designed to follow S_mo_169046 + R_mo_169046_R1 + Part1 + Part2 + Part3Sep

section Part3Tri

private theorem list_eq_of_prefix_sums' (u v : List ℕ) (hu : ∀ k ∈ u, 0 < k)
    (hv : ∀ k ∈ v, 0 < k) (hs : ∀ n, (u.take n).sum = (v.take n).sum) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      have h := hs 1
      have hpos := hv b (by simp)
      simp at h; omega
  | cons a u ih =>
    cases v with
    | nil =>
      have h := hs 1
      have hpos := hu a (by simp)
      simp at h; omega
    | cons b v =>
      have h := hs 1
      simp at h
      subst b
      congr 1
      apply ih _ (fun k hk => hu k (by simp [hk])) (fun k hk => hv k (by simp [hk]))
      intro n
      simpa using hs (n + 1)

private theorem dominance_trans' {d : ℕ} {i j k : Nat.Partition d}
    (hij : StrictlyDominated' i j) (hjk : StrictlyDominated' j k) : StrictlyDominated' i k := by
  refine ⟨?_, fun n => (hij.2 n).trans (hjk.2 n)⟩
  rintro rfl
  apply hij.1
  apply Nat.Partition.ext
  have h := list_eq_of_prefix_sums' (i.parts.sort (· ≥ ·)) (j.parts.sort (· ≥ ·))
    (fun x hx => i.parts_pos (by simpa using hx)) (fun x hx => j.parts_pos (by simpa using hx))
    (fun n => (hij.2 n).antisymm (hjk.2 n))
  simpa only [Multiset.sort_eq] using congrArg (fun l : List ℕ => (l : Multiset ℕ)) h

private abbrev Antidiag (d : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Finset.univ : Finset (Fin d)).finsuppAntidiag d

private def MemWlt {d : ℕ} (lam : Nat.Partition d) (F : MvPolynomial (Fin d) ℚ) : Prop :=
  ∀ e : Fin d →₀ ℕ, F.coeff e ≠ 0 →
    ∃ he : e ∈ Antidiag d, StrictlyDominated' (shapeOfAntidiag e he) lam

private lemma MemWlt_zero {d : ℕ} (lam : Nat.Partition d) :
    MemWlt lam (0 : MvPolynomial (Fin d) ℚ) := by
  intro e h; simp at h

private lemma MemWlt_add {d : ℕ} {lam : Nat.Partition d} {F G : MvPolynomial (Fin d) ℚ}
    (hF : MemWlt lam F) (hG : MemWlt lam G) : MemWlt lam (F + G) := by
  intro e he
  rw [coeff_add] at he
  by_cases h1 : F.coeff e = 0
  · rw [h1, zero_add] at he; exact hG e he
  · exact hF e h1

private lemma MemWlt_neg {d : ℕ} {lam : Nat.Partition d} {F : MvPolynomial (Fin d) ℚ}
    (hF : MemWlt lam F) : MemWlt lam (-F) := by
  intro e he; rw [coeff_neg, neg_ne_zero] at he; exact hF e he

private lemma MemWlt_smul {d : ℕ} {lam : Nat.Partition d} (c : ℚ) {F : MvPolynomial (Fin d) ℚ}
    (hF : MemWlt lam F) : MemWlt lam (c • F) := by
  intro e he
  rw [coeff_smul, smul_eq_mul] at he
  exact hF e (right_ne_zero_of_mul he)

private lemma MemWlt_sum {ι : Type*} {d : ℕ} {lam : Nat.Partition d}
    (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℚ)
    (hf : ∀ x ∈ s, MemWlt lam (f x)) : MemWlt lam (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MemWlt_zero lam
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact MemWlt_add (hf a (mem_insert_self a s))
      (ih fun x hx => hf x (mem_insert_of_mem hx))

private lemma MemWlt_monomial {d : ℕ} {lam : Nat.Partition d} {e : Fin d →₀ ℕ}
    (he : e ∈ Antidiag d) (hdom : StrictlyDominated' (shapeOfAntidiag e he) lam) (c : ℚ) :
    MemWlt lam (monomial e c) := by
  intro e' he'
  rw [coeff_monomial] at he'
  split_ifs at he' with h
  · subst h; exact ⟨he, hdom⟩
  · exact (he' rfl).elim

private lemma MemWlt_mono {d : ℕ} {μ lam : Nat.Partition d} (hμ : StrictlyDominated' μ lam)
    {F : MvPolynomial (Fin d) ℚ} (hF : MemWlt μ F) : MemWlt lam F := by
  intro e he
  obtain ⟨ead, hd⟩ := hF e he
  exact ⟨ead, dominance_trans' hd hμ⟩

private lemma univ_map_upd2 {d : ℕ} (e : Fin d →₀ ℕ) {i j : Fin d} (hij : i ≠ j) (ai aj : ℕ) :
    (Finset.univ : Finset (Fin d)).val.map (upd2 e i j ai aj) =
      ai ::ₘ aj ::ₘ ((((Finset.univ : Finset (Fin d)).erase i).erase j).val.map e) := by
  have hi : i ∈ (Finset.univ : Finset (Fin d)) := mem_univ i
  have hj : j ∈ (Finset.univ : Finset (Fin d)).erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have h1 : (Finset.univ : Finset (Fin d)).val = i ::ₘ ((Finset.univ : Finset (Fin d)).erase i).val := by
    rw [Finset.erase_val, Multiset.cons_erase hi]
  have h2 : ((Finset.univ : Finset (Fin d)).erase i).val =
      j ::ₘ (((Finset.univ : Finset (Fin d)).erase i).erase j).val := by
    conv_rhs => rw [Finset.erase_val, Multiset.cons_erase hj]
  rw [h1, h2, Multiset.map_cons, Multiset.map_cons]
  have hui : upd2 e i j ai aj i = ai := by simp [upd2]
  have huj : upd2 e i j ai aj j = aj := by simp [upd2, hij.symm]
  rw [hui, huj]
  congr 2
  refine Multiset.map_congr rfl fun r hr => ?_
  have hr_er : r ∈ ((Finset.univ : Finset (Fin d)).erase i).erase j := hr
  have hrj : r ≠ j := (mem_erase.mp hr_er).1
  have hri : r ≠ i := (mem_erase.mp (mem_erase.mp hr_er).2).1
  simp [upd2, hri, hrj]

private lemma upd2_self {d : ℕ} (e : Fin d →₀ ℕ) (i j : Fin d) :
    upd2 e i j (e i) (e j) = e := by
  ext r; simp only [upd2, Finsupp.coe_update]
  by_cases hri : r = i
  · subst hri; simp
  · by_cases hrj : r = j
    · subst hrj; simp [hri]
    · simp [hri]

private lemma upd2_swap {d : ℕ} (e : Fin d →₀ ℕ) (i j : Fin d) :
    upd2 e i j (e j) (e i) = e.mapDomain (Equiv.swap i j) := by
  ext r
  rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap]
  simp only [upd2, Finsupp.coe_update]
  by_cases hri : r = i
  · subst hri; simp
  · by_cases hrj : r = j
    · subst hrj; simp [hri]
    · simp [hri, hrj, Equiv.swap_apply_of_ne_of_ne hri hrj]

private lemma upd2_squeeze {d : ℕ} {e : Fin d →₀ ℕ} (he : e ∈ Antidiag d)
    {i j : Fin d} (hij : i ≠ j) {a b c f : ℕ}
    (hac : a < c) (haf : a < f) (hcb : c < b) (hfb : f < b) (hsum : c + f = a + b)
    (hab : (a = e i ∧ b = e j) ∨ (a = e j ∧ b = e i)) :
    ∃ he' : upd2 e i j c f ∈ Antidiag d,
      StrictlyDominated' (shapeOfAntidiag (upd2 e i j c f) he') (shapeOfAntidiag e he) := by
  let R := (((Finset.univ : Finset (Fin d)).erase i).erase j).val.map e
  have hmap_self : (Finset.univ : Finset (Fin d)).val.map e = e i ::ₘ e j ::ₘ R := by
    conv_lhs => rw [← upd2_self e i j]
    exact univ_map_upd2 e hij (e i) (e j)
  have hmap_ab : (Finset.univ : Finset (Fin d)).val.map e = a ::ₘ b ::ₘ R := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmap_self
    · rw [hmap_self, Multiset.cons_swap]
  have hmap_cf : (Finset.univ : Finset (Fin d)).val.map (upd2 e i j c f) = c ::ₘ f ::ₘ R :=
    univ_map_upd2 e hij c f
  have hM : (a ::ₘ b ::ₘ R).sum = d := by
    rw [← hmap_ab, Finset.sum_map_val]
    exact (Finset.mem_finsuppAntidiag.mp he).1
  have he' : upd2 e i j c f ∈ Antidiag d := by
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, subset_univ _⟩
    rw [← Finset.sum_map_val, hmap_cf]
    simpa [← add_assoc, hsum] using hM
  refine ⟨he', ?_⟩
  have hsh_e : shapeOfAntidiag e he = Nat.Partition.ofSums d (a ::ₘ b ::ₘ R) hM :=
    Nat.Partition.ext (by simp [shapeOfAntidiag_parts, expParts, hmap_ab])
  have hsh_u : shapeOfAntidiag (upd2 e i j c f) he' =
      Nat.Partition.ofSums d (c ::ₘ f ::ₘ R) (by simpa [← add_assoc, hsum] using hM) :=
    Nat.Partition.ext (by simp [shapeOfAntidiag_parts, expParts, hmap_cf])
  rw [hsh_u, hsh_e]
  exact robin_hood_squeeze R hac haf hcb hfb hsum hM

private lemma univ_map_mapDomain {d : ℕ} (e : Fin d →₀ ℕ) (σ : Equiv.Perm (Fin d)) :
    (Finset.univ : Finset (Fin d)).val.map (e.mapDomain σ) =
      (Finset.univ : Finset (Fin d)).val.map e := by
  have hu : (Finset.univ : Finset (Fin d)).map σ.symm.toEmbedding = Finset.univ := by
    ext x; simp
  have hval : (Finset.univ : Finset (Fin d)).val.map (⇑σ.symm) = (Finset.univ : Finset (Fin d)).val := by
    change ((Finset.univ : Finset (Fin d)).map σ.symm.toEmbedding).val = _
    rw [hu]
  have hfn : (e.mapDomain σ : Fin d → ℕ) = e ∘ σ.symm := by
    ext r; simp [Finsupp.mapDomain_equiv_apply]
  rw [hfn, ← Multiset.map_map, hval]

private lemma expParts_mapDomain {d : ℕ} (e : Fin d →₀ ℕ) (σ : Equiv.Perm (Fin d)) :
    expParts (e.mapDomain σ) = expParts e := by
  dsimp only [expParts]
  rw [univ_map_mapDomain]

private lemma mapDomain_mem_antidiag {d : ℕ} {e : Fin d →₀ ℕ} (he : e ∈ Antidiag d)
    (σ : Equiv.Perm (Fin d)) : e.mapDomain σ ∈ Antidiag d := by
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, subset_univ _⟩
  rw [← Finset.sum_map_val, univ_map_mapDomain, Finset.sum_map_val]
  exact (Finset.mem_finsuppAntidiag.mp he).1

private lemma shapeOfAntidiag_mapDomain {d : ℕ} {e : Fin d →₀ ℕ} (he : e ∈ Antidiag d)
    (σ : Equiv.Perm (Fin d)) :
    shapeOfAntidiag (e.mapDomain σ) (mapDomain_mem_antidiag he σ) = shapeOfAntidiag e he :=
  Nat.Partition.ext (by rw [shapeOfAntidiag_parts, shapeOfAntidiag_parts, expParts_mapDomain])

private noncomputable def divDiffBdry {d : ℕ} (i j : Fin d) (e : Fin d →₀ ℕ) :
    MvPolynomial (Fin d) ℚ :=
  if e j < e i then monomial (e.mapDomain (Equiv.swap i j)) 1
  else if e i < e j then - monomial e 1
  else 0

private lemma divDiffMon_sub_bdry_memWlt {d : ℕ} {e : Fin d →₀ ℕ} (he : e ∈ Antidiag d)
    {i j : Fin d} (hij : i ≠ j) :
    MemWlt (shapeOfAntidiag e he) (divDiffMon i j e - divDiffBdry i j e) := by
  dsimp only [divDiffMon, divDiffBdry]
  rw [if_neg hij]
  rcases lt_trichotomy (e j) (e i) with hlt | heq | hgt
  · rw [if_pos hlt, if_pos hlt]
    have hlen : e i - e j = (e i - e j - 1) + 1 := by omega
    rw [hlen, sum_range_succ]
    have hb1 : e i - 1 - (e i - e j - 1) = e j := by omega
    have hb2 : e j + 1 + (e i - e j - 1) = e i := by omega
    rw [hb1, hb2, upd2_swap, add_sub_cancel_right]
    refine MemWlt_sum _ _ fun t ht => ?_
    have ht_lt : t < e i - e j - 1 := mem_range.mp ht
    obtain ⟨he', hdom⟩ := upd2_squeeze he hij (a := e j) (b := e i)
      (c := e i - 1 - t) (f := e j + 1 + t)
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨rfl, rfl⟩)
    exact MemWlt_monomial he' hdom 1
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_self]
    exact MemWlt_zero _
  · rw [if_neg (not_lt_of_gt hgt), if_pos hgt, if_neg (not_lt_of_gt hgt), if_pos hgt]
    have hlen : e j - e i = (e j - e i - 1) + 1 := by omega
    rw [hlen, sum_range_succ]
    have hb1 : e j - 1 - (e j - e i - 1) = e i := by omega
    have hb2 : e i + 1 + (e j - e i - 1) = e j := by omega
    rw [hb1, hb2, upd2_self]
    have hsub : -(∑ x ∈ range (e j - e i - 1),
          monomial (upd2 e i j (e j - 1 - x) (e i + 1 + x)) (1 : ℚ) + monomial e 1) -
        (-monomial e 1) =
        -∑ x ∈ range (e j - e i - 1),
          monomial (upd2 e i j (e j - 1 - x) (e i + 1 + x)) (1 : ℚ) := by abel
    rw [hsub]
    refine MemWlt_neg (MemWlt_sum _ _ fun t ht => ?_)
    have ht_lt : t < e j - e i - 1 := mem_range.mp ht
    obtain ⟨he', hdom⟩ := upd2_squeeze he hij (a := e i) (b := e j)
      (c := e j - 1 - t) (f := e i + 1 + t)
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)
    exact MemWlt_monomial he' hdom 1

private noncomputable def B_mon (q : ℚ) {d : ℕ} (lam : Nat.Partition d) (i : Fin d)
    (e : Fin d →₀ ℕ) : MvPolynomial (Fin d) ℚ :=
  (q * (e i : ℚ) - ((lam.parts.filter (e i < ·)).card : ℚ)) • monomial e 1 +
    ∑ j ∈ univ.filter (fun j : Fin d => e j < e i), monomial (e.mapDomain (Equiv.swap i j)) 1

private lemma multiset_gt_expParts {d : ℕ} (e : Fin d →₀ ℕ) (v : ℕ) :
    (expParts e).filter (v < ·) = (univ.filter (fun j : Fin d => v < e j)).val.map e := by
  dsimp only [expParts]
  rw [Multiset.filter_filter, Finset.filter_val, Multiset.filter_map]
  congr 1
  exact Multiset.filter_congr fun x _ =>
    ⟨fun h => h.1, fun h => ⟨h, Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le v) h)⟩⟩

private lemma card_filter_gt_eq_parts {d : ℕ} {e : Fin d →₀ ℕ} {lam : Nat.Partition d}
    (hp : expParts e = lam.parts) (v : ℕ) :
    (univ.filter (fun j : Fin d => v < e j)).card = (lam.parts.filter (v < ·)).card := by
  rw [← hp, multiset_gt_expParts, Multiset.card_map, Finset.card_val]

private lemma sum_filter_gt_eq_parts {d : ℕ} {e : Fin d →₀ ℕ} {lam : Nat.Partition d}
    (hp : expParts e = lam.parts) (v : ℕ) (w : ℕ → ℚ) :
    (∑ j ∈ univ.filter (fun j : Fin d => v < e j), w (e j)) =
      ((lam.parts.filter (v < ·)).map w).sum := by
  rw [← hp, multiset_gt_expParts, Multiset.map_map, Finset.sum_map_val]
  rfl

private lemma Dtilde_monomial_sub_B_mon_memWlt (q : ℚ) {d : ℕ} (i : Fin d)
    {e : Fin d →₀ ℕ} (he : e ∈ Antidiag d) :
    MemWlt (shapeOfAntidiag e he)
      (Dtilde q i (monomial e 1) - B_mon q (shapeOfAntidiag e he) i e) := by
  have hpderiv : q • (X i * pderiv i (monomial e (1 : ℚ))) = (q * (e i : ℚ)) • monomial e 1 := by
    rw [X_mul_pderiv_monomial, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  have hbdry_sum : (∑ j ∈ univ.erase i, divDiffBdry i j e) =
      (∑ j ∈ univ.filter (fun j : Fin d => e j < e i), monomial (e.mapDomain (Equiv.swap i j)) 1) -
        (((shapeOfAntidiag e he).parts.filter (e i < ·)).card : ℚ) • monomial e 1 := by
    have hsplit1 : (∑ j ∈ univ.erase i, divDiffBdry i j e) =
        (∑ j ∈ (univ.erase i).filter (fun j : Fin d => e j < e i), divDiffBdry i j e) +
        (∑ j ∈ (univ.erase i).filter (fun j : Fin d => ¬ e j < e i), divDiffBdry i j e) :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    have hs1 : (∑ j ∈ (univ.erase i).filter (fun j : Fin d => e j < e i), divDiffBdry i j e) =
        ∑ j ∈ univ.filter (fun j : Fin d => e j < e i), monomial (e.mapDomain (Equiv.swap i j)) 1 := by
      have hf : (univ.erase i).filter (fun j : Fin d => e j < e i) =
          univ.filter (fun j : Fin d => e j < e i) := by
        ext j; simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨fun hji => (ne_of_lt h) (hji ▸ rfl), h⟩⟩
      rw [hf]
      refine sum_congr rfl fun j hj => ?_
      dsimp only [divDiffBdry]
      rw [if_pos (mem_filter.mp hj).2]
    have hs2 : (∑ j ∈ (univ.erase i).filter (fun j : Fin d => ¬ e j < e i), divDiffBdry i j e) =
        - ((((shapeOfAntidiag e he).parts.filter (e i < ·)).card : ℚ) • monomial e 1) := by
      rw [← sum_filter_add_sum_filter_not
        ((univ.erase i).filter (fun j : Fin d => ¬ e j < e i)) (fun j : Fin d => e i < e j)]
      have hz : (∑ j ∈ ((univ.erase i).filter (fun j : Fin d => ¬ e j < e i)).filter
          (fun j : Fin d => ¬ e i < e j), divDiffBdry i j e) = 0 := by
        refine sum_eq_zero fun j hj => ?_
        obtain ⟨her1, h2⟩ := mem_filter.mp hj
        have h1 := (mem_filter.mp her1).2
        dsimp only [divDiffBdry]
        rw [if_neg h1, if_neg h2]
      rw [hz, add_zero]
      have hf2 : ((univ.erase i).filter (fun j : Fin d => ¬ e j < e i)).filter
          (fun j : Fin d => e i < e j) = univ.filter (fun j : Fin d => e i < e j) := by
        ext j; simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨⟨fun hji => (ne_of_gt h) (hji ▸ rfl), not_lt_of_gt h⟩, h⟩⟩
      rw [hf2]
      have hconst : ∀ j ∈ univ.filter (fun j : Fin d => e i < e j),
          divDiffBdry i j e = - monomial e (1 : ℚ) := fun j hj => by
        have hgt := (mem_filter.mp hj).2
        dsimp only [divDiffBdry]
        rw [if_neg (not_lt_of_gt hgt), if_pos hgt]
      rw [sum_congr rfl hconst, sum_const, ← Nat.cast_smul_eq_nsmul ℚ, smul_neg,
        card_filter_gt_eq_parts (shapeOfAntidiag_parts e he).symm]
    rw [hsplit1, hs1, hs2, sub_eq_add_neg]
  have hid : Dtilde q i (monomial e 1) - B_mon q (shapeOfAntidiag e he) i e =
      ∑ j ∈ univ.erase i, (divDiffMon i j e - divDiffBdry i j e) := by
    change (q • (X i * pderiv i (monomial e 1)) + ∑ j ∈ univ.erase i, divDiffL i j (monomial e 1)) -
        B_mon q (shapeOfAntidiag e he) i e = _
    have hdL : ∀ j ∈ univ.erase i, divDiffL i j (monomial e (1 : ℚ)) = divDiffMon i j e :=
      fun j _ => by rw [divDiffL_monomial, one_smul]
    rw [hpderiv, sum_congr rfl hdL, sum_sub_distrib, hbdry_sum]
    dsimp only [B_mon]
    rw [sub_smul]
    abel
  rw [hid]
  exact MemWlt_sum _ _ fun j hj =>
    divDiffMon_sub_bdry_memWlt he (Ne.symm (mem_erase.mp hj).1)

private lemma MemWlt_Dtilde (q : ℚ) {d : ℕ} (i : Fin d) {lam : Nat.Partition d}
    {F : MvPolynomial (Fin d) ℚ} (hF : MemWlt lam F) : MemWlt lam (Dtilde q i F) := by
  have hsumF : (∑ e ∈ F.support, F.coeff e • monomial e (1 : ℚ)) = F := by
    conv_rhs => rw [← support_sum_monomial_coeff F]
    refine sum_congr rfl fun e _ => by simp [smul_monomial]
  rw [← hsumF, map_sum]
  refine MemWlt_sum _ _ fun e he_supp => ?_
  rw [LinearMap.map_smul]
  refine MemWlt_smul _ ?_
  have hne : F.coeff e ≠ 0 := mem_support_iff.mp he_supp
  obtain ⟨ead, hdom⟩ := hF e hne
  have hdiff : MemWlt lam (Dtilde q i (monomial e 1) - B_mon q (shapeOfAntidiag e ead) i e) :=
    MemWlt_mono hdom (Dtilde_monomial_sub_B_mon_memWlt q i ead)
  have hB : MemWlt lam (B_mon q (shapeOfAntidiag e ead) i e) := by
    dsimp only [B_mon]
    refine MemWlt_add (MemWlt_smul _ (MemWlt_monomial ead hdom 1)) (MemWlt_sum _ _ fun j _ => ?_)
    have he_sw := mapDomain_mem_antidiag ead (Equiv.swap i j)
    have hdom_sw : StrictlyDominated' (shapeOfAntidiag (e.mapDomain (Equiv.swap i j)) he_sw) lam := by
      rwa [shapeOfAntidiag_mapDomain]
    exact MemWlt_monomial he_sw hdom_sw 1
  have hadd := MemWlt_add hdiff hB
  rwa [sub_add_cancel] at hadd

private noncomputable def B_op (q : ℚ) {d : ℕ} (lam : Nat.Partition d) (i : Fin d) :
    MvPolynomial (Fin d) ℚ →ₗ[ℚ] MvPolynomial (Fin d) ℚ where
  toFun F := ∑ e ∈ F.support, F.coeff e • B_mon q lam i e
  map_add' F G := by
    have hsubF : F.support ⊆ F.support ∪ G.support := subset_union_left
    have hsubG : G.support ⊆ F.support ∪ G.support := subset_union_right
    have hsubFG : (F + G).support ⊆ F.support ∪ G.support := support_add
    rw [sum_subset hsubFG (fun e _ he => by rw [coeff_zero_of_notMem_support he, zero_smul]),
      sum_subset hsubF (fun e _ he => by rw [coeff_zero_of_notMem_support he, zero_smul]),
      sum_subset hsubG (fun e _ he => by rw [coeff_zero_of_notMem_support he, zero_smul]),
      ← sum_add_distrib]
    refine sum_congr rfl fun e _ => by rw [coeff_add, add_smul]
  map_smul' c F := by
    dsimp only [RingHom.id_apply]
    have hsub : (c • F).support ⊆ F.support := support_smul
    rw [sum_subset hsub (fun e _ he => by rw [coeff_zero_of_notMem_support he, zero_smul]), smul_sum]
    refine sum_congr rfl fun e _ => by rw [coeff_smul, smul_eq_mul, mul_smul]

private lemma B_op_monomial (q : ℚ) {d : ℕ} (lam : Nat.Partition d) (i : Fin d)
    (e : Fin d →₀ ℕ) (c : ℚ) :
    B_op q lam i (monomial e c) = c • B_mon q lam i e := by
  change (∑ x ∈ (monomial e c).support, (monomial e c).coeff x • B_mon q lam i x) = _
  rw [sum_subset support_monomial_subset
    (fun x _ hx => by rw [coeff_zero_of_notMem_support hx, zero_smul])]
  simp [coeff_monomial]

private def w_seq (q : ℚ) {d : ℕ} (lam : Nat.Partition d) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | t + 1, v =>
    (q * (v : ℚ) - ((lam.parts.filter (v < ·)).card : ℚ)) * w_seq q lam t v +
      ((lam.parts.filter (v < ·)).map (w_seq q lam t)).sum

private lemma B_op_sum_Slam (q : ℚ) {d : ℕ} (lam : Nat.Partition d) (i : Fin d) (w : ℕ → ℚ) :
    let Slam := (Antidiag d).filter (fun e => expParts e = lam.parts)
    B_op q lam i (∑ e ∈ Slam, w (e i) • monomial e 1) =
      ∑ e ∈ Slam,
        ((q * (e i : ℚ) - ((lam.parts.filter (e i < ·)).card : ℚ)) * w (e i) +
          ((lam.parts.filter (e i < ·)).map w).sum) • monomial e 1 := by
  intro Slam
  rw [map_sum]
  have hterm : ∀ e ∈ Slam,
      B_op q lam i (w (e i) • monomial e 1) =
        ((q * (e i : ℚ) - ((lam.parts.filter (e i < ·)).card : ℚ)) * w (e i)) • monomial e 1 +
          ∑ j : Fin d, if e j < e i then w (e i) • monomial (e.mapDomain (Equiv.swap i j)) 1 else 0 := by
    intro e _
    rw [LinearMap.map_smul, B_op_monomial, one_smul]
    dsimp only [B_mon]
    rw [smul_add, smul_smul, mul_comm (w (e i)), smul_sum, sum_filter]
  rw [sum_congr rfl hterm, sum_add_distrib]
  have hswap_all : (∑ e ∈ Slam, ∑ j : Fin d,
        if e j < e i then w (e i) • monomial (e.mapDomain (Equiv.swap i j)) (1 : ℚ) else 0) =
      ∑ e ∈ Slam, (((lam.parts.filter (e i < ·)).map w).sum) • monomial e 1 := by
    rw [sum_comm]
    have hswap_j : ∀ j : Fin d,
        (∑ e ∈ Slam, if e j < e i then w (e i) • monomial (e.mapDomain (Equiv.swap i j)) (1 : ℚ) else 0) =
          ∑ e' ∈ Slam, if e' i < e' j then w (e' j) • monomial e' 1 else 0 := by
      intro j
      refine sum_bij (fun e _ => e.mapDomain (Equiv.swap i j))
        (fun e he => mem_filter.mpr ⟨mapDomain_mem_antidiag (mem_filter.mp he).1 _,
          (expParts_mapDomain _ _).trans (mem_filter.mp he).2⟩)
        (fun e₁ _ e₂ _ heq => by
          ext r
          have hr := congrArg (fun f : Fin d →₀ ℕ => f (Equiv.swap i j r)) heq
          simpa [Finsupp.mapDomain_equiv_apply] using hr)
        (fun e' he' => ⟨e'.mapDomain (Equiv.swap i j),
          mem_filter.mpr ⟨mapDomain_mem_antidiag (mem_filter.mp he').1 _,
            (expParts_mapDomain _ _).trans (mem_filter.mp he').2⟩,
          by ext r; simp [Finsupp.mapDomain_equiv_apply]⟩)
        (fun e _ => ?_)
      have hei : (e.mapDomain (Equiv.swap i j)) i = e j := by
        simp [Finsupp.mapDomain_equiv_apply]
      have hej : (e.mapDomain (Equiv.swap i j)) j = e i := by
        simp [Finsupp.mapDomain_equiv_apply]
      rw [hei, hej]
    rw [sum_congr rfl (fun j _ => hswap_j j), sum_comm]
    refine sum_congr rfl fun e he => ?_
    have hite : ∀ j : Fin d,
        (if e i < e j then w (e j) • monomial e (1 : ℚ) else 0) =
          (if e i < e j then w (e j) else 0) • monomial e 1 := fun j => by split_ifs <;> simp
    simp_rw [hite]
    rw [← sum_smul, ← sum_filter, sum_filter_gt_eq_parts (mem_filter.mp he).2]
  rw [hswap_all, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => (add_smul _ _ _).symm

private lemma B_op_iter_msymm (q : ℚ) {d : ℕ} (lam : Nat.Partition d) (i : Fin d) (m : ℕ) :
    ((B_op q lam i)^[m]) (msymm (Fin d) ℚ lam) =
      ∑ e ∈ (Antidiag d).filter (fun e => expParts e = lam.parts),
        w_seq q lam m (e i) • monomial e 1 := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, w_seq, one_smul]
    exact msymm_eq_sum_filter_antidiag lam
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, B_op_sum_Slam]
    rfl

private lemma Dtilde_iter_sub_B_op_iter_memWlt (q : ℚ) {d : ℕ} (lam : Nat.Partition d)
    (i : Fin d) (m : ℕ) :
    MemWlt lam (((Dtilde q i)^[m]) (msymm (Fin d) ℚ lam) -
      ((B_op q lam i)^[m]) (msymm (Fin d) ℚ lam)) := by
  induction m with
  | zero => simp [MemWlt_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hsplit : Dtilde q i (((Dtilde q i)^[m]) (msymm (Fin d) ℚ lam)) -
        B_op q lam i (((B_op q lam i)^[m]) (msymm (Fin d) ℚ lam)) =
        Dtilde q i (((Dtilde q i)^[m]) (msymm (Fin d) ℚ lam) -
          ((B_op q lam i)^[m]) (msymm (Fin d) ℚ lam)) +
        (Dtilde q i (((B_op q lam i)^[m]) (msymm (Fin d) ℚ lam)) -
          B_op q lam i (((B_op q lam i)^[m]) (msymm (Fin d) ℚ lam))) := by
      rw [map_sub]; abel
    rw [hsplit]
    refine MemWlt_add (MemWlt_Dtilde q i ih) ?_
    rw [B_op_iter_msymm, map_sum, map_sum, ← sum_sub_distrib]
    refine MemWlt_sum _ _ fun e he => ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, ← smul_sub, B_op_monomial, one_smul]
    refine MemWlt_smul _ ?_
    obtain ⟨ead, hp⟩ := mem_filter.mp he
    have hsh : shapeOfAntidiag e ead = lam := Nat.Partition.ext hp
    exact hsh ▸ Dtilde_monomial_sub_B_mon_memWlt q i ead

private lemma sum_B_op_iter_msymm (q : ℚ) {d : ℕ} (lam : Nat.Partition d) (m : ℕ) :
    (∑ i : Fin d, ((B_op q lam i)^[m]) (msymm (Fin d) ℚ lam)) =
      (∑ r : Fin d, w_seq q lam m (lamVec lam r)) • msymm (Fin d) ℚ lam := by
  simp_rw [B_op_iter_msymm]
  rw [sum_comm]
  have he_sum : ∀ e ∈ (Antidiag d).filter (fun e => expParts e = lam.parts),
      (∑ i : Fin d, w_seq q lam m (e i) • monomial e (1 : ℚ)) =
        (∑ r : Fin d, w_seq q lam m (lamVec lam r)) • monomial e 1 := by
    intro e he
    rw [← sum_smul]
    congr 1
    have hp : expParts e = expParts (sampleExp d lam) :=
      (mem_filter.mp he).2.trans (expParts_sampleExp lam).symm
    have hmap := multiset_eq_of_expParts_eq hp
    have hs1 : (∑ i : Fin d, w_seq q lam m (e i)) =
        (((Finset.univ : Finset (Fin d)).val.map e).map (w_seq q lam m)).sum := by
      rw [Multiset.map_map, Finset.sum_map_val]; rfl
    have hs2 : (∑ r : Fin d, w_seq q lam m (lamVec lam r)) =
        (((Finset.univ : Finset (Fin d)).val.map (sampleExp d lam)).map (w_seq q lam m)).sum := by
      rw [Multiset.map_map, Finset.sum_map_val]
      refine sum_congr rfl fun r _ => by simp [sampleExp_apply, lamVec]
    rw [hs1, hs2, hmap]
  rw [sum_congr rfl he_sum, ← smul_sum, ← msymm_eq_sum_filter_antidiag]

private lemma M_lam_pow_mulVec_eq_w_seq (q : ℚ) {d : ℕ} (lam : Nat.Partition d) :
    ∀ (m : ℕ) (r : Fin d),
      ((M_lam q lam ^ m).mulVec (fun _ => 1)) r = w_seq q lam m (lamVec lam r)
  | 0, r => by simp [w_seq, Matrix.mulVec, dotProduct, Matrix.one_apply]
  | m + 1, r => by
    have hstep : (M_lam q lam ^ (m + 1)).mulVec (fun _ => 1) =
        (M_lam q lam).mulVec ((M_lam q lam ^ m).mulVec (fun _ => 1)) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [congrFun hstep r, Matrix.mulVec, dotProduct]
    have ih : ∀ s : Fin d, ((M_lam q lam ^ m).mulVec (fun _ => 1)) s =
        w_seq q lam m (lamVec lam s) := M_lam_pow_mulVec_eq_w_seq q lam m
    simp_rw [ih, M_lam, Matrix.of_apply]
    rw [← add_sum_erase univ _ (mem_univ r), if_pos rfl]
    have her_lt : (∑ s ∈ univ.erase r,
        (if r = s then q * (lamVec lam r : ℚ) - (r.val : ℚ)
         else if s.val < r.val then 1 else 0) * w_seq q lam m (lamVec lam s)) =
        ∑ s ∈ univ.filter (· < r), w_seq q lam m (lamVec lam s) := by
      rw [← sum_filter_add_sum_filter_not (univ.erase r) (fun s : Fin d => s.val < r.val)]
      have hz : (∑ s ∈ (univ.erase r).filter (fun s : Fin d => ¬ s.val < r.val),
          (if r = s then q * (lamVec lam r : ℚ) - (r.val : ℚ)
           else if s.val < r.val then 1 else 0) * w_seq q lam m (lamVec lam s)) = 0 := by
        refine sum_eq_zero fun s hs => ?_
        obtain ⟨her, hnlt⟩ := mem_filter.mp hs
        rw [if_neg (Ne.symm (mem_erase.mp her).1), if_neg hnlt, zero_mul]
      rw [hz, add_zero]
      have hf_eq : (univ.erase r).filter (fun s : Fin d => s.val < r.val) = univ.filter (· < r) := by
        ext s; simp only [mem_filter, mem_erase, mem_univ, true_and, and_true, Fin.lt_def]
        exact ⟨fun h => h.2, fun h => ⟨fun hsr => (ne_of_lt h) (congrArg Fin.val hsr), h⟩⟩
      rw [hf_eq]
      refine sum_congr rfl fun s hs => ?_
      have hlt : s < r := (mem_filter.mp hs).2
      rw [if_neg (ne_of_gt hlt), if_pos (Fin.lt_def.mp hlt), one_mul]
    rw [her_lt]
    let Sgt := univ.filter (fun s : Fin d => lamVec lam r < lamVec lam s)
    let Seq := univ.filter (fun s : Fin d => s < r ∧ lamVec lam s = lamVec lam r)
    have hdisj : Disjoint Sgt Seq :=
      disjoint_filter.mpr fun s _ h1 h2 => (ne_of_lt h1) h2.2.symm
    have hunion : univ.filter (· < r) = Sgt ∪ Seq := by
      ext s
      simp only [Sgt, Seq, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · intro hsr
        rcases lt_or_eq_of_le (lamVec_antitone lam (le_of_lt hsr)) with hgt | heq
        · exact Or.inl hgt
        · exact Or.inr ⟨hsr, heq.symm⟩
      · rintro (hgt | ⟨hsr, _⟩)
        · by_contra hnot
          exact not_le_of_gt hgt (lamVec_antitone lam (le_of_not_gt hnot))
        · exact hsr
    have hcard_r : (univ.filter (· < r)).card = r.val := by
      rw [← card_range r.val]
      refine card_bij (fun s _ => s.val)
        (fun s hs => mem_range.mpr (mem_filter.mp hs).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, lt_trans (mem_range.mp hk) r.isLt⟩,
          mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
    have hr_split : r.val = Sgt.card + Seq.card := by
      rw [← hcard_r, hunion, card_union_of_disjoint hdisj]
    have hsum_split : (∑ s ∈ univ.filter (· < r), w_seq q lam m (lamVec lam s)) =
        (∑ s ∈ Sgt, w_seq q lam m (lamVec lam s)) +
          (Seq.card : ℚ) * w_seq q lam m (lamVec lam r) := by
      rw [hunion, sum_union hdisj]
      congr 1
      have hseq_c : ∀ s ∈ Seq, w_seq q lam m (lamVec lam s) = w_seq q lam m (lamVec lam r) :=
        fun s hs => by rw [(mem_filter.mp hs).2.2]
      rw [sum_congr rfl hseq_c, sum_const, nsmul_eq_mul]
    have hSgt_eq : Sgt = univ.filter (fun s : Fin d => lamVec lam r < sampleExp d lam s) := by
      ext s; simp [Sgt, sampleExp_apply, lamVec]
    have hSgt_card : Sgt.card = (lam.parts.filter (lamVec lam r < ·)).card := by
      rw [hSgt_eq]
      exact card_filter_gt_eq_parts (expParts_sampleExp lam) (lamVec lam r)
    have hSgt_sum : (∑ s ∈ Sgt, w_seq q lam m (lamVec lam s)) =
        ((lam.parts.filter (lamVec lam r < ·)).map (w_seq q lam m)).sum := by
      rw [hSgt_eq]
      have h1 : ∀ s ∈ univ.filter (fun s : Fin d => lamVec lam r < sampleExp d lam s),
          w_seq q lam m (lamVec lam s) = w_seq q lam m (sampleExp d lam s) :=
        fun s _ => by simp [sampleExp_apply, lamVec]
      rw [sum_congr rfl h1]
      exact sum_filter_gt_eq_parts (expParts_sampleExp lam) (lamVec lam r) (w_seq q lam m)
    rw [hsum_split, hr_split, hSgt_card, hSgt_sum]
    dsimp only [w_seq]
    push_cast; ring

private lemma sum_Dtilde_msymm_memWlt (q : ℚ) {d : ℕ} (lam : Nat.Partition d) (m : ℕ) :
    MemWlt lam
      ((∑ i : Fin d, ((Dtilde q i)^[m]) (msymm (Fin d) ℚ lam)) -
        eig q lam m • msymm (Fin d) ℚ lam) := by
  have hsum := MemWlt_sum (univ : Finset (Fin d))
    (fun i => ((Dtilde q i)^[m]) (msymm (Fin d) ℚ lam) -
      ((B_op q lam i)^[m]) (msymm (Fin d) ℚ lam))
    (fun i _ => Dtilde_iter_sub_B_op_iter_memWlt q lam i m)
  rw [sum_sub_distrib, sum_B_op_iter_msymm] at hsum
  have heig_eq : (∑ r : Fin d, w_seq q lam m (lamVec lam r)) = eig q lam m := by
    dsimp only [eig]
    exact sum_congr rfl fun r _ => (M_lam_pow_mulVec_eq_w_seq q lam m r).symm
  rwa [heig_eq] at hsum

private def D_op (q : ℚ) {d : ℕ} (m : ℕ) (u : Nat.Partition d → ℚ) : Nat.Partition d → ℚ :=
  (Dsum_NS q d m).mulVec u

private lemma D_op_add (q : ℚ) {d : ℕ} (m : ℕ) (u v : Nat.Partition d → ℚ) :
    D_op q m (u + v) = D_op q m u + D_op q m v :=
  Matrix.mulVec_add _ _ _

private lemma D_op_smul (q : ℚ) {d : ℕ} (m : ℕ) (c : ℚ) (u : Nat.Partition d → ℚ) :
    D_op q m (c • u) = c • D_op q m u :=
  Matrix.mulVec_smul _ _ _

private lemma D_op_sub (q : ℚ) {d : ℕ} (m : ℕ) (u v : Nat.Partition d → ℚ) :
    D_op q m (u - v) = D_op q m u - D_op q m v := by
  rw [sub_eq_add_neg, D_op_add, show -v = (-1 : ℚ) • v by simp, D_op_smul,
    show (-1 : ℚ) • D_op q m v = -D_op q m v by simp, ← sub_eq_add_neg]

private lemma sum_Dtilde_msymm_eq_D_op_psum (q : ℚ) {d : ℕ} (lam : Nat.Partition d) (m : ℕ) :
    (∑ i : Fin d, ((Dtilde q i)^[m]) (msymm (Fin d) ℚ lam)) =
      ∑ τ : Nat.Partition d, D_op q m ((Pmat d)⁻¹ lam) τ • psumPart (Fin d) ℚ τ := by
  have hm_exp := (isUnit_Pmat_and_inv d).2.2 lam
  have hlin : ∀ i : Fin d,
      ((Dtilde q i)^[m]) (msymm (Fin d) ℚ lam) =
        ∑ ρ : Nat.Partition d,
          (Pmat d)⁻¹ lam ρ • ((Dtilde q i)^[m]) (psumPart (Fin d) ℚ ρ) := by
    intro i
    let E : Module.End ℚ (MvPolynomial (Fin d) ℚ) := (Dtilde q i : Module.End ℚ _) ^ m
    have hE : ∀ x, E x = ((Dtilde q i)^[m]) x := fun x => Module.End.pow_apply _ _ _
    simp_rw [← hE]
    rw [hm_exp, map_sum]
    refine sum_congr rfl fun ρ _ => LinearMap.map_smul _ _ _
  simp_rw [hlin]
  rw [sum_comm]
  have hρ : ∀ ρ : Nat.Partition d,
      (∑ i : Fin d, (Pmat d)⁻¹ lam ρ • ((Dtilde q i)^[m]) (psumPart (Fin d) ℚ ρ)) =
        ∑ τ : Nat.Partition d,
          ((Pmat d)⁻¹ lam ρ * Dsum_NS q d m τ ρ) • psumPart (Fin d) ℚ τ := by
    intro ρ
    rw [← smul_sum, sum_Dtilde_pow_psumPart, smul_sum]
    refine sum_congr rfl fun τ _ => smul_smul _ _ _
  simp_rw [hρ]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [← sum_smul]
  congr 1
  simp only [D_op, Matrix.mulVec, dotProduct, mul_comm ((Pmat d)⁻¹ lam _)]

private noncomputable def U_lt (d : ℕ) (lam : Nat.Partition d) :
    Submodule ℚ (Nat.Partition d → ℚ) :=
  Submodule.span ℚ (Set.range fun i : {i : Nat.Partition d // StrictlyDominated' i lam} =>
    (Pmat d)⁻¹ i.val)

private lemma D_op_m_sub_eig_mem_U_lt (q : ℚ) {d : ℕ} (lam : Nat.Partition d) (m : ℕ) :
    D_op q m ((Pmat d)⁻¹ lam) - eig q lam m • (Pmat d)⁻¹ lam ∈ U_lt d lam := by
  let F := ∑ i : Fin d, ((Dtilde q i)^[m]) (msymm (Fin d) ℚ lam)
  have hF_psum : F = ∑ τ : Nat.Partition d, D_op q m ((Pmat d)⁻¹ lam) τ • psumPart (Fin d) ℚ τ :=
    sum_Dtilde_msymm_eq_D_op_psum q lam m
  have hF_hom : F.IsHomogeneous d := by
    rw [hF_psum]
    exact IsHomogeneous.sum _ _ _ fun τ _ =>
      Submodule.smul_mem (homogeneousSubmodule (Fin d) ℚ d) _ (psumPart_isHomogeneous_rat τ)
  have hF_sym : F.IsSymmetric := by
    intro σ
    rw [hF_psum, map_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [map_smul, psumPart_isSymmetric τ σ]
  have hF_msymm := eq_sum_msymm_of_isHomogeneous_isSymmetric hF_hom hF_sym
  have hwlt := sum_Dtilde_msymm_memWlt q lam m
  have hcoeff_lam : F.coeff (sampleExp d lam) = eig q lam m := by
    by_contra hne
    have hdiff_ne : (F - eig q lam m • msymm (Fin d) ℚ lam).coeff (sampleExp d lam) ≠ 0 := by
      rw [coeff_sub, coeff_smul, msymm_coeff_sampleExp, if_pos rfl, smul_eq_mul, mul_one]
      exact sub_ne_zero.mpr hne
    obtain ⟨ead, hdom⟩ := hwlt (sampleExp d lam) hdiff_ne
    have hsh : shapeOfAntidiag (sampleExp d lam) ead = lam :=
      Nat.Partition.ext (expParts_sampleExp lam)
    rw [hsh] at hdom
    exact hdom.1 rfl
  have hcoeff_other : ∀ κ : Nat.Partition d, κ ≠ lam → ¬ StrictlyDominated' κ lam →
      F.coeff (sampleExp d κ) = 0 := by
    intro κ hne_k hndom
    by_contra hne0
    have hdiff_ne : (F - eig q lam m • msymm (Fin d) ℚ lam).coeff (sampleExp d κ) ≠ 0 := by
      rw [coeff_sub, coeff_smul, msymm_coeff_sampleExp, if_neg hne_k.symm, smul_eq_mul,
        mul_zero, sub_zero]
      exact hne0
    obtain ⟨ead, hdom⟩ := hwlt (sampleExp d κ) hdiff_ne
    have hsh : shapeOfAntidiag (sampleExp d κ) ead = κ :=
      Nat.Partition.ext (expParts_sampleExp κ)
    rw [hsh] at hdom
    exact hndom hdom
  let S := {i : Nat.Partition d // StrictlyDominated' i lam}
  have hF_tri : F = eig q lam m • msymm (Fin d) ℚ lam +
      ∑ i : S, F.coeff (sampleExp d i.val) • msymm (Fin d) ℚ i.val := by
    conv_lhs => rw [hF_msymm]
    rw [← add_sum_erase univ _ (mem_univ lam), hcoeff_lam]
    congr 1
    rw [← sum_filter_add_sum_filter_not (univ.erase lam) (fun κ => StrictlyDominated' κ lam)]
    have hz : (∑ κ ∈ (univ.erase lam).filter (fun κ => ¬ StrictlyDominated' κ lam),
        F.coeff (sampleExp d κ) • msymm (Fin d) ℚ κ) = 0 := by
      refine sum_eq_zero fun κ hκ => ?_
      obtain ⟨her, hnd⟩ := mem_filter.mp hκ
      rw [hcoeff_other κ (mem_erase.mp her).1 hnd, zero_smul]
    rw [hz, add_zero]
    have hf_eq : (univ.erase lam).filter (fun κ => StrictlyDominated' κ lam) =
        univ.filter (fun κ => StrictlyDominated' κ lam) := by
      ext κ; simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    rw [hf_eq]
    symm
    exact sum_bij (fun (i : S) _ => i.val)
      (fun i _ => mem_filter.mpr ⟨mem_univ _, i.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun κ hκ => ⟨⟨κ, (mem_filter.mp hκ).2⟩, mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  let rhs_vec : Nat.Partition d → ℚ :=
    eig q lam m • (Pmat d)⁻¹ lam + ∑ i : S, F.coeff (sampleExp d i.val) • (Pmat d)⁻¹ i.val
  have hrhs_psum : eig q lam m • msymm (Fin d) ℚ lam +
      (∑ i : S, F.coeff (sampleExp d i.val) • msymm (Fin d) ℚ i.val) =
      ∑ τ : Nat.Partition d, rhs_vec τ • psumPart (Fin d) ℚ τ := by
    have h1 : eig q lam m • msymm (Fin d) ℚ lam =
        ∑ τ : Nat.Partition d, (eig q lam m * (Pmat d)⁻¹ lam τ) • psumPart (Fin d) ℚ τ := by
      rw [(isUnit_Pmat_and_inv d).2.2 lam, smul_sum]
      exact sum_congr rfl fun τ _ => smul_smul _ _ _
    have h2 : (∑ i : S, F.coeff (sampleExp d i.val) • msymm (Fin d) ℚ i.val) =
        ∑ τ : Nat.Partition d,
          (∑ i : S, F.coeff (sampleExp d i.val) * (Pmat d)⁻¹ i.val τ) • psumPart (Fin d) ℚ τ := by
      have hi : ∀ i : S, F.coeff (sampleExp d i.val) • msymm (Fin d) ℚ i.val =
          ∑ τ : Nat.Partition d,
            (F.coeff (sampleExp d i.val) * (Pmat d)⁻¹ i.val τ) • psumPart (Fin d) ℚ τ := fun i => by
        rw [(isUnit_Pmat_and_inv d).2.2 i.val, smul_sum]
        exact sum_congr rfl fun τ _ => smul_smul _ _ _
      simp_rw [hi]
      rw [sum_comm]
      exact sum_congr rfl fun τ _ => sum_smul.symm
    rw [h1, h2, ← sum_add_distrib]
    refine sum_congr rfl fun τ _ => ?_
    rw [← add_smul]
    congr 1
    simp [rhs_vec, Finset.sum_apply, smul_eq_mul]
  have hvec_eq : D_op q m ((Pmat d)⁻¹ lam) = rhs_vec := by
    apply Matrix.vecMul_injective_of_isUnit (isUnit_Pmat_and_inv d).1
    ext κ
    have hp_eq : (∑ τ : Nat.Partition d, D_op q m ((Pmat d)⁻¹ lam) τ • psumPart (Fin d) ℚ τ) =
        ∑ τ : Nat.Partition d, rhs_vec τ • psumPart (Fin d) ℚ τ :=
      hF_psum.symm.trans (hF_tri.trans hrhs_psum)
    have hc := congrArg (MvPolynomial.coeff (sampleExp d κ)) hp_eq
    simpa [Pmat, Matrix.vecMul, dotProduct, coeff_sum, coeff_smul, smul_eq_mul] using hc
  have hsub_eq : D_op q m ((Pmat d)⁻¹ lam) - eig q lam m • (Pmat d)⁻¹ lam =
      ∑ i : S, F.coeff (sampleExp d i.val) • (Pmat d)⁻¹ i.val := by
    rw [hvec_eq]; dsimp only [rhs_vec]; abel
  rw [hsub_eq]
  refine Submodule.sum_mem (U_lt d lam) fun i _ =>
    Submodule.smul_mem (U_lt d lam) _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma U_lt_mono {d : ℕ} {ν lam : Nat.Partition d} (h : StrictlyDominated' ν lam) :
    U_lt d ν ≤ U_lt d lam := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨⟨i.val, dominance_trans' i.property h⟩, rfl⟩

private lemma D_op_maps_U_lt (q : ℚ) {d : ℕ} (lam : Nat.Partition d) (m : ℕ)
    {w : Nat.Partition d → ℚ} (hw : w ∈ U_lt d lam) :
    D_op q m w ∈ U_lt d lam := by
  refine Submodule.span_induction (p := fun x _ => D_op q m x ∈ U_lt d lam)
    ?_ (by simp [D_op])
    (fun x y _ _ hx hy => by rw [D_op_add]; exact (U_lt d lam).add_mem hx hy)
    (fun c x _ hx => by rw [D_op_smul]; exact (U_lt d lam).smul_mem c hx) hw
  rintro _ ⟨i, rfl⟩
  have hstep := U_lt_mono i.property (D_op_m_sub_eig_mem_U_lt q i.val m)
  have hmem_i : eig q i.val m • (Pmat d)⁻¹ i.val ∈ U_lt d lam :=
    (U_lt d lam).smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hadd := (U_lt d lam).add_mem hstep hmem_i
  rwa [sub_add_cancel] at hadd

private lemma weight'_pos {q : ℚ} (hq : 0 < q) {d : ℕ} (ρ : Nat.Partition d) :
    0 < weight' q ρ := by
  dsimp only [weight', centralizerFactor']
  apply mul_pos (pow_pos hq _)
  exact_mod_cast Finset.prod_pos fun i hi =>
    mul_pos (pow_pos (ρ.parts_pos (Multiset.mem_toFinset.mp hi)) _) (Nat.factorial_pos _)

private def dotQ (q : ℚ) {d : ℕ} (u v : Nat.Partition d → ℚ) : ℚ :=
  ∑ ρ : Nat.Partition d, u ρ * v ρ * weight' q ρ

private lemma dotQ_self_eq_zero {q : ℚ} (hq : 0 < q) {d : ℕ} {u : Nat.Partition d → ℚ}
    (hz : dotQ q u u = 0) : u = 0 := by
  have hall := (sum_eq_zero_iff_of_nonneg fun ρ _ =>
    mul_nonneg (mul_self_nonneg (u ρ)) (weight'_pos hq ρ).le).mp hz
  ext ρ
  have hρ := hall ρ (mem_univ ρ)
  have hsq : u ρ * u ρ = 0 := by
    rcases mul_eq_zero.mp hρ with h1 | h2
    · exact h1
    · exact ((weight'_pos hq ρ).ne' h2).elim
  exact mul_self_eq_zero.mp hsq

private lemma dotQ_D_op_symm (q : ℚ) {d : ℕ} (m : ℕ) (u v : Nat.Partition d → ℚ) :
    dotQ q (D_op q m u) v = dotQ q u (D_op q m v) := by
  dsimp only [dotQ, D_op, Matrix.mulVec, dotProduct]
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun τ _ => ?_
  have hs := Dsum_NS_symm q d m τ ρ
  linear_combination (u ρ * v τ) * hs

end Part3Tri

theorem OMA.solution : OMA.R_mo_169046_R1.H2 := by
  intro q hq d lam μ hne _ _
  let m_mat : Matrix (Nat.Partition d) (Nat.Partition d) ℚ := (Pmat d)⁻¹
  let gram (i j : Nat.Partition d) : ℚ := ∑ ρ, m_mat i ρ * m_mat j ρ * weight' q ρ
  let minor (κ : Nat.Partition d) :
      Matrix {i // OMA.S_mo_169046.StrictlyDominated i κ}
        {i // OMA.S_mo_169046.StrictlyDominated i κ} ℚ :=
    fun i j => gram i.val j.val
  let row (κ : Nat.Partition d) : Nat.Partition d → ℚ := fun ρ =>
    (minor κ).det * m_mat κ ρ -
      ∑ i : {i // OMA.S_mo_169046.StrictlyDominated i κ},
        (minor κ).cramer (fun j => gram j.val κ) i * m_mat i.val ρ
  change dotQ q (row lam) (row μ) = 0
  have hbase : ∀ (κ : Nat.Partition d) (k : {i // OMA.S_mo_169046.StrictlyDominated i κ}),
      dotQ q (row κ) (m_mat k.val) = 0 := by
    intro κ k
    dsimp only [dotQ, row]
    simp_rw [sub_mul, sum_sub_distrib]
    have h1 : (∑ ρ, (minor κ).det * m_mat κ ρ * m_mat k.val ρ * weight' q ρ) =
        (minor κ).det * gram k.val κ := by
      dsimp only [gram]
      rw [mul_sum]
      refine sum_congr rfl fun ρ _ => by ring
    have h2 : (∑ ρ, (∑ x : {i // OMA.S_mo_169046.StrictlyDominated i κ},
          (minor κ).cramer (fun j => gram j.val κ) x * m_mat x.val ρ) * m_mat k.val ρ * weight' q ρ) =
        ((minor κ).mulVec ((minor κ).cramer (fun j => gram j.val κ))) k := by
      simp_rw [sum_mul]
      rw [sum_comm]
      simp only [Matrix.mulVec, dotProduct, minor, gram]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun ρ _ => by ring
    rw [h1, h2, Matrix.mulVec_cramer]
    simp [Pi.smul_apply, smul_eq_mul]
  have horth_U_lt : ∀ (κ : Nat.Partition d) {w : Nat.Partition d → ℚ},
      w ∈ U_lt d κ → dotQ q (row κ) w = 0 := by
    intro κ w hw
    refine Submodule.span_induction (p := fun x _ => dotQ q (row κ) x = 0)
      ?_ (by simp [dotQ])
      (fun x y _ _ hx hy => by
        have hadd : dotQ q (row κ) (x + y) = dotQ q (row κ) x + dotQ q (row κ) y := by
          dsimp only [dotQ, Pi.add_apply]
          rw [← sum_add_distrib]
          refine sum_congr rfl fun ρ _ => by ring
        rw [hadd, hx, hy, add_zero])
      (fun c x _ hx => by
        have hsmul : dotQ q (row κ) (c • x) = c * dotQ q (row κ) x := by
          dsimp only [dotQ, Pi.smul_apply, smul_eq_mul]
          rw [mul_sum]
          refine sum_congr rfl fun ρ _ => by ring
        rw [hsmul, hx, mul_zero]) hw
    rintro _ ⟨k, rfl⟩
    exact hbase κ k
  have hrow_eig : ∀ (κ : Nat.Partition d) (m : ℕ),
      D_op q m (row κ) = eig q κ m • row κ := by
    intro κ m
    let S := {i // OMA.S_mo_169046.StrictlyDominated i κ}
    let c (i : S) : ℚ := (minor κ).cramer (fun j => gram j.val κ) i
    let u : Nat.Partition d → ℚ := ∑ i : S, c i • m_mat i.val
    have hrow_eq : row κ = (minor κ).det • m_mat κ - u := by
      ext ρ
      simp only [row, u, c, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      congr 1
    have hu_mem : u ∈ U_lt d κ :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let z := D_op q m (row κ) - eig q κ m • row κ
    have hz_eq : z = (minor κ).det • (D_op q m (m_mat κ) - eig q κ m • m_mat κ) -
        D_op q m u + eig q κ m • u := by
      dsimp only [z]
      rw [hrow_eq, D_op_sub, D_op_smul]
      ext ρ
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hz_mem : z ∈ U_lt d κ := by
      rw [hz_eq]
      exact (U_lt d κ).add_mem
        ((U_lt d κ).sub_mem
          ((U_lt d κ).smul_mem _ (D_op_m_sub_eig_mem_U_lt q κ m))
          (D_op_maps_U_lt q κ m hu_mem))
        ((U_lt d κ).smul_mem _ hu_mem)
    have hdz_orth : dotQ q (D_op q m (row κ)) z = 0 := by
      rw [dotQ_D_op_symm]
      exact horth_U_lt κ (D_op_maps_U_lt q κ m hz_mem)
    have hz_orth : dotQ q (row κ) z = 0 := horth_U_lt κ hz_mem
    have hzz : dotQ q z z = 0 := by
      have hexp : dotQ q z z = dotQ q (D_op q m (row κ)) z - eig q κ m * dotQ q (row κ) z := by
        dsimp only [z, dotQ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun ρ _ => by ring
      rw [hexp, hdz_orth, hz_orth, mul_zero, sub_zero]
    exact sub_eq_zero.mp (dotQ_self_eq_zero hq hzz)
  by_contra hdot_ne
  have heig_all : ∀ m : ℕ, eig q lam m = eig q μ m := by
    intro m
    have hL : dotQ q (D_op q m (row lam)) (row μ) = eig q lam m * dotQ q (row lam) (row μ) := by
      rw [hrow_eig lam m]
      dsimp only [dotQ, Pi.smul_apply, smul_eq_mul]
      rw [mul_sum]
      refine sum_congr rfl fun ρ _ => by ring
    have hR : dotQ q (row lam) (D_op q m (row μ)) = eig q μ m * dotQ q (row lam) (row μ) := by
      rw [hrow_eig μ m]
      dsimp only [dotQ, Pi.smul_apply, smul_eq_mul]
      rw [mul_sum]
      refine sum_congr rfl fun ρ _ => by ring
    have heq_m : eig q lam m * dotQ q (row lam) (row μ) =
        eig q μ m * dotQ q (row lam) (row μ) :=
      hL.symm.trans ((dotQ_D_op_symm q m (row lam) (row μ)).trans hR)
    exact mul_right_cancel₀ hdot_ne heq_m
  exact hne (eig_inj hq heig_all)
