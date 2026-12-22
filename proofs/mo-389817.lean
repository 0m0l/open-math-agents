import OMAStatements.S_mo_389817

/-
Crux:
  ∀ (m r : ℕ) (order : Fin (2^m) ≃ Point m) (edges : Finset (Edge m)),
    ((Finset.univ : Finset (Monomial m r → ZMod 2)).filter
      (fun a => ∀ e ∈ edges, word order a e.val = 1 ∧
        word order a (rightEnd e) = 1)).card =
    2 ^ (Fintype.card (Monomial m r) - endpointRank r order edges)

Subtracting the constant polynomial one gives the annihilator of the span of
the endpoint columns under the dot product.
-/

open OMA.S_mo_389817
open scoped BigOperators

noncomputable section

private def constantOne (m r : ℕ) : Monomial m r → ZMod 2 := fun s =>
  if s = ⟨∅, by simp⟩ then 1 else 0

private theorem word_constantOne {m r : ℕ} (order : Fin (2^m) ≃ Point m)
    (i : Fin (2^m)) : word order (constantOne m r) i = 1 := by
  simp [word, constantOne, ite_mul, column, Finset.sum_ite_eq']

private theorem endpoint_count {m r : ℕ} (order : Fin (2^m) ≃ Point m)
    (edges : Finset (Edge m)) :
    ((Finset.univ : Finset (Monomial m r → ZMod 2)).filter
      (fun a => ∀ e ∈ edges, word order a e.val = 1 ∧ word order a (rightEnd e) = 1)).card =
    2 ^ (Fintype.card (Monomial m r) - endpointRank r order edges) := by
  classical
  let V := Monomial m r → ZMod 2
  let ends : Finset (Fin (2^m)) := edges.image Subtype.val ∪ edges.image rightEnd
  let S : Set V := (fun i => column (r := r) (order i)) '' (↑ends : Set (Fin (2^m)))
  let W : Submodule (ZMod 2) V := Submodule.span (ZMod 2) S
  let pairing : V ≃ₗ[ZMod 2] Module.Dual (ZMod 2) V := dotProductEquiv _ _
  let shift : V ≃ Module.Dual (ZMod 2) V :=
    (Equiv.subRight (constantOne m r)).trans pairing.toEquiv
  have heval (a : V) (i : Fin (2^m)) :
      shift a (column (order i)) = word order a i - 1 := by
    change pairing (a - constantOne m r) (column (order i)) = _
    simp only [map_sub, LinearMap.sub_apply]
    change word order a i - word order (constantOne m r) i = _
    rw [word_constantOne]
  have hW (a : V) : shift a ∈ W.dualAnnihilator ↔ ∀ i ∈ ends, word order a i = 1 := by
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro h i hi
      have hcol : column (r := r) (order i) ∈ W := Submodule.subset_span ⟨i, hi, rfl⟩
      exact sub_eq_zero.mp ((heval a i).symm.trans (h _ hcol))
    · intro h
      have hle : W ≤ LinearMap.ker (shift a) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, hi, rfl⟩
        change column (order i) ∈ LinearMap.ker (shift a)
        rw [LinearMap.mem_ker, heval, h i hi, sub_self]
      exact fun _ hv => hle hv
  have hends (a : V) : (∀ e ∈ edges, word order a e.val = 1 ∧
      word order a (rightEnd e) = 1) ↔ ∀ i ∈ ends, word order a i = 1 := by
    simp only [ends, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro h i (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
      · exact (h e he).1
      · exact (h e he).2
    · intro h e he
      exact ⟨h _ (Or.inl ⟨e, he, rfl⟩), h _ (Or.inr ⟨e, he, rfl⟩)⟩
  let A := (Finset.univ : Finset V).filter
      (fun a => ∀ e ∈ edges, word order a e.val = 1 ∧ word order a (rightEnd e) = 1)
  let e : ↥A ≃ W.dualAnnihilator := shift.subtypeEquiv (fun a => by
    simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and] using
      (hends a).trans (hW a).symm)
  letI : Fintype W.dualAnnihilator := Fintype.ofEquiv ↥A e
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  change Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) W.dualAnnihilator =
    Module.finrank (ZMod 2) (Monomial m r → ZMod 2) at hdim
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  change A.card = _
  rw [← Fintype.card_coe A, Fintype.card_congr e,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  congr 1
  change _ = _ - Module.finrank (ZMod 2) W
  omega

private theorem word_injective {m r : ℕ} (order : Fin (2^m) ≃ Point m) :
    Function.Injective (word (r := r) order) := by
  classical
  intro a b hab
  funext s
  induction s using (measure fun s : Monomial m r => s.val.card).wf.induction with
  | h s ih =>
    let x : Point m := fun j => if j ∈ s.val then 1 else 0
    have h := congrFun hab (order.symm x)
    simp only [word, order.apply_symm_apply] at h
    have hz : (∑ t, (a t - b t) * column x t) = 0 := by
      rw [← sub_eq_zero] at h
      simpa only [sub_mul, Finset.sum_sub_distrib] using h
    have hs : column x s = 1 :=
      Finset.prod_eq_one (fun j hj => if_pos hj)
    rw [Finset.sum_eq_single s] at hz
    · simpa only [hs, mul_one, sub_eq_zero] using hz
    · intro t _ hts
      by_cases hsub : t.val ⊆ s.val
      · have hlt : t.val.card < s.val.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub, fun heq => hts (Subtype.ext heq)⟩)
        rw [ih t hlt, sub_self, zero_mul]
      · have hc : column x t = 0 := by
          by_contra hne
          apply hsub
          intro j hj
          by_contra hjs
          exact hne (Finset.prod_eq_zero hj (if_neg hjs))
        rw [hc, mul_zero]
    · simp

theorem OMA.solution : type_of% @OMA.S_mo_389817.main := by
  intro m r order _
  classical
  let V := Monomial m r → ZMod 2
  let bad (e : Edge m) : Finset V := Finset.univ.filter
    (fun a => word order a e.val = 1 ∧ word order a (rightEnd e) = 1)
  have hmem (s : Finset (Edge m)) (S : Edge m → Finset V) (a : V) :
      a ∈ s.inf S ↔ ∀ e ∈ s, a ∈ S e := by
    rw [← Finset.singleton_subset_iff]
    change ({a} : Finset V) ≤ s.inf S ↔ _
    rw [Finset.le_inf_iff]
    exact forall₂_congr (fun _ _ => Finset.singleton_subset_iff)
  have hgood : ((Finset.univ : Finset V).filter (fun a => ∀ e : Edge m,
      ¬ (word order a e.val = 1 ∧ word order a (rightEnd e) = 1))) =
      (Finset.univ : Finset (Edge m)).inf (fun e => (bad e)ᶜ) := by
    ext a
    simp [hmem, bad]
  have hbad (edges : Finset (Edge m)) : (edges.inf bad).card =
      2 ^ (Fintype.card (Monomial m r) - endpointRank r order edges) := by
    rw [← endpoint_count order edges]
    congr 1
    ext a
    simp [hmem, bad]
  rw [code, Finset.filter_image, Finset.card_image_of_injective _ (word_injective order), hgood]
  rw [Finset.inclusion_exclusion_card_inf_compl, Finset.powerset_univ]
  simp only [hbad, Nat.cast_pow, Nat.cast_ofNat]
