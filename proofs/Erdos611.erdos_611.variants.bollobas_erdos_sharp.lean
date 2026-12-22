import FormalConjectures.ErdosProblems.«611»

/-! A clique of leaves with private groups of non-neighbors for the centers. -/

open Finset SimpleGraph

theorem OMA.solution : type_of% @Erdos611.erdos_611.variants.bollobas_erdos_sharp := by
  classical
  intro m hm
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
  let e : Fin (d + 2) × Option (Fin (d + 1)) ≃ Fin ((d + 2) ^ 2) := Fintype.equivFinOfCardEq (by simp [pow_two])
  let part v := (e.symm v).1
  let leaf v := (e.symm v).2 ≠ none
  let center i := e (i, none)
  let G : SimpleGraph _ := fromRel fun x y => leaf x ∧ (leaf y ∨ part x ≠ part y)
  have adj x y : G.Adj x y ↔ x ≠ y ∧ ((leaf x ∧ leaf y) ∨ (part x ≠ part y ∧ (leaf x ∨ leaf y))) := by
    simp only [G, fromRel_adj]; grind
  have P i : part (center i) = i := by simp [part, center]
  have N i : ¬ leaf (center i) := by simp [leaf, center]
  have E v (hv : ¬ leaf v) : center (part v) = v :=
    e.symm.injective (by simpa [center, part, leaf, Prod.ext_iff, eq_comm] using hv)
  let leaves (I : Finset (Fin (d + 2))) := univ.filter fun x => part x ∈ I ∧ leaf x
  have lc I : #I * (d + 1) ≤ #(leaves I) := by
    simpa using card_le_card_of_injOn (s := I ×ˢ (univ : Finset (Fin (d + 1))))
      (fun p => e (p.1, some p.2)) (fun p hp => by simp_all [leaves, part, leaf])
      (fun p _ q _ h => by simpa [Prod.ext_iff] using e.injective h)
  let L := leaves univ
  let K i := insert (center i) (leaves (univ.erase i))
  have mL x : x ∈ L ↔ leaf x := by simp [L, leaves]
  have mK i x : x ∈ K i ↔ x = center i ∨ (part x ≠ i ∧ leaf x) := by
    simp [K, leaves]
  have hLc : (d + 2) * (d + 1) ≤ #L := by simpa using lc univ
  have hKc i : (d + 1) * (d + 1) + 1 ≤ #(K i) := by
    have h := lc (univ.erase i)
    rw [card_insert_of_notMem (by simp [leaves, N])]
    simp at h
    omega
  have cL : G.IsClique L := fun x hx y hy hne => by
    simp only [mem_coe, mL] at hx hy
    rw [adj]; grind
  have cK i : G.IsClique (K i) := fun x hx y hy hne => by
    simp only [mem_coe, mK] at hx hy
    have := P i; have := N i
    rw [adj]; grind
  have cs {S : Finset _} (hS : G.IsClique S) {i} (hi : center i ∈ S) : S ⊆ K i := fun x hx => by
    rw [mK]
    refine or_iff_not_imp_left.2 fun he => ?_
    have := (adj _ _).1 (hS hi hx (Ne.symm he))
    have := P i; have := N i
    grind
  have bL : G.IsBigMaximalClique L := by
    refine ⟨⟨cL, fun S hS hsub x hx => (mL x).2 (by_contra fun hn => ?_)⟩, by nlinarith⟩
    obtain ⟨i, rfl⟩ : ∃ i, x = center i := ⟨_, (E x hn).symm⟩
    have hy := hsub ((mL (e (i, some 0))).2 (by simp [leaf]))
    have := (adj _ _).1 (hS hx hy fun h => N i (by rw [h]; simp [leaf]))
    have := P i
    simp_all [part]
  have bK i : G.IsBigMaximalClique (K i) :=
    ⟨⟨cK i, fun S hS h => cs hS (h (mem_insert_self _ _))⟩, by have := hKc i; nlinarith⟩
  refine ⟨G, ?_, le_csInf ⟨_, univ, fun S hS => ?_, rfl⟩ ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    by_cases h : ∃ i, center i ∈ S
    · obtain ⟨i, hi⟩ := h
      have := cs hS.1 hi
      rw [this.antisymm (hS.2 (cK i) this)]
      have := hKc i
      rify at this
      push_cast
      nlinarith
    · have hsub : S ⊆ L := fun x hx => (mL x).2 (by_contra fun hn => h ⟨part x, by rwa [E x hn]⟩)
      rw [hsub.antisymm (hS.2 cL hsub)]
      rify at hLc
      push_cast
      nlinarith
  · exact (card_pos.1 (by have := hS.2; omega)).imp fun v hv => ⟨hv, mem_univ v⟩
  · rintro _ ⟨T, hT, rfl⟩
    by_contra! hs
    obtain ⟨v, hv, hvT⟩ := hT _ bL
    obtain ⟨w, hw, hwT⟩ := hT _ (bK (part v))
    obtain rfl := card_le_one_iff.1 (by omega : #T ≤ 1) hvT hwT
    rcases (mK _ _).1 hw with h | h
    · exact N _ (h ▸ (mL _).1 hv)
    · exact h.1 rfl
