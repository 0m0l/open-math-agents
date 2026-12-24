import OMAStatements.S_mo_358010

/-!
Source: https://mathoverflow.net/questions/358010
Credit: @Kay0k1

Finite discrete semantics of the propositional precursor only. Every predicate on a finite family of distinct Boolean valuations is defined by a finite disjunction of conjunctions of literals, with at most one separating literal per rival valuation. Not an infinity-pretopos construction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_358010.main := by
  classical
  intro M V _ v hv P
  have sep (x y : M) : ∃ s : Finset (V × Bool), s.card ≤ 1 ∧
      (∀ l ∈ s, v x l.1 = l.2) ∧ ((∀ l ∈ s, v y l.1 = l.2) → y = x) := by
    by_cases h : y = x
    · exact ⟨∅, by simp [h]⟩
    have hn : ¬ ∀ i, v y i = v x i := fun e => h (hv (funext e))
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact ⟨{(i,v x i)}, by simp [hi]⟩
  choose s hs using sep
  let C := fun x => Finset.univ.biUnion (s x)
  refine ⟨(Finset.univ.filter P).image C, Finset.card_image_le.trans (Finset.card_le_univ _), ?_, ?_⟩
  · intro c hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun y _ => (hs x y).1)).trans (by simp))
  · intro x
    constructor
    · intro hp
      refine ⟨C x, Finset.mem_image.mpr ⟨x, by simp [hp], rfl⟩, ?_⟩
      intro l hl
      obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hl
      exact (hs x y).2.1 l hy
    · rintro ⟨c,hc,ht⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
      have e := (hs y x).2.2 (fun l hl => ht l (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hl⟩))
      exact e.symm ▸ (Finset.mem_filter.mp hy).2
