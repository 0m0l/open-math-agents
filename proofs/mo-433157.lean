import OMAStatements.S_mo_433157
import Mathlib.Order.Zorn

theorem OMA.solution : type_of% @OMA.S_mo_433157.main := by
  intro A inst htop
  let C := {s : Set A // IsChain (· ≤ ·) s ∧ s.IsWF}
  let R : C → C → Prop := fun s t =>
    s.val ⊆ t.val ∧ ∀ x ∈ s.val, ∀ y ∈ t.val, y < x → y ∈ s.val
  have tr : ∀ {s t u : C}, R s t → R t u → R s u := by
    intro s t u h k
    exact ⟨h.1.trans k.1, fun x hx y hy l =>
      h.2 x hx y (k.2 x (h.1 hx) y hy l) l⟩
  have bound : ∀ d : Set C, IsChain R d → ∃ u, ∀ s ∈ d, R s u := by
    intro d hd
    let U : Set A := {x | ∃ s ∈ d, x ∈ s.val}
    have cmp : ∀ s ∈ d, ∀ t ∈ d, R s t ∨ R t s := by
      intro s hs t ht
      by_cases e : s = t
      · subst t
        exact Or.inl ⟨Set.Subset.rfl, fun _ _ _ hy _ => hy⟩
      exact hd hs ht e
    have closed : ∀ s ∈ d, ∀ x ∈ s.val, ∀ y ∈ U, y < x → y ∈ s.val := by
      rintro s hs x hx y ⟨t, ht, hy⟩ l
      rcases cmp s hs t ht with h | h
      · exact h.2 x hx y hy l
      · exact h.1 hy
    have chain : IsChain (· ≤ ·) U := by
      rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩ ne
      rcases cmp s hs t ht with h | h
      · exact t.property.1 (h.1 hx) hy ne
      · exact s.property.1 hx (h.1 hy) ne
    have wf : U.IsWF := by
      let P : A → Prop := fun x => ∀ hx : x ∈ U,
        Acc (Subrel (· < ·) (· ∈ U)) ⟨x, hx⟩
      constructor
      rintro ⟨x, hx⟩
      obtain ⟨s, hs, hxs⟩ := show ∃ s ∈ d, x ∈ s.val from hx
      suffices P x from this hx
      refine Set.WellFoundedOn.induction (r := (· < ·)) s.property.2 hxs (P := P) ?_
      intro z hz ih hu
      constructor
      rintro ⟨y, hy⟩ l
      exact ih y (closed s hs z hz y hy l) l hy
    exact ⟨⟨U, chain, wf⟩, fun s hs =>
      ⟨fun _ hx => ⟨s, hs, hx⟩, closed s hs⟩⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded bound tr
  refine ⟨m.val, m.property.1, m.property.2, ?_⟩
  intro a ha
  apply htop
  refine ⟨a, fun b => ?_⟩
  have upper : ∀ x ∈ m.val, x ≤ a ⊔ b :=
    fun x hx => (ha x hx).trans le_sup_left
  let t : C := ⟨insert (a ⊔ b) m.val,
    m.property.1.insert (fun x hx _ => Or.inr (upper x hx)),
    Set.isWF_insert.mpr m.property.2⟩
  have ext : R m t := by
    refine ⟨Set.subset_insert _ _, ?_⟩
    intro x hx y hy l
    rcases Set.mem_insert_iff.mp hy with e | h
    · subst y
      exact (not_lt_of_ge (upper x hx) l).elim
    exact h
  exact le_sup_right.trans (ha _ ((hm t ext).1 (Set.mem_insert _ _)))
