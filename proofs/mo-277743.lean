import OMAStatements.S_mo_277743

namespace OMA.ExchangeCardinality

variable {X : Type} {cl : Set X → Set X}

private theorem replacement [DecidableEq X]
    (mono : ∀ A B, A ⊆ B → cl A ⊆ cl B)
    (exchange : ∀ (A : Set X) (a b : X),
      b ∈ cl (insert a A) → b ∉ cl A → a ∈ cl (insert b A))
    (I : Set X) (x : X) (hx : x ∉ cl I) (T : Finset X)
    (hT : x ∈ cl (I ∪ (T : Set X))) :
    ∃ y ∈ T, y ∈ cl (insert x I ∪ (T.erase y : Set X)) := by
  induction T using Finset.induction_on with
  | empty => exact (hx (by simpa using hT)).elim
  | @insert a T ha ih =>
    by_cases h : x ∈ cl (I ∪ (T : Set X))
    · obtain ⟨y, hy, hrepl⟩ := ih h
      refine ⟨y, Finset.mem_insert_of_mem hy, mono _ _ ?_ hrepl⟩
      intro z hz
      rcases hz with hz | hz
      · exact Or.inl hz
      · obtain ⟨hne, hzT⟩ := Finset.mem_erase.mp hz
        exact Or.inr (Finset.mem_erase.mpr ⟨hne, Finset.mem_insert_of_mem hzT⟩)
    · refine ⟨a, Finset.mem_insert_self a T, ?_⟩
      rw [Finset.erase_insert ha, Set.insert_union]
      apply exchange _ a x _ h
      simpa only [Finset.coe_insert, Set.union_insert] using hT

private theorem card_le_of_spans [DecidableEq X]
    (extensive : ∀ A, A ⊆ cl A)
    (mono : ∀ A B, A ⊆ B → cl A ⊆ cl B)
    (idem : ∀ A, cl (cl A) ⊆ cl A)
    (exchange : ∀ (A : Set X) (a b : X),
      b ∈ cl (insert a A) → b ∉ cl A → a ∈ cl (insert b A))
    (S T : Finset X) (I : Set X)
    (hind : ∀ x ∈ S, x ∉ cl (I ∪ ((S : Set X) \ {x})))
    (hspan : ∀ x, x ∈ cl (I ∪ (T : Set X))) : S.card ≤ T.card := by
  induction S using Finset.induction_on generalizing T I with
  | empty => simp
  | @insert x S hx ih =>
    have hxind := hind x (Finset.mem_insert_self x S)
    have hxI : x ∉ cl I := fun h =>
      hxind (mono _ _ (fun _ hz => Or.inl hz) h)
    obtain ⟨y, hy, hrepl⟩ := replacement mono exchange I x hxI T (hspan x)
    have hind' : ∀ z ∈ S, z ∉ cl (insert x I ∪ ((S : Set X) \ {z})) := by
      intro z hz h
      apply hind z (Finset.mem_insert_of_mem hz)
      refine mono _ _ ?_ h
      intro w hw
      rcases hw with hw | hw
      · rcases Set.mem_insert_iff.mp hw with heq | hw
        · subst w
          exact Or.inr ⟨Finset.mem_insert_self x S, fun he => hx ((Set.mem_singleton_iff.mp he) ▸ hz)⟩
        · exact Or.inl hw
      · exact Or.inr ⟨Finset.mem_insert_of_mem hw.1, hw.2⟩
    have hspan' : ∀ z, z ∈ cl (insert x I ∪ (T.erase y : Set X)) := by
      intro z
      apply idem
      refine mono _ _ ?_ (hspan z)
      intro w hw
      rcases hw with hw | hw
      · exact extensive _ (Or.inl (Set.mem_insert_of_mem x hw))
      · by_cases he : w = y
        · exact he.symm ▸ hrepl
        · exact extensive _ (Or.inr (Finset.mem_erase.mpr ⟨he, hw⟩))
    rw [Finset.card_insert_of_notMem hx, ← Finset.card_erase_add_one hy]
    exact Nat.succ_le_succ (ih (T.erase y) (insert x I) hind' hspan')

end OMA.ExchangeCardinality

theorem OMA.solution : type_of% @OMA.S_mo_277743.main := by
  classical
  intro X cl extensive mono idem exchange B₁ B₂ hind₁ hspan₁ hind₂ hspan₂
  apply Nat.le_antisymm
  · exact OMA.ExchangeCardinality.card_le_of_spans extensive mono idem exchange B₁ B₂ ∅
      (by simpa using hind₁) (by simpa using hspan₂)
  · exact OMA.ExchangeCardinality.card_le_of_spans extensive mono idem exchange B₂ B₁ ∅
      (by simpa using hind₂) (by simpa using hspan₁)
