import OMAStatements.S_mo_209808

open OMA.S_mo_209808

theorem OMA.solution : type_of% @OMA.S_mo_209808.main := by
  intro L M inst A M₀ hA hmin
  have collapse : ∀ a b : M, Relation.EqvGen (LascarArc (L := L) A) a b →
      SameTypeOver (L := L) (M₀ : Set M) a b := by
    intro a b h
    induction h with
    | rel x y h =>
      obtain ⟨N, hN, ht⟩ := h
      intro k φ c
      exact ht k φ (fun i => ⟨(c i).val, hmin N hN (c i).property⟩)
    | refl x => exact fun _ _ _ => Iff.rfl
    | symm x y _ ih => exact fun k φ c => (ih k φ c).symm
    | trans x y z _ _ ih₁ ih₂ => exact fun k φ c => (ih₁ k φ c).trans (ih₂ k φ c)
  constructor
  · exact fun a b => ⟨collapse a b, fun h => .rel a b ⟨M₀, hA, h⟩⟩
  · exact fun a b => ⟨fun h => ⟨M₀, hA, collapse a b h⟩, fun h => .rel a b h⟩
