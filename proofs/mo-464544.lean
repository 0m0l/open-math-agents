import OMAStatements.S_mo_464544

open OMA.S_mo_464544

theorem OMA.solution : type_of% @OMA.S_mo_464544.main := by
  classical
  have sep : ∀ {U : Type} (mem : U → U → Prop),
      Replacement mem → HasEmpty mem → Separation mem := by
    intro U mem rep empty a P
    by_cases h : ∃ x, mem x a ∧ P x
    · obtain ⟨z, hz⟩ := h
      let f : U → U := fun x => if P x then x else z
      obtain ⟨b, hb⟩ := rep a (fun x y => y = f x) (fun _ _ => existsUnique_eq)
      refine ⟨b, fun y => (hb y).trans ?_⟩
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hp : P x
        · simpa only [f, if_pos hp] using And.intro hx hp
        · simpa only [f, if_neg hp] using hz
      · rintro ⟨hy, hp⟩
        exact ⟨y, hy, (if_pos hp).symm⟩
    · obtain ⟨e, he⟩ := empty
      exact ⟨e, fun x => iff_of_false (he x) (fun hx => h ⟨x, hx⟩)⟩
  refine ⟨?_, sep, ?_⟩
  · intro U mem coll separation a φ total
    obtain ⟨c, hc⟩ := coll a φ (fun x hx => (total x hx).exists)
    obtain ⟨b, hb⟩ := separation c (fun y => ∃ x, mem x a ∧ φ x y)
    refine ⟨b, fun y => (hb y).trans ⟨And.right, fun hy => ⟨?_, hy⟩⟩⟩
    obtain ⟨x, hx, hxy⟩ := hy
    obtain ⟨z, hz, hxz⟩ := hc x hx
    exact (total x hx).unique hxz hxy ▸ hz
  · let mem : Bool → Bool → Prop := fun _ b => b = true
    have empty : HasEmpty mem := ⟨false, fun _ => Bool.false_ne_true⟩
    have failSep : ¬ Separation mem := by
      intro hs
      obtain ⟨b, hb⟩ := hs true (fun x => x = true)
      have ht : mem true b := (hb true).mpr ⟨rfl, rfl⟩
      exact Bool.false_ne_true ((hb false).mp ht).2
    refine ⟨Bool, mem, empty, ?_, failSep, fun rep => failSep (sep mem rep empty)⟩
    intro a φ total
    refine ⟨true, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := total x hx
    exact ⟨y, rfl, hy⟩
