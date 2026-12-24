import OMAStatements.S_mo_385922

-- Part 1: c = id and d A = A ∪ not⁻¹' A, all fields in term mode.
-- Part 2: split on whether () ∈ C Unit ∅ and pull back along the constant maps Unit → α.
theorem OMA.solution : type_of% @OMA.S_mo_385922.main :=
  ⟨⟨id, fun A => A ∪ Bool.not ⁻¹' A, ⟨fun _ _ => id, fun _ _ => id, fun _ => rfl⟩,
    ⟨fun _ _ => .inl, fun _ _ h _ => .imp (h ·) (h ·), fun A => by ext; simp [or_comm]⟩,
    fun h => by simpa [Set.ext_iff] using congrFun h {true}, fun _ => rfl, fun _ => rfl, fun A h => by simp [h]⟩,
   fun C hc hn => (em' (() ∈ C _ ∅)).imp
    (fun hu α A => le_antisymm (fun x hx => not_not.1 fun ha => hu ((hc _).2.1 (fun _ => ha) ((hn _ _ (fun _ => x) A).ge hx))) ((hc _).1 A))
    (fun hu α A => top_unique fun x _ => (hn _ _ (fun _ => x) A).le ((hc _).2.1 bot_le hu))⟩
