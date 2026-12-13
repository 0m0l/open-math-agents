import OMAStatements.S_mo_395525

/-!
Take the lexicographic order on one-line notation, lifted from `Lex (Fin n → Fin n)`.
Its strict order is by definition the lexicographic comparison. An ascending adjacent
swap agrees with `u` before position `i` and is larger at `i`. For `n = 4`, the
permutation `0 3 2 1` (three inversions) is below `1 0 2 3` (one inversion).
-/

theorem OMA.solution : type_of% @OMA.S_mo_395525.main :=
  ⟨fun _ => .lift' (toLex ⇑·) DFunLike.coe_injective, fun _ _ _ => .rfl,
   fun _ _ i _ _ _ => ⟨i, by simp; grind, by simpa⟩, .swap 1 3, .swap 0 1, ⟨0, by simp; decide⟩, by decide⟩
