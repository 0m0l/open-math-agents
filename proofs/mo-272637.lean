import OMAStatements.S_mo_272637

open OMA.S_mo_272637

-- Coordinates of x in the basis V decide array membership (key); the counterexample is the pair (0,1), whose row index is 0.
theorem OMA.solution : type_of% @OMA.S_mo_272637.main := by
  refine ⟨fun L V => ?_, fun C D _ _ => ⟨0, 3, 3, 0, 1, by simp +contextual [smooth, normForm, isCoprime_one_right, Nat.le_of_dvd]⟩⟩
  have key c d (x : L) : point L V c d = x ↔ V.repr x 0 = c ∧ V.repr x 1 = d :=
    ⟨fun h => by obtain rfl : c • V 0 + d • V 1 = x := Subtype.ext h; simp,
      fun ⟨h, k⟩ => h ▸ k ▸ congrArg Subtype.val ((Fin.sum_univ_two _).symm.trans (V.sum_repr x))⟩
  refine ⟨fun c d => (c • V 0 + d • V 1).2, fun T hT => ?_, by intros; simp [array, key]; omega⟩
  let N := T.sup fun x => (V.repr x 0).natAbs + (V.repr x 1).natAbs
  refine ⟨N + 2, N + 1, by omega, by omega, fun x hx => ?_⟩
  have : _ ≤ N := T.le_sup hx
  simp [array, key, hT x hx]
  omega
