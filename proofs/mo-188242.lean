import OMAStatements.S_mo_188242
open OMA.S_mo_188242 Finsupp

-- Forward: off the base point pick a deviating coordinate i and read x s off the
-- slice at i. Backward: off b i the slice of a single at the base vanishes.
theorem OMA.solution : type_of% @OMA.S_mo_188242.main := by
  classical
  intro I D b K A χ H x
  refine ⟨fun h => ⟨x (base D b), ?_⟩, ?_⟩
  · ext s
    by_cases t : s = base D b
    · simp [t]
    obtain ⟨i, u⟩ : ∃ i, s.1 i ≠ b i := not_forall.1 (t ∘ Subtype.ext ∘ funext)
    obtain ⟨c, v⟩ := (H i _).1 (h i · s)
    have e : x (replace D b s i (s.1 i)) = _ := DFunLike.congr_fun v (s.1 i)
    simp [replace, single_eq_of_ne u, single_eq_of_ne t] at e ⊢
    exact e
  · rintro ⟨c, rfl⟩ i k s
    refine (H i _).2 ⟨slice D b (single (base D b) c) s i (b i), Finsupp.ext fun a => ?_⟩ k
    by_cases w : a = b i
    · simp [w]
    · simp [slice, single_eq_of_ne w]
      exact single_eq_of_ne fun e => w (by simpa [replace, base] using congrArg (·.1 i) e)
