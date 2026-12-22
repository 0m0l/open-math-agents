import OMAStatements.S_mo_471098

open OMA.S_mo_471098

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471098.main) := by
  intro h
  let e (j i : Fin 3) := decide (i = j)
  have he : ∀ j, e j ∈ SetA 3 0 := by
    simp only [SetA, cnt, e]
    decide
  obtain ⟨f, hb, hi, hf⟩ := h 3 0 (by decide) (by decide) (e 0) (he 0)
  have collide : ∀ b c : Fin 3 → Bool,
      b ∈ SetB 3 0 → c ∈ SetB 3 0 →
      (∀ j, e 1 j ≠ b j → e 1 j = e 0 j) →
      (∀ j, e 2 j ≠ c j → e 2 j = e 0 j) → ∀ i, b i = c i := by
    simp only [SetB, cnt, e]
    decide
  have hEq := funext (collide _ _ (hb _ (he 1)) (hb _ (he 2)) (hf _ (he 1)) (hf _ (he 2)))
  exact (by decide : e 1 1 ≠ e 2 1) (congrFun (hi (he 1) (he 2) hEq) 1)
