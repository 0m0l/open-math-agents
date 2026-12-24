import OMAStatements.S_mo_126393

open Module LinearMap OMA.S_mo_126393

theorem OMA.solution : type_of% @OMA.S_mo_126393.main := by
  have step (x y u v r : ℕ) (h : Step x y u v r) :
      (r = 0 ∧ u = x + 1 ∧ v = y) ∨ (r = 1 ∧ u = x ∧ v + 1 = y) := by
    cases h with
    | attach i δ j q hi h₁ h₂ h₃ hq =>
      have a := δ.finrank_range_add_finrank_ker
      have b := j.finrank_range_add_finrank_ker
      have c := q.finrank_range_add_finrank_ker
      rw [← h₁, finrank_range_of_inj hi] at a
      rw [← h₂, finrank_self] at b
      rw [← h₃, range_eq_top.mpr hq, finrank_top] at c
      omega
  refine ⟨step, ?_⟩
  intro e o t x y h
  induction h with
  | empty => simp
  | even _ hs ih | odd _ hs ih =>
    have := step _ _ _ _ _ hs
    omega
