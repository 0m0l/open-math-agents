import OMAStatements.S_mo_42484

open OMA.S_mo_42484

theorem OMA.solution : type_of% @OMA.S_mo_42484.main := by
  intro R _ f g n
  refine ⟨?_, ?_, ?_, ?_⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  · intro G h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← h n]
      ring
  · induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      rw [ih]
      ring
  · intro G h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, h n, ih, mul_assoc]
