import OMAStatements.S_mo_383471

open OMA.S_mo_383471

theorem OMA.solution : type_of% @OMA.S_mo_383471.main := by
  intro M inst s a
  let f : ℕ → M := Nat.rec a (fun _ x => s x)
  refine ⟨FreeMonoid.lift f, ?_, ?_⟩
  · constructor
    · simpa only [FreeMonoid.lift_eval_of] using (show f 0 = a from rfl)
    · intro n
      simp only [FreeMonoid.lift_eval_of]
      rfl
  · intro h hh
    ext n
    simp only [FreeMonoid.lift_eval_of]
    induction n with
    | zero => exact hh.1
    | succ n ih =>
      rw [hh.2 n, ih]
