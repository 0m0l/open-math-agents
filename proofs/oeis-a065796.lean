import OMAStatements.S_oeis_a065796

open OMA.S_oeis_a065796 in
theorem OMA.solution : type_of% @OMA.S_oeis_a065796.main := by
  have digits (l : List ℕ) : ((Nat.ofDigits 10 l : ℕ) : ZMod 11) = ↑(alternatingSum l) := by
    induction l <;> simp_all [Nat.ofDigits_cons, alternatingSum, sub_eq_add_neg,
      show (10 : ZMod 11) = -1 by decide]
  refine Set.infinite_of_forall_exists_gt fun z => ⟨11 * max z 0 + 2, ?_, by omega⟩
  intro n _ e
  have h := digits (Nat.digits 10 (n ^ 2))
  rw [Nat.ofDigits_digits, ← a, e] at h
  exact (by decide : ∀ x : ZMod 11, x ^ 2 ≠ 2) n (by simpa [show (11 : ZMod 11) = 0 by decide] using h)
