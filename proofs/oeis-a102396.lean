import OMAStatements.S_oeis_a102396

open OMA.S_oeis_a102396

-- a n = J (weight n): binary recursion, unfolding both binaryRec steps with Nat.binaryRec_eq inside
-- simp_all, plus the step J (k+1) = 2 J k + 1 - 2 (k mod 2) proved by Nat.rec and omega.
theorem OMA.solution : type_of% @OMA.S_oeis_a102396.main := fun n => ⟨weight n,
  have : ∀ k, J (k + 1) = 2 * J k + 1 - 2 * (k % 2 : ℕ) :=
    Nat.rec rfl fun k ih => by rw [J, ih]; omega
  n.binaryRec rfl fun b n ih => by simp_all [a, weight, Nat.binaryRec_eq, apply_ite J]⟩
