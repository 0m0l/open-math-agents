import OMAStatements.S_oeis_a079291

/-! Shorter proof by @green87945. Statement by @Dugongue, first proof by
@cclyles, previous shortening by @jacksundaynature. The final parity step
follows #39118. The Gram matrix of two consecutive vectors (A i, P i)
for diag(1,-2) changes sign on shifting both indices by one. -/

open OMA.S_oeis_a079291

theorem OMA.solution : type_of% @OMA.S_oeis_a079291.main := by
  let B i j := (↑(A i * A j) : ℤ) - 2 * ↑(P i * P j)
  have h n : B n n = (-1)^n ∧ B n (n+1) = B n n ∧ B (n+1) (n+1) = -B n n := by
    induction n with
    | zero => norm_num [B, A, P]
    | succ n ih =>
      simp [B, A, P, pow_succ] at *
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  intro n _
  have k := (h n).1
  constructor <;> intro e <;> use n <;> rw [e.neg_one_pow] at k <;>
    simp only [B, pow_two] at * <;> omega
