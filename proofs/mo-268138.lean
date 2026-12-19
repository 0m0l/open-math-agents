import OMAStatements.S_mo_268138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_268138.main := by
  intro a h0 hrec
  have ha : ∀ n, a n = (Nat.centralBinom n : ℚ) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
        rw [hrec n, ih, div_mul_eq_mul_div, div_eq_iff (by positivity)]
        rw [mul_comm (Nat.centralBinom (n+1) : ℚ)]
        exact_mod_cast (Nat.succ_mul_centralBinom_succ n).symm
  exact ⟨ha, fun n => ⟨Nat.centralBinom n, by simpa using ha n⟩⟩
