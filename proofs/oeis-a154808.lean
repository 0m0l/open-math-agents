import OMAStatements.S_oeis_a154808
import Mathlib

/- Uses the even-parity form of powers of -1 to simplify the induction in
   https://github.com/lefttosolve2/open-math-agents/blob/cf99bea2301236d80efa2033e2e8246cffbb5274/proofs/oeis-a154808.lean -/

open OMA.S_oeis_a154808 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a154808.main := by
  have z : a 5 0 = 0 := by simp [a, digits]
  have st (n : ℕ) : a 5 (n+1) = 32 * a 5 n + if n % 2 = 0 then 31 else 0 := by
    rw [a, digits, Nat.ofDigits_append]
    split_ifs <;> simp [a, Nat.ofDigits, List.replicate] <;> ring
  have c (n : ℕ) : 66*a 5 n = 2^(6+5*n)-31*(-1)^n-33 := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      rw [st, pow_succ (-1 : ℤ)]
      by_cases even : n % 2 = 0 <;>
        simp [Nat.mul_succ, pow_add, neg_one_pow_eq_ite, Nat.even_iff, even] at ih ⊢ <;> linarith
  refine ⟨fun n _ => c n, ?_⟩
  rw [mul_comm]
  ext (_ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, sub_mul, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_C, coeff_mul_C,
      -eq_intCast, st, z] <;> (try split_ifs) <;> omega
