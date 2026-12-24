import OMAStatements.S_oeis_a114534
import Mathlib

/-!
Rank of the Fibonacci matrix of A114534 is 2 for n ≥ 2.

Upper bound: by `Nat.fib_add`, F(m + j) = F(m) (F(j+1) - F(j)) + F(m+1) F(j), so M factors through
an n × 2 matrix. Lower bound: rows 0, 1 and columns 0, 1 give the minor -F(n) ≠ 0.
-/

open Nat Matrix OMA.S_oeis_a114534

theorem OMA.solution : type_of% @OMA.S_oeis_a114534.main := fun n hn => by
  refine le_antisymm ?_ ?_
  · rw [show M n = of (fun (i : Fin n) (k : Fin 2) => (fib (i * n + k) : ℚ)) *
      of fun (k : Fin 2) (j : Fin n) => if k = 0 then (fib (j + 1) - fib j : ℚ) else fib j by
      ext i ⟨_ | j, _⟩ <;> simp [M, mul_apply, ← add_assoc, fib_add, fib_add_two]]
    exact (rank_mul_le_left _ _).trans (rank_le_width _)
  · let r (k : Fin 2) : Fin n := ⟨k, k.2.trans_le hn⟩
    have := rank_submatrix_le (M n) r r
    rwa [rank_of_isUnit ((M n).submatrix r r) ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (by
      rw [det_fin_two]; simp [M, r]; omega))), Fintype.card_fin] at this
