import OMAStatements.S_oeis_a375838

/-!
Mikhail Kurkov's array identity for A375838, with the recurrence of Rajesh
Kumar Mohapatra. The original Lean proof in #44635 identifies the Stirling
transform of a row prefix. Taking the row totals themselves as the input to
that transform gives their recurrence directly by cancellation at the diagonal.
-/

namespace Kurkov
open Finset OMA.S_oeis_a375838

private def rowPart (n k : ℕ) := ∑ i ∈ range k, R n i
private def total (n : ℕ) := rowPart n (n+1)

private lemma moment (k t : ℕ) :
    total (t+k) + rowPart (t+k) k =
      ∑ i ∈ range (k+1), (k+1).stirlingFirst (i+1) * total (t+i) := by
  induction k generalizing t with
  | zero => simp [rowPart, Nat.stirlingFirst_self]
  | succ k ih =>
    have step : rowPart (t+k+1) (k+1) =
        rowPart (t+k+1) k + (k+1) * (total (t+k) + rowPart (t+k) k) := by
      rw [rowPart, sum_range_succ, R, if_pos (by omega)]
      rfl
    have shifted := ih (t+1)
    rw [show t+1+k = t+k+1 by omega] at shifted
    simp_rw [Nat.stirlingFirst_succ_succ (k+1), Nat.add_mul ((k+1)*_), Nat.mul_assoc (k+1)]
    rw [sum_add_distrib, ← mul_sum,
      sum_range_succ (fun i => (k+1).stirlingFirst (i+1) * total (t+i)),
      sum_range_succ' (fun i => (k+1).stirlingFirst i * total (t+i))]
    simp only [Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self _),
      Nat.stirlingFirst_succ_zero, zero_mul, add_zero]
    rw [← Nat.add_assoc t k 1, step, ← add_assoc, shifted, ih t, add_comm]
    simp only [Nat.add_succ, Nat.succ_add]

private lemma total_eq (n : ℕ) : total n = a (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := moment n 0
    simp only [Nat.zero_add, sum_range_succ, Nat.stirlingFirst_self, one_mul] at h
    have diag : R n n = 1 := by cases n <;> simp [R]
    change rowPart n (n+1) = _
    rw [rowPart, sum_range_succ, diag, a,
      Fin.sum_univ_eq_sum_range (fun i => (n+1).stirlingFirst (i+1) * a (i+1))]
    have eqsum := sum_congr (s₁ := range n) rfl
      (fun i hi => congrArg ((n+1).stirlingFirst (i+1) * ·) (ih i (mem_range.mp hi)))
    rw [← eqsum]
    change rowPart n n + 1 = _
    omega

theorem result (n : ℕ) : R n 0 = a n := by
  cases n with
  | zero => simp [R, a]
  | succ n => simpa [R, total, rowPart] using total_eq n

end Kurkov

theorem OMA.solution : type_of% @OMA.S_oeis_a375838.main := Kurkov.result
