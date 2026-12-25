import OMAStatements.S_mo_248923

/-!
Source: https://mathoverflow.net/questions/248923
Credit: @Kay0k1

Finite additive correlation underlying cancellation questions for the Moebius function: the square of every real partial sum splits into diagonal energy and twice the ordered off-diagonal correlations. No RH implication asserted.
-/

open OMA.S_mo_248923

theorem OMA.solution : type_of% @OMA.S_mo_248923.main := by
  intro f N
  induction N with
  | zero => simp
  | succ n ih =>
    have e : (∑ i ∈ Finset.range n, f i * f (i + (n-i))) = (∑ i ∈ Finset.range n, f i) * f n := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [Nat.add_sub_of_le (Finset.mem_range.mp hi).le]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, e]
    linear_combination ih
