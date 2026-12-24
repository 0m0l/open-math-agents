import OMAStatements.S_mo_423859
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem OMA.solution : type_of% @OMA.S_mo_423859.main := by
  intro d a
  constructor
  · rintro ⟨c,h⟩
    constructor
    · intro i hi
      rw [h i hi, h (d-i) (by omega)]
      rw [show d-(d-i) = i by omega, min_comm]
    · intro i hi
      rw [h i (by omega), h (i+1) (by omega), min_eq_left (by omega : i ≤ d-i),
        min_eq_left (by omega : i+1 ≤ d-(i+1)), Finset.sum_range_succ c (i+1)]
      omega
  · rintro ⟨symm, incr⟩
    let c : ℕ → ℕ := fun j => if j = 0 then a 0 else a j - a (j-1)
    refine ⟨c, ?_⟩
    have sum_counts (k : ℕ) (hk : 2*k ≤ d) :
        a k = ∑ j ∈ Finset.range (k+1), c j := by
      induction k with
      | zero => simp [c]
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih (by omega)]
        simp only [c, Nat.succ_ne_zero, if_false, Nat.add_one_sub_one]
        have := incr k hk
        omega
    intro i hi
    by_cases h : i ≤ d-i
    · rw [min_eq_left h]
      exact sum_counts i (by omega)
    · rw [min_eq_right (by omega), symm i hi]
      exact sum_counts (d-i) (by omega)


