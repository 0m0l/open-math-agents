import OMAStatements.S_oeis_a134347

open Finset OMA.S_oeis_a134347

private lemma binomial (x : ℤ) (m : ℕ) :
    ∑ t ∈ range (m + 1), (-1 : ℤ) ^ (m - t) * (m.choose t : ℤ) * x ^ t = (x - 1) ^ m := by
  rw [sub_eq_add_neg, add_pow]
  exact sum_congr rfl fun _ _ => by ring

theorem OMA.solution : type_of% @OMA.S_oeis_a134347.main := by
  intro n k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  let f (j : ℕ) := (-1 : ℤ) ^ (k + m - j) * ((k + m).choose j : ℤ) * A134346 j k
  change ∑ j ∈ range (k + m + 1), f j = _
  have zero : ∑ j ∈ range k, f j = 0 := by
    exact sum_eq_zero fun j hj => by simp [f, A134346, Nat.choose_eq_zero_of_lt (mem_range.mp hj)]
  rw [← sum_range_add_sum_Ico _ (show k ≤ k + m + 1 by omega), zero, zero_add,
    sum_Ico_eq_sum_range, show k + m + 1 - k = m + 1 by omega]
  have term (t : ℕ) :
      f (k + t) = ((k + m).choose k : ℤ) *
        (2 ^ (k + 1) * ((-1) ^ (m - t) * (m.choose t : ℤ) * 2 ^ t) -
          (-1) ^ (m - t) * (m.choose t : ℤ) * 1 ^ t) := by
    have h := Nat.choose_mul (n := k + m) (k := k + t) (s := k) (by omega)
    simp only [Nat.add_sub_cancel_left] at h
    have h' : ((k + m).choose (k + t) : ℤ) * ((k + t).choose k : ℤ) =
        ((k + m).choose k : ℤ) * (m.choose t : ℤ) := by exact_mod_cast h
    simp only [f, A134346, show k + m - (k + t) = m - t by omega, pow_add, one_pow]
    linear_combination (-1 : ℤ) ^ (m - t) * (2 ^ k * 2 ^ t * 2 - 1) * h'
  simp only [term, ← mul_sum, sum_sub_distrib, binomial]
  norm_num
  cases m with
  | zero => simp
  | succ m => simp [mul_comm]
