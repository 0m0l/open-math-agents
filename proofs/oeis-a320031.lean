import OMAStatements.S_oeis_a320031
import Mathlib.Tactic

open OMA.S_oeis_a320031

theorem OMA.solution : type_of% @OMA.S_oeis_a320031.main := fun n k => by
  have zgt : ∀ n i : ℕ, n < i → a371898 n i = 0 := fun n => by
    induction n with
    | zero => intro i hi; cases i <;> [omega; rfl]
    | succ n ih => intro i hi; cases i with
      | zero => omega
      | succ i' => rw [a371898, ih i' (by omega), ih (i' + 1) (by omega)]; simp
  have succ_eq (m : ℕ) : a320031 (m + 1) k = 1 + k * (m + 1) * a320031 m k := by
    unfold a320031
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.factorial_zero, pow_zero, mul_one]
    rw [add_comm]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hch : Nat.choose (m + 1) (j + 1) * (j + 1) = (m + 1) * Nat.choose m j := by linarith [Nat.add_one_mul_choose_eq m j]
    rw [Nat.factorial_succ, pow_succ']; calc _ = (Nat.choose (m + 1) (j + 1) * (j + 1)) * j.factorial * (k * k ^ j) := by ring
      _ = ((m + 1) * Nat.choose m j) * j.factorial * (k * k ^ j) := by rw [hch]
      _ = k * (m + 1) * (Nat.choose m j * j.factorial * k ^ j) := by ring
  have esum : ∀ m : ℕ, a320031 m k = ∑ i ∈ Finset.range (m + 1), Nat.choose k i * a371898 m i := fun m => by
    induction m with
    | zero => simp [a320031, a371898]
    | succ m ih =>
      rw [succ_eq, ih, Finset.mul_sum]
      have hst (i : ℕ) : k * Nat.choose k i = (i + 1) * Nat.choose k (i + 1) + i * Nat.choose k i := by
        by_cases hik : i ≤ k
        · have := Nat.choose_succ_right_eq k i
          have : Nat.choose k i * (k - i) + i * Nat.choose k i = k * Nat.choose k i := by zify [hik]; ring
          linarith
        · simp [Nat.choose_eq_zero_of_lt (by omega : k < i), Nat.choose_eq_zero_of_lt (by omega : k < i + 1)]
      have hm : ∑ i ∈ Finset.range (m + 1), k * (m + 1) * (Nat.choose k i * a371898 m i) =
          (∑ i ∈ Finset.range (m + 1), (m + 1) * (i + 1) * Nat.choose k (i + 1) * a371898 m i) +
          (∑ i ∈ Finset.range (m + 1), (m + 1) * i * Nat.choose k i * a371898 m i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [show k * (m + 1) * (k.choose i * a371898 m i) = (m + 1) * (k * k.choose i) * a371898 m i by ring, hst]; ring
      have h2 : ∑ i ∈ Finset.range (m + 1), (m + 1) * i * Nat.choose k i * a371898 m i =
          ∑ i ∈ Finset.range (m + 1), (m + 1) * (i + 1) * Nat.choose k (i + 1) * a371898 m (i + 1) := by
        rw [Finset.sum_range_succ']; simp only [mul_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ, zgt m (m + 1) (by omega), mul_zero, add_zero]
      rw [hm, h2, ← Finset.sum_add_distrib, Finset.sum_range_succ' (fun i => k.choose i * a371898 (m + 1) i) (m + 1)]
      simp only [Nat.choose_zero_right, a371898, one_mul]; rw [add_comm 1]; congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
  rw [esum n]
  have ht : ∑ i ∈ Finset.range (n + 1), k.choose i * a371898 n i = ∑ i ∈ Finset.range (min k n + 1), k.choose i * a371898 n i :=
    (Finset.sum_subset (fun i hi => by rw [Finset.mem_range] at hi ⊢; omega) fun i hi hn => by
      rw [Finset.mem_range] at hi hn; simp [Nat.choose_eq_zero_of_lt (by omega : k < i)]).symm
  rw [ht]; push_cast; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hch : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) = (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ k)
  have h1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have h3 : ((k - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  field_simp; linear_combination (a371898 n i : ℚ) * hch
