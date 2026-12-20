import OMAStatements.S_oeis_a267854
import Mathlib

open OMA.S_oeis_a267854

set_option maxHeartbeats 4000000 in
lemma cell_iff : ∀ (t : ℕ) (i : ℤ), cell 230 t i = true ↔
    (-(t : ℤ) ≤ i ∧ i ≤ 0 ∧ (i = 0 ∨ (t % 2 = 0 ∧ (i + t) % 4 ≠ 1) ∨ (t % 2 = 1 ∧ (i + t) % 4 ≠ 3))) := by
  intro t
  induction t with
  | zero => intro i; simp [cell] <;> omega
  | succ t ih =>
    intro i
    have a1 := ih (i - 1)
    have a2 := ih i
    have a3 := ih (i + 1)
    rw [cell]
    cases h1 : cell 230 t (i - 1) <;> cases h2 : cell 230 t i <;> cases h3 : cell 230 t (i + 1) <;>
      simp [ruleOut, Nat.testBit, h1, h2, h3] at a1 a2 a3 ⊢ <;> push_cast <;> omega

lemma trunc (t : ℕ) : a t = ∑ j ∈ Finset.range (t + 1),
    if cell 230 t ((j : ℤ) - t) = true then (10 : ℤ) ^ (2 * t - j) else 0 := by
  unfold a
  exact (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j hj hj' => by
    simp only [Finset.mem_range] at hj hj'
    simp only [cell_iff]
    rw [if_neg (by omega)]).symm

set_option maxHeartbeats 4000000 in
lemma step (n : ℕ) : a (n + 2) = 10000 * a n +
    (if n % 4 = 3 then -8900 else if n % 4 = 0 then 100 else 1100) * 10 ^ n := by
  have hm : ∑ j ∈ Finset.range n, (if cell 230 (n + 2) ((j : ℤ) - ((n + 2 : ℕ) : ℤ)) = true then
      (10 : ℤ) ^ (2 * (n + 2) - j) else 0) = 10000 * ∑ j ∈ Finset.range n,
      (if cell 230 n ((j : ℤ) - n) = true then (10 : ℤ) ^ (2 * n - j) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [cell_iff]
    split_ifs <;> first | omega | (rw [show 2 * (n + 2) - j = 2 * n - j + 4 by omega, pow_add]; ring)
  rw [trunc (n + 2), trunc n, Finset.sum_range_add _ n 3, Finset.sum_range_succ _ n, hm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cell_iff, Nat.add_zero,
    show 2 * (n + 2) - n = n + 4 by omega, show 2 * (n + 2) - (n + 1) = n + 3 by omega,
    show 2 * (n + 2) - (n + 2) = n + 2 by omega, show 2 * n - n = n by omega]
  push_cast
  split_ifs <;> first | omega | ring

lemma rc (m : ℕ) : a (m + 6) = 10000 * a (m + 4) + 10000 * a (m + 2) - 100000000 * a m := by
  have h1 := step (m + 4)
  have h2 := step m
  rw [show (m + 4) % 4 = m % 4 by omega] at h1
  rw [show m + 6 = m + 4 + 2 from rfl, h1, h2]
  ring

open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]


open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267854.main := by
  have v : a 0 = 1 ∧ a 1 = 110 ∧ a 2 = 10100 ∧ a 3 = 1111000 ∧ a 4 = 101110000 ∧
      a 5 = 11101100000 := by decide +kernel
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := v
  have hr : ∀ m, (a (m + 6) : ℚ) = 10000 * a (m + 4) + 10000 * a (m + 2) - 100000000 * a m :=
    fun m => by exact_mod_cast rc m
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp only [show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 6 = m by omega]
    exact hr m
  · have hD : ((1 - 10 * X) * (1 + 10 * X) * (1 - 100 * X) * (1 + 100 * X) * (1 + 100 * X ^ 2) : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C (-10000) * PowerSeries.X ^ 2 + PowerSeries.C (-10000) * PowerSeries.X ^ 4 + PowerSeries.C 100000000 * PowerSeries.X ^ 6 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    have hN : (1 + 110 * X + 100 * X ^ 2 + 11000 * X ^ 3 + 100000 * X ^ 4 - 10000000 * X ^ 5 : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C 110 * PowerSeries.X ^ 1 + PowerSeries.C 100 * PowerSeries.X ^ 2 + PowerSeries.C 11000 * PowerSeries.X ^ 3 + PowerSeries.C 100000 * PowerSeries.X ^ 4 + PowerSeries.C (-10000000) * PowerSeries.X ^ 5 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases n.lt_or_ge 6 with h | h
    · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      simp [show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 6 = m by omega]
      linarith [hr m]
