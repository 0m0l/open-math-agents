import OMAStatements.S_oeis_a267805
import Mathlib

open OMA.S_oeis_a267805 PowerSeries

set_option maxHeartbeats 4000000 in
lemma cell_iff : ∀ (t : ℕ) (i : ℤ), cell 214 t i = true ↔
    (-(t : ℤ) ≤ i ∧ i ≤ t ∧ ((t % 2 = 0 ∧ ((t : ℤ) - i) % 4 ≠ 3) ∨
      (t % 2 = 1 ∧ (i = t ∨ ((t : ℤ) - i) % 4 = 1 ∨ ((t : ℤ) - i) % 4 = 2)))) := by
  intro t
  induction t with
  | zero => intro i; simp [cell] <;> omega
  | succ t ih =>
    intro i
    have a1 := ih (i - 1)
    have a2 := ih i
    have a3 := ih (i + 1)
    rw [cell]
    cases h1 : cell 214 t (i - 1) <;> cases h2 : cell 214 t i <;> cases h3 : cell 214 t (i + 1) <;>
      simp [ruleOut, Nat.testBit, h1, h2, h3] at a1 a2 a3 ⊢ <;> push_cast <;> omega

set_option maxHeartbeats 4000000 in
lemma step (n : ℕ) : a (n + 2) = 16 * a n + (if n % 2 = 0 then 7 else -9) := by
  have hm : ∑ j ∈ Finset.range (2 * n), (if cell 214 (n + 2) ((j : ℤ) - ((n + 2 : ℕ) : ℤ)) = true then
      (2 : ℤ) ^ (2 * (n + 2) - j) else 0) = 16 * ∑ j ∈ Finset.range (2 * n),
      (if cell 214 n ((j : ℤ) - n) = true then (2 : ℤ) ^ (2 * n - j) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [cell_iff]
    split_ifs <;> first | omega | (rw [show 2 * (n + 2) - j = 2 * n - j + 4 by omega, pow_add]; ring)
  unfold a
  rw [show 2 * (n + 2) + 1 = 2 * n + 5 by ring, Finset.sum_range_add _ (2 * n), Finset.sum_range_add _ (2 * n) 1, hm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cell_iff, Nat.add_zero, zero_add, Nat.sub_self,
    show 2 * (n + 2) - 2 * n = 4 by omega, show 2 * (n + 2) - (2 * n + 1) = 3 by omega,
    show 2 * (n + 2) - (2 * n + 2) = 2 by omega, show 2 * (n + 2) - (2 * n + 3) = 1 by omega,
    show 2 * (n + 2) - (2 * n + 4) = 0 by omega]
  push_cast
  split_ifs <;> first | omega | ring

lemma rc (m : ℕ) : a (m + 4) = 17 * a (m + 2) - 16 * a m := by
  have h1 := step (m + 2)
  have h2 := step m
  rw [show (m + 2) % 2 = m % 2 by omega] at h1
  rw [show m + 4 = m + 2 + 2 from rfl, h1, h2]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a267805.main := by
  have v : a 0 = 1 ∧ a 1 = 7 ∧ a 2 = 23 ∧ a 3 = 103 := by decide +kernel
  obtain ⟨v0, v1, v2, v3⟩ := v
  have hr : ∀ m, (a (m + 4) : ℚ) = 17 * a (m + 2) - 16 * a m := fun m => by exact_mod_cast rc m
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega]
    exact hr m
  · have e : ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) : ℚ⟦X⟧) =
        1 - X ^ 2 * C 17 + X ^ 4 * C 16 := by
      simp only [map_ofNat]; ring
    have f : (1 + 7 * X + 6 * X ^ 2 - 16 * X ^ 3 : ℚ⟦X⟧) = 1 + C 7 * X ^ 1 + C 6 * X ^ 2 - C 16 * X ^ 3 := by
      simp only [map_ofNat]; ring
    rw [e, f]
    ext n
    simp only [mul_add, mul_sub, ← mul_assoc, mul_one, map_add, map_sub, coeff_mul_C, coeff_C_mul,
      coeff_mul_X_pow', coeff_X_pow, coeff_mk, coeff_one]
    rcases n.lt_or_ge 4 with h | h
    · interval_cases n <;> simp [v0, v1, v2, v3] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      simp (disch := omega) [show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega] <;>
        linarith [hr m]
