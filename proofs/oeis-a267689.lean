import OMAStatements.S_oeis_a267689
import Mathlib

open OMA.S_oeis_a267689

set_option maxHeartbeats 4000000 in
lemma cell_iff : ∀ (t : ℕ) (i : ℤ), cell 199 t i = true ↔
    ((t = 0 ∧ i = 0) ∨ (1 ≤ t ∧ (i ≤ 0 ∨ (t : ℤ) < i ∨ (i % 2 = 0 ∧ i < t)))) := by
  intro t
  induction t with
  | zero => intro i; simp [cell] <;> omega
  | succ t ih =>
    intro i
    have a1 := ih (i - 1)
    have a2 := ih i
    have a3 := ih (i + 1)
    rw [cell]
    cases h1 : cell 199 t (i - 1) <;> cases h2 : cell 199 t i <;> cases h3 : cell 199 t (i + 1) <;>
      simp [ruleOut, Nat.testBit, h1, h2, h3] at a1 a2 a3 ⊢ <;> push_cast <;> omega

set_option maxHeartbeats 4000000 in
lemma step (n : ℕ) (hn : 1 ≤ n) :
    a (n + 2) = 4 * a n + 3 * 2 ^ (2 * n + 3) + 3 + (-1) ^ n := by
  have hm : ∑ j ∈ Finset.range (2 * n), (if cell 199 (n + 2) (((2 + j : ℕ) : ℤ) - ((n + 2 : ℕ) : ℤ)) = true then
      (2 : ℤ) ^ (2 * (n + 2) - (2 + j)) else 0) = 4 * ∑ j ∈ Finset.range (2 * n),
      (if cell 199 n ((j : ℤ) - n) = true then (2 : ℤ) ^ (2 * n - j) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [cell_iff]
    split_ifs <;> first | omega | (rw [show 2 * (n + 2) - (2 + j) = 2 * n - j + 2 by omega, pow_add]; ring)
  unfold a
  rw [show 2 * (n + 2) + 1 = 2 + ((2 * n + 1) + 2) by ring, Finset.sum_range_add _ 2,
    Finset.sum_range_add _ (2 * n + 1) 2, Finset.sum_range_succ _ (2 * n), Finset.sum_range_succ _ (2 * n), hm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cell_iff, Nat.add_zero, zero_add, Nat.sub_zero,
    show (n + 2 = 0) = False from eq_false (by omega), show (1 ≤ n + 2) = True from eq_true (by omega),
    show (n = 0) = False from eq_false (by omega), show (1 ≤ n) = True from eq_true hn, true_and, false_and, false_or,
    Nat.sub_self, show 2 * (n + 2) - 1 = 2 * n + 3 by omega, show 2 * (n + 2) - (2 + 2 * n) = 2 by omega,
    show 2 * (n + 2) - (2 + (2 * n + 1)) = 1 by omega, show 2 * (n + 2) - (2 + (2 * n + 1) + 1) = 0 by omega]
  push_cast
  rcases Nat.even_or_odd n with h | h <;> rw [h.neg_one_pow] <;> simp only [Nat.even_iff, Nat.odd_iff] at h <;>
    split_ifs <;> first | omega | ring

def F (n : ℕ) : ℤ := 6 * 2 ^ (2 * n) - 2 * 2 ^ n - 3 - (-1) ^ n

lemma aq (m : ℕ) : 3 * a (m + 1) = F (m + 1) ∧ 3 * a (m + 2) = F (m + 2) := by
  induction m with
  | zero => exact ⟨by decide +kernel, by decide +kernel⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [step (m + 1) (by omega)]
    simp only [F] at ih ⊢
    linear_combination 4 * ih.1

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267689.main := by
  have v : a 0 = 1 ∧ a 1 = 6 ∧ a 2 = 28 ∧ a 3 = 122 ∧ a 4 = 500 := by decide +kernel
  obtain ⟨v0, v1, v2, v3, v4⟩ := v
  have hr : ∀ m, (a (m + 5) : ℚ) = 6 * a (m + 4) - 7 * a (m + 3) - 6 * a (m + 2) + 8 * a (m + 1) :=
    fun m => by
    have f1 := (aq m).1
    have f2 := (aq m).2
    have f3 : 3 * a (m + 3) = F (m + 3) := (aq (m + 2)).1
    have f4 : 3 * a (m + 4) = F (m + 4) := (aq (m + 2)).2
    have f5 : 3 * a (m + 5) = F (m + 5) := (aq (m + 4)).1
    simp only [F] at f1 f2 f3 f4 f5
    have : 3 * (a (m + 5) - (6 * a (m + 4) - 7 * a (m + 3) - 6 * a (m + 2) + 8 * a (m + 1))) = 0 := by
      linear_combination f5 - 6 * f4 + 7 * f3 + 6 * f2 - 8 * f1
    exact_mod_cast (by omega : a (m + 5) = 6 * a (m + 4) - 7 * a (m + 3) - 6 * a (m + 2) + 8 * a (m + 1))
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
    exact hr m
  · have e : ((1 - X) * (1 + X) * (1 - 2 * X) * (1 - 4 * X) : ℚ⟦X⟧) =
        1 - X ^ 1 * C 6 + X ^ 2 * C 7 + X ^ 3 * C 6 - X ^ 4 * C 8 := by
      simp only [map_ofNat]; ring
    have f : ((1 + 2 * X) * (1 - 2 * X + 3 * X ^ 2 - 4 * X ^ 3) : ℚ⟦X⟧) =
        1 - X ^ 2 + C 2 * X ^ 3 - C 8 * X ^ 4 := by
      simp only [map_ofNat]; ring
    rw [e, f]
    ext n
    simp only [mul_add, mul_sub, ← mul_assoc, mul_one, map_add, map_sub, coeff_mul_C, coeff_C_mul,
      coeff_mul_X_pow', coeff_X_pow, coeff_mk, coeff_one]
    rcases n.lt_or_ge 5 with h | h
    · interval_cases n <;> simp [v0, v1, v2, v3, v4] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      simp (disch := omega) [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
        show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega] <;> linarith [hr m]
