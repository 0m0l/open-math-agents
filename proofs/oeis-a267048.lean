import OMAStatements.S_oeis_a267048
import Mathlib

open OMA.S_oeis_a267048 PowerSeries

set_option maxHeartbeats 4000000 in
lemma cell_iff : ∀ (t : ℕ) (i : ℤ), cell 91 t i = true ↔
    ((t < 3 → (t = 0 ∧ i = 0) ∨ (t = 1 ∧ i ≠ 0) ∨ (t = 2 ∧ (i = -1 ∨ i = 1))) ∧
    (3 ≤ t → (t % 2 = 1 ∧ (i < -1 ∨ 1 < i)) ∨ (t % 2 = 0 ∧ -2 ≤ i ∧ i ≤ 2))) := by
  intro t
  induction t with
  | zero => intro i; simp [cell]
  | succ t ih =>
    intro i
    have a1 := ih (i - 1)
    have a2 := ih i
    have a3 := ih (i + 1)
    rw [cell]
    cases h1 : cell 91 t (i - 1) <;> cases h2 : cell 91 t i <;> cases h3 : cell 91 t (i + 1) <;>
      simp [ruleOut, Nat.testBit, h1, h2, h3] at a1 a2 a3 ⊢ <;> omega

lemma outer (f : ℕ → ℕ) (c n : ℕ) (h : ∀ j < n, f j = c) : ∑ j ∈ Finset.range n, f j = n * c := by
  rw [Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.1 hj)]
  simp

set_option maxHeartbeats 4000000 in
lemma oc (s : ℕ) : onCount 91 (s + 3) = if s % 2 = 0 then 2 * s + 4 else 5 := by
  unfold onCount
  rw [show 2 * (s + 3) + 1 = (s + 1) + 5 + (s + 1) from by omega, Finset.sum_range_add, Finset.sum_range_add,
    outer _ (if s % 2 = 0 then 1 else 0) (s + 1) fun j hj => by
      simp only [cell_iff]
      split_ifs <;> omega,
    outer _ (if s % 2 = 0 then 1 else 0) (s + 1) fun j hj => by
      simp only [cell_iff]
      split_ifs <;> omega]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cell_iff]
  split_ifs <;> omega

lemma sg (n : ℕ) : (-1 : ℚ) ^ n = if n % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd n with h | h
  · simp [h.neg_one_pow, Nat.even_iff.mp h]
  · simp [h.neg_one_pow, Nat.odd_iff.mp h]

lemma cf (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℚ) = (2 * (-1 : ℚ) ^ n * n + 2 * n - 7 * (-1 : ℚ) ^ n - 1) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have : a (m + 3) = 2 * ((m + 3 : ℕ) : ℤ) + 1 - ((if m % 2 = 0 then 2 * m + 4 else 5 : ℕ) : ℤ) := by
    rw [← oc]; rfl
  rw [this, sg]
  push_cast
  split_ifs <;> first | omega | (push_cast; ring)

theorem OMA.solution : type_of% @OMA.S_oeis_a267048.main := by
  have v : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 3 ∧ a 4 = 4 ∧ a 5 = 3 ∧ a 6 = 8 := by
    decide +kernel
  obtain ⟨v0, v1, v2, v3, v4, v5, v6⟩ := v
  have hr : ∀ m, (a (m + 7) : ℚ) = 2 * a (m + 5) - a (m + 3) := fun m => by
    rw [cf _ (by omega), cf _ (by omega), cf _ (by omega)]
    push_cast
    ring
  refine ⟨cf, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    simp only [show m + 7 - 2 = m + 5 by omega, show m + 7 - 4 = m + 3 by omega, hr]
  · have e : ((1 - X) ^ 2 * (1 + X) ^ 2 : ℚ⟦X⟧) = 1 - X ^ 2 - X ^ 2 + X ^ 4 := by ring
    have f : (X * (1 + 3 * X + X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5) : ℚ⟦X⟧) =
        X ^ 1 + C 3 * X ^ 2 + X ^ 3 - C 2 * X ^ 4 - C 2 * X ^ 5 + C 3 * X ^ 6 := by
      simp only [map_ofNat]; ring
    rw [e, f]
    ext n
    simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow,
      coeff_mk, coeff_one]
    rcases n.lt_or_ge 7 with h | h
    · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      simp (disch := omega) [show m + 7 - 2 = m + 5 by omega, show m + 7 - 4 = m + 3 by omega] <;>
        linarith [hr m]
