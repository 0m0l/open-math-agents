import OMAStatements.S_oeis_a266616
import Mathlib

open OMA.S_oeis_a266616 PowerSeries

set_option maxHeartbeats 4000000 in
lemma cell_iff : ∀ (t : ℕ) (i : ℤ), cell 41 t i = true ↔
    ((t % 4 = 0 ∧ i = t) ∨ (t % 4 = 1 ∧ ¬ (t - 2 ≤ i ∧ i ≤ t)) ∨ (t % 4 = 2 ∧ (i = t - 2 ∨ i = t)) ∨
      (t % 4 = 3 ∧ ¬ (i = t - 4 ∨ i = t - 3 ∨ i = t - 1 ∨ i = t))) := by
  intro t
  induction t with
  | zero => intro i; simp [cell]
  | succ t ih =>
    intro i
    have a1 := ih (i - 1)
    have a2 := ih i
    have a3 := ih (i + 1)
    rw [cell]
    cases h1 : cell 41 t (i - 1) <;> cases h2 : cell 41 t i <;> cases h3 : cell 41 t (i + 1) <;>
      simp [ruleOut, Nat.testBit, h1, h2, h3] at a1 a2 a3 ⊢ <;> push_cast <;> omega

lemma outer (f : ℕ → ℕ) (c n : ℕ) (h : ∀ j < n, f j = c) : ∑ j ∈ Finset.range n, f j = n * c := by
  rw [Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.1 hj)]
  simp

set_option maxHeartbeats 4000000 in
lemma oc (m : ℕ) : onCount 41 (m + 2) = if m % 2 = 0 then (if m % 4 = 0 then 2 else 1) else
    (if m % 4 = 1 then 2 * m + 1 else 2 * m + 2) := by
  unfold onCount
  rw [show 2 * (m + 2) + 1 = 2 * m + 5 from by omega, Finset.sum_range_add,
    outer _ (if m % 2 = 0 then 0 else 1) (2 * m) fun j hj => by
      simp only [cell_iff]
      push_cast
      split_ifs <;> omega]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cell_iff]
  push_cast
  split_ifs <;> omega

lemma aq (m : ℕ) : a (m + 2) = 2 * (m + 2) + 1 - ((if m % 2 = 0 then (if m % 4 = 0 then 2 else 1) else
    (if m % 4 = 1 then 2 * m + 1 else 2 * m + 2) : ℕ) : ℤ) := by
  rw [← oc]; rfl

lemma rec' (m : ℕ) : a (m + 8) = a (m + 6) + a (m + 4) - a (m + 2) := by
  rw [aq (m + 6), aq (m + 4), aq (m + 2), aq m]
  split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a266616.main := by
  have v : a 0 = 0 ∧ a 1 = 3 ∧ a 2 = 3 ∧ a 3 = 4 ∧ a 4 = 8 ∧ a 5 = 3 ∧ a 6 = 11 ∧ a 7 = 4 := by
    decide +kernel
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := v
  have hr : ∀ m, (a (m + 6) : ℚ) = a (m + 4) + a (m + 2) - a m := fun m => by
    rcases m with _ | _ | m
    · simp [v0, v2, v4, v6] <;> norm_num
    · simp [v1, v3, v5, v7] <;> norm_num
    · exact_mod_cast rec' m
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp only [show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega,
      show m + 6 - 6 = m by omega, hr]
  · have e : ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2) : ℚ⟦X⟧) = 1 - X ^ 2 - X ^ 4 + X ^ 6 := by ring
    have f : (X * (3 + 3 * X + X ^ 2 + 5 * X ^ 3 - 4 * X ^ 4) : ℚ⟦X⟧) =
        C 3 * X ^ 1 + C 3 * X ^ 2 + X ^ 3 + C 5 * X ^ 4 - C 4 * X ^ 5 := by
      simp only [map_ofNat]; ring
    rw [e, f]
    ext n
    simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow,
      coeff_mk]
    rcases n.lt_or_ge 6 with h | h
    · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      simp (disch := omega) [show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega,
        show m + 6 - 6 = m by omega, hr]
      ring
