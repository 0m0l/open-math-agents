import OMAStatements.S_oeis_a266252
import Mathlib

namespace A266252Aux

set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a266252 in
lemma cell_iff : ∀ (t : ℕ) (i : ℤ), cell 9 t i = true ↔
    ((t < 4 → (t = 0 ∧ i = 0) ∨ (t = 1 ∧ (i < -1 ∨ 1 < i)) ∨ (t = 2 ∧ (i = 0 ∨ i = 2)) ∨
      (t = 3 ∧ (i < -1 ∨ 3 < i))) ∧
    (4 ≤ t → (t % 2 = 0 ∧ (i = t - 4 ∨ i = t - 3 ∨ i = t - 2 ∨ i = t)) ∨
      (t % 2 = 1 ∧ ¬(i = t - 6 ∨ i = t - 4 ∨ i = t - 3 ∨ i = t - 2 ∨ i = t - 1 ∨ i = t)))) := by
  intro t
  induction t with
  | zero => intro i; simp [cell]
  | succ t ih =>
    intro i
    have a1 := ih (i - 1)
    have a2 := ih i
    have a3 := ih (i + 1)
    rw [cell]
    cases h1 : cell 9 t (i - 1) <;> cases h2 : cell 9 t i <;> cases h3 : cell 9 t (i + 1) <;>
      simp [ruleOut, Nat.testBit, h1, h2, h3] at a1 a2 a3 ⊢ <;> omega

set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a266252 in
lemma oc (s : ℕ) : onCount 9 (s + 4) = if s % 2 = 0 then 4 else 2 * s + 3 := by
  unfold onCount
  rw [show 2 * (s + 4) + 1 = (2 * s + 2) + 7 from by omega, Finset.sum_range_add,
    Finset.sum_congr rfl (g := fun _ => if s % 2 = 0 then 0 else 1) fun j hj => by
      have := Finset.mem_range.1 hj
      simp only [cell_iff]
      split_ifs <;> omega]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cell_iff]
  split_ifs <;> simp <;> omega

open OMA.S_oeis_a266252 in
lemma aq (n : ℕ) (h : 3 ≤ n) : (a n : ℚ) = if n % 2 = 0 then (n : ℚ) ^ 2 / 2 + 5 * n / 2 - 2 else (n : ℚ) ^ 2 / 2 + 3 * n / 2 + 2 := by
  induction n, h using Nat.le_induction with
  | base => have : a 3 = 11 := by decide +kernel
            rw [this]; norm_num
  | succ n hn ih =>
    obtain ⟨s, rfl⟩ : ∃ s, n = s + 3 := ⟨n - 3, by omega⟩
    have e : a (s + 3 + 1) = a (s + 3) + (2 * ((s + 3 + 1 : ℕ) : ℤ) + 1 - onCount 9 (s + 3 + 1)) := by
      unfold a
      rw [Finset.sum_range_succ]
    rw [e, show s + 3 + 1 = s + 4 from rfl, oc]
    push_cast
    rw [ih]
    split_ifs <;> first | omega | (push_cast; ring)

open OMA.S_oeis_a266252 in
lemma ad (n : ℕ) (h : n < 3) : (a n : ℚ) = (([0, 3, 6] : List ℤ).getD n 0 : ℤ) := by
  have : a n = ([0, 3, 6] : List ℤ).getD n 0 := by interval_cases n <;> decide +kernel
  rw [this]

open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end A266252Aux

open OMA.S_oeis_a266252 A266252Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266252.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [aq n hn]
    rcases Nat.even_or_odd n with h | h
    · rw [if_pos (Nat.even_iff.mp h), h.neg_one_pow]
      ring
    · rw [if_neg (by have := Nat.odd_iff.mp h; omega), h.neg_one_pow]
      ring
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 8 := ⟨n - 8, by omega⟩
    rw [show j + 8 - 1 = j + 7 from by omega, show j + 8 - 2 = j + 6 from by omega, show j + 8 - 3 = j + 5 from by omega, show j + 8 - 4 = j + 4 from by omega, show j + 8 - 5 = j + 3 from by omega]
    simp only [aq _ (by omega : 3 ≤ j + 8), aq _ (by omega : 3 ≤ j + 7), aq _ (by omega : 3 ≤ j + 6), aq _ (by omega : 3 ≤ j + 5), aq _ (by omega : 3 ≤ j + 4), aq _ (by omega : 3 ≤ j + 3)]
    split_ifs <;> first | omega | (push_cast; ring)
  · have hD : (((1 - X) ^ 3 * (1 + X) ^ 2 : PowerSeries ℚ)) = C (1 : ℚ) * X ^ 0 + C (-1 : ℚ) * X ^ 1 + C (-2 : ℚ) * X ^ 2 + C (2 : ℚ) * X ^ 3 + C (1 : ℚ) * X ^ 4 + C (-1 : ℚ) * X ^ 5 := by
      simp only [map_one, map_ofNat, map_neg]
      ring
    have hN : (X * (3 + 3 * X - X ^ 2 - X ^ 3 - X ^ 4 + 2 * X ^ 5 - X ^ 6) : PowerSeries ℚ) = C (3 : ℚ) * X ^ 1 + C (3 : ℚ) * X ^ 2 + C (-1 : ℚ) * X ^ 3 + C (-1 : ℚ) * X ^ 4 + C (-1 : ℚ) * X ^ 5 + C (2 : ℚ) * X ^ 6 + C (-1 : ℚ) * X ^ 7 := by
      simp only [map_one, map_ofNat, map_neg]
      ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 9 with hs | hs
    · interval_cases n <;> norm_num [aq, ad]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      simp (disch := omega) [aq]
      split_ifs <;> first | omega | (push_cast; ring)
