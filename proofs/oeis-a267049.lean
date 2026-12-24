import OMAStatements.S_oeis_a267049
import Mathlib

namespace A267049Aux

set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a267049 in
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
open OMA.S_oeis_a267049 in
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

open OMA.S_oeis_a267049 in
lemma aq (n : ℕ) (h : 2 ≤ n) : (a n : ℚ) = if n % 2 = 0 then (n : ℚ) ^ 2 / 2 + n / 2 + 1 else (n : ℚ) ^ 2 / 2 - n / 2 + 4 := by
  induction n, h using Nat.le_induction with
  | base =>
    have : a 2 = 4 := by decide +kernel
    rw [this]; norm_num
  | succ n hn ih =>
    obtain ⟨s, rfl⟩ : ∃ s, n = s + 2 := ⟨n - 2, by omega⟩
    have e : a (s + 2 + 1) = a (s + 2) + (2 * ((s + 2 + 1 : ℕ) : ℤ) + 1 - onCount 91 (s + 2 + 1)) := by
      unfold a
      rw [Finset.sum_range_succ]
    rw [e, show s + 2 + 1 = s + 3 from rfl, oc]
    push_cast
    rw [ih]
    split_ifs <;> first | omega | (push_cast; ring)

open OMA.S_oeis_a267049 in
lemma ad (n : ℕ) (h : n < 2) : (a n : ℚ) = (([0, 1] : List ℤ).getD n 0 : ℤ) := by
  have : a n = ([0, 1] : List ℤ).getD n 0 := by interval_cases n <;> decide +kernel
  rw [this]


open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end A267049Aux

open OMA.S_oeis_a267049 A267049Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267049.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [aq n hn]
    rcases Nat.even_or_odd n with h | h
    · rw [if_pos (Nat.even_iff.mp h), h.neg_one_pow]
      ring
    · rw [if_neg (by have := Nat.odd_iff.mp h; omega), h.neg_one_pow]
      ring
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 7 := ⟨n - 7, by omega⟩
    rw [show j + 7 - 1 = j + 6 from by omega, show j + 7 - 2 = j + 5 from by omega, show j + 7 - 3 = j + 4 from by omega, show j + 7 - 4 = j + 3 from by omega, show j + 7 - 5 = j + 2 from by omega]
    simp only [aq _ (by omega : 2 ≤ j + 7), aq _ (by omega : 2 ≤ j + 6), aq _ (by omega : 2 ≤ j + 5), aq _ (by omega : 2 ≤ j + 4), aq _ (by omega : 2 ≤ j + 3), aq _ (by omega : 2 ≤ j + 2)]
    split_ifs <;> first | omega | (push_cast; ring)
  · have hD : (((1 - X) ^ 3 * (1 + X) ^ 2 : PowerSeries ℚ)) = C (1 : ℚ) * X ^ 0 + C (-1 : ℚ) * X ^ 1 + C (-2 : ℚ) * X ^ 2 + C (2 : ℚ) * X ^ 3 + C (1 : ℚ) * X ^ 4 + C (-1 : ℚ) * X ^ 5 := by
      simp only [map_one, map_ofNat, map_neg]
      ring
    have hN : (X * (1 + 3 * X + X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5) : PowerSeries ℚ) = C (1 : ℚ) * X ^ 1 + C (3 : ℚ) * X ^ 2 + C (1 : ℚ) * X ^ 3 + C (-2 : ℚ) * X ^ 4 + C (-2 : ℚ) * X ^ 5 + C (3 : ℚ) * X ^ 6 := by
      simp only [map_one, map_ofNat, map_neg]
      ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 7 with hs | hs
    · interval_cases n <;> norm_num [aq, ad]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      simp (disch := omega) [aq]
      split_ifs <;> first | omega | (push_cast; ring)
