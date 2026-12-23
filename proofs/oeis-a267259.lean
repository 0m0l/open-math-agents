import OMAStatements.S_oeis_a267259
import Mathlib

namespace A267259Aux

set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a267259 in
lemma cell_iff : ∀ (t : ℕ) (i : ℤ), cell 111 t i = true ↔
    ((t < 5 → (t = 0 ∧ i = 0) ∨ (t = 1 ∧ i ≠ 1) ∨ (t = 2 ∧ 0 ≤ i ∧ i ≤ 2) ∨ (t = 3 ∧ i ≠ 1 ∧ i ≠ 3) ∨
      (t = 4 ∧ 0 ≤ i ∧ i ≤ 4)) ∧
    (5 ≤ t → (t % 2 = 1 ∧ ¬(i = t - 4 ∨ i = t - 3 ∨ i = t - 2 ∨ i = t)) ∨
      (t % 2 = 0 ∧ (i = t - 6 ∨ (t - 4 ≤ i ∧ i ≤ t))))) := by
  intro t
  induction t with
  | zero => intro i; simp [cell]
  | succ t ih =>
    intro i
    have a1 := ih (i - 1)
    have a2 := ih i
    have a3 := ih (i + 1)
    rw [cell]
    cases h1 : cell 111 t (i - 1) <;> cases h2 : cell 111 t i <;> cases h3 : cell 111 t (i + 1) <;>
      simp [ruleOut, Nat.testBit, h1, h2, h3] at a1 a2 a3 ⊢ <;> omega

lemma outer (f : ℕ → ℕ) (c n : ℕ) (h : ∀ j < n, f j = c) : ∑ j ∈ Finset.range n, f j = n * c := by
  rw [Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.1 hj)]
  simp

set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a267259 in
lemma oc (s : ℕ) : onCount 111 (s + 5) = if s % 2 = 0 then 2 * s + 7 else 6 := by
  unfold onCount
  rw [show 2 * (s + 5) + 1 = (2 * s + 4) + 7 from by omega, Finset.sum_range_add,
    outer _ (if s % 2 = 0 then 1 else 0) (2 * s + 4) fun j hj => by
      simp only [cell_iff]
      split_ifs <;> omega]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cell_iff]
  split_ifs <;> omega

open OMA.S_oeis_a267259 in
lemma aq (n : ℕ) (h : 5 ≤ n) : (a n : ℚ) = if n % 2 = 0 then 6 else 2 * (n : ℚ) - 3 := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 5 := ⟨n - 5, by omega⟩
  unfold a
  rw [oc]
  push_cast
  split_ifs <;> first | omega | (push_cast; ring)

open OMA.S_oeis_a267259 in
lemma ad (n : ℕ) (h : n < 5) : (a n : ℚ) = ((([1, 2, 3, 5, 5] : List ℤ).getD n 0 : ℤ) : ℚ) := by
  have : a n = ([1, 2, 3, 5, 5] : List ℤ).getD n 0 := by interval_cases n <;> decide +kernel
  rw [this]


open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end A267259Aux

open OMA.S_oeis_a267259 A267259Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267259.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    rw [aq n hn]
    rcases Nat.even_or_odd n with h | h
    · rw [if_pos (Nat.even_iff.mp h), h.neg_one_pow]
      ring
    · rw [if_neg (by have := Nat.odd_iff.mp h; omega), h.neg_one_pow]
      ring
  · have hD : ((1 - X) ^ 2 * (1 + X) ^ 2 : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C (-2) * PowerSeries.X ^ 2 + PowerSeries.C 1 * PowerSeries.X ^ 4 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    have hN : (1 + 2 * X + X ^ 2 + X ^ 3 - X ^ 5 - X ^ 6 + 2 * X ^ 7 - X ^ 8 : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C 2 * PowerSeries.X ^ 1 + PowerSeries.C 1 * PowerSeries.X ^ 2 + PowerSeries.C 1 * PowerSeries.X ^ 3 + PowerSeries.C (-1) * PowerSeries.X ^ 5 + PowerSeries.C (-1) * PowerSeries.X ^ 6 + PowerSeries.C 2 * PowerSeries.X ^ 7 + PowerSeries.C (-1) * PowerSeries.X ^ 8 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 9 with hs | hs
    · interval_cases n <;> norm_num [aq, ad]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      simp (disch := omega) [aq]
      split_ifs <;> first | omega | (push_cast; ring)
