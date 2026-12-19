import OMAStatements.S_oeis_a187607
import Mathlib
open OMA.S_oeis_a187607
namespace OMA.S_oeis_a187607
lemma a_poly' (n : ℕ) (h : 4 ≤ n) : (a n : ℚ) = 16 * (n : ℚ) ^ 2 - 80 * n + 100 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp [a, moves, placements, starts, Int.card_Icc]
  have e1 : ((k : ℤ) + 4 + -2).toNat = k + 2 := by omega
  have e2 : ((k : ℤ) + 4 - 1 + -1).toNat = k + 2 := by omega
  have e3 : ((k : ℤ) + 4 - 1 - 2 + 1).toNat = k + 2 := by omega
  have e4 : ((k : ℤ) + 4 - 1 - 4 + 1).toNat = k := by omega
  simp only [e1, e2, e3, e4]
  push_cast
  ring
lemma a_small : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 9 ∧ a 4 = 36 ∧ a 5 = 100 ∧ a 6 = 196 := by
  simp [a, moves, placements, starts, Int.card_Icc]
section
open PowerSeries
lemma gf3 (b : ℕ → ℚ) (n : ℕ) : coeff n (mk b * (1 - X) ^ 3) =
    b n - 3 * (if 1 ≤ n then b (n - 1) else 0) + 3 * (if 2 ≤ n then b (n - 2) else 0)
      - (if 3 ≤ n then b (n - 3) else 0) := by
  have : (1 - X : ℚ⟦X⟧) ^ 3 = 1 - C 3 * X ^ 1 + C 3 * X ^ 2 - X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [this]
  simp only [mul_sub, mul_add, map_sub, map_add, mul_one]
  rw [show mk b * (C 3 * X ^ 1) = C 3 * (mk b * X ^ 1) by ring, show mk b * (C 3 * X ^ 2) = C 3 * (mk b * X ^ 2) by ring]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
lemma rhs_coeff (n : ℕ) : coeff n ((X : ℚ⟦X⟧) ^ 3 * (9 + 9 * X + 19 * X ^ 2 - 5 * X ^ 3)) =
    (if n = 3 then 9 else 0) + (if n = 4 then 9 else 0) + (if n = 5 then 19 else 0) - (if n = 6 then 5 else 0) := by
  have : (X : ℚ⟦X⟧) ^ 3 * (9 + 9 * X + 19 * X ^ 2 - 5 * X ^ 3) =
      C 9 * X ^ 3 + C 9 * X ^ 4 + C 19 * X ^ 5 - C 5 * X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [this]
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow]
  simp
end
lemma a_rec (k : ℕ) : (a (k + 7) : ℚ) = 3 * (a (k + 6) : ℚ) - 3 * (a (k + 5) : ℚ) + (a (k + 4) : ℚ) := by
  have h0 := a_poly' (k + 7) (by omega)
  have h1 := a_poly' (k + 6) (by omega)
  have h2 := a_poly' (k + 5) (by omega)
  have h3 := a_poly' (k + 4) (by omega)
  push_cast at *
  linarith
end OMA.S_oeis_a187607
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a187607.main := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := a_small
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact a_poly' n (by omega)
  · intro X
    ext n
    rw [gf3, rhs_coeff]
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n <;> norm_num [s0, s1, s2, s3, s4, s5, s6]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      simp
      rw [a_rec k]
      ring
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 7 ≤ n)
    exact a_rec k
