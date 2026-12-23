import OMAStatements.S_oeis_a267802
import Mathlib

/-!
# oeis-a267802

Shortened from the previously accepted proof by removing declarations it does not use.
-/

namespace A267802Aux

open OMA.S_oeis_a267802 in
lemma cell_iff : ∀ (t : ℕ) (i : ℤ), cell 213 t i = true ↔
    (t = 0 ∧ i = 0) ∨ (t = 1 ∧ i ≠ -1) ∨ (2 ≤ t ∧ i ≠ t - 3 ∧ i ≠ t - 2) := by
  intro t
  induction t with
  | zero => intro i; simp [cell]
  | succ t ih =>
    intro i
    have a1 := ih (i - 1)
    have a2 := ih i
    have a3 := ih (i + 1)
    rw [cell]
    cases h1 : cell 213 t (i - 1) <;> cases h2 : cell 213 t i <;> cases h3 : cell 213 t (i + 1) <;>
      simp [ruleOut, Nat.testBit, h1, h2, h3] at a1 a2 a3 ⊢ <;> omega

lemma geom (n : ℕ) : (∑ j ∈ Finset.range (2 * n + 1), (2 : ℤ) ^ (2 * n - j)) = 2 ^ (2 * n + 1) - 1 := by
  have h : ∑ j ∈ Finset.range (2 * n + 1), (2 : ℤ) ^ (2 * n - j) =
      ∑ j ∈ Finset.range (2 * n + 1), 2 ^ j :=
    Finset.sum_range_reflect (fun j => (2 : ℤ) ^ j) (2 * n + 1)
  rw [h]
  have := geom_sum_mul (2 : ℤ) (2 * n + 1)
  linarith

open OMA.S_oeis_a267802 in
lemma aC (m : ℕ) : a (m + 2) = 2 ^ (2 * (m + 2) + 1) - 13 := by
  unfold a
  rw [show 2 * (m + 2) + 1 = 2 * m + 1 + 4 from by omega, Finset.sum_range_add,
    Finset.sum_congr rfl (g := fun j => 16 * (2 : ℤ) ^ (2 * m - j)) fun j hj => by
      have := Finset.mem_range.1 hj
      rw [if_pos ((cell_iff _ _).2 (by omega)), show 2 * (m + 2) - j = 4 + (2 * m - j) from by omega, pow_add]
      norm_num,
    ← Finset.mul_sum, geom]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [if_neg (by rw [cell_iff]; omega), if_neg (by rw [cell_iff]; omega),
    if_pos ((cell_iff _ _).2 (by omega)), if_pos ((cell_iff _ _).2 (by omega)),
    show 2 * (m + 2) - (2 * m + 1 + 2) = 1 from by omega,
    show 2 * (m + 2) - (2 * m + 1 + 3) = 0 from by omega]
  ring

open OMA.S_oeis_a267802 in
lemma aQ (n : ℕ) (h : 2 ≤ n) : (a n : ℚ) = (2 : ℚ) ^ (2 * n + 1) - 13 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact_mod_cast aC m

open OMA.S_oeis_a267802 in
lemma ad0 : a 0 = 1 := by decide +kernel

open OMA.S_oeis_a267802 in
lemma ad1 : a 1 = 3 := by decide +kernel

open OMA.S_oeis_a267802 in
lemma arec (j : ℕ) : (a (j + 4) : ℚ) = 5 * (a (j + 3) : ℚ) - 4 * (a (j + 2) : ℚ) := by
  rw [aQ (j + 4) (by omega), aQ (j + 3) (by omega), aQ (j + 2) (by omega)]
  ring

open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end A267802Aux

set_option maxHeartbeats 1600000 in
open OMA.S_oeis_a267802 A267802Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267802.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
    rw [show j + 4 - 1 = j + 3 from by omega, show j + 4 - 2 = j + 2 from by omega]
    exact arec j
  · have hD : (((1 - X) * (1 - 4 * X) : PowerSeries ℚ)) = C (1 : ℚ) * X ^ 0 + C (-5 : ℚ) * X ^ 1 + C (4 : ℚ) * X ^ 2 := by
      simp only [map_one, map_ofNat, map_neg]
      ring
    have hN : ((1 + 2 * X) * (1 - 4 * X + 16 * X ^ 2) : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C (-2 : ℚ) * X ^ 1 + C (8 : ℚ) * X ^ 2 + C (32 : ℚ) * X ^ 3 := by
      simp only [map_one, map_ofNat, map_neg]
      ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 4 with hs | hs
    · interval_cases n <;> norm_num [ad0, ad1, aQ]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      simp (disch := omega) [aQ]
      ring
  · intro n hn
    have h := aQ n hn
    linarith
