import OMAStatements.S_oeis_a273849
import Mathlib

namespace A273849Aux
open OMA.S_oeis_a273849

-- Same argument as the merged proof (@justusklocke-cloud): explicit cell patterns for stages 0-4,
-- every cell ON from stage 5, then the cubic closed form by induction.
def p : ℕ → ℤ → ℤ → Bool
  | 0, i, j => decide (i = 0 ∧ j = 0)
  | 1, i, j => decide (¬(-1 ≤ i + j ∧ i + j ≤ 1 ∧ -1 ≤ i - j ∧ i - j ≤ 1))
  | 2, i, j => decide (¬((i = 1 ∨ i = -1) ∧ (j = 1 ∨ j = -1)))
  | 3, i, j => decide (¬((i = 0 ∧ (j = 1 ∨ j = -1)) ∨ (j = 0 ∧ (i = 1 ∨ i = -1))))
  | 4, i, j => decide (¬((i = 0 ∧ j = 0) ∨ ((i = 1 ∨ i = -1) ∧ (j = 1 ∨ j = -1))))
  | _ + 5, _, _ => true

set_option maxHeartbeats 1000000 in
lemma cP (t : ℕ) : ∀ i j, cell 969 t i j = p t i j := by
  induction t with
  | zero => intro i j; rfl
  | succ t ih =>
    intro i j
    simp only [cell, ih]
    clear ih
    cases h0 : p t i j <;> cases h1 : p t (i + 1) j <;> cases h2 : p t (i - 1) j <;>
      cases h3 : p t i (j + 1) <;> cases h4 : p t i (j - 1) <;> rcases t with _ | _ | _ | _ | _ | t <;>
      simp [p, Nat.testBit_eq_decide_div_mod_eq] at * <;> omega

lemma sm : a 0 = 1 ∧ a 1 = 5 ∧ a 2 = 26 ∧ a 3 = 71 ∧ a 4 = 147 := by
  simp only [a, onCount, cP]; decide +kernel

lemma aQ (n : ℕ) : (a (n + 4) : ℚ) =
    (4 * ((n : ℚ) + 4) ^ 3 + 12 * ((n : ℚ) + 4) ^ 2 + 11 * ((n : ℚ) + 4) - 51) / 3 := by
  induction n with
  | zero => norm_num [sm]
  | succ k ih =>
    rw [show k + 1 + 4 = k + 4 + 1 from rfl, a, Finset.sum_range_succ, ← a]
    simp [onCount, cP, p, ih]
    ring

end A273849Aux

open OMA.S_oeis_a273849 A273849Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a273849.main := by
  have h1 (n : ℕ) (hn : 4 ≤ n) :
      (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 12 * (n : ℚ) ^ 2 + 11 * (n : ℚ) - 51) / 3 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [aQ]; push_cast; ring
  refine ⟨h1, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp (disch := omega) [h1]; ring
  · rw [show (1 - X : ℚ⟦X⟧) ^ 4 = X ^ 0 - X ^ 1 * 4 + X ^ 2 * 6 - X ^ 3 * 4 + X ^ 4 by ring]
    ext n
    simp only [mul_add, mul_sub, ← mul_assoc, map_add, map_sub, ← map_ofNat C, coeff_mul_C,
      coeff_mul_X_pow', coeff_one, coeff_X, coeff_mk]
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp (disch := omega) [h1, sm] <;> ring
