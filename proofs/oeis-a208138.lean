import OMAStatements.S_oeis_a208138
import Mathlib

-- Same argument as the merged proof: the transfer recursion `tails_len` gives closed forms for the
-- nine row counts by induction, hence `4 a(n) = 9 n² (n+1)²`, and the series identity follows
-- coefficientwise.

namespace A208138Aux

open OMA.S_oeis_a208138

def R : List ℕ := [0, 4, 5, 8, 10, 12, 13, 14, 15]

lemma tails_len (rs : List ℕ) (h r : ℕ) :
    (tails rs (h + 1) r).length = ((below rs r).map fun s => (tails rs h s).length).sum := by
  simp [tails, List.length_flatMap]

lemma key (h : ℕ) :
    ((tails R h 0).length : ℤ) = 1 ∧
    ((tails R h 4).length : ℤ) = (h : ℤ) + 1 ∧
    ((tails R h 8).length : ℤ) = (h : ℤ) + 1 ∧
    2 * ((tails R h 5).length : ℤ) = ((h : ℤ) + 1) * ((h : ℤ) + 2) ∧
    2 * ((tails R h 10).length : ℤ) = ((h : ℤ) + 1) * ((h : ℤ) + 2) ∧
    ((tails R h 12).length : ℤ) = ((h : ℤ) + 1) ^ 2 ∧
    2 * ((tails R h 13).length : ℤ) = ((h : ℤ) + 1) ^ 2 * ((h : ℤ) + 2) ∧
    2 * ((tails R h 14).length : ℤ) = ((h : ℤ) + 1) ^ 2 * ((h : ℤ) + 2) ∧
    4 * ((tails R h 15).length : ℤ) = ((h : ℤ) + 1) ^ 2 * ((h : ℤ) + 2) ^ 2 := by
  induction h with
  | zero => norm_num [tails]
  | succ h ih =>
    simp only [tails_len, show below R 0 = [0] ∧ below R 4 = [0, 4] ∧ below R 5 = [0, 4, 5] ∧
      below R 8 = [0, 8] ∧ below R 10 = [0, 8, 10] ∧ below R 12 = [0, 4, 8, 12] ∧
      below R 13 = [0, 4, 5, 8, 12, 13] ∧ below R 14 = [0, 4, 8, 10, 12, 14] ∧
      below R 15 = [0, 4, 5, 8, 10, 12, 13, 14, 15] by decide +kernel]
    obtain ⟨h0, h4, h8, h5, h10, h12, h13, h14, h15⟩ := ih
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma a_formula (n : ℕ) : 4 * a n = 9 * (n : ℤ) ^ 2 * (1 + (n : ℤ)) ^ 2 := by
  cases n with
  | zero => rfl
  | succ h =>
    have := (key h).2.2.2.2.2.2.2.2
    simp only [a, gridCount, show rows 4 1 3 = R by decide +kernel, List.length_flatMap,
      List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [show R.length = 9 from rfl]; push_cast; linarith

open PowerSeries in
lemma coeff_term (f : ℕ → ℤ) (c : ℤ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end A208138Aux

open OMA.S_oeis_a208138 A208138Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a208138.main := by
  refine ⟨?_, a_formula⟩
  have hD : ((1 - X) ^ 5 : PowerSeries ℤ) = C 1 * X ^ 0 + C (-5) * X ^ 1 + C 10 * X ^ 2 +
      C (-10) * X ^ 3 + C 5 * X ^ 4 + C (-1) * X ^ 5 := by
    simp only [map_one, map_ofNat, map_neg]; ring
  have hN : (9 * X * (1 + 4 * X + X ^ 2) : PowerSeries ℤ) =
      C 9 * X ^ 1 + C 36 * X ^ 2 + C 9 * X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext n
  simp only [mul_add, map_add, coeff_term, coeff_C_mul_X_pow]
  have := a_formula 0; have := a_formula 1; have := a_formula 2; have := a_formula 3
  have := a_formula 4
  rcases n with _ | _ | _ | _ | _ | m <;> norm_num at * <;> try linarith
  have := a_formula m; have := a_formula (m + 1); have := a_formula (m + 2)
  have := a_formula (m + 3); have := a_formula (m + 4); have := a_formula (m + 5)
  push_cast at *
  linarith
