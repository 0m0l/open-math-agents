import OMAStatements.S_oeis_a243514
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_oeis_a243514

private def c (s : WordState) : ℕ := min s.1.val 4
private def v (s : WordState) : Prop := s.2.1 ≤ s.1 ∧ s.2.2 ≤ s.1 ∧ (s.1 = 0 ∨ s.2.1 ≠ s.2.2)
private instance (s : WordState) : Decidable (v s) := by unfold v; infer_instance
private def tb : ℕ → List ℕ | 0 => [0, 1] | 1 => [2] | 2 => [2, 3] | 3 => [3, 3, 4] | _ => [4, 4, 4, 4]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma z4 : ∀ s : WordState, v s → (allowed s).map (fun z => c (advance s z)) = tb (c s) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma z5 : ∀ s : WordState, v s → ∀ z : Fin 6, z ∈ allowed s → v (advance s z) := by decide

private def f : ℕ → ℕ → ℕ | 0, _ => 1 | k + 1, x => ((tb x).map (f k)).sum

private lemma z7 (k : ℕ) (s : WordState) (h : v s) : (suffixes s k).length = f k (c s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [suffixes, List.length_flatMap, List.length_map, f]; rw [← z4 s h, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun z hz => ih _ (z5 s h z hz))

private lemma z8 (k : ℕ) : f k 4 = 4 ^ k := by
  induction k with | zero => rfl | succ k ih =>
    change f k 4 + (f k 4 + (f k 4 + (f k 4 + 0))) = 4 ^ (k + 1); rw [ih, pow_succ]; omega

private lemma z9 (k : ℕ) : 2 * f k 3 = 4 ^ k + 2 ^ k := by
  induction k with | zero => rfl | succ k ih =>
    change 2 * (f k 3 + (f k 3 + (f k 4 + 0))) = 4 ^ (k + 1) + 2 ^ (k + 1); rw [z8, pow_succ, pow_succ]; omega

private lemma z10 (k : ℕ) : 6 * f k 2 = 2 + 3 * 2 ^ k + 4 ^ k := by
  induction k with | zero => rfl | succ k ih =>
    change 6 * (f k 2 + (f k 3 + 0)) = 2 + 3 * 2 ^ (k + 1) + 4 ^ (k + 1)
    have := z9 k; rw [pow_succ, pow_succ]; omega

private lemma z11 (n : ℕ) : 18 * f (n + 1) 0 = 26 + 9 * 2 ^ n + 4 ^ n + 6 * n := by
  induction n with | zero => rfl | succ k ih =>
    change 18 * (f (k + 1) 0 + (f k 2 + 0)) = 26 + 9 * 2 ^ (k + 1) + 4 ^ (k + 1) + 6 * (k + 1)
    have := z10 k; rw [pow_succ, pow_succ]; omega

private lemma z12 (n : ℕ) (hn : 1 ≤ n) : 18 * a n = 26 + 9 * 2 ^ n + 4 ^ n + 6 * n := by
  rw [a, if_neg (by omega), z7 _ _ (by decide)]; exact z11 n

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a243514.main := by
  refine ⟨?_, z12⟩
  have w1 : (1 - X : ℤ⟦X⟧) ^ 2 * (1 - 2 * X) * (1 - 4 * X) =
      1 - C 8 * X ^ 1 + C 21 * X ^ 2 - C 22 * X ^ 3 + C 8 * X ^ 4 := by norm_num; ring
  have w2 : (X : ℤ⟦X⟧) * (3 - 19 * X + 33 * X ^ 2 - 16 * X ^ 3) =
      C 3 * X ^ 1 - C 19 * X ^ 2 + C 33 * X ^ 3 - C 16 * X ^ 4 := by norm_num; ring
  rw [w1, w2]; ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul,
    coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  by_cases hn : n < 5
  · interval_cases n <;> norm_num [show a 0 = 0 by decide, show a 1 = 3 by decide,
      show a 2 = 5 by decide, show a 3 = 10 by decide, show a 4 = 25 by decide]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp (disch := omega) only [if_pos, if_neg]
  change (a (k + 4) : ℤ) - 8 * a (k + 3) + 21 * a (k + 2) - 22 * a (k + 1) + 8 * a k = _
  have := z12 k (by omega); have := z12 (k + 1) (by omega); have := z12 (k + 2) (by omega)
  have := z12 (k + 3) (by omega); have := z12 (k + 4) (by omega)
  simp only [pow_succ (2 : ℕ), pow_succ (4 : ℕ)] at *; omega
