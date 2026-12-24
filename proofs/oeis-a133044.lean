import OMAStatements.S_oeis_a133044
import Mathlib.Tactic

namespace A133044P
open OMA.S_oeis_a133044 PowerSeries

private lemma hp (n : ℕ) : p (n + 3) = p n + p (n + 1) := rfl

private lemma area (n : ℕ) :
    a n = 2 * p n * (p (n + 2) - p n) - (p (n + 2) - p (n + 1)) ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [a, Finset.sum_range_succ, ← a, ih]
    simp only [Nat.add_assoc, Nat.reduceAdd, hp]
    ring

lemma rec (n : ℕ) (hn : 7 ≤ n) :
    a n = a (n - 1) + a (n - 2) + a (n - 3) - a (n - 4) + a (n - 5) - a (n - 6) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 7 ≤ n)
  simp only [Nat.reduceSubDiff, area, Nat.add_assoc, Nat.reduceAdd, hp]
  ring

lemma gf : mk (fun n => (a n : ℚ)) * ((X ^ 3 - X ^ 2 + 2 * X - 1) * (X ^ 3 - X - 1) : ℚ⟦X⟧) =
      X * (X ^ 3 + X + 1) := by
  set f : ℕ → ℚ := fun n => (a n : ℚ) with hf
  have key : mk f * ((X ^ 3 - X ^ 2 + 2 * X - 1) * (X ^ 3 - X - 1) : ℚ⟦X⟧) =
      mk f - mk f * X ^ 1 - mk f * X ^ 2 - mk f * X ^ 3
        + mk f * X ^ 4 - mk f * X ^ 5 + mk f * X ^ 6 := by ring
  rw [key, show (X * (X ^ 3 + X + 1) : ℚ⟦X⟧) = X ^ 1 + X ^ 2 + X ^ 4 by ring]
  ext n
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases hn : 7 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 7 ≤ n)
    have r := rec (m + 7) hn
    simp (disch := omega) only [hf, if_pos, if_neg]
    rw [r]
    push_cast
    ring
  · interval_cases n <;> norm_num [hf, a, p, Finset.sum_range_succ]

end A133044P

theorem OMA.solution : type_of% @OMA.S_oeis_a133044.main := ⟨A133044P.rec, A133044P.gf⟩
