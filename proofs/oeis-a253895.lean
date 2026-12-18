import OMAStatements.S_oeis_a253895
import Mathlib

-- Same argument as the merged proof by @Genbox (#45742): closed forms for b and 4a, then coefficients.
namespace OMA.S_oeis_a253895
open PowerSeries

lemma hb (n : ℕ) (h : 10 ≤ n) : b n = 4 * n - 7 + n % 4 / 2 := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [b]; unfold d; split_ifs <;> omega

lemma cl (n : ℕ) (h : 9 ≤ n) : 4 * (a n : ℤ) = 8 * n ^ 2 - 18 * n - 4 +
    if n % 4 = 3 then 2 else if n % 4 = 1 then -2 else 0 := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have := hb (n + 1) (by omega)
    have : ((n : ℤ) + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    simp only [a]; push_cast
    split_ifs at ih ⊢ <;> omega

lemma part1 (n : ℕ) (hn : 8 < n) : (a n : ℂ) = (-4 - Complex.I * (-Complex.I) ^ n + Complex.I * Complex.I ^ n -
      18 * (n : ℂ) + 8 * (n : ℂ) ^ 2) / 4 := by
  have h := congrArg (Int.cast : ℤ → ℂ) (cl n hn)
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r := ⟨n / 4, n % 4, by omega, by omega⟩
  interval_cases r <;> simp [Nat.add_mod, pow_mul, pow_succ] at h ⊢ <;> linear_combination h / 4

lemma part2 : mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X ^ 2 + 1)) =
      -X * (X ^ 12 - 2 * X ^ 10 - X ^ 8 + 2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X ^ 2 + 1) := by
  rw [show ((X - 1) ^ 3 * (X ^ 2 + 1) : ℤ⟦X⟧) = X ^ 5 + X ^ 3 + X ^ 3 + X ^ 3 + X ^ 3 + X ^ 1 + X ^ 1 + X ^ 1 -
    (X ^ 4 + X ^ 4 + X ^ 4 + X ^ 2 + X ^ 2 + X ^ 2 + X ^ 2 + X ^ 0) by ring, show (-X * (X ^ 12 - 2 * X ^ 10 - X ^ 8 +
    2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X ^ 2 + 1) : ℤ⟦X⟧) = X ^ 11 + X ^ 11 + X ^ 9 - (X ^ 13 + X ^ 7 +
    X ^ 7 + X ^ 6 + X ^ 6 + X ^ 5 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 3 + X ^ 1) by ring]
  ext n
  simp only [mul_add, mul_sub, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 14 with h | h
  · interval_cases n <;> simp [a, b, d]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    have h0 := cl (m + 9) (by omega); have h1 := cl (m + 10) (by omega); have h2 := cl (m + 11) (by omega)
    have h3 := cl (m + 12) (by omega); have h4 := cl (m + 13) (by omega); have h5 := cl (m + 14) (by omega)
    push_cast at h0 h1 h2 h3 h4 h5
    rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;>
      simp [Nat.add_mod, h] at h0 h1 h2 h3 h4 h5 ⊢ <;> linarith

end OMA.S_oeis_a253895

theorem OMA.solution : type_of% @OMA.S_oeis_a253895.main :=
  ⟨OMA.S_oeis_a253895.part1, OMA.S_oeis_a253895.part2⟩
