import OMAStatements.S_oeis_a108863
import Mathlib

namespace OMA.A108863proof

open OMA.S_oeis_a108863 PowerSeries

lemma s (n : ℕ) :
    short (n + 1) = short n + ∑ i : Fin n, short i.val * short (n - 1 - i.val) := by
  rw [short]

lemma f (n : ℕ) :
    forest (n + 1) = ∑ i : Fin (n + 1), short i.val * forest (n - i.val) := by
  rw [forest]

lemma u (n : ℕ) : a (n + 1) = forest (n + 1) - short (n + 1) + a n +
    2 * ∑ i : Fin n, short i.val * a (n - 1 - i.val) := by
  rw [a]

lemma c (f g : ℕ → ℤ) (n : ℕ) :
    coeff n (mk f * mk g) = ∑ i : Fin (n + 1), f i.val * g (n - i.val) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range
    (fun k => coeff (k, n - k).1 (mk f) * coeff (k, n - k).2 (mk g))]
  simp only [coeff_mk]

lemma m : M = 1 + X * M + X ^ 2 * M ^ 2 := by
  ext n
  rcases n with _ | n
  · simp [M, short]
  · rw [show X ^ 2 * M ^ 2 = X * (X * (M * M)) by ring, map_add, map_add]
    rcases n with _ | n
    · simp [M, s, coeff_zero_X_mul]
    · simp only [coeff_succ_X_mul]
      rw [M, c, coeff_mk, coeff_mk, s]
      simp

lemma h : mk forest * (1 - X * M) = 1 := by
  have h : mk forest = 1 + X * (M * mk forest) := by
    ext n
    rcases n with _ | n
    · simp [forest]
    · rw [map_add, coeff_succ_X_mul, M, c, coeff_mk, f]; simp
  linear_combination h

lemma g : A * (1 - X - 2 * X ^ 2 * M) = mk forest - M := by
  have h : A = (mk forest - M) + X * A + 2 * (X * (X * (M * A))) := by
    ext n
    rcases n with _ | n
    · simp [A, M, forest, short, a]
    · rw [map_add, map_add, map_sub, show (2 : PowerSeries ℤ) = C 2 by simp, coeff_C_mul]
      rcases n with _ | n
      · simp [A, M, u, f, s, a, coeff_zero_X_mul]
      · simp only [coeff_succ_X_mul]
        rw [A, M, c, coeff_mk, coeff_mk, coeff_mk, coeff_mk, u]
        simp
  linear_combination h

theorem z : type_of% @OMA.S_oeis_a108863.main := by
  unfold t
  linear_combination (1 - M * X) * M * g + M * h +
    (1 - A * (1 - M * X) - (1 - M * X) * (M + 1 + M * X + (M * X) ^ 2)) * m

end OMA.A108863proof

theorem OMA.solution : type_of% @OMA.S_oeis_a108863.main := OMA.A108863proof.z

