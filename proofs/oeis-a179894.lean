import OMAStatements.S_oeis_a179894
import Mathlib

/-!
# A179894: 3 divides a(n) if and only if 3 divides n

Write S(m) for the coefficient of x^m in F * G, so a(n) = S(n - 1). Since u(i + 2) = u(i),
peeling the first two terms off the antidiagonal sum gives
S(m + 2) = S(m) + 2 v(m + 1) + v(m + 2).
With S(1) = 2 and S(2) = 3, two-step induction gives S(m + 1) = 5 (m / 2) + 2 for even m and
4 (m / 2) + 3 for odd m, the closed form of the entry. It is 0 mod 3 exactly when m + 2 is,
and a(1) = S(0) = 1.
-/

open OMA.S_oeis_a179894 PowerSeries

/-- The coefficients of F * G as an antidiagonal sum. -/
lemma S_def (m : ℕ) :
    coeff m (F * G) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, u p.1 * v p.2 := by
  simp [coeff_mul, F, G]

lemma u2 (i : ℕ) : u (i + 1 + 1) = u i := by
  unfold u
  split_ifs <;> omega

/-- Closed form of S(m + 1). -/
lemma S_cl (m : ℕ) :
    coeff (m + 1) (F * G) = if m % 2 = 0 then 5 * (m / 2) + 2 else 4 * (m / 2) + 3 := by
  induction m using Nat.twoStepInduction with
  | zero => rw [S_def]; rfl
  | one => rw [S_def]; rfl
  | more m ih _ =>
    rw [S_def] at ih
    show coeff (m + 1 + 1 + 1) (F * G) = _
    rw [S_def, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp only [u2]
    rw [ih]
    simp only [u, v, if_true]
    split_ifs <;> first | omega | contradiction

theorem OMA.solution : type_of% @OMA.S_oeis_a179894.main := by
  rintro (_ | _ | m) hn
  · omega
  · show 3 ∣ coeff 0 (F * G) ↔ _
    rw [S_def]
    decide
  · show 3 ∣ coeff (m + 1) (F * G) ↔ _
    rw [S_cl]
    split_ifs <;> omega
