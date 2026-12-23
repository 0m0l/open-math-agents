import OMAStatements.S_oeis_a025163
import Mathlib

/-!
OEIS AA2: the three-term recurrence for a(n) = 2^(3n/2 - 1) * P_n^1(2^(-1/2)).

Write P n and D n for the values at a real point x of the n-th Legendre polynomial and of its
derivative. From the defining recurrence (n+2) P(n+2) = (2n+3) x P(n+1) - (n+1) P(n) and its
derivative we prove together, by induction on n,
  D(n+1) = x D(n) + (n+1) P(n),
  x D(n+1) - D(n) = (n+1) P(n+1),
  (x^2 - 1) D(n+1) = (n+1) (x P(n+1) - P(n)).
The first two give (n+1) D(n+2) = (2n+3) x D(n+1) - (n+2) D(n), and the statement follows at
x = 2^(-1/2), where x^2 = 1/2 and 2^(3/2) x = 2.
-/

namespace OMA.AA2

open OMA.S_oeis_a025163 Polynomial

noncomputable def P (x : ℝ) (n : ℕ) : ℝ := (legendrePoly n).eval x
noncomputable def D (x : ℝ) (n : ℕ) : ℝ := (derivative (legendrePoly n)).eval x

lemma pr2 (x : ℝ) (n : ℕ) :
    ((n : ℝ) + 2) * P x (n + 2) =
      (2 * (n : ℝ) + 3) * x * P x (n + 1) -
        ((n : ℝ) + 1) * P x n := by
  have h : ((n : ℝ) + 2) ≠ 0 := by positivity
  simp only [P]
  rw [legendrePoly]
  simp
  field_simp

lemma dr2 (x : ℝ) (n : ℕ) :
    ((n : ℝ) + 2) * D x (n + 2) =
      (2 * (n : ℝ) + 3) *
          (P x (n + 1) + x * D x (n + 1)) -
        ((n : ℝ) + 1) * D x n := by
  have h : ((n : ℝ) + 2) ≠ 0 := by positivity
  simp only [P, D]
  rw [legendrePoly]
  simp [derivative_smul]
  field_simp

lemma ky2 (x : ℝ) (n : ℕ) :
    (D x (n + 1) =
        x * D x n + ((n : ℝ) + 1) * P x n) ∧
    (x * D x (n + 1) - D x n =
        ((n : ℝ) + 1) * P x (n + 1)) ∧
    ((x ^ 2 - 1) * D x (n + 1) =
        ((n : ℝ) + 1) * (x * P x (n + 1) - P x n)) := by
  induction n with
  | zero =>
    simp [P, D, legendrePoly]
    ring
  | succ n ih =>
    obtain ⟨-, hB, hC⟩ := ih
    have pr := pr2 x n
    have dr := dr2 x n
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hA' : D x (n + 2) =
        x * D x (n + 1) +
          ((n : ℝ) + 2) * P x (n + 1) := by
      apply mul_left_cancel₀ h2
      linear_combination dr + ((n : ℝ) + 1) * hB
    simp only [show n + 1 + 1 = n + 2 from rfl]
    refine ⟨?_, ?_, ?_⟩
    · push_cast
      linear_combination hA'
    · push_cast
      linear_combination x * hA' + hC - pr
    · push_cast
      linear_combination (x ^ 2 - 1) * hA' + x * hC - x * pr

end OMA.AA2

open OMA.S_oeis_a025163 Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a025163.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := rfl
  have e2 : m + 2 - 2 = m := rfl
  rw [e1, e2]
  unfold a
  have hpos : (0 : ℝ) < 2 := by norm_num
  have hxx : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
  have hRx : (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
    rw [← Real.rpow_add hpos]
    norm_num
  have h1 : (2 : ℝ) ^ (3 * (((m + 1 : ℕ) : ℝ)) / 2 - 1) =
      (2 : ℝ) ^ (3 * (m : ℝ) / 2 - 1) * (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_add hpos]
    congr 1
    push_cast
    ring
  have h2 : (2 : ℝ) ^ (3 * (((m + 2 : ℕ) : ℝ)) / 2 - 1) =
      (2 : ℝ) ^ (3 * (m : ℝ) / 2 - 1) * 8 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h8, ← Real.rpow_add hpos]
    congr 1
    push_cast
    ring
  rw [h1, h2]
  generalize (2 : ℝ) ^ (-(1 / 2 : ℝ)) = x at hxx hRx ⊢
  generalize (2 : ℝ) ^ (3 * (m : ℝ) / 2 - 1) = S
  generalize (2 : ℝ) ^ ((3 : ℝ) / 2) = R at hRx ⊢
  obtain ⟨hA1, -, -⟩ := OMA.AA2.ky2 x (m + 1)
  obtain ⟨-, hB0, -⟩ := OMA.AA2.ky2 x m
  simp only [show m + 1 + 1 = m + 2 from rfl, OMA.AA2.D] at hA1
  simp only [OMA.AA2.D] at hB0
  push_cast at hA1 ⊢
  have hrec : ((m : ℝ) + 1) * (derivative (legendrePoly (m + 2))).eval x =
      (2 * (m : ℝ) + 3) * x * (derivative (legendrePoly (m + 1))).eval x -
        ((m : ℝ) + 2) * (derivative (legendrePoly m)).eval x := by
    linear_combination ((m : ℝ) + 1) * hA1 - ((m : ℝ) + 2) * hB0
  linear_combination 8 * S * x * hrec +
    8 * (2 * (m : ℝ) + 3) * S * (derivative (legendrePoly (m + 1))).eval x * hxx -
    2 * (2 * (m : ℝ) + 3) * S * (derivative (legendrePoly (m + 1))).eval x * hRx
