import OMAStatements.S_oeis_a200217

/- Danilov's sequence, OEIS A200217. Recurrence proposed by R. J. Mathar.
Statement PR #26379, first formal proof #30202, previous shortening #55884.
This proof uses a signed Pell coordinate
so the rounding estimate holds at both parities by the same inequalities. -/
namespace Danilov
open OMA.S_oeis_a200217

private def P (j : ℕ) := pw (2 * j + 1)

private lemma advance (j : ℕ) : P (j + 1) =
    (930249 * (P j).1 + 10400500 * (P j).2, 83204 * (P j).1 + 930249 * (P j).2) := by
  unfold P
  rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega]
  generalize 2 * j + 1 = k
  simp only [pw]
  apply Prod.ext <;> ring

private lemma pell (j : ℕ) :
    (P j).1 ^ 2 + 1 = 125 * (P j).2 ^ 2 ∧ 0 ≤ (P j).1 ∧ 1 ≤ (P j).2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨h, he, hf⟩ := ih
    rw [advance]
    exact ⟨by dsimp; linear_combination h, by dsimp; linarith, by dsimp; linarith⟩

private def signed (j : ℕ) : ℤ := (-1) ^ (j + 1) * (P j).1

private lemma radius (j : ℕ) : signed j ^ 2 + 1 = 125 * (P j).2 ^ 2 := by
  rw [signed, mul_pow, ← pow_mul, Even.neg_one_pow (show Even ((j + 1) * 2) from ⟨j + 1, by omega⟩), one_mul]
  exact (pell j).1

/-- The Pell identity makes the cubic residual linear in the signed coordinate.
The two quadratic estimates put the square root in the rounding interval. -/
private lemma nearest (s f : ℝ) (hf : 1 ≤ f) (h : s ^ 2 + 1 = 125 * f ^ 2) :
    let x := (s ^ 2 - 6 * s + 4) / 5
    let y := f * (s ^ 2 - 9 * s + 19)
    y - 1 / 2 ≤ Real.sqrt (x ^ 3) ∧ Real.sqrt (x ^ 3) < y + 1 / 2 := by
  intro x y
  have large : 124 ≤ s ^ 2 := by nlinarith [sq_nonneg (f - 1)]
  have plus : s + 6 ≤ s ^ 2 - 9 * s + 19 := by nlinarith [sq_nonneg (s - 10)]
  have minus : -s + 6 ≤ s ^ 2 - 9 * s + 19 := by nlinarith [sq_nonneg (s - 8)]
  have lower : s ^ 2 - 9 * s + 19 ≤ y := by
    dsimp [y]
    nlinarith [mul_nonneg (sub_nonneg.mpr hf) (show 0 ≤ s ^ 2 - 9 * s + 19 by linarith)]
  have gap : x ^ 3 - y ^ 2 = 27 * (2 * s - 11) / 125 := by
    dsimp [x, y]
    linear_combination (s ^ 2 - 9 * s + 19) ^ 2 / 125 * h
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith only [gap, plus, minus, lower]
  · apply (Real.sqrt_lt' (by linarith : 0 < y + 1 / 2)).2
    nlinarith only [gap, plus, minus, lower]

private lemma formula (j : ℕ) : a (j + 1) =
    (P j).2 * (signed j ^ 2 - 9 * signed j + 19) := by
  have hr : (1 : ℝ) ≤ (P j).2 := by exact_mod_cast (pell j).2.2
  have hp : (signed j : ℝ) ^ 2 + 1 = 125 * ((P j).2 : ℝ) ^ 2 := by exact_mod_cast radius j
  have hx : (x (j + 1) : ℝ) = ((signed j : ℝ) ^ 2 - 6 * (signed j : ℝ) + 4) / 5 := by
    unfold x t signed P
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    push_cast
    ring
  unfold a y
  rw [hx, round_eq_iff]
  push_cast
  exact nearest _ _ hr hp

end Danilov

open Danilov OMA.S_oeis_a200217 in
theorem OMA.solution : type_of% @OMA.S_oeis_a200217.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 7 := ⟨n - 7, by omega⟩
  simp only [Nat.reduceSubDiff, formula, signed, advance]
  ring
