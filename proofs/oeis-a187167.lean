import OMAStatements.S_oeis_a187167
import Mathlib

open OMA.S_oeis_a187167

theorem T (L : List Profile) (k : ℕ) (h : L.all fun w => w.2.1 ≤ 5 ∧ w.2.2.1 ≤ 5 ∧ w.2.2.2 ≤ 5) :
    (L.map (placed (k + 9))).sum = 4 * (L.map (placed (k + 8))).sum -
      6 * (L.map (placed (k + 7))).sum + 4 * (L.map (placed (k + 6))).sum -
      (L.map (placed (k + 5))).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp at *
    simp (disch := omega) [placed, Nat.cast_sub]
    linarith [ih h.2]

theorem OMA.solution : type_of% @OMA.S_oeis_a187167.main := by
  have R k := T shapes k (by decide +kernel)
  refine ⟨fun n => ?_, R⟩
  rcases n with _|_|_|_|_|_|_|_|_|k <;> try decide +kernel
  simp [lag, numerator, S_oeis_a187167.sequence]
  linarith [R k]