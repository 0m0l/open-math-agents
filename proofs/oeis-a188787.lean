import OMAStatements.S_oeis_a188787
import Mathlib

open OMA.S_oeis_a188787

theorem T (L : List Profile) (k : ℕ) (h : L.all fun w => w.2.1 ≤ 3 ∧ w.2.2.1 ≤ 3 ∧ w.2.2.2.1 ≤ 3 ∧ w.2.2.2.2 ≤ 3) :
    (L.map (placed (k + 8))).sum = 5 * (L.map (placed (k + 7))).sum -
      10 * (L.map (placed (k + 6))).sum + 10 * (L.map (placed (k + 5))).sum -
      5 * (L.map (placed (k + 4))).sum + (L.map (placed (k + 3))).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp at *
    simp (disch := omega) [placed, Nat.cast_sub]
    linarith [ih h.2]

theorem OMA.solution : type_of% @OMA.S_oeis_a188787.main := by
  have R k := T shapes k (by decide +kernel)
  refine ⟨fun n => ?_, R⟩
  rcases n with _|_|_|_|_|_|_|_|k <;> try decide +kernel
  simp [lag, numerator, S_oeis_a188787.sequence]
  linarith [R k]