import OMAStatements.S_oeis_a188155
import Mathlib

open OMA.S_oeis_a188155

theorem T (L : List Profile) (k : ℕ) (h : L.all fun w => w.2.1 ≤ 9 ∧ w.2.2 ≤ 9) :
    (L.map (placed (k + 12))).sum = 3 * (L.map (placed (k + 11))).sum -
      3 * (L.map (placed (k + 10))).sum + (L.map (placed (k + 9))).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp at *
    simp (disch := omega) [placed, Nat.cast_sub]
    linarith [ih h.2]

set_option maxHeartbeats 400000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188155.main := by
  have R k := T shapes k (by decide +kernel)
  refine ⟨fun n => ?_, R⟩
  rcases n with _|_|_|_|_|_|_|_|_|_|_|_|k <;> try decide +kernel
  simp [lag, numerator, S_oeis_a188155.sequence]
  linarith [R k]