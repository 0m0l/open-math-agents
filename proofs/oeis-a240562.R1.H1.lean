import OMAReductions.R_oeis_a240562_R1
import Mathlib

/-! The cubic form `F(a, b, c)` in the statement is invariant under the tribonacci shift
`(a, b, c) ↦ (b, c, a + b + c)` (a polynomial identity), and `F(0, 0, 1) = 1`. -/

namespace A240562Step

open OMA.S_oeis_a240562

def F (a b c : ℤ) : ℤ :=
  a ^ 3 + 2 * a ^ 2 * b + a ^ 2 * c + 2 * a * b ^ 2 - 2 * a * b * c - a * c ^ 2 + 2 * b ^ 3 -
    2 * b * c ^ 2 + c ^ 3

theorem F_shift (a b c : ℤ) : F b c (a + b + c) = F a b c := by
  unfold F; ring

theorem F_trib (n : ℕ) :
    F (tribonacci n) (tribonacci (n + 1)) (tribonacci (n + 2)) = 1 := by
  induction n with
  | zero => simp [F, tribonacci]
  | succ n ih =>
    have h : (tribonacci (n + 1 + 2) : ℤ) =
        tribonacci n + tribonacci (n + 1) + tribonacci (n + 2) := by
      show ((tribonacci (n + 3) : ℕ) : ℤ) = _
      rw [tribonacci]; push_cast; ring
    rw [show n + 1 + 1 = n + 2 by ring, h, F_shift, ih]

end A240562Step

theorem OMA.solution : OMA.R_oeis_a240562_R1.H1 := by
  intro n
  have := A240562Step.F_trib n
  unfold A240562Step.F at this
  linear_combination this
