import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Affine dyadic classes for `CollatzConjecture.collatz_conjecture.R3.H1.R1.H2.R1.H2.R1.H1`.

Induction on `b`. For `c = 2 * r`, one halving step maps `a * (2 ^ (b + 1) * k) + c` to
`a * (2 ^ b * k) + r`. For `c = 2 * r + 1`, the value is odd; the steps `x ↦ 3 * x + 1` and
`x ↦ x / 2` map it to `(3 * a) * (2 ^ b * k) + (3 * r + 2)`, and `3 * a` is odd. -/

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro b
  induction b with
  | zero =>
    intro a c ha
    exact ⟨a, c, ha, fun k => ⟨0, by simp⟩⟩
  | succ b ih =>
    intro a c ha
    rcases Nat.even_or_odd' c with ⟨r, rfl | rfl⟩
    · obtain ⟨A, C, hA, h⟩ := ih a r ha
      refine ⟨A, C, hA, fun k => ?_⟩
      obtain ⟨t, ht⟩ := h k
      refine ⟨t + 1, ?_⟩
      have hx : a * (2 ^ (b + 1) * k) + 2 * r = 2 * (a * (2 ^ b * k) + r) := by ring
      have hs : CollatzConjecture.collatzStep (a * (2 ^ (b + 1) * k) + 2 * r) =
          a * (2 ^ b * k) + r := by
        rw [hx]
        unfold CollatzConjecture.collatzStep
        rw [if_pos (even_two_mul _)]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [Function.iterate_succ_apply, hs, ht]
    · obtain ⟨A, C, hA, h⟩ := ih (3 * a) (3 * r + 2) (Odd.mul (by decide) ha)
      refine ⟨A, C, hA, fun k => ?_⟩
      obtain ⟨t, ht⟩ := h k
      refine ⟨t + 1 + 1, ?_⟩
      have hx : a * (2 ^ (b + 1) * k) + (2 * r + 1) = 2 * (a * (2 ^ b * k) + r) + 1 := by ring
      have hs1 : CollatzConjecture.collatzStep (a * (2 ^ (b + 1) * k) + (2 * r + 1)) =
          2 * (3 * a * (2 ^ b * k) + (3 * r + 2)) := by
        rw [hx]
        unfold CollatzConjecture.collatzStep
        rw [if_neg (by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one _)]
        ring
      have hs2 : CollatzConjecture.collatzStep (2 * (3 * a * (2 ^ b * k) + (3 * r + 2))) =
          3 * a * (2 ^ b * k) + (3 * r + 2) := by
        unfold CollatzConjecture.collatzStep
        rw [if_pos (even_two_mul _)]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [Function.iterate_succ_apply, hs1, Function.iterate_succ_apply, hs2, ht]
