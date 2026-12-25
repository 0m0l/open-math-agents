import OMAReductions.R_OeisA96535_conjecture_R1_H2_R1
import Mathlib

/-
# A096535 covers the values 0 through 20

https://oeis.org/A096535. First reduction by @eltociear (#77996).
The short witness table comes from @green1052's reduction
https://github.com/lefttosolve2/open-math-agents/pull/295336.
We check it in the kernel using consecutive pairs, with an induction
identifying the pair at each index with the original recurrence.
-/
-- Credit: @pankajarm

open OeisA96535

private def pairAt : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
    let t := pairAt n
    (t.2, (t.2 + t.1) % (n + 2))

private theorem pairAt_eq (n : ℕ) : pairAt n = (a n, a (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairAt, ih]
    simp only [a]

private def indexFor (k : ℕ) : ℕ :=
  [2, 3, 5, 6, 465, 7, 16, 208, 37, 17, 11, 58, 40, 35, 84, 18, 45, 29, 395, 30, 68][k]?.getD 0

set_option maxRecDepth 4096 in
private theorem covered : ∀ k : Fin 21, (pairAt (indexFor k.val)).1 = k.val := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA96535_conjecture_R1_H2_R1.H3 := by
  intro k hk
  refine ⟨indexFor k, ?_⟩
  have h := covered ⟨k, Nat.lt_succ_of_le hk⟩
  rw [pairAt_eq] at h
  exact h
