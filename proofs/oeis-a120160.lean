import OMAStatements.S_oeis_a120160

/-!
# OEIS A120160: exactly 5*a(n) nonnegative integers have n digits in fractional base 5/4

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline: with S(n) = a(1) + ... + a(n), digitLength m <= n iff m < 5*S(n) (for all n, by recursion
on n), so the integers with exactly n digits form [5*S(n-1), 5*S(n)), of size 5*a(n).
-/

open OMA.S_oeis_a120160

lemma r : ∀ k m, digitLength m ≤ k ↔ m < 5 * (aS k).2
  | 0, m => by rw [digitLength]; split <;> simp [aS]
  | k + 1, m => by
    have := r k (4 * (m / 5)); have h := r k m
    cases k <;> simp [aS] at * <;> rw [digitLength] at h ⊢ <;> split_ifs at h ⊢ <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a120160.main := by
  intro k h
  convert Set.ncard_Ico_nat (5 * (aS (k - 1)).2) (5 * (aS k).2) using 2
  · ext m; have := r k m; have := r (k - 1) m; simp; omega
  · rcases k with _ | _ | k <;> simp [a, aS] at *; omega
