import OMAReductions.R_oeis_a074482_R1
import Mathlib

/-!
# oeis-a074482.R1.H1: a hit below index 400 for every n <= 15

A tail-recursive version of `b` (carrying two consecutive values) is proved equal to `b`, and the
kernel evaluates it at the explicit hit index for each n.
-/

namespace A074482F

open OMA.S_oeis_a074482

/-- `go n k x` with `x = b n (k + 1)` runs `m` more steps. -/
def go (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, x, 0 => x
  | k, x, m + 1 => go n (k + 1) (x + x % (k + 1 + n)) m

lemma go_spec (n : ℕ) : ∀ m k, go n k (b n (k + 1)) m = b n (k + 1 + m) := by
  intro m
  induction m with
  | zero => intro k; rfl
  | succ m ih =>
    intro k
    rw [go, show k + 1 + (m + 1) = k + 1 + 1 + m by omega, ← ih (k + 1)]
    rfl

lemma bf (n j : ℕ) : b n (j + 1) = go n 0 1 j := by
  have := go_spec n j 0
  rw [show (0 : ℕ) + 1 + j = j + 1 by omega] at this
  rw [← this]
  rfl

def J : List ℕ := [396, 395, 394, 3, 10, 9, 24, 23, 28, 13, 4, 25, 24, 9, 6, 15]

lemma chk : ∀ n, n < 16 → J.getD n 0 < 400 ∧
    go n 0 1 (J.getD n 0) % (J.getD n 0 + 1 + n) = go n 0 1 (J.getD n 0) / (J.getD n 0 + 1 + n) := by
  decide +kernel

end A074482F

open A074482F in
theorem OMA.solution : OMA.R_oeis_a074482_R1.H1 := by
  intro n hn
  obtain ⟨h1, h2⟩ := chk n (by omega)
  exact ⟨J.getD n 0, h1, by rw [bf]; exact h2⟩
