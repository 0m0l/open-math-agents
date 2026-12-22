import OMAReductions.R_oeis_a349576_R2

/-!
# `oeis-a349576.R2.H1`: no eventual period once the gcds are eventually 1

Own argument. If `gcd ((pair n).2, (pair n).1) = 1` for all `n ≥ N`, then
`(pair (n+1)).2 = (pair n).2 + (pair n).1 + 1 > (pair n).2`, so the second components strictly
increase from `N` on. Since `a (m + 2) = (pair (m + 1)).1 = (pair m).2`, a period `p > 0` would give
`(pair (N + p)).2 = (pair N).2`, which contradicts `(pair N).2 + p ≤ (pair (N + p)).2`.

Reduction `reductions/oeis-a349576.R2.lean` by @science-prince (PR #301350).
-/

namespace OMA.W48_a349576_R2_H1

open OMA.S_oeis_a349576

theorem main : OMA.R_oeis_a349576_R2.H1 := by
  rintro ⟨N, p, hp, _, hper, hg⟩
  have hstep : ∀ n, N ≤ n → (pair n).2 < (pair (n + 1)).2 := by
    intro n hn
    have h := hg n hn
    show (pair n).2 < ((pair n).2 + (pair n).1) / Nat.gcd (pair n).2 (pair n).1 + 1
    rw [h, Nat.div_one]
    omega
  have hmono : ∀ k, (pair N).2 + k ≤ (pair (N + k)).2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hstep (N + k) (by omega)
      rw [show N + (k + 1) = N + k + 1 by omega]
      omega
  have h1 := hper (N + 2) (by omega)
  have e1 : a (N + 2 + p) = (pair (N + p)).2 := by
    show (pair (N + 2 + p - 1)).1 = _
    rw [show N + 2 + p - 1 = (N + p) + 1 by omega]
    rfl
  have e2 : a (N + 2) = (pair N).2 := by
    show (pair (N + 2 - 1)).1 = _
    rw [show N + 2 - 1 = N + 1 by omega]
    rfl
  have h3 := hmono p
  rw [e1, e2] at h1
  omega

end OMA.W48_a349576_R2_H1

theorem OMA.solution : OMA.R_oeis_a349576_R2.H1 := OMA.W48_a349576_R2_H1.main
