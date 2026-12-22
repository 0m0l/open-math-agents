import Mathlib

/-!
# Strictly descending chains of centralizers in `GL_n(k)` have length at most `n²`

Source: https://mathoverflow.net/questions/447450 (no answers). The question body: "It also isn't
hard to see that the centralizer dimension of `GL_n` is at most `n^2+1` (basically since
centralizers are given by systems of linear equations)", where the centralizer dimension is the
largest number of terms of a strictly descending chain of centralizers (subgroups each of which is
the centralizer of some set of elements). A comment by YCor restates it with the usual length
convention (a chain `G_0 < G_1 < ⋯ < G_n` has length `n`): "the obvious upper bound for `GL_n` is
`n^2`".

Conventions. `k` is any field and the group is `GL (Fin n) k` (`Matrix.GeneralLinearGroup`, the
points `GL_n(k)`); a chain of centralizers of length `m` is given by sets `S 0, …, S m` whose
centralizers `Subgroup.centralizer (S i)` strictly decrease (`StrictAnti` on `Fin (m + 1)`).

Stated here: every such chain has `m ≤ n²`, i.e. at most `n² + 1` terms, which is the claimed
bound in both conventions.

Credit: @yhay81

Not stated: the question's main problem (better bounds for simple algebraic groups than those
coming from a faithful representation).
-/

namespace OMA.S_mo_447450

theorem main : ∀ (k : Type) [Field k] (n m : ℕ) (S : Fin (m + 1) → Set (GL (Fin n) k)),
    StrictAnti (fun i => Subgroup.centralizer (S i)) → m ≤ n ^ 2 := by
  sorry

end OMA.S_mo_447450
