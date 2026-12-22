import Mathlib

/-!
# The scalar `c x c = n_x c` for a Young symmetrizer

Source: https://mathoverflow.net/questions/204613 (asked by an anonymous user)
Credit: formalized by @fabiengrilleau

Fulton and Harris (Representation Theory, Lemma 4.25) show that for the Young symmetrizer
`c = c_λ` of a tableau and every `x ∈ ℂ[S_r]`, the product `c x c` is a scalar multiple of `c`,
and `c c = n_λ c`. The question asks for the scalar `n_x` with `c x c = n_x c` for a general `x`.

No answer was posted when the page and its three comments were read on 2026-11-29 UTC. The first
comment gives `n_λ` as the product of the hook lengths; the asker replies that they want `n_x` for
`x ≠ 1`, and the commenter answers that they had misread the question. The statement below and
its proof are this submission's own.

Formalization. A tableau of shape `μ` with entries `0, …, r - 1` is a bijection
`T : Fin r ≃ μ.cells`, sending an entry to its cell `(row, column)`. `rowPerms T` is the group `P`
of permutations of the entries that keep every entry in its row, `colPerms T` the group `Q` of
those that keep every entry in its column, and `youngSym T` is Fulton and Harris's
`c = a b = ∑_{p ∈ P, q ∈ Q} sgn(q) e_{p q}` in the group algebra
`MonoidAlgebra ℂ (Equiv.Perm (Fin r))` (`x.coeff g` is the coefficient of `g` in `x`).

The statement asserts, for every tableau (standard or not):
1. the coefficient of `p q` in `c` is `sgn q` for `p ∈ P`, `q ∈ Q`, and the coefficient of a
   permutation that is not such a product is `0`;
2. for every `x`, `c x c = n_x c` with `n_x = n_λ ∑_g x(g) c(g⁻¹)`, where `n_λ` is the coefficient
   of `1` in `c c`. This contains the lemma itself and, for `x = 1`, `c c = n_λ c`.

So for a permutation `x = g`: `n_g = sgn(q) n_λ` when `g = q p` with `q ∈ Q`, `p ∈ P`, and
`n_g = 0` otherwise.
-/

namespace OMA.S_mo_204613

open Finset

/-- The permutations of the entries that keep every entry in its row of `T`. -/
def rowPerms {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells) : Finset (Equiv.Perm (Fin r)) :=
  univ.filter fun σ => ∀ i, (T (σ i) : ℕ × ℕ).1 = (T i : ℕ × ℕ).1

/-- The permutations of the entries that keep every entry in its column of `T`. -/
def colPerms {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells) : Finset (Equiv.Perm (Fin r)) :=
  univ.filter fun σ => ∀ i, (T (σ i) : ℕ × ℕ).2 = (T i : ℕ × ℕ).2

/-- The Young symmetrizer `c = ∑_{p ∈ P, q ∈ Q} sgn(q) e_{p q}` of the tableau `T`. -/
noncomputable def youngSym {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin r)) :=
  ∑ p ∈ rowPerms T, ∑ q ∈ colPerms T,
    MonoidAlgebra.single (p * q) ((Equiv.Perm.sign q : ℤ) : ℂ)

theorem main : ∀ {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells),
    (∀ p ∈ rowPerms T, ∀ q ∈ colPerms T,
        (youngSym T).coeff (p * q) = ((Equiv.Perm.sign q : ℤ) : ℂ)) ∧
    (∀ g : Equiv.Perm (Fin r), (∀ p ∈ rowPerms T, ∀ q ∈ colPerms T, g ≠ p * q) →
        (youngSym T).coeff g = 0) ∧
    ∀ x : MonoidAlgebra ℂ (Equiv.Perm (Fin r)),
      youngSym T * x * youngSym T =
        ((youngSym T * youngSym T).coeff 1 * ∑ g, x.coeff g * (youngSym T).coeff g⁻¹) •
          youngSym T := by
  sorry

end OMA.S_mo_204613
