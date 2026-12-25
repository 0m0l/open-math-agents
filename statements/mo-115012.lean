import Mathlib

/-!
# Splitting Criterion for Ordinary `2`-Dimensional Representations

Source: https://mathoverflow.net/questions/115012 (question body on modular
forms whose mod `p` local Galois representation `ρ_{f,p}|_{G_p}` splits, i.e.,
admits a companion form modulo `p`, and comment citing Ghate on splitting and CM).

This statement formalizes three exact `GL_2(k)` splitting facts over any field `k`:
1. **Unipotent splitting for distinct diagonal characters:** for any
   `A = !![α, b; 0, δ]` with `α ≠ δ`, setting `u = b / (α - δ)` and
   `U = !![1, u; 0, 1]`, we have `U.det = 1`, `U * !![1, -u; 0, 1] = 1`, and
   `U * A * !![1, -u; 0, 1] = !![α, 0; 0, δ]`.
2. **Non-splitting obstruction for scalar diagonal:** if `A = !![α, b; 0, α]`
   with `b ≠ 0`, then no invertible matrix `P` conjugates `A` to `!![α, 0; 0, α]`.
3. **Simultaneous diagonalization of commuting ordinary matrices:** if
   `M = !![x, y; 0, w]` commutes with `A = !![α, b; 0, δ]` (`α ≠ δ`), then
   conjugating `M` by the same unipotent matrix `U = !![1, b / (α - δ); 0, 1]`
   yields the diagonal matrix `!![x, 0; 0, w]`.

What is not formalized: modularity, Hida/companion forms, or the global
converse predicting CM from infinitely many split primes.

Credit: @yhay81
-/

namespace OMA.S_mo_115012

theorem main : (∀ (k : Type) [Field k] (α b δ : k), α ≠ δ → let u := b / (α - δ); let U : Matrix (Fin 2) (Fin 2) k := !![1, u; 0, 1]; let V : Matrix (Fin 2) (Fin 2) k := !![1, -u; 0, 1]; U.det = 1 ∧ U * V = 1 ∧ V * U = 1 ∧ U * !![α, b; 0, δ] * V = !![α, 0; 0, δ]) ∧ (∀ (k : Type) [Field k] (α b : k) (P Q : Matrix (Fin 2) (Fin 2) k), b ≠ 0 → P * Q = 1 → P * !![α, 0; 0, α] * Q ≠ !![α, b; 0, α]) ∧ (∀ (k : Type) [Field k] (α b δ x y w : k), α ≠ δ → !![α, b; 0, δ] * !![x, y; 0, w] = !![x, y; 0, w] * !![α, b; 0, δ] → let u := b / (α - δ); (!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) k) * !![x, y; 0, w] * !![1, -u; 0, 1] = !![x, 0; 0, w]) := by sorry

end OMA.S_mo_115012
