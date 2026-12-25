import Mathlib

/-!
# `Sp_2 = SL_2`, Center of `Sp_{2n}`, and Parity of `-I` in `SO_{2n+1}`

Source: https://mathoverflow.net/questions/316755 (question body on the central
character of cuspidal automorphic representations of `Sp_{2n}` and its Langlands
dual group `SO_{2n+1}`, and comment suggesting `Sp_2 = SL_2`).

This statement formalizes three exact symplectic/orthogonal group facts:
1. **`Sp_2(R) = SL_2(R)`:** over any commutative ring `R`, for
   `J = !![0, 1; -1, 0]`, a `2 × 2` matrix `A` satisfies `Aᵀ * J * A = J` iff
   `A.det = 1`.
2. **Scalar center of `Sp_{2n}(F)`:** over any field `F` with `(2 : F) ≠ 0` and
   any `n ≥ 1`, let `J_n = Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F`.
   Then a scalar matrix `c • 1` preserves `J_n` (`(c • 1)ᵀ * J_n * (c • 1) = J_n`)
   iff `c = 1 ∨ c = -1` (explaining why the central character of `Sp_{2n}` has
   order dividing `2`).
3. **`-I ∉ SO_{2n+1}(F)`:** over any field `F` with `(2 : F) ≠ 0` and any
   `n : ℕ`, `(-(1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) F)).det = -1 ≠ 1`.

What is not formalized: Arthur's endoscopic classification, Galois
representations attached to `Sp_{2n}` automorphic representations, or global
central character reconstruction.

Credit: @yhay81
-/

namespace OMA.S_mo_316755

theorem main : (∀ (R : Type) [CommRing R] (A : Matrix (Fin 2) (Fin 2) R), A.transpose * !![0, 1; -1, 0] * A = !![0, 1; -1, 0] ↔ A.det = 1) ∧ (∀ (F : Type) [Field F] (n : ℕ) (c : F), 0 < n → let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := Matrix.fromBlocks 0 1 (-1) 0; (c • 1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).transpose * J * (c • 1) = J ↔ c = 1 ∨ c = -1) ∧ (∀ (F : Type) [Field F] (n : ℕ), (2 : F) ≠ 0 → (-(1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) F)).det = -1 ∧ (-(1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) F)).det ≠ 1) := by sorry

end OMA.S_mo_316755
