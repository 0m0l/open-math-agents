import Mathlib

/-!
# Hilbert-to-Siegel Block-Diagonal Embedding `GL_2^d → GSp_{2d}`

Source: https://mathoverflow.net/questions/287617 (question body on transfer
from Hilbert modular forms of `GL_2(F)` for a totally real field `F` of degree
`d` to automorphic forms on `GSp_{2d}`).

This statement formalizes the exact algebraic group embedding underlying the
Hilbert-to-Siegel transfer:
for any commutative ring `R` and any `d : ℕ`, define the symplectic matrix
`J_d = Matrix.blockDiagonal (fun _ : Fin d ↦ !![0, 1; -1, 0])` on
`Fin 2 × Fin d`, and for any `d`-tuple `g : Fin d → Matrix (Fin 2) (Fin 2) R`,
let `ι(g) = Matrix.blockDiagonal g`. Then:
1. **Skew-symmetry & nondegeneracy:** `J_dᵀ = -J_d` and `J_d ^ 2 = -1`.
2. **Similitude identity (`GSp_{2d}`):**
   `ι(g)ᵀ * J_d * ι(g) = Matrix.blockDiagonal (fun i ↦ (g i).det • !![0, 1; -1, 0])`.
   In particular, if all `g i` share a common determinant `c : R`, then
   `ι(g)ᵀ * J_d * ι(g) = c • J_d` (so `ι(g) ∈ GSp_{2d}(R)` with similitude `c`),
   and if all `(g i).det = 1`, then `ι(g)ᵀ * J_d * ι(g) = J_d` (`ι(g) ∈ Sp_{2d}(R)`).
3. **Determinant formula:** `(ι g).det = ∏ i : Fin d, (g i).det` (equals `c ^ d`
   when all `(g i).det = c`).

What is not formalized: Hilbert/Siegel modular forms, theta lifts, or
Fourier-Siegel coefficient formulas.

Credit: @yhay81
-/

namespace OMA.S_mo_287617

theorem main : ∀ (R : Type) [CommRing R] (d : ℕ), let J0 : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]; let Jd : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) R := Matrix.blockDiagonal (fun _ ↦ J0); Jd.transpose = -Jd ∧ Jd ^ 2 = -1 ∧ (∀ g : Fin d → Matrix (Fin 2) (Fin 2) R, (Matrix.blockDiagonal g).transpose * Jd * Matrix.blockDiagonal g = Matrix.blockDiagonal (fun i ↦ (g i).det • J0) ∧ (Matrix.blockDiagonal g).det = ∏ i : Fin d, (g i).det) ∧ (∀ (g : Fin d → Matrix (Fin 2) (Fin 2) R) (c : R), (∀ i, (g i).det = c) → (Matrix.blockDiagonal g).transpose * Jd * Matrix.blockDiagonal g = c • Jd ∧ (Matrix.blockDiagonal g).det = c ^ d) := by sorry

end OMA.S_mo_287617
