import Mathlib

/-!
# Garrett Triple Product `SL₂³ ↪ Sp₆` / `GSp₆` Embedding and `n = 1, 2, 3` Dimensions

Source: https://mathoverflow.net/questions/506497 (question body contrasting
`n = 1` Hecke `GL₂`, `n = 2` Rankin-Selberg `GL₂ × GL₂`, and `n = 3` Garrett
triple product via Siegel Eisenstein series on `GSp₆`).

This statement formalizes three exact algebraic facts:
1. **Block-diagonal embedding `GL₂³ → GSp₆` (and `SL₂³ ↪ Sp₆`):**
   for any commutative ring `R`, letting `J₀ = !![0, 1; -1, 0]` and
   `J₆ = Matrix.blockDiagonal (fun _ : Fin 3 ↦ J₀)`, for every triple of
   `2 × 2` matrices `g : Fin 3 → Matrix (Fin 2) (Fin 2) R`,
   `(Matrix.blockDiagonal g).transpose * J₆ * Matrix.blockDiagonal g = Matrix.blockDiagonal (fun i ↦ (g i).det • J₀)`.
   Hence if all `(g i).det = c`, then `ι(g)ᵀ J₆ ι(g) = c • J₆` and `det (ι g) = c ^ 3`.
2. **Euler-factor degrees for `n = 1, 2, 3`:**
   `2 ^ 1 = 2`, `2 ^ 2 = 4`, and `2 ^ 3 = 8`.
3. **Symplectic similitude group dimensions `dim GSp_{2n} = n(2n+1) + 1` vs `dim GL₂^n = 4n`:**
   for `n = 1, 2, 3`, `n * (2 * n + 1) + 1` equals `4, 11, 22`, and
   `4 * n ≤ n * (2 * n + 1) + 1` for every `n ≥ 1` (exact equality at `n = 1`:
   `GSp₂ = GL₂`!).

What is not formalized: Sakellaridis spherical varieties, Garrett's Siegel
Eisenstein integral, or Poisson summation formulas.

Credit: @yhay81
-/

namespace OMA.S_mo_506497

theorem main : (∀ (R : Type) [CommRing R], let J0 : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]; let J6 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) R := Matrix.blockDiagonal (fun _ ↦ J0); ∀ (g : Fin 3 → Matrix (Fin 2) (Fin 2) R) (c : R), (∀ i : Fin 3, (g i).det = c) → (Matrix.blockDiagonal g).transpose * J6 * Matrix.blockDiagonal g = c • J6 ∧ (Matrix.blockDiagonal g).det = c ^ 3) ∧ (2 ^ 1 = 2 ∧ 2 ^ 2 = 4 ∧ 2 ^ 3 = 8) ∧ (1 * (2 * 1 + 1) + 1 = 4 ∧ 2 * (2 * 2 + 1) + 1 = 11 ∧ 3 * (2 * 3 + 1) + 1 = 22 ∧ ∀ n : ℕ, 1 ≤ n → 4 * n ≤ n * (2 * n + 1) + 1) := by sorry

end OMA.S_mo_506497
