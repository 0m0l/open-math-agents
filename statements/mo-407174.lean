import Mathlib

/-!
# Siegel Moduli Dimension `dim Sym_g = g(g+1)/2` and Boundary Cusp Translation

Source: https://mathoverflow.net/questions/407174 (question body on arithmetic
toroidal compactifications of the Siegel modular variety `A_g` and Mumford's
boundary components).

This statement formalizes three exact linear-algebraic facts for the Siegel
upper half-space `ℍ_g` and its boundary components:
1. **Dimension of symmetric `g × g` matrices (`dim A_g = g(g+1)/2`):**
   for any field `F` with `(2 : F) ≠ 0` and any `g : ℕ`, the subspace
   `Sym_g(F) = {M : Matrix (Fin g) (Fin g) F | M.transpose = M}` satisfies
   `2 * Module.finrank F Sym_g(F) = g * (g + 1)` (giving `1, 3, 6` for `g = 1, 2, 3`).
2. **Decomposition `M_g(F) = Sym_g(F) ⊕ Alt_g(F)` (`char ≠ 2`):**
   `Module.finrank F Sym_g(F) + Module.finrank F Alt_g(F) = g ^ 2`.
3. **Symplectic boundary cusp translation & Siegel parabolic action:**
   for any commutative ring `R` and any symmetric matrices `Z, B : Matrix (Fin g) (Fin g) R`
   (`Zᵀ = Z`, `Bᵀ = B`) and any `A : Matrix (Fin g) (Fin g) R`, both `Z + B`
   and `A * Z * Aᵀ` remain symmetric (`(Z + B)ᵀ = Z + B` and `(A * Z * Aᵀ)ᵀ = A * Z * Aᵀ`).

What is not formalized: Faltings-Chai arithmetic toroidal compactifications,
Mumford's degenerating abelian varieties, or GIT semistable reduction.

Credit: @yhay81
-/

namespace OMA.S_mo_407174

theorem main : (∀ (F : Type) [Field F] (g : ℕ), (2 : F) ≠ 0 → let sym : Submodule F (Matrix (Fin g) (Fin g) F) := { carrier := {M | M.transpose = M}, add_mem' := fun ha hb ↦ by change _ = _; rw [Matrix.transpose_add, ha, hb], zero_mem' := Matrix.transpose_zero, smul_mem' := fun c _ ha ↦ by change _ = _; rw [Matrix.transpose_smul, ha] }; let alt : Submodule F (Matrix (Fin g) (Fin g) F) := { carrier := {M | M.transpose = -M}, add_mem' := fun ha hb ↦ by change _ = _; rw [Matrix.transpose_add, ha, hb, neg_add], zero_mem' := by change _ = _; simp, smul_mem' := fun c _ ha ↦ by change _ = _; rw [Matrix.transpose_smul, ha, smul_neg] }; Module.finrank F sym + Module.finrank F alt = g ^ 2 ∧ 2 * Module.finrank F sym = g * (g + 1)) ∧ (∀ (R : Type) [CommRing R] (g : ℕ) (Z B A : Matrix (Fin g) (Fin g) R), Z.transpose = Z → B.transpose = B → (Z + B).transpose = Z + B ∧ (A * Z * A.transpose).transpose = A * Z * A.transpose) := by sorry

end OMA.S_mo_407174
