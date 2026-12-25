import Mathlib

/-!
# Serre's Quaternion Obstruction: No 2-Dimensional Real Module over `ℍ`

Source: https://mathoverflow.net/questions/427139 (question body noting Serre's
obstruction that for a supersingular elliptic curve `E`, `End(E) ⊗ ℝ ≅ ℍ` has
no `2`-dimensional real module).

This statement formalizes Serre's exact obstruction over `ℝ`:
1. The Hamilton quaternion algebra `ℍ[ℝ]` (`Quaternion ℝ`) is a division ring
   of real dimension `4` (`Module.finrank ℝ (Quaternion ℝ) = 4`).
2. For any finite-dimensional real vector space `V` equipped with an `ℝ`-algebra
   homomorphism `φ : Quaternion ℝ →ₐ[ℝ] Module.End ℝ V`, we have
   `4 ∣ Module.finrank ℝ V` (since `φ` makes `V` a module over the division ring
   `Quaternion ℝ`).
3. Consequently, **no** `2`-dimensional real vector space `V` admits an
   `ℝ`-algebra homomorphism `Quaternion ℝ →ₐ[ℝ] Module.End ℝ V` (in particular,
   there is no `ℝ`-algebra homomorphism `Quaternion ℝ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ`).

What is not formalized: etale cohomology with algebraic coefficients,
Tannakian categories of mixed motives, or the `ℚ_p` quaternion obstruction.

Credit: @yhay81
-/

namespace OMA.S_mo_427139

theorem main : Module.finrank ℝ (Quaternion ℝ) = 4 ∧ (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] (_φ : Quaternion ℝ →ₐ[ℝ] Module.End ℝ V), 4 ∣ Module.finrank ℝ V) ∧ (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V], Module.finrank ℝ V = 2 → IsEmpty (Quaternion ℝ →ₐ[ℝ] Module.End ℝ V)) ∧ IsEmpty (Quaternion ℝ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := by sorry

end OMA.S_mo_427139
