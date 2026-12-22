import Mathlib

/-!
# Proving that a product of reflections and an orthogonal matrix is in $\mathrm{SO}_*(V)$

Source: https://mathoverflow.net/questions/426031
Credit: @marcusbuffett
-/

namespace OMA.S_mo_426031

open scoped BigOperators

open Matrix

/-- Matrices are written in an orthonormal basis of the real Euclidean space. -/
noncomputable def linearPart {d : ℕ} (J A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (A - J * A * J)

/-- The basis of the transposed kernel is an orthonormal basis over the reals.
The product is taken in the order of that basis. -/
theorem main :
    ∀ (d n : ℕ) (J A : Matrix (Fin d) (Fin d) ℝ)
      (e : Fin n → Fin d → ℝ) (r : Fin n → Matrix (Fin d) (Fin d) ℝ),
      J * J = -1 →
      A.transpose * A = 1 →
      LinearIndependent ℝ e →
      (∀ i j, dotProduct (e i) (e j) = if i = j then 1 else 0) →
      (∀ v, (linearPart J A).transpose *ᵥ v = 0 ↔
        v ∈ Submodule.span ℝ (Set.range e)) →
      (∀ i, (r i).transpose * r i = 1 ∧
        r i *ᵥ e i = -(J *ᵥ e i) ∧
        r i *ᵥ (J *ᵥ e i) = -e i ∧
        ∀ v, dotProduct v (e i) = 0 → dotProduct v (J *ᵥ e i) = 0 → r i *ᵥ v = v) →
      let B := (List.ofFn r).prod * A
      B.transpose * B = 1 ∧ B.det = 1 ∧ (linearPart J B).det ≠ 0 := by
  sorry

end OMA.S_mo_426031
