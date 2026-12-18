import Mathlib.Algebra.Lie.Killing
import Mathlib.Data.Real.Basic

/-!
# Irreducibility of P in the Cartan decomposition of a simple real Lie algebra

Source: https://mathoverflow.net/questions/431770

For a finite-dimensional simple real Lie algebra `L` with a Cartan decomposition
`L = K ⊕ P` (where `K` is a Lie subalgebra, `P` is a `K`-invariant complementary
subspace with `[P, P] ⊆ K`, and the Killing form is negative definite on `K` and
positive definite on `P`), if `P ≠ ⊥` (i.e., `L` is noncompact), then `P` is an
irreducible real representation of `K`.
-/

namespace OMA.S_mo_431770

/-- A Cartan decomposition `L = K ⊕ P` of a finite-dimensional real Lie algebra `L`:
`K` is a Lie subalgebra, `P` is a `K`-invariant complementary subspace with `[P, P] ⊆ K`,
and the Killing form of `L` is negative definite on `K` and positive definite on `P`. -/
structure IsCartanDecomposition {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (K : LieSubalgebra ℝ L) (P : LieSubmodule ℝ K L) : Prop where
  /-- `L = K ⊕ P` as real vector spaces. -/
  isCompl : IsCompl K.toSubmodule P.toSubmodule
  /-- `[P, P] ⊆ K` (completing the `ℤ/2`-grading). -/
  bracket_mem : ∀ x ∈ P, ∀ y ∈ P, ⁅x, y⁆ ∈ K
  /-- The Killing form is negative definite on `K`. -/
  killing_neg : ∀ x ∈ K, x ≠ 0 → killingForm ℝ L x x < 0
  /-- The Killing form is positive definite on `P`. -/
  killing_pos : ∀ x ∈ P, x ≠ 0 → 0 < killingForm ℝ L x x

/-- In a Cartan decomposition `L = K ⊕ P` of a finite-dimensional noncompact simple real
Lie algebra `L`, the positive complement `P` is irreducible as a real `K`-representation. -/
theorem main :
    ∀ (L : Type) [LieRing L] [LieAlgebra ℝ L] [Module.Finite ℝ L] [LieAlgebra.IsSimple ℝ L]
      (K : LieSubalgebra ℝ L) (P : LieSubmodule ℝ K L),
      IsCartanDecomposition K P → P ≠ ⊥ → LieModule.IsIrreducible ℝ K P := by
  sorry

end OMA.S_mo_431770
