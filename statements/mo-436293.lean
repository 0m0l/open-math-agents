import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.GroupTheory.Perm.Basic

/-!
# Joint Jucys–Murphy eigenspaces and equivariant maps

Source: https://mathoverflow.net/questions/436293
Question author: eti902

A Young permutation module has an orthonormal tabloid basis, so its action is
unitary. The joint eigenspaces give a direct sum decomposition and hence a
basis after a basis is chosen in each summand. The intertwining statement
applies in particular to a James semistandard homomorphism. It specifies
the common eigenvalue attached to each nonzero image, without imposing a
particular choice of basis within multiplicity spaces.
-/

namespace OMA.S_mo_436293

open scoped BigOperators
open Module.End

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

abbrev Action (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Equiv.Perm (Fin n) →* (E ≃ₗᵢ[ℂ] E)

noncomputable def jucys {n : ℕ} (ρ : Action n V) (i : Fin n) : Module.End ℂ V :=
  ∑ a ∈ Finset.Iio i, (ρ (Equiv.swap a i)).toLinearEquiv.toLinearMap

noncomputable def Joint {n : ℕ} (ρ : Action n V) (χ : Fin n → ℂ) : Submodule ℂ V :=
  ⨅ i, eigenspace (jucys ρ i) (χ i)

theorem main :
    (∀ (n : ℕ) [FiniteDimensional ℂ V] (ρ : Action n V),
      DirectSum.IsInternal (Joint ρ)) ∧
    (∀ (n : ℕ) (ρ : Action n V) (σ : Action n W) (f : V →ₗ[ℂ] W),
      (∀ g v, f (ρ g v) = σ g (f v)) →
      ∀ (χ : Fin n → ℂ) (v : V), v ∈ Joint ρ χ → f v ∈ Joint σ χ) := by
  sorry

end OMA.S_mo_436293
