import Mathlib

/-!
# Representation theory in braided monoidal categories

Source: https://mathoverflow.net/questions/368634

The concrete question asks for an analogue in finite-dimensional modules over a
quasitriangular Hopf algebra of the following statement over the complex numbers:
every simple finite-dimensional module over a commutative algebra is one-dimensional.
We state the universal one-dimensional assertion with commutativity and simplicity
taken inside the braided category. Dimension means the dimension of the underlying
complex vector space. The tensor unit is allowed as the algebra object.

The question also discusses general categories and asks for references. The assertion
below concerns its explicit example, the category of finite-dimensional Hopf modules.
In particular, countable biproducts are not required of this category.
-/

open scoped TensorProduct

namespace OMA.S_mo_368634

section Hopf

variable {H : Type} [Ring H] [HopfAlgebra ℂ H]

/-- The universal R-matrix of a quasitriangular Hopf algebra. -/
structure IsQuasitriangular (R : H ⊗[ℂ] H) : Prop where
  invertible : IsUnit R
  intertwine : ∀ h : H,
    R * Bialgebra.comulAlgHom ℂ H h =
      Algebra.TensorProduct.comm ℂ H H (Bialgebra.comulAlgHom ℂ H h) * R
  hexagon_left :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℂ H) (AlgHom.id ℂ H) R =
      Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) (A := H) (B := H))
        (AlgHom.id ℂ H) R *
      (Algebra.TensorProduct.assoc ℂ ℂ ℂ H H H).symm
        (Algebra.TensorProduct.includeRight (R := ℂ) (A := H) (B := H ⊗[ℂ] H) R)
  hexagon_right :
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ H H H).symm
        (Algebra.TensorProduct.map (AlgHom.id ℂ H) (Bialgebra.comulAlgHom ℂ H) R) =
      Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) (A := H) (B := H))
        (AlgHom.id ℂ H) R *
      Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) (A := H ⊗[ℂ] H) (B := H) R

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- The componentwise action of the tensor square of the Hopf algebra. Precomposing
with comultiplication gives the diagonal action of the Hopf algebra. -/
noncomputable def tensorAct (ρ : H →ₐ[ℂ] Module.End ℂ X)
    (σ : H →ₐ[ℂ] Module.End ℂ Y) : (H ⊗[ℂ] H) →ₗ[ℂ] Module.End ℂ (X ⊗[ℂ] Y) :=
  TensorProduct.map₂ ρ.toLinearMap σ.toLinearMap

end Hopf

section AlgebraAndModule

variable {H A V : Type} [Ring H] [HopfAlgebra ℂ H]
  [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]

/-- A complex algebra whose unit and product are Hopf module morphisms and whose
product is invariant under the braiding `flip ∘ R`. -/
structure BraidedCommAlgebra (R : H ⊗[ℂ] H)
    (ρ : H →ₐ[ℂ] Module.End ℂ A) : Prop where
  unit_equivariant : ∀ h : H, ρ h 1 = Bialgebra.counitAlgHom ℂ H h • (1 : A)
  mul_equivariant : ∀ (h : H) (a b : A),
    ρ h (a * b) =
      LinearMap.mul' ℂ A (tensorAct ρ ρ (Bialgebra.comulAlgHom ℂ H h) (a ⊗ₜ[ℂ] b))
  braided_comm : ∀ a b : A,
    LinearMap.mul' ℂ A
      (TensorProduct.comm ℂ A A (tensorAct ρ ρ R (a ⊗ₜ[ℂ] b))) = a * b

/-- The action map of a left module object is a Hopf module morphism. -/
def InternalModule (ρ : H →ₐ[ℂ] Module.End ℂ A)
    (σ : H →ₐ[ℂ] Module.End ℂ V) (α : A →ₐ[ℂ] Module.End ℂ V) : Prop :=
  ∀ (h : H) (a : A) (v : V),
    σ h (α a v) =
      TensorProduct.lift α.toLinearMap
        (tensorAct ρ σ (Bialgebra.comulAlgHom ℂ H h) (a ⊗ₜ[ℂ] v))

/-- Simplicity inside the category: the module is nonzero, and every subspace
stable under both actions is zero or the whole module. -/
def SimpleInternalModule (σ : H →ₐ[ℂ] Module.End ℂ V)
    (α : A →ₐ[ℂ] Module.End ℂ V) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule ℂ V,
      (∀ (h : H) (v : V), v ∈ W → σ h v ∈ W) →
      (∀ (a : A) (v : V), v ∈ W → α a v ∈ W) →
      W = ⊥ ∨ W = ⊤

end AlgebraAndModule

/-- The direct analogue of the one-dimensional assertion for the category of
finite-dimensional modules over a quasitriangular complex Hopf algebra. -/
theorem main :
    ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H]
      (R : H ⊗[ℂ] H), IsQuasitriangular R →
      ∀ (A : Type) [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
        (ρ : H →ₐ[ℂ] Module.End ℂ A), BraidedCommAlgebra R ρ →
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
          (σ : H →ₐ[ℂ] Module.End ℂ V) (α : A →ₐ[ℂ] Module.End ℂ V),
          InternalModule ρ σ α → SimpleInternalModule σ α → Module.finrank ℂ V = 1 := by
  sorry

end OMA.S_mo_368634
