import Mathlib

/-!
# Restriction of a torsion-free sheaf to fibers

Source: https://mathoverflow.net/questions/265504
Credit: @Cameron-Lyons

Both questions have a common affirmative answer. We allow any finite type
morphism of integral schemes. This includes the flat projective families
of varieties over an algebraically closed field in the question.

On an affine chart V over U the scheme-theoretic fiber has coordinate
ring S = Γ(X,V) ⊗[Γ(Y,U)] κ(y). The restricted sheaf is represented by
S ⊗[Γ(X,V)] Γ(F,V). The two desired properties are tested on an affine
cover of the fiber. Using the total ring of fractions for rank allows
reducible and nonreduced fibers.
-/

namespace OMA.S_mo_265504

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

/-- Rank r over a possibly nonintegral ring means free of rank r
after inverting the non-zero-divisors. -/
def HasRank (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (r : ℕ) : Prop :=
  Nonempty ((FractionRing R ⊗[R] M) ≃ₗ[FractionRing R] (Fin r → FractionRing R))

/-- Both conditions on the part of the fiber in V. -/
def GoodChart {X Y : Scheme.{0}} (f : X ⟶ Y) (F : X.Modules) (r : ℕ)
    {U : Y.Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) (y : Y) (hy : y ∈ U) : Prop :=
  letI := (f.appLE U V e).hom.toAlgebra
  letI := (Y.evaluation U y hy).hom.toAlgebra
  let S := Γ(X, V) ⊗[Γ(Y, U)] Y.residueField y
  let M := S ⊗[Γ(X, V)] Γ(F, V)
  Module.IsTorsionFree S M ∧ HasRank S M r

/-- The indicated charts cover all points of the fiber, including
the points that are not closed. -/
def GoodFiber {X Y : Scheme.{0}} (f : X ⟶ Y) (F : X.Modules) (r : ℕ) (y : Y) : Prop :=
  ∃ U : Y.Opens, IsAffineOpen U ∧ ∃ hy : y ∈ U,
    ∀ x : X, f x = y → ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧
      ∃ e : V ≤ f ⁻¹ᵁ U, GoodChart f F r e y hy

/-- A coherent torsion-free sheaf of rank r on an integral variety is
quasi-coherent with finite torsion-free modules of rank r on every
nonempty affine open. There is one nonempty open of the base on which
both properties hold on every fiber. -/
theorem main :
    ∀ (X Y : Scheme.{0}) [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
      [LocallyOfFiniteType f] [QuasiCompact f] (F : X.Modules) [F.IsQuasicoherent]
      (r : ℕ), (∀ V : X.Opens, IsAffineOpen V → Nonempty V →
        Module.Finite Γ(X, V) Γ(F, V) ∧ Module.IsTorsionFree Γ(X, V) Γ(F, V) ∧
        Module.finrank Γ(X, V) Γ(F, V) = r) →
      ∃ W : Y.Opens, W ≠ ⊥ ∧ ∀ y ∈ W, GoodFiber f F r y := by
  sorry

end OMA.S_mo_265504
