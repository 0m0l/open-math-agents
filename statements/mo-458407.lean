import Mathlib

namespace OMA.S_mo_458407

open scoped Pointwise

variable {A : Type} [Ring A]

def abelianUnipotent (S : Submonoid A) (U : Subgroup S.units) : Prop :=
  (∀ x ∈ U, IsNilpotent (x.val.val - 1)) ∧
  ∀ x ∈ U, ∀ y ∈ U, Commute x y

def orbitClosureProperty [Algebra ℝ A] (S : Submonoid A) : Prop :=
  letI : TopologicalSpace S.units :=
    TopologicalSpace.induced (fun x : S.units => x.val.val) (moduleTopology ℝ A)
  ∀ (Γ U H : Subgroup S.units),
    DiscreteTopology Γ → CompactSpace (S.units ⧸ Γ) →
    Maximal (abelianUnipotent S) U →
    IsClosed (H : Set S.units) →
    closure ((Γ : Set S.units) * (U : Set S.units)) =
      (Γ : Set S.units) * (H : Set S.units) →
    H = ⊤

def specialLinear (n : ℕ) : Submonoid (Matrix (Fin n) (Fin n) ℝ) :=
  MonoidHom.mker Matrix.detMonoidHom

def euclideanForm (n : ℕ) : QuadraticForm ℝ (Fin n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n => (1 : ℝ))

theorem main : ∀ n : ℕ,
    (2 ≤ n → orbitClosureProperty (specialLinear n)) ∧
    (1 ≤ n → orbitClosureProperty (Matrix.symplecticGroup (Fin n) ℝ)) ∧
    (3 ≤ n → orbitClosureProperty (spinGroup (euclideanForm n))) := by sorry

end OMA.S_mo_458407
