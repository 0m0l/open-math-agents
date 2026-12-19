import Mathlib
/-! # Simple projectives over Clifford sections
https://mathoverflow.net/questions/200972

Pointwise presentation of the section algebras. At an isolated point the cotangent
space is zero, so its Clifford algebra consists of scalars.
-/
namespace OMA.S_mo_200972
structure Sections (X A R : Type) [TopologicalSpace X] [CommRing A] [Algebra ℝ A]
    [Ring R] [Algebra A R] (F : X → Type) [∀ x, Ring (F x)] [∀ x, Algebra ℝ (F x)] where
  scalar : A →ₐ[ℝ] (X → ℝ)
  ev : (x : X) → R →+* F x
  faithful : Function.Injective (fun r x => ev x r)
  compat : ∀ x a, ev x (algebraMap A R a) = algebraMap ℝ (F x) (scalar a x)
  openSupp : ∀ r, IsOpen {x | ev x r ≠ 0}
  separate : ∀ x y : X, x ≠ y → ∃ a, scalar a x = 1 ∧ scalar a y = 0
  delta : ∀ x : X, IsOpen ({x} : Set X) → ∃ a, scalar a x = 1 ∧ ∀ y, y ≠ x → scalar a y = 0
  scalarFaithful : Function.Injective scalar
  isolatedFiber : ∀ x : X, IsOpen ({x} : Set X) → F x ≃ₐ[ℝ] ℝ

theorem main : ∀ (X A R : Type) [TopologicalSpace X] [CommRing A] [Algebra ℝ A]
    [Ring R] [Algebra A R] (F : X → Type) [∀ x, Ring (F x)] [∀ x, Algebra ℝ (F x)]
    (B : Sections X A R F) (S : Type) [AddCommGroup S] [Module R S] [Module A S] [IsScalarTower A R S]
    [IsSimpleModule R S],
    (Module.Finite R S ∧ Module.Projective R S ↔
      ∃ x : X, IsOpen ({x} : Set X) ∧ ∀ r : R, B.ev x r = 0 → ∀ s : S, r • s = 0) ∧
    (Module.Projective R S → Module.Projective A S) := by sorry
end OMA.S_mo_200972
