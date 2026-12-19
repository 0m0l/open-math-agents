import Mathlib
/-! # Opens of the slice smooth topos
https://mathoverflow.net/questions/261120

For any small site, hence also for the smooth Cartesian site, the objects of the slice representing opens (subterminal objects) are exactly the subsheaves of X: their maps on sections are injective on every test space.
-/
namespace OMA.S_mo_261120
open CategoryTheory
universe u
theorem main : ∀ {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
    (X : Sheaf J (Type u)) (A : Over X),
    (∀ B : Over X, Subsingleton (B ⟶ A)) ↔
    (∀ U : Cᵒᵖ, Function.Injective (A.hom.hom.app U)) := by sorry
end OMA.S_mo_261120
