import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
The proposed intermediate contraction cannot exist: equality of b₂
alone suffices. X and Y are complex points of smooth projective varieties,
g is the birational morphism, and regular recognizes morphisms Y → X.

Background geometric facts, stated as interfaces: proper quasi-finite
is finite and finite birational onto normal is an isomorphism (combined
in the first implication); a positive-dimensional closed projective
set contains a curve, by hyperplane sections. Here closed, curve denote
Zariski closed subsets and integral curves. V,W are rational H² of Y,X;
T,U complementary degree. Use Poincaré duality, naturality of cup
and degree one, naturality of evaluation on a curve (a constant map
pulls back H² to zero), and positivity of an ample class on any curve.
We derive injectivity, surjectivity and finiteness of all fibers
without assuming any exceptional divisor or contracted class.
-/
namespace OMA.S_mo_316305


theorem main :
    ∀ (X Y V W T U : Type) [AddCommGroup V] [AddCommGroup W]
      [Module ℚ V] [Module ℚ W] [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
      (g : X → Y) (regular : (Y → X) → Prop) (closed curve : Set X → Prop)
      (pull : V →ₗ[ℚ] W) (complement : T → U) (P : V → T → ℚ)
      (Q : W → U → ℚ) (deg : W → Set X → ℚ) (H : W),
    ((∀ y, (g ⁻¹' {y}).Finite) → ∃ h, regular h ∧ Function.LeftInverse h g ∧
      Function.RightInverse h g) →
    (∀ y, closed (g ⁻¹' {y})) →
    (∀ Z, closed Z → Z.Infinite → ∃ D, curve D ∧ D ⊆ Z) →
    (∀ a b, (∀ t, P a t = P b t) → a = b) →
    (∀ a t, Q (pull a) (complement t) = P a t) →
    (∀ a D, curve D → ∀ y, (∀ x ∈ D, g x = y) → deg (pull a) D = 0) →
    (∀ D, curve D → 0 < deg H D) →
    Module.finrank ℚ V = Module.finrank ℚ W →
    ∃ h, regular h ∧ Function.LeftInverse h g ∧ Function.RightInverse h g := by
  sorry

end OMA.S_mo_316305
