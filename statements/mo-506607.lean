import Mathlib
/-! # Defining the cotangent complex via equivalence classes of derived étale curves
https://mathoverflow.net/questions/506607

Obstruction for the proposed reconstruction: the dual-number thickening and the point
have identical functors on reduced test rings (in particular étale curves), but not
on the pointed square-zero test that measures the degree-zero tangent space.
-/
namespace OMA.S_mo_506607
abbrev D (k : Type*) [Field k] := TrivSqZeroExt k k
theorem main : ∀ (k : Type) [Field k],
  (∀ (R : Type) [CommRing R] [Algebra k R] [IsReduced R],
    ∀ f : D k →ₐ[k] R, f = (Algebra.ofId k R).comp (TrivSqZeroExt.fstHom k k k)) ∧
  ∃ f g : D k →ₐ[k] D k, f ≠ g ∧
    (TrivSqZeroExt.fstHom k k k).comp f = (TrivSqZeroExt.fstHom k k k).comp g := by sorry
end OMA.S_mo_506607
