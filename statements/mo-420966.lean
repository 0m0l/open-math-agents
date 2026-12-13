import Mathlib

/-!
MathOverflow 420966 asks whether the tensor multiplication out of the
Deligne–Kelly square has a left adjoint when compact objects are dualizable
and tensor preserves compact objects.

Take rational vector spaces graded by the discrete group ℤ. Its compact
objects have finite support and finite-dimensional components. They are
dualizable, with the dual graded by the negative of the original degrees,
and their tensor products are again compact. The Deligne–Kelly square is
the category of bigraded rational vector spaces. Indeed, the free
cocompletion under rational-linear colimits on the discrete set of degrees
has one copy of the category of rational vector spaces in every degree.
A separately cocontinuous bilinear functor is determined, including its
natural transformations, by its values on pairs of one-dimensional
generators, which gives the corresponding free cocompletion on pairs.

The induced tensor multiplication pushes forward along addition of
degrees: the total-degree z component is the direct sum along (i,z-i).
This file constructs that functor on the two actual graded categories.

https://mathoverflow.net/questions/420966/left-adjoints-for-functors-out-of-a-deligne-kelly-tensor-product
-/

namespace OMA.S_mo_420966

open CategoryTheory
open scoped DirectSum

abbrev V := ModuleCat.{0} ℚ
abbrev Bi := GradedObject (ℤ × ℤ) V
abbrev Gr := GradedObject ℤ V

noncomputable def totalDegree : Bi ⥤ Gr where
  obj X z := ModuleCat.of ℚ (⨁ i : ℤ, X (i, z - i))
  map f z := ModuleCat.ofHom (DirectSum.lmap (fun i : ℤ => (f (i, z - i)).hom))
  map_id X := by
    ext z x v i
    simp [DirectSum.lmap_apply]
  map_comp f g := by
    ext z x v i
    simp [DirectSum.lmap_apply]

theorem main : ¬ totalDegree.IsRightAdjoint := by
  sorry

end OMA.S_mo_420966
