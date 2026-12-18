import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Images
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace OMA.S_mo_500562

open CategoryTheory Limits

/-!
# MO 500562. Parity for all finite rank coefficient systems

Fix one orbit X, of complex dimension d. We use exactly the two premises
in the question, simple connectivity of X and parity for the constant
rank-one IC. In particular this is not a claim that the latter premise
holds with arbitrary modular coefficients.

Use the monodromy description of local systems on a smooth complex orbit:
a vector space at every point and functorial parallel transport on path
classes. In the perverse heart P take A and B to be perverse shriek and
star extension after shift by d and η their comparison. By definition the
intermediate extension is the image of this comparison in the heart.
H n is ordinary degree n cohomology with values in sheaves C. We work
universally for these additive operations, so no exactness of intermediate
extension is needed. One can use ind-objects for unrestricted ranks, by
extending the two functors from finite dimensional systems by filtered
colimits. Only the given finite rank system and finite constant systems
occur in the argument.

We prove the assertion on actual image objects, including the passage
from the rank-one premise to arbitrary transport and the splitting of the
image. The statement applies separately to each orbit of every group in
the question.
-/

abbrev Loc (X k : Type) [TopologicalSpace X] [Field k] :=
  FundamentalGroupoid X ⥤ ModuleCat.{0} k

noncomputable abbrev unitSystem (X k : Type) [TopologicalSpace X] [Field k] : Loc X k :=
  (Functor.const (FundamentalGroupoid X)).obj (ModuleCat.of k k)

theorem main : ∀ (X k : Type) [TopologicalSpace X] [SimplyConnectedSpace X] [Field k]
    (P C : Type 1) [Category.{0} P] [Category.{0} C] [Preadditive P] [Preadditive C]
    [HasImages P] [HasImageMaps P]
    (A B : Loc X k ⥤ P) [B.Additive] (η : A ⟶ B)
    (H : ℤ → P ⥤ C) [∀ n, (H n).Additive] (d : ℤ)
    (base : ∀ n : ℤ, n % 2 ≠ d % 2 →
      IsZero ((H n).obj (image (η.app (unitSystem X k)))))
    (M : Loc X k) (x : FundamentalGroupoid X) [Module.Finite k (M.obj x)],
    ∀ n : ℤ, n % 2 ≠ d % 2 → IsZero ((H n).obj (image (η.app M))) := by
  sorry

end OMA.S_mo_500562
