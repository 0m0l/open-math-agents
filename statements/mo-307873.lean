import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.Topology.Algebra.Field

/-!
# Extension of Galois representations from geometry

Source: https://mathoverflow.net/questions/307873

The question invites a definition of coming from geometry. We use Artin realizations over the
coefficient field, equivalently continuous finite-image representations. Geometrically, these
are subquotients of permutation representations on the geometric points of finite étale
schemes over the number field, that is, of their degree-zero cohomology.

For every number field and every topological coefficient field, the proposition asks
whether, whenever the two end terms of a short exact sequence of continuous finite-dimensional
Galois representations are Artin realizations, the middle term is also an Artin realization.
The coefficient topology may be discrete or non-discrete. The vector spaces are written in
coordinates of arbitrary finite dimensions and carry the product topology. The absolute
Galois group carries its Krull topology.
-/

namespace OMA.S_mo_307873

structure ContinuousRepresentation (K F : Type*) [Field K] [Field F] [TopologicalSpace F]
    (n : ℕ) where
  action : Field.absoluteGaloisGroup K →* ((Fin n → F) ≃ₗ[F] (Fin n → F))
  continuous_action :
    Continuous (fun gv : Field.absoluteGaloisGroup K × (Fin n → F) => action gv.1 gv.2)

/-- The finite-image condition for an Artin realization. -/
def IsArtin {K F : Type*} [Field K] [Field F] [TopologicalSpace F] {n : ℕ}
    (V : ContinuousRepresentation K F n) : Prop :=
  (Set.range V.action).Finite

/-- Is the class of Artin realizations closed under extensions in the ambient category? -/
theorem main : ∀ (K F : Type) [Field K] [CharZero K] [FiniteDimensional ℚ K]
    [Field F] [TopologicalSpace F]
    [T2Space F] [IsTopologicalDivisionRing F] (a b e : ℕ)
    (A : ContinuousRepresentation K F a) (B : ContinuousRepresentation K F b)
    (E : ContinuousRepresentation K F e)
    (i : (Fin b → F) →ₗ[F] (Fin e → F))
    (q : (Fin e → F) →ₗ[F] (Fin a → F)),
    Function.Injective i → Function.Surjective q →
    (∀ v, q v = 0 ↔ ∃ w, i w = v) →
    (∀ g v, i (B.action g v) = E.action g (i v)) →
    (∀ g v, q (E.action g v) = A.action g (q v)) →
    IsArtin A → IsArtin B → IsArtin E := by
  sorry

end OMA.S_mo_307873
