import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-!
Source: https://mathoverflow.net/questions/462104
Credit: @Kay0k1

Cohomology of a complex with regular orbit coefficients. On k-points of
an algebraic group over an algebraically closed field, take R to mean
membership in its regular functions. For finite-dimensional H, regularity
of all matrix coefficients is the algebraic representation criterion.
The theorem allows arbitrary R and even infinite-dimensional cochains.

D and E are consecutive differentials, q presents cohomology as cycles
modulo boundaries. Only the middle action needs regular coefficients.
We construct the unique action on H, prove the group laws and regularity.
This handles equivariant cochain models with regular coefficients; existence
of such a model for an arbitrary sheaf and finiteness of coherent cohomology
are not asserted here.
-/

namespace OMA.S_mo_462104

theorem main :
    ∀ (k G U V W H : Type) [Field k] [Group G]
      [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
      [AddCommGroup W] [Module k W] [AddCommGroup H] [Module k H]
      (R : Set (G → k)) (D : U →ₗ[k] V) (E : V →ₗ[k] W)
      (q : LinearMap.ker E →ₗ[k] H) (a : G → U →ₗ[k] U)
      (b : G → V →ₗ[k] V) (c : G → W →ₗ[k] W),
      E.comp D = 0 → Function.Surjective q →
      (∀ x, q x = 0 ↔ ∃ u, D u = x.val) →
      (∀ g u, b g (D u) = D (a g u)) → (∀ g v, E (b g v) = c g (E v)) →
      (∀ v, b 1 v = v) → (∀ g h v, b (g * h) v = b g (b h v)) →
      (∀ v (l : V →ₗ[k] k), (fun g => l (b g v)) ∈ R) →
      ∃! r : G → H →ₗ[k] H,
        (∀ g (x y : LinearMap.ker E), b g x.val = y.val → r g (q x) = q y) ∧
        (∀ x, r 1 x = x) ∧ (∀ g h x, r (g * h) x = r g (r h x)) ∧
        ∀ x (l : H →ₗ[k] k), (fun g => l (r g x)) ∈ R := by
  sorry

end OMA.S_mo_462104
