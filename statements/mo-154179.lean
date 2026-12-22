import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
Count distinct embedded images, without quotienting by projective automorphisms.
Work with the homogeneous coordinate algebra A of the given closed immersion,
x its degree-one coordinates and V their linear span. No reducedness,
integrality or linear normality is needed. The proof works for all generated
algebras. For homogeneous coordinate algebras, the powers of V are the
homogeneous pieces. A new surjection from a polynomial algebra by degree-one
coordinates presents a closed embedding of the same Proj. The theorem
preserves every such piece, hence the entire Hilbert function, including
the slope e of its eventual linear polynomial for a curve.

The graphs of linear forms on the given embedding are parametrized without
repetition by V. Over an infinite field this family already reaches the
cardinality bound for *all* ideals in the new polynomial ring. Thus the
set of degree-e embedded images has exactly the cardinality of the field.
This does not assert that every embedding is a graph.
-/

namespace OMA.S_mo_154179
open MvPolynomial Cardinal

theorem main :
    ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] (n : ℕ)
      (x : Fin (n + 1) → A), Function.Surjective (aeval (R := k) x) →
      (∃ j, x j ≠ 0) →
      let V := Submodule.span k (Set.range x)
      let graph := fun (a : V) => fun i : Option (Fin (n + 1)) => i.elim (a : A) x
      let ideal := fun a => RingHom.ker (aeval (R := k) (graph a))
      (∀ a, Function.Surjective (aeval (R := k) (graph a)) ∧
        ∀ d : ℕ, (Submodule.span k (Set.range (graph a))) ^ d = V ^ d ∧
          Module.finrank k ↥((Submodule.span k (Set.range (graph a))) ^ d) =
            Module.finrank k ↥(V ^ d)) ∧
      Function.Injective ideal ∧
      (Infinite k → ∀ S : Set (Ideal (MvPolynomial (Option (Fin (n + 1))) k)),
        Set.range ideal ⊆ S → #S = #k) := by
  sorry

end OMA.S_mo_154179
