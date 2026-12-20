import Mathlib

/-!
# Torsion in the structure sheaf on the étale site

Source: https://mathoverflow.net/questions/256288

The question asks whether the structure sheaf of an integral algebraic space or stack is
torsion-free. The comments specify a sectionwise test and ask whether the section ring on an
étale object can fail to be a domain, particularly when the map is not an open immersion.

The sectionwise definition uses the torsion submodule with respect to the multiplicative set
of nonzerodivisors in the section ring. This gives the usual test over a domain. The first
clause says that the torsion submodule of a section ring acting on itself is zero. It
quantifies over commutative rings directly, so it applies to every section ring on either
site, including the zero ring on the empty object.

The second clause gives a counterexample to the domain claim: an integral scheme (X) with
an étale object (U → X) which is not an open immersion and has two nonzero sections with
zero product. A scheme gives an instance in both classes asked about. The counterexample uses
the disjoint union of two copies of `Spec ℤ` suggested in the comments.
-/

namespace OMA.S_mo_256288

open AlgebraicGeometry CategoryTheory

universe u

theorem main :
    (∀ R : CommRingCat.{u}, Submodule.torsion R R = ⊥) ∧
    ∃ (X U : Scheme.{0}) (f : U ⟶ X),
      IsIntegral X ∧ Etale f ∧ ¬ IsOpenImmersion f ∧
      ∃ a b : Γ(U, ⊤), a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  sorry

end OMA.S_mo_256288
