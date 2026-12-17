import Mathlib

/-!
Source: https://mathoverflow.net/questions/371196

Let `S` be a locally Noetherian scheme and let `f : X ⟶ S` be flat,
separated, and of finite type. Suppose that the fibers over the generic points
of the irreducible components of `S` are geometrically connected.
If the scheme-theoretic fiber at a point `s` is proper over its residue field,
does some open neighborhood of `s` have proper restriction of `f`?
-/

open CategoryTheory AlgebraicGeometry

namespace OMA.S_mo_371196

universe u

theorem main :
    ∀ (X S : Scheme.{u}) (f : X ⟶ S) (s : S),
      IsLocallyNoetherian S → Flat f → IsSeparated f →
      LocallyOfFiniteType f → QuasiCompact f →
      (∀ η : S, η ∈ genericPoints S →
        GeometricallyConnected (f.fiberToSpecResidueField η)) →
      IsProper (f.fiberToSpecResidueField s) →
      ∃ U : S.Opens, s ∈ U ∧ IsProper (f ∣_ U) := by
  sorry

end OMA.S_mo_371196
