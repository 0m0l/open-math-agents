import Mathlib

open CategoryTheory Limits
open scoped TensorProduct

/-!
# Completion of a local ring as a filtered colimit

Source: https://mathoverflow.net/questions/428132

Scope: the full yes-or-no question. The hypotheses apply to the canonical
maximal-ideal completion map. We express geometric regularity of a fibre
by testing regularity after every finite extension of its residue field.
-/

namespace OMA.S_mo_428132

/-- Flatness and geometrically regular fibres. -/
def RegularAlgebra (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  Module.Flat R S ∧
    ∀ (p : Ideal R) [p.IsPrime] (K : Type) [Field K] [Algebra p.ResidueField K]
      [Module.Finite p.ResidueField K], IsRegularRing (K ⊗[p.ResidueField] p.Fiber S)

/-- A filtered colimit in commutative R-algebras whose stages are étale over R. -/
def IsFilteredEtaleColimit (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J)
    (F : J ⥤ Under (CommRingCat.of R)) (c : Cocone F),
    c.pt = CommRingCat.mkUnder (CommRingCat.of R) S ∧
      Nonempty (IsColimit c) ∧ ∀ j, ((F.obj j).hom.hom).Etale

/-- There is a regular completion map whose codomain is not a filtered
colimit of étale algebras over the source. -/
theorem main :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R)
      (S : Type) (_ : CommRing S) (_ : Algebra R S),
      Nonempty (AdicCompletion (IsLocalRing.maximalIdeal R) R ≃ₐ[R] S) ∧
        RegularAlgebra R S ∧ ¬ IsFilteredEtaleColimit R S := by
  sorry

end OMA.S_mo_428132
