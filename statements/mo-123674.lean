import Mathlib

/-!
# High browed proof that a topos is sheaves over itself via the adjoint functor theorem?

Source: https://mathoverflow.net/questions/123674
Asked by David Carchedi.
Credit: @evnsnclr

A set-valued sheaf for the canonical topology on a Grothendieck topos, regarded as a
functor on the opposite of that topos, preserves small limits.

The opening sentence specifies a Grothendieck topos. Relative to `Set = Type u`,
this means a category equivalent to the category of `Type u`-valued sheaves
on some small site. The object universe of the topos is independent of `u`.
The sentence describing the topology explicitly identifies the topology generated
by jointly epimorphic covering families with the canonical topology.
The question writes `F : Eᵒᵖ ⥤ Set` and asks whether a sheaf preserves limits.
Here the shapes of those limits have their objects and arrows in the universe of
`Set`, as for the small limits in the adjoint functor theorem discussion.

Not stated here: Representability and the forward implication are background results
in the question. The requested converse is the implication stated below.

Controls: In the topos of sets, for the representables with values
`Hom(-, X)` and `|X| = 0, 1, 2`, enumerated and compared the two sides of
the gluing map for a two-member cover with overlap, the product comparison for
a binary disjoint union and the empty coproduct, and the equalizer comparison
for a coequalizer identifying three elements along a chain.
-/

namespace OMA.S_mo_123674

open CategoryTheory CategoryTheory.Limits

universe u v

/-- A Grothendieck topos relative to the universe of small sets. -/
def IsGrothendieckTopos (E : Type v) [Category.{u} E] : Prop :=
  ∃ (C : Type u) (catC : SmallCategory C) (J : @GrothendieckTopology C catC),
    Nonempty (E ≌ Sheaf J (Type u))

theorem main : ∀ (E : Type v) [Category.{u} E], IsGrothendieckTopos E →
    ∀ (F : Eᵒᵖ ⥤ Type u), Presieve.IsSheaf (Sheaf.canonicalTopology E) F →
    PreservesLimitsOfSize.{u, u} F := by
  sorry

end OMA.S_mo_123674
