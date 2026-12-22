import Mathlib

/-!
# Uniqueness of a one-point compactification

Source: https://mathoverflow.net/questions/349737

This is the explicitly posed one-point compactification question in the
first example. Smooth projective integral varieties over an algebraically
closed field are normal integral proper schemes. The point added to each
variety is rational over the base. The statement proves uniqueness in this
larger normal proper category and keeps track of the common open subscheme.
-/

universe u

namespace OMA.S_mo_349737

open AlgebraicGeometry CategoryTheory Opposite

/-- Normality for an integral scheme in terms of its affine coordinate rings. -/
def HaveNormalAffineRings (X : Scheme.{u}) : Prop :=
  ∀ V : X.Opens, IsAffineOpen V → Nonempty V → IsIntegrallyClosed (X.presheaf.obj (op V))

def OnePointCompactificationUniqueness : Prop :=
  ∀ {S U X Y : Scheme.{u}} [IsAffine S] [Subsingleton S] [CompactSpace U] [IsIntegral U]
    [IsIntegral X] [IsIntegral Y]
    (a : X ⟶ S) (b : Y ⟶ S) [IsProper a] [IsProper b],
    HaveNormalAffineRings X → HaveNormalAffineRings Y →
    ∀ (i : U ⟶ X) (j : U ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j],
      i ≫ a = j ≫ b →
      ∀ (p : S ⟶ X) (q : S ⟶ Y),
        p ≫ a = 𝟙 S → q ≫ b = 𝟙 S →
        Set.range i = (Set.range p)ᶜ → Set.range j = (Set.range q)ᶜ →
        ∃! iso : X ≅ Y, iso.hom ≫ b = a ∧ i ≫ iso.hom = j

theorem main : OnePointCompactificationUniqueness.{u} := by
  sorry

end OMA.S_mo_349737
