import Mathlib

/-!
# Integral points on affine varieties

Source: https://mathoverflow.net/questions/344932
Credit: @inflation

The first question asks whether the image of each section of a proper scheme
over the integers lies in an affine open. The open may depend on the section.
The second asks for an example where one finite affine cover works for all
sections. We take the author's suggested nonvacuity condition of infinitely
many rational points and measure dimension on the generic fiber.
-/

namespace OMA.S_mo_344932

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable abbrev ZBase := Spec (CommRingCat.of ℤ)

noncomputable def genericPoint : Spec (CommRingCat.of ℚ) ⟶ ZBase :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))

/-- Containment of the whole image, including all closed points of Spec ℤ. -/
def containsSection {X : Scheme} (U : X.Opens) (s : ZBase ⟶ X) : Prop :=
  ∀ z : ZBase, s z ∈ U

theorem main :
    (∀ (X : Scheme) (f : X ⟶ ZBase), IsProper f →
      ∀ s : ZBase ⟶ X, s ≫ f = 𝟙 ZBase →
        ∃ U : X.Opens, IsAffineOpen U ∧ containsSection U s) ∧
    (∃ (X : Scheme) (f : X ⟶ ZBase), IsProper f ∧
      0 < topologicalKrullDim (pullback f genericPoint : Scheme) ∧
      Infinite {q : Spec (CommRingCat.of ℚ) ⟶ X // q ≫ f = genericPoint} ∧
      ∃ (n : ℕ) (U : Fin n → X.Opens),
        (∀ i, IsAffineOpen (U i)) ∧ (∀ x : X, ∃ i, x ∈ U i) ∧
        ∀ s : ZBase ⟶ X, s ≫ f = 𝟙 ZBase → ∃ i, containsSection (U i) s) := by
  sorry

end OMA.S_mo_344932
