import Mathlib

/-!
# Descent for formally smooth maps

Source: https://mathoverflow.net/questions/133908
Asked by prochet.
Credit: @evnsnclr
-/

namespace OMA.S_mo_133908

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- The infinitesimal lifting property for first-order thickenings of affine schemes. -/
def FormallySmooth {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (R : CommRingCat.{u}) (I : Ideal R), I ^ 2 = ⊥ →
    ∀ (a : Spec (CommRingCat.of (R ⧸ I)) ⟶ X) (b : Spec R ⟶ Y),
      let i : Spec (CommRingCat.of (R ⧸ I)) ⟶ Spec R :=
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
      a ≫ f = i ≫ b →
      ∃ lift : Spec R ⟶ X, i ≫ lift = a ∧ lift ≫ f = b

/--
MathOverflow question https://mathoverflow.net/questions/133908, asked by prochet.

If the base change of a morphism of schemes along an fpqc morphism of its target
is formally smooth, then the original morphism is formally smooth.

In the sole sentence of the question, the fpqc morphism Y' → Y is read as a
singleton covering in the fpqc precoverage. This means a flat morphism for
which every affine open of the target is the image of a quasi-compact open of
the source. The base change to Y' is the second projection from the fiber product.
The phrase formally smooth uses global lifting against first-order thickenings of
affine schemes, the convention in the thread linked by the first comment
(https://mathoverflow.net/questions/10731). Such a thickening is represented
by the spectrum of a quotient by a square-zero ideal.

Controls: over each of the fields with two and four elements, enumerated the
lifts of e from k[e]/(e²) to k[e]/(e³). Sending a polynomial generator to e
gave two and four lifts respectively. Sending a square-zero generator to e
gave zero lifts in both fields. This checks the direction and the square-zero
condition of the lifting test.

Not stated here: the follow-up comment asks whether local or Henselian test
rings suffice. The theorem concerns the descent question in the post.
-/
theorem main :
    ∀ (X Y Y' : Scheme.{u}) (f : X ⟶ Y) (g : Y' ⟶ Y),
      Presieve.singleton g ∈ Scheme.fpqcPrecoverage Y →
      FormallySmooth (pullback.snd f g) → FormallySmooth f := by
  sorry

end OMA.S_mo_133908
