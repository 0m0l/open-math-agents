import Mathlib

/-!
# Does it suffice to use discrete valuation rings in the definition of v-covers?
Source: https://mathoverflow.net/questions/404914

Bhatt–Scholze (Projectivity of the Witt vector affine Grassmannian, Definition 2.1) call a map of
qcqs schemes `Y → X` a v-cover if every map `Spec V → X` from the spectrum of a valuation ring `V`
lifts to `Y` after replacing `V` by an extension `V → W` of valuation rings (a faithfully flat map,
i.e. an injective local homomorphism of valuation rings). Question 1 asks whether it suffices to
test this condition on discrete valuation rings only.

The answer is no. For an affine morphism `Spec B → Spec A` given by a ring map `f : A →+* B`
(affine schemes are qcqs), a map `Spec W → Spec B` lifting `Spec W → Spec V → Spec A` is exactly a
ring map `ψ : B →+* W` with `ψ ∘ f = ι ∘ φ`. So `VLifts f` below is the Bhatt–Scholze v-cover
condition and `DVRLifts f` is the same condition tested only on discrete valuation rings (with
extensions of discrete valuation rings). The theorem gives an affine morphism satisfying the
discrete valuation ring condition which is not a v-cover.

The witness used in the proof is the rank two valuation ring `A = {f ∈ ℚ⟦X⟧ : f(0) ∈ ℤ₍₂₎}`, its
height one prime `𝔭 = {f : f(0) = 0}` and `B = A_𝔭 × A/𝔭`; every map from a discrete valuation
ring lifts (even without extension), while the identity of `Spec A` does not lift after any
extension of valuation rings. (For noetherian schemes the discrete valuation ring test is known to
suffice; the counterexample is necessarily non-noetherian.)
-/

namespace OMA.S_mo_404914

/-- The Bhatt–Scholze v-cover condition for the affine morphism `Spec B → Spec A` given by `f`. -/
def VLifts {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Prop :=
  ∀ (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] (φ : A →+* V),
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W) (ι : V →+* W),
      Function.Injective ι ∧ IsLocalHom ι ∧ ∃ ψ : B →+* W, ψ.comp f = ι.comp φ

/-- The same lifting condition tested only on discrete valuation rings. -/
def DVRLifts {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Prop :=
  ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (φ : A →+* V),
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W) (ι : V →+* W),
      Function.Injective ι ∧ IsLocalHom ι ∧ ∃ ψ : B →+* W, ψ.comp f = ι.comp φ

theorem main : ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B) (f : A →+* B),
    DVRLifts f ∧ ¬ VLifts f := by
  sorry

end OMA.S_mo_404914
