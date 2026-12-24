import Mathlib

/-!
# The embedded point of a curve glued to a fixed thickening

Source: https://mathoverflow.net/questions/353740

This is Question 1. Work on an affine neighbourhood of the closed fixed point
`p₂`. The ideals `J` and `K` define the integral curve `Y` and the component `Z`
supported at `p₂`. The maximal ideal `m` is the ideal of `p₂`. Thus `J < m`
and `K.radical = m`. The theorem identifies the ring of the union with the
pullback ring over the scheme-theoretic intersection and determines both its
reduction and its associated points, described by their inverse images in `R`.
If the intersection is the reduced point (`J ⊔ K = m`), this is the gluing over
`p₂` in the question. For a stable smooth rational curve the fixed intersection
is reduced, since the torus acts by a nontrivial character on a coordinate at
each fixed point of the curve. The result also treats the ambient union when
the scheme-theoretic intersection is thicker.
-/

namespace OMA.S_mo_353740

universe u

def restrictPair {R : Type u} [CommRing R] (J K : Ideal R)
    (a : R ⧸ (J ⊓ K)) : (R ⧸ J) × (R ⧸ K) :=
  (Ideal.Quotient.factor inf_le_left a, Ideal.Quotient.factor inf_le_right a)

theorem main :
    ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (J K m : Ideal R),
      J.IsPrime → m.IsMaximal → J < m → K.radical = m →
      (J ⊓ K).radical = J ∧
      (∀ P : Ideal R, P ∈ associatedPrimes R (R ⧸ (J ⊓ K)) ↔
        P = J ∨ (P = m ∧ ¬ J ≤ K)) ∧
      (J ⊔ K = m → K < m → m ∈ associatedPrimes R (R ⧸ (J ⊓ K))) ∧
      Function.Injective (restrictPair J K) ∧
      (∀ (a : R ⧸ J) (b : R ⧸ K),
        Ideal.Quotient.factor (le_sup_left : J ≤ J ⊔ K) a =
          Ideal.Quotient.factor (le_sup_right : K ≤ J ⊔ K) b ↔
        (a, b) ∈ Set.range (restrictPair J K)) := by
  sorry

end OMA.S_mo_353740
