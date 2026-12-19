import Mathlib

/-!
# A finite derivation criterion for a regular principal quotient

Source: https://mathoverflow.net/questions/125469

Fix a derivation of a regular Noetherian algebra. The single equation
`a * f + b * D f = 1` is a sufficient condition for the quotient by `f`
to be regular. It can be checked in a regular subalgebra equipped with a
compatible derivation, and then holds in the ambient ring as well. Thus in
a directed union of such subalgebras the same certificate applies at its
stage and at every larger stage with a compatible derivation.

The criterion applies over a field without a finite type assumption. It
also applies over an arbitrary commutative base ring and requires neither
excellence nor a global bound on Krull dimension.
-/

namespace OMA.S_mo_125469

universe u v

theorem main :
    ∀ {K : Type u} {R : Type v} [CommRing K] [CommRing R]
      [Algebra K R] [IsRegularRing R],
    (∀ (D : Derivation K R R) (f a b : R), a * f + b * D f = 1 →
      IsRegularRing (R ⧸ Ideal.span ({f} : Set R))) ∧
    (∀ (S : Subalgebra K R) [IsRegularRing S]
      (D : Derivation K R R) (D₀ : Derivation K S S),
      (∀ x : S, (D₀ x : R) = D (x : R)) →
      ∀ (f a b : S), a * f + b * D₀ f = 1 →
        IsRegularRing (S ⧸ Ideal.span ({f} : Set S)) ∧
        IsRegularRing (R ⧸ Ideal.span ({(f : R)} : Set R))) := by
  sorry

end OMA.S_mo_125469
