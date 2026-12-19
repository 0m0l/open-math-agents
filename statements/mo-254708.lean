import Mathlib

/-!
# Amalgamation of a sequence of closed immersions of schemes: the affine case

Source: https://mathoverflow.net/questions/254708

The asker considers a sequence of closed immersions of schemes `X₀ → X₁ → X₂ → ⋯` and asks
under which necessary and/or sufficient conditions there is a scheme `S` with closed immersions
`iₙ : Xₙ → S` such that every triangle `Xₙ → Xₙ₊₁ → S` commutes (noting this is not always
possible).

Claim proved here: an amalgamation by an AFFINE scheme `S` exists if and only if every `Xₙ` is
affine. In particular, all `Xₙ` being affine is a sufficient condition for the existence of `S`.
(The construction: with `Aₙ = Γ(Xₙ)`, the restriction maps `Aₙ₊₁ → Aₙ` are surjective, so each
projection from the inverse limit ring `lim Aₙ` onto `Aₙ` is surjective; take `S = Spec (lim Aₙ)`.
Conversely a closed subscheme of an affine scheme is affine.)
-/

namespace OMA.S_mo_254708

open CategoryTheory AlgebraicGeometry

universe u

/-- For a sequence of closed immersions `Xₙ → Xₙ₊₁`, there is an affine scheme `S` with closed
immersions `Xₙ → S` compatible with the sequence if and only if every `Xₙ` is affine. -/
theorem main : ∀ (X : ℕ → Scheme.{u}) (f : ∀ n, X n ⟶ X (n + 1)),
    (∀ n, IsClosedImmersion (f n)) →
    ((∃ (S : Scheme.{u}) (i : ∀ n, X n ⟶ S), IsAffine S ∧ (∀ n, IsClosedImmersion (i n)) ∧
        ∀ n, f n ≫ i (n + 1) = i n) ↔
      ∀ n, IsAffine (X n)) := by
  sorry

end OMA.S_mo_254708
