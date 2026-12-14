import Mathlib

/-!
# MathOverflow 185141: Equations over $\mathbb{Z}[[T]]$ vs. equations over $\mathbb{Z}_p$

Source: https://mathoverflow.net/questions/185141
Credit: @YevhenDiachenko0

Question: let `X` be a finite-type scheme over `ℤ[[T]]`. For a prime `p` let `X_p` be the base change of
`X` along the obvious map `ℤ[[T]] → ℤ_p` (the one sending `T` to `p`). If `X_p(ℤ_p)` is nonempty for
every prime `p`, is `X(ℤ[[T]])` necessarily nonempty?

Conventions.
* A finite-type scheme over `ℤ[[T]]` is a morphism `f : X ⟶ Spec ℤ[[T]]` that is locally of finite type
  and quasi-compact.
* By the universal property of the fibre product, a `ℤ_p`-point of `X_p` is the same thing as a morphism
  `s : Spec ℤ_p ⟶ X` with `s ≫ f = Spec.map φ`, where `φ : ℤ[[T]] →+* ℤ_p` is the obvious map. We do not
  construct `φ`; the hypothesis is stated for every ring homomorphism `φ` with `φ T = p`. There is exactly
  one such `φ` (evaluation of a power series at `p`, which converges `p`-adically; it is unique because
  `φ g` is congruent to the `N`-th partial sum of `g` at `p` modulo `p ^ N` for every `N`).
* `X(ℤ[[T]])` is the set of sections of `f`.
-/

namespace OMA.S_mo_185141

open AlgebraicGeometry CategoryTheory

theorem main :
    ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of (PowerSeries ℤ)))
      [LocallyOfFiniteType f] [QuasiCompact f],
      (∀ (p : ℕ) [Fact p.Prime] (φ : PowerSeries ℤ →+* ℤ_[p]),
          φ PowerSeries.X = (p : ℤ_[p]) →
          ∃ s : Spec (CommRingCat.of ℤ_[p]) ⟶ X, s ≫ f = Spec.map (CommRingCat.ofHom φ)) →
      ∃ s : Spec (CommRingCat.of (PowerSeries ℤ)) ⟶ X,
        s ≫ f = 𝟙 (Spec (CommRingCat.of (PowerSeries ℤ))) := by
  sorry

end OMA.S_mo_185141
