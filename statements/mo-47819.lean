import Mathlib

/-!
# Finite Fourier inversion for partial zeta functions of abelian number-field extensions (MathOverflow 47819)

Source: https://mathoverflow.net/questions/47819 (question body, second displayed equation:
"Let $K$ be a number field, $L$ a finite abelian extension and $\chi \in \widehat{Gal(L/K)}$
a (non-trivial) character. If we multiply out the associated Artin L-function $L(\chi,s)$ we
can write this as a finite sum of 'partial' $\zeta$-functions $\zeta_\sigma (s)=\zeta_{\chi,\sigma}(s)$,
namely we have $L(\chi,s) = \sum_{\sigma \in Gal(L/K)} \chi(\sigma) \zeta_\sigma (s)$ ...
By finite Fourier inversion we can express every partial zeta as linear combination of motivic
L-functions: $\zeta_\sigma(s) = \frac 1 {[L:K]}\sum_{\chi \in \widehat{Gal(L/K)}}\overline\chi (\sigma) L(\chi,s)$.").

Conventions mapped to Mathlib:
- `K, L : Type` are number fields (`[NumberField K]`, `[NumberField L]`) with `[Algebra K L]`,
  `[IsGalois K L]`, and abelian Galois group `[IsMulCommutative (L ≃ₐ[K] L)]`.
- The degree `[L : K]` is `Module.finrank K L`.
- Characters of the finite abelian Galois group are `AddChar (Additive (L ≃ₐ[K] L)) ℂ`.
- At any fixed complex argument `s`, the partial zeta values are `ζ : (L ≃ₐ[K] L) → ℂ` and the
  Artin L-function values are `Lfn : AddChar (Additive (L ≃ₐ[K] L)) ℂ → ℂ` satisfying
  `Lfn χ = ∑ τ, χ τ * ζ τ`.
- Complex conjugation is `star`.

What is not formalized: the construction of Artin L-functions or partial zeta functions as
functions of `s`, their Euler product decompositions, or the open/conceptual question of
whether partial zeta functions are motivic.

Credit: @yhay81
-/

namespace OMA.S_mo_47819

open scoped IsMulCommutative

theorem main :
    ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
      [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
      [Fintype (L ≃ₐ[K] L)] [Fintype (AddChar (Additive (L ≃ₐ[K] L)) ℂ)]
      (ζ : (L ≃ₐ[K] L) → ℂ) (Lfn : AddChar (Additive (L ≃ₐ[K] L)) ℂ → ℂ),
      (∀ χ, Lfn χ = ∑ τ : L ≃ₐ[K] L, χ (Additive.ofMul τ) * ζ τ) →
      (∀ σ : L ≃ₐ[K] L,
        ζ σ = (Module.finrank K L : ℂ)⁻¹ *
          ∑ χ : AddChar (Additive (L ≃ₐ[K] L)) ℂ,
            star (χ (Additive.ofMul σ)) * Lfn χ) := by
  sorry

end OMA.S_mo_47819
