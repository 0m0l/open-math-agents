import Mathlib

/-!
# Krull dimension is invariant under étale covers, but not 𝔸¹-homotopy invariant

Source: https://mathoverflow.net/questions/319484 (comment on the question, score 0).

Formalizes the concrete remark on affine schemes:
1. For any commutative rings `R` and `S` with an étale `R`-algebra structure
   (`Algebra.Etale R S`) whose induced map `PrimeSpectrum.comap (algebraMap R S)` is
   surjective (an affine étale cover `Spec S → Spec R`), we have
   `ringKrullDim S = ringKrullDim R` (and equivalently `topologicalKrullDim`).
2. Krull dimension is not `𝔸¹`-homotopy invariant: for every field `K`,
   `ringKrullDim K = 0` and `ringKrullDim (Polynomial K) = 1`, hence
   `ringKrullDim (Polynomial K) ≠ ringKrullDim K`.

Notes on conventions:
- Part 1 is stated for affine étale covers `Spec S → Spec R` via `Algebra.Etale R S` and
  surjectivity on `PrimeSpectrum`; Krull dimension is Mathlib's `ringKrullDim`.
- Part 2 witnesses failure of `𝔸¹`-invariance via the affine line `Spec K[X] → Spec K`.
- This formalizes the comment remark on `mo-319484`; it does not formalize the open-ended
  question about invariants of the Artin-Mazur/Friedlander étale topological type.

Credit: @yhay81
-/

namespace OMA.S_mo_319484

theorem main :
    (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S],
      Function.Surjective (PrimeSpectrum.comap (algebraMap R S)) →
      ringKrullDim S = ringKrullDim R) ∧
    (∀ (K : Type) [Field K],
      ringKrullDim K = 0 ∧ ringKrullDim (Polynomial K) = 1 ∧
        ringKrullDim (Polynomial K) ≠ ringKrullDim K) := by
  sorry

end OMA.S_mo_319484
