import Mathlib

/-!
# Ext orthogonality over a nonsemisimple finite ring

Source: https://mathoverflow.net/questions/116692

Let `A` be the square-zero extension of the field with two elements by a
two-dimensional vector space. The two factors of `A × A` give distinct
prime ideals and projective modules supported on separate factors. The
modules satisfy the requested Ext criterion in every degree at every pair of
prime ideals. At least one of them is noninjective.
-/

namespace OMA.S_mo_116692

open CategoryTheory CategoryTheory.Abelian

abbrev A := TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)
abbrev R := A × A

/-- An Ext-orthogonal family over a finite Noetherian ring with distinct primes,
with a member that cannot be an injective hull. -/
theorem main :
    IsNoetherianRing R ∧
    (∃ p q : PrimeSpectrum R, p ≠ q) ∧
    ∃ M : PrimeSpectrum R → ModuleCat R,
      (∃ p, ¬ Injective (M p)) ∧
      ∀ (p q : PrimeSpectrum R) (k : ℕ),
        Nontrivial (Ext (M p) (M q) k) ↔
          p = q ∧ (k : ℕ∞) = p.asIdeal.height := by
  sorry

end OMA.S_mo_116692
