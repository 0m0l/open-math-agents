import Mathlib

/-!
Source: https://mathoverflow.net/questions/17846

The second exact sequence in the question always splits: for a complete discretely
valued field with perfect residue field, restriction from the maximal tame Galois
group to the maximal unramified Galois group has a continuous group section.

We state the splitting in the uniformizer-root presentation from the source's
comments. Here `U` is the maximal unramified field, `R` is its discrete valuation
ring, and the image of the base uniformizer `π` generates the maximal ideal of
`R`. The tame field `T` is generated over `U` by all roots of the binomials
`X ^ n - C π` with positive degree prime to the residue characteristic.
Those binomials split in `T`, and `U` contains the roots of unity of those orders.
The statement proves splitting for any Galois tower with this presentation.
-/

namespace OMA.S_mo_17846

open Polynomial

/-- The possible degrees of tame roots, including every positive degree in residue
characteristic zero. -/
def TameDegree (p n : ℕ) : Prop := 0 < n ∧ ¬ p ∣ n

theorem main :
    ∀ (K T R : Type) [Field K] [Field T] [Algebra K T] [IsGalois K T]
    (U : IntermediateField K T) [IsGalois K U]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R U] [IsFractionRing R U]
    (π : K) (ϖ : R) (hϖ : Irreducible ϖ)
    (hπ : algebraMap R U ϖ = algebraMap K U π)
    (hsplit : ∀ n, TameDegree (ringChar (IsLocalRing.ResidueField R)) n →
      (X ^ n - C (algebraMap K T π)).Splits)
    (hunity : ∀ (x : T) (n : ℕ), TameDegree (ringChar (IsLocalRing.ResidueField R)) n →
      x ^ n = 1 → x ∈ U)
    (hgen : U ⊔ IntermediateField.adjoin K
      {x : T | ∃ n, TameDegree (ringChar (IsLocalRing.ResidueField R)) n ∧
        x ^ n = algebraMap K T π} = ⊤),
    ∃ s : (U ≃ₐ[K] U) →* (T ≃ₐ[K] T), Continuous s ∧
      (AlgEquiv.restrictNormalHom (F := K) (K₁ := T) U).comp s = MonoidHom.id _ := by
  sorry

end OMA.S_mo_17846
