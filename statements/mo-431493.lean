import Mathlib

/-!
# Hilbert–Samuel multiplicity under localization of Gorenstein local rings

Source: https://mathoverflow.net/questions/431493 (Alex).
Credit: @deepqntm

If `R` is a Noetherian Gorenstein local ring and `p` is a prime ideal of `R`,
is the Hilbert–Samuel multiplicity of `Rₚ` at its maximal ideal at most the
Hilbert–Samuel multiplicity of `R` at its maximal ideal?
-/

namespace OMA.S_mo_431493

open CategoryTheory Filter
open scoped ENat

universe u

/-- A Noetherian local ring is Gorenstein when its self-injective dimension is finite. -/
def IsGorenstein (R : Type u) [CommRing R] : Prop :=
  ∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of R R) n

/-- With `d = dim R`, the multiplicity is `d!` times the leading coefficient of
the eventual polynomial for the lengths of `R / 𝔪^n`. -/
def HasMultiplicity (R : Type u) [CommRing R] [IsLocalRing R] (e : ℕ) : Prop :=
  ∃ (d : ℕ) (P : Polynomial ℚ),
    ((d : ℕ∞) : WithBot ℕ∞) = ringKrullDim R ∧
    P.natDegree = d ∧
    (e : ℚ) = (Nat.factorial d : ℚ) * P.coeff d ∧
    ∀ᶠ n : ℕ in atTop, ∃ length : ℕ,
      Module.length R (R ⧸ (IsLocalRing.maximalIdeal R) ^ n) = (length : ℕ∞) ∧
      P.eval (n : ℚ) = (length : ℚ)

theorem main :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
      IsGorenstein R →
      ∃ e : ℕ, HasMultiplicity R e ∧
        ∀ p : PrimeSpectrum R,
          ∃ ep : ℕ, HasMultiplicity (Localization.AtPrime p.asIdeal) ep ∧ ep ≤ e := by
  sorry

end OMA.S_mo_431493
