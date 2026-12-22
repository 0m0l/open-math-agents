import Mathlib

/-!
# Cohen–Macaulay nonflat deformations of complete local rings

Source: https://mathoverflow.net/questions/307021 (Lisa S.).
Credit: @deepqntm

Let `A = ℂ[[x₁, …, xₙ]]/(f₁, …, fₘ)` satisfy Serre's condition S₂. The perturbing
series have zero constant coefficient. The source asks about perturbations
`fᵢ + yᵢ gᵢ` with separate new variables and `fᵢ + y gᵢ` with one shared variable.
For each form it asks for Cohen–Macaulayness off the closed copy of `Spec A`,
and also about the stronger condition on the entire spectrum.
-/

namespace OMA.S_mo_307021

open scoped ENat

abbrev Series (n : ℕ) := MvPowerSeries (Fin n) ℂ

abbrev Original {n m : ℕ} (f : Fin m → Series n) :=
  Series n ⧸ Ideal.span (Set.range f)

/-- At each prime of height at least `d`, test depth at least `d` for `d ≤ 2`. -/
def IsS2 (R : Type) [CommRing R] : Prop :=
  ∀ (p : PrimeSpectrum R) (d : ℕ), d ≤ 2 →
    ((d : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime p.asIdeal) →
      ∃ s : List (Localization.AtPrime p.asIdeal),
        s.length = d ∧ RingTheory.Sequence.IsRegular (Localization.AtPrime p.asIdeal) s

def IsCohenMacaulayAt {R : Type} [CommRing R] (p : PrimeSpectrum R) : Prop :=
  let Rp := Localization.AtPrime p.asIdeal
  ∃ s : List Rp, RingTheory.Sequence.IsRegular Rp s ∧
    ((s.length : ℕ∞) : WithBot ℕ∞) = ringKrullDim Rp

/-- The auxiliary variable used in equation `i` is indexed by `y i`. -/
noncomputable def relation {n m r : ℕ} (f g : Fin m → Series n) (y : Fin m → Fin r)
    (i : Fin m) : MvPowerSeries (Fin n ⊕ Fin r) ℂ :=
  let embed := MvPowerSeries.rename (R := ℂ) (Sum.inl : Fin n → Fin n ⊕ Fin r)
  embed (f i) + MvPowerSeries.X (Sum.inr (y i)) * embed (g i)

abbrev Deformation {n m r : ℕ} (f g : Fin m → Series n) (y : Fin m → Fin r) :=
  MvPowerSeries (Fin n ⊕ Fin r) ℂ ⧸ Ideal.span (Set.range (relation f g y))

/-- The closed original spectrum is cut out by all the auxiliary variables. -/
def IsOffOriginal {n m r : ℕ} {f g : Fin m → Series n} {y : Fin m → Fin r}
    (p : PrimeSpectrum (Deformation f g y)) : Prop :=
  ∃ j : Fin r,
    Ideal.Quotient.mk (Ideal.span (Set.range (relation f g y))) (MvPowerSeries.X (Sum.inr j))
      ∉ p.asIdeal

def HasCohenMacaulayDeformation {n m r : ℕ} (f : Fin m → Series n) (y : Fin m → Fin r)
    (wholeSpectrum : Bool) : Prop :=
  ∃ g : Fin m → Series n, (∀ i, MvPowerSeries.constantCoeff (g i) = 0) ∧
    ∀ p : PrimeSpectrum (Deformation f g y),
      (wholeSpectrum = true ∨ IsOffOriginal p) → IsCohenMacaulayAt p

theorem main :
    ∀ (n m : ℕ) (f : Fin m → Series n),
      (∀ i, MvPowerSeries.constantCoeff (f i) = 0) → IsS2 (Original f) →
        HasCohenMacaulayDeformation f (id : Fin m → Fin m) false ∧
        HasCohenMacaulayDeformation f (fun _ : Fin m => (0 : Fin 1)) false ∧
        HasCohenMacaulayDeformation f (id : Fin m → Fin m) true ∧
        HasCohenMacaulayDeformation f (fun _ : Fin m => (0 : Fin 1)) true := by
  sorry

end OMA.S_mo_307021
