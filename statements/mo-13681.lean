import Mathlib

/-!
# Cohomological characterization of CM curves

Source: https://mathoverflow.net/questions/13681
Credit: @chenyangsu

Question (Andrea Mori, after N. Katz, *p-adic interpolation of real analytic Eisenstein series*,
Ann. of Math. 104 (1976), where it is left open). Let `K` be a number field with a fixed embedding
`K → ℂ` and `E / K` an elliptic curve. If the Hodge decomposition
`H¹_dR(E, ℂ) = H^{1,0} ⊕ H^{0,1}` is induced by a splitting of the algebraic de Rham cohomology
`H¹_dR(E / K)`, must `E` have complex multiplication?
(In the MO comments the asker confirms that `K` is a finite extension of `ℚ` and that the
comparison uses a chosen, fixed embedding `K → ℂ`.)
We state the affirmative answer. The question has no answer on MathOverflow.

## Conventions

* `K : Subfield ℂ` with `[NumberField K]`: a number field, embedded in `ℂ` by the inclusion.
* Every elliptic curve over `K` is `K`-isomorphic to a curve `y² = 4x³ - g₂ x - g₃` with
  `g₂, g₃ ∈ K`, and by the uniformization theorem there is a lattice `Λ ⊂ ℂ` with
  `g₂(Λ) = g₂` and `g₃(Λ) = g₃`; conversely every lattice with `g₂(Λ), g₃(Λ) ∈ K` gives such a
  curve over `K`. A `K`-isomorphism of curves induces a `K`-linear isomorphism of algebraic de
  Rham cohomology compatible with the comparison isomorphism and the Hodge decomposition, and it
  preserves the endomorphism ring. So we quantify over Mathlib's `PeriodPair` `L`
  (lattice `Λ = ℤ ω₁ + ℤ ω₂`) with `L.g₂ ∈ K`, `L.g₃ ∈ K`, and take
  `E : y² = 4x³ - L.g₂ x - L.g₃` over `K`.
  The map `z ↦ (℘(z), ℘'(z))` (Mathlib: `PeriodPair.derivWeierstrassP_sq`) identifies `ℂ / Λ`
  with `E(ℂ)`, and `H₁(E(ℂ), ℤ) = Λ`.
* Algebraic de Rham cohomology: `H¹_dR(E / K)` has the `K`-basis `[dx/y]`, `[x dx/y]`, with Hodge
  filtration `F¹ = K · [dx/y]` (Katz 1973, A1.2). Under the comparison isomorphism
  `H¹_dR(E / K) ⊗_K ℂ ≅ Hom(H₁(E(ℂ), ℤ), ℂ)` (integration over cycles), since `dx/y = dz` and
  `x dx/y = ℘(z) dz = - dζ(z)`, the class `a [dx/y] + b [x dx/y]` has period
  `a ω - b η(ω)` on the cycle `ω ∈ Λ`, where `ζ` is the Weierstrass zeta function and
  `η(ω) = ζ(z + ω) - ζ(z)` its quasi-period. A class is determined by its periods on the basis
  `ω₁, ω₂` of `Λ`.
* Hodge decomposition: `H^{1,0} = ℂ · [dz]` (periods `ω`) and `H^{0,1} = ℂ · [dz̄]`
  (periods `conj ω`). `H^{1,0} = F¹ ⊗ ℂ` is always defined over `K`. The decomposition is induced by
  a splitting of `H¹_dR(E / K)` iff there is a `K`-line `V ⊂ H¹_dR(E / K)` with
  `V ⊗_K ℂ = H^{0,1}` (then automatically `H¹_dR(E / K) = F¹ ⊕ V`, because
  `H^{1,0} ∩ H^{0,1} = 0`), i.e. iff some `a [dx/y] + b [x dx/y]` with `a, b ∈ K` maps to a
  nonzero element `c [dz̄]` of `H^{0,1}`. This is `HodgeSplittingDefinedOver K L`.
* Complex multiplication: `End(E_ℂ) = {α ∈ ℂ | α Λ ⊆ Λ}`, and `E` has CM iff this ring is bigger
  than `ℤ`. This is geometric CM: for `E : y² = 4x³ - 4x` over `K = ℚ` the splitting is
  `ℚ`-rational (spanned by `[x dx/y]`), while the CM by `ℤ[i]` is not defined over `ℚ`, so the
  question must mean geometric CM.

Equivalently (Katz 1976, §1-§4), with `τ = ω₂ / ω₁`, the hypothesis says that
`(π / ω₁)² E₂*(τ)` lies in `K`, where `E₂*(τ) = E₂(τ) - 3 / (π Im τ)`. CM curves satisfy it by Masser
(1975); the converse is predicted by Grothendieck's period conjecture and is open.
-/

namespace OMA.S_mo_13681

open PeriodPair

/-- The Weierstrass zeta function of the lattice `Λ = L.lattice`:
`ζ(z) = 1/z + ∑_{l ∈ Λ, l ≠ 0} (1/(z - l) + 1/l + z/l²)`, an odd function with `ζ' = -℘`.
The summand at `l = 0` equals `1/z` because `1/0 = 0` in Lean (the same device as in Mathlib's
`PeriodPair.weierstrassP`). The summand is `z² / (l² (z - l))`, so the series converges
absolutely. -/
noncomputable def weierstrassZeta (L : PeriodPair) (z : ℂ) : ℂ :=
  ∑' l : L.lattice, (1 / (z - l) + 1 / (l : ℂ) + z / (l : ℂ) ^ 2)

/-- The quasi-period `η(ω) = ζ(z + ω) - ζ(z)` of `ζ` along a period `ω`, evaluated at the base
point `z = -ω/2` (not a lattice point when `ω` is `L.ω₁` or `L.ω₂`). -/
noncomputable def quasiPeriod (L : PeriodPair) (ω : ℂ) : ℂ :=
  weierstrassZeta L (ω / 2) - weierstrassZeta L (-ω / 2)

/-- The period over the cycle `ω` of the de Rham class `a [dx/y] + b [x dx/y]` of
`E : y² = 4x³ - L.g₂ x - L.g₃`: `∫ dx/y = ω` and `∫ x dx/y = ∫ ℘(z) dz = -η(ω)`. -/
noncomputable def deRhamPeriod (L : PeriodPair) (a b ω : ℂ) : ℂ :=
  a * ω - b * quasiPeriod L ω

/-- The Hodge decomposition of `H¹_dR(E, ℂ)` is induced by a splitting of `H¹_dR(E / K)`:
some class `a [dx/y] + b [x dx/y]` with `a, b ∈ K` equals a nonzero multiple `c [dz̄]` of the
generator of `H^{0,1}`, comparing periods on the basis `ω₁, ω₂` of `H₁(E(ℂ), ℤ)`. -/
def HodgeSplittingDefinedOver (K : Subfield ℂ) (L : PeriodPair) : Prop :=
  ∃ a b : K, ∃ c : ℂ, c ≠ 0 ∧
    deRhamPeriod L a b L.ω₁ = c * starRingEnd ℂ L.ω₁ ∧
    deRhamPeriod L a b L.ω₂ = c * starRingEnd ℂ L.ω₂

/-- `ℂ / Λ` has complex multiplication: some `α ∈ ℂ` that is not an integer satisfies
`α Λ ⊆ Λ`, i.e. `End(E_ℂ) ≠ ℤ`. -/
def HasCM (L : PeriodPair) : Prop :=
  ∃ α : ℂ, α ∉ Set.range (Int.cast : ℤ → ℂ) ∧ ∀ l ∈ L.lattice, α * l ∈ L.lattice

/-- Katz's question, affirmative form: if `E : y² = 4x³ - g₂(Λ) x - g₃(Λ)` is defined over the
number field `K ⊂ ℂ` and its Hodge decomposition is induced by a splitting of the algebraic de
Rham cohomology over `K`, then `E` has complex multiplication. -/
theorem main :
    ∀ (K : Subfield ℂ) [NumberField K] (L : PeriodPair),
      L.g₂ ∈ K → L.g₃ ∈ K → HodgeSplittingDefinedOver K L → HasCM L := by
  sorry

end OMA.S_mo_13681
