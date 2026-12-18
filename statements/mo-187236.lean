import Mathlib

/-!
# Unit averages of a local Weil index
Source: https://mathoverflow.net/questions/187236

Both integrals are computed with multiplicative Haar mass one on the units. We use
Ranga Rao's normalized Weil index, which divides the index of the quadratic
character x ↦ ψ(a x²) by the index of x ↦ ψ(x²). The given additive character has
conductor equal to the maximal ideal. The Gaussian integrals on the displayed balls
have stabilized at their indicated cutoffs. The factor q^(-n/2) accounts for the
absolute value of a = πⁿz in the ratio of unnormalized indices.

For residue characteristic two, the untwisted average is zero for even n and
vol(O)/(√q times the reference Gaussian) for odd n. The latter is the inverse
reference Weil index times the square root of the absolute value of 2. The reference
Gaussian can be calculated by rescaling its integration ball to O and averaging
modulo π^(2v(2)+3). In odd residue characteristic only the trivial twist for odd n
and the nontrivial quadratic twist for even n survive. The discussion on the page
suggests explicit formulas but does not supply the averages for general fields.
-/

namespace OMA.S_mo_187236

open MeasureTheory ValuativeRel
open scoped ValuativeRel

noncomputable def gaussian {K : Type} [Field K] [ValuativeRel K] [MeasurableSpace K]
    (ψ : AddChar K Circle) (μ : Measure K) (π : K) (m : ℕ) (a : K) : ℂ :=
  ∫ x in {x : K | valuation K (π ^ m * x) ≤ 1}, (ψ (a * x ^ 2) : ℂ) ∂μ

noncomputable def cutoff {K : Type} [Field K] [ValuativeRel K]
    [IsDiscreteValuationRing 𝒪[K]] : ℕ :=
  (IsDiscreteValuationRing.addVal 𝒪[K] 2).toNat + 1

noncomputable def normalizedIndex {K : Type} [Field K] [ValuativeRel K]
    [MeasurableSpace K] [IsDiscreteValuationRing 𝒪[K]]
    (ψ : AddChar K Circle) (μ : Measure K) (π : K) (n : ℕ) (z : 𝒪[K]ˣ) : ℂ :=
  ((Real.sqrt (Nat.card 𝓀[K]) : ℂ) ^ n)⁻¹ *
    (gaussian ψ μ π (cutoff (K := K) + n) (π ^ n * ((z : 𝒪[K]) : K)) /
      gaussian ψ μ π (cutoff (K := K)) 1)

noncomputable def oddValue {K : Type} [Field K] [ValuativeRel K]
    [MeasurableSpace K] [IsDiscreteValuationRing 𝒪[K]]
    (ψ : AddChar K Circle) (μ : Measure K) (π : K) : ℂ :=
  (μ.real {x : K | valuation K x ≤ 1} : ℂ) /
    ((Real.sqrt (Nat.card 𝓀[K]) : ℂ) * gaussian ψ μ π (cutoff (K := K)) 1)

theorem main : ∀ {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace 𝒪[K]ˣ] [BorelSpace 𝒪[K]ˣ]
    (ψ : AddChar K Circle) (μ : Measure K) (ν : Measure 𝒪[K]ˣ)
    [μ.IsAddHaarMeasure] [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (π : K), (valuation K).IsUniformizer π → Continuous ψ →
    (∀ x : K, valuation K x < 1 → ψ x = 1) →
    (∃ x : K, valuation K x ≤ 1 ∧ ψ x ≠ 1) →
    gaussian ψ μ π (cutoff (K := K)) 1 ≠ 0 ∧
    (∀ (n : ℕ) (z : 𝒪[K]ˣ) (m : ℕ), cutoff (K := K) + n ≤ m →
      gaussian ψ μ π m (π ^ n * ((z : 𝒪[K]) : K)) =
        gaussian ψ μ π (cutoff (K := K) + n) (π ^ n * ((z : 𝒪[K]) : K))) ∧
    (∀ n : ℕ,
      (2 : 𝓀[K]) = 0 →
      (∫ z, normalizedIndex ψ μ π n z ∂ν) =
        if Even n then 0 else oddValue ψ μ π) ∧
    (∀ (n : ℕ) (τ : 𝓀[K]ˣ →* Circle),
      (2 : 𝓀[K]) ≠ 0 →
      let I : ℂ := ∫ z, normalizedIndex ψ μ π n z *
        (τ (Units.map (IsLocalRing.residue 𝒪[K]).toMonoidHom z) : ℂ) ∂ν
      (Odd n → τ = 1 → I = oddValue ψ μ π) ∧
      (Odd n → τ ≠ 1 → I = 0) ∧
      (Even n → τ ≠ 1 → (∀ u, τ u ^ 2 = 1) → I = 1) ∧
      (Even n → (τ = 1 ∨ ∃ u, τ u ^ 2 ≠ 1) → I = 0)) := by
  sorry

end OMA.S_mo_187236
