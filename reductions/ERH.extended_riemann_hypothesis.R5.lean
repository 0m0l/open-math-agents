import FormalConjectures.Millennium.RiemannHypothesis
import Mathlib

/-!
# Galois Closure Reduction of the Extended Riemann Hypothesis (Aramata-Brauer)

Reduces `ERH.extended_riemann_hypothesis` (for every number field `K` in any universe,
every zero of `ζ_K` in `0 < Re s < 1` has `Re s = 1/2`) to Galois number fields in `Type`:

- `H1` (Aramata-Brauer zero transfer): whenever `K₀` embeds into a Galois number field
  `L / ℚ`, every critical-strip zero of a Dedekind zeta function of `K₀` is also a zero
  of any Dedekind zeta function of `L` (reflecting the entirety of `ζ_L / ζ_{K₀}`).
- `H2` (ERH for Galois number fields): every Galois number field `L : Type` admits a
  Dedekind zeta continuation `Z_L` and satisfies `ERH.ExtendedRiemannHypothesis L`.

In `main`, we embed any number field `K` into `AlgebraicClosure ℚ`, take its finite
Galois normal closure `L := IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)`
in `Type`, transfer `ζ_K` to the `Type`-valued isomorphic image `K₀` via
`dedekindZeta_eq_of_ringEquiv`, and apply `H1` and `H2`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R5

open NumberField

private theorem dedekindZeta_eq_of_ringEquiv {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃+* L) :
    dedekindZeta K = dedekindZeta L := by
  let r : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e
  let i : Ideal (𝓞 K) ≃ Ideal (𝓞 L) :=
    (Ideal.relIsoOfBijective r.toRingHom r.bijective).symm.toEquiv
  have hnorm (I : Ideal (𝓞 K)) : Ideal.absNorm I = Ideal.absNorm (i I) :=
    Nat.card_congr (Ideal.quotientEquiv I (i I) r rfl).toEquiv
  have hcard (n : ℕ) : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = n} :=
    Nat.card_congr (Equiv.subtypeEquiv i fun I ↦ by rw [hnorm])
  funext s
  simp only [dedekindZeta, LSeries, LSeries.term]
  congr 1
  funext n
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, hcard n]

/-- Aramata-Brauer zero transfer: whenever a number field `K₀` embeds into a Galois
number field `L / ℚ`, every critical-strip zero of `ζ_{K₀}` is also a zero of `ζ_L`. -/
def H1 : Prop :=
  ∀ (K₀ L : Type) [Field K₀] [NumberField K₀] [Field L] [NumberField L] [IsGalois ℚ L],
    Nonempty (K₀ →+* L) →
    ∀ (Z_K Z_L : ℂ → ℂ), ERH.IsDedekindZeta K₀ Z_K → ERH.IsDedekindZeta L Z_L →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → Z_K s = 0 → Z_L s = 0

/-- Existence of Dedekind zeta continuation and the Extended Riemann Hypothesis for
every Galois number field `L / ℚ`. -/
def H2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
    (∃ Z_L : ℂ → ℂ, ERH.IsDedekindZeta L Z_L) ∧ ERH.ExtendedRiemannHypothesis L

theorem main :
    H1 → H2 → type_of% @ERH.extended_riemann_hypothesis := by
  intro h1 h2 K _ _ Z hZ s hs0 hs1 hZs
  let φ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)
  have : NumberField L := { to_finiteDimensional := inferInstance }
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : Normal ℚ (AlgebraicClosure ℚ) := ⟨fun _ ↦ IsAlgClosed.splits _⟩
  have : Normal ℚ L := normalClosure.normal ℚ K (AlgebraicClosure ℚ)
  have : IsGalois ℚ L := ⟨⟩
  let K₀ : IntermediateField ℚ (AlgebraicClosure ℚ) := φ.fieldRange
  have e : K ≃+* K₀ := (AlgEquiv.ofInjectiveField φ).toRingEquiv
  have hK₀_fd : FiniteDimensional ℚ K₀ :=
    Module.Finite.equiv (AlgEquiv.ofInjectiveField φ).toLinearEquiv
  have : NumberField K₀ := { to_finiteDimensional := hK₀_fd }
  have hsub : K₀ ≤ L := φ.fieldRange_le_normalClosure
  let emb : K₀ →+* L := (IntermediateField.inclusion hsub).toRingHom
  have hZ₀ : ERH.IsDedekindZeta K₀ Z := by
    refine ⟨hZ.1, fun w hw ↦ ?_⟩
    rw [hZ.2 w hw, dedekindZeta_eq_of_ringEquiv e]
  obtain ⟨⟨Z_L, hZL⟩, hERH_L⟩ := h2 L
  have hZLs : Z_L s = 0 := h1 K₀ L ⟨emb⟩ Z Z_L hZ₀ hZL s hs0 hs1 hZs
  exact hERH_L Z_L hZL s hs0 hs1 hZLs

end OMA.R_ERH_extended_riemann_hypothesis_R5
