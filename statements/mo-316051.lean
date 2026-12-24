import Mathlib

/-!
# MathOverflow 316051: Ideal class groups of real abelian number fields

Source: https://mathoverflow.net/questions/316051
Credit: @YevhenDiachenko0

Setting of the question (p. 13 of Thaine's paper): `K` is a real abelian number field, `Δ = Gal(K/ℚ)`,
`E` its unit group, `χ : Δ → ℤ_p^*` a non-trivial character, `e_χ = (1/|Δ|) ∑ χ(σ) σ⁻¹` the
idempotent, acting on the `p^k`-torsion group `E / E^(p^k)` (a `ℤ_p`-module). The question asks why
every `η ∈ E` with `η E^(p^k) ∈ e_χ (E / E^(p^k))` satisfies `σ(η) ≡ η^(χ(σ)) mod E^(p^k)` for all
`σ ∈ Δ`; `main` states exactly this. Conventions: `E = (𝓞 K)ˣ` with the Galois action `act`; real
abelian = Galois over `ℚ`, totally real, commutative Galois group; `1/|Δ|` is an element `d` of
`ℤ_[p]` with `d * |Δ| = 1` (so `p ∤ |Δ|`, implicit in the formula for `e_χ`); a `p`-adic exponent
acts on `E / E^(p^k)` through any integer with the same residue modulo `p^k`
(`PadicInt.toZModPow k`), and congruence modulo `E^(p^k)` means equality up to a `p^k`-th power of a
unit. The hypothesis is the second description of the elements `η` in the post (membership of
`η E^(p^k)` in `e_χ (E / E^(p^k))`), the one the congruence directly refers to; `k` is arbitrary.
-/

namespace OMA.S_mo_316051

open NumberField

/-- The action of `σ ∈ Gal(K/ℚ)` on the unit group `E = (𝓞 K)ˣ`. -/
noncomputable def act (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) : (𝓞 K)ˣ →* (𝓞 K)ˣ :=
  Units.map (MulSemiringAction.toRingHom (K ≃ₐ[ℚ] K) (𝓞 K) σ).toMonoidHom

/-- `η E^(p^k)` lies in `e_χ (E / E^(p^k))`, where `e_χ = d * ∑ τ, χ τ • τ⁻¹` and `d = 1 / |Δ|` in
`ℤ_[p]`: there is a unit `ν` with `η ≡ ∏ τ, (τ⁻¹ ν) ^ (c τ)` modulo `p^k`-th powers of units, where
the integers `c τ` reduce to `d * χ τ` modulo `p^k` (the `ℤ_[p]`-module structure of the
`p^k`-torsion group `E / E^(p^k)`). -/
def InChiPart (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (χ : (K ≃ₐ[ℚ] K) →* ℤ_[p]ˣ) (d : ℤ_[p]) (k : ℕ) (η : (𝓞 K)ˣ) : Prop :=
  ∃ (ν : (𝓞 K)ˣ) (c : (K ≃ₐ[ℚ] K) → ℤ),
    (∀ τ, (c τ : ZMod (p ^ k)) = PadicInt.toZModPow k (d * (χ τ : ℤ_[p]))) ∧
    ∃ u : (𝓞 K)ˣ, η = (∏ τ : K ≃ₐ[ℚ] K, act K τ⁻¹ ν ^ c τ) * u ^ (p ^ k)

theorem main : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [NumberField.IsTotallyReal K],
    (∀ σ τ : K ≃ₐ[ℚ] K, σ * τ = τ * σ) →
    ∀ (p : ℕ) [Fact p.Prime] (χ : (K ≃ₐ[ℚ] K) →* ℤ_[p]ˣ), χ ≠ 1 →
    ∀ (d : ℤ_[p]), d * (Nat.card (K ≃ₐ[ℚ] K) : ℤ_[p]) = 1 →
    ∀ (k : ℕ) (η : (𝓞 K)ˣ), InChiPart K p χ d k η →
    ∀ (σ : K ≃ₐ[ℚ] K) (n : ℤ), (n : ZMod (p ^ k)) = PadicInt.toZModPow k (χ σ : ℤ_[p]) →
      ∃ u : (𝓞 K)ˣ, act K σ η = η ^ n * u ^ (p ^ k) := by
  sorry

end OMA.S_mo_316051
