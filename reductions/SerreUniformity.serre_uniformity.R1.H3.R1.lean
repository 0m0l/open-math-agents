import OMAReductions.R_SerreUniformity_serre_uniformity_R1

-- Credit: @Oceanswave

/-!
# Reduction R1 of `SerreUniformity.serre_uniformity.R1.H3`

Decomposes Bilu–Parent–Rebolledo's split-Cartan normaliser exclusion (`H3` of
`SerreUniformity.serre_uniformity.R1`) into:
* `H1`: structural dichotomy for two distinct prime-order subgroups `L₁, L₂` of `E(ℚ̄)` stabilised
  as a pair by `Gal(ℚ̄/ℚ)`: they intersect trivially (`L₁ ⊓ L₂ = ⊥`), and either every Galois
  automorphism fixes both `L₁` and `L₂` (pure split Cartan), or some `σ₀` swaps `L₁ ↔ L₂` and
  every product `σ * τ` of two swappers fixes both `L₁` and `L₂` (index-2 quadratic kernel);
* `H2`: exclusion of a pure split-Cartan pair (`L₁ ⊓ L₂ = ⊥`, both individually Galois-stable)
  for non-CM `E/ℚ` and primes `p > 37`;
* `H3`: exclusion of a strictly non-split-Cartan normaliser pair (`L₁ ⊓ L₂ = ⊥`, genuine swap
  `σ₀`, and swap-product stabilisation) for non-CM `E/ℚ` and primes `p > 37`.
-/

namespace OMA.R_SerreUniformity_serre_uniformity_R1_H3_R1

open scoped Classical

/-- Structural decomposition of two distinct prime-order subgroups `L₁, L₂` of `E(ℚ̄)` permuted
by `Gal(ℚ̄/ℚ)`: trivial intersection `L₁ ⊓ L₂ = ⊥` and pure split-Cartan vs. genuine-swap
index-2 dichotomy. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    ∀ L₁ L₂ : AddSubgroup (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
      Nat.card L₁ = p → Nat.card L₂ = p → L₁ ≠ L₂ →
      (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁ ∧
          L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂) ∨
        (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂ ∧
          L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁)) →
      L₁ ⊓ L₂ = ⊥ ∧
      ((∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂) ∨
        ((∃ σ₀ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
            L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ₀.toAlgHom) = L₂ ∧
              L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ₀.toAlgHom) = L₁) ∧
          ∀ σ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
            (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂ ∧
              L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁) →
            (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) τ.toAlgHom) = L₂ ∧
              L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) τ.toAlgHom) = L₁) →
            L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) (σ * τ).toAlgHom) = L₁ ∧
              L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) (σ * τ).toAlgHom) = L₂))

/-- Pure split-Cartan exclusion: for non-CM `E/ℚ` and prime `p > 37`, `E[p]` has no pair of
trivially intersecting order-`p` subgroups that are both individually Galois-stable. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ SerreUniformity.cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p →
      ¬ ∃ L₁ L₂ : AddSubgroup (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        L₁ ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        L₂ ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        Nat.card L₁ = p ∧ Nat.card L₂ = p ∧ L₁ ⊓ L₂ = ⊥ ∧
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂

/-- Strictly non-split-Cartan normaliser exclusion: for non-CM `E/ℚ` and prime `p > 37`, `E[p]`
has no pair of trivially intersecting order-`p` subgroups permuted by `Gal(ℚ̄/ℚ)` with a genuine
swap automorphism `σ₀` whose swap-products fix both subgroups. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ SerreUniformity.cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p →
      ¬ ∃ L₁ L₂ : AddSubgroup (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        L₁ ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        L₂ ≤ AddSubgroup.torsionBy _ (p : ℤ) ∧
        Nat.card L₁ = p ∧ Nat.card L₂ = p ∧ L₁ ⊓ L₂ = ⊥ ∧
        (∃ σ₀ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ₀.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ₀.toAlgHom) = L₁) ∧
        (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂) ∨
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁)) ∧
        (∀ σ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁) →
          (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) τ.toAlgHom) = L₂ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) τ.toAlgHom) = L₁) →
          L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) (σ * τ).toAlgHom) = L₁ ∧
            L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) (σ * τ).toAlgHom) = L₂)

theorem main : H1 → H2 → H3 → OMA.R_SerreUniformity_serre_uniformity_R1.H3 := by
  intro h1 h2 h3 E _ hj p hp hp37
  rintro ⟨L₁, L₂, ht1, ht2, hcard1, hcard2, hne, hact⟩
  obtain ⟨hinf, hsplit | ⟨hswap, hprod⟩⟩ := h1 E p hp L₁ L₂ hcard1 hcard2 hne hact
  · exact h2 E hj p hp hp37 ⟨L₁, L₂, ht1, ht2, hcard1, hcard2, hinf, hsplit⟩
  · exact h3 E hj p hp hp37 ⟨L₁, L₂, ht1, ht2, hcard1, hcard2, hinf, hswap, hact, hprod⟩

end OMA.R_SerreUniformity_serre_uniformity_R1_H3_R1
