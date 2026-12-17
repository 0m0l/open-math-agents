import OMAReductions.R_SerreUniformity_serre_uniformity_R1_H3_R1

-- Credit: @Oceanswave

/-!
# Proof of `SerreUniformity.serre_uniformity.R1.H3.R1.H1`

Proves the structural dichotomy for two distinct prime-order subgroups `L₁, L₂` of `E(ℚ̄)`
stabilised as a pair by `Gal(ℚ̄/ℚ)`:
1. By Lagrange's theorem (`AddSubgroup.card_dvd_of_le`), `Nat.card (L₁ ⊓ L₂)` divides the prime
   `p`; since `L₁ ≠ L₂`, it cannot equal `p`, so `L₁ ⊓ L₂ = ⊥`.
2. Either every Galois automorphism fixes both `L₁` and `L₂`, or some `σ₀` swaps `L₁ ↔ L₂`,
   and by functoriality of `WeierstrassCurve.Affine.Point.map` (`Point.map_map` and
   `AddSubgroup.map_map`), any product `σ * τ` of two swapping automorphisms fixes both `L₁`
   and `L₂`.
-/

namespace OMA.SerreUniformitySplitCartanStructureH1

open scoped Classical

private lemma split_cartan_normaliser_structure :
    OMA.R_SerreUniformity_serre_uniformity_R1_H3_R1.H1 := by
  intro E _ p hp L₁ L₂ hcard1 hcard2 hne hact
  have _ : Finite L₁ := Nat.finite_of_card_ne_zero (hcard1.symm ▸ hp.ne_zero)
  have _ : Finite L₂ := Nat.finite_of_card_ne_zero (hcard2.symm ▸ hp.ne_zero)
  have hdvd : Nat.card (L₁ ⊓ L₂ : AddSubgroup _) ∣ p :=
    hcard1 ▸ AddSubgroup.card_dvd_of_le (inf_le_left : L₁ ⊓ L₂ ≤ L₁)
  have hinf : L₁ ⊓ L₂ = ⊥ := by
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
    · exact AddSubgroup.eq_bot_of_card_eq (L₁ ⊓ L₂) h1
    · exfalso
      have hL1 : L₁ ⊓ L₂ = L₁ :=
        AddSubgroup.eq_of_le_of_card_ge inf_le_left (by rw [hcard1, hp'])
      have hL2 : L₁ ⊓ L₂ = L₂ :=
        AddSubgroup.eq_of_le_of_card_ge inf_le_right (by rw [hcard2, hp'])
      exact hne (hL1.symm.trans hL2)
  refine ⟨hinf, ?_⟩
  by_cases hall : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁ ∧
        L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂
  · exact Or.inl hall
  · right
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        ¬ (L₁.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₁ ∧
          L₂.map (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom) = L₂) :=
      Classical.not_forall.mp hall
    refine ⟨⟨σ₀, (hact σ₀).resolve_left hσ₀⟩, ?_⟩
    rintro σ τ ⟨hσ1, hσ2⟩ ⟨hτ1, hτ2⟩
    have hhom : (σ * τ).toAlgHom = σ.toAlgHom.comp τ.toAlgHom := by
      ext x
      rfl
    have hmap : WeierstrassCurve.Affine.Point.map (W' := E) (σ * τ).toAlgHom =
        (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom).comp
          (WeierstrassCurve.Affine.Point.map (W' := E) τ.toAlgHom) := by
      ext P
      rw [hhom, AddMonoidHom.comp_apply]
      exact (WeierstrassCurve.Affine.Point.map_map (W' := E) τ.toAlgHom σ.toAlgHom P).symm
    exact ⟨by rw [hmap, ← AddSubgroup.map_map, hτ1, hσ2],
      by rw [hmap, ← AddSubgroup.map_map, hτ2, hσ1]⟩

end OMA.SerreUniformitySplitCartanStructureH1

theorem OMA.solution :
    OMA.R_SerreUniformity_serre_uniformity_R1_H3_R1.H1 :=
  OMA.SerreUniformitySplitCartanStructureH1.split_cartan_normaliser_structure
