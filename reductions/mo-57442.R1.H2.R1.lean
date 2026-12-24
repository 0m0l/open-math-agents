import OMAReductions.R_mo_57442_R1

/-!
Split `mo-57442.R1.H2` (odd degree `k`) into:
- `H1`: first Betti number (`k = 1`).
- `H2`: odd degrees at least three (`3 ≤ k`).
-/

namespace OMA.R_mo_57442_R1_H2_R1

open OMA.S_mo_57442 AlgebraicTopology CategoryTheory

/-- First odd degree (`k = 1`). -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (A : Atlas 4 M) (g : M → Coefficients 4),
    SmoothAtlas A → SmoothMetric A g → AlmostKahler A g → Einstein A g →
    ¬ ((∀ k : ℕ, Odd k → Module.Finite ℚ (BettiSpace M k)) ∧
      (∃ e : M ≃ₜ M, ∀ k : ℕ, Odd k →
        let F := (singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)
        let f := TopCat.ofHom (⟨e, e.continuous⟩ : C(M, M))
        (F.map (f ≫ f)).hom = -(LinearMap.id : BettiSpace M k →ₗ[ℚ] BettiSpace M k))) →
    Module.Finite ℚ (BettiSpace M 1) ∧ Even (Module.finrank ℚ (BettiSpace M 1))

/-- Higher odd degrees (`3 ≤ k`). -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (A : Atlas 4 M) (g : M → Coefficients 4),
    SmoothAtlas A → SmoothMetric A g → AlmostKahler A g → Einstein A g →
    ¬ ((∀ k : ℕ, Odd k → Module.Finite ℚ (BettiSpace M k)) ∧
      (∃ e : M ≃ₜ M, ∀ k : ℕ, Odd k →
        let F := (singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)
        let f := TopCat.ofHom (⟨e, e.continuous⟩ : C(M, M))
        (F.map (f ≫ f)).hom = -(LinearMap.id : BettiSpace M k →ₗ[ℚ] BettiSpace M k))) →
    ∀ k : ℕ, Odd k → 3 ≤ k →
      Module.Finite ℚ (BettiSpace M k) ∧ Even (Module.finrank ℚ (BettiSpace M k))

theorem main : H1 → H2 → OMA.R_mo_57442_R1.H2 := by
  intro h1 h2 M _ _ _ A g hA hg hAK hE hnsym k hk
  by_cases hk1 : k = 1
  · subst k
    exact h1 M A g hA hg hAK hE hnsym
  · obtain ⟨r, hr⟩ := hk
    exact h2 M A g hA hg hAK hE hnsym k ⟨r, hr⟩ (by omega)

end OMA.R_mo_57442_R1_H2_R1
