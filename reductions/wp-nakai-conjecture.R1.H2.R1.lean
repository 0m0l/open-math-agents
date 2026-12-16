import OMAReductions.R_wp_nakai_conjecture_R1

namespace OMA.R_wp_nakai_conjecture_R1_H2_R1

open OMA.S_wp_nakai_conjecture

/-- Complex affine surface case (`ringKrullDim A = 2`) of Nakai's conjecture. -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsReduced A] [Algebra.FiniteType ℂ A],
    Nontrivial A → ¬ Function.Surjective (algebraMap ℂ A) →
    IsNoetherianRing A → Algebra.FinitePresentation ℂ A →
    ringKrullDim A = (2 : WithBot ℕ∞) →
    (∀ D : Module.End ℂ A, HasOrderAtMost 1 D ↔
      ∃ (d : Derivation ℂ A A) (c : A), D = d.toLinearMap + Algebra.lmul ℂ A c) →
    (∀ (n : ℕ) (D : Module.End ℂ A),
      HasOrderAtMost n D → D ∈ generatedByDerivations A) →
    Algebra.Smooth ℂ A

/-- Higher-dimensional complex affine varieties (`ringKrullDim A ≥ 3`) in Nakai's conjecture. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsReduced A] [Algebra.FiniteType ℂ A],
    Nontrivial A → ¬ Function.Surjective (algebraMap ℂ A) →
    IsNoetherianRing A → Algebra.FinitePresentation ℂ A →
    (3 : WithBot ℕ∞) ≤ ringKrullDim A →
    (∀ D : Module.End ℂ A, HasOrderAtMost 1 D ↔
      ∃ (d : Derivation ℂ A A) (c : A), D = d.toLinearMap + Algebra.lmul ℂ A c) →
    (∀ (n : ℕ) (D : Module.End ℂ A),
      HasOrderAtMost n D → D ∈ generatedByDerivations A) →
    Algebra.Smooth ℂ A

theorem main : H1 → H2 → OMA.R_wp_nakai_conjecture_R1.H2 := by
  intro hSurf hHigh A _ _ _ _ hnt hsurj hnoeth hfp hdim1 hord1 hgen
  by_cases h2 : ringKrullDim A = (2 : WithBot ℕ∞)
  · exact hSurf A hnt hsurj hnoeth hfp h2 hord1 hgen
  · have h3 : (3 : WithBot ℕ∞) ≤ ringKrullDim A := by
      cases hd : ringKrullDim A with
      | bot =>
        rw [hd] at hdim1
        exact absurd hdim1 (by decide)
      | coe d =>
        cases d with
        | top => simp
        | coe m =>
          rw [hd] at hdim1 h2
          have hm1 : 1 < m := by
            have h' : ((1 : ℕ) : ℕ∞) < (m : ℕ∞) := WithBot.coe_lt_coe.mp hdim1
            exact Nat.cast_lt.mp h'
          have hm_ne : m ≠ 2 := by
            intro hm; subst hm; exact h2 rfl
          have hm3 : 3 ≤ m := by omega
          exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hm3)
    exact hHigh A hnt hsurj hnoeth hfp h3 hord1 hgen

end OMA.R_wp_nakai_conjecture_R1_H2_R1
