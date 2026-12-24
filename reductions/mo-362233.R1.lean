import OMAStatements.S_mo_362233

namespace OMA.R_mo_362233_R1

open OMA.S_mo_362233
open scoped Manifold ContDiff

def H1 : Prop :=
  ∀ (a k : ℕ), 1 ≤ k →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace (E (4 * (a + 1))) X] [IsManifold 𝓘(ℝ, E (4 * (a + 1))) ∞ X],
      PositiveAtlas (4 * (a + 1)) X → RationallyFibers X (4 * (a + 1)) k → SignatureZero X a

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ m₀ : ℕ, ∀ a : ℕ, m₀ ≤ a + 1 →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace (E (4 * (a + 1))) X] [IsManifold 𝓘(ℝ, E (4 * (a + 1))) ∞ X],
      PositiveAtlas (4 * (a + 1)) X → SignatureZero X a → RationallyFibers X (4 * (a + 1)) k

theorem main : H1 → H2 → type_of% @OMA.S_mo_362233.main := by
  intro h1 h2 k hk
  obtain ⟨m₀, h⟩ := h2 k hk
  exact ⟨m₀, fun a ha X _ _ _ _ _ _ hX => ⟨h a ha X hX, h1 a k hk X hX⟩⟩

end OMA.R_mo_362233_R1