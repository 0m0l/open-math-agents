import OMAReductions.R_mse_23945_R2

namespace OMA.R_mse_23945_R2_H2_R1

open OMA.S_mse_23945

/-- Four-vertex case: connected separable partial 2-trees with connected complement on `|V| = 4`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V], Fintype.card V = 4 →
    ∀ G H : SimpleGraph V,
      ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
      G.Connected → Gᶜ.Connected →
      (∃ c : V, ¬ (G.induce {u : V | u ≠ c}).Connected) →
      Nonempty (G ≃g H)

/-- General case: connected separable partial 2-trees with connected complement on `|V| ≥ 5`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V], 5 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V,
      ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
      G.Connected → Gᶜ.Connected →
      (∃ c : V, ¬ (G.induce {u : V | u ≠ c}).Connected) →
      Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_mse_23945_R2.H2 := by
  intro h1 h2 V _ hV G H hK4G hK4H hD hG hGc hcut
  by_cases h4 : Fintype.card V = 4
  · exact h1 V h4 G H hK4G hK4H hD hG hGc hcut
  · exact h2 V (by omega) G H hK4G hK4H hD hG hGc hcut

end OMA.R_mse_23945_R2_H2_R1
