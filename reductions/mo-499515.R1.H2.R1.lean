import OMAReductions.R_mo_499515_R1

namespace OMA.R_mo_499515_R1_H2_R1

open scoped Pointwise

/-- Solvable amenable case (`Group.IsSolvable G`). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G], Group.IsSolvable G →
    (¬ ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H) →
    ∀ (S : Finset G), 1 ∈ S → (∀ g ∈ S, g⁻¹ ∈ S) →
      Subgroup.closure (S : Set G) = ⊤ →
      (∀ δ : ℝ, 0 < δ → ∃ A : Finset G, A.Nonempty ∧
        ((A * S).card : ℝ) < (1 + δ) * (A.card : ℝ)) →
      ∀ (K ε : ℝ), 1 ≤ K → 0 < ε →
        ∃ n₀ : ℕ, ∀ n ≥ n₀,
          K * ((S ^ n).card : ℝ) ≤ ((S ^ ⌊(1 + ε) * (n : ℝ)⌋₊).card : ℝ)

/-- Non-solvable amenable case (`¬ Group.IsSolvable G`). -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G], ¬ Group.IsSolvable G →
    (¬ ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H) →
    ∀ (S : Finset G), 1 ∈ S → (∀ g ∈ S, g⁻¹ ∈ S) →
      Subgroup.closure (S : Set G) = ⊤ →
      (∀ δ : ℝ, 0 < δ → ∃ A : Finset G, A.Nonempty ∧
        ((A * S).card : ℝ) < (1 + δ) * (A.card : ℝ)) →
      ∀ (K ε : ℝ), 1 ≤ K → 0 < ε →
        ∃ n₀ : ℕ, ∀ n ≥ n₀,
          K * ((S ^ n).card : ℝ) ≤ ((S ^ ⌊(1 + ε) * (n : ℝ)⌋₊).card : ℝ)

theorem main : H1 → H2 → OMA.R_mo_499515_R1.H2 := by
  intro h1 h2 G _ _ hG S hS hsym hgen hfol K ε hK hε
  by_cases hsol : Group.IsSolvable G
  · exact h1 G hsol hG S hS hsym hgen hfol K ε hK hε
  · exact h2 G hsol hG S hS hsym hgen hfol K ε hK hε

end OMA.R_mo_499515_R1_H2_R1
