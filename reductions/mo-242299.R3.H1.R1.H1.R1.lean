import OMAReductions.R_mo_242299_R3_H1_R1

namespace OMA.R_mo_242299_R3_H1_R1_H1_R1

/-- The bottom has normal image modulo a term of the upper central series. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    Group.IsSolvable G →
    (¬ H.Normal ∧
      (∀ p a : ℕ, p.Prime → H.index ≠ p ^ a) ∧
      (∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤)) →
    ¬ Squarefree H.index →
    H.index.primeFactors.card ≤ 2 →
    (∃ n : ℕ, (H.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G n))).Normal) →
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ)

/-- The bottom has nonnormal image modulo every term of the upper central series. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    Group.IsSolvable G →
    (¬ H.Normal ∧
      (∀ p a : ℕ, p.Prime → H.index ≠ p ^ a) ∧
      (∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤)) →
    ¬ Squarefree H.index →
    H.index.primeFactors.card ≤ 2 →
    ¬ (∃ n : ℕ, (H.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G n))).Normal) →
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ)

theorem main : H1 → H2 → OMA.R_mo_242299_R3_H1_R1.H1 := by
  intro hnormal hremain G _ _ H hsolvable h hsq htwo
  by_cases hn : (∃ n : ℕ, (H.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G n))).Normal)
  · exact hnormal G H hsolvable h hsq htwo hn
  · exact hremain G H hsolvable h hsq htwo hn

end OMA.R_mo_242299_R3_H1_R1_H1_R1
