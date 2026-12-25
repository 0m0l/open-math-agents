import OMAReductions.R_Erdos852_erdos_852_parts_ii_R2

/-!
Split tail 1 ≤ j at j = 301.
-/

namespace OMA.R_Erdos852_erdos_852_parts_ii_R2_H2_R1

def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 301 → ∃ X : ℕ, ∀ x : ℕ, X ≤ x → ∀ n : ℕ, n < x → ∀ H : ℕ,
    Erdos852.DistinctGapRun n H → j * H ≤ Nat.log 2 x

def H2 : Prop :=
  ∀ j : ℕ, 301 < j → ∃ X : ℕ, ∀ x : ℕ, X ≤ x → ∀ n : ℕ, n < x → ∀ H : ℕ,
    Erdos852.DistinctGapRun n H → j * H ≤ Nat.log 2 x

theorem main : H1 → H2 → OMA.R_Erdos852_erdos_852_parts_ii_R2.H2 := by
  intro h1 h2 j hlo
  by_cases hle : j ≤ 301
  · exact h1 j hlo hle
  · exact h2 j (by omega)

end OMA.R_Erdos852_erdos_852_parts_ii_R2_H2_R1
