import OMAReductions.R_PartitionParity_zheng_odd_R3

/-!
Credit: @bigdegenenergy for the reduced-form formulation of the witness bound.
This separates the effective odd-witness theorem of Ono–Swaminathan from
 the classical identification of ideal classes with reduced forms.
-/

namespace OMA.R_PartitionParity_zheng_odd_R3_H1_R1

open Nat Polynomial

/-- Ono–Swaminathan's effective bound, in terms of the ideal class number. -/
def H1 : Prop :=
  ∀ (D : ℕ) (hD : 1 < D), Squarefree D → D % 24 = 23 →
    haveI : Fact (Irreducible (X ^ 2 + C (D : ℚ))) :=
      ⟨irreducible_X_sq_add_C_of_pos (Nat.cast_pos.2 (by omega))⟩
    ∃ m : ℕ, m.Coprime 6 ∧
      m ≤ 12 * NumberField.classNumber (AdjoinRoot (X ^ 2 + C (D : ℚ))) + 2 ∧
      Odd (partitionNumber ((D * m ^ 2 + 1) / 24))

/-- The reduced-form class number formula for negative fundamental discriminants. -/
def H2 : Prop :=
  ∀ (D : ℕ) (hD : 0 < D), Squarefree D → D % 4 = 3 →
    haveI : Fact (Irreducible (X ^ 2 + C (D : ℚ))) :=
      ⟨irreducible_X_sq_add_C_of_pos (Nat.cast_pos.2 hD)⟩
    NumberField.classNumber (AdjoinRoot (X ^ 2 + C (D : ℚ))) =
      {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard

theorem main : H1 → H2 → OMA.R_PartitionParity_zheng_odd_R3.H1 := by
  intro hw hc D hsf h23
  have hD : 1 < D := by omega
  have h4 : D % 4 = 3 := by omega
  obtain ⟨m, hm, hb, ho⟩ := hw D hD hsf h23
  have he := hc D (by omega) hsf h4
  rw [he] at hb
  exact ⟨m, hm, hb, ho⟩

end OMA.R_PartitionParity_zheng_odd_R3_H1_R1
