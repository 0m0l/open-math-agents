import OMAReductions.R_wp_dade_s_conjecture_R1_H2_R1

-- Credit: @ordinarybob
-- Every irreducible character of any subgroup H ≤ G has p-defect ≤ v_p(|H|) ≤ v_p(|G|),
-- so for d > v_p(|G|) every localCount vanishes and alternatingCount = 0.

open OMA.S_wp_dade_s_conjecture

theorem OMA.solution : OMA.R_wp_dade_s_conjecture_R1_H2_R1.H1 := by
  intro G _ _ _ p hp _ _ P _ _ χ _ d hd
  classical
  have : Fact p.Prime := ⟨hp⟩
  unfold alternatingCount
  have hloc : ∀ H : Subgroup G, localCount p d P χ H = 0 := by
    intro H
    have hcard_dvd : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
    have hcard_le : padicValNat p (Nat.card H) ≤ padicValNat p (Nat.card G) :=
      (padicValNat_dvd_iff_le Nat.card_pos.ne').mp (pow_padicValNat_dvd.trans hcard_dvd)
    have : IsEmpty {φ : IrreducibleCharacter H // defect p φ = d ∧ InducesToBlock P H φ χ} := by
      refine ⟨fun ⟨φ, hdef, _⟩ => ?_⟩
      have hle : defect p φ ≤ padicValNat p (Nat.card H) := Nat.sub_le _ _
      omega
    unfold localCount
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  simp [hloc]
