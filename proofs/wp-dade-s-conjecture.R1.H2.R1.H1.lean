import OMAReductions.R_wp_dade_s_conjecture_R1_H2_R1

open OMA.S_wp_dade_s_conjecture

/-- Subgroup orders divide the ambient order, so the requested defect
cannot occur even before imposing the block condition. -/
private theorem count_above_valuation {G : Type} [Group G] [Finite G]
    {p d : ℕ} (hp : p.Prime) (hd : padicValNat p (Nat.card G) < d)
    (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G) (H : Subgroup G) :
    localCount p d P χ H = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hle : padicValNat p (Nat.card H) ≤ padicValNat p (Nat.card G) :=
    (padicValNat_dvd_iff_le (Nat.card_pos (α := G)).ne').mp
      (pow_padicValNat_dvd.trans H.card_subgroup_dvd_card)
  have : IsEmpty {φ : IrreducibleCharacter H //
      defect p φ = d ∧ InducesToBlock P H φ χ} := by
    refine ⟨fun φ => ?_⟩
    have hφ : defect p φ.val < d :=
      lt_of_le_of_lt ((Nat.sub_le _ _).trans hle) hd
    exact hφ.ne φ.property.1
  simp [localCount]

theorem OMA.solution : OMA.R_wp_dade_s_conjecture_R1_H2_R1.H1 := by
  intro G _ _ _ p hp _ _ P _ _ χ _ d hd
  classical
  unfold alternatingCount
  simp [count_above_valuation hp hd]
