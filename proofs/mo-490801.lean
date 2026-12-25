import OMAStatements.S_mo_490801

/-!
Source: https://mathoverflow.net/questions/490801
Credit: @Kay0k1

Degree zero for finite extensions in canonical subgroup-quotient form. Using the standard reciprocal-order formula for finite-group L2 Betti zero, this proves multiplicativity without assuming a split extension. No higher degrees or infinite groups.
-/

theorem OMA.solution : type_of% @OMA.S_mo_490801.main := by
  intro G _ _ H _
  have e := H.card_eq_card_quotient_mul_card_subgroup
  calc
    _ = ((Nat.card (G ⧸ H) * Nat.card H : ℕ) : ℚ)⁻¹ := by rw [← e]
    _ = _ := by simp [mul_comm]
