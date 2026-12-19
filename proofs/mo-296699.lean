import OMAStatements.S_mo_296699

open OMA.S_mo_296699

theorem OMA.solution : type_of% @OMA.S_mo_296699.main := by
  intro p ℓ hℓ hp hne
  rw [PadicInt.isUnit_iff, PadicInt.norm_def]
  have hndvd : ¬(ℓ ∣ p) := by
    intro hdvd
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
    · exact hℓ.out.ne_one h1
    · exact hne h2.symm
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hval : padicValRat ℓ (p : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hndvd]
    rfl
  change ‖((p : ℤ_[ℓ]) : ℚ_[ℓ])‖ = 1
  rw [PadicInt.coe_natCast, ← Rat.cast_natCast (α := ℚ_[ℓ]) p]
  change ((padicNormE ((p : ℚ) : ℚ_[ℓ]) : ℚ) : ℝ) = 1
  rw [padicNormE.eq_padic_norm', padicNorm.eq_zpow_of_nonzero hp_ne, hval]
  simp
