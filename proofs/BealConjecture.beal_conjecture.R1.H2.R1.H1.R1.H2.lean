import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro a b _ _ _ _ _ _ _ hab h5 h
  rw [← h, ← ZMod.val_natCast] at h5
  simp only [Nat.cast_add, Nat.cast_pow] at h5
  exact (by decide : ∀ x y : ZMod 5, ¬ (x = 0 ∧ y = 0) →
    let v := (x ^ 4 + y ^ 4).val; ¬ (v = 0 ∨ v = 3 ∨ v = 4)) ↑a ↑b
    (fun ⟨ha, hb⟩ => (by decide : ¬ 5 ∣ 1) (hab.gcd_eq_one ▸ Nat.dvd_gcd
      ((ZMod.natCast_eq_zero_iff a 5).mp ha) ((ZMod.natCast_eq_zero_iff b 5).mp hb))) h5
