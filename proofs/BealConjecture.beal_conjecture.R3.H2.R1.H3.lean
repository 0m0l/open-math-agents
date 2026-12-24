import OMAReductions.R_BealConjecture_beal_conjecture_R3_H2_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H2_R1.H3 := by
  intro a b _ _ _ _ _ hab _ _ _ h13 h
  rw [← h, ← ZMod.val_natCast] at h13
  simp only [Nat.cast_add, Nat.cast_pow] at h13
  exact (by decide : ∀ x y : ZMod 13, ¬ (x = 0 ∧ y = 0) →
    let v := (x ^ 4 + y ^ 4).val; ¬ (v = 0 ∨ v = 7 ∨ v = 8 ∨ v = 11)) ↑a ↑b
    (fun ⟨ha, hb⟩ => (by decide : ¬ 13 ∣ 1) (hab.gcd_eq_one ▸ Nat.dvd_gcd
      ((ZMod.natCast_eq_zero_iff a 13).mp ha) ((ZMod.natCast_eq_zero_iff b 13).mp hb))) h13
