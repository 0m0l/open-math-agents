import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro a b _ _ _ _ _ _ _ hab h he
  rw [← he, Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b] at h
  obtain ⟨ha,hb⟩ : a % 5 = 0 ∧ b % 5 = 0 := (by decide : ∀ x y : Fin 5,
    let r := (x.val ^ 4 % 5 + y.val ^ 4 % 5) % 5; (r = 0 ∨ r = 3 ∨ r = 4) → x.val = 0 ∧ y.val = 0)
    ⟨a % 5, by omega⟩ ⟨b % 5, by omega⟩ h
  have := Nat.dvd_gcd (by omega : 5 ∣ a) (by omega : 5 ∣ b)
  change a.gcd b = 1 at hab
  omega
