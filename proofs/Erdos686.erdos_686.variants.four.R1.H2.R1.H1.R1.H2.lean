import OMAReductions.R_Erdos686_erdos_686_variants_four_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_four_R1_H2_R1_H1_R1.H2 := by
  intro n k d hk hd
  have hmod : n % d = (k % d + (n - k) % d) % d := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hk]
  have h₁ := Nat.mod_lt k hd
  have h₂ := Nat.mod_lt (n - k) hd
  rw [hmod]
  by_cases h : d ≤ k % d + (n - k) % d
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show k % d + (n - k) % d - d < d by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)]
    omega
