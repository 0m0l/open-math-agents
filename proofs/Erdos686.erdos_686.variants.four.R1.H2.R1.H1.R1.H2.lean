import OMAReductions.R_Erdos686_erdos_686_variants_four_R1_H2_R1_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_four_R1_H2_R1_H1_R1.H2 := by
  intro n k d hk hd
  have eq : n % d = (k % d + (n-k) % d) % d := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hk]
  have h1 := Nat.mod_lt k hd
  have h2 := Nat.mod_lt (n-k) hd
  by_cases h : d ≤ k % d + (n-k) % d
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : k % d + (n-k) % d - d < d)] at eq
    omega
  · rw [Nat.mod_eq_of_lt (by omega : k % d + (n-k) % d < d)] at eq
    omega

