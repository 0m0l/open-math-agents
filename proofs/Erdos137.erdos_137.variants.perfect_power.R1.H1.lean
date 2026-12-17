import OMAReductions.R_Erdos137_erdos_137_variants_perfect_power_R1
open Finset in
theorem OMA.solution : OMA.R_Erdos137_erdos_137_variants_perfect_power_R1.H1 := by
  intro n x l hl hp
  rw [show Ioc n (n + 2) = {n + 1, n + 2} by ext; simp; omega, prod_pair (by omega)] at hp
  have c : Nat.Coprime (n + 1) (n + 2) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (by simp [gcd_eq_nat_gcd, c.gcd_eq_one]) hp
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (by simp [gcd_eq_nat_gcd, c.symm.gcd_eq_one]) ((mul_comm _ _).trans hp)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have h1 : a + 1 ≤ b := lt_of_pow_lt_pow_left₀ _ (by omega) (by omega : a ^ (m + 2) < b ^ (m + 2))
  have h2 : 1 ≤ a := by rcases a with _ | a <;> simp at ha ⊢
  have := Nat.pow_le_pow_left h1 (m + 2)
  have := Nat.pow_le_pow_left (Nat.le_succ a) m
  have := Nat.one_le_pow m a h2
  simp only [pow_add] at *
  nlinarith
