import OMAReductions.R_OeisA259667_conjecture_1_R3
import Mathlib

theorem lucas_step (n : ℕ) :
    n.centralBinom % 3 = (Nat.choose (2 * n % 3) (n % 3) * Nat.choose (2 * n / 3) (n / 3)) % 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := 2 * n) (k := n)
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact h

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R3.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ n = 3 * m + r := ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
    have hdig : Nat.digits 3 (3 * m + r) = r :: Nat.digits 3 m := by
      rw [Nat.digits_def' (by norm_num) hn]
      congr 2 <;> omega
    rw [lucas_step, hdig]
    have hm : 0 ≤ m := Nat.zero_le _
    interval_cases r
    · -- r = 0
      have h1 : 2 * (3 * m + 0) % 3 = 0 := by omega
      have h2 : (3 * m + 0) % 3 = 0 := by omega
      have h3 : 2 * (3 * m + 0) / 3 = 2 * m := by omega
      have h4 : (3 * m + 0) / 3 = m := by omega
      rw [h1, h2, h3, h4]
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp
      have := ih m (by omega); rw [Nat.centralBinom_eq_two_mul_choose] at this
      simp only [Nat.choose_zero_right, one_mul]
      rw [this]
      have hp : (3 * m + 0) % 2 = m % 2 := by omega
      rw [hp]
      simp
    · have h1 : 2 * (3 * m + 1) % 3 = 2 := by omega
      have h2 : (3 * m + 1) % 3 = 1 := by omega
      have h3 : 2 * (3 * m + 1) / 3 = 2 * m := by omega
      have h4 : (3 * m + 1) / 3 = m := by omega
      rw [h1, h2, h3, h4]
      have := ih m (by omega); rw [Nat.centralBinom_eq_two_mul_choose] at this
      have hc : Nat.choose 2 1 = 2 := by decide
      rw [hc, Nat.mul_mod, show (2 : ℕ) % 3 = 2 by rfl]
      rw [this]
      by_cases h2m : 2 ∈ Nat.digits 3 m
      · simp [h2m]
      · simp only [h2m, if_false, List.mem_cons, false_or]
        have : ¬ (2 = 1) := by omega
        simp only [this, if_false, false_or, h2m]
        by_cases hmo : m % 2 = 0
        · have : (3 * m + 1) % 2 = 1 := by omega
          simp [hmo, this]
        · have : (3 * m + 1) % 2 = 0 := by omega
          have hmo' : m % 2 = 1 := by omega
          simp [hmo', this]
    · have h1 : 2 * (3 * m + 2) % 3 = 1 := by omega
      have h2 : (3 * m + 2) % 3 = 2 := by omega
      rw [h1, h2]
      simp
