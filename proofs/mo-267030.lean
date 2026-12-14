import OMAStatements.S_mo_267030

open OMA.S_mo_267030

namespace OMA.P_mo_267030
end OMA.P_mo_267030

theorem OMA.solution : type_of% @OMA.S_mo_267030.main := by
  intro C
  refine ⟨⌈C⌉₊ + 2, by omega, ?_⟩
  intro T
  have hC : C < ((⌈C⌉₊ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil C
    push_cast
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈C⌉₊ + 2 := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈T⌉₊ := ⟨_, rfl⟩
  have hkT : T ≤ (k : ℝ) := hk ▸ Nat.le_ceil T
  refine ⟨((m * k + (m - 1) : ℕ) : ℝ), by positivity, ?_, ?_⟩
  · have : (k : ℝ) ≤ ((m * k + (m - 1) : ℕ) : ℝ) := by
      have hm1 : 1 ≤ m := by omega
      exact_mod_cast (show k ≤ m * k + (m - 1) by nlinarith)
    linarith
  · have hdiv : (m * k + (m - 1)) / m = k := by
      apply Nat.div_eq_of_lt_le
      · nlinarith
      · have : m - 1 < m := by omega
        nlinarith
    have hcount : count m ((m * k + (m - 1) : ℕ) : ℝ) = m * k := by
      unfold count
      rw [Nat.floor_div_eq_div, hdiv, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hcount]
    have hm1 : ((m - 1 : ℕ) : ℝ) = ((⌈C⌉₊ + 1 : ℕ) : ℝ) := by
      congr 1
      omega
    push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at hm1 ⊢
    rw [abs_sub_comm]
    rw [abs_of_nonneg (by linarith)]
    push_cast at hC
    linarith
