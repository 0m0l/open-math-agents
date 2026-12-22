import OMAStatements.S_mo_510326

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_510326_R2

/-- If `n - 1` has at most two prime factors with multiplicity, then for large
odd `n` the fixed choice `k = 0`, `m = n - 1` meets the size and factor bounds. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N < n → Odd n → (n - 1).primeFactorsList.length ≤ 2 →
    3 ≤ n - 1 ∧ ((n - 1).primeFactorsList.length : ℝ) < Real.log (Real.log ((n - 1 : ℕ) : ℝ))

/-- The complementary case, where `n - 1` has more than two prime factors
with multiplicity. The exponent is not prescribed in this case. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N < n → Odd n → 2 < (n - 1).primeFactorsList.length →
    ∃ k m : ℕ, 3 ≤ m ∧ n = 2 ^ k + m ∧
      (m.primeFactorsList.length : ℝ) < Real.log (Real.log m)

/-- A cutoff beyond the double exponential makes the strict log-log bound
hold even when `n - 1` has exactly two prime factors. -/
theorem h1_proved : H1 := by
  obtain ⟨B, hB⟩ := exists_nat_gt (Real.exp (Real.exp 2))
  refine ⟨max 3 (B + 1), ?_⟩
  intro n hn _ hΩ
  have hn3 := lt_of_le_of_lt (le_max_left 3 (B + 1)) hn
  have hnB := lt_of_le_of_lt (le_max_right 3 (B + 1)) hn
  have hm3 : 3 ≤ n - 1 := by omega
  have hmB : B < n - 1 := by omega
  have hmB' : (B : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hmB
  have hm : Real.exp (Real.exp 2) < ((n - 1 : ℕ) : ℝ) := hB.trans hmB'
  have hmpos : 0 < ((n - 1 : ℕ) : ℝ) := (Real.exp_pos _).trans hm
  have hlog := (Real.lt_log_iff_exp_lt hmpos).2 hm
  have hlogpos := (Real.exp_pos _).trans hlog
  have hloglog := (Real.lt_log_iff_exp_lt hlogpos).2 hlog
  have hΩ' : ((n - 1).primeFactorsList.length : ℝ) ≤ 2 := by exact_mod_cast hΩ
  exact ⟨hm3, hΩ'.trans_lt hloglog⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_510326.main := by
  intro h1 h2
  obtain ⟨N₁, h₁⟩ := h1
  obtain ⟨N₂, h₂⟩ := h2
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn hnodd
  by_cases hΩ : (n - 1).primeFactorsList.length ≤ 2
  · obtain ⟨hm, hlt⟩ := h₁ n (lt_of_le_of_lt (le_max_left _ _) hn) hnodd hΩ
    refine ⟨0, n - 1, hm, ?_, hlt⟩
    rw [pow_zero]
    omega
  · exact h₂ n (lt_of_le_of_lt (le_max_right _ _) hn) hnodd (lt_of_not_ge hΩ)

end OMA.R_mo_510326_R2
