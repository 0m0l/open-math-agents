import OMAReductions.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1

namespace OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H2_R1

open Filter OMA.S_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem

/-- Dyadic-scale Heilbronn upper bound along the countable exponent sequence `ε = 1 / (k + 1)`:
for every `k : ℕ`, there exists `C > 0` such that `delta (2 ^ m) ≤ C / (2 ^ m) ^ (7 / 6 - 1 / (k + 1))`
for all sufficiently large `m`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ m : ℕ in atTop,
      delta (2 ^ m) ≤ C / ((2 ^ m : ℕ) : ℝ) ^ ((7 : ℝ) / 6 - 1 / ((k : ℝ) + 1))

/-- Eventual monotonicity of the Heilbronn triangle function `delta`: there exists `N₀` such that
`N₀ ≤ a ≤ b → delta b ≤ delta a`. -/
def H2 : Prop :=
  ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → a ≤ b → delta b ≤ delta a

theorem main : H1 → H2 →
    OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1.H2 := by
  intro hDyad hMono ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨C, hC, hCev⟩ := hDyad k
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hCev
  obtain ⟨N₀, hN₀⟩ := hMono
  let α : ℝ := (7 : ℝ) / 6 - 1 / ((k : ℝ) + 1)
  have hα_pos : 0 < α := by
    dsimp only [α]
    have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hα_le2 : α ≤ 2 := by
    dsimp only [α]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hα_ge : (7 : ℝ) / 6 - ε ≤ α := by
    dsimp only [α]
    linarith
  let K := max (max M₀ N₀) 1
  refine ⟨4 * C, by linarith, ?_⟩
  rw [eventually_atTop]
  refine ⟨2 ^ K, fun n hn => ?_⟩
  have h2K_pos : 0 < 2 ^ K := by positivity
  have hn_pos : 0 < n := lt_of_lt_of_le h2K_pos hn
  let m := Nat.log 2 n
  have h2m_le : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  have hn_lt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hm_ge : K ≤ m := (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) hn_pos.ne').mpr hn
  have hmM₀ : M₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm_ge
  have hmN₀ : N₀ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm_ge
  have h2m_ge_N₀ : N₀ ≤ 2 ^ m := le_trans hmN₀ (Nat.le_of_lt (Nat.lt_two_pow_self (n := m)))
  have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hn_le_2 : (n : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by
    have : n ≤ 2 * 2 ^ m := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    exact_mod_cast this
  have hrpow_n_le : (n : ℝ) ^ α ≤ 4 * ((2 ^ m : ℕ) : ℝ) ^ α := by
    calc (n : ℝ) ^ α
        ≤ (2 * ((2 ^ m : ℕ) : ℝ)) ^ α := Real.rpow_le_rpow hn_posR.le hn_le_2 hα_pos.le
      _ = (2 : ℝ) ^ α * ((2 ^ m : ℕ) : ℝ) ^ α := Real.mul_rpow (by norm_num) h2m_pos.le
      _ ≤ (2 : ℝ) ^ (2 : ℝ) * ((2 ^ m : ℕ) : ℝ) ^ α := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h2m_pos.le _)
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_le2
      _ = 4 * ((2 ^ m : ℕ) : ℝ) ^ α := by norm_num
  have hstep1 : delta n ≤ delta (2 ^ m) := hN₀ (2 ^ m) n h2m_ge_N₀ h2m_le
  have hstep2 : delta (2 ^ m) ≤ C / ((2 ^ m : ℕ) : ℝ) ^ α := hM₀ m hmM₀
  have hstep3 : C / ((2 ^ m : ℕ) : ℝ) ^ α ≤ (4 * C) / (n : ℝ) ^ α := by
    have hp1 : 0 < ((2 ^ m : ℕ) : ℝ) ^ α := Real.rpow_pos_of_pos h2m_pos _
    have hp2 : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_posR _
    rw [div_le_div_iff₀ hp1 hp2]
    calc C * (n : ℝ) ^ α
        ≤ C * (4 * ((2 ^ m : ℕ) : ℝ) ^ α) := mul_le_mul_of_nonneg_left hrpow_n_le hC.le
      _ = 4 * C * ((2 ^ m : ℕ) : ℝ) ^ α := by ring
  have hstep4 : (4 * C) / (n : ℝ) ^ α ≤ (4 * C) / (n : ℝ) ^ ((7 : ℝ) / 6 - ε) := by
    have hpow_le : (n : ℝ) ^ ((7 : ℝ) / 6 - ε) ≤ (n : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 hα_ge
    exact div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hn_posR _) hpow_le
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

end OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H2_R1
