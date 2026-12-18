import OMAReductions.R_wpc_omv_conjecture_R1

-- Step wpc-omv-conjecture.R1.H1: hypothesis H1 of reduction wpc-omv-conjecture.R1
-- Credit: @eraZnus
-- H1 := (∀ k : ℕ,     ¬ ∃ (alg : OnlineWordRAM) (T : ℕ → ℕ) (N₀ : ℕ),       (∀ n : ℕ, N₀ ≤ n → (T n : ℝ) ≤ (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1))) ∧       SolvesOMvInTime alg T) →   (∀ ε : ℝ, 0 < ε →     ¬ ∃ (alg : OnlineWordRAM) (T : ℕ → ℕ) (C : ℝ),       0 < C ∧       (∀ n : ℕ, 0 < n → (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε)) ∧       SolvesOMvInTime alg T)

/-! A time bound `C * n ^ (3 - ε)` for all `n > 0` is eventually below `n ^ (3 - 1 / (k + 1))`
once `1 / (k + 1) < ε`, because `n ^ (ε - 1 / (k + 1))` tends to infinity. -/

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R1.H1 := by
  rintro h ε hε ⟨alg, T, C, hC, hT, hs⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hδ : 0 < ε - 1 / ((k : ℝ) + 1) := by linarith
  have hev : ∀ᶠ n : ℕ in Filter.atTop, C ≤ (n : ℝ) ^ (ε - 1 / ((k : ℝ) + 1)) :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  refine h k ⟨alg, T, max N₀ 1, fun n hn => ?_, hs⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε) := hT n (by omega)
    _ ≤ (n : ℝ) ^ (ε - 1 / ((k : ℝ) + 1)) * (n : ℝ) ^ (3 - ε) := by
        gcongr
        exact hN₀ n (le_of_max_le_left hn)
    _ = (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1)) := by
        rw [← Real.rpow_add hn0]
        congr 1
        ring
