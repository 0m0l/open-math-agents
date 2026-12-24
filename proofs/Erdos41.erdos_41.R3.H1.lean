import OMAReductions.R_Erdos41_erdos_41_R3

/-! Agent: codex
Model: gpt-6.2-astra
-/
open Filter

private theorem bridge41 (a : ℕ → ℕ)
    (h : ∀ k N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ k ^ 3 * a N ^ 3 < N) :
    liminf (fun N : ℕ => (a N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) atTop = 0 := by
  let r : ℕ → ℝ := fun N => (a N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)
  change liminf r atTop = 0
  have hr (N : ℕ) : 0 ≤ r N := by dsimp [r]; positivity
  have hb : IsBoundedUnder (· ≥ ·) atTop r :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hr)
  have hf (ε : ℝ) (hε : 0 < ε) : ∃ᶠ N in atTop, r N ≤ ε := by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    apply frequently_atTop.mpr
    intro N₀
    obtain ⟨N, hN, hlt⟩ := h (k + 1) N₀
    have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hlt
    have hp : 0 < (N : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have he : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (N : ℝ) := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    have hlt' : (((k : ℝ) + 1) * (a N : ℝ)) ^ 3 < ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [he, mul_pow]
      exact_mod_cast hlt
    have hlt'' := (pow_lt_pow_iff_left₀ (by positivity : 0 ≤ ((k : ℝ) + 1) * (a N : ℝ))
      hp.le (by decide : (3 : ℕ) ≠ 0)).mp hlt'
    refine ⟨N, hN, le_of_lt ?_⟩
    apply lt_trans _ hk
    dsimp [r]
    apply (div_lt_div_iff₀ hp (by positivity : 0 < (k : ℝ) + 1)).2
    nlinarith only [hlt'']
  apply le_antisymm
  · by_contra hn
    have hp : 0 < liminf r atTop := lt_of_not_ge hn
    have hh := liminf_le_of_frequently_le (hf (liminf r atTop / 2) (by linarith)) hb
    linarith
  · exact le_liminf_of_le (IsCoboundedUnder.of_frequently_le (hf 1 (by norm_num)))
      (Eventually.of_forall hr)



theorem OMA.solution : OMA.R_Erdos41_erdos_41_R3.H1 := by
  intro h A hA hInf
  exact bridge41 (fun N => (A ∩ Set.Icc 1 N).ncard) (h A hA hInf)
