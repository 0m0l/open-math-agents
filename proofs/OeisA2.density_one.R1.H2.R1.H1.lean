import OMAReductions.R_OeisA2_density_one_R1_H2_R1
import Mathlib

/-! Given `ε > 0` pick `k` with `1 < k ε`. For `b ≥ max B 1` the hypothesis at `k + 1` gives
`(k+1) b ≤ 2 ((k+1) c + b)`, where `c` counts the ones below `b`; hence
`b / 2 - c ≤ b / (k+1) < ε b`, i.e. `1/2 - ε ≤ c / b`, and `c / b` is the partial density. -/

theorem OMA.solution : OMA.R_OeisA2_density_one_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨B, hB⟩ := h (k + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨max B 1, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_max_right _ _) hb
  have hineq := hB b (le_trans (le_max_left _ _) hb)
  have e1 : (({n : ℕ | OeisA2.a n = 1} : Set ℕ) ∩ Set.univ) ∩ Set.Iio b =
      ↑((Finset.range b).filter (fun n => OeisA2.a n = 1)) := by
    ext n
    simp [and_comm]
  have e2 : (Set.univ ∩ Set.Iio b : Set ℕ) = ↑(Finset.range b) := by
    ext n
    simp
  unfold Set.partialDensity
  rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb1
  rw [le_div_iff₀ hbpos]
  have hreal : ((k + 1 : ℕ) : ℝ) * b ≤
      2 * ((k + 1 : ℕ) * (((Finset.range b).filter (fun n => OeisA2.a n = 1)).card : ℝ) + b) := by
    exact_mod_cast hineq
  rw [div_lt_iff₀ hε] at hk
  push_cast at hreal
  have hkb := mul_lt_mul_of_pos_right hk hbpos
  have h1 : ((k : ℝ) + 1) * ((1 / 2 - ε) * b -
      (((Finset.range b).filter (fun n => OeisA2.a n = 1)).card : ℝ)) ≤ 0 := by
    nlinarith [mul_pos hε hbpos]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have := (mul_nonpos_iff.mp h1)
  rcases this with ⟨h2, h3⟩ | ⟨h2, _⟩
  · linarith
  · linarith
