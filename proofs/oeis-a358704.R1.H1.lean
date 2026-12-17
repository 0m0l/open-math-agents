import OMAReductions.R_oeis_a358704_R1
import Mathlib

open Filter

private lemma bridge_aux (c N k : ℕ) (ε : ℝ) (hk2 : 1 < ε * ((k:ℝ) + 1))
    (h1 : ((k : ℤ) + 1) * |1 * ((c : ℕ) : ℤ) - 2 * ((N : ℕ) : ℤ)| < 1 * ((N : ℕ) : ℤ)) :
    dist ((c : ℝ) / (N : ℝ)) (2) < ε := by
  have hpos : (0:ℤ) < 1 * (N : ℤ) := lt_of_le_of_lt (by positivity) h1
  have hN : (0:ℝ) < N := by
    have : (0:ℤ) < N := by omega
    exact_mod_cast this
  have hR : ((k:ℝ) + 1) * |1 * (c : ℝ) - 2 * (N : ℝ)| < 1 * (N : ℝ) := by
    have := (Int.cast_lt (R := ℝ)).mpr h1
    push_cast at this
    exact this
  rw [Real.dist_eq]
  have he : (c : ℝ) / N - 2 = (1 * (c : ℝ) - 2 * N) / (1 * N) := by
    first
    | (field_simp; done)
    | (field_simp; ring)
  rw [he, abs_div, abs_of_pos (by positivity : (0:ℝ) < 1 * N), div_lt_iff₀ (by positivity)]
  have ha := abs_nonneg (1 * (c : ℝ) - 2 * (N : ℝ))
  nlinarith [mul_le_mul_of_nonneg_left hk2.le ha]

private theorem hk2_of (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, 1 < ε * ((k:ℝ) + 1) := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  refine ⟨k, ?_⟩
  rw [div_lt_iff₀ hk1] at hk
  linarith

theorem OMA.solution : OMA.R_oeis_a358704_R1.H1 := by
  intro h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk2⟩ := hk2_of ε hε
  obtain ⟨N, hN⟩ := h k
  rw [Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop N] with m hm hB
  exact bridge_aux _ _ k ε hk2 (hN m hm hB)
