import OMAReductions.R_OeisA2_density_one_R1_H2_R1
import Mathlib

/-! Given `ε > 0` pick `k` with `1 < k ε`. For `b > B` the hypothesis at `k + 1` gives
`(k+1) b ≤ 2 ((k+1) c + b)`, where `c` counts the ones below `b`; hence
`b / 2 - c ≤ b / (k+1) < ε b`, i.e. `1/2 - ε ≤ c / b`, and `c / b` is the partial density. -/

theorem OMA.solution : OMA.R_OeisA2_density_one_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨B, hB⟩ := h (k + 1) (by omega)
  filter_upwards [Filter.eventually_gt_atTop B] with b hb
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  rw [show {n | OeisA2.a n = 1} ∩ Set.Iio b = ↑((Finset.range b).filter fun n => OeisA2.a n = 1) by
    ext; simp [and_comm], ← Finset.coe_range, Set.ncard_coe_finset, Set.ncard_coe_finset,
    Finset.card_range, le_div_iff₀ (by norm_cast; omega)]
  rw [div_lt_iff₀ hε] at hk
  have : ((k : ℝ) + 1) * b ≤ 2 * ((k + 1) * ((Finset.range b).filter fun n => OeisA2.a n = 1).card + b) := by
    exact_mod_cast hB b hb.le
  nlinarith
