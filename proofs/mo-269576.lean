import OMAStatements.S_mo_269576
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269576.main) := by
  rintro ⟨X, _, _, _, hX, h⟩
  obtain ⟨R, f, hR, hfR, hsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) hX
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := R))
    (Filter.liminf_le_of_frequently_le' (.of_forall fun n => ?_)) ((h ℕ f).1 ?_)
  · rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]; exact ENNReal.ofReal_le_ofReal (hfR n)
  rintro ⟨y, hy⟩
  obtain ⟨m, hm, n, hn, hmn⟩ := (Nat.frequently_atTop_iff_infinite.1
    (hy.frequently (p := (· ∈ Metric.ball y (1 / 2))) (Metric.ball_mem_nhds y one_half_pos))).nontrivial
  linarith [hsep hmn, dist_triangle_right (f m) (f n) y, dist_eq_norm (f m) (f n),
    Metric.mem_ball.1 hm, Metric.mem_ball.1 hn]
