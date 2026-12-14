import OMAReductions.R_Erdos5_erdos_5_variants_limit_point_set_R1
import Mathlib

open Filter in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_limit_point_set_R1.H1 := fun h => Set.Subset.antisymm Erdos5.limitPointSet_subset_Ici fun x (hx : 0 ≤ x) => by
  refine mapClusterPt_iff_frequently.2 fun s hs => ?_
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hs
  refine frequently_atTop.2 fun N => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have m0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  obtain ⟨n, hN, hn, hg⟩ := h ⌊x * m⌋₊ m m N (by exact_mod_cast m0) (by exact_mod_cast m0)
  refine ⟨n, hN, hb ?_⟩
  have L : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have f1 := Nat.floor_le (mul_nonneg hx m0.le)
  have f2 := Nat.lt_floor_add_one (x * m)
  rw [div_lt_iff₀ hε] at hm
  rw [Metric.mem_ball, Real.dist_eq]
  change |((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) / Real.log n - x| < ε
  generalize ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) = G at hg ⊢
  generalize (⌊x * m⌋₊ : ℝ) = a at *
  obtain ⟨y, rfl⟩ : ∃ y, G = y * Real.log n := ⟨G / Real.log n, by field_simp⟩
  rw [mul_div_cancel_right₀ _ L.ne']
  have := lt_of_mul_lt_mul_right (hg.trans_eq (mul_comm _ _)) m0.le
  rw [abs_lt] at this ⊢
  have : -1 < y * m - a ∧ y * m - a < 1 := by constructor <;> nlinarith
  constructor <;> nlinarith
