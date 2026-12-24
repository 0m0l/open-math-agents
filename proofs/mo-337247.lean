import OMAStatements.S_mo_337247

open Filter Topology

-- Same argument as the merged proof: the Lipschitz sup-convolutions
-- phi_k x = sup_y (f y - (k + 1) * dist x y) decrease to f.
theorem OMA.solution : type_of% @OMA.S_mo_337247.main := by
  intro X _ _ f
  have M y : |f y| ≤ ‖f‖ := f.norm_coe_le_norm y
  have P (k : ℕ) (x y : X) : 0 ≤ ((k : ℝ) + 1) * dist x y := by positivity
  have B (k : ℕ) (x : X) : BddAbove (Set.range fun y => f y - (k + 1) * dist x y) :=
    ⟨‖f‖, by rintro _ ⟨y, rfl⟩; linarith [abs_le.1 (M y), P k x y]⟩
  have G (k : ℕ) (x : X) : f x ≤ ⨆ y, f y - (k + 1) * dist x y := le_ciSup_of_le (B k x) x (by simp)
  refine ⟨fun k x => ⨆ y, f y - (k + 1) * dist x y, fun k => ⟨⟨‖f‖, fun x => abs_le.2
    ⟨(abs_le.1 (M x)).1.trans (G k x), ciSup_le fun y => by linarith [abs_le.1 (M y), P k x y]⟩⟩,
    _, .of_le_add_mul' (k + 1) fun a b => ciSup_le fun y => ?_⟩, fun x => ⟨fun a b h =>
    ciSup_mono (B a x) fun y => by gcongr, Metric.tendsto_atTop.2 fun ε hε => ?_⟩⟩
  · nlinarith [le_ciSup (B k b) y, dist_triangle_left b y a, P k a y]
  obtain ⟨δ, hδ, C⟩ := Metric.continuousAt_iff.1 f.continuous.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖f‖ / δ)
  rw [div_lt_iff₀ hδ] at hN
  refine ⟨N, fun n hn => abs_sub_lt_iff.2 ⟨?_, by linarith [G n x]⟩⟩
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  suffices (⨆ y, f y - (n + 1) * dist x y) ≤ f x + ε / 2 by linarith
  refine ciSup_le fun y => ?_
  by_cases hy : dist y x < δ
  · linarith [abs_lt.1 (C hy), P n x y]
  · nlinarith [abs_le.1 (M x), abs_le.1 (M y), dist_comm x y]
