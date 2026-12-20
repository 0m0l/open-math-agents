import OMAStatements.S_mse_4522800

open OMA.S_mse_4522800 Function Metric Set Filter Finset Topology

theorem OMA.solution : type_of% @OMA.S_mse_4522800.main := by
  intro 𝕜 E F _ _ _ _ _ _ _ T
  have sa (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ y : F, ∃ x : E, dist (T x) y ≤ (1 / 2 : ℝ) * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖) : Surjective T := by
    choose g hg using hC
    let h y := y - T (g y)
    have hle y : ‖h y‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by rw [← dist_eq_norm, dist_comm]; exact (hg y).1
    intro y
    have hnle (n : ℕ) : ‖h^[n] y‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ :=
      le_geom (u := fun k => ‖h^[k] y‖) (by norm_num) n fun k _ => by simpa only [iterate_succ_apply'] using hle (h^[k] y)
    let u n := g (h^[n] y)
    have ule : ∀ n, ‖u n‖ ≤ (1 / 2 : ℝ) ^ n * (C * ‖y‖) := fun n => by
      apply le_trans (hg _).2
      calc C * ‖h^[n] y‖ ≤ C * ((1 / 2 : ℝ) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (hnle n) hC0
        _ = (1 / 2 : ℝ) ^ n * (C * ‖y‖) := by ring
    have su : Summable u := (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ule
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)).of_norm
    have feq (n : ℕ) : T (∑ i ∈ Finset.range n, u i) = y - h^[n] y := by
      induction n with
      | zero => simp [T.map_zero]
      | succ n ih => rw [sum_range_succ, T.map_add, ih, iterate_succ_apply', sub_add]
    have L1 := (T.hasSum su.hasSum).tendsto_sum_nat
    simp only [← map_sum, feq] at L1
    have L2 : Tendsto (fun n => y - h^[n] y) atTop (𝓝 (y - 0)) := tendsto_const_nhds.sub <|
      squeeze_zero_norm hnle <| by rw [← zero_mul ‖y‖]; exact (_root_.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul tendsto_const_nhds
    exact ⟨∑' n, u n, by simpa using tendsto_nhds_unique L1 L2⟩
  have bi (hT : Surjective T) : uniformBallImage T := by
    obtain ⟨C, hC, hbd⟩ := T.exists_preimage_norm_le hT
    refine ⟨C⁻¹, inv_pos.mpr hC, fun x ε _ y hy => ?_⟩
    obtain ⟨w, hw, hnorm⟩ := hbd (y - T x)
    refine ⟨x + w, ?_, by rw [T.map_add, hw, add_sub_cancel]⟩
    calc dist (x + w) x = ‖w‖ := by simp
      _ ≤ C * ‖y - T x‖ := hnorm
      _ < C * (C⁻¹ * ε) := mul_lt_mul_of_pos_left (by simpa only [mem_ball, dist_eq_norm] using hy) hC
      _ = ε := by simp [← mul_assoc, hC.ne']
  have bc (hT : uniformBallImage T) : uniformBallClosure T :=
    let ⟨r, hr, h⟩ := hT; ⟨r, hr, fun x ε hε => (h x ε hε).trans subset_closure⟩
  have sb (hT : uniformBallClosure T) : Surjective T := by
    rcases hT with ⟨r, hr, h⟩
    refine sa (2 / r) (by positivity) fun y => ?_
    by_cases hy : y = 0
    · subst y; exact ⟨0, by simp, by simp⟩
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have heq : r * (2 * ‖y‖ / r) = 2 * ‖y‖ := by field_simp [hr.ne']
    have hyb : y ∈ ball (T 0) (r * (2 * ‖y‖ / r)) := by simp only [T.map_zero, mem_ball_zero_iff, heq]; linarith
    obtain ⟨z, hz, hzy⟩ := Metric.mem_closure_iff.mp (h 0 (2 * ‖y‖ / r) (by positivity) hyb) (‖y‖ / 2) (by positivity)
    rcases hz with ⟨x, hx, rfl⟩
    refine ⟨x, by rw [dist_comm]; linarith, ?_⟩
    have hx' : ‖x‖ < 2 * ‖y‖ / r := by simpa only [mem_ball_zero_iff] using hx
    calc ‖x‖ ≤ 2 * ‖y‖ / r := hx'.le
      _ = (2 / r) * ‖y‖ := by ring
  exact ⟨⟨bi, fun h => sb (bc h)⟩, ⟨fun h => bc (bi h), sb⟩⟩
