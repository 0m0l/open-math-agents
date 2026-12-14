import OMAReductions.R_Erdos365_erdos_365_parts_ii_R1

theorem OMA.solution : OMA.R_Erdos365_erdos_365_parts_ii_R1.H1 := fun ⟨k, M, hM⟩ => ⟨3 ^ k, by positivity, k, Filter.eventually_atTop.2 ⟨2 ^ M + 3, fun x hx => by
  have h1 := Nat.lt_pow_succ_log_self one_lt_two x
  have := hM (Nat.log 2 x + 1) (by_contra fun h => by have := Nat.pow_le_pow_right two_pos (by omega : Nat.log 2 x + 1 ≤ M); omega)
  have := (Set.ncard_le_ncard (s := {n : ℕ | 0 < n ∧ n ≤ x ∧ n.Powerful ∧ (n + 1).Powerful}) (fun n ⟨a, b, c⟩ => Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨a, by omega⟩, c⟩) (Finset.finite_toSet _)).trans ((Set.ncard_coe_finset _).trans_le this)
  have x3 : (3 : ℝ) ≤ x := by exact_mod_cast (le_trans (Nat.le_add_left 3 _) hx)
  have l2 := Real.log_two_gt_d9
  have lx : 1 < Real.log x := (Real.lt_log_iff_exp_lt (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have l := Real.natLog_le_logb x 2
  rw [Real.logb, le_div_iff₀ (by positivity)] at l
  rw [← mul_pow]
  refine (Nat.cast_le.2 this).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by norm_num at l; nlinarith) k⟩⟩
