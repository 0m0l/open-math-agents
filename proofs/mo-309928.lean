import OMAStatements.S_mo_309928

-- Cover X by finitely many ε/2-balls, pigeonhole the points T^[p*i] x for i ≤ card,
-- order the pair by wlog and conclude by the triangle inequality.
open Metric in
theorem OMA.solution : type_of% @OMA.S_mo_309928.main := by
  intro X _ _ T _ p ε hε
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun (y : X) _ => ball_mem_nhds y (half_pos hε)
  refine ⟨t.card, fun x => ?_⟩
  choose f hf hb using fun i => Set.mem_iUnion₂.1 (ht (Set.mem_univ (T^[p * i] x)))
  obtain ⟨i, hi, j, hj, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (t.card + 1)) (by simp) fun i _ => hf i
  simp at hi hj
  wlog h : i < j generalizing i j
  · exact this j i hij.symm e.symm hj hi (by omega)
  refine ⟨j - i, p * i, by omega, by omega, Nat.mul_le_mul_left p (by omega), ?_⟩
  rw [← mul_add, Nat.add_sub_of_le h.le]
  linarith [dist_triangle_right (T^[p*j] x) (T^[p*i] x) (f j), mem_ball.1 (hb j), mem_ball.1 (e ▸ hb i)]
