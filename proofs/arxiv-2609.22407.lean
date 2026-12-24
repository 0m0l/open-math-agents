import OMAStatements.S_arxiv_2609_22407

open Set Metric

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_22407.main := by
  intro n Ω C ho hc _ hC x hx ξ hξ z7
  have z8 : ξ ∉ Ω := by
    have h := hξ.2
    rwa [ho.interior_eq] at h
  have z3 : Ω ≠ univ := fun h => z8 (h ▸ mem_univ ξ)
  have z13 : ξ ∈ closure Ω := frontier_subset_closure hξ
  have z0 (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ Ω) (t : ℝ)
      (z4 : 0 ≤ t) (z2 : t < 1) : (1 - t) • y + t • ξ ∈ Ω := by
    rw [← ho.interior_eq]
    exact hc.combo_interior_closure_mem_interior
      (ho.interior_eq.symm ▸ hy) z13 (sub_pos.mpr z2) z4 (by ring)
  refine ⟨z0 x hx, ?_⟩
  intro t z4 z2
  let z := (1 - t) • x + t • ξ
  let r := infDist x (frontier Ω)
  have z1 : 0 < 1 - t := sub_pos.mpr z2
  have z5 : ball x r ⊆ Ω := by
    obtain ⟨y, hy, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hx z3
    have hr : r ≤ infDist x Ωᶜ := hdist ▸ infDist_le_dist_of_mem hy
    exact (ball_subset_ball hr).trans ball_infDist_compl_subset
  have z12 : ball z ((1 - t) * r) ⊆ Ω := by
    intro w hw
    let y := x + (1 - t)⁻¹ • (w - z)
    have hy : y ∈ ball x r := by
      apply mem_ball.mpr
      have z9 := mem_ball.mp hw
      rw [dist_eq_norm] at z9 ⊢
      change ‖x + (1 - t)⁻¹ • (w - z) - x‖ < r
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr z1),
        ← div_eq_inv_mul]
      exact (div_lt_iff₀ z1).mpr (by simpa [mul_comm] using z9)
    have he : (1 - t) • y + t • ξ = w := by
      dsimp [y]
      rw [smul_add, smul_smul, mul_inv_cancel₀ z1.ne', one_smul]
      dsimp [z]
      abel
    rw [← he]
    exact z0 y (z5 hy) t z4.le z2
  have z10 : (1 - t) * r ≤ infDist z (frontier Ω) := by
    apply (le_infDist ⟨ξ, hξ⟩).mpr
    intro y hy
    by_contra! h
    have z14 : y ∉ Ω := by
      have h' := hy.2
      rwa [ho.interior_eq] at h'
    exact z14 (z12 (mem_ball.mpr (dist_comm z y ▸ h)))
  have z6 : dist x ξ / C ≤ r := by
    apply (div_le_iff₀ (by linarith : 0 < C)).mpr
    simpa [r, mul_comm] using z7.le
  have z11 : min t (1 - t) * (dist x ξ / C) ≤ (1 - t) * r :=
    mul_le_mul (min_le_right _ _) z6 (by positivity) z1.le
  calc
    (1 / C) * min t (1 - t) * dist x ξ = min t (1 - t) * (dist x ξ / C) := by ring
    _ ≤ (1 - t) * r := z11
    _ ≤ infDist z (frontier Ω) := z10
