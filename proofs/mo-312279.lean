import OMAStatements.S_mo_312279

theorem OMA.solution : type_of% @OMA.S_mo_312279.main := by
  intro H _ _ _ C
  refine ⟨fun ⟨r, hr, hrC, hfix⟩ => ?_, fun ⟨hne, hcl, hcv⟩ => ?_⟩
  · have hd (a b) : dist (r a) (r b) ≤ dist a b := by simpa using hr.dist_le_mul a b
    refine ⟨⟨r 0, hrC 0⟩, ?_, fun x hx y hy a b ha hb hab => ?_⟩
    · rw [show C = {x | r x = x} from Set.ext fun x => ⟨hfix x, fun h => h ▸ hrC x⟩]
      exact isClosed_eq hr.continuous continuous_id
    · rw [show a • x + b • y = AffineMap.lineMap x y b by rw [AffineMap.lineMap_apply_module, ← hab, add_sub_cancel_right]]
      set z := AffineMap.lineMap x y b with hz
      have h1 : dist x (r z) ≤ b * dist x y :=
        (by rw [dist_comm, hfix x hx] : dist (r z) (r x) = dist x (r z)).symm.trans_le
          ((hd z x).trans_eq (by rw [hz, dist_lineMap_left, Real.norm_of_nonneg hb]))
      have h2 : dist (r z) y ≤ (1 - b) * dist x y :=
        (by rw [hfix y hy] : dist (r z) (r y) = dist (r z) y).symm.trans_le
          ((hd z y).trans_eq (by rw [hz, dist_lineMap_right, Real.norm_of_nonneg (by linarith)]))
      have h3 := dist_triangle x (r z) y
      have e1 : dist x (r z) = b * dist x y := by linarith
      have e2 : dist (r z) y = (1 - b) * dist x y := by linarith
      have heq : r z = z := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul e1 e2
      exact heq ▸ hrC z
  · choose r hrC hrmin using exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv
    have hin (u) : ∀ w ∈ C, inner ℝ (u - r u) (w - r u) ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero hcv (hrC u)).1 (hrmin u)
    refine ⟨r, LipschitzWith.of_dist_le_mul fun u1 u2 => ?_, hrC, fun x hx => ?_⟩
    · simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      have i1 := hin u1 (r u2) (hrC u2); have i2 := hin u2 (r u1) (hrC u1)
      have key : ‖r u1 - r u2‖ ^ 2 ≤ inner ℝ (u1 - u2) (r u1 - r u2) := by
        rw [← real_inner_self_eq_norm_sq]; simp only [inner_sub_left, inner_sub_right, real_inner_comm] at i1 i2 ⊢; linarith
      nlinarith [real_inner_le_norm (u1 - u2) (r u1 - r u2), norm_nonneg (r u1 - r u2), norm_nonneg (u1 - u2)]
    · have h0 := hin x x hx; rw [real_inner_self_eq_norm_sq] at h0
      exact (sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (x - r x)]))).symm
