import OMAStatements.S_mo_103292

-- Earlier proofs: @ivillar (#26248) and @artnoage (upstream).
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_103292.main := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let e : E := EuclideanSpace.single 0 1
  let w (x : E) : ℝ := if x = e then 2 else 1
  let F (x : E) : E := w x • (x - 2 • e)
  refine ⟨2, le_rfl, Set.univ, isClosed_univ, convex_univ, by simp, F, ?_, ?_⟩
  · refine ⟨1, one_pos, ?_⟩
    intro x _ y _ h
    have hw (z : E) : 1 ≤ w z := by
      dsimp [w]
      split_ifs <;> norm_num
    simp only [F, real_inner_smul_left, one_mul] at h ⊢
    have hxy := (mul_nonneg_iff_of_pos_left (one_pos.trans_le (hw x))).mp h
    have hsplit :
        ⟪y - 2 • e, y - x⟫ = ⟪x - 2 • e, y - x⟫ + ‖y - x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (y - x), ← inner_add_left]
      congr 1
      abel
    rw [hsplit]
    nlinarith [hxy, hw y, sq_nonneg ‖y - x‖]
  · rintro ⟨γ, hγ, hm⟩
    have he : ‖e‖ = 1 :=
      EuclideanSpace.orthonormal_single.norm_eq_one 0
    have he0 : e ≠ 0 := by
      intro he'
      simp [he'] at he
    have hF : F e = F 0 := by
      simp [F, w, Ne.symm he0] <;> module
    have h := hm 0 (by simp) e (by simp)
    simp [hF, he] at h
    linarith

