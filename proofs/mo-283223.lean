import OMAStatements.S_mo_283223

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_283223

private def trajectory (k b t : ℝ) : V := (k * (b + 2*t), b + 2*t)

private theorem trajectory_flow (k b : ℝ) (hk : 0 < k) (hb : 0 < b) :
    Flow (trajectory k b) := by
  intro t ht
  have h : 0 < b + 2*t := by linarith [ht.1]
  refine ⟨mul_pos hk h, h, ?_⟩
  intro u v
  have hvel : HasDerivAt (fun s : ℝ => k*(b+2*s)*u.1*v.1 + (b+2*s)*u.2*v.2)
      (k*2*u.1*v.1 + 2*u.2*v.2) t := by
    have line : HasDerivAt (fun s : ℝ => b+2*s) 2 t := by
      simpa using (((hasDerivAt_id t).const_mul (2 : ℝ)).const_add b)
    exact (((line.const_mul k).mul_const u.1).mul_const v.1).add
      ((line.mul_const u.2).mul_const v.2)
  convert hvel using 1
  · rfl
  · simp [ric, curv, conn, bracket, trajectory, h.ne']
    <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_283223.main := by
  constructor
  · intro a b _ hb u v w
    simp [metric, conn, bracket]
    field_simp [hb.ne']
    <;> ring
  · refine ⟨trajectory 1 1, trajectory (1/2) 2, trajectory_flow _ _ (by norm_num) (by norm_num),
      trajectory_flow _ _ (by norm_num) (by norm_num), ?_, ?_⟩
    · intro u
      simp [metric, trajectory]
      nlinarith [sq_nonneg u.2]
    · intro h
      have bad := h (1,0)
      norm_num [metric, trajectory] at bad
