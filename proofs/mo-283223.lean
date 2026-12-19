import OMAStatements.S_mo_283223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_283223.main := by
  have hric : ∀ a b : ℝ, b ≠ 0 → ∀ u v : ℝ × ℝ,
      OMA.S_mo_283223.ric a b u v = -(a*u.1*v.1 + b*u.2*v.2)/b := by
    intro a b hb u v
    simp only [OMA.S_mo_283223.ric, OMA.S_mo_283223.curv, OMA.S_mo_283223.conn,
      OMA.S_mo_283223.bracket, Prod.fst_sub, Prod.snd_sub]
    field_simp
    ring
  refine ⟨?_, fun t => (1+2*t, 1+2*t), fun t => (1+t, 2+2*t), ?_, ?_, ?_, ?_⟩
  · intro a b ha hb u v w
    simp only [OMA.S_mo_283223.metric, OMA.S_mo_283223.conn, OMA.S_mo_283223.bracket]
    field_simp
    ring
  · intro t ht
    refine ⟨by linarith [ht.1], by linarith [ht.1], fun u v => ?_⟩
    have hA : HasDerivAt (fun s : ℝ => 1 + 2*s) 2 t := by
      simpa using ((hasDerivAt_id' t).const_mul (2:ℝ)).const_add (1:ℝ)
    have h := ((hA.mul_const u.1).mul_const v.1).add ((hA.mul_const u.2).mul_const v.2)
    refine h.congr_deriv ?_
    show _ = -2 * OMA.S_mo_283223.ric (1+2*t) (1+2*t) u v
    have h0 : (1:ℝ) + 2*t ≠ 0 := by linarith [ht.1]
    rw [hric _ _ h0]
    field_simp
    try ring
  · intro t ht
    refine ⟨by linarith [ht.1], by linarith [ht.1], fun u v => ?_⟩
    have hA : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id' t).const_add (1:ℝ)
    have hB : HasDerivAt (fun s : ℝ => 2 + 2*s) 2 t := by
      simpa using ((hasDerivAt_id' t).const_mul (2:ℝ)).const_add (2:ℝ)
    have h := ((hA.mul_const u.1).mul_const v.1).add ((hB.mul_const u.2).mul_const v.2)
    refine h.congr_deriv ?_
    show _ = -2 * OMA.S_mo_283223.ric (1+t) (2+2*t) u v
    have h0 : (2:ℝ) + 2*t ≠ 0 := by linarith [ht.1]
    have h1 : (1:ℝ) + t ≠ 0 := by linarith [ht.1]
    rw [hric _ _ h0]
    field_simp
    try ring
  · intro u
    simp only [OMA.S_mo_283223.metric]
    norm_num
    nlinarith [sq_nonneg u.2]
  · intro h
    have := h (1, 0)
    simp only [OMA.S_mo_283223.metric] at this
    norm_num at this
