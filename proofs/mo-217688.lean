import OMAStatements.S_mo_217688
import Mathlib

open Filter Function Metric Set Topology OMA.S_mo_217688 in
theorem OMA.solution : type_of% @OMA.S_mo_217688.main := by
  intro m N σ η z c r q hσ hη hr hq hmax hball x hx
  set f := objective σ z
  set g := gradient f
  set T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun y => y + η • g y with hT
  have hgc : g c = 0 := by
    simp only [g, gradient, hmax.fderiv_eq_zero, map_zero]
  have hTc : T c = c := by simp [hT, hgc]
  have hTd : ∀ y ∈ closedBall c r, HasFDerivAt T
      (ContinuousLinearMap.id ℝ _ + η • fderiv ℝ g y) y := by
    intro y hy
    exact (hasFDerivAt_id y).add (((hball y hy).1.hasFDerivAt).const_smul η)
  have hmv : ∀ y ∈ closedBall c r, ‖T y - c‖ ≤ q * ‖y - c‖ := by
    intro y hy
    have := (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := T) (f' := fun y => ContinuousLinearMap.id ℝ _ + η • fderiv ℝ g y)
      (fun w hw => (hTd w hw).hasFDerivWithinAt)
      (fun w hw => by
        have := (hball w hw).2
        exact_mod_cast this)
      (mem_closedBall_self hr.le) hy
    rw [hTc] at this
    exact this
  have hiter : ∀ n : ℕ, T^[n] x ∈ closedBall c r ∧ ‖T^[n] x - c‖ ≤ (q : ℝ) ^ n * ‖x - c‖ := by
    intro n
    induction n with
    | zero => simp only [iterate_zero, id_eq, pow_zero, one_mul]; exact ⟨hx, le_rfl⟩
    | succ n ih =>
      rw [iterate_succ_apply']
      have h1 := hmv _ ih.1
      have hq0 : (0 : ℝ) ≤ q := q.2
      have hq1 : (q : ℝ) ≤ 1 := by exact_mod_cast hq.le
      have hb : ‖T^[n] x - c‖ ≤ r := by
        have := ih.1; rw [mem_closedBall, dist_eq_norm] at this; exact this
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm]
        calc ‖T (T^[n] x) - c‖ ≤ q * ‖T^[n] x - c‖ := h1
          _ ≤ 1 * r := mul_le_mul hq1 hb (norm_nonneg _) zero_le_one
          _ = r := one_mul r
      · calc ‖T (T^[n] x) - c‖ ≤ q * ‖T^[n] x - c‖ := h1
          _ ≤ q * ((q : ℝ) ^ n * ‖x - c‖) := mul_le_mul_of_nonneg_left ih.2 hq0
          _ = (q : ℝ) ^ (n + 1) * ‖x - c‖ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => (q : ℝ) ^ n * ‖x - c‖) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one q.2 (by exact_mod_cast hq)
    simpa using this.mul_const ‖x - c‖
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hiter n).2) hlim
