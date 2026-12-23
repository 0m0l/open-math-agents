import OMAStatements.S_mo_268858

open MeasureTheory Filter Topology OMA.S_mo_268858

-- Same counterexample as #88972. At αₙ = 2n the integrand is at most
-- exp(2n), whereas even exp(-1) times the proposed scale is exp(4n-1).
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268858.main) := by
  intro h
  have ha : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have ev := (h _ ha).eventually (lt_mem_nhds (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)))
  obtain ⟨k, hk⟩ := ev.exists
  simp only [Nat.cast_add, Nat.cast_one] at hk
  have he : (2 * ((k : ℝ) + 1)) ^ 2 / ((k : ℝ) + 1) = 4 * ((k : ℝ) + 1) := by
    field_simp
    ring
  rw [he, lt_div_iff₀ (Real.exp_pos _), ← Real.exp_add] at hk
  refine hk.not_ge ?_
  unfold moment
  refine le_trans (b := ∫ _ : Sphere k, Real.exp (2 * ((k : ℝ) + 1))
    ∂(uniformSphere k : Measure (Sphere k))) ?_ (by simp; linarith)
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall fun _ => (Real.exp_pos _).le
  · exact integrable_const _
  · refine Eventually.of_forall fun x => Real.exp_le_exp.mpr ?_
    have hc := PiLp.norm_apply_le x.val (0 : Fin (k + 1))
    have hx : ‖x.val‖ = 1 := by simp
    rw [hx, Real.norm_eq_abs] at hc
    exact mul_le_of_le_one_right (by positivity) ((le_abs_self _).trans hc)
