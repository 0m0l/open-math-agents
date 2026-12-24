import OMAStatements.S_mo_504626

open OMA.S_mo_504626

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504626.main) := by
  intro h
  let f : (Fin 1 → ℂ) → ℂ := fun y => y 0
  let Z : Set (Fin 1 → ℂ) := {0}
  obtain ⟨η, hη, hfiber⟩ :=
    h 1 le_rfl f Z 0 (continuous_apply 0) isClosed_singleton rfl rfl 1 zero_lt_one
  let r : ℝ := min η 1 / 2
  let ε : ℂ := r
  have hm : 0 < min η (1 : ℝ) := lt_min hη zero_lt_one
  have hr : 0 < r := half_pos hm
  have hrm : r < min η 1 := half_lt_self hm
  have hnorm : ‖ε‖ = r := Complex.norm_of_nonneg hr.le
  have hε : 0 < ‖ε‖ := hnorm ▸ hr
  have hη' : ‖ε‖ < η := hnorm.symm ▸ hrm.trans_le (min_le_left _ _)
  have h1 : ‖ε‖ < 1 := hnorm.symm ▸ hrm.trans_le (min_le_right _ _)
  have hfiber₁ : (Metric.ball (0 : Fin 1 → ℂ) 1 ∩ f ⁻¹' {ε}).Nonempty := by
    refine ⟨fun _ => ε, ⟨?_, rfl⟩⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact (pi_norm_lt_iff zero_lt_one).2 (fun _ => h1)
  obtain ⟨y, ⟨_, hyZ⟩, hyε⟩ := (hfiber ε hε hη').mp hfiber₁
  have hy : y = 0 := hyZ
  subst y
  have hz : (0 : ℂ) = ε := hyε
  simpa [← hz] using hε
