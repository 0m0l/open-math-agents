import OMAReductions.R_wp_gnrs_conjecture_R2

-- Credit: @qwe75983
/-! A weighted ℓ¹ sum can be realized in one sequence space by interleaving
the two scaled sequences on the even and odd coordinates. -/

theorem OMA.solution : OMA.R_wp_gnrs_conjecture_R2.H2 := by
  intro a b ha hb X
  have hp : 0 < (1 : ENNReal).toReal := by simp
  have norm_sum (x : X) : HasSum (fun i => ‖x i‖) ‖x‖ := by
    simpa using lp.hasSum_norm hp x
  let e := Equiv.natSumNatEquivNat
  let mix (x y : X) (n : ℕ) := Sum.elim (⇑x) (⇑y) (e.symm n)
  have mix_sum (x y : X) : HasSum (fun i => ‖mix x y i‖) (‖x‖ + ‖y‖) := by
    apply e.hasSum_iff.mp
    apply HasSum.sum
    · simpa [Function.comp_def, mix] using norm_sum x
    · simpa [Function.comp_def, mix] using norm_sum y
  let join (x y : X) : X := ⟨mix x y, by
    apply (memℓp_gen_iff hp).mpr
    simpa using (mix_sum x y).summable⟩
  refine ⟨fun x y => join (a • x) (b • y), ?_⟩
  intro x y z w
  have sub (u v s t : X) : join u v - join s t = join (u - s) (v - t) := by
    ext i
    change mix u v i - mix s t i = mix (u - s) (v - t) i
    unfold mix
    cases e.symm i <;> rfl
  have norm_join (u v : X) : ‖join u v‖ = ‖u‖ + ‖v‖ :=
    (norm_sum (join u v)).unique (mix_sum u v)
  rw [sub, ← smul_sub, ← smul_sub, norm_join, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
