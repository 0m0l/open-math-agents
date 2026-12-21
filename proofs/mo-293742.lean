import OMAStatements.S_mo_293742

open OMA.S_mo_293742

/-- The rotation in the two positive coordinates is a nowhere zero tangent field. -/
theorem OMA.solution : type_of% @OMA.S_mo_293742.main := by
  intro h
  apply h 3 1 (by decide +kernel)
  have hrho : rho 3 = 1 := by
    rw [rho, Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 : ℕ) ∣ 3 by decide +kernel)]
    decide +kernel
  let S := {x : Fin 3 → ℝ // form 1 x x = 1}
  let V : ContinuousMap S (Fin 3 → ℝ) :=
    ⟨fun x => ![0, -x.1 2, x.1 1], by
      apply continuous_pi
      intro i
      fin_cases i
      · change Continuous (fun _ : S => (0 : ℝ))
        exact continuous_const
      · change Continuous (fun x : S => -x.1 2)
        exact ((continuous_apply 2).comp continuous_subtype_val).neg
      · change Continuous (fun x : S => x.1 1)
        exact (continuous_apply 1).comp continuous_subtype_val⟩
  refine ⟨fun _ => V, ?_, ?_⟩
  · intro p i
    change form 1 p.1 ![0, -p.1 2, p.1 1] = 0
    simp [form, Fin.sum_univ_succ]
    ring
  · intro p
    rw [hrho]
    apply linearIndependent_unique_iff.mpr
    intro e
    have e1 := congrArg (fun x : Fin 3 → ℝ => x 1) e
    have e2 := congrArg (fun x : Fin 3 → ℝ => x 2) e
    change -p.1 2 = 0 at e1
    change p.1 1 = 0 at e2
    have ep := p.2
    simp [form, Fin.sum_univ_succ, e2, neg_eq_zero.mp e1] at ep
    nlinarith [sq_nonneg (p.1 0)]
