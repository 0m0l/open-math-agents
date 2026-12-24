import OMAStatements.S_mo_356622

open OMA.S_mo_356622

theorem OMA.solution : type_of% @OMA.S_mo_356622.main := by
  intro G _ _
  refine ⟨?_, ?_, ?_⟩
  · intro g ρ f
    funext x
    simp only [heckeOp, OMA.S_mo_356622.trans, sub_add_eq_add_sub]
  · intro ρ₁ ρ₂ f
    funext x
    simp only [heckeOp, conv, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun u s : G => ρ₁ s * ρ₂ (u - s) * f (x + u))]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun t => ?_
    rw [show (Equiv.addRight s) t = t + s from rfl, add_sub_cancel_right,
      mul_assoc, add_assoc, add_comm t s]
  · intro ρ f
    let shift : G → G → ℂ := fun s x => f (x + s)
    have h : heckeOp ρ f = ∑ s : G, ρ s • shift s := by
      funext x
      simp only [heckeOp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, shift]
    rw [h, WithLp.toLp_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [WithLp.toLp_smul, norm_smul]
    have hs : ‖WithLp.toLp 2 (shift s)‖ = ‖WithLp.toLp 2 f‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1
      exact Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => rfl
    rw [hs]
