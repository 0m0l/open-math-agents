import OMAStatements.S_mo_403515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403515.main := by
  refine ⟨fun G A _ a => ?_, fun ω hω f => ?_⟩
  · have hrel : ∀ (n : ℤ) (x : G), (Quotient.mk (QuotientGroup.rightRel (Subgroup.zpowers a)) (a ^ n * x)) = Quotient.mk _ x := by
      intro n x
      apply Quotient.sound
      refine QuotientGroup.rightRel_apply.mpr ?_
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      exact Subgroup.inv_mem _ (Subgroup.zpow_mem_zpowers a n)
    refine ⟨{
      toFun := fun F => ⟨fun x => F (Quotient.mk _ x), fun n x => by simp only [hrel]⟩
      invFun := fun f => Quotient.lift f.1 (fun x y hxy => by
        replace hxy := QuotientGroup.rightRel_apply.mp hxy
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hxy
        have : y = a ^ n * x := by rw [hn]; group
        rw [this, f.2])
      left_inv := fun F => by funext q; induction q using Quotient.ind; rfl
      right_inv := fun f => rfl }, fun F x => rfl⟩
  · have hexp : ∀ (n : ℤ) (t : ℝ), Real.exp (t + n * Real.log ω) = ω ^ n * Real.exp t := by
      intro n t
      rw [Real.exp_add, mul_comm (n:ℝ), ← Real.rpow_def_of_pos hω, Real.rpow_intCast, mul_comm]
    constructor
    · intro h t
      have := h 1 ⟨Real.exp t, Real.exp_pos t⟩
      simp only
      convert this using 2
      apply Subtype.ext
      simpa using hexp 1 t
    · intro h n x
      have hp := (h.int_mul n) (Real.log x.1)
      simp only [Real.exp_log x.2] at hp
      convert hp using 2
      apply Subtype.ext
      simp only
      rw [hexp n, Real.exp_log x.2]
