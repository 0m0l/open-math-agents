import OMAStatements.S_mo_60205
import Mathlib.Tactic.Ring

open OMA.S_mo_60205

theorem OMA.solution : type_of% @OMA.S_mo_60205.main := by
  constructor
  · intro r
    have hc : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p q h
      apply Prod.ext
      · exact mul_right_injective₀ hc (congrArg Prod.fst h)
      · have hs := congrArg Prod.snd h
        exact hs
    · intro p
      refine ⟨(p.1 / Real.cosh r, p.2), Prod.ext ?_ rfl⟩
      change Real.cosh r * (p.1 / Real.cosh r) = p.1
      rw [mul_comm, div_mul_cancel₀ _ hc]
    · intro vt vz
      simp only [tubeToPlane, euclidMetric, fermiMetric]
      ring
  · intro r hr
    refine ⟨?_, mul_pos (mul_pos zero_lt_two (Real.cosh_pos r)) (Real.sinh_pos_iff.mpr hr)⟩
    simpa [show (2 : ℕ) - 1 = 1 by decide] using (Real.hasDerivAt_cosh r).fun_pow 2
