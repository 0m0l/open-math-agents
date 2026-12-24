import OMAStatements.S_mo_69785
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_69785.main := by
  intro Q d hQ hd
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hpos : 0 < Q * t / Real.pi := by positivity
    have h1 : HasDerivAt (fun s : ℝ => Q * s / Real.pi) (Q * 1 / Real.pi) t :=
      ((hasDerivAt_id' t).const_mul Q).div_const Real.pi
    have h2 := h1.sqrt hpos.ne'
    have hs : Real.sqrt (Q * t / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    refine h2.congr_deriv ?_
    generalize Real.sqrt (Q * t / Real.pi) = r at hs
    field_simp
  · intro t ht
    rw [Real.sqrt_lt' hd, div_lt_iff₀ hpi, lt_div_iff₀ hQ, mul_comm Q t, mul_comm Real.pi (d ^ 2)]
  · have h : Q * (Real.pi * d ^ 2 / Q) / Real.pi = d ^ 2 := by
      field_simp
    rw [h, Real.sqrt_sq hd.le]
