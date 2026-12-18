import OMAReductions.R_mo_379199_R1

theorem OMA.solution : OMA.R_mo_379199_R1.H1 := by
  intro K _ n _
  refine ⟨Matrix.traceLinearMap (n := Fin n) (R := K) (α := K), Matrix.trace_mul_comm, ?_⟩
  intro X h
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro Y
  rw [Matrix.mul_zero, Matrix.trace_zero]
  exact h Y
