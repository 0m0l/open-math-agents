import OMAStatements.S_mo_144367
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144367.main) := by
  intro h
  let B : GL (Fin 2) ℝ :=
    ⟨!![1, 0; 0, 2], !![1, 0; 0, 1/2], by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have hc := h 2 1 B (by simp) (Submodule.span ℝ {![1, 1]})
  have hA : OMA.S_mo_144367.Invariant ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
      (Submodule.span ℝ {![1, 1]}) := by
    intro v hv
    simpa using hv
  have hB := hc.mp hA (![1, 1]) (Submodule.mem_span_singleton_self _)
  have hv : (B : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 1] = ![1, 2] := by
    ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hv, Submodule.mem_span_singleton] at hB
  obtain ⟨a, ha⟩ := hB
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  simp at h0 h1
  linarith
