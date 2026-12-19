import OMAStatements.S_mo_191704
import Mathlib

open Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_191704.main) := by
  intro h
  have hd1 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := funext fun x => deriv_const x 1
  have hW : OMA.S_mo_191704.wronskian (fun _ : ℝ => (1 : ℝ)) Real.cosh = Real.sinh := by
    funext x
    simp [OMA.S_mo_191704.wronskian, hd1, Real.deriv_cosh]
  have h1 : OMA.S_mo_191704.IsSolution (-1) 1 (fun _ => 0) 0 (fun _ : ℝ => (1 : ℝ)) := by
    intro x _
    refine ⟨by rw [hd1]; exact hasDerivAt_const x 1, ?_⟩
    rw [hd1]; simpa using hasDerivAt_const x (0 : ℝ)
  have h2 : OMA.S_mo_191704.IsSolution (-1) 1 (fun _ => 0) (-1) Real.cosh := by
    intro x _
    refine ⟨by rw [Real.deriv_cosh]; exact Real.hasDerivAt_cosh x, ?_⟩
    rw [Real.deriv_cosh]; simpa using Real.hasDerivAt_sinh x
  have := h (-1) 1 (fun _ => 0) 0 (-1) (fun _ => 1) Real.cosh 0 continuousOn_const
    (by norm_num) h1 h2 (by norm_num) (by rw [hW]; simp)
  rw [hW, Real.deriv_sinh] at this
  simp at this
