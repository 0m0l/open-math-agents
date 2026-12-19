import OMAStatements.S_mo_272730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_272730.main := by
  have hcont : Continuous OMA.S_mo_272730.cusp := by
    unfold OMA.S_mo_272730.cusp
    fun_prop
  have hnot : ¬ DifferentiableAt ℝ OMA.S_mo_272730.cusp 0 := by
    intro h
    have hc := differentiableAt_pi.mp h 0
    have hz : ¬ DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := not_differentiableAt_abs_zero
    apply hz
    have hg : DifferentiableAt ℝ (fun t : ℝ => (fun _ : Fin 4 => t)) 0 := by fun_prop
    simpa [Function.comp_def, OMA.S_mo_272730.cusp] using hc.comp 0 hg
  refine ⟨hcont, hnot, ?_⟩
  intro x hx
  have hdiff : DifferentiableAt ℝ OMA.S_mo_272730.cusp x := by
    unfold OMA.S_mo_272730.cusp
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact (DifferentiableAt.abs (by fun_prop) hx)
    · simp
    · simp
    · simp
  refine ⟨hdiff, ?_⟩
  apply Matrix.det_eq_zero_of_row_eq_zero 1
  intro j
  simp
  have hz : fderiv ℝ (fun y : Fin 4 → ℝ => OMA.S_mo_272730.cusp y 1) x = 0 := by
    simp [OMA.S_mo_272730.cusp]
  have hh := congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) (fderiv_apply hdiff 1)
  rw [hz] at hh
  simpa using hh.symm
