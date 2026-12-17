import OMAStatements.S_mo_359383
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_359383.main := by
  intro Ω _ _ hpos hfin h
  have hu := h (fun x => x 0) (by fun_prop)
  have hc : ∀ x, OMA.S_mo_359383.coordDeriv (fun x => x 0) 0 x = 1 := by
    intro x
    simp [OMA.S_mo_359383.coordDeriv]
  have hc' : ∀ (i : Fin 3) x, OMA.S_mo_359383.coordDeriv (fun x => x 0) i.succ x = 0 := by
    intro i x
    simp [OMA.S_mo_359383.coordDeriv, Function.update_of_ne (Fin.succ_ne_zero i).symm]
  unfold OMA.S_mo_359383.energy at hu
  simp only [hc, hc'] at hu
  rw [MeasureTheory.setIntegral_const] at hu
  have : 0 < (MeasureTheory.volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  simp at hu
  rw [MeasureTheory.measureReal_def] at hu
  linarith
