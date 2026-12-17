import OMAStatements.S_mo_334027
import Mathlib

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334027.main) := by
  intro h
  have hrep : ∀ x, OMA.S_mo_334027.rep 0 (fun _ => 1) x = x := by
    intro x; simp [OMA.S_mo_334027.rep]
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  have := h (Ioi 0) isOpen_Ioi 0 (fun _ => 1) (continuous_const.integrableOn_Icc) (by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae] with x hx hx01
    rw [hrep]
    exact lt_of_le_of_ne hx01.1 (Ne.symm hx))
  rw [hrep] at this
  exact lt_irrefl _ (Set.mem_Ioi.1 this.1)
