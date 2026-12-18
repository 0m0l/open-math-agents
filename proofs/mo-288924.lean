import OMAStatements.S_mo_288924
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_288924.main := by
  refine ⟨fun n m hn x => ?_, fun μ ν _ _ r hw hr hne _ =>
    hne (tendsto_nhds_unique hr (by simpa using hw (.const _ 1)))⟩
  have h : ((n : ENNReal)⁻¹ • ∑ i : Fin m, Measure.dirac (x i)) Set.univ = m / n := by
    simp [div_eq_mul_inv, mul_comm]
  refine ⟨h, fun hnm hp => ?_⟩
  have := hp.measure_univ
  rw [h, ENNReal.div_eq_one_iff (by simp; omega) (by simp)] at this
  norm_cast at this
  omega
