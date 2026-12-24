import OMAStatements.S_mo_222862
import Mathlib

open Filter Topology Set in
theorem OMA.solution : type_of% @OMA.S_mo_222862.main := by
  intro f M hf hmono hbdd t hfr hMr g
  refine ⟨hfr.rpow hMr (Or.inl (hf t).ne'), fun fL mL hfL hML => ?_, fun df dM hdf hdM => ?_⟩
  · have hpos : f (t - 1) ≤ fL := by
      apply ge_of_tendsto hfL
      filter_upwards [Ioo_mem_nhdsLT (show t - 1 < t by linarith)] with s hs
      exact hmono hs.1.le
    have hfL0 : 0 < fL := lt_of_lt_of_le (hf _) hpos
    exact tendsto_const_nhds.sub (hfL.rpow hML (Or.inl hfL0.ne'))
  · exact hdf.rpow hdM (hf t)
