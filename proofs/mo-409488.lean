import OMAStatements.S_mo_409488
import Mathlib

open MeasureTheory Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_409488.main := by
  intro p p' p'' m hcp hcp' hdp hdp' hip' hip'' hp0 htp htp'
  have h1 : ∫ x in Ioi (0 : ℝ), p' x = 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcp hdp hip' htp, hp0, sub_self]
  have h2 : ∫ x in Ioi (0 : ℝ), p'' x = -p' 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcp' hdp' hip'' htp', zero_sub]
  rw [integral_sub (hip''.div_const _) hip', integral_div, h1, h2, sub_zero, neg_div]
