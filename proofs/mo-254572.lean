import OMAStatements.S_mo_254572
import Mathlib

open OMA.S_mo_254572 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_254572.main := by
  intro n m S z hz H B
  obtain ⟨b, hs, -, hb, -, h1⟩ := exists_contDiff_tsupport_subset (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz)
  refine ⟨fun x => (H z + |B| + 1) * b x, contDiff_const.mul hb, fun x hx => ?_, ?_⟩
  · have he : (fun x => (H z + |B| + 1) * b x) =ᶠ[𝓝 x] 0 := (notMem_tsupport_iff_eventuallyEq.1 fun h => hs h hx).mono fun y hy => by simp [hy]
    exact ⟨he.eq_of_nhds, fun k _ => by simpa using (he.iteratedFDeriv ℝ k).eq_of_nhds⟩
  simp only [h1, mul_one]
  rw [show H z + |B| + 1 - H z = |B| + 1 by ring, abs_of_nonneg (by positivity)]
  linarith [le_abs_self B]
