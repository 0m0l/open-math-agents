import OMAStatements.S_mo_487551
import Mathlib.LinearAlgebra.Projection

open OMA.S_mo_487551

theorem OMA.solution : type_of% @OMA.S_mo_487551.main := by
  intro K L _ _ _ _ hd
  have hmap (c : K) :
      traceProj K L (algebraMap K L c) = algebraMap K L c := by
    simp [traceProj, Algebra.trace_algebraMap, nsmul_eq_mul, inv_mul_cancel_left₀ hd]
  have h1 : (traceProj K L).comp (traceProj K L) = traceProj K L := by
    ext x
    exact hmap _
  have h2 : LinearMap.range (traceProj K L) =
      LinearMap.range (Algebra.linearMap K L) := by
    apply le_antisymm
    · exact LinearMap.range_comp_le_range _ _
    · rintro y ⟨c, rfl⟩
      exact ⟨algebraMap K L c, hmap c⟩
  have h3 : LinearMap.ker (traceProj K L) = LinearMap.ker (Algebra.trace K L) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change algebraMap K L ((Module.finrank K L : K)⁻¹ * Algebra.trace K L x) = 0 ↔ _
    rw [map_eq_zero_iff _ (algebraMap K L).injective, mul_eq_zero, inv_eq_zero,
      or_iff_right hd]
  refine ⟨h1, h2, h3, ?_⟩
  rw [← h2, ← h3, ← LinearMap.ker_rangeRestrict]
  apply LinearMap.isCompl_of_proj
  rintro ⟨_, x, rfl⟩
  exact Subtype.ext (LinearMap.congr_fun h1 x)
