import OMAReductions.R_Green53_green_53_R1
import Mathlib
open scoped Pointwise in
theorem OMA.solution : OMA.R_Green53_green_53_R1.H1 := by
  rintro ⟨c, hc⟩
  refine ⟨c, fun n K A hcov _ => ?_⟩
  choose χ hχ using fun x : 𝔽₂ n => Set.mem_iUnion.1 (hcov ▸ Set.mem_univ x)
  obtain ⟨i, v, r, hr⟩ := hc n K χ
  let L := Matrix.mulVecLin (Matrix.of fun j t => r j t)
  refine ⟨i, AffineSubspace.mk' v (LinearMap.ker L), fun p hp => ?_, ?_⟩
  · have := hr (p - v) fun j => by simpa [L, Matrix.mulVec, dotProduct] using congrFun (AffineSubspace.mem_mk'.1 hp : L (p -ᵥ v) = 0) j
    rw [add_sub_cancel] at this
    exact Set.add_subset_add (fun x (hx : χ x = i) => hx ▸ hχ x) (fun x (hx : χ x = i) => hx ▸ hχ x) this
  · rw [AffineSubspace.direction_mk']
    have := LinearMap.finrank_range_add_finrank_ker L
    have := Submodule.finrank_le (LinearMap.range L)
    simp at *
    omega
