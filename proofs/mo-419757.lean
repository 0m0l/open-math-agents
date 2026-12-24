import OMAStatements.S_mo_419757
import Mathlib

namespace OMA_Helpers

theorem eq_top_of_sep (G : Type) [Finite G] (A : Subalgebra ℚ (G → ℚ))
    (hA : ∀ x y : G, x ≠ y → ∃ f ∈ A, f x ≠ f y) : A = ⊤ := by
  classical
  haveI := Fintype.ofFinite G
  have key : ∀ x y : G, ∃ g ∈ A, g x = 1 ∧ (x ≠ y → g y = 0) := by
    intro x y
    by_cases hxy : x = y
    · exact ⟨1, A.one_mem, rfl, fun h => absurd hxy h⟩
    · obtain ⟨f, hf, hne⟩ := hA x y hxy
      refine ⟨(f x - f y)⁻¹ • (f - algebraMap ℚ (G → ℚ) (f y)),
        A.smul_mem (A.sub_mem hf (A.algebraMap_mem _)) _, ?_, fun _ => ?_⟩
      · have h : f x - f y ≠ 0 := sub_ne_zero.mpr hne
        simp [Pi.algebraMap_apply, h]
      · simp [Pi.algebraMap_apply]
  choose g hg h1 h0 using key
  rw [eq_top_iff]
  intro h _
  have hh : h = ∑ x, h x • ∏ y, g x y := by
    funext z
    rw [Finset.sum_apply, Finset.sum_eq_single z]
    · simp [Finset.prod_apply, h1]
    · intro x _ hx
      have : (∏ y, g x y) z = 0 := by
        rw [Finset.prod_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ z) (h0 x z hx)
      simp only [Pi.smul_apply, this, smul_zero]
    · intro hz
      exact absurd (Finset.mem_univ z) hz
  rw [hh]
  exact A.sum_mem fun x _ => A.smul_mem (A.prod_mem fun y _ => hg x y) _

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_419757.main := by
  intro G _ A B hA hB
  rw [OMA_Helpers.eq_top_of_sep G A hA, OMA_Helpers.eq_top_of_sep G B hB]
