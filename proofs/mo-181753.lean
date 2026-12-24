import OMAStatements.S_mo_181753
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181753.main := by
  intro f
  have hf : ∀ x : ℤ, f x = x * f 1 := by
    intro x
    have h := map_zsmul f x 1
    simpa using h
  refine ⟨?_, ?_⟩
  · have h1 : f.symm 1 * f 1 = 1 := by
      rw [← hf, AddEquiv.apply_symm_apply]
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right _ h1) with h | h
    · left
      intro x
      rw [hf, h, mul_one]
    · right
      intro x
      rw [hf, h, mul_neg_one]
  · intro g hg
    have h0 : g 1 = 0 := by
      have := hg 1
      omega
    have h1 : (1 : ℤ) = 0 := g.injective (by rw [h0, map_zero])
    exact one_ne_zero h1
