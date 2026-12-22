import OMAStatements.S_mo_92470
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_92470.main := by
  intro m n B A b hA hb L R target
  have key : ∀ x : Fin n → Bool, OMA.S_mo_92470.selectedSum A x =
      OMA.S_mo_92470.selectedSum L (fun j => x (OMA.S_mo_92470.halfSplit n (Sum.inl j))) +
      OMA.S_mo_92470.selectedSum R (fun j => x (OMA.S_mo_92470.halfSplit n (Sum.inr j))) := by
    intro x
    funext i
    simp only [OMA.S_mo_92470.selectedSum, Pi.add_apply, L, R]
    rw [← Equiv.sum_comp (OMA.S_mo_92470.halfSplit n), Fintype.sum_sum_type]
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_92470.sums
    exact (card_image_le).trans (by simp)
  · unfold OMA.S_mo_92470.sums
    exact (card_image_le).trans (by simp)
  · constructor
    · rintro ⟨x, hx⟩
      refine ⟨_, mem_image_of_mem _ (mem_univ (fun j => x (OMA.S_mo_92470.halfSplit n (Sum.inl j)))), ?_⟩
      unfold OMA.S_mo_92470.sums
      refine mem_image.mpr ⟨fun j => x (OMA.S_mo_92470.halfSplit n (Sum.inr j)), mem_univ _, ?_⟩
      rw [← hx, key x]; abel
    · rintro ⟨y, hy, hr⟩
      unfold OMA.S_mo_92470.sums at hy hr
      obtain ⟨xl, -, hxl⟩ := mem_image.mp hy
      obtain ⟨xr, -, hxr⟩ := mem_image.mp hr
      refine ⟨fun j => Sum.elim xl xr ((OMA.S_mo_92470.halfSplit n).symm j), ?_⟩
      rw [key]
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
      rw [hxl, hxr]; abel
