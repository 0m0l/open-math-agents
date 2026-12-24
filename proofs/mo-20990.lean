import OMAStatements.S_mo_20990
import Mathlib
-- Credit: @pankajarm

namespace OMA.X310w1A
open OMA.S_mo_20990

noncomputable def pA : PairMat 2 := (1, 1)
noncomputable def pB : PairMat 2 := (1, 1 + Matrix.single 0 1 1)


lemma not_equiv : ¬ PairEquiv pA pB := by
  rintro ⟨S, hS⟩
  have h2 := congrArg (fun p : PairMat 2 => p.2 0 1) hS
  simp only [conjPair, pA, pB, Matrix.mul_one] at h2
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one] at h2
  simp at h2

theorem sol : type_of% @OMA.S_mo_20990.main := by
  intro F _ _ _ _ n h
  obtain ⟨Φ, h1, h2⟩ := h 2
  exact not_equiv ((h1 pA pB).1 (h2 0 (fun S p => rfl) pA pB rfl))

end OMA.X310w1A

theorem OMA.solution : type_of% @OMA.S_mo_20990.main := OMA.X310w1A.sol
