import OMAStatements.S_mo_168721
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

-- Kernel of A composed with extend-by-zero from Fin (k+1) is nonzero by finrank; extend the kernel vector by zero.
theorem OMA.solution : type_of% @OMA.S_mo_168721.main := fun k n h A => by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin ∘ₗ Function.ExtendByZero.linearMap ℝ (Fin.castLE h)) (by simp))
  exact ⟨_, fun e => hw0 (funext fun i => by simpa [(Fin.castLE_injective h).extend_apply] using congrFun e (Fin.castLE h i)), hw,
    fun j hj => Function.extend_apply' _ _ _ fun ⟨a, e⟩ => by cases e; simp at hj; omega⟩
