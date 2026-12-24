import OMAStatements.S_mo_326146
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326146.main := by
  intro n p hn
  let A : Matrix (Fin n) (Fin 10) ℂ := Matrix.of fun i j => OMA.S_mo_326146.monomials (p i) j
  have hk : LinearMap.ker (Matrix.mulVecLin A) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using hn
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨c, hc0, fun i => ?_⟩
  have := congrFun (LinearMap.mem_ker.mp hc) i
  simpa [A, Matrix.mulVec, dotProduct, mul_comm] using this
