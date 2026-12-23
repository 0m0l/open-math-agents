import OMAStatements.S_mo_326146
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_326146.main := by
  intro n p hn
  let L : (Fin 10 → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun c i => ∑ j, c j * OMA.S_mo_326146.monomials (p i) j
      map_add' := by
        intro a b
        funext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        funext i
        simp [mul_assoc, Finset.mul_sum] }
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨c, hc0, fun i => ?_⟩
  have := congr_fun (LinearMap.mem_ker.mp hc) i
  exact this
