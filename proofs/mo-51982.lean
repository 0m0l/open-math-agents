import OMAStatements.S_mo_51982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_51982.main := by
  intro k A _ _ _ _ n
  induction n with
  | zero =>
    intro x _
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    trivial
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz]
      refine Submodule.add_mem _ (Submodule.smul_mem_smul ha trivial) ?_
      have h1 := Submodule.smul_mem_smul hb (ih a ha)
      rw [← Submodule.mul_smul, ← pow_succ'] at h1
      exact h1
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
