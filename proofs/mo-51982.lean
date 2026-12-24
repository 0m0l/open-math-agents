import OMAStatements.S_mo_51982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_51982.main := by
  intro k A _ _ _ _ n
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro b hb a ha
      rw [Derivation.leibniz]
      refine Submodule.add_mem _ ?_ ?_
      · have h := ih a ha
        have := Submodule.smul_mem_smul hb h
        rwa [← smul_assoc, smul_eq_mul, ← pow_succ'] at this
      · exact Submodule.smul_mem_smul ha Submodule.mem_top
    · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
