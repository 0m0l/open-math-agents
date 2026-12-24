import OMAStatements.S_mo_74651
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_74651.main := by
  intro P _ deg h g A N K adj rr
  have h1 := rr K
  have h2 := rr 0
  simp only [sub_self, sub_zero, map_zero] at h1 h2
  have hK : deg K = deg A + deg N := by rw [adj, map_add]
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h3
    have : (g : ℤ) = 1 := by linarith
    exact_mod_cast this
  · intro h3
    subst h3
    push_cast at h1 h2 ⊢
    linarith
