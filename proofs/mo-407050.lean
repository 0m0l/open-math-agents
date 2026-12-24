import OMAStatements.S_mo_407050
import Mathlib
-- Credit: @pankajarm


open OMA.S_mo_407050 in
theorem OMA.solution : type_of% @OMA.S_mo_407050.main := by
  refine ⟨isCompact_univ, fun ε hε x => by simpa using hε, ?_, ?_⟩
  · have : LinearMap.ker dirac = ⊤ := by
      ext σ; simp [dirac]
    rw [this, finrank_top]
    rw [Module.finrank_pi_fintype, finrank_euclideanSpace]; simp
  · rintro ⟨σ, -, hn, h0⟩
    have : σ = 0 := funext fun u => by cases u; exact h0
    rw [this, norm_zero] at hn
    exact zero_ne_one hn
