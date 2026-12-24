import OMAStatements.S_mo_510557
import Mathlib

-- Problem: mo-510557
-- Upstream: https://mathoverflow.net/questions/510557
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_510557.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ g K symm nondeg inv anti
    constructor
    · intro u v
      simpa only [inv, symm u (K v)] using anti u (K v)
    · intro u hu
      exact (inv u).symm.trans (by rw [nondeg (K u) hu, map_zero])
  · decide
  · intro Ω _ isForm d int6 mulForm leib stokes exactForm ω hw closed
    obtain ⟨α, ha, da⟩ := exactForm ω hw closed
    have square : d (ω * ω) = 0 := by
      rw [leib hw]
      simp [closed]
    have h := stokes _ (mulForm ha (mulForm hw hw))
    rw [leib ha] at h
    simp [da, square, ← mul_assoc] at h
    exact ⟨h, by rw [h]; exact lt_irrefl _⟩
