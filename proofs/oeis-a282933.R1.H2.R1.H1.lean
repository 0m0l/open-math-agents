import OMAReductions.R_oeis_a282933_R1_H2_R1
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : OMA.R_oeis_a282933_R1_H2_R1.H1 := by
  intro n x hx
  constructor
  · intro hp
    obtain ⟨u,v,e⟩ := Nat.eq_sq_add_sq_iff.mpr hp
    by_cases hv : 0 < v
    · exact ⟨u,v,hv,by omega⟩
    have h : 0 < u := by
      by_contra! h
      rw [show v = 0 by omega,show u = 0 by omega] at e
      norm_num at e
      omega
    exact ⟨v,u,h,by omega⟩
  · rintro ⟨z,w,_,e⟩
    exact Nat.eq_sq_add_sq_iff.mp ⟨z,w,by omega⟩
