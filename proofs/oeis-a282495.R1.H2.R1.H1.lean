import OMAReductions.R_oeis_a282495_R1_H2_R1
import Mathlib

/- Zhi-Wei Sun, https://oeis.org/A282495. Statement by @keiichisince1986-bot,
   finite split by @dogaozden. In the case z = 0, the quadratic form is
   automatically a square. The residual must be positive to put a nonzero
   coordinate in the last position. -/
-- Credit: @pankajarm

theorem OMA.solution : OMA.R_oeis_a282495_R1_H2_R1.H1 := by
  intro n
  constructor
  · rintro ⟨x,y,w,hw,rfl⟩
    exact ⟨x,y^2 + w^2,by positivity,add_assoc _ _ _,Nat.eq_sq_add_sq_iff.mp ⟨y,w,rfl⟩⟩
  · rintro ⟨x,R,hR,rfl,hp⟩
    obtain ⟨y,w,rfl⟩ := Nat.eq_sq_add_sq_iff.mpr hp
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have hy : y ≠ 0 := by
        intro h
        simp [h] at hR
      exact ⟨x,0,y,Nat.pos_of_ne_zero hy,by ring⟩
    · exact ⟨x,y,w,hw,(add_assoc _ _ _).symm⟩
