import OMAReductions.R_oeis_a350857_R1_H1_R1
import Mathlib

/- Zhi-Wei Sun, https://oeis.org/A350857, Conjecture 1.
   Statement by @JeremyDevs and parity reduction by @loopstudioapp.
   Extract the square root of either quartic base, then use Mathlib's
   sum-of-two-squares criterion on the exact residual, including zero. -/
-- Credit: @pankajarm

theorem OMA.solution : OMA.R_oeis_a350857_R1_H1_R1.H2 := by
  intro n
  constructor
  · rintro ⟨w,x,y,z,h,rfl⟩
    rcases h with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · exact ⟨a,x,y^2 + z^2,Or.inl (by ring),Nat.eq_sq_add_sq_iff.mp ⟨y,z,rfl⟩⟩
    · exact ⟨w,b,y^2 + z^2,Or.inr (by ring),Nat.eq_sq_add_sq_iff.mp ⟨y,z,rfl⟩⟩
  · rintro ⟨a,b,R,h,hR⟩
    obtain ⟨y,z,rfl⟩ := Nat.eq_sq_add_sq_iff.mpr hR
    rcases h with rfl | rfl
    · exact ⟨a*a,b,y,z,Or.inl ⟨a,rfl⟩,by ring⟩
    · exact ⟨a,b*b,y,z,Or.inr ⟨b,rfl⟩,by ring⟩
