import OMAReductions.R_oeis_a301891_R1_H2_R1
import Mathlib

/- https://oeis.org/A301891. Statement by @keiichisince1986-bot,
   reduction at 200 by @gblacher2 in #126431. The inverse of the
   matrix with rows (1,3) and (3,-1) is one tenth of itself.
   A single residue condition ensures both numerators divide by ten. -/
-- Credit: @pankajarm

private lemma invert (a u : ℤ) (h : 0 ≤ a + 3*u ∧ u ≤ 3*a ∧ 10 ∣ 3*a - u) :
    ∃ x y : ℕ, a = (x:ℤ) + 3*y ∧ u = 3*(x:ℤ) - y := by
  obtain ⟨hp, hq, y, hy⟩ := h
  refine ⟨(a - 3*y).toNat, y.toNat, ?_, ?_⟩ <;> omega

theorem OMA.solution : OMA.R_oeis_a301891_R1_H2_R1.H1 := by
  intro n k
  constructor
  · rintro ⟨x,y,z,w,hn,hk⟩
    have eq : 2*(n:ℤ)^2 = (x:ℤ)^2+y^2+z^2+w^2 := by exact_mod_cast hn
    have lin : (x:ℤ)+3*y+5*z+15*w = 4^k := by exact_mod_cast hk
    refine ⟨x+3*(y:ℤ),z+3*(w:ℤ),3*(x:ℤ)-y,3*(z:ℤ)-w,?_,?_,?_,?_⟩
    · linarith only [lin]
    · exact ⟨by omega, by omega, y, by ring⟩
    · exact ⟨by omega, by omega, w, by ring⟩
    · linear_combination -10 * eq
  · rintro ⟨a,b,u,v,lin,ha,hb,eq⟩
    obtain ⟨x,y,rfl,rfl⟩ := invert a u ha
    obtain ⟨z,w,rfl,rfl⟩ := invert b v hb
    refine ⟨x,y,z,w,?_,?_⟩
    · have hn : 2*(n:ℤ)^2 = (x:ℤ)^2+y^2+z^2+w^2 := by linarith only [eq]
      exact_mod_cast hn
    · have hk : (x:ℤ)+3*y+5*z+15*w = 4^k := by linarith only [lin]
      exact_mod_cast hk
