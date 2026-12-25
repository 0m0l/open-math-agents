import OMAReductions.R_oeis_a282562_R1_H2_R1
import Mathlib

/- Zhi-Wei Sun, https://oeis.org/A282562. Statement by
   @keiichisince1986-bot and the split at 300 by @dogaozden.
   Write A = 3z + 111w and let t be the square root.
   Factoring A² - t² gives d = (A-t)/2 and e = (A+t)/2.
   The argument avoids division by w and includes w = 0. -/
-- Credit: @pankajarm

private lemma square_mod_two (x : ℕ) : x^2 % 2 = x % 2 := by
  rw [pow_two, Nat.mul_mod]
  rcases show x % 2 = 0 ∨ x % 2 = 1 by omega with h | h <;> rw [h]

private lemma factors (A t w : ℕ) (ht : A^2 = t^2 + 12320*w^2)
    (hu : 111*w ≤ A) : ∃ d e : ℕ, d+e = A ∧ d*e = 3080*w^2 ∧ d ≤ 55*w := by
  have htA : t ≤ A := by nlinarith
  have htw : A ≤ t + 110*w := by
    have hw : w ≤ t := by nlinarith [Nat.pow_le_pow_left hu 2]
    nlinarith [Nat.mul_le_mul_right w hw]
  have h₁ := square_mod_two A
  have h₂ := square_mod_two t
  let d := (A-t)/2
  have hd : A = 2*d + t := by unfold d; omega
  refine ⟨d,d+t,by omega,?_,by omega⟩
  rw [hd] at ht
  nlinarith

theorem OMA.solution : OMA.R_oeis_a282562_R1_H2_R1.H2 := by
  intro m
  constructor
  · rintro ⟨z,w,rfl,t,ht⟩
    have h : (3*z+111*w)^2 = t^2 + 12320*w^2 := by
      linear_combination ht
    obtain ⟨d,e,hs,hp,hd⟩ := factors _ _ _ h (by omega)
    refine ⟨w,d,e,?_,hp,hd,by omega,by omega⟩
    rw [show d+e-111*w = 3*z by omega]
    ring
  · rintro ⟨w,d,e,rfl,hp,hd,hl,hr⟩
    let z := (d+e-111*w)/3
    have hs : d + e = 3*z + 111*w := by unfold z; omega
    have he : d ≤ e := by omega
    refine ⟨z,w,?_,e-d,?_⟩
    · rw [show d+e-111*w = 3*z by omega]
      ring
    · have h : (3*z+111*w)^2 = (e-d)*(e-d) + 4*(3080*w^2) := by
        rw [← hs, ← hp]
        generalize ht : e-d = t
        have he' : e = t+d := by omega
        rw [he']
        ring
      nlinarith only [h]
