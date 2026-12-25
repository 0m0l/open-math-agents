import OMAReductions.R_oeis_a270073_R1_H2_R1
import Mathlib

/- Zhi-Wei Sun, https://oeis.org/A270073. Statement by
   @keiichisince1986-bot and tail by @dogaozden.
   Adding and subtracting k² leaves a pair of Eisenstein norms
   completed by squares. For the inverse, the parity necessary to
   halve the sum of the last two coordinates follows from the equations.
   A descent at three gives a filter on the candidate k. -/
-- Credit: @pankajarm

private lemma tri_square_mod (x : ℤ) :
    (x^2 % 3 = 0 ∧ x % 3 = 0) ∨ x^2 % 3 = 1 := by
  rw [pow_two, Int.mul_emod]
  rcases show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega with h | h | h <;>
    norm_num [h]

/-- Modulo 3 the norm is (x-y)² + t². After division by 3 only y² remains. -/
private lemma tri_div_three (x y t c : ℤ)
    (h : x^2 + x*y + y^2 + t^2 = 3*c) :
    ∃ u v : ℤ, x = y + 3*u ∧ t = 3*v ∧ y^2 + 3*(u^2 + y*u + v^2) = c := by
  have he : (x-y)^2 + t^2 = 3*(c-x*y) := by linear_combination h
  have hxy := tri_square_mod (x-y)
  have ht := tri_square_mod t
  have hx : x = y + 3*((x-y)/3) := by omega
  have hv : t = 3*(t/3) := by omega
  refine ⟨(x-y)/3, t/3, hx, hv, ?_⟩
  rw [hx, hv] at h
  linarith only [h]

private theorem obstruction (x y t : ℤ) (a b : ℕ) :
    x^2 + x*y + y^2 + t^2 ≠ (9:ℤ)^a * (9*(b:ℤ)+6) := by
  induction a generalizing x y t with
  | zero =>
    intro h
    rw [pow_zero, one_mul] at h
    obtain ⟨u,v,_,_,hc⟩ := tri_div_three x y t (3*(b:ℤ)+2) (by linear_combination h)
    have hy := tri_square_mod y
    omega
  | succ a ih =>
    intro h
    rw [pow_succ (9:ℤ) a] at h
    obtain ⟨u,v,hx,ht,hc⟩ := tri_div_three x y t (3*(9^a*(9*(b:ℤ)+6)))
      (by linear_combination h)
    have hy := tri_square_mod y
    have hw : y = 3*(y/3) := by omega
    apply ih (y/3 + u) (y/3) v
    rw [hx,ht,hw] at h
    linarith only [h]

private lemma norm_parity (x : ℤ) : x^2 % 2 = x % 2 := by
  rw [pow_two, Int.mul_emod]
  rcases show x % 2 = 0 ∨ x % 2 = 1 by omega with h | h <;> norm_num [h]

theorem OMA.solution : OMA.R_oeis_a270073_R1_H2_R1.H1 := by
  intro n
  constructor
  · rintro ⟨x,y,z,w,hxy,hw,hn,k,hk⟩
    have hw' := abs_le.mp hw
    have plus : (n:ℤ) + k^2 = (x:ℤ)^2 + x*y + (y:ℤ)^2 + (z+w)^2 := by
      linear_combination hn - hk
    have minus : (n:ℤ) - k^2 = (x:ℤ)^2 - x*y + (y:ℤ)^2 + ((z:ℤ)-w)^2 := by
      linear_combination hn + hk
    refine ⟨x,y,z+w,(z:ℤ)-w,k,by omega,by omega,by omega,by omega,plus,minus,?_⟩
    intro a b
    rw [plus,minus]
    constructor
    · exact obstruction x y (z+w) a b
    · convert obstruction x (-(y:ℤ)) ((z:ℤ)-w) a b using 2
      ring
  · rintro ⟨x,y,s,t,k,hx,hy,hs,ht,hp,hm,_⟩
    have h : s^2 + t^2 = 2*((n:ℤ) - x^2 - y^2) := by
      linear_combination -hp - hm
    have h₁ := norm_parity s
    have h₂ := norm_parity t
    let z := ((s+t)/2).toNat
    let w := s - (z:ℤ)
    have hz : 2*(z:ℤ) = s+t := by unfold z; omega
    have hsw : s = (z:ℤ)+w := by unfold w; omega
    have htw : t = (z:ℤ)-w := by unfold w; omega
    rw [hsw] at hp
    rw [htw] at hm
    refine ⟨x.toNat,y.toNat,z,w,by omega,abs_le.mpr (by omega),?_,k,?_⟩
    · rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg (hx.trans hy)]
      linarith only [hp,hm]
    · rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg (hx.trans hy)]
      linarith only [hp,hm]
