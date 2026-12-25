import OMAReductions.R_oeis_a260625_R1_H2_R1
import Mathlib

/- Sun's A260625, https://oeis.org/A260625. Statement by @keiichisince1986-bot
   and first split by @loopstudioapp. Reduce the fraction t/x, where t is
   a square root. Its denominator q divides the common factor of x and t,
   so x = q²k. The remaining identity is k(p² - yzq²) = (3y + 13z)yz. -/
-- Credit: @pankajarm

theorem OMA.solution : OMA.R_oeis_a260625_R1_H2_R1.H2 := by
  intro x y z hx hy hz
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨g,p,q,hg,hcop,rfl,rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right t hx)
    have hq : 0 < q := Nat.pos_of_mul_pos_right hx
    have eq : p^2*g = q*((q*g + 3*y + 13*z)*y*z) := by
      apply Nat.eq_of_mul_eq_mul_right hg
      calc
        _ = p*g*(p*g) := by ring
        _ = _ := by rw [← ht]; ring
    have hdiv : q ∣ g :=
      (hcop.symm.pow_right 2).dvd_of_dvd_mul_left ⟨_,eq⟩
    obtain ⟨k,rfl⟩ := hdiv
    have hk : 0 < k := Nat.pos_of_mul_pos_left hg
    have he : k*p^2 = k*(y*z*q^2) + (3*y+13*z)*y*z := by
      apply Nat.eq_of_mul_eq_mul_left hq
      calc
        _ = p^2*(q*k) := by ring
        _ = _ := by rw [eq]; ring
    have hlt : y*z*q^2 < p^2 := by
      have hp : 0 < (3*y+13*z)*y*z := by positivity
      by_contra! hb
      have := Nat.mul_le_mul_left k hb
      omega
    refine ⟨p,q,k,p^2-y*z*q^2,hq,hk,by omega,hcop,by omega,?_,by ring⟩
    rw [Nat.mul_sub, he, Nat.add_sub_cancel_left]
  · rintro ⟨p,q,k,d,_,_,_,_,hp,hd,rfl⟩
    refine ⟨p*q*k,?_⟩
    symm
    calc
      _ = p^2*q^2*k^2 := by ring
      _ = (q^2*k)*(q^2*k*y*z + k*d) := by rw [hp]; ring
      _ = _ := by rw [hd]; ring
