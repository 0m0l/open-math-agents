import OMAReductions.R_oeis_a036559_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a036559_R1_H2_R1_H2_R1
open OMA.S_oeis_a036559

/-- Factor out the entire square part and lift a representation of the squarefree
part. In residue two the lifted height cannot vanish. A counterexample forces
its absolute value to be one, so the square factor was trivial. -/
theorem forced (n : ℕ) (h4 : ¬ 4 ∣ n) (h16 : n % 16 ≠ 10) (h3 : n % 3 = 2)
    (hbad : ¬ Attainable n) :
    Squarefree n ∧ ∃ x y : ℤ, (n : ℤ) = x^2 + x*y + y^2 + 2 := by
  obtain ⟨m, p, hpm, hm⟩ := Nat.sq_mul_squarefree n
  have hm4 : ¬ 4 ∣ m := fun h => h4 (hpm ▸ dvd_mul_of_dvd_right h (p^2))
  have hm3 : ¬ 3 ∣ m := by
    intro h
    have : 3 ∣ n := hpm ▸ dvd_mul_of_dvd_right h (p^2)
    omega
  have hm16 : m % 16 ≠ 10 := by
    intro h
    have ho : ¬ 2 ∣ p := by
      rintro ⟨j,hj⟩
      exact h4 ⟨j^2*m, by rw [← hpm,hj]; ring⟩
    have hp : p % 16 = 1 ∨ p % 16 = 3 ∨ p % 16 = 5 ∨ p % 16 = 7 ∨
        p % 16 = 9 ∨ p % 16 = 11 ∨ p % 16 = 13 ∨ p % 16 = 15 := by omega
    apply h16
    rw [← hpm,Nat.mul_mod,Nat.pow_mod,h]
    rcases hp with r|r|r|r|r|r|r|r <;> rw [r]
  obtain ⟨x,y,z,he⟩ := BarlowTwoReflections.bare_witness hm4 hm16 hm3
  have hn : (n : ℤ) = (p*x)^2 + p*x*(p*y) + (p*y)^2 + 2*(p*z)^2 := by
    rw [← hpm]; push_cast; rw [he]; ring
  have hb : |(p : ℤ)*z| < 2 := lt_of_not_ge fun h => hbad ⟨_,_,_,hn,Or.inl h⟩
  have hz : (p : ℤ)*z ≠ 0 := by
    intro h
    have hq : (n : ℤ) = (p*x-p*y)^2 + 3*(p*x*(p*y)) := by rw [hn,h]; ring
    have hr : ∀ t : ℤ, t^2 % 3 ≠ 2 := by
      intro t
      rw [sq,Int.mul_emod]
      rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with e|e|e <;> rw [e] <;> decide
    exact hr (p*x-p*y) (by omega)
  have habs : |(p : ℤ)*z| = 1 := by have := abs_pos.mpr hz; omega
  have hp : p = 1 := by
    rw [abs_mul,Nat.abs_cast] at habs
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast (show (p : ℤ) ∣ 1 from ⟨|z|,habs.symm⟩))
  have hnm : n = m := by simpa [hp] using hpm.symm
  refine ⟨hnm.symm ▸ hm,p*x,p*y,?_⟩
  rw [hn,← sq_abs ((p : ℤ)*z),habs]
  ring

def H1 : Prop := ∀ n : ℕ, n.Prime → Squarefree n → n % 3 = 2 →
  n ∉ ({2,5,14,23,38,230} : Finset ℕ) → n % 16 ≠ 10 →
  ¬ (IsSquare (-(6*(n : ZMod 5))) ∧ IsSquare (-(6*(n : ZMod 23)))) →
  (∃ x y : ℤ, (n : ℤ) = x^2 + x*y + y^2 + 2) → Attainable n

def H2 : Prop := ∀ n : ℕ, ¬ n.Prime → Squarefree n → n % 3 = 2 →
  n ∉ ({2,5,14,23,38,230} : Finset ℕ) → n % 16 ≠ 10 →
  ¬ (IsSquare (-(6*(n : ZMod 5))) ∧ IsSquare (-(6*(n : ZMod 23)))) →
  (∃ x y : ℤ, (n : ℤ) = x^2 + x*y + y^2 + 2) → Attainable n

theorem main : H1 → H2 → OMA.R_oeis_a036559_R1_H2_R1.H2 := by
  intro h1 h2 n _ h4 he _ _ _ h16 h3 hr
  by_contra hbad
  obtain ⟨hs,h⟩ := forced n h4 h16 h3 hbad
  by_cases hp : n.Prime
  · exact hbad (h1 n hp hs h3 he h16 hr h)
  · exact hbad (h2 n hp hs h3 he h16 hr h)

end OMA.R_oeis_a036559_R1_H2_R1_H2_R1
