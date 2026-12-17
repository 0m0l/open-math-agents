import OMAReductions.R_oeis_a338094_R1_H2_R1
import Mathlib.NumberTheory.SumTwoSquares

/-!
Center the first two coordinates at a power of two. If n is between 4^j and
2*4^j, an unrestricted representation of the odd remainder by the form
2d²+z²+w² automatically has d at most 2^j. In the other half of the scale,
first test the pairs (1,1) and (0,2). Only the failures of both tests require
a search for a larger center and a bounded displacement.
-/
-- Credit: @mrcoven94
namespace OMA.R_oeis_a338094_R1_H2_R1_H2_R1

/-- The odd integers are represented by the ternary form with coefficients 2,1,1. -/
def H1 : Prop := ∀ t : ℕ, ∃ d z w : ℕ, 2*t+1 = 2*d^2 + z^2 + w^2

/-- In the upper part of a power-of-four interval, find a two-square residual
when neither representation centered at one works. -/
def H2 : Prop := ∀ n j : ℕ, 450 < n → 2*4^j < n → n < 4^(j+1) →
    (∃ p ∈ (2*n-1).primeFactors, p%4 = 3 ∧ ¬ Even (padicValNat p (2*n-1))) →
    (∃ p ∈ (2*n-3).primeFactors, p%4 = 3 ∧ ¬ Even (padicValNat p (2*n-3))) →
    ∃ e d : ℕ, 0 < e ∧ d ≤ 2^e ∧ 2*(4^e+d^2) ≤ 2*n+1 ∧
      ∀ q ∈ (2*n+1-2*(4^e+d^2)).primeFactors, q%4 = 3 →
        Even (padicValNat q (2*n+1-2*(4^e+d^2)))

theorem centered (n j d z w : ℕ) (hd : d ≤ 2^j)
    (h : 2*n+1 = 2*(4^j+d^2) + z^2 + w^2) :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x+y=2^k ∧
      2*n+1 = x^2+y^2+z^2+w^2 := by
  have hc : 4^j = ((2:ℕ)^j)^2 := by rw [← pow_mul, Nat.mul_comm j 2, pow_mul]; rfl
  have hsub := Nat.sub_add_cancel hd
  have hsum : (2^j-d)^2 + (2^j+d)^2 = 2*(4^j+d^2) := by
    rw [hc]
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hd
    rw [ha, Nat.add_sub_cancel_left]
    ring
  have eqn : 2*n+1 = (2^j-d)^2+(2^j+d)^2+z^2+w^2 := by rw [hsum]; exact h
  obtain hzw | hwz := le_total z w
  · exact ⟨2^j-d,2^j+d,z,w,j+1,by omega,hzw,by omega,by rw [pow_succ]; omega,eqn⟩
  · exact ⟨2^j-d,2^j+d,w,z,j+1,by omega,hwz,by omega,by rw [pow_succ]; omega,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a338094_R1_H2_R1.H2 := by
  classical
  intro ternary upper n hn
  let j := Nat.log 4 n
  have lo : 4^j ≤ n := Nat.pow_log_le_self 4 (by omega)
  have hi : n < 4^(j+1) := Nat.lt_pow_succ_log_self (by decide) n
  by_cases band : n ≤ 2*4^j
  · obtain ⟨d,z,w,h⟩ := ternary (n-4^j)
    have hd2 : d^2 ≤ 4^j := by omega
    have hc : 4^j = ((2:ℕ)^j)^2 := by rw [← pow_mul, Nat.mul_comm j 2, pow_mul]; rfl
    apply centered n j d z w
    · rw [hc] at hd2
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hd2
    · omega
  by_cases h1 : ∃ z w : ℕ, 2*n-1 = z^2+w^2
  · obtain ⟨z,w,h⟩ := h1
    apply centered n 0 0 z w (by decide)
    norm_num
    omega
  by_cases h2 : ∃ z w : ℕ, 2*n-3 = z^2+w^2
  · obtain ⟨z,w,h⟩ := h2
    apply centered n 0 1 z w (by decide)
    norm_num
    omega
  rw [Nat.eq_sq_add_sq_iff] at h1 h2
  push Not at h1 h2
  obtain ⟨e,d,_,hd,hle,good⟩ := upper n j hn (by omega) hi h1 h2
  obtain ⟨z,w,h⟩ := Nat.eq_sq_add_sq_iff.mpr good
  exact centered n e d z w hd (by omega)

end OMA.R_oeis_a338094_R1_H2_R1_H2_R1
