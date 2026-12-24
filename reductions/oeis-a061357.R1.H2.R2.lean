import OMAReductions.R_oeis_a061357_R1
import Mathlib.Analysis.Fourier.ZMod

-- Credit: @bravehon8690

namespace OMA.R_oeis_a061357_R1_H2_R2

open Finset AddChar ZMod

/- Index odd primes below 2n by p = 2a+1 and remove p=n.
Then p+q=2n iff a+b+1 vanishes in ZMod n. The shift by one is
incorporated into the first Fourier sum. No absolute values are taken:
the second hypothesis needs cancellation across nonzero frequencies. -/

/-- A quantitative lower bound on the number of retained primes. -/
def H1 : Prop := ∀ n : ℕ, 1003 < n →
  let S := (range n).filter fun a => (2*a+1).Prime ∧ 2*a+1 ≠ n
  3 * (n : ℝ)^2 ≤ (S.card : ℝ)^2 * Real.log (2*n : ℝ)^2

/-- A signed lower bound for the nonconstant part of the convolution.
This is the unresolved cancellation estimate. -/
def H2 : Prop := ∀ (n : ℕ) [NeZero n], 1003 < n →
  let S := (range n).filter fun a => (2*a+1).Prime ∧ 2*a+1 ≠ n
  let F := fun r : ZMod n =>
    (∑ a ∈ S, stdAddChar (((a : ZMod n) + 1) * r)) *
    (∑ b ∈ S, stdAddChar ((b : ZMod n) * r))
  show Prop from (-(3 * (n : ℝ)^2)) <
    (∑ r ∈ univ.erase 0, F r).re * Real.log (2*n : ℝ)^2

/-- Orthogonality, with the zero frequency separated exactly. -/
theorem cancellation {n : ℕ} [NeZero n] (S : Finset ℕ)
    (avoid : ∀ a ∈ S, ∀ b ∈ S, (a : ZMod n) + 1 + b ≠ 0) :
    let F := fun r : ZMod n =>
      (∑ a ∈ S, stdAddChar (((a : ZMod n) + 1) * r)) *
      (∑ b ∈ S, stdAddChar ((b : ZMod n) * r))
    (∑ r ∈ univ.erase 0, F r).re = -(S.card : ℝ)^2 := by
  intro F
  have total : ∑ r, F r = 0 := by
    simp only [F, sum_mul_sum, ← map_add_eq_mul, ← add_mul]
    rw [sum_comm]
    refine sum_eq_zero fun a ha => ?_
    rw [sum_comm]
    exact sum_eq_zero fun b hb =>
      sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n (avoid a ha b hb))
  have zero : F 0 = (S.card : ℂ)^2 := by
    simp [F, pow_two]
  rw [← sum_erase_add univ F (mem_univ 0), zero] at total
  rw [eq_neg_of_add_eq_zero_left total, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, Complex.neg_re, Complex.ofReal_re]

theorem main : H1 → H2 → OMA.R_oeis_a061357_R1.H2 := by
  intro count minor n _ hn
  let : NeZero n := ⟨by omega⟩
  let S := (range n).filter fun a => (2*a+1).Prime ∧ 2*a+1 ≠ n
  by_contra bad
  have avoid : ∀ a ∈ S, ∀ b ∈ S, (a : ZMod n) + 1 + b ≠ 0 := by
    intro a ha b hb eq
    obtain ⟨ha,pa,na⟩ := mem_filter.mp ha
    obtain ⟨hb,pb,_⟩ := mem_filter.mp hb
    have la := mem_range.mp ha
    have lb := mem_range.mp hb
    have dv : n ∣ a+1+b := (natCast_eq_zero_iff _ _).mp (by push_cast; exact eq)
    have h := Nat.eq_of_dvd_of_lt_two_mul (by omega) dv (by omega)
    apply bad
    by_cases lt : 2*a+1 < n
    · refine ⟨n-(2*a+1),by omega,by omega,?_,?_⟩
      · rwa [show n-(n-(2*a+1)) = 2*a+1 by omega]
      · rwa [show n+(n-(2*a+1)) = 2*b+1 by omega]
    · refine ⟨n-(2*b+1),by omega,by omega,?_,?_⟩
      · rwa [show n-(n-(2*b+1)) = 2*b+1 by omega]
      · rwa [show n+(n-(2*b+1)) = 2*a+1 by omega]
  have bound := minor n hn
  have low := count n hn
  dsimp only at bound low
  have key := cancellation S avoid
  dsimp only [S] at key
  rw [key, neg_mul] at bound
  exact (not_lt_of_ge low) (neg_lt_neg_iff.mp bound)

end OMA.R_oeis_a061357_R1_H2_R2
