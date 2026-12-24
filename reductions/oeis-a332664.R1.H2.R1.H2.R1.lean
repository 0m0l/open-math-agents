import OMAReductions.R_oeis_a332664_R1_H2_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A332664
Count congruences in just the two higher powers. The signed total
tests all the congruences together, so no candidate pair has to be
specified. We prove the implication from nonvanishing that we need
instead of assuming a representation-count formula.
-/
namespace OMA.R_oeis_a332664_R1_H2_R1_H2_R1
open OMA.S_oeis_a332664 Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

def H1 : Prop := ∀ n m : ℕ, (n = 5 ∧ 147456 ≤ m) ∨ (n = 6 ∧ 57344 ≤ m) →
    (∑ d ∈ Icc 1 m, ZMod.χ₄ d *
      ∑ z ∈ range (m+1), ∑ w ∈ range (m+1),
        if z^5+w^n < m ∧ d ∣ m-(z^5+w^n) then (1 : ℤ) else 0) ≠ 0

def H2 : Prop := ∀ N : ℕ, (∑ d ∈ N.divisors, ZMod.χ₄ d) ≠ 0 →
    ∃ x y : ℕ, N = x^2 + y^2

lemma lift_sum : H2 := by
  intro N hn
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq h3
  have pq := Nat.prime_of_mem_primeFactors hq
  have hn0 := (Nat.mem_primeFactors.mp hq).2.2
  have cp : Nat.Coprime (q^padicValNat q N) (Nat.divMaxPow N q) :=
    (pq.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow pq.one_lt hn0)).pow_left _
  let f : ArithmeticFunction ℤ := ⟨fun x => ZMod.χ₄ x, by simp⟩
  have hf : f.IsMultiplicative := by
    constructor
    · change ZMod.χ₄ ((1:ℕ) : ZMod 4) = 1
      simp
    · intro a b _
      change ZMod.χ₄ ((a*b : ℕ) : ZMod 4) = ZMod.χ₄ a * ZMod.χ₄ b
      rw [Nat.cast_mul,map_mul]
  have hg : (f * ζ).IsMultiplicative := hf.mul isMultiplicative_zeta.natCast
  have ht : (f * ζ) N ≠ 0 := by rw [coe_mul_zeta_apply]; exact hn
  have he := hg.map_mul_of_coprime cp
  rw [Nat.pow_padicValNat_mul_divMaxPow] at he
  by_contra no
  have kill : (f * ζ) (q^padicValNat q N) = 0 := by
    rw [coe_mul_zeta_apply,Nat.sum_divisors_prime_pow pq]
    change ∑ j ∈ range (padicValNat q N+1), ZMod.χ₄ ((q^j : ℕ) : ZMod 4) = 0
    simp only [Nat.cast_pow,map_pow,ZMod.χ₄_nat_three_mod_four h3]
    have ev : Even (padicValNat q N+1) := (Nat.not_even_iff_odd.mp no).add_one
    have t := geom_sum_mul (-1:ℤ) (padicValNat q N+1)
    rw [ev.neg_one_pow] at t
    linarith
  exact ht (by rw [he,kill,zero_mul])

theorem main : H1 → H2 → OMA.R_oeis_a332664_R1_H2_R1.H2 := by
  intro bias lift
  have good (n m : ℕ) (h : (n = 5 ∧ 147456 ≤ m) ∨ (n = 6 ∧ 57344 ≤ m)) :
      m ∉ NotRep n := by
    intro no
    apply bias n m h
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro z _
    rw [sum_comm]
    apply sum_eq_zero
    intro w _
    by_cases e : z^5+w^n < m
    · have eq : (Icc 1 m).filter (fun d => d ∣ m-(z^5+w^n)) = (m-(z^5+w^n)).divisors := by
        ext d
        simp only [mem_filter,mem_Icc,Nat.mem_divisors]
        constructor
        · exact fun t => ⟨t.2,by omega⟩
        · intro t
          exact ⟨⟨Nat.pos_of_dvd_of_pos t.1 (by omega), (Nat.le_of_dvd (by omega) t.1).trans
            (Nat.sub_le _ _)⟩,t.1⟩
      simp only [e,true_and,mul_ite,mul_one,mul_zero,← sum_filter,eq]
      by_contra bad
      obtain ⟨x,y,hxy⟩ := lift _ bad
      exact no ⟨x,y,z,w,by omega⟩
    · simp [e]
  exact ⟨fun m h => good 5 m (.inl ⟨rfl,h⟩),fun m h => good 6 m (.inr ⟨rfl,h⟩)⟩

end OMA.R_oeis_a332664_R1_H2_R1_H2_R1
