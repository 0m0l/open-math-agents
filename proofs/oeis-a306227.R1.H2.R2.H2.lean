import OMAReductions.R_oeis_a306227_R1_H2_R2

/-!
# The local character test for two positive squares

The divisor character sum factors into prime-power sums. A prime in
class 3 to odd exponent kills the product. A product greater than one
requires a prime in class 1. When N is square this prime divides its
square root, and squaring its Gaussian representation gives a pair
with both coordinates positive, after scaling.

Credit: @ihor-sokoliuk
-/

namespace OMA.A306227Local

open Finset ZMod ArithmeticFunction
open scoped ArithmeticFunction.zeta

lemma factor_sum (N : ℕ) (hN : N ≠ 0) :
    (∑ d ∈ N.divisors, χ₄ d) =
    ∏ p ∈ N.primeFactors, ∑ i ∈ range (N.factorization p + 1), (χ₄ p)^i := by
  let f : ArithmeticFunction ℤ := ⟨fun d => χ₄ d, by simp⟩
  have hf : f.IsMultiplicative := by
    constructor
    · change χ₄ (↑(1 : ℕ)) = 1
      simp
    · intro m n _
      change χ₄ (↑(m*n)) = χ₄ m * χ₄ n
      rw [Nat.cast_mul, map_mul]
  have h : (ζ * f).IsMultiplicative := isMultiplicative_zeta.natCast.mul hf
  change ∑ d ∈ N.divisors, f d = _
  rw [← coe_zeta_mul_apply, h.multiplicative_factorization _ hN]
  refine prod_congr N.support_factorization ?_
  intro p hp
  change (ζ * f) (p ^ N.factorization p) = _
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  refine sum_congr rfl fun i _ => ?_
  change χ₄ (↑(p^i)) = (χ₄ p)^i
  rw [Nat.cast_pow, map_pow]

lemma class_three_sum {p k : ℕ} (hp : p%4 = 3) :
    (∑ i ∈ range (k+1), (χ₄ p)^i) = if Even k then 1 else 0 := by
  rw [χ₄_nat_three_mod_four hp]
  have h := geom_sum_mul (-1 : ℤ) (k+1)
  rw [pow_succ] at h
  split
  · rename_i hk
    rw [hk.neg_one_pow] at h
    omega
  · rename_i hk
    rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow] at h
    omega

lemma even_class_three {N : ℕ} (hN : N ≠ 0) (hs : 0 < ∑ d ∈ N.divisors, χ₄ d) :
    ∀ p ∈ N.primeFactors, p%4 = 3 → Even (N.factorization p) := by
  intro p hp h3
  by_contra he
  rw [factor_sum N hN] at hs
  apply hs.ne'
  exact prod_eq_zero hp ((class_three_sum h3).trans (if_neg he))

lemma has_split_prime {N : ℕ} (hn : N%4 = 1) (hs : 1 < ∑ d ∈ N.divisors, χ₄ d) :
    ∃ p ∈ N.primeFactors, p%4 = 1 := by
  have he := even_class_three (by omega : N ≠ 0) (by omega)
  by_contra! hnone
  rw [factor_sum N (by omega)] at hs
  apply hs.ne
  symm
  refine prod_eq_one fun p hp => ?_
  have ho := Odd.of_dvd_nat (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hn)) (Nat.dvd_of_mem_primeFactors hp)
  have h3 : p%4 = 3 := by
    have h1 := hnone p hp
    rw [Nat.odd_iff] at ho
    omega
  rw [class_three_sum h3, if_pos (he p hp h3)]

lemma square_scale {a b c : ℕ} (ha : 0 < a) (hlt : a < b) (hc : 0 < c) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ ((a^2 + b^2)*c)^2 = u^2 + v^2 := by
  have hlt' : a^2 < b^2 := by nlinarith
  refine ⟨(b^2 - a^2)*c, 2*a*b*c, Nat.mul_pos (Nat.sub_pos_of_lt hlt') hc,
    by have : 0 < b := by omega
       positivity, ?_⟩
  have hrem : b^2 - a^2 + a^2 = b^2 := Nat.sub_add_cancel hlt'.le
  have hsq : (b^2 - a^2)^2 + (2*a*b)^2 = (a^2 + b^2)^2 := by
    have hsq := congrArg (fun x : ℕ => x^2) hrem
    have hmul := congrArg (fun x : ℕ => x*a^2) hrem
    nlinarith only [hsq, hmul]
  rw [mul_pow, mul_pow (b^2-a^2), mul_pow (2*a*b), ← add_mul, hsq]

lemma off_axis_square {N p : ℕ} (hn : N%4 = 1) (hN : N.sqrt^2 = N)
    (hp : p ∈ N.primeFactors) (h1 : p%4 = 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ N = a^2 + b^2 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨pp⟩
  have hd : p ∣ N.sqrt := pp.dvd_of_dvd_pow (hN.symm ▸ Nat.dvd_of_mem_primeFactors hp :
    p ∣ N.sqrt^2)
  obtain ⟨c,hc⟩ := hd
  obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hcp : 0 < c := by
    by_contra! h
    have : c = 0 := by omega
    rw [hc, this] at hN
    simp at hN
    omega
  have ha : 0 < a := by
    by_contra! h
    apply pp.prime.not_isSquare
    exact ⟨b, by simpa [show a = 0 by omega, pow_two] using hab.symm⟩
  have hb : 0 < b := by
    by_contra! h
    apply pp.prime.not_isSquare
    exact ⟨a, by simpa [show b = 0 by omega, pow_two] using hab.symm⟩
  have hne : a ≠ b := by
    rintro rfl
    omega
  rw [← hN, hc, ← hab]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact square_scale ha hlt hcp
  · rw [add_comm (a^2)]
    exact square_scale hb hgt hcp

end OMA.A306227Local

open OMA.A306227Local

theorem OMA.solution : OMA.R_oeis_a306227_R1_H2_R2.H2 := by
  intro N hn hs
  split at hs
  · rename_i hN
    obtain ⟨p,hp,h1⟩ := has_split_prime hn hs
    exact off_axis_square hn hN hp h1
  · rename_i hns
    have hrep : ∃ a b : ℕ, N = a^2 + b^2 := by
      apply Nat.eq_sq_add_sq_iff.mpr
      intro p hp h3
      rw [← Nat.factorization_def N (Nat.prime_of_mem_primeFactors hp)]
      exact even_class_three (by omega : N ≠ 0) hs p hp h3
    obtain ⟨a,b,hab⟩ := hrep
    refine ⟨a,b,?_,?_,hab⟩
    · by_contra! h
      apply hns
      simp [hab, show a = 0 by omega, Nat.sqrt_eq']
    · by_contra! h
      apply hns
      simp [hab, show b = 0 by omega, Nat.sqrt_eq']
