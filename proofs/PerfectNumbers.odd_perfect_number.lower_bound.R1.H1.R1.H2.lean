import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
For each odd candidate p below 3607 coprime to the forbidden primes, the kernel computes
the least exponent a whose divisor sum avoids the forbidden primes and the factor four,
and a weight w with p^29500 ≤ 2^w * p^a * (p-1)^29500. Beyond 3607 a single
monotonicity argument gives the same estimate with weight zero. Multiplication over the
distinct prime factors bounds the divisor sum using the total weight 24333.
-/

namespace OddPerfectEndgame

open Nat ArithmeticFunction Finset

lemma component_bound {p e k w : ℕ} (hp : p.Prime)
    (h : p ^ k ≤ 2 ^ w * p ^ e * (p - 1) ^ k) :
    (sigma 1 (p ^ e)) ^ k ≤ 2 ^ w * p ^ e * (p ^ e) ^ k := by
  have hs : sigma 1 (p ^ e) * (p - 1) ≤ p ^ e * p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    omega
  refine Nat.le_of_mul_le_mul_right (c := (p - 1) ^ k) ?_ (pow_pos (by have := hp.two_le; omega) _)
  calc
    _ = (sigma 1 (p ^ e) * (p - 1)) ^ k := (mul_pow ..).symm
    _ ≤ (p ^ e * p) ^ k := Nat.pow_le_pow_left hs _
    _ = (p ^ e) ^ k * p ^ k := mul_pow ..
    _ ≤ (p ^ e) ^ k * (2 ^ w * p ^ e * (p - 1) ^ k) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

lemma combine {n k : ℕ} (hn : n ≠ 0) (weight : ℕ → ℕ)
    (h : ∀ p ∈ n.primeFactors, p ^ k ≤
      2 ^ weight p * p ^ n.factorization p * (p - 1) ^ k) :
    (sigma 1 n) ^ k ≤ 2 ^ (∑ p ∈ n.primeFactors, weight p) * n * n ^ k := by
  have factorSize : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    prod_factorization_pow_eq_self hn
  have factorSigma : sigma 1 n =
      ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) :=
    isMultiplicative_sigma.multiplicative_factorization _ hn
  calc
    _ = ∏ p ∈ n.primeFactors, (sigma 1 (p ^ n.factorization p)) ^ k := by
      rw [factorSigma, Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, (2 ^ weight p * p ^ n.factorization p *
          (p ^ n.factorization p) ^ k) :=
      Finset.prod_le_prod' fun p hp => component_bound (prime_of_mem_primeFactors hp) (h p hp)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow,
        factorSize, Finset.prod_pow_eq_pow_sum]

lemma tail_bound {p t k : ℕ} (ht : 2 ≤ t) (hp : t ≤ p)
    (h : t ^ k ≤ t * (t - 1) ^ k) : p ^ k ≤ p * (p - 1) ^ k := by
  have hcross : p * (t - 1) ≤ t * (p - 1) := by
    have ht' : t - 1 + 1 = t := by omega
    have hp' : p - 1 + 1 = p := by omega
    nlinarith only [congrArg (p * ·) ht', congrArg (t * ·) hp', hp]
  refine Nat.le_of_mul_le_mul_right (c := (t - 1) ^ k) ?_ (pow_pos (by omega) _)
  calc
    _ = (p * (t - 1)) ^ k := (mul_pow ..).symm
    _ ≤ (t * (p - 1)) ^ k := Nat.pow_le_pow_left hcross _
    _ = t ^ k * (p - 1) ^ k := mul_pow ..
    _ ≤ (t * (t - 1) ^ k) * (p - 1) ^ k := Nat.mul_le_mul_right _ h
    _ ≤ (p * (t - 1) ^ k) * (p - 1) ^ k := by gcongr
    _ = _ := by ac_rfl

def forbidden : ℕ := 5001473436652898064596041305

abbrev admissible (p e : ℕ) : Prop :=
  (∑ j ∈ range (e+1), p ^ j).Coprime forbidden ∧ ¬ 4 ∣ ∑ j ∈ range (e+1), p ^ j

def entry (p : ℕ) : ℕ × ℕ :=
  if p < 3607 ∧ 1 < p ∧ Odd p ∧ p.Coprime forbidden then
    let a := ((List.range 13).find? fun e => e ≠ 0 ∧ admissible p e).getD 12
    (a, (p ^ 29500 / (p ^ a * (p - 1) ^ 29500)).log2 + 1)
  else (1, 0)

def rowOK (p : ℕ) : Bool :=
  if 1 < p ∧ Odd p ∧ p.Coprime forbidden then
    decide (p ^ 29500 ≤ 2 ^ (entry p).2 * p ^ (entry p).1 * (p - 1) ^ 29500) &&
      (List.range (entry p).1).all (fun e => e = 0 ∨ ¬ admissible p e)
  else true

lemma local_certificate (coverage : ∀ p < 3607, rowOK p = true)
    {p e : ℕ} (hp : p.Prime) (ho : Odd p) (hc : p.Coprime forbidden)
    (he : 0 < e) (ha : admissible p e) :
    p ^ 29500 ≤ 2 ^ (entry p).2 * p ^ e * (p-1) ^ 29500 := by
  by_cases hsmall : p < 3607
  · have hr := coverage p hsmall
    rw [rowOK, if_pos ⟨hp.one_lt, ho, hc⟩, Bool.and_eq_true, decide_eq_true_eq] at hr
    have hmin : (entry p).1 ≤ e := by
      by_contra! hlt
      have hv := List.all_eq_true.mp hr.2 e (List.mem_range.mpr hlt)
      exact ((of_decide_eq_true hv).resolve_left he.ne') ha
    exact hr.1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hmin)))
  · have ht := tail_bound (t := 3607) (k := 29500) (by decide) (p := p) (by omega) (by decide +kernel)
    have hw : (entry p).2 = 0 := by simp [entry, hsmall]
    rw [hw, pow_zero, one_mul]
    exact ht.trans (Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ e from he)))

lemma endgame_of_certificate (coverage : ∀ p < 3607, rowOK p = true)
    (budget : ∑ p ∈ range 3607, (entry p).2 = 24333) :
    OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1.H2 := by
  intro n ho hsize hc hs hc4
  have hn : n ≠ 0 := ho.pos.ne'
  have component (p : ℕ) (hm : p ∈ n.primeFactors) :
      p ^ 29500 ≤ 2 ^ (entry p).2 * p ^ n.factorization p * (p-1) ^ 29500 := by
    have hp := Nat.prime_of_mem_primeFactors hm
    have hd := Nat.dvd_of_mem_primeFactors hm
    have hdσ : sigma 1 (p ^ n.factorization p) ∣ sigma 1 n := by
      rw [isMultiplicative_sigma.multiplicative_factorization _ hn]
      exact dvd_prod_of_mem _ hm
    apply local_certificate coverage hp (ho.of_dvd_nat hd) (hc.coprime_dvd_left hd)
      (hp.factorization_pos_of_dvd hn hd)
    unfold admissible
    rw [← sigma_one_apply_prime_pow hp]
    exact ⟨hs.coprime_dvd_left hdσ, fun h => hc4 (h.trans hdσ)⟩
  have hsum : (∑ p ∈ n.primeFactors, (entry p).2) ≤ 24333 :=
    budget ▸ sum_le_sum_of_ne_zero fun p _ h => mem_range.2 (by_contra fun h' => h (by simp [entry, h']))
  have hbudget : 2^24333 * 10^1500 < (2 : ℕ)^29500 := by decide +kernel
  have hcand := combine hn (fun p => (entry p).2) component
  have hlt : (sigma 1 n)^29500 < (2*n)^29500 := by
    rw [mul_pow]
    apply lt_of_le_of_lt hcand
    apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero hn) _)
    have hw : (2 : ℕ) ^ (∑ p ∈ n.primeFactors, (entry p).2) ≤ 2^24333 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hsum
    exact (Nat.mul_le_mul hw hsize).trans_lt hbudget
  exact lt_of_not_ge (fun h => (not_le_of_gt hlt) (Nat.pow_le_pow_left h 29500))

lemma verified_rows : (List.range 3607).all rowOK = true := by decide +kernel

lemma verified_budget : ∑ p ∈ range 3607, (entry p).2 = 24333 := by decide +kernel

end OddPerfectEndgame

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1.H2 :=
  OddPerfectEndgame.endgame_of_certificate
    (fun q hq => List.all_eq_true.mp OddPerfectEndgame.verified_rows q (List.mem_range.mpr hq))
    OddPerfectEndgame.verified_budget
