import OMAReductions.R_OeisA245211_conjecture_R2_H4_R4
import Mathlib

/-! At an odd square fixed point, the 2-adic valuation of the weighted divisor
product equals that of one plus the divisor count. The accepted product identity
in the parent reduction lets us impose a stronger restriction on each of the two
possible sizes of the set of exponents that are 2 mod 4. -/

namespace OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1

open OMA.R_OeisA245211_conjecture_R2_H4_R4
open scoped BigOperators

private theorem pair_mod_four {p : ℕ} (hp : Odd p) (m : ℕ) :
    p ^ (2 * m + 1) * (2 * m + 2) + p ^ (2 * m + 2) * (2 * m + 3) ≡
      1 [MOD 4] := by
  have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by
    have := Nat.odd_iff.mp hp
    omega
  have hsq : p ^ 2 ≡ 1 [MOD 4] := by
    rw [Nat.ModEq, pow_two, Nat.mul_mod p p 4]
    rcases hpmod with h | h <;> norm_num [h]
  have heven : p ^ (2 * m) ≡ 1 [MOD 4] := by
    rw [pow_mul]
    simpa using hsq.pow m
  have hnext : p ^ (2 * m + 1) ≡ p [MOD 4] := by
    rw [pow_succ]
    simpa using heven.mul (Nat.ModEq.refl p)
  have hnext' : p ^ (2 * m + 2) ≡ 1 [MOD 4] := by
    rw [pow_add]
    simpa using heven.mul hsq
  refine ((hnext.mul (Nat.ModEq.refl _)).add
    (hnext'.mul (Nat.ModEq.refl _))).trans ?_
  obtain ⟨k, hk⟩ := hp
  rw [hk, show (2 * k + 1) * (2 * m + 2) + 1 * (2 * m + 3) =
    4 * (k * (m + 1) + m + 1) + 1 by ring]
  rw [Nat.ModEq]
  omega

private theorem weighted_even_mod_four {p : ℕ} (hp : Odd p) (m : ℕ) :
    (∑ j ∈ Finset.range (2 * m + 1), p ^ j * (j + 1)) ≡ m + 1 [MOD 4] := by
  induction m with
  | zero => norm_num [Nat.ModEq, Finset.sum_range_succ]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = ((2 * m + 1) + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    exact ih.add (pair_mod_four hp m)

private theorem odd_fixed_point {n : ℕ} (hn : 0 < n) (hfix : OeisA245211.a n = n) :
    Odd n := by
  rcases Nat.even_or_odd n with he | ho
  · have hd := even_iff_two_dvd.mp he
    have hCases : n = 2 ∨ 4 ≤ n := by
      obtain ⟨k, hk⟩ := hd
      omega
    rcases hCases with rfl | h4
    · rw [a_two] at hfix
      omega
    · exact ((evenpp_a_gt_of_even n hn hd h4).ne' hfix).elim
  · exact ho

/-- When a single exponent is 2 mod 4, that exponent is 6 mod 8. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → Odd n → ¬ Squarefree n →
  (∀ p ∈ n.primeFactors, 2 ∣ n.factorization p) →
  ∀ q : ℕ, n.primeFactors.filter (fun p => n.factorization p % 4 = 2) = {q} →
    n.factorization q % 8 = 6 → OeisA245211.a n ≠ n

/-- For three or more exponents that are 2 mod 4, their count gives a power of
two that divides one plus the divisor count. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ¬ Squarefree n →
  (∀ p ∈ n.primeFactors, 2 ∣ n.factorization p) →
  let r := (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card
  Odd r → 3 ≤ r → 2 ^ r ∣ n.divisors.card + 1 → OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H4_R4.H2 := by
  classical
  intro hOne hMany n hn hNonSquarefree hAll hCount hfix
  let s := n.primeFactors.filter (fun p => n.factorization p % 4 = 2)
  let w : ℕ → ℕ := fun p => ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j * (j + 1)
  have hodd := odd_fixed_point hn hfix
  have hOddPrime (p : ℕ) (hp : p ∈ n.primeFactors) : Odd p :=
    hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hpos (p : ℕ) : 0 < w p := W_pos p (n.factorization p)
  have hprod : (∏ p ∈ n.primeFactors, w p) = n * (n.divisors.card + 1) := master_prod n hn hfix
  have hval : padicValNat 2 (n.divisors.card + 1) =
      ∑ p ∈ n.primeFactors, padicValNat 2 (w p) := by
    rw [← v2_prod_finset _ w (fun p _ => (hpos p).ne'), hprod,
      padicValNat.mul hn.ne' (Nat.succ_ne_zero _),
      padicValNat.eq_zero_of_not_dvd hodd.not_two_dvd_nat, zero_add]
  have hCard : Odd s.card := hCount
  by_cases hone : s.card = 1
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hone
    have hqs : q ∈ s := by simp [hq]
    have hqFacts : q ∈ n.primeFactors ∧ n.factorization q % 4 = 2 := Finset.mem_filter.mp hqs
    refine hOne n hn hodd hNonSquarefree hAll q hq ?_ hfix
    by_contra hq6
    have hq4 := hqFacts.2
    have hq2 : n.factorization q % 8 = 2 := by omega
    obtain ⟨m, hm⟩ := hAll q hqFacts.1
    have hmod : w q % 4 = 2 := by
      have h := weighted_even_mod_four (hOddPrime q hqFacts.1) m
      rw [Nat.ModEq] at h
      have hw : w q = ∑ j ∈ Finset.range (2 * m + 1), q ^ j * (j + 1) := by
        change (∑ j ∈ Finset.range (n.factorization q + 1), q ^ j * (j + 1)) = _
        rw [hm]
      rw [← hw] at h
      omega
    have hqval : padicValNat 2 (w q) = 1 := by
      have hv := val_add_one_eq_one_of_mod4_one (w q - 1) (by omega : (w q - 1) % 4 = 1)
      have hpositive := hpos q
      rw [show w q - 1 + 1 = w q by omega] at hv
      exact hv
    have hsum : (∑ p ∈ n.primeFactors, padicValNat 2 (w p)) = 1 := by
      refine (Finset.sum_eq_single q ?_ ?_).trans hqval
      · intro p hp hpq
        have hnot : p ∉ s := by simpa [hq] using hpq
        have hNotTwo : n.factorization p % 4 ≠ 2 := fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
        have he : n.factorization p % 4 = 0 := by
          obtain ⟨k, hk⟩ := hAll p hp
          omega
        refine (v2_eq_zero_iff_odd (hpos p)).mpr ?_
        exact Nat.odd_iff.mp ((W_odd_iff p (n.factorization p) (hOddPrime p hp)).mpr (Or.inl he))
      · exact fun hnq => (hnq hqFacts.1).elim
    have htau : n.divisors.card % 4 = 3 := by
      have h := prod_succ_zmod4 n.primeFactors n.factorization hAll
      rw [← Nat.card_divisors hn.ne'] at h
      change (n.divisors.card : ZMod 4) = 3 ^ s.card at h
      rw [hone, pow_one] at h
      exact (ZMod.natCast_eq_natCast_iff' n.divisors.card 3 4).mp h
    have h4 : 4 ∣ n.divisors.card + 1 := by omega
    have hge : 2 ≤ padicValNat 2 (n.divisors.card + 1) :=
      (padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) (Nat.succ_ne_zero _)).mp h4
    omega
  · have hthree : 3 ≤ s.card := by
      have := Nat.odd_iff.mp hCard
      omega
    have hsum : s.card ≤ ∑ p ∈ n.primeFactors, padicValNat 2 (w p) := by
      calc
        s.card = ∑ p ∈ s, (1 : ℕ) := by simp
        _ ≤ ∑ p ∈ s, padicValNat 2 (w p) := by
          apply Finset.sum_le_sum
          intro p hp
          have hmem : p ∈ n.primeFactors ∧ n.factorization p % 4 = 2 := Finset.mem_filter.mp hp
          have hEven : ¬ Odd (w p) := by
            intro h
            have hResidue := hmem.2
            rcases (W_odd_iff p (n.factorization p) (hOddPrime p hmem.1)).mp h with h | h <;> omega
          have hne : padicValNat 2 (w p) ≠ 0 :=
            fun h => hEven (Nat.odd_iff.mpr ((v2_eq_zero_iff_odd (hpos p)).mp h))
          omega
        _ ≤ ∑ p ∈ n.primeFactors, padicValNat 2 (w p) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    have hdvd : 2 ^ s.card ∣ n.divisors.card + 1 := by
      apply (padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) (Nat.succ_ne_zero _)).mpr
      rw [hval]
      exact hsum
    exact hMany n hn hodd hNonSquarefree hAll hCard hthree hdvd hfix

end OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1
