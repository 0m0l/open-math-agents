import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3_H2_R1_H3_R1
import Mathlib

/-! Strip powers of 3 before counting the relevant prime divisors. -/

namespace UnitaryFermat

open Finset

private theorem strip_one {q a : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    (h : q ∣ 2 ^ (a * 3) + 1) : q ∣ 2 ^ a + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  let z : ZMod q := (2 : ZMod q) ^ a
  have hz : z ^ 3 + 1 = 0 := by
    have hc := (ZMod.natCast_eq_zero_iff (2 ^ (a * 3) + 1) q).mpr h
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_mul, z] using hc
  have hcube : (-z) ^ 3 = 1 := by linear_combination -hz
  have hnez : -z ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 3 ≠ 0)] at hcube
    exact zero_ne_one hcube
  have horder3 := orderOf_dvd_of_pow_eq_one hcube
  have horderq := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnez)
  have hc : Nat.Coprime 3 (q - 1) := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    rw [Nat.dvd_iff_mod_eq_zero]
    have := hq.two_le
    omega)
  have heq : -z = 1 := by
    have h1 := Nat.dvd_gcd horder3 horderq
    rw [hc.gcd_eq_one] at h1
    simpa only [pow_one] using (orderOf_dvd_iff_pow_eq_one.mp h1)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have hsum : z + 1 = 0 := by linear_combination -heq
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, z] using hsum

private theorem strip_ternary_power {q a k : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    (h : q ∣ 2 ^ (3 ^ k * a) + 1) : q ∣ 2 ^ a + 1 := by
  induction k with
  | zero => simpa only [pow_zero, one_mul] using h
  | succ k ih =>
    rw [pow_succ, Nat.mul_right_comm] at h
    exact ih (strip_one hq hq3 h)

private theorem counted_prime_subset (n a s u : ℕ) (ha : a = 3 ^ s * u) :
    (Nat.gcd (2 ^ a + 1) (n / (2 ^ a + 1))).primeFactors.filter
      (fun q => q % 3 = 2 ∧ ¬ q ∣ a ∧ ¬ q ^ 2 ∣ 2 ^ (q - 1) - 1) ⊆
      (2 ^ u + 1).primeFactors.filter (fun q => q % 3 = 2) := by
  intro q hq
  obtain ⟨hqm, hq3, _, _⟩ := mem_filter.mp hq
  obtain ⟨hqp, hqg, _⟩ := Nat.mem_primeFactors.mp hqm
  have hb := hqg.trans (Nat.gcd_dvd_left _ _)
  rw [ha] at hb
  have hqstrip := strip_ternary_power hqp hq3 hb
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqstrip, by positivity⟩, hq3⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem cofactor_prime : Nat.Prime 6700417 := by norm_num

private theorem small_smooth_count (n a r s : ℕ) (ha : a = 3 ^ s * 2 ^ r)
    (hr3 : 3 ≤ r) (hr5 : r ≤ 5) :
    (((Nat.gcd (2 ^ a + 1) (n / (2 ^ a + 1))).primeFactors.filter
      (fun q => q % 3 = 2 ∧ ¬ q ∣ a ∧ ¬ q ^ 2 ∣ 2 ^ (q - 1) - 1)).card) ≤ 1 := by
  refine (card_le_card (counted_prime_subset n a s (2 ^ r) ha)).trans ?_
  interval_cases r
  · refine (card_le_card (t := {257}) ?_).trans (by simp)
    intro q hq
    obtain ⟨hqm, _⟩ := mem_filter.mp hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hqm
    change q ∣ 257 at hqd
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp hqd)
  · refine (card_le_card (t := {65537}) ?_).trans (by simp)
    intro q hq
    obtain ⟨hqm, _⟩ := mem_filter.mp hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hqm
    change q ∣ 65537 at hqd
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp hqd)
  · refine (card_le_card (t := {641}) ?_).trans (by simp)
    intro q hq
    obtain ⟨hqm, hq3⟩ := mem_filter.mp hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hqm
    change q ∣ 641 * 6700417 at hqd
    rcases hqp.dvd_mul.mp hqd with hqL | hqR
    · exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp hqL)
    · rw [(Nat.prime_dvd_prime_iff_eq hqp cofactor_prime).mp hqR] at hq3
      norm_num at hq3

end UnitaryFermat

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3_H2_R1_H3_R1_H1_R1

open UnitaryFermat

/-- Smooth exponents with dyadic valuation at least six. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∃ z ∈ S, z < S.card + 3) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 0 → (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (∃ r s : ℕ, 6 ≤ r ∧ padicValNat 2 n = 3 ^ s * 2 ^ r) →
    let a := padicValNat 2 n
    let B := 2^a+1
    ((Nat.gcd B (n/B)).primeFactors.filter
      (fun q => q%3 = 2 ∧ ¬q ∣ a ∧ ¬q^2 ∣ 2^(q-1)-1)).card ≤ K

/-- Exponents having a prime factor other than two and three. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∃ z ∈ S, z < S.card + 3) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 0 → (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (¬ ∃ r s : ℕ, padicValNat 2 n = 3 ^ s * 2 ^ r) →
    let a := padicValNat 2 n
    let B := 2^a+1
    ((Nat.gcd B (n/B)).primeFactors.filter
      (fun q => q%3 = 2 ∧ ¬q ∣ a ∧ ¬q^2 ∣ 2^(q-1)-1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3_H2_R1_H3_R1.H1 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩
  refine ⟨max 1 (max K1 K2), ?_⟩
  intro n hn S hS hS2 hsmall h3 ha2 ha125 hsimple heven hex hcard htransfer ha8 h16 h32
  let a := padicValNat 2 n
  by_cases hshape : ∃ r s : ℕ, a = 3 ^ s * 2 ^ r
  · obtain ⟨r, s, hshape⟩ := hshape
    by_cases hr6 : 6 ≤ r
    · exact (h1 n hn S hS hS2 hsmall h3 ha2 ha125 hsimple heven hex hcard htransfer
        ha8 h16 h32 ⟨r, s, hr6, hshape⟩).trans
        ((le_max_left K1 K2).trans (le_max_right 1 _))
    · have hr3 : 3 ≤ r := by
        by_contra! hr
        have ha8' : a % 8 = 0 := ha8
        rw [hshape] at ha8'
        obtain ⟨k, hk⟩ := (show Odd (3 ^ s : ℕ) from (by decide : Odd (3 : ℕ)).pow)
        interval_cases r <;> simp only [pow_zero, pow_one, Nat.reducePow] at ha8' <;> omega
      exact (small_smooth_count n a r s hshape hr3 (by omega)).trans (le_max_left 1 _)
  · exact (h2 n hn S hS hS2 hsmall h3 ha2 ha125 hsimple heven hex hcard htransfer
      ha8 h16 h32 hshape).trans ((le_max_right K1 K2).trans (le_max_right 1 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3_H2_R1_H3_R1_H1_R1
