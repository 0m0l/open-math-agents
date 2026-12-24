import OMAReductions.R_OeisA234246_conjecture_6_R1
import Mathlib

-- Credit: @pRizz

/-!
# The even pronic-totient problem via cototients and a prime part

When one part is prime, the two-totient equation becomes a condition on
the cototient of the other part. An odd semiprime gives a particularly
simple sufficient test using two Goldbach summands of the residual.
-/

namespace OMA.R_OeisA234246_conjecture_6_R1_H1_R1

open Nat

/-- The equation for an ordered pair with a prime first part is equivalent
to a prime-shift condition on the second part. -/
theorem prime_part_iff (n : ℕ) (hn : Even n) :
    (∃ u v m : ℕ, Odd u ∧ Odd v ∧ u.Prime ∧
      n = u + v ∧ u.totient + v.totient = m * (m + 1)) ↔
    (∃ v m : ℕ, Odd v ∧ v < n ∧ (n - v).Prime ∧
      (v - v.totient) + 1 + m * (m + 1) = n) := by
  constructor
  · rintro ⟨u, v, m, _, hv, hu, he, hm⟩
    have ht := Nat.totient_le v
    have hu2 := hu.two_le
    rw [Nat.totient_prime hu] at hm
    refine ⟨v, m, hv, by omega, ?_, by omega⟩
    rwa [show n - v = u by omega]
  · rintro ⟨v, m, hv, hvn, hu, hm⟩
    have htn := Nat.totient_le v
    have hu2 := hu.two_le
    have ho : Odd (n - v) := by
      obtain ⟨a, ha⟩ := hn
      obtain ⟨b, hb⟩ := hv
      exact ⟨a - (b + 1), by omega⟩
    refine ⟨n - v, v, m, ho, hv, hu, by omega, ?_⟩
    rw [Nat.totient_prime hu]
    omega

/-- Two prime parts can only give the pronic value n-2. -/
theorem two_prime_parts {u v m : ℕ} (hu : u.Prime) (hv : v.Prime)
    (h : u.totient + v.totient = m * (m + 1)) :
    u + v = m * (m + 1) + 2 := by
  rw [Nat.totient_prime hu, Nat.totient_prime hv] at h
  have := hu.two_le
  have := hv.two_le
  omega

/-- For the pronic immediately below n, a Goldbach pair of the residual
automatically has product at most n. If the complementary part is prime,
it gives the desired representation. -/
theorem semiprime_witness {n m p q : ℕ}
    (hlow : m * (m + 1) ≤ n) (hhigh : n < (m + 1) * (m + 2))
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hsum : p + q = n - m * (m + 1))
    (hr : (n - p * q).Prime) :
    ∃ u v : ℕ, Odd u ∧ Odd v ∧ u.Prime ∧
      n = u + v ∧ u.totient + v.totient = m * (m + 1) := by
  have hsum' : n = m * (m + 1) + (p + q) := by omega
  have hsizeSum : p + q ≤ 2 * m + 1 := by
    nlinarith only [hhigh, hsum']
  have hmulgap : p * q ≤ m * (m + 1) := by
    have hsq := Nat.pow_le_pow_left hsizeSum 2
    zify at hsq ⊢
    have hclose : 4 * ((p : ℤ) * q) ≤ 4 * ((m : ℤ) * (m + 1)) + 1 := by
      nlinarith [sq_nonneg ((p : ℤ) - q)]
    omega
  have hpqle : p * q ≤ n := hmulgap.trans hlow
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hpodd := hp.eq_two_or_odd'.resolve_left hp2
  have hqodd := hq.eq_two_or_odd'.resolve_left hq2
  have hrge : p + q ≤ n - p * q := by omega
  have hr2 : n - p * q ≠ 2 := by
    have := hp.two_le
    have := hq.two_le
    omega
  refine ⟨n - p * q, p * q, hr.eq_two_or_odd'.resolve_left hr2, hpodd.mul hqodd, hr,
    (Nat.sub_add_cancel hpqle).symm, ?_⟩
  rw [Nat.totient_prime hr, Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have hp1 : 1 ≤ p := hp.two_le.trans' (by decide)
  have hq1 : 1 ≤ q := hq.two_le.trans' (by decide)
  have hr1 : 1 ≤ n - p * q := hr.two_le.trans' (by decide)
  zify [hp1, hq1, hr1, hpqle, hlow] at hsum ⊢
  linarith

/-- The finitely many extra cases where no prime part was found. -/
def H1 : Prop :=
  ∀ n : ℕ, n ∈ ([18, 66, 88, 120, 122, 140, 200, 204, 206, 264, 272, 294, 302,
      326, 394, 660, 666, 680, 866, 1062, 1322, 1622, 1748, 2222] : List ℕ) →
    ∃ u v m : ℕ, Odd u ∧ Odd v ∧ n = u + v ∧ u.totient + v.totient = m * (m + 1)

/-- Outside the exceptions, find a prime shift in a cototient fiber. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 < n → Even n →
    n ∉ (([10, 12, 24, 26, 34, 50, 60, 68, 128, 142, 186, 312] : List ℕ) ++
      [18, 66, 88, 120, 122, 140, 200, 204, 206, 264, 272, 294, 302,
      326, 394, 660, 666, 680, 866, 1062, 1322, 1622, 1748, 2222]) →
    ∃ v m : ℕ, Odd v ∧ v < n ∧ (n - v).Prime ∧
      (v - v.totient) + 1 + m * (m + 1) = n

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_6_R1.H1 := by
  intro initial cototients n hn he hex
  by_cases hsmall : n ∈ ([18, 66, 88, 120, 122, 140, 200, 204, 206, 264, 272, 294, 302,
      326, 394, 660, 666, 680, 866, 1062, 1322, 1622, 1748, 2222] : List ℕ)
  · exact initial n hsmall
  · have hne : n ∉ (([10, 12, 24, 26, 34, 50, 60, 68, 128, 142, 186, 312] : List ℕ) ++
        [18, 66, 88, 120, 122, 140, 200, 204, 206, 264, 272, 294, 302,
      326, 394, 660, 666, 680, 866, 1062, 1322, 1622, 1748, 2222]) := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact hex h
      · exact hsmall h
    obtain ⟨u, v, m, hu, hv, _, hs, hφ⟩ :=
      (prime_part_iff n he).mpr (cototients n hn he hne)
    exact ⟨u, v, m, hu, hv, hs, hφ⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
/-- Explicit witnesses for the non-prime cases. -/
theorem finite_exceptions : H1 := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨9, 9, 3, by decide, by decide, by decide, by decide⟩
  · exact ⟨9, 57, 6, by decide, by decide, by decide, by decide⟩
  · exact ⟨25, 63, 7, by decide, by decide, by decide, by decide⟩
  · exact ⟨15, 105, 7, by decide, by decide, by decide, by decide⟩
  · exact ⟨27, 95, 9, by decide, by decide, by decide, by decide⟩
  · exact ⟨35, 105, 8, by decide, by decide, by decide, by decide⟩
  · exact ⟨39, 161, 12, by decide, by decide, by decide, by decide⟩
  · exact ⟨21, 183, 11, by decide, by decide, by decide, by decide⟩
  · exact ⟨21, 185, 12, by decide, by decide, by decide, by decide⟩
  · exact ⟨49, 215, 14, by decide, by decide, by decide, by decide⟩
  · exact ⟨77, 195, 12, by decide, by decide, by decide, by decide⟩
  · exact ⟨21, 273, 12, by decide, by decide, by decide, by decide⟩
  · exact ⟨93, 209, 15, by decide, by decide, by decide, by decide⟩
  · exact ⟨25, 301, 16, by decide, by decide, by decide, by decide⟩
  · exact ⟨91, 303, 16, by decide, by decide, by decide, by decide⟩
  · exact ⟨33, 627, 19, by decide, by decide, by decide, by decide⟩
  · exact ⟨45, 621, 20, by decide, by decide, by decide, by decide⟩
  · exact ⟨99, 581, 23, by decide, by decide, by decide, by decide⟩
  · exact ⟨63, 803, 27, by decide, by decide, by decide, by decide⟩
  · exact ⟨81, 981, 26, by decide, by decide, by decide, by decide⟩
  · exact ⟨247, 1075, 32, by decide, by decide, by decide, by decide⟩
  · exact ⟨207, 1415, 35, by decide, by decide, by decide, by decide⟩
  · exact ⟨133, 1615, 35, by decide, by decide, by decide, by decide⟩
  · exact ⟨35, 2187, 38, by decide, by decide, by decide, by decide⟩

end OMA.R_OeisA234246_conjecture_6_R1_H1_R1
