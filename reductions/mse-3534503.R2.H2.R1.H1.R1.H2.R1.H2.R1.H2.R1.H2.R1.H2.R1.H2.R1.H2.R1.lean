import OMAReductions.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mse-3534503.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step mse-3534503.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
# No stuck prime set: long lengths are free, a finite range, and the core

The step asks, for every bound `P > 7000` and every nonempty set `S` of odd primes up to `P`,
for a member `p` of `S` such that each geometric sum of prime length `3 ≤ r < P` in `p` has a
prime factor above `P` or outside `S`.

Lengths with `P ≤ 2r` need no search. A prime factor `q` of the sum has order `1` or `r`
modulo `q`. Order `r` gives `2r ∣ q - 1`, so `q > P`. Order `1` gives `q = r` and `p ≡ 1`
modulo `r`, which is impossible for an odd prime `p ≤ 2r`. Both hypotheses keep only `2r < P`.

* `H1`: the bounds `7000 < P ≤ 7500`, a finite check with lengths `2r < P`.
* `H2`: the bounds `P > 7500` with lengths `2r < P` (the remaining core).
-/

namespace OMA.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- The finite range: bounds from `7001` to `7500`, short lengths only. -/
def H1 : Prop :=
  ∀ P : ℕ, 7000 < P → P ≤ 7500 → ∀ S : Finset ℕ, S.Nonempty →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ P) →
    ∃ p ∈ S, ∀ r : ℕ, r.Prime → 2 < r → 2 * r < P →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ (P < q ∨ q ∉ S)

/-- The core: bounds above `7500`, short lengths only. -/
def H2 : Prop :=
  ∀ P : ℕ, 7500 < P → ∀ S : Finset ℕ, S.Nonempty →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ P) →
    ∃ p ∈ S, ∀ r : ℕ, r.Prime → 2 < r → 2 * r < P →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ (P < q ∨ q ∉ S)

/-- A length `r` with `P ≤ 2r` gives a prime factor above `P`. -/
theorem big_len {p r P : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpP : p ≤ P)
    (hr : r.Prime) (hr2 : 2 < r) (hrP : P ≤ 2 * r) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ P < q := by
  have hs1 : (∑ i ∈ Finset.range r, p^i) ≠ 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, zero_add, pow_one]
    omega
  have hq := Nat.minFac_prime hs1
  have hqd := Nat.minFac_dvd (∑ i ∈ Finset.range r, p^i)
  set q := (∑ i ∈ Finset.range r, p^i).minFac with hqdef
  refine ⟨q, hq, hqd, ?_⟩
  have := Fact.mk hq
  have hsum : (∑ i ∈ Finset.range r, (p : ZMod q)^i) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (∑ i ∈ Finset.range r, p^i) q).mpr hqd
    push_cast at this
    exact this
  have hpow : (p : ZMod q) ^ r = 1 := by
    have := geom_sum_mul (p : ZMod q) r
    rw [hsum, zero_mul] at this
    exact (sub_eq_zero.mp this.symm)
  have hord : orderOf (p : ZMod q) ∣ r := orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨t, ht⟩ := hr.odd_of_ne_two (by omega)
  obtain ⟨u, hu⟩ := hp.odd_of_ne_two (by omega)
  rcases (Nat.dvd_prime hr).mp hord with h1 | h1
  · exfalso
    rw [orderOf_eq_one_iff] at h1
    rw [h1] at hsum
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    have hqr : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp hsum
    have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
    have h1' : (p : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa using h1
    have hmod := (ZMod.natCast_eq_natCast_iff' p 1 q).mp h1'
    rw [hqr', Nat.mod_eq_of_lt (show 1 < r by omega)] at hmod
    have hdiv := Nat.div_add_mod p r
    rw [hmod] at hdiv
    rcases (show p / r = 0 ∨ p / r = 1 ∨ 2 ≤ p / r by generalize p / r = d; omega) with h | h | h
    · rw [h] at hdiv; omega
    · rw [h] at hdiv; omega
    · have := Nat.mul_le_mul_left r h
      omega
  · have hne : (p : ZMod q) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hpow
      exact zero_ne_one hpow
    have hdq := ZMod.orderOf_dvd_card_sub_one hne
    rw [h1] at hdq
    obtain ⟨k, hk⟩ := hdq
    have hq2 := hq.two_le
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with h | h | h
    · rw [h] at hk; omega
    · rw [h] at hk
      have h2q : 2 ∣ q := ⟨t + 1, by omega⟩
      rcases hq.eq_one_or_self_of_dvd 2 h2q with h' | h' <;> omega
    · have := Nat.mul_le_mul_left r h
      omega

theorem main : H1 → H2 →
    OMA.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 P hP S hS hSp
  have key : ∀ p : ℕ, (∀ r : ℕ, r.Prime → 2 < r → 2 * r < P →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ (P < q ∨ q ∉ S)) →
      p.Prime → 2 < p → p ≤ P → ∀ r : ℕ, r.Prime → 2 < r → r < P →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ (P < q ∨ q ∉ S) := by
    intro p hshort hp hp2 hpP r hr hr2 _
    by_cases hlen : 2 * r < P
    · exact hshort r hr hr2 hlen
    · obtain ⟨q, hq, hqd, hqP⟩ := big_len hp hp2 hpP hr hr2 (by omega)
      exact ⟨q, hq, hqd, Or.inl hqP⟩
  have hfin : ∃ p ∈ S, ∀ r : ℕ, r.Prime → 2 < r → 2 * r < P →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ (P < q ∨ q ∉ S) := by
    by_cases hPX : P ≤ 7500
    · exact h1 P hP hPX S hS hSp
    · exact h2 P (by omega) S hS hSp
  obtain ⟨p, hpS, hshort⟩ := hfin
  obtain ⟨hp, hp2, hpP⟩ := hSp p hpS
  exact ⟨p, hpS, key p hshort hp hp2 hpP⟩

end OMA.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
