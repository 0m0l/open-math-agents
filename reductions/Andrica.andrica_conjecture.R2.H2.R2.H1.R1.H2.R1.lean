import OMAReductions.R_Andrica_andrica_conjecture_R2_H2_R2_H1_R1
import Mathlib

/-! Sieve the two intervals of length m on either side of m(m+1).
The same threshold for the sifted count and the balanced semiprime count
gives a prime on each side with total separation at most 2m. -/

namespace OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H1_R1_H2_R1

open Finset
open scoped Classical

private def window (m a : ℕ) := Ioo a (a + m)

private def cutoff (m : ℕ) := m / (2 * Nat.log 2 m)

/-- Lower bound after sieving up to the cube root of each integer. -/
def H1 : Prop :=
  ∀ m : ℕ, 2^32 ≤ m → ∀ a : ℕ, a = m^2 ∨ a = m*(m+1) →
    cutoff m < ((window m a).filter fun n => n < n.minFac ^ 3).card

/-- Upper bound for balanced products of two primes, counted without multiplicity. -/
def H2 : Prop :=
  ∀ m : ℕ, 2^32 ≤ m → ∀ a : ℕ, a = m^2 ∨ a = m*(m+1) →
    ((window m a).filter fun n =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q ∧ n < p^3 ∧ n < q^3).card ≤ cutoff m

private lemma twoFactors {n : ℕ} (hn : 1 < n) (hs : n < n.minFac ^ 3)
    (hc : ¬ n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q ∧ n < p^3 ∧ n < q^3 := by
  let p := n.minFac
  let q := n / p
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have eq : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have pq : p ≤ q := Nat.minFac_le_div (by omega) hc
  have hq := hp.two_le.trans pq
  refine ⟨p, q, hp, ?_, eq.symm, hs, hs.trans_le (Nat.pow_le_pow_left pq 3)⟩
  by_contra h
  have dvd : q ∣ n := ⟨p, eq.symm.trans (Nat.mul_comm p q)⟩
  have small : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      ((Nat.minFac_dvd q).trans dvd)
  have sq : p^2 ≤ q := (Nat.pow_le_pow_left small 2).trans
    (Nat.minFac_sq_le_self (by omega) h)
  apply hs.not_ge
  calc
    p^3 = p * p^2 := by ring
    _ ≤ p * q := Nat.mul_le_mul_left p sq
    _ = n := eq

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H1_R1.H2 := by
  intro lower upper m hm
  have findPrime (a : ℕ) (ha : a = m^2 ∨ a = m*(m+1)) :
      ∃ p : ℕ, p.Prime ∧ m < p ∧ a < p ∧ p < a + m := by
    have ma : m ≤ a := by
      rcases ha with rfl | rfl <;> nlinarith
    by_contra bad
    apply (lower m hm a ha).not_ge
    refine le_trans (card_le_card ?_) (upper m hm a ha)
    intro n hn
    obtain ⟨hb, hs⟩ := mem_filter.mp hn
    have hn' : a < n ∧ n < a + m := mem_Ioo.mp hb
    exact mem_filter.mpr ⟨hb, twoFactors (by omega) hs
      (fun h => bad ⟨n, h, ma.trans_lt hn'.1, hn'⟩)⟩
  obtain ⟨p, hp, mp, lp, rp⟩ := findPrime (m^2) (Or.inl rfl)
  obtain ⟨q, hq, mq, lq, rq⟩ := findPrime (m*(m+1)) (Or.inr rfl)
  refine ⟨p, q, hp, mp, Or.inl ⟨hq, mq⟩, ?_, lq, ?_⟩ <;> linarith

end OMA.R_Andrica_andrica_conjecture_R2_H2_R2_H1_R1_H2_R1
