import OMAReductions.R_oeis_a235712_R1
import Mathlib

-- Reduction oeis-a235712.R1.H1.R2 of step oeis-a235712.R1.H1
-- Credit: @MacChan1203

/-!
Sun, Conjecture 2.4, second assertion, restricted to q = 1 mod 5.
If 2 is a nonsquare, any distinct odd prime pair summing to q-1
supplies a witness. Coprimality rules out the simultaneous zero.
For the remaining moduli split off 3 from 2^p+1. The cofactor must
have opposite quadratic character to 3. Zero is excluded in H2.
-/

namespace OMA.R_oeis_a235712_R1_H1_R2

private lemma cancel_sq {K : Type} [Field K] {a b : K}
    (hb : b ≠ 0) (hs : IsSquare b) (hab : IsSquare (a * b)) : IsSquare a := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := hab
  refine ⟨y / x, mul_right_cancel₀ hb ?_⟩
  rw [hy, div_mul_div_comm, ← hx, div_mul_cancel₀ _ hb]

private lemma small_ne {q : ℕ} (h : 7 ≤ q) (n : ℕ) (hn : 0 < n) (hlt : n < 7) :
    (n : ZMod q) ≠ 0 := by
  intro hz
  have := Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n q).mp hz)
  omega

private lemma pair {q p r : ℕ} (hq : q.Prime) (h : 7 ≤ q)
    (hn : ¬ IsSquare (2 : ZMod q)) (hp : p.Prime) (hr : r.Prime)
    (ho : Odd p) (hne : p ≠ r) (he : p + r = q - 1) :
    ¬ IsSquare ((2 : ZMod q) ^ p + 1) ∨ ¬ IsSquare ((2 : ZMod q) ^ r + 1) := by
  letI : Fact q.Prime := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := by simpa only [Nat.cast_ofNat] using small_ne h 2 (by decide) (by decide)
  have h3 : (3 : ZMod q) ≠ 0 := by simpa only [Nat.cast_ofNat] using small_ne h 3 (by decide) (by decide)
  have hu : (2 : ZMod q) ^ p * 2 ^ r = 1 := by
    rw [← pow_add, he, ZMod.pow_card_sub_one_eq_one h2]
  have hz : (2 : ZMod q) ^ r + 1 ≠ 0 := by
    intro hz
    have er : (2 : ZMod q) ^ r = -1 := eq_neg_of_add_eq_zero_left hz
    rw [er, mul_neg_one] at hu
    have ep : (2 : ZMod q) ^ p = -1 := by linear_combination -hu
    have hd (n : ℕ) (e : (2 : ZMod q) ^ n = -1) :
        orderOf ((2 : ZMod q) ^ 2) ∣ n := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← pow_mul, Nat.mul_comm, pow_mul, e]
      ring
    have hc : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hne
    have hd1 := Nat.dvd_gcd (hd p ep) (hd r er)
    rw [hc.gcd_eq_one] at hd1
    have ht := pow_orderOf_eq_one ((2 : ZMod q) ^ 2)
    rw [Nat.eq_one_of_dvd_one hd1, pow_one] at ht
    apply h3
    linear_combination ht
  by_cases hs : IsSquare ((2 : ZMod q) ^ r + 1)
  · left
    intro ht
    have heq : (2 : ZMod q) ^ p * (2 ^ r + 1) = 2 ^ p + 1 := by
      rw [mul_add, hu, mul_one, add_comm]
    rw [← heq] at ht
    have hpow := cancel_sq hz hs ht
    obtain ⟨k, hk⟩ := ho
    rw [hk, pow_succ, Nat.mul_comm 2 k, pow_mul, mul_comm] at hpow
    exact hn (cancel_sq (pow_ne_zero 2 (pow_ne_zero k h2))
      ⟨2 ^ k, pow_two _⟩ hpow)
  · exact Or.inr hs

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 7 ≤ q → q % 5 = 1 →
    (IsSquare (2 : ZMod q) ∨ ¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ Odd p ∧
      p ≠ r ∧ p + r = q - 1) →
    IsSquare (3 : ZMod q) →
    ∃ p m : ℕ, p.Prime ∧ p < q ∧ 2 ^ p + 1 = 3 * m ∧ ¬ IsSquare (m : ZMod q)

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 7 ≤ q → q % 5 = 1 →
    (IsSquare (2 : ZMod q) ∨ ¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ Odd p ∧
      p ≠ r ∧ p + r = q - 1) →
    ¬ IsSquare (3 : ZMod q) →
    ∃ p m : ℕ, p.Prime ∧ p < q ∧ 2 ^ p + 1 = 3 * m ∧
      (m : ZMod q) ≠ 0 ∧ IsSquare (m : ZMod q)

theorem main : H1 → H2 → OMA.R_oeis_a235712_R1.H1 := by
  intro h1 h2 q hq h hmod
  letI : Fact q.Prime := ⟨hq⟩
  by_cases remq : IsSquare (2 : ZMod q) ∨ ¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      Odd p ∧ p ≠ r ∧ p + r = q - 1
  · by_cases hs : IsSquare (3 : ZMod q)
    · obtain ⟨p, m, hp, hl, he, hn⟩ := h1 q hq h hmod remq hs
      refine ⟨p, hp, hl, ?_⟩
      rw [he, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
      have hz : (3 : ZMod q) ≠ 0 := by simpa only [Nat.cast_ofNat] using small_ne h 3 (by decide) (by decide)
      exact fun ht => hn (cancel_sq hz hs ht)
    · obtain ⟨p, m, hp, hl, he, hz, hm⟩ := h2 q hq h hmod remq hs
      refine ⟨p, hp, hl, ?_⟩
      rw [he, Nat.cast_mul, Nat.cast_ofNat]
      exact fun ht => hs (cancel_sq hz hm ht)
  · rw [not_or, not_not] at remq
    obtain ⟨hn, p, r, hp, hr, ho, hne, he⟩ := remq
    rcases pair hq h hn hp hr ho hne he with ha | hb
    · exact ⟨p, hp, by omega, by push_cast; exact ha⟩
    · exact ⟨r, hr, by omega, by push_cast; exact hb⟩

end OMA.R_oeis_a235712_R1_H1_R2
