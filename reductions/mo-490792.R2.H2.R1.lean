import OMAReductions.R_mo_490792_R2
import Mathlib

/-!
# A divisor inherited from an earlier Leyland value

For MO 490792, formalized by @jarrettbranch. The residue split is due to
@GoodBadBitcoin (PR 98019), the sieve is @dve22626-wq's (PR 152928).
Desk note 2333511 by @woud420 exhibits the survivor 161.
The odd exponent argument adapts @YouXiangyu's sibling reduction
mo-490792.R1.H1.R1 (PR 172799, @ZhezhengJiuhan).

If m and n agree modulo F(m) and its totient then the earlier value divides
the later one, by Euler's theorem. The first step isolates this obstruction.
It catches arbitrarily large non-power indices passing every fixed finite
prime sieve. The remaining steps separate indices which are not proper powers
from powers with exponent coprime to the base. Both remain open.
-/

namespace OMA.R_mo_490792_R2_H2_R1


/-- A congruence with an earlier value supplies a proper divisor. -/
def H1 : Prop := ∀ n : ℕ, (∃ m : ℕ, m % 42 = 35 ∧ m ^ 6 + 6 ^ m < n ∧
      n ≡ m [MOD m ^ 6 + 6 ^ m] ∧ n ≡ m [MOD (m ^ 6 + 6 ^ m).totient]) → ¬ (n ^ 6 + 6 ^ n).Prime

/-- Non-power indices with no such congruence. -/
def H2 : Prop := ∀ n : ℕ, n % 42 = 35 → (∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 20000 →
      ((n % p) ^ 6 + 6 ^ (n % (p - 1))) % p ≠ 0) → ¬ (∃ m : ℕ, m % 42 = 35 ∧ m ^ 6 + 6 ^ m < n ∧
      n ≡ m [MOD m ^ 6 + 6 ^ m] ∧ n ≡ m [MOD (m ^ 6 + 6 ^ m).totient]) →
    (∀ a k : ℕ, 2 ≤ k → n ≠ a ^ k) → ¬ (n ^ 6 + 6 ^ n).Prime

/-- Proper powers whose exponent is coprime to the base. -/
def H3 : Prop := ∀ b k : ℕ, 1 < b → 2 ≤ k → k.Coprime b →
    b ^ k % 42 = 35 → (∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 20000 →
      (((b ^ k) % p) ^ 6 + 6 ^ ((b ^ k) % (p - 1))) % p ≠ 0) → ¬ (∃ m : ℕ, m % 42 = 35 ∧ m ^ 6 + 6 ^ m < (b ^ k) ∧
      (b ^ k) ≡ m [MOD m ^ 6 + 6 ^ m] ∧ (b ^ k) ≡ m [MOD (m ^ 6 + 6 ^ m).totient]) →
    ¬ ((b ^ k) ^ 6 + 6 ^ (b ^ k)).Prime

lemma common_power {b k : ℕ} (hb : 1 < b) (hk : 2 ≤ k)
    (hn : b ^ k % 42 = 35) (h : ¬ k.Coprime b) : ¬ ((b ^ k) ^ 6 + 6 ^ (b ^ k)).Prime := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show k.gcd b ≠ 1 from h)
  have hpb := (Nat.dvd_gcd_iff.mp hd).2
  have hpn : p ∣ b ^ k := dvd_pow hpb (by omega)
  have ho := hp.odd_of_ne_two (by rintro rfl; omega)
  obtain ⟨u,hu⟩ := (Nat.dvd_gcd_iff.mp hd).1
  have hup : 0 < u := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hu; omega)
  obtain ⟨v,hv⟩ := hpn
  have hvp : 0 < v := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hv; omega)
  have ha : 1 < (b ^ u) ^ 6 :=
    Nat.one_lt_pow (by decide) (Nat.one_lt_pow hup.ne' hb)
  have hc : 1 < 6 ^ v := Nat.one_lt_pow hvp.ne' (by decide)
  have hA : (b ^ u) ^ 6 < ((b ^ u) ^ 6) ^ p := by
    simpa only [pow_one] using Nat.pow_lt_pow_right ha hp.one_lt
  have hC : 6 ^ v < (6 ^ v) ^ p := by
    simpa only [pow_one] using Nat.pow_lt_pow_right hc hp.one_lt
  have e : (b ^ k) ^ 6 + 6 ^ (b ^ k) = ((b ^ u) ^ 6) ^ p + (6 ^ v) ^ p := by
    congr 1
    · rw [hu, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    · rw [hv, Nat.mul_comm p v, pow_mul]
  rw [e]
  exact Nat.not_prime_of_dvd_of_lt (ho.nat_add_dvd_pow_add_pow ((b ^ u) ^ 6) (6 ^ v)) (by omega) (by omega)

theorem main : H1 → H2 → H3 → OMA.R_mo_490792_R2.H2 := by
  intro lift ordinary powers n hn sieve
  by_cases e : (∃ m : ℕ, m % 42 = 35 ∧ m ^ 6 + 6 ^ m < n ∧
      n ≡ m [MOD m ^ 6 + 6 ^ m] ∧ n ≡ m [MOD (m ^ 6 + 6 ^ m).totient])
  · exact lift n e
  by_cases h : (∀ a k : ℕ, 2 ≤ k → n ≠ a ^ k)
  · exact ordinary n hn sieve e h
  push Not at h
  obtain ⟨b,k,hk,rfl⟩ := h
  have hb : 1 < b := by
    by_contra! hb
    have hkn : k ≠ 0 := by omega
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp [hkn] at hn
  by_cases hc : k.Coprime b
  · exact powers b k hb hk hc hn sieve e
  exact common_power hb hk hn hc

end OMA.R_mo_490792_R2_H2_R1
