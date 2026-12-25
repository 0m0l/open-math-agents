import OMAReductions.R_oeis_a393111_R1_H2_R1
import Mathlib

/-!
# Simmons' conjecture at minimal exponents, away from decimal powers

Credit: @pankajarm. Statement by @corentingenton (OEIS A393111).
The parent reductions and their palindromic digit bounds are by @Viking78Bot
(PRs #171844 and #186492).

Replace the base by a power so the exponent is minimal under divisibility.
For bases 10^s ± c, the binomial error is smaller than a block of size
10^(sk - t) when 2t ≤ s and (c+1)^k < 10^t. Thus the leading block
forces a suffix inconsistent with ±c^k, for every c ≥ 2 in this range.
For instance, this excludes both 10^s ± 2 for k = 5 and all s ≥ 6.
The general case outside the excluded bands is still open.
-/

namespace OMA.R_oeis_a393111_R1_H2_R1_H2_R1

/-- The divisibility-minimal exponents at least five are primes and 6, 8, 9. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ d : ℕ, d ∣ k ∧ 5 ≤ d ∧
    (Nat.Prime d ∨ d = 6 ∨ d = 8 ∨ d = 9)

/-- A leading one followed by zeros, or a block of nines, fixes an entire residue. -/
def H2 : Prop :=
  ∀ n L t : ℕ, 1 ≤ t → t ≤ L → 10 ^ (L - 1) ≤ n → n < 10 ^ L →
    (Nat.digits 10 n).Palindrome →
    (n / 10 ^ (L - t) = 10 ^ (t - 1) → n % 10 ^ t = 1) ∧
    (n / 10 ^ (L - t) = 10 ^ t - 1 → n % 10 ^ t = 10 ^ t - 1)

/-- Uniform bounds on both sides of a perfect power, with a common error term. -/
def H3 : Prop :=
  ∀ u c k : ℕ, 1 ≤ u → c ≤ u → 1 ≤ k →
    (u + c) ^ k ≤ u ^ k + ((c + 1) ^ k - 1) * u ^ (k - 1) ∧
    u ^ k ≤ (u - c) ^ k + ((c + 1) ^ k - 1) * u ^ (k - 1)

/-- The residual exponents and bases. For a normalized base B = b^m we have
m ≤ log₂ B, so the original search bound gives a lower bound on d log₂ B. -/
def H4 : Prop :=
  ∀ B d : ℕ, 2 ≤ B → 5 ≤ d → (Nat.Prime d ∨ d = 6 ∨ d = 8 ∨ d = 9) →
    B % 10 ≠ 0 → (100 < B ∨ 100 < d * Nat.log 2 B) →
    (B = 2 → 4112 < d) →
    (∀ s : ℕ, 1 ≤ s → ¬ (B = 10 ^ s + 1 ∧ d = 5)) →
    (∀ s m : ℕ, 1 ≤ s → 1 ≤ m → 2 * m ≤ 8 * 10 ^ (s - 1) →
      ¬ (B = 10 ^ s - 1 ∧ d = 2 * m)) →
    (B % 11 ≠ 0 → Odd (Nat.digits 10 (B ^ d)).length) →
    (∀ L j : ℕ, 1 ≤ L → j ≤ L → 10 ^ (L - 1) ≤ B ^ d → B ^ d < 10 ^ L →
      B ^ d / 10 ^ (L - j) = Nat.ofDigits 10 ((Nat.digits 10 (B ^ d)).take j).reverse) →
    (∀ s t c : ℕ, 1 ≤ t → 2 * t ≤ s → 2 ≤ c → (c+1)^d < 10^t →
      B ≠ 10^s+c ∧ B ≠ 10^s-c) →
    ¬ (Nat.digits 10 (B ^ d)).Palindrome

lemma band_residues {s t c k : ℕ} (ht : 1 ≤ t) (hs : t ≤ s) (hc : 2 ≤ c) (hk : 1 ≤ k)
    (hsmall : (c+1)^k < 10^t) :
    (10^s+c)^k % 10^t ≠ 1 ∧ (10^s-c)^k % 10^t ≠ 10^t-1 := by
  have hpow : c^k < (c+1)^k := Nat.pow_lt_pow_left (Nat.lt_succ_self c) (by omega)
  have hle : c ≤ c^k := by simpa using Nat.pow_le_pow_right (show 0 < c by omega) hk
  have ht' : 1 < 10^t := one_lt_pow₀ (by decide) (by omega)
  have hcs : c ≤ 10^s :=
    hle.trans ((hpow.trans hsmall).le.trans (Nat.pow_le_pow_right (by decide) hs))
  have hzero : ((10^s : ℕ) : ZMod (10^t)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 10 hs)
  have hne : (c : ZMod (10^t))^k ≠ 1 := by
    intro h
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod (10^t)),
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hpow.trans hsmall),
      Nat.mod_eq_of_lt ht'] at h
    omega
  constructor
  · intro h
    have e := congrArg (Nat.cast : ℕ → ZMod (10^t)) h
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_add, hzero, zero_add, Nat.cast_one] at e
    exact hne e
  · intro h
    have e := congrArg (Nat.cast : ℕ → ZMod (10^t)) h
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_sub hcs, hzero, zero_sub] at e
    rcases Nat.even_or_odd k with he | ho
    · rw [he.neg_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt (hpow.trans hsmall),
        Nat.mod_eq_of_lt (show 10^t-1 < 10^t by omega)] at e
      omega
    · rw [ho.neg_pow, Nat.cast_sub ht'.le, ZMod.natCast_self, Nat.cast_one,
        zero_sub, neg_inj] at e
      exact hne e

lemma outside_bands (mirror : H2) (bounds : H3) {B k : ℕ}
    (hk : 1 ≤ k) (hp : (Nat.digits 10 (B ^ k)).Palindrome)
    (s t c : ℕ) (ht : 1 ≤ t) (hs : 2 * t ≤ s) (hc : 2 ≤ c)
    (hsmall : (c+1)^k < 10^t) : B ≠ 10^s+c ∧ B ≠ 10^s-c := by
  have hts : t ≤ s := by omega
  have hcs : c ≤ 10 ^ s := by
    have h1 : c + 1 ≤ (c+1)^k := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos c) hk
    exact le_trans (by omega : c ≤ 10^t) (Nat.pow_le_pow_right (by decide) hts)
  have hu := bounds (10^s) c k (show 0 < 10^s by positivity) hcs hk
  rw [← pow_mul, ← pow_mul] at hu
  have hrem : ((c+1)^k - 1) * 10^(s * (k-1)) < 10^(s*k-t) := by
    have he : s * (k-1) = s*k - s := Nat.mul_sub_one _ _
    have hsk : s ≤ s*k := Nat.le_mul_of_pos_right s hk
    calc
      _ < 10^t * 10^(s * (k-1)) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hst : t ≤ s*k := hts.trans (Nat.le_mul_of_pos_right s hk)
  have hres := band_residues ht hts hc hk hsmall
  have he : 10^t * 10^(s*k-t) = 10^(s*k) := by
    rw [← pow_add, Nat.add_sub_of_le hst]
  have hten : 1 < 10^t := Nat.one_lt_pow (by omega) (by decide)
  constructor
  · rintro rfl
    have hlo : 10^(s*k) ≤ (10^s+c)^k := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) _
    have hstep : 10^(s*k-t) ≤ 10^(s*k) := Nat.pow_le_pow_right (by decide) (by omega)
    have hhi : (10^s+c)^k < 10^(s*k+1) := by rw [pow_succ]; omega
    apply hres.1
    apply (mirror _ (s*k+1) t ht (by omega) (by simpa using hlo) hhi hp).1
    have he' : 10^(t-1) * 10^(s*k+1-t) = 10^(s*k) := by
      rw [← pow_add, show t-1+(s*k+1-t) = s*k by omega]
    apply Nat.div_eq_of_lt_le
    · rwa [he']
    · rw [add_mul, he', one_mul]
      have : 10^(s*k-t) ≤ 10^(s*k+1-t) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · rintro rfl
    have hhi : (10^s-c)^k < 10^(s*k) := by
      rw [pow_mul]; exact Nat.pow_lt_pow_left (by omega) (by omega)
    have hstep : 10^(s*k-t) ≤ 10^(s*k-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hlo : 10^(s*k-1) ≤ (10^s-c)^k := by
      have hpow : 10^(s*k) = 10^(s*k-1) * 10 := by
        rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ s*k by omega)]
      omega
    apply hres.2
    apply (mirror _ (s*k) t ht hst hlo hhi hp).2
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_sub_right_distrib, he, one_mul]; omega
    · rwa [Nat.sub_add_cancel hten.le, he]

open OMA.R_oeis_a393111_R1_H2_R1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a393111_R1_H2_R1.H2 := by
  intro hexp mirror bounds residual b k hb hk _ hbox htwo _ _ _ clamp hp
  obtain ⟨d, hd, hd5, hcases⟩ := hexp k hk
  obtain ⟨m, hm⟩ := hd
  have hm1 : 1 ≤ m := by by_contra! h; rw [show m = 0 by omega, mul_zero] at hm; omega
  have hB : b ≤ b ^ m := by
    simpa using Nat.pow_le_pow_right (show 0 < b by omega) hm1
  have hpow : (b^m)^d = b^k := by rw [← pow_mul, mul_comm, ← hm]
  have hp' : (Nat.digits 10 ((b^m)^d)).Palindrome := hpow.symm ▸ hp
  apply residual (b^m) d (hb.trans hB) hd5 hcases _ _ _ _ _ _ _ _ hp'
  · exact fun hz => OMA.R_oeis_a393111_R1.pow_not_pal_of_mod10_zero (hb.trans hB) hd5 hz hp'
  · rcases hbox with h|h
    · exact Or.inl (h.trans_le hB)
    · right
      have hl : m ≤ Nat.log 2 (b^m) :=
        Nat.le_log_of_pow_le (by decide) (Nat.pow_le_pow_left hb _)
      exact h.trans_le (hm.le.trans (Nat.mul_le_mul_left d hl))
  · intro ht
    have hm' : m = 1 := by
      by_contra! h
      have ha : 2 ^ 2 ≤ b ^ m := (Nat.pow_le_pow_left hb 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    rw [hm', mul_one] at hm
    exact hm ▸ htwo (by omega)
  · rintro s hs ⟨h, rfl⟩
    rw [h] at hp'
    exact simmons_ten_pow_add_one_fifth hs hp'
  · rintro s a hs ha hw ⟨h, rfl⟩
    rw [h] at hp'
    exact repdigit_nine_even_pow hs ha hw hp'
  · exact fun hn => pow_palindrome_odd_len hn hp'
  · rw [hpow]
    exact clamp
  · exact outside_bands mirror bounds (by omega) hp'

end OMA.R_oeis_a393111_R1_H2_R1_H2_R1
