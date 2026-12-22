import OMAReductions.R_oeis_a005479_R1_H2_R1_H2_R1

/-! Proper divisors for exponents 14, 15, and 17 are recorded by FactorDB
(entries `L(16384)`, `L(32768)`, and `L(131072)`). For exponents 13 and 16,
we certify a failed Fermat congruence using base 2. -/

namespace LucasTest
open OMA.S_oeis_a005479

private lemma lucas_succ (m : ℕ) : lucas (m+1) = Nat.fib m + Nat.fib (m+2) := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m h₀ h₁ =>
    change lucas (m+1+1) + lucas (m+1) = Nat.fib (m+2) + Nat.fib (m+2+2)
    rw [h₁, h₀, @Nat.fib_add_two (m+2), @Nat.fib_add_two m, show m+1+2 = m+2+1 by omega]
    omega

private def lucasPow (a : ℕ) := Nat.fastFib (2^a-1) + Nat.fastFib (2^a+1)

private lemma lucasPow_eq (a : ℕ) : lucas (2^a) = lucasPow a := by
  have h : 0 < 2 ^ a := by positivity
  have h₁ : 2^a-1+1 = 2^a := by omega
  have h₂ : 2^a-1+2 = 2^a+1 := by omega
  simpa only [lucasPow, Nat.fastFib_eq, h₁, h₂] using lucas_succ (2^a-1)


private def squareN (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x => let r := squareN n j x; r*r % n

private lemma squareN_spec (n j x : ℕ) : squareN n j x ≡ x^(2^j) [MOD n] := by
  induction j with
  | zero => simp [squareN, Nat.ModEq]
  | succ j ih =>
    rw [pow_succ, pow_mul, sq]
    exact (Nat.mod_modEq _ _).trans (ih.mul ih)

/-- Read the exponent in base 256. Reduce after each squaring. -/
private def modExp (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, e =>
    let hi := modExp n k (e / 256)
    (squareN n 8 hi * 2 ^ (e % 256)) % n

private lemma modExp_spec (n k e : ℕ) (he : e < 256^k) : modExp n k e ≡ 2^e [MOD n] := by
  induction k generalizing e with
  | zero => simp at he; simp [he, modExp, Nat.ModEq]
  | succ k ih =>
    rw [pow_succ] at he
    have hb : e / 256 < 256^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr he
    have h := (squareN_spec n 8 (modExp n k (e / 256))).trans ((ih _ hb).pow (2^8))
    calc
      modExp n (k+1) e ≡ squareN n 8 (modExp n k (e / 256)) * 2 ^ (e % 256) [MOD n] := Nat.mod_modEq _ _
      _ ≡ (2 ^ (e / 256))^(2^8) * 2^(e%256) [MOD n] := h.mul_right _
      _ = 2^e := by rw [← pow_mul, ← pow_add]; congr 1; change e / 256 * 256 + e % 256 = e; omega

private lemma not_prime_of_fermat {n k : ℕ} (hn : 2 < n) (he : n-1 < 256^k)
    (hw : modExp n k (n-1) % n ≠ 1) : ¬ n.Prime := by
  intro hp
  let : Fact n.Prime := ⟨hp⟩
  have hnot : ¬ n ∣ 2 := fun hd => (not_le_of_gt hn) (Nat.le_of_dvd (by decide) hd)
  have hnz : (2 : ZMod n) ≠ 0 := by
    exact fun h => hnot ((ZMod.natCast_eq_zero_iff 2 n).mp h)
  have hflt := ZMod.pow_card_sub_one_eq_one hnz
  have hflt' : ((2^ (n-1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by simpa using hflt
  have hc := (modExp_spec n k (n-1) he).trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp hflt')
  exact hw (Eq.trans hc (Nat.mod_eq_of_lt (by omega : 1 < n)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem cases_composite (a : ℕ) (h₁ : 13 ≤ a) (h₂ : a ≤ 17) : ¬ (lucasPow a).Prime := by
  interval_cases a
  · exact not_prime_of_fermat (k := 720) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2142130536449)
      (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)) (by decide) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2878401282049)
      (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)) (by decide) (by decide +kernel)
  · exact not_prime_of_fermat (k := 5700) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2749553154323378809339903)
      (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)) (by decide) (by decide +kernel)

end LucasTest

theorem OMA.solution : OMA.R_oeis_a005479_R1_H2_R1_H2_R1.H1 := by
  intro a h₁ h₂
  rw [LucasTest.lucasPow_eq]
  exact LucasTest.cases_composite a h₁ h₂
