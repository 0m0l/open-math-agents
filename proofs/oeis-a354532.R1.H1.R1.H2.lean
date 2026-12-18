import OMAReductions.R_oeis_a354532_R1_H1_R1
import Mathlib

/-!
# Proof of oeis-a354532.R1.H1

Proves that if `k` is odd, `3 ∣ k`, and `2^(k+1) + 5` is `7`-smooth, then `k = 3` or `k = 9`.
Writing `k = 6 * m + 3`, modular arithmetic mod `2`, `5`, and `9` rules out prime factors
`2` and `5` as well as `9 ∣ 2^(k+1) + 5`, forcing `2^(k+1) + 5 = 3 * 7^d`. For `m ≥ 2`,
`2048 ∣ 2^(k+1)` constrains `d ≡ 131 (mod 256)`, which yields `3 * 7^d ≡ 256 (mod 257)`
whereas `2^(6*m+4) + 5` never takes value `256 (mod 257)`.
-/

namespace OEIS_A354532_H1

private def powModBin (a e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e = 0 then 1 % m
    else
      let half := powModBin a (e / 2) m fuel
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (a * sq) % m

private lemma powModBin_eq (a e m fuel : ℕ) (he : e < 2 ^ fuel) :
    powModBin a e m fuel = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModBin]
  | succ f ih =>
    unfold powModBin
    split_ifs with he0 hpar
    · simp [he0]
    · dsimp only
      have ih' := ih (e / 2) (by rw [pow_succ] at he; omega)
      have hsq : (powModBin a (e / 2) m f * powModBin a (e / 2) m f) % m =
          a ^ (2 * (e / 2)) % m := by
        rw [ih', ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = 2 * (e / 2) by omega]
      simpa [show 2 * (e / 2) = e by omega] using hsq
    · dsimp only
      have ih' := ih (e / 2) (by rw [pow_succ] at he; omega)
      have hsq : (powModBin a (e / 2) m f * powModBin a (e / 2) m f) % m =
          a ^ (2 * (e / 2)) % m := by
        rw [ih', ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = 2 * (e / 2) by omega]
      rw [hsq, Nat.mul_mod a (a ^ (2 * (e / 2)) % m) m, Nat.mod_mod, ← Nat.mul_mod]
      rw [show a * a ^ (2 * (e / 2)) = a ^ (2 * (e / 2) + 1) by rw [pow_succ']]
      congr 2
      omega

private lemma pow_mod_of_period {a p q r m : ℕ} (hm : 1 < m) (hper : a ^ p % m = 1) :
    a ^ (p * q + r) % m = a ^ r % m := by
  have hq : (a ^ p) ^ q % m = 1 := by
    induction q with
    | zero => simp [Nat.mod_eq_of_lt hm]
    | succ q ih =>
      rw [pow_succ, Nat.mul_mod, ih, hper, mul_one, Nat.mod_eq_of_lt hm]
  rw [pow_add, pow_mul, Nat.mul_mod, hq, one_mul, Nat.mod_mod]

private def checkPow2 : ℕ → ℕ → ℕ → Bool
  | 0, idx, cur => if cur == 5 then idx == 131 || idx == 387 else true
  | k + 1, idx, cur =>
      checkPow2 k idx cur &&
      checkPow2 k (idx + 2 ^ k) ((cur * powModBin 7 (2 ^ k) 2048 (k + 1)) % 2048)

private lemma checkPow2_sound (k : ℕ) :
    ∀ idx cur : ℕ, cur = (3 * 7 ^ idx) % 2048 → checkPow2 k idx cur = true →
      ∀ i < 2 ^ k, (3 * 7 ^ (idx + i)) % 2048 = 5 → idx + i = 131 ∨ idx + i = 387 := by
  induction k with
  | zero =>
    intro idx cur hcur h i hi h5
    have hi0 : i = 0 := by omega
    subst hi0
    rw [Nat.add_zero] at h5
    unfold checkPow2 at h
    rw [hcur, h5] at h
    simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h
    simpa using h
  | succ k ih =>
    intro idx cur hcur h i hi h5
    unfold checkPow2 at h
    simp only [Bool.and_eq_true] at h
    by_cases hlt : i < 2 ^ k
    · exact ih idx cur hcur h.1 i hlt h5
    · have hpow_eq := powModBin_eq 7 (2 ^ k) 2048 (k + 1)
        (Nat.pow_lt_pow_right (by decide) (by omega))
      have hcur2 : (cur * powModBin 7 (2 ^ k) 2048 (k + 1)) % 2048 =
          (3 * 7 ^ (idx + 2 ^ k)) % 2048 := by
        rw [hcur, hpow_eq, ← Nat.mul_mod, mul_assoc, ← pow_add]
      have hrec := ih (idx + 2 ^ k) ((cur * powModBin 7 (2 ^ k) 2048 (k + 1)) % 2048) hcur2 h.2
        (i - 2 ^ k) (by rw [pow_succ] at hi; omega)
      rw [show idx + 2 ^ k + (i - 2 ^ k) = idx + i by omega] at hrec
      exact hrec h5

private theorem ok2048 : checkPow2 9 0 3 = true := by rfl

private theorem pow7_512_mod_2048 : 7 ^ 512 % 2048 = 1 := by
  rw [← powModBin_eq 7 512 2048 10 (by decide)]
  rfl

private theorem pow7_256_mod_257 : 7 ^ 256 % 257 = 1 := by
  rw [← powModBin_eq 7 256 257 9 (by decide)]
  rfl

private theorem three_pow7_131_mod_257 : (3 * 7 ^ 131) % 257 = 256 := by
  rw [Nat.mul_mod, ← powModBin_eq 7 131 257 8 (by decide)]
  rfl

private lemma not_dvd_five (m : ℕ) : ¬ 5 ∣ 2 ^ (6 * m + 4) + 5 := by
  have hper : 2 ^ 4 % 5 = 1 := by decide
  have hm : 6 * m + 4 = 4 * (3 * (m / 2)) + (6 * (m % 2) + 4) := by omega
  have hmod2 : 2 ^ (6 * m + 4) % 5 = 2 ^ (6 * (m % 2) + 4) % 5 := by
    rw [hm]
    exact pow_mod_of_period (by decide) hper
  have hne : (2 ^ (6 * m + 4) + 5) % 5 ≠ 0 := by
    rw [Nat.add_mod, hmod2]
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  intro hd
  exact hne (Nat.mod_eq_zero_of_dvd hd)

private lemma mod_nine_eq_three (m : ℕ) : (2 ^ (6 * m + 4) + 5) % 9 = 3 := by
  have hper : 2 ^ 6 % 9 = 1 := by decide
  have hmod : 2 ^ (6 * m + 4) % 9 = 2 ^ 4 % 9 := pow_mod_of_period (by decide) hper
  rw [Nat.add_mod, hmod]
  decide

end OEIS_A354532_H1

theorem A2Anc.anc : OMA.R_oeis_a354532_R1.H1 := by
  intro k hk_odd hk_dvd3 hsmooth
  have hk6 : k % 6 = 3 := by
    rcases hk_odd with ⟨a, ha⟩
    rcases hk_dvd3 with ⟨b, hb⟩
    omega
  set m : ℕ := k / 6
  have hk_eq : k = 6 * m + 3 := by omega
  have hN_eq : 2 ^ (k + 1) + 5 = 2 ^ (6 * m + 4) + 5 := by rw [hk_eq]
  set N : ℕ := 2 ^ (6 * m + 4) + 5
  have hsmooth' : ∀ q : ℕ, q.Prime → q ∣ N → q ≤ 7 := by
    simpa [N, hN_eq] using hsmooth
  have hN_not2 : ¬ 2 ∣ N := by
    intro hd
    have hpow2 : 2 ∣ 2 ^ (6 * m + 4) := dvd_pow_self 2 (by omega)
    have h5 : 2 ∣ 5 := (Nat.dvd_add_right hpow2).mp hd
    omega
  have hN_not5 : ¬ 5 ∣ N := OEIS_A354532_H1.not_dvd_five m
  have hN_mod9 : N % 9 = 3 := OEIS_A354532_H1.mod_nine_eq_three m
  have hN_dvd3 : 3 ∣ N := Nat.dvd_of_mod_eq_zero (by omega)
  have hN_not9 : ¬ 9 ∣ N := fun hd => by
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  set M : ℕ := N / 3
  have hNM : 3 * M = N := Nat.mul_div_cancel' hN_dvd3
  have hN_ge : 21 ≤ N := by
    have : 16 ≤ 2 ^ (6 * m + 4) := by
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ (6 * m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [N]
    omega
  have hM_ne0 : M ≠ 0 := by omega
  have hM_not3 : ¬ 3 ∣ M := fun hd => hN_not9 (by
    rcases hd with ⟨t, ht⟩
    exact ⟨t, by omega⟩)
  have hM_prime_eq_7 : ∀ q : ℕ, q.Prime → q ∣ M → q = 7 := by
    intro q hq hqM
    have hqN : q ∣ N := hqM.trans ⟨3, by omega⟩
    have hq7 : q ≤ 7 := hsmooth' q hq hqN
    have hq2 : 2 ≤ q := hq.two_le
    interval_cases q
    · exact absurd hqN hN_not2
    · exact absurd hqM hM_not3
    · norm_num at hq
    · exact absurd hqN hN_not5
    · norm_num at hq
    · rfl
  set d : ℕ := M.primeFactorsList.length
  have hM_pow : M = 7 ^ d :=
    Nat.eq_prime_pow_of_unique_prime_dvd hM_ne0 fun {q} hq hqd => hM_prime_eq_7 q hq hqd
  have hN_form : N = 3 * 7 ^ d := by omega
  by_cases hm0 : m = 0
  · exact Or.inl (by omega)
  by_cases hm1 : m = 1
  · exact Or.inr (by omega)
  have hm2 : 2 ≤ m := by omega
  have h11 : 11 ≤ 6 * m + 4 := by omega
  have h2048_dvd : 2048 ∣ 2 ^ (6 * m + 4) := by
    have h211 : (2048 : ℕ) = 2 ^ 11 := by decide
    have he : 2 ^ (6 * m + 4) = 2 ^ 11 * 2 ^ (6 * m + 4 - 11) := by
      rw [← pow_add]
      congr 1
      omega
    rw [he, ← h211]
    exact ⟨2 ^ (6 * m + 4 - 11), rfl⟩
  have hN_mod2048 : N % 2048 = 5 := by
    rcases h2048_dvd with ⟨t, ht⟩
    dsimp [N]
    rw [ht]
    omega
  have hd_eq : d = 512 * (d / 512) + d % 512 := (Nat.div_add_mod d 512).symm
  have h7_mod2048 : 7 ^ d % 2048 = 7 ^ (d % 512) % 2048 := by
    conv_lhs => rw [hd_eq]
    exact OEIS_A354532_H1.pow_mod_of_period (by decide) OEIS_A354532_H1.pow7_512_mod_2048
  have hr_5 : (3 * 7 ^ (d % 512)) % 2048 = 5 := by
    rw [Nat.mul_mod, ← h7_mod2048, ← Nat.mul_mod, ← hN_form, hN_mod2048]
  have hr_cases := OEIS_A354532_H1.checkPow2_sound 9 0 3 rfl
    OEIS_A354532_H1.ok2048 (d % 512) (Nat.mod_lt d (by decide)) (by simpa using hr_5)
  simp only [Nat.zero_add] at hr_cases
  have hd256 : d % 256 = 131 := by
    rcases hr_cases with hr131 | hr387 <;> omega
  have hd_256_eq : d = 256 * (d / 256) + 131 := by omega
  have hN_mod257 : N % 257 = 256 := by
    rw [hN_form, Nat.mul_mod]
    have h7_257 : 7 ^ d % 257 = 7 ^ 131 % 257 := by
      conv_lhs => rw [hd_256_eq]
      exact OEIS_A354532_H1.pow_mod_of_period (by decide) OEIS_A354532_H1.pow7_256_mod_257
    rw [h7_257, ← Nat.mul_mod]
    exact OEIS_A354532_H1.three_pow7_131_mod_257
  have hper257 : 2 ^ 16 % 257 = 1 := by decide
  have hm_eq : 6 * m + 4 = 16 * (3 * (m / 8)) + (6 * (m % 8) + 4) := by omega
  have h2_257 : 2 ^ (6 * m + 4) % 257 = 2 ^ (6 * (m % 8) + 4) % 257 := by
    rw [hm_eq]
    exact OEIS_A354532_H1.pow_mod_of_period (by decide) hper257
  have hN_mod257_ne : N % 257 ≠ 256 := by
    dsimp [N]
    rw [Nat.add_mod, h2_257]
    have hm8 : m % 8 < 8 := Nat.mod_lt m (by decide)
    interval_cases hmu : m % 8 <;> decide
  exact False.elim (hN_mod257_ne hN_mod257)

theorem OMA.solution : OMA.R_oeis_a354532_R1_H1_R1.H2 := by
  intro k ho h3 _ hs
  exact A2Anc.anc k ho h3 hs
