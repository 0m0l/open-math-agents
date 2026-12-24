import OMAReductions.R_oeis_a308662_R2
import Mathlib

/-! Threshold split for H2 of oeis-a308662.R2 at n = 200000100 (100 cases in [200000001, 200000100]). -/

namespace OMA.R_oeis_a308662_R2_H2_R1

private def NoThreeModFour (m : ℕ) : Prop := ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m)

private lemma ok_prime {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) : NoThreeModFour p := by
  intro q hq h3
  rw [hp.primeFactors, Finset.mem_singleton] at hq
  subst hq; omega

private lemma ok_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : NoThreeModFour a) (h2 : NoThreeModFour b) : NoThreeModFour (a * b) := by
  intro p hp h3
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  haveI : Fact p.Prime := ⟨hp_prime⟩
  rw [padicValNat.mul ha hb]
  have hae : Even (padicValNat p a) := by
    by_cases h : p ∈ a.primeFactors
    · exact h1 p h h3
    · have : ¬ p ∣ a := fun hd => h (Nat.mem_primeFactors.mpr ⟨hp_prime, hd, ha⟩)
      rw [padicValNat.eq_zero_of_not_dvd this]; exact ⟨0, rfl⟩
  have hbe : Even (padicValNat p b) := by
    by_cases h : p ∈ b.primeFactors
    · exact h2 p h h3
    · have : ¬ p ∣ b := fun hd => h (Nat.mem_primeFactors.mpr ⟨hp_prime, hd, hb⟩)
      rw [padicValNat.eq_zero_of_not_dvd this]; exact ⟨0, rfl⟩
  exact hae.add hbe

private theorem block_200000001_200000020 (n : ℕ) (hlo : 200000001 ≤ n) (hhi : n ≤ 200000020) (h25 : n % 25 ≠ 10) :
    ∃ a b : ℕ, let s := (2 ^ a * 5 ^ b) ^ 2; s ≤ n ∧ let m := 12 * (n - s) + 5; ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m) := by
  interval_cases n
  · refine ⟨4, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000001 - (2 ^ 4 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000001 - (2 ^ 4 * 5 ^ 1) ^ 2) + 5 = 29 * (8681 * (9533)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 29) (b := 82755973) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 29) (by norm_num : 29 % 4 = 1)) (ok_mul (a := 8681) (b := 9533) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 8681) (by norm_num : 8681 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 9533) (by norm_num : 9533 % 4 = 1))))
  · refine ⟨6, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000002 - (2 ^ 6 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000002 - (2 ^ 6 * 5 ^ 2) ^ 2) + 5 = 229 * (401 * (25801)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 229) (b := 10346201) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 229) (by norm_num : 229 % 4 = 1)) (ok_mul (a := 401) (b := 25801) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 401) (by norm_num : 401 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 25801) (by norm_num : 25801 % 4 = 1))))
  · refine ⟨1, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000003 - (2 ^ 1 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000003 - (2 ^ 1 * 5 ^ 1) ^ 2) + 5 = 53 * (449 * (100853)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 53) (b := 45282997) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 53) (by norm_num : 53 % 4 = 1)) (ok_mul (a := 449) (b := 100853) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 449) (by norm_num : 449 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 100853) (by norm_num : 100853 % 4 = 1))))
  · refine ⟨2, 5, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000004 - (2 ^ 2 * 5 ^ 5) ^ 2) + 5)
    have hfac : 12 * (200000004 - (2 ^ 2 * 5 ^ 5) ^ 2) + 5 = 89 * (1117 * (5281)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 89) (b := 5898877) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 89) (by norm_num : 89 % 4 = 1)) (ok_mul (a := 1117) (b := 5281) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1117) (by norm_num : 1117 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 5281) (by norm_num : 5281 % 4 = 1))))
  · refine ⟨0, 3, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000005 - (2 ^ 0 * 5 ^ 3) ^ 2) + 5)
    have hfac : 12 * (200000005 - (2 ^ 0 * 5 ^ 3) ^ 2) + 5 = 5 * (17 * (709 * (39821))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 479962513) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 17) (b := 28233089) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 17) (by norm_num : 17 % 4 = 1)) (ok_mul (a := 709) (b := 39821) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 709) (by norm_num : 709 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 39821) (by norm_num : 39821 % 4 = 1)))))
  · refine ⟨4, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000006 - (2 ^ 4 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000006 - (2 ^ 4 * 5 ^ 2) ^ 2) + 5 = 44101 * (54377) := by norm_num
    rw [hfac]; exact (ok_mul (a := 44101) (b := 54377) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 44101) (by norm_num : 44101 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 54377) (by norm_num : 54377 % 4 = 1)))
  · refine ⟨6, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000007 - (2 ^ 6 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000007 - (2 ^ 6 * 5 ^ 0) ^ 2) + 5 = 19081 * (125777) := by norm_num
    rw [hfac]; exact (ok_mul (a := 19081) (b := 125777) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 19081) (by norm_num : 19081 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 125777) (by norm_num : 125777 % 4 = 1)))
  · refine ⟨2, 3, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000008 - (2 ^ 2 * 5 ^ 3) ^ 2) + 5)
    have hfac : 12 * (200000008 - (2 ^ 2 * 5 ^ 3) ^ 2) + 5 = 53 * (149 * (433 * (701))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 53) (b := 45226417) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 53) (by norm_num : 53 % 4 = 1)) (ok_mul (a := 149) (b := 303533) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 149) (by norm_num : 149 % 4 = 1)) (ok_mul (a := 433) (b := 701) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 433) (by norm_num : 433 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 701) (by norm_num : 701 % 4 = 1)))))
  · refine ⟨3, 4, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000009 - (2 ^ 3 * 5 ^ 4) ^ 2) + 5)
    have hfac : 12 * (200000009 - (2 ^ 3 * 5 ^ 4) ^ 2) + 5 = 29 * (3769 * (19213)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 29) (b := 72413797) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 29) (by norm_num : 29 % 4 = 1)) (ok_mul (a := 3769) (b := 19213) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 3769) (by norm_num : 3769 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 19213) (by norm_num : 19213 % 4 = 1))))
  · omega
  · refine ⟨0, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000011 - (2 ^ 0 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000011 - (2 ^ 0 * 5 ^ 0) ^ 2) + 5 = 5 * (5 * (5 * (29 * (157 * (4217))))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 480000025) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 5) (b := 96000005) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 5) (b := 19200001) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 29) (b := 662069) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 29) (by norm_num : 29 % 4 = 1)) (ok_mul (a := 157) (b := 4217) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 157) (by norm_num : 157 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 4217) (by norm_num : 4217 % 4 = 1)))))))
  · refine ⟨9, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000012 - (2 ^ 9 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000012 - (2 ^ 9 * 5 ^ 2) ^ 2) + 5 = 13 * (4457 * (7489)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 13) (b := 33378473) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 13) (by norm_num : 13 % 4 = 1)) (ok_mul (a := 4457) (b := 7489) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 4457) (by norm_num : 4457 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 7489) (by norm_num : 7489 % 4 = 1))))
  · refine ⟨2, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000013 - (2 ^ 2 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000013 - (2 ^ 2 * 5 ^ 1) ^ 2) + 5 = 113 * (3257 * (6521)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 113) (b := 21238897) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 113) (by norm_num : 113 % 4 = 1)) (ok_mul (a := 3257) (b := 6521) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 3257) (by norm_num : 3257 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 6521) (by norm_num : 6521 % 4 = 1))))
  · refine ⟨1, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000014 - (2 ^ 1 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000014 - (2 ^ 1 * 5 ^ 0) ^ 2) + 5 = 5 * (5 * (5 * (29 * (157 * (4217))))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 480000025) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 5) (b := 96000005) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 5) (b := 19200001) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 29) (b := 662069) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 29) (by norm_num : 29 % 4 = 1)) (ok_mul (a := 157) (b := 4217) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 157) (by norm_num : 157 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 4217) (by norm_num : 4217 % 4 = 1)))))))
  · refine ⟨4, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000015 - (2 ^ 4 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000015 - (2 ^ 4 * 5 ^ 2) ^ 2) + 5 = 5 * (19141 * (25057)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 479616037) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 19141) (b := 25057) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 19141) (by norm_num : 19141 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 25057) (by norm_num : 25057 % 4 = 1))))
  · refine ⟨0, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000016 - (2 ^ 0 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000016 - (2 ^ 0 * 5 ^ 2) ^ 2) + 5 = 17 * (17 * (1193 * (6961))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 17) (b := 141176041) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 17) (by norm_num : 17 % 4 = 1)) (ok_mul (a := 17) (b := 8304473) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 17) (by norm_num : 17 % 4 = 1)) (ok_mul (a := 1193) (b := 6961) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1193) (by norm_num : 1193 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 6961) (by norm_num : 6961 % 4 = 1)))))
  · refine ⟨4, 3, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000017 - (2 ^ 4 * 5 ^ 3) ^ 2) + 5)
    have hfac : 12 * (200000017 - (2 ^ 4 * 5 ^ 3) ^ 2) + 5 = 13 * (13 * (3257 * (4273))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 13) (b := 180923093) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 13) (by norm_num : 13 % 4 = 1)) (ok_mul (a := 13) (b := 13917161) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 13) (by norm_num : 13 % 4 = 1)) (ok_mul (a := 3257) (b := 4273) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 3257) (by norm_num : 3257 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 4273) (by norm_num : 4273 % 4 = 1)))))
  · refine ⟨3, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000018 - (2 ^ 3 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000018 - (2 ^ 3 * 5 ^ 0) ^ 2) + 5 = 27689 * (86677) := by norm_num
    rw [hfac]; exact (ok_mul (a := 27689) (b := 86677) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 27689) (by norm_num : 27689 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 86677) (by norm_num : 86677 % 4 = 1)))
  · refine ⟨5, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000019 - (2 ^ 5 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000019 - (2 ^ 5 * 5 ^ 1) ^ 2) + 5 = 157 * (1637 * (9337)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 157) (b := 15284669) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 157) (by norm_num : 157 % 4 = 1)) (ok_mul (a := 1637) (b := 9337) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1637) (by norm_num : 1637 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 9337) (by norm_num : 9337 % 4 = 1))))
  · refine ⟨4, 4, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000020 - (2 ^ 4 * 5 ^ 4) ^ 2) + 5)
    have hfac : 12 * (200000020 - (2 ^ 4 * 5 ^ 4) ^ 2) + 5 = 5 * (1609 * (149161)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 240000049) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 1609) (b := 149161) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1609) (by norm_num : 1609 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 149161) (by norm_num : 149161 % 4 = 1))))

private theorem block_200000021_200000040 (n : ℕ) (hlo : 200000021 ≤ n) (hhi : n ≤ 200000040) (h25 : n % 25 ≠ 10) :
    ∃ a b : ℕ, let s := (2 ^ a * 5 ^ b) ^ 2; s ≤ n ∧ let m := 12 * (n - s) + 5; ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m) := by
  interval_cases n
  · refine ⟨6, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000021 - (2 ^ 6 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000021 - (2 ^ 6 * 5 ^ 2) ^ 2) + 5 = 47933 * (49429) := by norm_num
    rw [hfac]; exact (ok_mul (a := 47933) (b := 49429) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 47933) (by norm_num : 47933 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 49429) (by norm_num : 49429 % 4 = 1)))
  · refine ⟨0, 3, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000022 - (2 ^ 0 * 5 ^ 3) ^ 2) + 5)
    have hfac : 12 * (200000022 - (2 ^ 0 * 5 ^ 3) ^ 2) + 5 = 17 * (10949 * (12893)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 17) (b := 141165457) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 17) (by norm_num : 17 % 4 = 1)) (ok_mul (a := 10949) (b := 12893) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 10949) (by norm_num : 10949 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 12893) (by norm_num : 12893 % 4 = 1))))
  · refine ⟨3, 3, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000023 - (2 ^ 3 * 5 ^ 3) ^ 2) + 5)
    have hfac : 12 * (200000023 - (2 ^ 3 * 5 ^ 3) ^ 2) + 5 = 25873 * (92297) := by norm_num
    rw [hfac]; exact (ok_mul (a := 25873) (b := 92297) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 25873) (by norm_num : 25873 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 92297) (by norm_num : 92297 % 4 = 1)))
  · refine ⟨0, 4, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000024 - (2 ^ 0 * 5 ^ 4) ^ 2) + 5)
    have hfac : 12 * (200000024 - (2 ^ 0 * 5 ^ 4) ^ 2) + 5 = 53 * (733 * (61657)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 53) (b := 45194581) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 53) (by norm_num : 53 % 4 = 1)) (ok_mul (a := 733) (b := 61657) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 733) (by norm_num : 733 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 61657) (by norm_num : 61657 % 4 = 1))))
  · refine ⟨1, 5, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000025 - (2 ^ 1 * 5 ^ 5) ^ 2) + 5)
    have hfac : 12 * (200000025 - (2 ^ 1 * 5 ^ 5) ^ 2) + 5 = 5 * (53 * (2113 * (3449))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 386250061) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 53) (b := 7287737) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 53) (by norm_num : 53 % 4 = 1)) (ok_mul (a := 2113) (b := 3449) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 2113) (by norm_num : 2113 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 3449) (by norm_num : 3449 % 4 = 1)))))
  · refine ⟨0, 3, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000026 - (2 ^ 0 * 5 ^ 3) ^ 2) + 5)
    have hfac : 12 * (200000026 - (2 ^ 0 * 5 ^ 3) ^ 2) + 5 = 409 * (577 * (10169)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 409) (b := 5867513) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 409) (by norm_num : 409 % 4 = 1)) (ok_mul (a := 577) (b := 10169) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 577) (by norm_num : 577 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 10169) (by norm_num : 10169 % 4 = 1))))
  · refine ⟨1, 5, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000027 - (2 ^ 1 * 5 ^ 5) ^ 2) + 5)
    have hfac : 12 * (200000027 - (2 ^ 1 * 5 ^ 5) ^ 2) + 5 = 12241 * (157769) := by norm_num
    rw [hfac]; exact (ok_mul (a := 12241) (b := 157769) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 12241) (by norm_num : 12241 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 157769) (by norm_num : 157769 % 4 = 1)))
  · refine ⟨0, 5, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000028 - (2 ^ 0 * 5 ^ 5) ^ 2) + 5)
    have hfac : 12 * (200000028 - (2 ^ 0 * 5 ^ 5) ^ 2) + 5 = 97 * (881 * (26713)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 97) (b := 23534153) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 97) (by norm_num : 97 % 4 = 1)) (ok_mul (a := 881) (b := 26713) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 881) (by norm_num : 881 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 26713) (by norm_num : 26713 % 4 = 1))))
  · refine ⟨4, 4, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000029 - (2 ^ 4 * 5 ^ 4) ^ 2) + 5)
    have hfac : 12 * (200000029 - (2 ^ 4 * 5 ^ 4) ^ 2) + 5 = 73 * (761 * (21601)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 73) (b := 16438361) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 73) (by norm_num : 73 % 4 = 1)) (ok_mul (a := 761) (b := 21601) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 761) (by norm_num : 761 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 21601) (by norm_num : 21601 % 4 = 1))))
  · refine ⟨4, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000030 - (2 ^ 4 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000030 - (2 ^ 4 * 5 ^ 1) ^ 2) + 5 = 5 * (13 * (29 * (997 * (1277)))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 479984713) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 13) (b := 36921901) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 13) (by norm_num : 13 % 4 = 1)) (ok_mul (a := 29) (b := 1273169) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 29) (by norm_num : 29 % 4 = 1)) (ok_mul (a := 997) (b := 1277) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 997) (by norm_num : 997 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 1277) (by norm_num : 1277 % 4 = 1))))))
  · refine ⟨7, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000031 - (2 ^ 7 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000031 - (2 ^ 7 * 5 ^ 1) ^ 2) + 5 = 44617 * (53681) := by norm_num
    rw [hfac]; exact (ok_mul (a := 44617) (b := 53681) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 44617) (by norm_num : 44617 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 53681) (by norm_num : 53681 % 4 = 1)))
  · refine ⟨8, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000032 - (2 ^ 8 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000032 - (2 ^ 8 * 5 ^ 2) ^ 2) + 5 = 3877 * (492257) := by norm_num
    rw [hfac]; exact (ok_mul (a := 3877) (b := 492257) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 3877) (by norm_num : 3877 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 492257) (by norm_num : 492257 % 4 = 1)))
  · refine ⟨1, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000033 - (2 ^ 1 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000033 - (2 ^ 1 * 5 ^ 2) ^ 2) + 5 = 373 * (2221 * (2897)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 373) (b := 6434237) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 373) (by norm_num : 373 % 4 = 1)) (ok_mul (a := 2221) (b := 2897) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 2221) (by norm_num : 2221 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 2897) (by norm_num : 2897 % 4 = 1))))
  · refine ⟨5, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000034 - (2 ^ 5 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000034 - (2 ^ 5 * 5 ^ 0) ^ 2) + 5 = 5 * (5 * (5 * (5 * (1021 * (3761))))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 479997625) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 5) (b := 95999525) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 5) (b := 19199905) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 5) (b := 3839981) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 1021) (b := 3761) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1021) (by norm_num : 1021 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 3761) (by norm_num : 3761 % 4 = 1)))))))
  · omega
  · refine ⟨11, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000036 - (2 ^ 11 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000036 - (2 ^ 11 * 5 ^ 1) ^ 2) + 5 = 30133 * (37889) := by norm_num
    rw [hfac]; exact (ok_mul (a := 30133) (b := 37889) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 30133) (by norm_num : 30133 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 37889) (by norm_num : 37889 % 4 = 1)))
  · refine ⟨2, 4, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000037 - (2 ^ 2 * 5 ^ 4) ^ 2) + 5)
    have hfac : 12 * (200000037 - (2 ^ 2 * 5 ^ 4) ^ 2) + 5 = 53 * (1097 * (39989)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 53) (b := 43867933) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 53) (by norm_num : 53 % 4 = 1)) (ok_mul (a := 1097) (b := 39989) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1097) (by norm_num : 1097 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 39989) (by norm_num : 39989 % 4 = 1))))
  · refine ⟨7, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000038 - (2 ^ 7 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000038 - (2 ^ 7 * 5 ^ 0) ^ 2) + 5 = 29 * (3449 * (23993)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 29) (b := 82751857) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 29) (by norm_num : 29 % 4 = 1)) (ok_mul (a := 3449) (b := 23993) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 3449) (by norm_num : 3449 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 23993) (by norm_num : 23993 % 4 = 1))))
  · refine ⟨3, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000039 - (2 ^ 3 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000039 - (2 ^ 3 * 5 ^ 0) ^ 2) + 5 = 5 * (97 * (241 * (20533))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 479999941) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 97) (b := 4948453) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 97) (by norm_num : 97 % 4 = 1)) (ok_mul (a := 241) (b := 20533) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 241) (by norm_num : 241 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 20533) (by norm_num : 20533 % 4 = 1)))))
  · refine ⟨1, 3, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000040 - (2 ^ 1 * 5 ^ 3) ^ 2) + 5)
    have hfac : 12 * (200000040 - (2 ^ 1 * 5 ^ 3) ^ 2) + 5 = 5 * (73 * (257 * (25577))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 479850097) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 73) (b := 6573289) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 73) (by norm_num : 73 % 4 = 1)) (ok_mul (a := 257) (b := 25577) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 257) (by norm_num : 257 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 25577) (by norm_num : 25577 % 4 = 1)))))

private theorem block_200000041_200000060 (n : ℕ) (hlo : 200000041 ≤ n) (hhi : n ≤ 200000060) (h25 : n % 25 ≠ 10) :
    ∃ a b : ℕ, let s := (2 ^ a * 5 ^ b) ^ 2; s ≤ n ∧ let m := 12 * (n - s) + 5; ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m) := by
  interval_cases n
  · refine ⟨6, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000041 - (2 ^ 6 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000041 - (2 ^ 6 * 5 ^ 2) ^ 2) + 5 = 17 * (3001 * (46441)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 17) (b := 139369441) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 17) (by norm_num : 17 % 4 = 1)) (ok_mul (a := 3001) (b := 46441) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 3001) (by norm_num : 3001 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 46441) (by norm_num : 46441 % 4 = 1))))
  · refine ⟨13, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000042 - (2 ^ 13 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000042 - (2 ^ 13 * 5 ^ 0) ^ 2) + 5 = 30113 * (52957) := by norm_num
    rw [hfac]; exact (ok_mul (a := 30113) (b := 52957) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 30113) (by norm_num : 30113 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 52957) (by norm_num : 52957 % 4 = 1)))
  · refine ⟨0, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000043 - (2 ^ 0 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000043 - (2 ^ 0 * 5 ^ 2) ^ 2) + 5 = 193 * (1493 * (8329)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 193) (b := 12435197) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 193) (by norm_num : 193 % 4 = 1)) (ok_mul (a := 1493) (b := 8329) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1493) (by norm_num : 1493 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 8329) (by norm_num : 8329 % 4 = 1))))
  · refine ⟨3, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000044 - (2 ^ 3 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000044 - (2 ^ 3 * 5 ^ 2) ^ 2) + 5 = 277 * (349 * (24821)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 277) (b := 8662529) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 277) (by norm_num : 277 % 4 = 1)) (ok_mul (a := 349) (b := 24821) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 349) (by norm_num : 349 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 24821) (by norm_num : 24821 % 4 = 1))))
  · refine ⟨1, 4, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000045 - (2 ^ 1 * 5 ^ 4) ^ 2) + 5)
    have hfac : 12 * (200000045 - (2 ^ 1 * 5 ^ 4) ^ 2) + 5 = 5 * (1153 * (413053)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 476250109) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 1153) (b := 413053) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1153) (by norm_num : 1153 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 413053) (by norm_num : 413053 % 4 = 1))))
  · refine ⟨2, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000046 - (2 ^ 2 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000046 - (2 ^ 2 * 5 ^ 1) ^ 2) + 5 = 17 * (1097 * (128693)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 17) (b := 141176221) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 17) (by norm_num : 17 % 4 = 1)) (ok_mul (a := 1097) (b := 128693) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1097) (by norm_num : 1097 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 128693) (by norm_num : 128693 % 4 = 1))))
  · refine ⟨6, 3, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000047 - (2 ^ 6 * 5 ^ 3) ^ 2) + 5)
    have hfac : 12 * (200000047 - (2 ^ 6 * 5 ^ 3) ^ 2) + 5 = 39313 * (41513) := by norm_num
    rw [hfac]; exact (ok_mul (a := 39313) (b := 41513) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 39313) (by norm_num : 39313 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 41513) (by norm_num : 41513 % 4 = 1)))
  · refine ⟨1, 4, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000048 - (2 ^ 1 * 5 ^ 4) ^ 2) + 5)
    have hfac : 12 * (200000048 - (2 ^ 1 * 5 ^ 4) ^ 2) + 5 = 29 * (7993 * (10273)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 29) (b := 82112089) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 29) (by norm_num : 29 % 4 = 1)) (ok_mul (a := 7993) (b := 10273) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 7993) (by norm_num : 7993 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 10273) (by norm_num : 10273 % 4 = 1))))
  · refine ⟨3, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000049 - (2 ^ 3 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000049 - (2 ^ 3 * 5 ^ 1) ^ 2) + 5 = 257 * (797 * (11717)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 257) (b := 9338449) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 257) (by norm_num : 257 % 4 = 1)) (ok_mul (a := 797) (b := 11717) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 797) (by norm_num : 797 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 11717) (by norm_num : 11717 % 4 = 1))))
  · refine ⟨0, 5, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000050 - (2 ^ 0 * 5 ^ 5) ^ 2) + 5)
    have hfac : 12 * (200000050 - (2 ^ 0 * 5 ^ 5) ^ 2) + 5 = 5 * (2689 * (169789)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 456562621) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 2689) (b := 169789) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 2689) (by norm_num : 2689 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 169789) (by norm_num : 169789 % 4 = 1))))
  · refine ⟨5, 3, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000051 - (2 ^ 5 * 5 ^ 3) ^ 2) + 5)
    have hfac : 12 * (200000051 - (2 ^ 5 * 5 ^ 3) ^ 2) + 5 = 53 * (1741 * (23929)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 53) (b := 41660389) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 53) (by norm_num : 53 % 4 = 1)) (ok_mul (a := 1741) (b := 23929) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1741) (by norm_num : 1741 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 23929) (by norm_num : 23929 % 4 = 1))))
  · refine ⟨2, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000052 - (2 ^ 2 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000052 - (2 ^ 2 * 5 ^ 2) ^ 2) + 5 = 181 * (709 * (18701)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 181) (b := 13259009) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 181) (by norm_num : 181 % 4 = 1)) (ok_mul (a := 709) (b := 18701) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 709) (by norm_num : 709 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 18701) (by norm_num : 18701 % 4 = 1))))
  · refine ⟨1, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000053 - (2 ^ 1 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000053 - (2 ^ 1 * 5 ^ 2) ^ 2) + 5 = 61 * (1721 * (22861)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 61) (b := 39343781) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 61) (by norm_num : 61 % 4 = 1)) (ok_mul (a := 1721) (b := 22861) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1721) (by norm_num : 1721 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 22861) (by norm_num : 22861 % 4 = 1))))
  · refine ⟨0, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000054 - (2 ^ 0 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000054 - (2 ^ 0 * 5 ^ 0) ^ 2) + 5 = 41 * (3673 * (15937)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 41) (b := 58536601) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 41) (by norm_num : 41 % 4 = 1)) (ok_mul (a := 3673) (b := 15937) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 3673) (by norm_num : 3673 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 15937) (by norm_num : 15937 % 4 = 1))))
  · refine ⟨2, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000055 - (2 ^ 2 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000055 - (2 ^ 2 * 5 ^ 1) ^ 2) + 5 = 5 * (277 * (1069 * (1621))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 479999173) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 277) (b := 1732849) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 277) (by norm_num : 277 % 4 = 1)) (ok_mul (a := 1069) (b := 1621) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1069) (by norm_num : 1069 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 1621) (by norm_num : 1621 % 4 = 1)))))
  · refine ⟨7, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000056 - (2 ^ 7 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000056 - (2 ^ 7 * 5 ^ 2) ^ 2) + 5 = 13 * (5813 * (30133)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 13) (b := 175163129) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 13) (by norm_num : 13 % 4 = 1)) (ok_mul (a := 5813) (b := 30133) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5813) (by norm_num : 5813 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 30133) (by norm_num : 30133 % 4 = 1))))
  · refine ⟨1, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000057 - (2 ^ 1 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000057 - (2 ^ 1 * 5 ^ 0) ^ 2) + 5 = 41 * (3673 * (15937)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 41) (b := 58536601) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 41) (by norm_num : 41 % 4 = 1)) (ok_mul (a := 3673) (b := 15937) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 3673) (by norm_num : 3673 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 15937) (by norm_num : 15937 % 4 = 1))))
  · refine ⟨3, 4, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000058 - (2 ^ 3 * 5 ^ 4) ^ 2) + 5)
    have hfac : 12 * (200000058 - (2 ^ 3 * 5 ^ 4) ^ 2) + 5 = 17 * (61 * (113 * (17921))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 17) (b := 123529453) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 17) (by norm_num : 17 % 4 = 1)) (ok_mul (a := 61) (b := 2025073) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 61) (by norm_num : 61 % 4 = 1)) (ok_mul (a := 113) (b := 17921) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 113) (by norm_num : 113 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 17921) (by norm_num : 17921 % 4 = 1)))))
  · refine ⟨11, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000059 - (2 ^ 11 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000059 - (2 ^ 11 * 5 ^ 0) ^ 2) + 5 = 5 * (61 * (157 * (49069))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 469933813) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 61) (b := 7703833) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 61) (by norm_num : 61 % 4 = 1)) (ok_mul (a := 157) (b := 49069) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 157) (by norm_num : 157 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 49069) (by norm_num : 49069 % 4 = 1)))))
  · omega

private theorem block_200000061_200000080 (n : ℕ) (hlo : 200000061 ≤ n) (hhi : n ≤ 200000080) (h25 : n % 25 ≠ 10) :
    ∃ a b : ℕ, let s := (2 ^ a * 5 ^ b) ^ 2; s ≤ n ∧ let m := 12 * (n - s) + 5; ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m) := by
  interval_cases n
  · refine ⟨2, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000061 - (2 ^ 2 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000061 - (2 ^ 2 * 5 ^ 2) ^ 2) + 5 = 353 * (521 * (13049)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 353) (b := 6798529) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 353) (by norm_num : 353 % 4 = 1)) (ok_mul (a := 521) (b := 13049) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 521) (by norm_num : 521 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 13049) (by norm_num : 13049 % 4 = 1))))
  · refine ⟨0, 3, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000062 - (2 ^ 0 * 5 ^ 3) ^ 2) + 5)
    have hfac : 12 * (200000062 - (2 ^ 0 * 5 ^ 3) ^ 2) + 5 = 29 * (421 * (196561)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 29) (b := 82752181) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 29) (by norm_num : 29 % 4 = 1)) (ok_mul (a := 421) (b := 196561) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 421) (by norm_num : 421 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 196561) (by norm_num : 196561 % 4 = 1))))
  · refine ⟨9, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000063 - (2 ^ 9 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000063 - (2 ^ 9 * 5 ^ 2) ^ 2) + 5 = 4673 * (92857) := by norm_num
    rw [hfac]; exact (ok_mul (a := 4673) (b := 92857) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 4673) (by norm_num : 4673 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 92857) (by norm_num : 92857 % 4 = 1)))
  · refine ⟨5, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000064 - (2 ^ 5 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000064 - (2 ^ 5 * 5 ^ 1) ^ 2) + 5 = 97 * (1993 * (12413)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 97) (b := 24739109) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 97) (by norm_num : 97 % 4 = 1)) (ok_mul (a := 1993) (b := 12413) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1993) (by norm_num : 1993 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 12413) (by norm_num : 12413 % 4 = 1))))
  · refine ⟨2, 4, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000065 - (2 ^ 2 * 5 ^ 4) ^ 2) + 5)
    have hfac : 12 * (200000065 - (2 ^ 2 * 5 ^ 4) ^ 2) + 5 = 5 * (12161 * (38237)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 465000157) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 12161) (b := 38237) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 12161) (by norm_num : 12161 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 38237) (by norm_num : 38237 % 4 = 1))))
  · refine ⟨4, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000066 - (2 ^ 4 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000066 - (2 ^ 4 * 5 ^ 0) ^ 2) + 5 = 5 * (5 * (61 * (541 * (2909)))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 479999545) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 5) (b := 95999909) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 61) (b := 1573769) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 61) (by norm_num : 61 % 4 = 1)) (ok_mul (a := 541) (b := 2909) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 541) (by norm_num : 541 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 2909) (by norm_num : 2909 % 4 = 1))))))
  · refine ⟨7, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000067 - (2 ^ 7 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000067 - (2 ^ 7 * 5 ^ 2) ^ 2) + 5 = 389 * (1153 * (5077)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 389) (b := 5853781) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 389) (by norm_num : 389 % 4 = 1)) (ok_mul (a := 1153) (b := 5077) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1153) (by norm_num : 1153 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 5077) (by norm_num : 5077 % 4 = 1))))
  · refine ⟨12, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000068 - (2 ^ 12 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000068 - (2 ^ 12 * 5 ^ 0) ^ 2) + 5 = 137 * (641 * (25037)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 137) (b := 16048717) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 137) (by norm_num : 137 % 4 = 1)) (ok_mul (a := 641) (b := 25037) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 641) (by norm_num : 641 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 25037) (by norm_num : 25037 % 4 = 1))))
  · refine ⟨2, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000069 - (2 ^ 2 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000069 - (2 ^ 2 * 5 ^ 0) ^ 2) + 5 = 41 * (3673 * (15937)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 41) (b := 58536601) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 41) (by norm_num : 41 % 4 = 1)) (ok_mul (a := 3673) (b := 15937) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 3673) (by norm_num : 3673 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 15937) (by norm_num : 15937 % 4 = 1))))
  · refine ⟨4, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000070 - (2 ^ 4 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000070 - (2 ^ 4 * 5 ^ 1) ^ 2) + 5 = 5 * (97 * (937 * (5281))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 479984809) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 97) (b := 4948297) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 97) (by norm_num : 97 % 4 = 1)) (ok_mul (a := 937) (b := 5281) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 937) (by norm_num : 937 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 5281) (by norm_num : 5281 % 4 = 1)))))
  · refine ⟨4, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000071 - (2 ^ 4 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000071 - (2 ^ 4 * 5 ^ 1) ^ 2) + 5 = 313 * (673 * (11393)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 313) (b := 7667489) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 313) (by norm_num : 313 % 4 = 1)) (ok_mul (a := 673) (b := 11393) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 673) (by norm_num : 673 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 11393) (by norm_num : 11393 % 4 = 1))))
  · refine ⟨0, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000072 - (2 ^ 0 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000072 - (2 ^ 0 * 5 ^ 2) ^ 2) + 5 = 317 * (1217 * (6221)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 317) (b := 7570957) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 317) (by norm_num : 317 % 4 = 1)) (ok_mul (a := 1217) (b := 6221) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1217) (by norm_num : 1217 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 6221) (by norm_num : 6221 % 4 = 1))))
  · refine ⟨3, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000073 - (2 ^ 3 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000073 - (2 ^ 3 * 5 ^ 1) ^ 2) + 5 = 17 * (29 * (761 * (6397))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 17) (b := 141175393) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 17) (by norm_num : 17 % 4 = 1)) (ok_mul (a := 29) (b := 4868117) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 29) (by norm_num : 29 % 4 = 1)) (ok_mul (a := 761) (b := 6397) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 761) (by norm_num : 761 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 6397) (by norm_num : 6397 % 4 = 1)))))
  · refine ⟨3, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000074 - (2 ^ 3 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000074 - (2 ^ 3 * 5 ^ 0) ^ 2) + 5 = 5 * (5 * (5 * (29 * (157 * (4217))))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 480000025) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 5) (b := 96000005) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 5) (b := 19200001) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 29) (b := 662069) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 29) (by norm_num : 29 % 4 = 1)) (ok_mul (a := 157) (b := 4217) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 157) (by norm_num : 157 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 4217) (by norm_num : 4217 % 4 = 1)))))))
  · refine ⟨1, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000075 - (2 ^ 1 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000075 - (2 ^ 1 * 5 ^ 1) ^ 2) + 5 = 5 * (97 * (241 * (20533))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 479999941) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 97) (b := 4948453) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 97) (by norm_num : 97 % 4 = 1)) (ok_mul (a := 241) (b := 20533) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 241) (by norm_num : 241 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 20533) (by norm_num : 20533 % 4 = 1)))))
  · refine ⟨0, 5, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000076 - (2 ^ 0 * 5 ^ 5) ^ 2) + 5)
    have hfac : 12 * (200000076 - (2 ^ 0 * 5 ^ 5) ^ 2) + 5 = 2141 * (1066237) := by norm_num
    rw [hfac]; exact (ok_mul (a := 2141) (b := 1066237) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 2141) (by norm_num : 2141 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 1066237) (by norm_num : 1066237 % 4 = 1)))
  · refine ⟨3, 3, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000077 - (2 ^ 3 * 5 ^ 3) ^ 2) + 5)
    have hfac : 12 * (200000077 - (2 ^ 3 * 5 ^ 3) ^ 2) + 5 = 157 * (2017 * (7541)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 157) (b := 15210197) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 157) (by norm_num : 157 % 4 = 1)) (ok_mul (a := 2017) (b := 7541) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 2017) (by norm_num : 2017 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 7541) (by norm_num : 7541 % 4 = 1))))
  · refine ⟨0, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000078 - (2 ^ 0 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000078 - (2 ^ 0 * 5 ^ 1) ^ 2) + 5 = 41 * (3673 * (15937)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 41) (b := 58536601) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 41) (by norm_num : 41 % 4 = 1)) (ok_mul (a := 3673) (b := 15937) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 3673) (by norm_num : 3673 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 15937) (by norm_num : 15937 % 4 = 1))))
  · refine ⟨5, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000079 - (2 ^ 5 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000079 - (2 ^ 5 * 5 ^ 0) ^ 2) + 5 = 5 * (53 * (673 * (13457))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 479997733) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 53) (b := 9056561) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 53) (by norm_num : 53 % 4 = 1)) (ok_mul (a := 673) (b := 13457) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 673) (by norm_num : 673 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 13457) (by norm_num : 13457 % 4 = 1)))))
  · refine ⟨3, 4, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000080 - (2 ^ 3 * 5 ^ 4) ^ 2) + 5)
    have hfac : 12 * (200000080 - (2 ^ 3 * 5 ^ 4) ^ 2) + 5 = 5 * (8689 * (48337)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 420000193) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 8689) (b := 48337) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 8689) (by norm_num : 8689 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 48337) (by norm_num : 48337 % 4 = 1))))

private theorem block_200000081_200000100 (n : ℕ) (hlo : 200000081 ≤ n) (hhi : n ≤ 200000100) (h25 : n % 25 ≠ 10) :
    ∃ a b : ℕ, let s := (2 ^ a * 5 ^ b) ^ 2; s ≤ n ∧ let m := 12 * (n - s) + 5; ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m) := by
  interval_cases n
  · refine ⟨7, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000081 - (2 ^ 7 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000081 - (2 ^ 7 * 5 ^ 2) ^ 2) + 5 = 29 * (137 * (173 * (3313))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 29) (b := 78521413) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 29) (by norm_num : 29 % 4 = 1)) (ok_mul (a := 137) (b := 573149) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 137) (by norm_num : 137 % 4 = 1)) (ok_mul (a := 173) (b := 3313) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 173) (by norm_num : 173 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 3313) (by norm_num : 3313 % 4 = 1)))))
  · refine ⟨1, 4, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000082 - (2 ^ 1 * 5 ^ 4) ^ 2) + 5)
    have hfac : 12 * (200000082 - (2 ^ 1 * 5 ^ 4) ^ 2) + 5 = 13 * (2789 * (65677)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 13) (b := 183173153) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 13) (by norm_num : 13 % 4 = 1)) (ok_mul (a := 2789) (b := 65677) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 2789) (by norm_num : 2789 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 65677) (by norm_num : 65677 % 4 = 1))))
  · refine ⟨9, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000083 - (2 ^ 9 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000083 - (2 ^ 9 * 5 ^ 2) ^ 2) + 5 = 13297 * (32633) := by norm_num
    rw [hfac]; exact (ok_mul (a := 13297) (b := 32633) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 13297) (by norm_num : 13297 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 32633) (by norm_num : 32633 % 4 = 1)))
  · refine ⟨1, 3, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000084 - (2 ^ 1 * 5 ^ 3) ^ 2) + 5)
    have hfac : 12 * (200000084 - (2 ^ 1 * 5 ^ 3) ^ 2) + 5 = 853 * (1489 * (1889)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 853) (b := 2812721) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 853) (by norm_num : 853 % 4 = 1)) (ok_mul (a := 1489) (b := 1889) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1489) (by norm_num : 1489 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 1889) (by norm_num : 1889 % 4 = 1))))
  · omega
  · refine ⟨0, 5, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000086 - (2 ^ 0 * 5 ^ 5) ^ 2) + 5)
    have hfac : 12 * (200000086 - (2 ^ 0 * 5 ^ 5) ^ 2) + 5 = 349 * (1249 * (5237)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 349) (b := 6541013) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 349) (by norm_num : 349 % 4 = 1)) (ok_mul (a := 1249) (b := 5237) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1249) (by norm_num : 1249 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 5237) (by norm_num : 5237 % 4 = 1))))
  · refine ⟨2, 5, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000087 - (2 ^ 2 * 5 ^ 5) ^ 2) + 5)
    have hfac : 12 * (200000087 - (2 ^ 2 * 5 ^ 5) ^ 2) + 5 = 229 * (349 * (6569)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 229) (b := 2292581) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 229) (by norm_num : 229 % 4 = 1)) (ok_mul (a := 349) (b := 6569) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 349) (by norm_num : 349 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 6569) (by norm_num : 6569 % 4 = 1))))
  · refine ⟨0, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000088 - (2 ^ 0 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000088 - (2 ^ 0 * 5 ^ 0) ^ 2) + 5 = 281 * (613 * (13933)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 281) (b := 8540929) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 281) (by norm_num : 281 % 4 = 1)) (ok_mul (a := 613) (b := 13933) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 613) (by norm_num : 613 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 13933) (by norm_num : 13933 % 4 = 1))))
  · refine ⟨6, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000089 - (2 ^ 6 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000089 - (2 ^ 6 * 5 ^ 1) ^ 2) + 5 = 197 * (1429 * (8521)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 197) (b := 12176509) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 197) (by norm_num : 197 % 4 = 1)) (ok_mul (a := 1429) (b := 8521) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1429) (by norm_num : 1429 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 8521) (by norm_num : 8521 % 4 = 1))))
  · refine ⟨1, 5, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000090 - (2 ^ 1 * 5 ^ 5) ^ 2) + 5)
    have hfac : 12 * (200000090 - (2 ^ 1 * 5 ^ 5) ^ 2) + 5 = 5 * (17 * (29 * (41 * (97 * (197))))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 386250217) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 17) (b := 22720601) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 17) (by norm_num : 17 % 4 = 1)) (ok_mul (a := 29) (b := 783469) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 29) (by norm_num : 29 % 4 = 1)) (ok_mul (a := 41) (b := 19109) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 41) (by norm_num : 41 % 4 = 1)) (ok_mul (a := 97) (b := 197) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 97) (by norm_num : 97 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 197) (by norm_num : 197 % 4 = 1)))))))
  · refine ⟨1, 0, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000091 - (2 ^ 1 * 5 ^ 0) ^ 2) + 5)
    have hfac : 12 * (200000091 - (2 ^ 1 * 5 ^ 0) ^ 2) + 5 = 281 * (613 * (13933)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 281) (b := 8540929) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 281) (by norm_num : 281 % 4 = 1)) (ok_mul (a := 613) (b := 13933) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 613) (by norm_num : 613 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 13933) (by norm_num : 13933 % 4 = 1))))
  · refine ⟨3, 3, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000092 - (2 ^ 3 * 5 ^ 3) ^ 2) + 5)
    have hfac : 12 * (200000092 - (2 ^ 3 * 5 ^ 3) ^ 2) + 5 = 13 * (13241 * (13873)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 13) (b := 183692393) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 13) (by norm_num : 13 % 4 = 1)) (ok_mul (a := 13241) (b := 13873) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 13241) (by norm_num : 13241 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 13873) (by norm_num : 13873 % 4 = 1))))
  · refine ⟨6, 3, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000093 - (2 ^ 6 * 5 ^ 3) ^ 2) + 5)
    have hfac : 12 * (200000093 - (2 ^ 6 * 5 ^ 3) ^ 2) + 5 = 36013 * (45317) := by norm_num
    rw [hfac]; exact (ok_mul (a := 36013) (b := 45317) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 36013) (by norm_num : 36013 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 45317) (by norm_num : 45317 % 4 = 1)))
  · refine ⟨2, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000094 - (2 ^ 2 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000094 - (2 ^ 2 * 5 ^ 2) ^ 2) + 5 = 13 * (241 * (337 * (2273))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 13) (b := 184606241) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 13) (by norm_num : 13 % 4 = 1)) (ok_mul (a := 241) (b := 766001) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 241) (by norm_num : 241 % 4 = 1)) (ok_mul (a := 337) (b := 2273) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 337) (by norm_num : 337 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 2273) (by norm_num : 2273 % 4 = 1)))))
  · refine ⟨1, 5, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000095 - (2 ^ 1 * 5 ^ 5) ^ 2) + 5)
    have hfac : 12 * (200000095 - (2 ^ 1 * 5 ^ 5) ^ 2) + 5 = 5 * (7457 * (51797)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 386250229) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 7457) (b := 51797) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 7457) (by norm_num : 7457 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 51797) (by norm_num : 51797 % 4 = 1))))
  · refine ⟨6, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000096 - (2 ^ 6 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000096 - (2 ^ 6 * 5 ^ 2) ^ 2) + 5 = 1201 * (1217 * (1621)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 1201) (b := 1972757) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1201) (by norm_num : 1201 % 4 = 1)) (ok_mul (a := 1217) (b := 1621) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 1217) (by norm_num : 1217 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 1621) (by norm_num : 1621 % 4 = 1))))
  · refine ⟨2, 1, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000097 - (2 ^ 2 * 5 ^ 1) ^ 2) + 5)
    have hfac : 12 * (200000097 - (2 ^ 2 * 5 ^ 1) ^ 2) + 5 = 17 * (3797 * (37181)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 17) (b := 141176257) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 17) (by norm_num : 17 % 4 = 1)) (ok_mul (a := 3797) (b := 37181) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 3797) (by norm_num : 3797 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 37181) (by norm_num : 37181 % 4 = 1))))
  · refine ⟨3, 2, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000098 - (2 ^ 3 * 5 ^ 2) ^ 2) + 5)
    have hfac : 12 * (200000098 - (2 ^ 3 * 5 ^ 2) ^ 2) + 5 = 149 * (4013 * (4013)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 149) (b := 16104169) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 149) (by norm_num : 149 % 4 = 1)) (ok_mul (a := 4013) (b := 4013) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 4013) (by norm_num : 4013 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 4013) (by norm_num : 4013 % 4 = 1))))
  · refine ⟨1, 3, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000099 - (2 ^ 1 * 5 ^ 3) ^ 2) + 5)
    have hfac : 12 * (200000099 - (2 ^ 1 * 5 ^ 3) ^ 2) + 5 = 149 * (929 * (17333)) := by norm_num
    rw [hfac]; exact (ok_mul (a := 149) (b := 16102357) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 149) (by norm_num : 149 % 4 = 1)) (ok_mul (a := 929) (b := 17333) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 929) (by norm_num : 929 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 17333) (by norm_num : 17333 % 4 = 1))))
  · refine ⟨1, 5, by norm_num, ?_⟩
    show NoThreeModFour (12 * (200000100 - (2 ^ 1 * 5 ^ 5) ^ 2) + 5)
    have hfac : 12 * (200000100 - (2 ^ 1 * 5 ^ 5) ^ 2) + 5 = 5 * (13 * (3581 * (8297))) := by norm_num
    rw [hfac]; exact (ok_mul (a := 5) (b := 386250241) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 5) (by norm_num : 5 % 4 = 1)) (ok_mul (a := 13) (b := 29711557) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 13) (by norm_num : 13 % 4 = 1)) (ok_mul (a := 3581) (b := 8297) (by norm_num) (by norm_num) (ok_prime (by norm_num : Nat.Prime 3581) (by norm_num : 3581 % 4 = 1)) (ok_prime (by norm_num : Nat.Prime 8297) (by norm_num : 8297 % 4 = 1)))))

def H1 : Prop := ∀ n : ℕ, 200000000 < n → n ≤ 200000100 → n % 25 ≠ 10 →
  ∃ a b : ℕ, let s := (2 ^ a * 5 ^ b) ^ 2
    s ≤ n ∧ let m := 12 * (n - s) + 5
      ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m)

def H2 : Prop := ∀ n : ℕ, 200000100 < n → n % 25 ≠ 10 →
  ∃ a b : ℕ, let s := (2 ^ a * 5 ^ b) ^ 2
    s ≤ n ∧ let m := 12 * (n - s) + 5
      ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m)

theorem H1_holds : H1 := by
  intro n hlo hhi h25
  have h1 : 200000001 ≤ n := by omega
  rcases Nat.lt_or_ge n 200000021 with h200000021 | h200000021
  · exact block_200000001_200000020 n h1 (Nat.lt_succ_iff.mp h200000021) h25
  rcases Nat.lt_or_ge n 200000041 with h200000041 | h200000041
  · exact block_200000021_200000040 n h200000021 (Nat.lt_succ_iff.mp h200000041) h25
  rcases Nat.lt_or_ge n 200000061 with h200000061 | h200000061
  · exact block_200000041_200000060 n h200000041 (Nat.lt_succ_iff.mp h200000061) h25
  rcases Nat.lt_or_ge n 200000081 with h200000081 | h200000081
  · exact block_200000061_200000080 n h200000061 (Nat.lt_succ_iff.mp h200000081) h25
  exact block_200000081_200000100 n h200000081 hhi h25

theorem main : H1 → H2 → OMA.R_oeis_a308662_R2.H2 := by
  intro h1 h2 n hlo h25
  rcases Nat.lt_or_ge 200000100 n with h | h
  · exact h2 n h h25
  · exact h1 n hlo h h25

end OMA.R_oeis_a308662_R2_H2_R1
