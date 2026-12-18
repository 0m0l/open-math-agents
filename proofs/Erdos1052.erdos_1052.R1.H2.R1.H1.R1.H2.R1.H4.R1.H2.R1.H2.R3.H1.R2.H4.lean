import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2
-- uses note #298766
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R3.H1.R2.H4: the class padicValNat 2 n = 14 (mod 16) is empty, so any bound holds.
-- Proof (note 298766): with a = 4k + 2 and v = 2^k - 1, 2^a + 1 = (2v^2 + 2v + 1) (2v^2 + 6v + 5).
-- In the class a = 14 (mod 16) one of the two factors is 2 (mod 3) and prime to 5 (and to 11,
-- as both are sums of two coprime squares and 11 = 3 mod 4), so it has a prime divisor c = 2 (mod 3);
-- c is a simple prime of n, and since 5 divides 2^a + 1 the prime 3 already has the supplier 5, so c = 5,
-- a contradiction.
namespace OMA.P_Erdos1052_aurif_R1H2R1H2R3H1R2H4
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts five_dvd_two_pow_add_one prime_dvd_prime_pow exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
/-- The Aurifeuillean identity 4 u^4 + 1 = (2u^2 - 2u + 1)(2u^2 + 2u + 1), with u = v + 1. -/
theorem aurif_identity (v : ℕ) :
    4 * (v + 1) ^ 4 + 1 = (2 * v * v + 2 * v + 1) * (2 * v * v + 6 * v + 5) := by
  ring
theorem two_pow_four_mul_add_two (k : ℕ) : 2 ^ (4 * k + 2) = 4 * (2 ^ k) ^ 4 := by
  ring
/-- The minus factor is never divisible by 11 (it is v^2 + (v+1)^2 and -1 is not a square mod 11). -/
theorem not_z_dvd_minus (v : ℕ) : ¬ 11 ∣ 2 * v * v + 2 * v + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h'
  generalize (v : ZMod 11) = x at h'
  revert x; decide
/-- The plus factor is never divisible by 11 (it is (v+1)^2 + (v+2)^2). -/
theorem not_z_dvd_plus (v : ℕ) : ¬ 11 ∣ 2 * v * v + 6 * v + 5 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h'
  generalize (v : ZMod 11) = x at h'
  revert x; decide
/-- With k = 2 (mod 4) the plus factor is 11 (mod 15), so 2 (mod 3) and prime to 5. -/
theorem plus_mod_fifteen (k v : ℕ) (hk : k % 4 = 2) (hv : 2 ^ k = v + 1) :
    (2 * v * v + 6 * v + 5) % 15 = 11 := by
  have h15 : 2 ^ k % 15 = 4 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j + 2 := ⟨k / 4, by omega⟩
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hv15 : v % 15 = 3 := by omega
  obtain ⟨t, rfl⟩ : ∃ t, v = 15 * t + 3 := ⟨v / 15, by omega⟩
  have e : 2 * (15 * t + 3) * (15 * t + 3) + 6 * (15 * t + 3) + 5
      = 11 + 15 * (30 * t * t + 18 * t + 2) := by ring
  rw [e, Nat.add_mul_mod_self_left]
/-- With k = 3 (mod 4) the minus factor is 8 (mod 15), so 2 (mod 3) and prime to 5. -/
theorem minus_mod_fifteen (k v : ℕ) (hk : k % 4 = 3) (hv : 2 ^ k = v + 1) :
    (2 * v * v + 2 * v + 1) % 15 = 8 := by
  have h15 : 2 ^ k % 15 = 8 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j + 3 := ⟨k / 4, by omega⟩
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hv15 : v % 15 = 7 := by omega
  obtain ⟨t, rfl⟩ : ∃ t, v = 15 * t + 7 := ⟨v / 15, by omega⟩
  have e : 2 * (15 * t + 7) * (15 * t + 7) + 2 * (15 * t + 7) + 1
      = 8 + 15 * (30 * t * t + 30 * t + 7) := by ring
  rw [e, Nat.add_mul_mod_self_left]
/-- A factor F of 2^a + 1 with F = 2 (mod 3), 11 not dividing F and 5 not dividing F
contradicts the uniqueness of the supplier of 3. -/
theorem no_bad_factor {n F : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11)
    (hm : padicValNat 2 n % 4 = 2) (hF : F ∣ 2 ^ padicValNat 2 n + 1)
    (hF3 : F % 3 = 2) (hFz : ¬ 11 ∣ F) (hF5 : ¬ 5 ∣ F) : False := by
  classical
  obtain ⟨hzn, hsimp⟩ := simple_of_unique_repeated hn.2.ne' hu
  have hzf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzf (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨_, seed, uniq, _, _, _, _, _⟩ := facts hP (prime_dvd_prime_pow (z := 11) (by decide)) E
  have h5P := seed 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one hm)
  obtain ⟨c, hc, hcF, hc3⟩ := exists_prime_mod3 F hF3
  have hc2 : c ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ padicValNat 2 n + 1 := hcF.trans hF
    have h2' : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    omega
  have hcz : c ∉ ({11} : Finset ℕ) := fun h => by
    rw [Finset.mem_singleton.mp h] at hcF
    exact hFz hcF
  have hcP := seed c hc hc2 hcz (hcF.trans hF)
  have hc5 : c = 5 := uniq 3 (by decide) (by decide) (by decide) c hcP 5 h5P
    (by omega) (by decide)
  exact hF5 (hc5 ▸ hcF)
/-- The classes a = 10 and a = 14 (mod 16) of a = padicValNat 2 n are impossible. -/
theorem no_class_ten_fourteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11)
    (hm : padicValNat 2 n % 4 = 2)
    (h16 : padicValNat 2 n % 16 = 10 ∨ padicValNat 2 n % 16 = 14) : False := by
  obtain ⟨k, hk⟩ : ∃ k, padicValNat 2 n = 4 * k + 2 := ⟨padicValNat 2 n / 4, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, 2 ^ k = v + 1 := ⟨2 ^ k - 1, (Nat.sub_add_cancel (Nat.two_pow_pos k)).symm⟩
  have hfac : 2 ^ padicValNat 2 n + 1 = (2 * v * v + 2 * v + 1) * (2 * v * v + 6 * v + 5) := by
    rw [hk, two_pow_four_mul_add_two, hv, aurif_identity]
  rcases h16 with h16 | h16
  · have hM := plus_mod_fifteen k v (by omega) hv
    exact no_bad_factor hn hu hm (F := 2 * v * v + 6 * v + 5)
      (by simp [hfac]) (by omega) (not_z_dvd_plus v) (by omega)
  · have hM := minus_mod_fifteen k v (by omega) hv
    exact no_bad_factor hn hu hm (F := 2 * v * v + 2 * v + 1)
      (by simp [hfac]) (by omega) (not_z_dvd_minus v) (by omega)
end OMA.P_Erdos1052_aurif_R1H2R1H2R3H1R2H4
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2.H4 := by
  refine ⟨0, ?_⟩
  intro n hn hu _ _ hm _ _ _ _ _ _ _ _ h16 _
  exact (OMA.P_Erdos1052_aurif_R1H2R1H2R3H1R2H4.no_class_ten_fourteen hn hu hm (Or.inr h16)).elim