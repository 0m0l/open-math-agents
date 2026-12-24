import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3
-- Credit: @Deldor14
/-!
The divisor 2309192848273921 of 23^256 + 1 was located with FactorDB.
The successors of 103 and the certified divisor both supply a factor of 13,
contrary to uniqueness in the unitary balance.
We use the parent's Lucas certificate pattern and the balance lemmas of @adammcarter and @dguera.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1 (natCast_ne_one_zmod dvd_one_add_pow_of_eq)

set_option maxHeartbeats 1700000 in
private theorem primeSeed23 : Nat.Prime 2309192848273921 := by
  refine lucas_primality 2309192848273921 (17 : ZMod 2309192848273921) ?_ (fun r hr hd => ?_)
  · rw [show 2309192848273921 - 1 = 2309192848273920 from by norm_num]; reduce_mod_char
  · have hfac : 2309192848273921 - 1 = [2 ^ 9, 3 ^ 1, 5 ^ 1, 7 ^ 1, 1297 ^ 1, 1381 ^ 1, 23981 ^ 1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2309192848273921 - 1) / 2 = 1154596424136960 from by norm_num]
      have h2 : (17 : ZMod 2309192848273921) ^ 1154596424136960 = ((2309192848273920 : ℕ) : ZMod 2309192848273921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2309192848273921 - 1) / 3 = 769730949424640 from by norm_num]
      have h2 : (17 : ZMod 2309192848273921) ^ 769730949424640 = ((1252970303825727 : ℕ) : ZMod 2309192848273921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2309192848273921 - 1) / 5 = 461838569654784 from by norm_num]
      have h2 : (17 : ZMod 2309192848273921) ^ 461838569654784 = ((753482528996344 : ℕ) : ZMod 2309192848273921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2309192848273921 - 1) / 7 = 329884692610560 from by norm_num]
      have h2 : (17 : ZMod 2309192848273921) ^ 329884692610560 = ((242280502353059 : ℕ) : ZMod 2309192848273921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2309192848273921 - 1) / 1297 = 1780410831360 from by norm_num]
      have h2 : (17 : ZMod 2309192848273921) ^ 1780410831360 = ((2257337540949039 : ℕ) : ZMod 2309192848273921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2309192848273921 - 1) / 1381 = 1672116472320 from by norm_num]
      have h2 : (17 : ZMod 2309192848273921) ^ 1672116472320 = ((2141201132753451 : ℕ) : ZMod 2309192848273921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2309192848273921 - 1) / 23981 = 96292600320 from by norm_num]
      have h2 : (17 : ZMod 2309192848273921) ^ 96292600320 = ((62279104768663 : ℕ) : ZMod 2309192848273921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n hn hs he _ _ _ hCore _ _ _
  exfalso
  obtain ⟨h23, hSimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have h23P : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h23, hn.2.ne'⟩
  obtain ⟨hP, hE⟩ := kernel_balance_one hn h23P (by decide) hSimple
  have h103 : 103 ∈ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({23} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨by norm_num, hCore 103 (by simp), hn.2.ne'⟩⟩, by simp⟩
  obtain ⟨_, _, hUnique, _, _, _, hSeed, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := n.factorization 23) (by decide : Nat.Prime 23)) hE
  have hd := dvd_one_add_pow_of_eq (q := 2309192848273921) (b := 23) (d := 256) (by norm_num)
    (by push_cast; reduce_mod_char) he
  have hq := hSeed 2309192848273921 primeSeed23 (by decide) (by decide) hd
  exact (by decide : (2309192848273921 : ℕ) ≠ 103)
    (hUnique 13 (by norm_num) (by decide) (by decide) 2309192848273921 hq 103 h103 (by norm_num) (by norm_num))
