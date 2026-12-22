import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2
-- Credit: @Deldor14
/-!
The divisor 179130288069377 of 23^128 + 1 was located with FactorDB.
The successors of 5 and the certified divisor both supply a factor of 3,
contrary to uniqueness in the unitary balance.
We use the parent's Lucas certificate pattern and the balance lemmas of @adammcarter and @dguera.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1 (natCast_ne_one_zmod dvd_one_add_pow_of_eq)

set_option maxHeartbeats 1700000 in
private theorem primeSeed23 : Nat.Prime 179130288069377 := by
  refine lucas_primality 179130288069377 (3 : ZMod 179130288069377) ?_ (fun r hr hd => ?_)
  · rw [show 179130288069377 - 1 = 179130288069376 from by norm_num]; reduce_mod_char
  · have hfac : 179130288069377 - 1 = [2 ^ 8, 7 ^ 1, 3313 ^ 1, 3919 ^ 1, 7699 ^ 1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (179130288069377 - 1) / 2 = 89565144034688 from by norm_num]
      have h2 : (3 : ZMod 179130288069377) ^ 89565144034688 = ((179130288069376 : ℕ) : ZMod 179130288069377) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (179130288069377 - 1) / 7 = 25590041152768 from by norm_num]
      have h2 : (3 : ZMod 179130288069377) ^ 25590041152768 = ((93911009659744 : ℕ) : ZMod 179130288069377) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (179130288069377 - 1) / 3313 = 54068906752 from by norm_num]
      have h2 : (3 : ZMod 179130288069377) ^ 54068906752 = ((163548059847628 : ℕ) : ZMod 179130288069377) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (179130288069377 - 1) / 3919 = 45708162304 from by norm_num]
      have h2 : (3 : ZMod 179130288069377) ^ 45708162304 = ((114123588019386 : ℕ) : ZMod 179130288069377) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (179130288069377 - 1) / 7699 = 23266695424 from by norm_num]
      have h2 : (3 : ZMod 179130288069377) ^ 23266695424 = ((143540878972498 : ℕ) : ZMod 179130288069377) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hs he _ _ ha _ _ _ _
  exfalso
  obtain ⟨h23, hSimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have h23P : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h23, hn.2.ne'⟩
  obtain ⟨hP, hE⟩ := kernel_balance_one hn h23P (by decide) hSimple
  obtain ⟨_, hRoot2, hUnique, _, _, _, hSeed, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := n.factorization 23) (by decide : Nat.Prime 23)) hE
  have hd := dvd_one_add_pow_of_eq (q := 179130288069377) (b := 23) (d := 128) (by norm_num)
    (by push_cast; reduce_mod_char) he
  have hq := hSeed 179130288069377 primeSeed23 (by decide) (by decide) hd
  have h5 := hRoot2 5 (by norm_num) (by decide) (by decide) (five_dvd_two_pow_add_one ha)
  exact (by decide : (179130288069377 : ℕ) ≠ 5)
    (hUnique 3 (by norm_num) (by decide) (by decide) 179130288069377 hq 5 h5 (by norm_num) (by norm_num))
