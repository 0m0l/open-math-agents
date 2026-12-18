import OMAStatements.S_oeis_a262375

open OMA.S_oeis_a262375

theorem pa : Nat.Prime 61651424911 :=
  lucas_primality _ 3 (by reduce_mod_char) fun q hq hd => by
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff (L := [2, 3, 5, 9181, 223837]) hq.prime).1 hd
    fin_cases hr <;> rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hqr] <;>
      reduce_mod_char <;> decide

theorem pb : Nat.Prime 1006381284177809 :=
  lucas_primality _ 3 (by reduce_mod_char) fun q hq hd => by
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff
      (L := [2, 2, 2, 2, 7, 11, 47, 157, 8219, 13469]) hq.prime).1 hd
    fin_cases hr <;> rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hqr] <;>
      reduce_mod_char <;> decide

theorem tb : ∀ k : Fin 25, ∃ d ∈ [3, 5, 7, 17, 19, 23, 29, 43, 47, 59, 61, 71, 73, 409, 479, 569,
    1249, 2879, 4993, 50207, 455999, 1562713, 14515199, 159667199],
    d ≤ 61651424911 ∧ d ∣ value k := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a262375.main) := fun h => by
  have e : value 25 = 61651424911 * 1006381284177809 := by decide +kernel
  have hm := Nat.minFac_prime (n := value 25) (by rw [e]; norm_num)
  have hd := Nat.minFac_dvd (value 25)
  rw [e] at hm hd
  have hg : 61651424911 ≤ (value 25).minFac := by
    rw [e]
    rcases (Nat.Prime.dvd_mul hm).1 hd with h1 | h1 <;>
      rw [(Nat.prime_dvd_prime_iff_eq hm (by first | exact pa | exact pb)).1 h1] <;> norm_num
  have := (h 25).1 fun k hk => by
    obtain ⟨d, hd, h3, h4⟩ := tb ⟨k, hk⟩
    exact ((Nat.minFac_le_of_dvd (by fin_cases hd <;> norm_num) h4).trans h3).trans hg
  rw [e] at this
  exact Nat.not_prime_mul (by norm_num) (by norm_num) this
