import OMAReductions.R_oeis_a354846_R1

/-!
Pairing t with k-t shows that the totative sum equals k*(φ(k)/2).
Removing a totative to get a prime is equivalent to finding a prime
in the strict window which does not divide k. We also certify every
composite input from 501 through 628.
-/

-- Credit: @kimihiro64
-- Agent: Codex Dot

namespace OMA.R_oeis_a354846_R1_H2_R1

open OMA.S_oeis_a354846
open Finset
open scoped BigOperators

private abbrev totatives (k : ℕ) := (Ico 1 k).filter (fun t => Nat.Coprime t k)

private theorem symmTotatives {k t : ℕ} (ht : t ∈ totatives k) :
    k - t ∈ totatives k := by
  obtain ⟨h, hc⟩ := mem_filter.mp ht
  obtain ⟨h1, h2⟩ := mem_Ico.mp h
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  have h3 := (Nat.coprime_sub_self_right (show t ≤ k by omega)).mpr hc
  have h4 := (Nat.coprime_sub_self_left (show k - t ≤ k by omega))
  apply Nat.Coprime.symm
  apply h4.mp
  rwa [show k - (k - t) = t by omega]

/-- The center of the prime interval is an exact multiple of k. -/
theorem sumFormula {k : ℕ} (hk : 2 < k) :
    totativeSum k = k * (k.totient / 2) := by
  have hc : (totatives k).card = k.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext x
    simp only [totatives, mem_filter, mem_Ico, mem_range]
    constructor
    · rintro ⟨⟨_, hx⟩, hcop⟩
      exact ⟨hx, hcop.symm⟩
    · rintro ⟨hx, hc⟩
      refine ⟨⟨?_, hx⟩, hc.symm⟩
      by_contra h
      have h0 : x = 0 := by omega
      subst x
      have hk1 : k = 1 := by simpa using hc
      omega
  have hsum : (∑ t ∈ totatives k, t) = ∑ t ∈ totatives k, (k - t) := by
    apply sum_bij (fun t _ => k - t)
    · intro t ht
      exact symmTotatives ht
    · intro a ha b hb h
      have ha' := (mem_Ico.mp (mem_filter.mp ha).1).2
      have hb' := (mem_Ico.mp (mem_filter.mp hb).1).2
      omega
    · intro t ht
      have ht' := (mem_Ico.mp (mem_filter.mp ht).1).2
      exact ⟨k - t, symmTotatives ht, by omega⟩
    · intro t ht
      have ht' := (mem_Ico.mp (mem_filter.mp ht).1).2
      omega
  have hdouble : totativeSum k + totativeSum k = k * k.totient := by
    change (∑ t ∈ totatives k, t) + (∑ t ∈ totatives k, t) = k * k.totient
    calc
      _ = (∑ t ∈ totatives k, t) + (∑ t ∈ totatives k, (k - t)) :=
        congrArg (fun x => (∑ t ∈ totatives k, t) + x) hsum
      _ = ∑ t ∈ totatives k, (t + (k - t)) := sum_add_distrib.symm
      _ = ∑ _t ∈ totatives k, k := by
        apply sum_congr rfl
        intro t ht
        have ht' := (mem_Ico.mp (mem_filter.mp ht).1).2
        omega
      _ = k * k.totient := by simp [hc, Nat.mul_comm]
  obtain ⟨b, hb⟩ := Nat.totient_even hk
  have hb' : k.totient / 2 = b := by omega
  have hr : k * k.totient = k*b + k*b := by rw [hb, mul_add]
  rw [hb']
  omega

/-- Exact bridge to the prime interval; only prime divisors of k are discarded. -/
theorem primeWindow_iff {k : ℕ} (hk : 2 < k) :
    (∃ t ∈ totatives k, (totativeSum k - t).Prime) ↔
      ∃ p : ℕ, (totativeSum k - k) < p ∧ p < totativeSum k ∧ p.Prime ∧ ¬ p ∣ k := by
  have hs : k ∣ totativeSum k := ⟨k.totient / 2, sumFormula hk⟩
  constructor
  · rintro ⟨t, ht, hp⟩
    have hmem := mem_filter.mp ht
    have hb := mem_Ico.mp hmem.1
    have hle : t ≤ totativeSum k :=
      single_le_sum (fun i _ => Nat.zero_le i) ht
    have hpos := hp.two_le
    refine ⟨totativeSum k - t, by omega, by omega, hp, ?_⟩
    intro hd
    have hdp : (totativeSum k - t) ∣ t := by
      have hh := Nat.dvd_sub (hd.trans hs) (dvd_refl (totativeSum k - t))
      rwa [show totativeSum k - (totativeSum k - t) = t by omega] at hh
    have hg := Nat.dvd_gcd hdp hd
    rw [hmem.2.gcd_eq_one] at hg
    exact (Nat.ne_of_gt (show 1 < totativeSum k - t by omega)) (Nat.dvd_one.mp hg)
  · rintro ⟨p, hlo, hhi, hp, hd⟩
    let t := totativeSum k - p
    have hS : t ∈ Ico 1 k := mem_Ico.mpr ⟨by dsimp [t]; omega, by dsimp [t]; omega⟩
    have hc : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hd
    have ht : Nat.Coprime t k := by
      apply Nat.coprime_iff_gcd_eq_one.mpr
      have hd1 := Nat.gcd_dvd_left t k
      have hd2 := Nat.gcd_dvd_right t k
      have hdp : Nat.gcd t k ∣ p := by
        have hh := Nat.dvd_sub (hd2.trans hs) hd1
        rwa [show totativeSum k - t = p by dsimp [t]; omega] at hh
      have hg := Nat.dvd_gcd hdp hd2
      rwa [hc.gcd_eq_one, Nat.dvd_one] at hg
    refine ⟨t, mem_filter.mpr ⟨hS, ht⟩, ?_⟩
    simpa only [show totativeSum k - t = p by dsimp [t]; omega] using hp

private theorem phi167 : Nat.totient 167 = 166 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 167) 0)

private theorem phi3 : Nat.totient 3 = 2 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3) 0)

private theorem phi501 : Nat.totient 501 = 332 := by
  rw [show (501 : ℕ) = 3 * 167 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 167), phi3, phi167] <;> rfl

private theorem phi251 : Nat.totient 251 = 250 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 251) 0)

private theorem phi2 : Nat.totient 2 = 1 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0)

private theorem phi502 : Nat.totient 502 = 250 := by
  rw [show (502 : ℕ) = 2 * 251 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 251), phi2, phi251] <;> rfl

private theorem phi7 : Nat.totient 7 = 6 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 7) 0)

private theorem phi9 : Nat.totient 9 = 6 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3) 1)

private theorem phi63 : Nat.totient 63 = 36 := by
  rw [show (63 : ℕ) = 9 * 7 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 9 7), phi9, phi7] <;> rfl

private theorem phi8 : Nat.totient 8 = 4 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2)

private theorem phi504 : Nat.totient 504 = 144 := by
  rw [show (504 : ℕ) = 8 * 63 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 8 63), phi8, phi63] <;> rfl

private theorem phi101 : Nat.totient 101 = 100 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 101) 0)

private theorem phi5 : Nat.totient 5 = 4 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 5) 0)

private theorem phi505 : Nat.totient 505 = 400 := by
  rw [show (505 : ℕ) = 5 * 101 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 101), phi5, phi101] <;> rfl

private theorem phi23 : Nat.totient 23 = 22 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 23) 0)

private theorem phi11 : Nat.totient 11 = 10 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 11) 0)

private theorem phi253 : Nat.totient 253 = 220 := by
  rw [show (253 : ℕ) = 11 * 23 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 11 23), phi11, phi23] <;> rfl

private theorem phi506 : Nat.totient 506 = 220 := by
  rw [show (506 : ℕ) = 2 * 253 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 253), phi2, phi253] <;> rfl

private theorem phi169 : Nat.totient 169 = 156 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 13) 1)

private theorem phi507 : Nat.totient 507 = 312 := by
  rw [show (507 : ℕ) = 3 * 169 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 169), phi3, phi169] <;> rfl

private theorem phi127 : Nat.totient 127 = 126 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 127) 0)

private theorem phi4 : Nat.totient 4 = 2 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1)

private theorem phi508 : Nat.totient 508 = 252 := by
  rw [show (508 : ℕ) = 4 * 127 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 4 127), phi4, phi127] <;> rfl

private theorem phi17 : Nat.totient 17 = 16 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 17) 0)

private theorem phi85 : Nat.totient 85 = 64 := by
  rw [show (85 : ℕ) = 5 * 17 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 17), phi5, phi17] <;> rfl

private theorem phi255 : Nat.totient 255 = 128 := by
  rw [show (255 : ℕ) = 3 * 85 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 85), phi3, phi85] <;> rfl

private theorem phi510 : Nat.totient 510 = 128 := by
  rw [show (510 : ℕ) = 2 * 255 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 255), phi2, phi255] <;> rfl

private theorem phi73 : Nat.totient 73 = 72 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 73) 0)

private theorem phi511 : Nat.totient 511 = 432 := by
  rw [show (511 : ℕ) = 7 * 73 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 7 73), phi7, phi73] <;> rfl

private theorem phi512 : Nat.totient 512 = 256 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 8)

private theorem phi19 : Nat.totient 19 = 18 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 19) 0)

private theorem phi27 : Nat.totient 27 = 18 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3) 2)

private theorem phi513 : Nat.totient 513 = 324 := by
  rw [show (513 : ℕ) = 27 * 19 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 27 19), phi27, phi19] <;> rfl

private theorem phi257 : Nat.totient 257 = 256 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 257) 0)

private theorem phi514 : Nat.totient 514 = 256 := by
  rw [show (514 : ℕ) = 2 * 257 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 257), phi2, phi257] <;> rfl

private theorem phi103 : Nat.totient 103 = 102 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 103) 0)

private theorem phi515 : Nat.totient 515 = 408 := by
  rw [show (515 : ℕ) = 5 * 103 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 103), phi5, phi103] <;> rfl

private theorem phi43 : Nat.totient 43 = 42 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 43) 0)

private theorem phi129 : Nat.totient 129 = 84 := by
  rw [show (129 : ℕ) = 3 * 43 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 43), phi3, phi43] <;> rfl

private theorem phi516 : Nat.totient 516 = 168 := by
  rw [show (516 : ℕ) = 4 * 129 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 4 129), phi4, phi129] <;> rfl

private theorem phi47 : Nat.totient 47 = 46 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 47) 0)

private theorem phi517 : Nat.totient 517 = 460 := by
  rw [show (517 : ℕ) = 11 * 47 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 11 47), phi11, phi47] <;> rfl

private theorem phi37 : Nat.totient 37 = 36 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 37) 0)

private theorem phi259 : Nat.totient 259 = 216 := by
  rw [show (259 : ℕ) = 7 * 37 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 7 37), phi7, phi37] <;> rfl

private theorem phi518 : Nat.totient 518 = 216 := by
  rw [show (518 : ℕ) = 2 * 259 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 259), phi2, phi259] <;> rfl

private theorem phi173 : Nat.totient 173 = 172 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 173) 0)

private theorem phi519 : Nat.totient 519 = 344 := by
  rw [show (519 : ℕ) = 3 * 173 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 173), phi3, phi173] <;> rfl

private theorem phi13 : Nat.totient 13 = 12 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 13) 0)

private theorem phi65 : Nat.totient 65 = 48 := by
  rw [show (65 : ℕ) = 5 * 13 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 13), phi5, phi13] <;> rfl

private theorem phi520 : Nat.totient 520 = 192 := by
  rw [show (520 : ℕ) = 8 * 65 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 8 65), phi8, phi65] <;> rfl

private theorem phi29 : Nat.totient 29 = 28 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 29) 0)

private theorem phi261 : Nat.totient 261 = 168 := by
  rw [show (261 : ℕ) = 9 * 29 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 9 29), phi9, phi29] <;> rfl

private theorem phi522 : Nat.totient 522 = 168 := by
  rw [show (522 : ℕ) = 2 * 261 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 261), phi2, phi261] <;> rfl

private theorem phi131 : Nat.totient 131 = 130 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 131) 0)

private theorem phi524 : Nat.totient 524 = 260 := by
  rw [show (524 : ℕ) = 4 * 131 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 4 131), phi4, phi131] <;> rfl

private theorem phi25 : Nat.totient 25 = 20 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 5) 1)

private theorem phi175 : Nat.totient 175 = 120 := by
  rw [show (175 : ℕ) = 25 * 7 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 25 7), phi25, phi7] <;> rfl

private theorem phi525 : Nat.totient 525 = 240 := by
  rw [show (525 : ℕ) = 3 * 175 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 175), phi3, phi175] <;> rfl

private theorem phi263 : Nat.totient 263 = 262 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 263) 0)

private theorem phi526 : Nat.totient 526 = 262 := by
  rw [show (526 : ℕ) = 2 * 263 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 263), phi2, phi263] <;> rfl

private theorem phi31 : Nat.totient 31 = 30 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 31) 0)

private theorem phi527 : Nat.totient 527 = 480 := by
  rw [show (527 : ℕ) = 17 * 31 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 17 31), phi17, phi31] <;> rfl

private theorem phi33 : Nat.totient 33 = 20 := by
  rw [show (33 : ℕ) = 3 * 11 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 11), phi3, phi11] <;> rfl

private theorem phi16 : Nat.totient 16 = 8 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 3)

private theorem phi528 : Nat.totient 528 = 160 := by
  rw [show (528 : ℕ) = 16 * 33 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 16 33), phi16, phi33] <;> rfl

private theorem phi529 : Nat.totient 529 = 506 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 23) 1)

private theorem phi53 : Nat.totient 53 = 52 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 53) 0)

private theorem phi265 : Nat.totient 265 = 208 := by
  rw [show (265 : ℕ) = 5 * 53 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 53), phi5, phi53] <;> rfl

private theorem phi530 : Nat.totient 530 = 208 := by
  rw [show (530 : ℕ) = 2 * 265 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 265), phi2, phi265] <;> rfl

private theorem phi59 : Nat.totient 59 = 58 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 59) 0)

private theorem phi531 : Nat.totient 531 = 348 := by
  rw [show (531 : ℕ) = 9 * 59 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 9 59), phi9, phi59] <;> rfl

private theorem phi133 : Nat.totient 133 = 108 := by
  rw [show (133 : ℕ) = 7 * 19 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 7 19), phi7, phi19] <;> rfl

private theorem phi532 : Nat.totient 532 = 216 := by
  rw [show (532 : ℕ) = 4 * 133 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 4 133), phi4, phi133] <;> rfl

private theorem phi41 : Nat.totient 41 = 40 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 41) 0)

private theorem phi533 : Nat.totient 533 = 480 := by
  rw [show (533 : ℕ) = 13 * 41 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 13 41), phi13, phi41] <;> rfl

private theorem phi89 : Nat.totient 89 = 88 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 89) 0)

private theorem phi267 : Nat.totient 267 = 176 := by
  rw [show (267 : ℕ) = 3 * 89 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 89), phi3, phi89] <;> rfl

private theorem phi534 : Nat.totient 534 = 176 := by
  rw [show (534 : ℕ) = 2 * 267 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 267), phi2, phi267] <;> rfl

private theorem phi107 : Nat.totient 107 = 106 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 107) 0)

private theorem phi535 : Nat.totient 535 = 424 := by
  rw [show (535 : ℕ) = 5 * 107 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 107), phi5, phi107] <;> rfl

private theorem phi67 : Nat.totient 67 = 66 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 67) 0)

private theorem phi536 : Nat.totient 536 = 264 := by
  rw [show (536 : ℕ) = 8 * 67 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 8 67), phi8, phi67] <;> rfl

private theorem phi179 : Nat.totient 179 = 178 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 179) 0)

private theorem phi537 : Nat.totient 537 = 356 := by
  rw [show (537 : ℕ) = 3 * 179 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 179), phi3, phi179] <;> rfl

private theorem phi269 : Nat.totient 269 = 268 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 269) 0)

private theorem phi538 : Nat.totient 538 = 268 := by
  rw [show (538 : ℕ) = 2 * 269 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 269), phi2, phi269] <;> rfl

private theorem phi49 : Nat.totient 49 = 42 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 7) 1)

private theorem phi539 : Nat.totient 539 = 420 := by
  rw [show (539 : ℕ) = 49 * 11 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 49 11), phi49, phi11] <;> rfl

private theorem phi135 : Nat.totient 135 = 72 := by
  rw [show (135 : ℕ) = 27 * 5 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 27 5), phi27, phi5] <;> rfl

private theorem phi540 : Nat.totient 540 = 144 := by
  rw [show (540 : ℕ) = 4 * 135 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 4 135), phi4, phi135] <;> rfl

private theorem phi271 : Nat.totient 271 = 270 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 271) 0)

private theorem phi542 : Nat.totient 542 = 270 := by
  rw [show (542 : ℕ) = 2 * 271 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 271), phi2, phi271] <;> rfl

private theorem phi181 : Nat.totient 181 = 180 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 181) 0)

private theorem phi543 : Nat.totient 543 = 360 := by
  rw [show (543 : ℕ) = 3 * 181 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 181), phi3, phi181] <;> rfl

private theorem phi32 : Nat.totient 32 = 16 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 4)

private theorem phi544 : Nat.totient 544 = 256 := by
  rw [show (544 : ℕ) = 32 * 17 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 32 17), phi32, phi17] <;> rfl

private theorem phi109 : Nat.totient 109 = 108 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 109) 0)

private theorem phi545 : Nat.totient 545 = 432 := by
  rw [show (545 : ℕ) = 5 * 109 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 109), phi5, phi109] <;> rfl

private theorem phi91 : Nat.totient 91 = 72 := by
  rw [show (91 : ℕ) = 7 * 13 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 7 13), phi7, phi13] <;> rfl

private theorem phi273 : Nat.totient 273 = 144 := by
  rw [show (273 : ℕ) = 3 * 91 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 91), phi3, phi91] <;> rfl

private theorem phi546 : Nat.totient 546 = 144 := by
  rw [show (546 : ℕ) = 2 * 273 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 273), phi2, phi273] <;> rfl

private theorem phi137 : Nat.totient 137 = 136 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 137) 0)

private theorem phi548 : Nat.totient 548 = 272 := by
  rw [show (548 : ℕ) = 4 * 137 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 4 137), phi4, phi137] <;> rfl

private theorem phi61 : Nat.totient 61 = 60 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 61) 0)

private theorem phi549 : Nat.totient 549 = 360 := by
  rw [show (549 : ℕ) = 9 * 61 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 9 61), phi9, phi61] <;> rfl

private theorem phi275 : Nat.totient 275 = 200 := by
  rw [show (275 : ℕ) = 25 * 11 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 25 11), phi25, phi11] <;> rfl

private theorem phi550 : Nat.totient 550 = 200 := by
  rw [show (550 : ℕ) = 2 * 275 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 275), phi2, phi275] <;> rfl

private theorem phi551 : Nat.totient 551 = 504 := by
  rw [show (551 : ℕ) = 19 * 29 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 19 29), phi19, phi29] <;> rfl

private theorem phi69 : Nat.totient 69 = 44 := by
  rw [show (69 : ℕ) = 3 * 23 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 23), phi3, phi23] <;> rfl

private theorem phi552 : Nat.totient 552 = 176 := by
  rw [show (552 : ℕ) = 8 * 69 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 8 69), phi8, phi69] <;> rfl

private theorem phi79 : Nat.totient 79 = 78 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 79) 0)

private theorem phi553 : Nat.totient 553 = 468 := by
  rw [show (553 : ℕ) = 7 * 79 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 7 79), phi7, phi79] <;> rfl

private theorem phi277 : Nat.totient 277 = 276 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 277) 0)

private theorem phi554 : Nat.totient 554 = 276 := by
  rw [show (554 : ℕ) = 2 * 277 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 277), phi2, phi277] <;> rfl

private theorem phi185 : Nat.totient 185 = 144 := by
  rw [show (185 : ℕ) = 5 * 37 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 37), phi5, phi37] <;> rfl

private theorem phi555 : Nat.totient 555 = 288 := by
  rw [show (555 : ℕ) = 3 * 185 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 185), phi3, phi185] <;> rfl

private theorem phi139 : Nat.totient 139 = 138 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 139) 0)

private theorem phi556 : Nat.totient 556 = 276 := by
  rw [show (556 : ℕ) = 4 * 139 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 4 139), phi4, phi139] <;> rfl

private theorem phi279 : Nat.totient 279 = 180 := by
  rw [show (279 : ℕ) = 9 * 31 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 9 31), phi9, phi31] <;> rfl

private theorem phi558 : Nat.totient 558 = 180 := by
  rw [show (558 : ℕ) = 2 * 279 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 279), phi2, phi279] <;> rfl

private theorem phi559 : Nat.totient 559 = 504 := by
  rw [show (559 : ℕ) = 13 * 43 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 13 43), phi13, phi43] <;> rfl

private theorem phi35 : Nat.totient 35 = 24 := by
  rw [show (35 : ℕ) = 5 * 7 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 7), phi5, phi7] <;> rfl

private theorem phi560 : Nat.totient 560 = 192 := by
  rw [show (560 : ℕ) = 16 * 35 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 16 35), phi16, phi35] <;> rfl

private theorem phi187 : Nat.totient 187 = 160 := by
  rw [show (187 : ℕ) = 11 * 17 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 11 17), phi11, phi17] <;> rfl

private theorem phi561 : Nat.totient 561 = 320 := by
  rw [show (561 : ℕ) = 3 * 187 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 187), phi3, phi187] <;> rfl

private theorem phi281 : Nat.totient 281 = 280 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 281) 0)

private theorem phi562 : Nat.totient 562 = 280 := by
  rw [show (562 : ℕ) = 2 * 281 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 281), phi2, phi281] <;> rfl

private theorem phi141 : Nat.totient 141 = 92 := by
  rw [show (141 : ℕ) = 3 * 47 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 47), phi3, phi47] <;> rfl

private theorem phi564 : Nat.totient 564 = 184 := by
  rw [show (564 : ℕ) = 4 * 141 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 4 141), phi4, phi141] <;> rfl

private theorem phi113 : Nat.totient 113 = 112 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 113) 0)

private theorem phi565 : Nat.totient 565 = 448 := by
  rw [show (565 : ℕ) = 5 * 113 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 113), phi5, phi113] <;> rfl

private theorem phi283 : Nat.totient 283 = 282 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 283) 0)

private theorem phi566 : Nat.totient 566 = 282 := by
  rw [show (566 : ℕ) = 2 * 283 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 283), phi2, phi283] <;> rfl

private theorem phi81 : Nat.totient 81 = 54 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3) 3)

private theorem phi567 : Nat.totient 567 = 324 := by
  rw [show (567 : ℕ) = 81 * 7 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 81 7), phi81, phi7] <;> rfl

private theorem phi71 : Nat.totient 71 = 70 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 71) 0)

private theorem phi568 : Nat.totient 568 = 280 := by
  rw [show (568 : ℕ) = 8 * 71 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 8 71), phi8, phi71] <;> rfl

private theorem phi95 : Nat.totient 95 = 72 := by
  rw [show (95 : ℕ) = 5 * 19 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 19), phi5, phi19] <;> rfl

private theorem phi285 : Nat.totient 285 = 144 := by
  rw [show (285 : ℕ) = 3 * 95 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 95), phi3, phi95] <;> rfl

private theorem phi570 : Nat.totient 570 = 144 := by
  rw [show (570 : ℕ) = 2 * 285 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 285), phi2, phi285] <;> rfl

private theorem phi143 : Nat.totient 143 = 120 := by
  rw [show (143 : ℕ) = 11 * 13 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 11 13), phi11, phi13] <;> rfl

private theorem phi572 : Nat.totient 572 = 240 := by
  rw [show (572 : ℕ) = 4 * 143 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 4 143), phi4, phi143] <;> rfl

private theorem phi191 : Nat.totient 191 = 190 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 191) 0)

private theorem phi573 : Nat.totient 573 = 380 := by
  rw [show (573 : ℕ) = 3 * 191 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 191), phi3, phi191] <;> rfl

private theorem phi287 : Nat.totient 287 = 240 := by
  rw [show (287 : ℕ) = 7 * 41 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 7 41), phi7, phi41] <;> rfl

private theorem phi574 : Nat.totient 574 = 240 := by
  rw [show (574 : ℕ) = 2 * 287 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 287), phi2, phi287] <;> rfl

private theorem phi575 : Nat.totient 575 = 440 := by
  rw [show (575 : ℕ) = 25 * 23 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 25 23), phi25, phi23] <;> rfl

private theorem phi64 : Nat.totient 64 = 32 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 5)

private theorem phi576 : Nat.totient 576 = 192 := by
  rw [show (576 : ℕ) = 64 * 9 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 64 9), phi64, phi9] <;> rfl

private theorem phi289 : Nat.totient 289 = 272 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 17) 1)

private theorem phi578 : Nat.totient 578 = 272 := by
  rw [show (578 : ℕ) = 2 * 289 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 289), phi2, phi289] <;> rfl

private theorem phi193 : Nat.totient 193 = 192 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 193) 0)

private theorem phi579 : Nat.totient 579 = 384 := by
  rw [show (579 : ℕ) = 3 * 193 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 193), phi3, phi193] <;> rfl

private theorem phi145 : Nat.totient 145 = 112 := by
  rw [show (145 : ℕ) = 5 * 29 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 29), phi5, phi29] <;> rfl

private theorem phi580 : Nat.totient 580 = 224 := by
  rw [show (580 : ℕ) = 4 * 145 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 4 145), phi4, phi145] <;> rfl

private theorem phi83 : Nat.totient 83 = 82 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 83) 0)

private theorem phi581 : Nat.totient 581 = 492 := by
  rw [show (581 : ℕ) = 7 * 83 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 7 83), phi7, phi83] <;> rfl

private theorem phi97 : Nat.totient 97 = 96 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 97) 0)

private theorem phi291 : Nat.totient 291 = 192 := by
  rw [show (291 : ℕ) = 3 * 97 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 97), phi3, phi97] <;> rfl

private theorem phi582 : Nat.totient 582 = 192 := by
  rw [show (582 : ℕ) = 2 * 291 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 291), phi2, phi291] <;> rfl

private theorem phi583 : Nat.totient 583 = 520 := by
  rw [show (583 : ℕ) = 11 * 53 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 11 53), phi11, phi53] <;> rfl

private theorem phi584 : Nat.totient 584 = 288 := by
  rw [show (584 : ℕ) = 8 * 73 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 8 73), phi8, phi73] <;> rfl

private theorem phi585 : Nat.totient 585 = 288 := by
  rw [show (585 : ℕ) = 9 * 65 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 9 65), phi9, phi65] <;> rfl

private theorem phi293 : Nat.totient 293 = 292 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 293) 0)

private theorem phi586 : Nat.totient 586 = 292 := by
  rw [show (586 : ℕ) = 2 * 293 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 293), phi2, phi293] <;> rfl

private theorem phi147 : Nat.totient 147 = 84 := by
  rw [show (147 : ℕ) = 3 * 49 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 49), phi3, phi49] <;> rfl

private theorem phi588 : Nat.totient 588 = 168 := by
  rw [show (588 : ℕ) = 4 * 147 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 4 147), phi4, phi147] <;> rfl

private theorem phi589 : Nat.totient 589 = 540 := by
  rw [show (589 : ℕ) = 19 * 31 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 19 31), phi19, phi31] <;> rfl

private theorem phi295 : Nat.totient 295 = 232 := by
  rw [show (295 : ℕ) = 5 * 59 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 59), phi5, phi59] <;> rfl

private theorem phi590 : Nat.totient 590 = 232 := by
  rw [show (590 : ℕ) = 2 * 295 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 295), phi2, phi295] <;> rfl

private theorem phi197 : Nat.totient 197 = 196 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 197) 0)

private theorem phi591 : Nat.totient 591 = 392 := by
  rw [show (591 : ℕ) = 3 * 197 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 197), phi3, phi197] <;> rfl

private theorem phi592 : Nat.totient 592 = 288 := by
  rw [show (592 : ℕ) = 16 * 37 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 16 37), phi16, phi37] <;> rfl

private theorem phi297 : Nat.totient 297 = 180 := by
  rw [show (297 : ℕ) = 27 * 11 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 27 11), phi27, phi11] <;> rfl

private theorem phi594 : Nat.totient 594 = 180 := by
  rw [show (594 : ℕ) = 2 * 297 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 297), phi2, phi297] <;> rfl

private theorem phi119 : Nat.totient 119 = 96 := by
  rw [show (119 : ℕ) = 7 * 17 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 7 17), phi7, phi17] <;> rfl

private theorem phi595 : Nat.totient 595 = 384 := by
  rw [show (595 : ℕ) = 5 * 119 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 119), phi5, phi119] <;> rfl

private theorem phi149 : Nat.totient 149 = 148 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 149) 0)

private theorem phi596 : Nat.totient 596 = 296 := by
  rw [show (596 : ℕ) = 4 * 149 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 4 149), phi4, phi149] <;> rfl

private theorem phi199 : Nat.totient 199 = 198 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 199) 0)

private theorem phi597 : Nat.totient 597 = 396 := by
  rw [show (597 : ℕ) = 3 * 199 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 199), phi3, phi199] <;> rfl

private theorem phi299 : Nat.totient 299 = 264 := by
  rw [show (299 : ℕ) = 13 * 23 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 13 23), phi13, phi23] <;> rfl

private theorem phi598 : Nat.totient 598 = 264 := by
  rw [show (598 : ℕ) = 2 * 299 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 299), phi2, phi299] <;> rfl

private theorem phi75 : Nat.totient 75 = 40 := by
  rw [show (75 : ℕ) = 3 * 25 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 25), phi3, phi25] <;> rfl

private theorem phi600 : Nat.totient 600 = 160 := by
  rw [show (600 : ℕ) = 8 * 75 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 8 75), phi8, phi75] <;> rfl

private theorem phi301 : Nat.totient 301 = 252 := by
  rw [show (301 : ℕ) = 7 * 43 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 7 43), phi7, phi43] <;> rfl

private theorem phi602 : Nat.totient 602 = 252 := by
  rw [show (602 : ℕ) = 2 * 301 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 301), phi2, phi301] <;> rfl

private theorem phi603 : Nat.totient 603 = 396 := by
  rw [show (603 : ℕ) = 9 * 67 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 9 67), phi9, phi67] <;> rfl

private theorem phi151 : Nat.totient 151 = 150 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 151) 0)

private theorem phi604 : Nat.totient 604 = 300 := by
  rw [show (604 : ℕ) = 4 * 151 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 4 151), phi4, phi151] <;> rfl

private theorem phi121 : Nat.totient 121 = 110 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 11) 1)

private theorem phi605 : Nat.totient 605 = 440 := by
  rw [show (605 : ℕ) = 5 * 121 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 121), phi5, phi121] <;> rfl

private theorem phi303 : Nat.totient 303 = 200 := by
  rw [show (303 : ℕ) = 3 * 101 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 101), phi3, phi101] <;> rfl

private theorem phi606 : Nat.totient 606 = 200 := by
  rw [show (606 : ℕ) = 2 * 303 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 303), phi2, phi303] <;> rfl

private theorem phi608 : Nat.totient 608 = 288 := by
  rw [show (608 : ℕ) = 32 * 19 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 32 19), phi32, phi19] <;> rfl

private theorem phi203 : Nat.totient 203 = 168 := by
  rw [show (203 : ℕ) = 7 * 29 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 7 29), phi7, phi29] <;> rfl

private theorem phi609 : Nat.totient 609 = 336 := by
  rw [show (609 : ℕ) = 3 * 203 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 203), phi3, phi203] <;> rfl

private theorem phi305 : Nat.totient 305 = 240 := by
  rw [show (305 : ℕ) = 5 * 61 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 61), phi5, phi61] <;> rfl

private theorem phi610 : Nat.totient 610 = 240 := by
  rw [show (610 : ℕ) = 2 * 305 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 305), phi2, phi305] <;> rfl

private theorem phi611 : Nat.totient 611 = 552 := by
  rw [show (611 : ℕ) = 13 * 47 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 13 47), phi13, phi47] <;> rfl

private theorem phi153 : Nat.totient 153 = 96 := by
  rw [show (153 : ℕ) = 9 * 17 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 9 17), phi9, phi17] <;> rfl

private theorem phi612 : Nat.totient 612 = 192 := by
  rw [show (612 : ℕ) = 4 * 153 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 4 153), phi4, phi153] <;> rfl

private theorem phi307 : Nat.totient 307 = 306 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 307) 0)

private theorem phi614 : Nat.totient 614 = 306 := by
  rw [show (614 : ℕ) = 2 * 307 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 307), phi2, phi307] <;> rfl

private theorem phi205 : Nat.totient 205 = 160 := by
  rw [show (205 : ℕ) = 5 * 41 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 41), phi5, phi41] <;> rfl

private theorem phi615 : Nat.totient 615 = 320 := by
  rw [show (615 : ℕ) = 3 * 205 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 205), phi3, phi205] <;> rfl

private theorem phi77 : Nat.totient 77 = 60 := by
  rw [show (77 : ℕ) = 7 * 11 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 7 11), phi7, phi11] <;> rfl

private theorem phi616 : Nat.totient 616 = 240 := by
  rw [show (616 : ℕ) = 8 * 77 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 8 77), phi8, phi77] <;> rfl

private theorem phi309 : Nat.totient 309 = 204 := by
  rw [show (309 : ℕ) = 3 * 103 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 103), phi3, phi103] <;> rfl

private theorem phi618 : Nat.totient 618 = 204 := by
  rw [show (618 : ℕ) = 2 * 309 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 309), phi2, phi309] <;> rfl

private theorem phi155 : Nat.totient 155 = 120 := by
  rw [show (155 : ℕ) = 5 * 31 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 5 31), phi5, phi31] <;> rfl

private theorem phi620 : Nat.totient 620 = 240 := by
  rw [show (620 : ℕ) = 4 * 155 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 4 155), phi4, phi155] <;> rfl

private theorem phi621 : Nat.totient 621 = 396 := by
  rw [show (621 : ℕ) = 27 * 23 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 27 23), phi27, phi23] <;> rfl

private theorem phi311 : Nat.totient 311 = 310 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 311) 0)

private theorem phi622 : Nat.totient 622 = 310 := by
  rw [show (622 : ℕ) = 2 * 311 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 311), phi2, phi311] <;> rfl

private theorem phi623 : Nat.totient 623 = 528 := by
  rw [show (623 : ℕ) = 7 * 89 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 7 89), phi7, phi89] <;> rfl

private theorem phi39 : Nat.totient 39 = 24 := by
  rw [show (39 : ℕ) = 3 * 13 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 13), phi3, phi13] <;> rfl

private theorem phi624 : Nat.totient 624 = 192 := by
  rw [show (624 : ℕ) = 16 * 39 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 16 39), phi16, phi39] <;> rfl

private theorem phi625 : Nat.totient 625 = 500 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 5) 3)

private theorem phi313 : Nat.totient 313 = 312 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 313) 0)

private theorem phi626 : Nat.totient 626 = 312 := by
  rw [show (626 : ℕ) = 2 * 313 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 2 313), phi2, phi313] <;> rfl

private theorem phi209 : Nat.totient 209 = 180 := by
  rw [show (209 : ℕ) = 11 * 19 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 11 19), phi11, phi19] <;> rfl

private theorem phi627 : Nat.totient 627 = 360 := by
  rw [show (627 : ℕ) = 3 * 209 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 3 209), phi3, phi209] <;> rfl

private theorem phi157 : Nat.totient 157 = 156 := by
  simpa using (Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 157) 0)

private theorem phi628 : Nat.totient 628 = 312 := by
  rw [show (628 : ℕ) = 4 * 157 by decide,
    Nat.totient_mul (by decide : Nat.Coprime 4 157), phi4, phi157] <;> rfl

private theorem block0 (k : ℕ) (lo : 501 ≤ k) (hi : k ≤ 516)
    (hn : ¬ k.Prime) : ∃ t ∈ totatives k, (totativeSum k - t).Prime := by
  interval_cases k
  · refine ⟨29, by decide, ?_⟩
    rw [sumFormula (by decide), phi501]
    change Nat.Prime 83137
    norm_num
  · refine ⟨7, by decide, ?_⟩
    rw [sumFormula (by decide), phi502]
    change Nat.Prime 62743
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨11, by decide, ?_⟩
    rw [sumFormula (by decide), phi504]
    change Nat.Prime 36277
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi505]
    change Nat.Prime 100999
    norm_num
  · refine ⟨21, by decide, ?_⟩
    rw [sumFormula (by decide), phi506]
    change Nat.Prime 55639
    norm_num
  · refine ⟨5, by decide, ?_⟩
    rw [sumFormula (by decide), phi507]
    change Nat.Prime 79087
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi508]
    change Nat.Prime 64007
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨7, by decide, ?_⟩
    rw [sumFormula (by decide), phi510]
    change Nat.Prime 32633
    norm_num
  · refine ⟨17, by decide, ?_⟩
    rw [sumFormula (by decide), phi511]
    change Nat.Prime 110359
    norm_num
  · refine ⟨15, by decide, ?_⟩
    rw [sumFormula (by decide), phi512]
    change Nat.Prime 65521
    norm_num
  · refine ⟨5, by decide, ?_⟩
    rw [sumFormula (by decide), phi513]
    change Nat.Prime 83101
    norm_num
  · refine ⟨3, by decide, ?_⟩
    rw [sumFormula (by decide), phi514]
    change Nat.Prime 65789
    norm_num
  · refine ⟨23, by decide, ?_⟩
    rw [sumFormula (by decide), phi515]
    change Nat.Prime 105037
    norm_num
  · refine ⟨13, by decide, ?_⟩
    rw [sumFormula (by decide), phi516]
    change Nat.Prime 43331
    norm_num

private theorem block1 (k : ℕ) (lo : 517 ≤ k) (hi : k ≤ 532)
    (hn : ¬ k.Prime) : ∃ t ∈ totatives k, (totativeSum k - t).Prime := by
  interval_cases k
  · refine ⟨3, by decide, ?_⟩
    rw [sumFormula (by decide), phi517]
    change Nat.Prime 118907
    norm_num
  · refine ⟨11, by decide, ?_⟩
    rw [sumFormula (by decide), phi518]
    change Nat.Prime 55933
    norm_num
  · refine ⟨7, by decide, ?_⟩
    rw [sumFormula (by decide), phi519]
    change Nat.Prime 89261
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi520]
    change Nat.Prime 49919
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨47, by decide, ?_⟩
    rw [sumFormula (by decide), phi522]
    change Nat.Prime 43801
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨7, by decide, ?_⟩
    rw [sumFormula (by decide), phi524]
    change Nat.Prime 68113
    norm_num
  · refine ⟨11, by decide, ?_⟩
    rw [sumFormula (by decide), phi525]
    change Nat.Prime 62989
    norm_num
  · refine ⟨3, by decide, ?_⟩
    rw [sumFormula (by decide), phi526]
    change Nat.Prime 68903
    norm_num
  · refine ⟨7, by decide, ?_⟩
    rw [sumFormula (by decide), phi527]
    change Nat.Prime 126473
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi528]
    change Nat.Prime 42239
    norm_num
  · refine ⟨6, by decide, ?_⟩
    rw [sumFormula (by decide), phi529]
    change Nat.Prime 133831
    norm_num
  · refine ⟨3, by decide, ?_⟩
    rw [sumFormula (by decide), phi530]
    change Nat.Prime 55117
    norm_num
  · refine ⟨7, by decide, ?_⟩
    rw [sumFormula (by decide), phi531]
    change Nat.Prime 92387
    norm_num
  · refine ⟨29, by decide, ?_⟩
    rw [sumFormula (by decide), phi532]
    change Nat.Prime 57427
    norm_num

private theorem block2 (k : ℕ) (lo : 533 ≤ k) (hi : k ≤ 548)
    (hn : ¬ k.Prime) : ∃ t ∈ totatives k, (totativeSum k - t).Prime := by
  interval_cases k
  · refine ⟨7, by decide, ?_⟩
    rw [sumFormula (by decide), phi533]
    change Nat.Prime 127913
    norm_num
  · refine ⟨35, by decide, ?_⟩
    rw [sumFormula (by decide), phi534]
    change Nat.Prime 46957
    norm_num
  · refine ⟨3, by decide, ?_⟩
    rw [sumFormula (by decide), phi535]
    change Nat.Prime 113417
    norm_num
  · refine ⟨23, by decide, ?_⟩
    rw [sumFormula (by decide), phi536]
    change Nat.Prime 70729
    norm_num
  · refine ⟨5, by decide, ?_⟩
    rw [sumFormula (by decide), phi537]
    change Nat.Prime 95581
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi538]
    change Nat.Prime 72091
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi539]
    change Nat.Prime 113189
    norm_num
  · refine ⟨7, by decide, ?_⟩
    rw [sumFormula (by decide), phi540]
    change Nat.Prime 38873
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨29, by decide, ?_⟩
    rw [sumFormula (by decide), phi542]
    change Nat.Prime 73141
    norm_num
  · refine ⟨11, by decide, ?_⟩
    rw [sumFormula (by decide), phi543]
    change Nat.Prime 97729
    norm_num
  · refine ⟨9, by decide, ?_⟩
    rw [sumFormula (by decide), phi544]
    change Nat.Prime 69623
    norm_num
  · refine ⟨11, by decide, ?_⟩
    rw [sumFormula (by decide), phi545]
    change Nat.Prime 117709
    norm_num
  · refine ⟨11, by decide, ?_⟩
    rw [sumFormula (by decide), phi546]
    change Nat.Prime 39301
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi548]
    change Nat.Prime 74527
    norm_num

private theorem block3 (k : ℕ) (lo : 549 ≤ k) (hi : k ≤ 564)
    (hn : ¬ k.Prime) : ∃ t ∈ totatives k, (totativeSum k - t).Prime := by
  interval_cases k
  · refine ⟨11, by decide, ?_⟩
    rw [sumFormula (by decide), phi549]
    change Nat.Prime 98809
    norm_num
  · refine ⟨17, by decide, ?_⟩
    rw [sumFormula (by decide), phi550]
    change Nat.Prime 54983
    norm_num
  · refine ⟨11, by decide, ?_⟩
    rw [sumFormula (by decide), phi551]
    change Nat.Prime 138841
    norm_num
  · refine ⟨5, by decide, ?_⟩
    rw [sumFormula (by decide), phi552]
    change Nat.Prime 48571
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi553]
    change Nat.Prime 129401
    norm_num
  · refine ⟨11, by decide, ?_⟩
    rw [sumFormula (by decide), phi554]
    change Nat.Prime 76441
    norm_num
  · refine ⟨13, by decide, ?_⟩
    rw [sumFormula (by decide), phi555]
    change Nat.Prime 79907
    norm_num
  · refine ⟨11, by decide, ?_⟩
    rw [sumFormula (by decide), phi556]
    change Nat.Prime 76717
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨13, by decide, ?_⟩
    rw [sumFormula (by decide), phi558]
    change Nat.Prime 50207
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi559]
    change Nat.Prime 140867
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi560]
    change Nat.Prime 53759
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi561]
    change Nat.Prime 89759
    norm_num
  · refine ⟨27, by decide, ?_⟩
    rw [sumFormula (by decide), phi562]
    change Nat.Prime 78653
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨17, by decide, ?_⟩
    rw [sumFormula (by decide), phi564]
    change Nat.Prime 51871
    norm_num

private theorem block4 (k : ℕ) (lo : 565 ≤ k) (hi : k ≤ 580)
    (hn : ¬ k.Prime) : ∃ t ∈ totatives k, (totativeSum k - t).Prime := by
  interval_cases k
  · refine ⟨9, by decide, ?_⟩
    rw [sumFormula (by decide), phi565]
    change Nat.Prime 126551
    norm_num
  · refine ⟨5, by decide, ?_⟩
    rw [sumFormula (by decide), phi566]
    change Nat.Prime 79801
    norm_num
  · refine ⟨13, by decide, ?_⟩
    rw [sumFormula (by decide), phi567]
    change Nat.Prime 91841
    norm_num
  · refine ⟨27, by decide, ?_⟩
    rw [sumFormula (by decide), phi568]
    change Nat.Prime 79493
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi570]
    change Nat.Prime 41039
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi572]
    change Nat.Prime 68639
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi573]
    change Nat.Prime 108869
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi574]
    change Nat.Prime 68879
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi575]
    change Nat.Prime 126499
    norm_num
  · refine ⟨5, by decide, ?_⟩
    rw [sumFormula (by decide), phi576]
    change Nat.Prime 55291
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi578]
    change Nat.Prime 78607
    norm_num
  · refine ⟨19, by decide, ?_⟩
    rw [sumFormula (by decide), phi579]
    change Nat.Prime 111149
    norm_num
  · refine ⟨9, by decide, ?_⟩
    rw [sumFormula (by decide), phi580]
    change Nat.Prime 64951
    norm_num

private theorem block5 (k : ℕ) (lo : 581 ≤ k) (hi : k ≤ 596)
    (hn : ¬ k.Prime) : ∃ t ∈ totatives k, (totativeSum k - t).Prime := by
  interval_cases k
  · refine ⟨19, by decide, ?_⟩
    rw [sumFormula (by decide), phi581]
    change Nat.Prime 142907
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi582]
    change Nat.Prime 55871
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi583]
    change Nat.Prime 151579
    norm_num
  · refine ⟨7, by decide, ?_⟩
    rw [sumFormula (by decide), phi584]
    change Nat.Prime 84089
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi585]
    change Nat.Prime 84239
    norm_num
  · refine ⟨7, by decide, ?_⟩
    rw [sumFormula (by decide), phi586]
    change Nat.Prime 85549
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi588]
    change Nat.Prime 49391
    norm_num
  · refine ⟨7, by decide, ?_⟩
    rw [sumFormula (by decide), phi589]
    change Nat.Prime 159023
    norm_num
  · refine ⟨3, by decide, ?_⟩
    rw [sumFormula (by decide), phi590]
    change Nat.Prime 68437
    norm_num
  · refine ⟨5, by decide, ?_⟩
    rw [sumFormula (by decide), phi591]
    change Nat.Prime 115831
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi592]
    change Nat.Prime 85247
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨7, by decide, ?_⟩
    rw [sumFormula (by decide), phi594]
    change Nat.Prime 53453
    norm_num
  · refine ⟨11, by decide, ?_⟩
    rw [sumFormula (by decide), phi595]
    change Nat.Prime 114229
    norm_num
  · refine ⟨31, by decide, ?_⟩
    rw [sumFormula (by decide), phi596]
    change Nat.Prime 88177
    norm_num

private theorem block6 (k : ℕ) (lo : 597 ≤ k) (hi : k ≤ 612)
    (hn : ¬ k.Prime) : ∃ t ∈ totatives k, (totativeSum k - t).Prime := by
  interval_cases k
  · refine ⟨17, by decide, ?_⟩
    rw [sumFormula (by decide), phi597]
    change Nat.Prime 118189
    norm_num
  · refine ⟨7, by decide, ?_⟩
    rw [sumFormula (by decide), phi598]
    change Nat.Prime 78929
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨19, by decide, ?_⟩
    rw [sumFormula (by decide), phi600]
    change Nat.Prime 47981
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨19, by decide, ?_⟩
    rw [sumFormula (by decide), phi602]
    change Nat.Prime 75833
    norm_num
  · refine ⟨5, by decide, ?_⟩
    rw [sumFormula (by decide), phi603]
    change Nat.Prime 119389
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi604]
    change Nat.Prime 90599
    norm_num
  · refine ⟨3, by decide, ?_⟩
    rw [sumFormula (by decide), phi605]
    change Nat.Prime 133097
    norm_num
  · refine ⟨11, by decide, ?_⟩
    rw [sumFormula (by decide), phi606]
    change Nat.Prime 60589
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨5, by decide, ?_⟩
    rw [sumFormula (by decide), phi608]
    change Nat.Prime 87547
    norm_num
  · refine ⟨11, by decide, ?_⟩
    rw [sumFormula (by decide), phi609]
    change Nat.Prime 102301
    norm_num
  · refine ⟨11, by decide, ?_⟩
    rw [sumFormula (by decide), phi610]
    change Nat.Prime 73189
    norm_num
  · refine ⟨5, by decide, ?_⟩
    rw [sumFormula (by decide), phi611]
    change Nat.Prime 168631
    norm_num
  · refine ⟨11, by decide, ?_⟩
    rw [sumFormula (by decide), phi612]
    change Nat.Prime 58741
    norm_num

private theorem block7 (k : ℕ) (lo : 613 ≤ k) (hi : k ≤ 628)
    (hn : ¬ k.Prime) : ∃ t ∈ totatives k, (totativeSum k - t).Prime := by
  interval_cases k
  · exact False.elim (hn (by norm_num))
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi614]
    change Nat.Prime 93941
    norm_num
  · refine ⟨11, by decide, ?_⟩
    rw [sumFormula (by decide), phi615]
    change Nat.Prime 98389
    norm_num
  · refine ⟨13, by decide, ?_⟩
    rw [sumFormula (by decide), phi616]
    change Nat.Prime 73907
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨5, by decide, ?_⟩
    rw [sumFormula (by decide), phi618]
    change Nat.Prime 63031
    norm_num
  · exact False.elim (hn (by norm_num))
  · refine ⟨17, by decide, ?_⟩
    rw [sumFormula (by decide), phi620]
    change Nat.Prime 74383
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi621]
    change Nat.Prime 122957
    norm_num
  · refine ⟨9, by decide, ?_⟩
    rw [sumFormula (by decide), phi622]
    change Nat.Prime 96401
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi623]
    change Nat.Prime 164471
    norm_num
  · refine ⟨17, by decide, ?_⟩
    rw [sumFormula (by decide), phi624]
    change Nat.Prime 59887
    norm_num
  · refine ⟨9, by decide, ?_⟩
    rw [sumFormula (by decide), phi625]
    change Nat.Prime 156241
    norm_num
  · refine ⟨5, by decide, ?_⟩
    rw [sumFormula (by decide), phi626]
    change Nat.Prime 97651
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi627]
    change Nat.Prime 112859
    norm_num
  · refine ⟨1, by decide, ?_⟩
    rw [sumFormula (by decide), phi628]
    change Nat.Prime 97967
    norm_num

/-- Every composite input in the first 128 indices of the former tail has a witness. -/
theorem checkedRange (k : ℕ) (lo : 501 ≤ k) (hi : k ≤ 628) (hn : ¬ k.Prime) :
    ∃ t ∈ totatives k, (totativeSum k - t).Prime := by
  by_cases h0 : k ≤ 516
  · exact block0 k (by omega) h0 hn
  by_cases h1 : k ≤ 532
  · exact block1 k (by omega) h1 hn
  by_cases h2 : k ≤ 548
  · exact block2 k (by omega) h2 hn
  by_cases h3 : k ≤ 564
  · exact block3 k (by omega) h3 hn
  by_cases h4 : k ≤ 580
  · exact block4 k (by omega) h4 hn
  by_cases h5 : k ≤ 596
  · exact block5 k (by omega) h5 hn
  by_cases h6 : k ≤ 612
  · exact block6 k (by omega) h6 hn
  exact block7 k (by omega) hi hn

/-- Prime-window condition for the remaining even composites. -/
def H1 : Prop := ∀ k : ℕ, 628 < k → ¬ k.Prime → k % 2 = 0 →
    ∃ p : ℕ, (totativeSum k - k) < p ∧ p < totativeSum k ∧ p.Prime ∧ ¬ p ∣ k

/-- Prime-window condition for the remaining odd composites. -/
def H2 : Prop := ∀ k : ℕ, 628 < k → ¬ k.Prime → k % 2 = 1 →
    ∃ p : ℕ, (totativeSum k - k) < p ∧ p < totativeSum k ∧ p.Prime ∧ ¬ p ∣ k

theorem main : H1 → H2 → OMA.R_oeis_a354846_R1.H2 := by
  intro h1 h2 k hk hn
  by_cases hs : k ≤ 628
  · exact checkedRange k (by omega) hs hn
  apply (primeWindow_iff (by omega : 2 < k)).2
  by_cases he : k % 2 = 0
  · exact h1 k (by omega) hn he
  · exact h2 k (by omega) hn (by omega)

end OMA.R_oeis_a354846_R1_H2_R1
