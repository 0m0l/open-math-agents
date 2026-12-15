import OMAReductions.R_oeis_a306995_R1

private def primesLeB0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]
private lemma primesLeB0_prime : ∀ p ∈ primesLeB0, p.Prime := by
  intro p hp; simp only [primesLeB0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
private def primesLeB1 : List ℕ := [179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263]
private lemma primesLeB1_prime : ∀ p ∈ primesLeB1, p.Prime := by
  intro p hp; simp only [primesLeB1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
private def inPrimesLeB (n : ℕ) : Bool := primesLeB0.contains n || primesLeB1.contains n
private lemma inPrimesLeB_prime {n : ℕ} (h : inPrimesLeB n = true) : n.Prime := by
  simp only [inPrimesLeB, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with h0 | h1
  · exact primesLeB0_prime n h0
  · exact primesLeB1_prime n h1
private def goodQ0 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 173, 181, 191]
private lemma goodQ0_prime : ∀ q ∈ goodQ0, q.Prime := by
  intro q hq; simp only [goodQ0, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
private def goodQ1 : List ℕ := [197]
private lemma goodQ1_prime : ∀ q ∈ goodQ1, q.Prime := by
  intro q hq; simp only [goodQ1, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · norm_num
private def isGoodQ (q : ℕ) : Bool := goodQ0.contains q || goodQ1.contains q
private lemma isGoodQ_prime {q : ℕ} (h : isGoodQ q = true) : q.Prime := by
  simp only [isGoodQ, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with h0 | h1
  · exact goodQ0_prime q h0
  · exact goodQ1_prime q h1

private def checkRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (primesLeB0.any (fun q => (start + k) % q == 0) || primesLeB1.any (fun q => (start + k) % q == 0)) && checkRange start k

private lemma checkRange_sound (start : ℕ) :
    ∀ k : ℕ, checkRange start k = true → ∀ d : ℕ, start ≤ d → d < start + k → ∃ q, (q ∈ primesLeB0 ∨ q ∈ primesLeB1) ∧ q ∣ d
  | 0, _, d, h1, h2 => by omega
  | k + 1, h, d, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
    by_cases heq : d = start + k
    · subst heq
      rcases h.1 with ⟨q, hqm, hmod⟩ | ⟨q, hqm, hmod⟩
      · exact ⟨q, Or.inl hqm, Nat.dvd_of_mod_eq_zero hmod⟩
      · exact ⟨q, Or.inr hqm, Nat.dvd_of_mod_eq_zero hmod⟩
    · exact checkRange_sound start k h.2 d h1 (by omega)

private lemma primorialB_covers : ∀ d : ℕ, 2 ≤ d → d ≤ 265 → ∃ q, (q ∈ primesLeB0 ∨ q ∈ primesLeB1) ∧ q ∣ d := by
  intro d hlo hhi
  if hr1 : d < 52 then exact checkRange_sound 2 50 rfl d hlo hr1
  else if hr2 : d < 102 then exact checkRange_sound 52 50 rfl d (by omega) hr2
  else if hr3 : d < 152 then exact checkRange_sound 102 50 rfl d (by omega) hr3
  else if hr4 : d < 202 then exact checkRange_sound 152 50 rfl d (by omega) hr4
  else if hr5 : d < 252 then exact checkRange_sound 202 50 rfl d (by omega) hr5
  else exact checkRange_sound 252 14 rfl d (by omega) (by omega)

private lemma isPrimeFast_sound {n : ℕ} (h : (inPrimesLeB n || (265 < n && n < 70756 && (primesLeB0.all (fun q => n % q != 0) && primesLeB1.all (fun q => n % q != 0)))) = true) :
    n.Prime := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with hmem | ⟨⟨hlo, hhi⟩, hgcd⟩
  · exact inPrimesLeB_prime hmem
  · by_contra hnp
    have hn1 : n ≠ 1 := by omega
    have hn0 : 0 < n := by omega
    have hmin_prime : n.minFac.Prime := Nat.minFac_prime hn1
    have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hn0 hnp
    have hmin_le : n.minFac ≤ 265 := by nlinarith
    rcases primorialB_covers n.minFac hmin_prime.two_le hmin_le with ⟨q, hqm, hqdvd⟩
    have hq_dvd_n : q ∣ n := hqdvd.trans (Nat.minFac_dvd n)
    have hmod0 : n % q = 0 := Nat.dvd_iff_mod_eq_zero.mp hq_dvd_n
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hgcd
    rcases hqm with hqm | hqm
    · exact hgcd.1 q hqm hmod0
    · exact hgcd.2 q hqm hmod0

private def checkOddWits (start : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs =>
    let val := 2 * start + q
    isGoodQ q && (q < start) &&
      (inPrimesLeB val || (265 < val && val < 70756 && (primesLeB0.all (fun q => val % q != 0) && primesLeB1.all (fun q => val % q != 0)))) &&
      checkOddWits (start + 2) qs

private lemma checkOddWits_sound :
    ∀ (start : ℕ) (ws : List ℕ), start % 2 = 1 → checkOddWits start ws = true →
      ∀ p : ℕ, p % 2 = 1 → start ≤ p → p < start + 2 * ws.length →
        0 < OMA.S_oeis_a306995.countPrimes p
  | _, [], _, _, p, _, h1, h2 => by simp at h2; omega
  | start, q :: qs, hst, h, p, hp, h1, h2 => by
    simp only [checkOddWits, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases heq : p = start
    · subst heq
      obtain ⟨⟨⟨hqg, hlt⟩, hvalb⟩, _⟩ := h
      unfold OMA.S_oeis_a306995.countPrimes
      exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, isGoodQ_prime hqg, isPrimeFast_sound hvalb⟩⟩
    · exact checkOddWits_sound (start + 2) qs (by omega) h.2 p hp (by omega) (by simp at h2; omega)

private def wits0 : List ℕ := [3, 3, 5, 7, 3, 7, 3, 3, 5, 7, 3, 5, 3, 5, 5, 3, 5, 5, 7, 3, 7, 3, 3, 5, 3, 3, 13, 13, 5, 5, 7, 3, 11, 7, 3, 7, 3, 5, 5, 7, 3, 5, 3, 11, 5, 3, 3, 13, 31, 5]
private lemma chunk0 : ∀ p : ℕ, p % 2 = 1 → 5 ≤ p → p < 105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 5 wits0 (by omega) rfl
private def wits1 : List ℕ := [13, 13, 5, 5, 3, 3, 5, 3, 29, 5, 7, 3, 5, 7, 3, 7, 3, 3, 11, 7, 3, 13, 13, 5, 5, 3, 3, 13, 31, 5, 7, 3, 11, 5, 3, 3, 5, 31, 5, 7, 3, 5, 5, 7, 3, 7, 3, 3, 7, 3]
private lemma chunk1 : ∀ p : ℕ, p % 2 = 1 → 105 ≤ p → p < 205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 105 wits1 (by omega) rfl
private def wits2 : List ℕ := [11, 5, 3, 11, 5, 3, 5, 5, 7, 3, 7, 3, 3, 5, 13, 17, 5, 13, 5, 5, 13, 5, 5, 7, 3, 11, 7, 3, 19, 31, 11, 7, 3, 5, 11, 7, 3, 5, 7, 3, 7, 3, 23, 5, 7, 3, 5, 3, 5, 7]
private lemma chunk2 : ∀ p : ℕ, p % 2 = 1 → 205 ≤ p → p < 305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 205 wits2 (by omega) rfl
private def wits3 : List ℕ := [3, 3, 13, 19, 5, 11, 7, 3, 5, 7, 3, 5, 3, 11, 7, 3, 3, 5, 19, 5, 11, 7, 3, 7, 3, 17, 5, 43, 5, 7, 3, 5, 5, 19, 5, 7, 3, 3, 7, 3, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3]
private lemma chunk3 : ∀ p : ℕ, p % 2 = 1 → 305 ≤ p → p < 405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 305 wits3 (by omega) rfl
private def wits4 : List ℕ := [11, 7, 3, 5, 3, 23, 5, 19, 11, 7, 3, 3, 5, 19, 11, 7, 3, 3, 5, 43, 17, 13, 13, 5, 5, 19, 5, 11, 7, 3, 7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 7, 3, 5, 31, 5, 7, 3, 11, 7, 3]
private lemma chunk4 : ∀ p : ℕ, p % 2 = 1 → 405 ≤ p → p < 505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 405 wits4 (by omega) rfl
private def wits5 : List ℕ := [3, 5, 3, 11, 5, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 3, 3, 5, 7, 3, 7, 3, 5, 7, 3, 23, 17, 13, 11, 5, 3, 17, 5, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 11, 7]
private lemma chunk5 : ∀ p : ℕ, p % 2 = 1 → 505 ≤ p → p < 605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 505 wits5 (by omega) rfl
private def wits6 : List ℕ := [3, 3, 5, 7, 3, 7, 3, 11, 7, 3, 29, 5, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 3, 5, 13, 11, 5, 3, 5, 41, 31, 47, 23, 19, 53, 11, 7, 3, 5, 7, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3]
private lemma chunk6 : ∀ p : ℕ, p % 2 = 1 → 605 ≤ p → p < 705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 605 wits6 (by omega) rfl
private def wits7 : List ℕ := [13, 13, 5, 5, 3, 3, 5, 13, 5, 5, 3, 5, 13, 19, 5, 11, 7, 3, 5, 3, 3, 5, 13, 29, 5, 13, 17, 5, 31, 5, 13, 19, 5, 7, 3, 3, 5, 13, 5, 5, 13, 5, 5, 19, 11, 7, 3, 3, 5, 3]
private lemma chunk7 : ∀ p : ℕ, p % 2 = 1 → 705 ≤ p → p < 805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 705 wits7 (by omega) rfl
private def wits8 : List ℕ := [3, 5, 3, 5, 11, 7, 3, 19, 67, 11, 7, 3, 5, 5, 3, 23, 19, 19, 11, 7, 3, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 5, 7, 3, 5, 19, 61, 11, 7, 3, 5, 5, 3, 11, 7, 3, 29, 5]
private lemma chunk8 : ∀ p : ℕ, p % 2 = 1 → 805 ≤ p → p < 905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 805 wits8 (by omega) rfl
private def wits9 : List ℕ := [13, 17, 5, 67, 5, 17, 13, 23, 5, 31, 11, 7, 3, 5, 5, 3, 3, 11, 7, 3, 11, 7, 3, 5, 7, 3, 17, 13, 11, 5, 3, 17, 11, 7, 3, 23, 19, 29, 11, 7, 3, 5, 19, 5, 7, 3, 3, 5, 37, 5]
private lemma chunk9 : ∀ p : ℕ, p % 2 = 1 → 905 ≤ p → p < 1005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 905 wits9 (by omega) rfl
private def wits10 : List ℕ := [7, 3, 11, 5, 3, 23, 5, 31, 11, 7, 3, 29, 5, 7, 3, 11, 7, 3, 5, 3, 23, 5, 13, 11, 5, 3, 17, 11, 7, 3, 7, 3, 3, 11, 7, 3, 7, 3, 17, 13, 37, 5, 29, 31, 17, 13, 13, 5, 5, 7]
private lemma chunk10 : ∀ p : ℕ, p % 2 = 1 → 1005 ≤ p → p < 1105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 1005 wits10 (by omega) rfl
private def wits11 : List ℕ := [3, 7, 3, 17, 11, 7, 3, 5, 31, 5, 17, 13, 11, 5, 3, 3, 7, 3, 5, 7, 3, 3, 11, 7, 3, 23, 19, 23, 11, 7, 3, 5, 3, 5, 5, 7, 3, 13, 19, 5, 7, 3, 3, 7, 3, 3, 5, 13, 71, 5]
private lemma chunk11 : ∀ p : ℕ, p % 2 = 1 → 1105 ≤ p → p < 1205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 1105 wits11 (by omega) rfl
private def wits12 : List ℕ := [7, 3, 5, 19, 11, 7, 3, 3, 5, 13, 17, 5, 19, 5, 7, 3, 3, 43, 61, 17, 13, 37, 5, 19, 37, 11, 7, 3, 17, 5, 13, 5, 5, 7, 3, 7, 3, 59, 17, 13, 23, 5, 13, 11, 5, 3, 23, 11, 7, 3]
private lemma chunk12 : ∀ p : ℕ, p % 2 = 1 → 1205 ≤ p → p < 1305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 1205 wits12 (by omega) rfl
private def wits13 : List ℕ := [7, 3, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 5, 31, 5, 7, 3, 5, 5, 3, 3, 5, 13, 5, 5, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 7, 3, 3, 17, 13]
private lemma chunk13 : ∀ p : ℕ, p % 2 = 1 → 1305 ≤ p → p < 1405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 1305 wits13 (by omega) rfl
private def wits14 : List ℕ := [23, 5, 19, 11, 7, 3, 3, 5, 19, 5, 7, 3, 3, 17, 13, 17, 5, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 53, 5, 13, 23, 5, 19, 11, 7, 3, 3, 5, 7, 3, 29, 37, 23, 17, 13, 11, 5, 3, 17, 5]
private lemma chunk14 : ∀ p : ℕ, p % 2 = 1 → 1405 ≤ p → p < 1505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 1405 wits14 (by omega) rfl
private def wits15 : List ℕ := [13, 5, 5, 19, 11, 7, 3, 3, 7, 3, 11, 7, 3, 5, 13, 13, 5, 5, 7, 3, 19, 43, 11, 7, 3, 11, 5, 3, 41, 11, 7, 3, 29, 61, 17, 13, 13, 5, 5, 3, 11, 7, 3, 5, 5, 13, 23, 5, 7, 3]
private lemma chunk15 : ∀ p : ℕ, p % 2 = 1 → 1505 ≤ p → p < 1605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 1505 wits15 (by omega) rfl
private def wits16 : List ℕ := [7, 3, 3, 7, 3, 23, 17, 13, 11, 5, 3, 3, 13, 37, 5, 29, 73, 23, 17, 13, 11, 5, 3, 5, 7, 3, 5, 5, 7, 3, 13, 13, 5, 5, 13, 11, 5, 3, 11, 5, 3, 17, 11, 7, 3, 17, 13, 59, 5, 7]
private lemma chunk16 : ∀ p : ℕ, p % 2 = 1 → 1605 ≤ p → p < 1705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 1605 wits16 (by omega) rfl
private def wits17 : List ℕ := [3, 19, 31, 11, 7, 3, 23, 11, 7, 3, 7, 3, 3, 5, 3, 29, 17, 13, 17, 5, 37, 5, 13, 31, 5, 7, 3, 11, 5, 3, 3, 5, 3, 5, 11, 7, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 13, 19, 5, 7]
private lemma chunk17 : ∀ p : ℕ, p % 2 = 1 → 1705 ≤ p → p < 1805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 1705 wits17 (by omega) rfl
private def wits18 : List ℕ := [3, 3, 5, 37, 5, 7, 3, 5, 17, 13, 23, 5, 13, 11, 5, 3, 3, 13, 19, 5, 7, 3, 3, 7, 3, 17, 5, 43, 5, 7, 3, 5, 23, 19, 23, 11, 7, 3, 5, 3, 23, 5, 19, 11, 7, 3, 3, 5, 19, 17]
private lemma chunk18 : ∀ p : ℕ, p % 2 = 1 → 1805 ≤ p → p < 1905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 1805 wits18 (by omega) rfl
private def wits19 : List ℕ := [11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 3, 23, 5, 19, 11, 7, 3, 3, 7, 3, 17, 13, 13, 5, 5, 7, 3, 5, 7, 3, 13, 13, 5, 5, 43, 17, 13, 31, 5, 23, 19, 29, 11, 7, 3, 11, 7, 3, 5, 7]
private lemma chunk19 : ∀ p : ℕ, p % 2 = 1 → 1905 ≤ p → p < 2005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 1905 wits19 (by omega) rfl
private def wits20 : List ℕ := [3, 5, 3, 5, 23, 19, 17, 11, 7, 3, 7, 3, 41, 11, 7, 3, 5, 13, 11, 5, 3, 5, 13, 31, 5, 17, 13, 11, 5, 3, 3, 5, 19, 11, 7, 3, 3, 19, 67, 11, 7, 3, 23, 19, 31, 11, 7, 3, 17, 5]
private lemma chunk20 : ∀ p : ℕ, p % 2 = 1 → 2005 ≤ p → p < 2105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 2005 wits20 (by omega) rfl
private def wits21 : List ℕ := [7, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5, 3, 11, 5, 3, 23, 5, 7, 3, 7, 3, 29, 37, 31, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 7, 3, 5, 11, 7, 3, 17, 13, 41, 5, 7, 3, 11, 7, 3]
private lemma chunk21 : ∀ p : ℕ, p % 2 = 1 → 2105 ≤ p → p < 2205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 2105 wits21 (by omega) rfl
private def wits22 : List ℕ := [11, 7, 3, 19, 31, 11, 7, 3, 5, 5, 7, 3, 5, 19, 17, 11, 7, 3, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 61, 23, 17, 13, 11, 5, 3, 11, 7, 3, 5, 17, 13, 17, 5, 61, 5, 7, 3, 5, 19, 31]
private lemma chunk22 : ∀ p : ℕ, p % 2 = 1 → 2205 ≤ p → p < 2305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 2205 wits22 (by omega) rfl
private def wits23 : List ℕ := [11, 7, 3, 17, 11, 7, 3, 5, 7, 3, 7, 3, 5, 11, 7, 3, 5, 13, 41, 5, 13, 29, 5, 19, 17, 11, 7, 3, 7, 3, 3, 17, 13, 17, 5, 37, 5, 29, 31, 17, 13, 13, 5, 5, 3, 3, 5, 3, 11, 7]
private lemma chunk23 : ∀ p : ℕ, p % 2 = 1 → 2305 ≤ p → p < 2405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 2305 wits23 (by omega) rfl
private def wits24 : List ℕ := [3, 3, 13, 67, 5, 31, 37, 23, 19, 31, 11, 7, 3, 41, 5, 7, 3, 11, 7, 3, 13, 37, 5, 7, 3, 23, 5, 13, 11, 5, 3, 3, 5, 31, 5, 7, 3, 11, 5, 3, 3, 13, 31, 5, 7, 3, 5, 5, 7, 3]
private lemma chunk24 : ∀ p : ℕ, p % 2 = 1 → 2405 ≤ p → p < 2505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 2405 wits24 (by omega) rfl
private def wits25 : List ℕ := [11, 7, 3, 17, 13, 29, 5, 13, 17, 5, 31, 5, 19, 19, 11, 7, 3, 3, 5, 13, 11, 5, 3, 5, 7, 3, 5, 29, 31, 41, 17, 13, 29, 5, 7, 3, 13, 13, 5, 5, 19, 5, 11, 7, 3, 7, 3, 11, 7, 3]
private lemma chunk25 : ∀ p : ℕ, p % 2 = 1 → 2505 ≤ p → p < 2605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 2505 wits25 (by omega) rfl
private def wits26 : List ℕ := [17, 13, 13, 5, 5, 3, 3, 23, 19, 101, 11, 7, 3, 11, 7, 3, 5, 3, 41, 11, 7, 3, 5, 7, 3, 13, 19, 5, 11, 7, 3, 13, 13, 5, 5, 31, 53, 23, 19, 41, 11, 7, 3, 5, 7, 3, 5, 19, 5, 7]
private lemma chunk26 : ∀ p : ℕ, p % 2 = 1 → 2605 ≤ p → p < 2705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 2605 wits26 (by omega) rfl
private def wits27 : List ℕ := [3, 3, 13, 19, 5, 7, 3, 3, 7, 3, 29, 17, 13, 17, 5, 7, 3, 5, 19, 17, 11, 7, 3, 5, 13, 11, 5, 3, 5, 5, 43, 23, 19, 31, 11, 7, 3, 5, 7, 3, 3, 7, 3, 41, 5, 61, 29, 41, 37, 17]
private lemma chunk27 : ∀ p : ℕ, p % 2 = 1 → 2705 ≤ p → p < 2805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 2705 wits27 (by omega) rfl
private def wits28 : List ℕ := [13, 37, 5, 17, 13, 11, 5, 3, 5, 5, 3, 3, 11, 7, 3, 13, 19, 5, 7, 3, 3, 7, 3, 41, 5, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 29, 29, 43, 17, 13, 13, 5, 5, 19, 5, 11, 7, 3, 5, 7]
private lemma chunk28 : ∀ p : ℕ, p % 2 = 1 → 2805 ≤ p → p < 2905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 2805 wits28 (by omega) rfl
private def wits29 : List ℕ := [3, 7, 3, 5, 13, 13, 5, 5, 7, 3, 7, 3, 3, 5, 3, 11, 5, 3, 41, 11, 7, 3, 5, 37, 17, 13, 13, 5, 5, 13, 23, 5, 43, 11, 7, 3, 53, 23, 19, 41, 11, 7, 3, 5, 43, 17, 13, 13, 5, 5]
private lemma chunk29 : ∀ p : ℕ, p % 2 = 1 → 2905 ≤ p → p < 3005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 2905 wits29 (by omega) rfl
private def wits30 : List ℕ := [19, 23, 11, 7, 3, 7, 3, 5, 5, 7, 3, 13, 31, 5, 7, 3, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 11, 5, 3, 17, 5, 31, 5, 13, 19, 5, 11, 7, 3, 23, 19, 17, 11, 7, 3, 5, 19, 5]
private lemma chunk30 : ∀ p : ℕ, p % 2 = 1 → 3005 ≤ p → p < 3105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 3005 wits30 (by omega) rfl
private def wits31 : List ℕ := [7, 3, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 23, 5, 13, 11, 5, 3, 41, 5, 7, 3, 5, 7, 3, 7, 3, 5, 11, 7, 3, 5, 3, 5, 7, 3, 5, 11, 7, 3, 7, 3, 23, 19, 43]
private lemma chunk31 : ∀ p : ℕ, p % 2 = 1 → 3105 ≤ p → p < 3205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 3105 wits31 (by omega) rfl
private def wits32 : List ℕ := [11, 7, 3, 5, 23, 19, 17, 11, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 47, 5, 31, 53, 23, 19, 23, 11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 3, 17, 5, 7, 3, 7, 3, 3, 17, 13, 17, 5, 61, 5, 13]
private lemma chunk32 : ∀ p : ℕ, p % 2 = 1 → 3205 ≤ p → p < 3305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 3205 wits32 (by omega) rfl
private def wits33 : List ℕ := [43, 5, 19, 31, 11, 7, 3, 23, 11, 7, 3, 5, 3, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 23, 5, 19, 11, 7, 3, 3, 23, 19, 17, 11, 7, 3, 17, 13, 11, 5, 3, 11, 5, 3, 29, 5, 31, 17]
private lemma chunk33 : ∀ p : ℕ, p % 2 = 1 → 3305 ≤ p → p < 3405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 3305 wits33 (by omega) rfl
private def wits34 : List ℕ := [13, 13, 5, 5, 3, 3, 7, 3, 29, 11, 7, 3, 5, 7, 3, 13, 37, 5, 17, 13, 17, 5, 13, 5, 5, 7, 3, 29, 37, 23, 17, 13, 11, 5, 3, 11, 5, 3, 5, 5, 7, 3, 5, 19, 5, 7, 3, 3, 11, 7]
private lemma chunk34 : ∀ p : ℕ, p % 2 = 1 → 3405 ≤ p → p < 3505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 3405 wits34 (by omega) rfl
private def wits35 : List ℕ := [3, 5, 61, 5, 13, 13, 5, 5, 37, 11, 7, 3, 11, 7, 3, 59, 5, 31, 47, 17, 13, 83, 5, 7, 3, 11, 7, 3, 5, 3, 29, 17, 13, 17, 5, 37, 5, 19, 31, 11, 7, 3, 29, 5, 7, 3, 13, 13, 5, 5]
private lemma chunk35 : ∀ p : ℕ, p % 2 = 1 → 3505 ≤ p → p < 3605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 3505 wits35 (by omega) rfl
private def wits36 : List ℕ := [3, 5, 11, 7, 3, 7, 3, 5, 5, 7, 3, 29, 73, 47, 17, 13, 23, 5, 67, 11, 7, 3, 11, 5, 3, 11, 7, 3, 11, 5, 3, 17, 11, 7, 3, 19, 79, 11, 7, 3, 23, 19, 73, 11, 7, 3, 17, 13, 31, 5]
private lemma chunk36 : ∀ p : ℕ, p % 2 = 1 → 3605 ≤ p → p < 3705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 3605 wits36 (by omega) rfl
private def wits37 : List ℕ := [7, 3, 41, 11, 7, 3, 17, 13, 17, 5, 7, 3, 19, 19, 11, 7, 3, 3, 5, 3, 17, 5, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 3, 5, 3, 11, 5, 3, 11, 7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 37]
private lemma chunk37 : ∀ p : ℕ, p % 2 = 1 → 3705 ≤ p → p < 3805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 3705 wits37 (by omega) rfl
private def wits38 : List ℕ := [11, 7, 3, 17, 13, 13, 5, 5, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 5, 5, 13, 5, 5, 127, 11, 7, 3, 5, 5, 31, 11, 7, 3, 11, 7, 3, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 23, 19, 71, 11]
private lemma chunk38 : ∀ p : ℕ, p % 2 = 1 → 3805 ≤ p → p < 3905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 3805 wits38 (by omega) rfl
private def wits39 : List ℕ := [7, 3, 5, 7, 3, 11, 7, 3, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 19, 41, 11, 7, 3, 5, 13, 17, 5, 19, 5, 7, 3, 3, 11, 7, 3, 13, 127, 5, 31, 43, 23, 19, 31, 11, 7, 3, 17, 11, 7, 3]
private lemma chunk39 : ∀ p : ℕ, p % 2 = 1 → 3905 ≤ p → p < 4005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 3905 wits39 (by omega) rfl
private def wits40 : List ℕ := [7, 3, 41, 17, 13, 23, 5, 31, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 5, 3, 3, 7, 3, 59, 5, 7, 3, 5, 97, 41, 17, 13, 23, 5, 73, 11, 7, 3, 5, 5, 61, 5, 13, 37, 5, 19, 37, 11, 7, 3]
private lemma chunk40 : ∀ p : ℕ, p % 2 = 1 → 4005 ≤ p → p < 4105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 4005 wits40 (by omega) rfl
private def wits41 : List ℕ := [11, 5, 3, 11, 5, 3, 3, 5, 31, 17, 13, 19, 5, 7, 3, 3, 13, 13, 5, 5, 3, 3, 13, 61, 5, 7, 3, 11, 7, 3, 23, 19, 31, 11, 7, 3, 23, 5, 7, 3, 7, 3, 11, 5, 3, 29, 29, 31, 17, 13]
private lemma chunk41 : ∀ p : ℕ, p % 2 = 1 → 4105 ≤ p → p < 4205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 4105 wits41 (by omega) rfl
private def wits42 : List ℕ := [13, 5, 5, 7, 3, 13, 13, 5, 5, 67, 11, 7, 3, 5, 47, 31, 47, 23, 19, 41, 11, 7, 3, 11, 7, 3, 7, 3, 5, 11, 7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 17, 11, 7, 3, 11, 7, 3]
private lemma chunk42 : ∀ p : ℕ, p % 2 = 1 → 4205 ≤ p → p < 4305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 4205 wits42 (by omega) rfl
private def wits43 : List ℕ := [13, 13, 5, 5, 3, 11, 7, 3, 5, 17, 13, 23, 5, 7, 3, 7, 3, 3, 7, 3, 3, 5, 43, 5, 7, 3, 5, 13, 19, 5, 7, 3, 3, 5, 7, 3, 7, 3, 17, 13, 13, 5, 5, 37, 17, 13, 13, 5, 5, 13]
private lemma chunk43 : ∀ p : ℕ, p % 2 = 1 → 4305 ≤ p → p < 4405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 4305 wits43 (by omega) rfl
private def wits44 : List ℕ := [11, 5, 3, 17, 5, 7, 3, 11, 7, 3, 11, 7, 3, 5, 67, 17, 13, 73, 5, 7, 3, 29, 31, 31, 17, 13, 19, 5, 7, 3, 3, 7, 3, 29, 5, 13, 17, 5, 7, 3, 29, 37, 23, 17, 13, 11, 5, 3, 5, 5]
private lemma chunk44 : ∀ p : ℕ, p % 2 = 1 → 4405 ≤ p → p < 4505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 4405 wits44 (by omega) rfl
private def wits45 : List ℕ := [3, 29, 11, 7, 3, 11, 7, 3, 7, 3, 17, 5, 79, 5, 37, 67, 17, 13, 79, 5, 13, 43, 5, 7, 3, 17, 13, 19, 5, 7, 3, 3, 13, 19, 5, 7, 3, 3, 11, 7, 3, 7, 3, 5, 13, 13, 5, 5, 7, 3]
private lemma chunk45 : ∀ p : ℕ, p % 2 = 1 → 4505 ≤ p → p < 4605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 4505 wits45 (by omega) rfl
private def wits46 : List ℕ := [11, 7, 3, 5, 13, 11, 5, 3, 41, 11, 7, 3, 19, 19, 11, 7, 3, 3, 11, 7, 3, 17, 13, 17, 5, 13, 5, 5, 19, 11, 7, 3, 3, 7, 3, 41, 17, 13, 29, 5, 7, 3, 13, 31, 5, 7, 3, 5, 11, 7]
private lemma chunk46 : ∀ p : ℕ, p % 2 = 1 → 4605 ≤ p → p < 4705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 4605 wits46 (by omega) rfl
private def wits47 : List ℕ := [3, 5, 3, 11, 5, 3, 3, 23, 19, 17, 11, 7, 3, 5, 7, 3, 5, 13, 29, 5, 7, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 5, 13, 5, 5, 37, 47, 29, 61, 47, 17, 13, 23, 5, 37, 11, 7, 3, 11, 7]
private lemma chunk47 : ∀ p : ℕ, p % 2 = 1 → 4705 ≤ p → p < 4805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 4705 wits47 (by omega) rfl
private def wits48 : List ℕ := [3, 5, 5, 7, 3, 13, 43, 5, 7, 3, 11, 7, 3, 17, 11, 7, 3, 11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 11, 7, 3, 5, 5, 7, 3, 17, 13, 11, 5, 3, 11, 7, 3, 5, 5, 13, 17, 5, 31, 5]
private lemma chunk48 : ∀ p : ℕ, p % 2 = 1 → 4805 ≤ p → p < 4905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 4805 wits48 (by omega) rfl
private def wits49 : List ℕ := [7, 3, 11, 7, 3, 3, 5, 13, 17, 5, 7, 3, 13, 61, 5, 13, 13, 5, 5, 37, 11, 7, 3, 5, 17, 13, 17, 5, 7, 3, 11, 7, 3, 7, 3, 17, 13, 79, 5, 7, 3, 137, 29, 79, 23, 17, 13, 11, 5, 3]
private lemma chunk49 : ∀ p : ℕ, p % 2 = 1 → 4905 ≤ p → p < 5005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 4905 wits49 (by omega) rfl
private def wits50 : List ℕ := [29, 23, 19, 17, 11, 7, 3, 23, 19, 23, 11, 7, 3, 5, 3, 23, 5, 13, 11, 5, 3, 5, 5, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 17, 5, 13, 5, 5, 7, 3, 7, 3, 3, 11, 7, 3, 17, 13, 41, 5]
private lemma chunk50 : ∀ p : ℕ, p % 2 = 1 → 5005 ≤ p → p < 5105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 5005 wits50 (by omega) rfl
private def wits51 : List ℕ := [13, 29, 5, 31, 17, 13, 13, 5, 5, 7, 3, 5, 13, 5, 5, 3, 29, 11, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 11, 5, 3, 3, 5, 157, 11, 7, 3, 11, 7, 3, 29, 17, 13, 17, 5, 37, 5, 29, 31, 23]
private lemma chunk51 : ∀ p : ℕ, p % 2 = 1 → 5105 ≤ p → p < 5205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 5105 wits51 (by omega) rfl
private def wits52 : List ℕ := [17, 13, 11, 5, 3, 3, 19, 19, 11, 7, 3, 3, 5, 37, 11, 7, 3, 23, 5, 13, 11, 5, 3, 11, 7, 3, 17, 11, 7, 3, 29, 67, 29, 17, 13, 17, 5, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 3, 5, 7]
private lemma chunk52 : ∀ p : ℕ, p % 2 = 1 → 5205 ≤ p → p < 5305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 5205 wits52 (by omega) rfl
private def wits53 : List ℕ := [3, 13, 13, 5, 5, 37, 5, 13, 67, 5, 7, 3, 5, 5, 43, 17, 13, 13, 5, 5, 19, 17, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 43, 11, 7, 3, 17, 13, 19, 5, 11, 7, 3, 7, 3, 41, 5, 61, 29, 31]
private lemma chunk53 : ∀ p : ℕ, p % 2 = 1 → 5305 ≤ p → p < 5405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 5305 wits53 (by omega) rfl
private def wits54 : List ℕ := [37, 17, 13, 31, 5, 7, 3, 23, 5, 7, 3, 5, 3, 5, 17, 13, 17, 5, 7, 3, 13, 43, 5, 7, 3, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 7, 3, 29, 11, 7, 3, 5, 79, 5, 7, 3, 53, 5, 67, 41]
private lemma chunk54 : ∀ p : ℕ, p % 2 = 1 → 5405 ≤ p → p < 5505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 5405 wits54 (by omega) rfl
private def wits55 : List ℕ := [17, 13, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 7, 3, 19, 19, 11, 7, 3, 3, 13, 37, 5, 19, 37, 11, 7, 3, 11, 5, 3, 11, 5, 3, 3, 19, 31, 11, 7, 3, 41, 11, 7]
private lemma chunk55 : ∀ p : ℕ, p % 2 = 1 → 5505 ≤ p → p < 5605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 5505 wits55 (by omega) rfl
private def wits56 : List ℕ := [3, 29, 43, 17, 13, 13, 5, 5, 19, 5, 7, 3, 3, 11, 7, 3, 5, 43, 5, 13, 31, 5, 13, 19, 5, 7, 3, 3, 7, 3, 23, 17, 13, 11, 5, 3, 29, 11, 7, 3, 13, 19, 5, 11, 7, 3, 5, 13, 41, 5]
private lemma chunk56 : ∀ p : ℕ, p % 2 = 1 → 5605 ≤ p → p < 5705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 5605 wits56 (by omega) rfl
private def wits57 : List ℕ := [13, 23, 5, 61, 11, 7, 3, 5, 5, 37, 17, 13, 13, 5, 5, 13, 17, 5, 7, 3, 7, 3, 5, 17, 13, 17, 5, 31, 5, 23, 19, 17, 11, 7, 3, 29, 43, 29, 17, 13, 17, 5, 19, 5, 7, 3, 3, 19, 19, 11]
private lemma chunk57 : ∀ p : ℕ, p % 2 = 1 → 5705 ≤ p → p < 5805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 5705 wits57 (by omega) rfl
private def wits58 : List ℕ := [7, 3, 3, 11, 7, 3, 23, 19, 47, 11, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 11, 5, 3, 17, 11, 7, 3, 13, 61, 5, 13, 43, 5, 37, 31, 29, 23, 19, 17, 11, 7, 3, 5, 7, 3, 11, 7, 3, 5, 7]
private lemma chunk58 : ∀ p : ℕ, p % 2 = 1 → 5805 ≤ p → p < 5905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 5805 wits58 (by omega) rfl
private def wits59 : List ℕ := [3, 7, 3, 5, 5, 3, 5, 29, 61, 17, 13, 13, 5, 5, 31, 17, 13, 19, 5, 11, 7, 3, 5, 7, 3, 13, 13, 5, 5, 7, 3, 5, 3, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 5, 127, 17, 13, 13, 5, 5]
private lemma chunk59 : ∀ p : ℕ, p % 2 = 1 → 5905 ≤ p → p < 6005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 5905 wits59 (by omega) rfl
private def wits60 : List ℕ := [31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 23, 17, 13, 11, 5, 3, 23, 19, 19, 11, 7, 3, 3, 5, 3, 3, 5, 31, 41, 17, 13, 23, 5, 7, 3, 7, 3, 3, 41, 31, 41, 23, 19, 29, 11, 7, 3, 5, 37, 5]
private lemma chunk60 : ∀ p : ℕ, p % 2 = 1 → 6005 ≤ p → p < 6105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 6005 wits60 (by omega) rfl
private def wits61 : List ℕ := [17, 13, 23, 5, 13, 11, 5, 3, 11, 5, 3, 23, 5, 7, 3, 7, 3, 3, 7, 3, 11, 7, 3, 41, 17, 13, 29, 5, 7, 3, 13, 13, 5, 5, 31, 23, 19, 19, 11, 7, 3, 3, 13, 19, 5, 11, 7, 3, 7, 3]
private lemma chunk61 : ∀ p : ℕ, p % 2 = 1 → 6105 ≤ p → p < 6205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 6105 wits61 (by omega) rfl
private def wits62 : List ℕ := [3, 7, 3, 11, 7, 3, 3, 13, 31, 5, 7, 3, 29, 11, 7, 3, 5, 13, 5, 5, 7, 3, 5, 37, 5, 7, 3, 23, 5, 13, 11, 5, 3, 5, 7, 3, 23, 11, 7, 3, 7, 3, 5, 7, 3, 11, 7, 3, 11, 5]
private lemma chunk62 : ∀ p : ℕ, p % 2 = 1 → 6205 ≤ p → p < 6305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 6205 wits62 (by omega) rfl
private def wits63 : List ℕ := [3, 5, 19, 19, 11, 7, 3, 3, 5, 7, 3, 5, 13, 41, 5, 19, 23, 11, 7, 3, 7, 3, 5, 11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 67, 11, 7, 3, 5, 19, 43, 11, 7, 3, 17, 5, 19, 5, 11, 7, 3]
private lemma chunk63 : ∀ p : ℕ, p % 2 = 1 → 6305 ≤ p → p < 6405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 6305 wits63 (by omega) rfl
private def wits64 : List ℕ := [11, 7, 3, 7, 3, 11, 7, 3, 11, 7, 3, 53, 31, 31, 23, 19, 19, 11, 7, 3, 3, 5, 13, 5, 5, 7, 3, 5, 19, 41, 11, 7, 3, 11, 7, 3, 5, 43, 5, 7, 3, 5, 5, 19, 17, 11, 7, 3, 5, 3]
private lemma chunk64 : ∀ p : ℕ, p % 2 = 1 → 6405 ≤ p → p < 6505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 6405 wits64 (by omega) rfl
private def wits65 : List ℕ := [23, 19, 19, 11, 7, 3, 3, 5, 7, 3, 13, 67, 5, 31, 37, 23, 19, 31, 11, 7, 3, 5, 5, 7, 3, 11, 7, 3, 5, 37, 17, 13, 13, 5, 5, 13, 5, 5, 67, 5, 7, 3, 5, 5, 31, 29, 23, 19, 17, 11]
private lemma chunk65 : ∀ p : ℕ, p % 2 = 1 → 6505 ≤ p → p < 6605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 6505 wits65 (by omega) rfl
private def wits66 : List ℕ := [7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 17, 5, 73, 5, 31, 43, 17, 13, 31, 5, 7, 3, 11, 7, 3, 3, 13, 13, 5, 5, 7, 3, 29, 79, 53, 17, 13, 23, 5, 31, 11, 7, 3, 17, 11, 7, 3, 13, 19, 5]
private lemma chunk66 : ∀ p : ℕ, p % 2 = 1 → 6605 ≤ p → p < 6705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 6605 wits66 (by omega) rfl
private def wits67 : List ℕ := [7, 3, 3, 19, 31, 11, 7, 3, 71, 5, 7, 3, 5, 7, 3, 7, 3, 59, 5, 13, 23, 5, 79, 11, 7, 3, 23, 5, 31, 11, 7, 3, 29, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 31, 5, 7, 3, 29, 11, 7]
private lemma chunk67 : ∀ p : ℕ, p % 2 = 1 → 6705 ≤ p → p < 6805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 6705 wits67 (by omega) rfl
private def wits68 : List ℕ := [3, 5, 31, 5, 7, 3, 47, 11, 7, 3, 19, 37, 11, 7, 3, 11, 5, 3, 5, 5, 3, 3, 11, 7, 3, 11, 7, 3, 7, 3, 29, 17, 13, 17, 5, 7, 3, 5, 19, 23, 11, 7, 3, 7, 3, 17, 5, 31, 5, 23]
private lemma chunk68 : ∀ p : ℕ, p % 2 = 1 → 6805 ≤ p → p < 6905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 6805 wits68 (by omega) rfl
private def wits69 : List ℕ := [19, 17, 11, 7, 3, 11, 7, 3, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 11, 5, 3, 29, 29, 67, 17, 13, 13, 5, 5, 31, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3]
private lemma chunk69 : ∀ p : ℕ, p % 2 = 1 → 6905 ≤ p → p < 7005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 6905 wits69 (by omega) rfl
private def wits70 : List ℕ := [19, 19, 11, 7, 3, 3, 17, 13, 29, 5, 7, 3, 13, 19, 5, 11, 7, 3, 5, 67, 17, 13, 61, 5, 37, 43, 29, 31, 31, 17, 13, 19, 5, 7, 3, 3, 5, 19, 11, 7, 3, 3, 19, 61, 11, 7, 3, 23, 5, 37]
private lemma chunk70 : ∀ p : ℕ, p % 2 = 1 → 7005 ≤ p → p < 7105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 7005 wits70 (by omega) rfl
private def wits71 : List ℕ := [11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 31, 67, 23, 19, 37, 11, 7, 3, 11, 7, 3, 29, 5, 19, 17, 11, 7, 3, 5, 43, 11, 7, 3, 5, 23, 19, 47, 11, 7, 3, 17, 13, 11, 5, 3, 11, 7, 3, 5, 5]
private lemma chunk71 : ∀ p : ℕ, p % 2 = 1 → 7105 ≤ p → p < 7205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 7105 wits71 (by omega) rfl
private def wits72 : List ℕ := [13, 5, 5, 67, 5, 7, 3, 11, 5, 3, 11, 7, 3, 17, 13, 19, 5, 11, 7, 3, 13, 43, 5, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 7, 3, 7, 3, 3, 29, 61, 23, 17, 13, 11, 5, 3, 59, 23, 19, 23]
private lemma chunk72 : ∀ p : ℕ, p % 2 = 1 → 7205 ≤ p → p < 7305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 7205 wits72 (by omega) rfl
private def wits73 : List ℕ := [11, 7, 3, 5, 3, 3, 5, 19, 11, 7, 3, 3, 11, 7, 3, 13, 43, 5, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 19, 5, 7, 3, 3, 5, 7, 3, 5, 13, 5, 5, 13, 5, 5, 31, 11, 7, 3, 23, 11, 7]
private lemma chunk73 : ∀ p : ℕ, p % 2 = 1 → 7305 ≤ p → p < 7405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 7305 wits73 (by omega) rfl
private def wits74 : List ℕ := [3, 7, 3, 5, 5, 13, 17, 5, 37, 5, 17, 13, 11, 5, 3, 17, 5, 13, 5, 5, 7, 3, 31, 37, 17, 13, 37, 5, 7, 3, 17, 5, 13, 5, 5, 7, 3, 11, 7, 3, 13, 43, 5, 31, 31, 23, 19, 19, 11, 7]
private lemma chunk74 : ∀ p : ℕ, p % 2 = 1 → 7405 ≤ p → p < 7505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 7405 wits74 (by omega) rfl
private def wits75 : List ℕ := [3, 3, 13, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 11, 7, 3, 3, 5, 19, 5, 11, 7, 3, 5, 31, 11, 7, 3, 17, 5, 7, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 13, 109, 5, 7, 3, 5, 19, 31, 11]
private lemma chunk75 : ∀ p : ℕ, p % 2 = 1 → 7505 ≤ p → p < 7605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 7505 wits75 (by omega) rfl
private def wits76 : List ℕ := [7, 3, 23, 5, 7, 3, 7, 3, 17, 13, 13, 5, 5, 7, 3, 7, 3, 11, 5, 3, 17, 5, 31, 5, 7, 3, 5, 11, 7, 3, 19, 43, 11, 7, 3, 11, 5, 3, 11, 7, 3, 3, 5, 19, 5, 11, 7, 3, 11, 7]
private lemma chunk76 : ∀ p : ℕ, p % 2 = 1 → 7605 ≤ p → p < 7705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 7605 wits76 (by omega) rfl
private def wits77 : List ℕ := [3, 13, 43, 5, 13, 13, 5, 5, 19, 5, 11, 7, 3, 5, 7, 3, 19, 19, 11, 7, 3, 3, 13, 67, 5, 17, 13, 23, 5, 43, 11, 7, 3, 17, 5, 19, 5, 11, 7, 3, 11, 7, 3, 19, 43, 11, 7, 3, 5, 13]
private lemma chunk77 : ∀ p : ℕ, p % 2 = 1 → 7705 ≤ p → p < 7805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 7705 wits77 (by omega) rfl
private def wits78 : List ℕ := [19, 5, 11, 7, 3, 11, 7, 3, 5, 3, 11, 7, 3, 5, 5, 13, 5, 5, 67, 41, 37, 37, 29, 29, 31, 17, 13, 13, 5, 5, 3, 3, 11, 7, 3, 11, 7, 3, 5, 7, 3, 13, 13, 5, 5, 7, 3, 5, 7, 3]
private lemma chunk78 : ∀ p : ℕ, p % 2 = 1 → 7805 ≤ p → p < 7905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 7805 wits78 (by omega) rfl
private def wits79 : List ℕ := [7, 3, 5, 37, 61, 29, 43, 43, 17, 13, 31, 5, 19, 19, 11, 7, 3, 3, 5, 3, 11, 7, 3, 5, 7, 3, 5, 5, 37, 11, 7, 3, 53, 17, 13, 23, 5, 13, 11, 5, 3, 17, 13, 19, 5, 11, 7, 3, 5, 61]
private lemma chunk79 : ∀ p : ℕ, p % 2 = 1 → 7905 ≤ p → p < 8005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 7905 wits79 (by omega) rfl
private def wits80 : List ℕ := [23, 19, 43, 11, 7, 3, 23, 19, 19, 11, 7, 3, 3, 5, 3, 3, 13, 13, 5, 5, 7, 3, 5, 37, 5, 17, 13, 23, 5, 13, 11, 5, 3, 41, 37, 37, 29, 29, 31, 17, 13, 13, 5, 5, 3, 3, 23, 19, 29, 11]
private lemma chunk80 : ∀ p : ℕ, p % 2 = 1 → 8005 ≤ p → p < 8105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 8005 wits80 (by omega) rfl
private def wits81 : List ℕ := [7, 3, 5, 7, 3, 19, 19, 11, 7, 3, 3, 13, 43, 5, 7, 3, 59, 23, 19, 47, 11, 7, 3, 17, 13, 23, 5, 31, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 11, 7, 3, 29, 31, 31, 17, 13, 19, 5]
private lemma chunk81 : ∀ p : ℕ, p % 2 = 1 → 8105 ≤ p → p < 8205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 8105 wits81 (by omega) rfl
private def wits82 : List ℕ := [7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 3, 23, 19, 19, 11, 7, 3, 3, 5, 7, 3, 53, 31, 17, 13, 19, 5, 11, 7, 3, 17, 13, 23, 5, 7, 3, 7, 3, 5, 7, 3, 29, 29, 37, 17, 13, 13, 5, 5, 13]
private lemma chunk82 : ∀ p : ℕ, p % 2 = 1 → 8205 ≤ p → p < 8305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 8205 wits82 (by omega) rfl
private def wits83 : List ℕ := [23, 5, 13, 11, 5, 3, 17, 11, 7, 3, 7, 3, 3, 11, 7, 3, 17, 13, 11, 5, 3, 5, 5, 61, 23, 19, 73, 11, 7, 3, 11, 7, 3, 5, 13, 13, 5, 5, 61, 113, 17, 13, 53, 5, 37, 41, 17, 13, 29, 5]
private lemma chunk83 : ∀ p : ℕ, p % 2 = 1 → 8305 ≤ p → p < 8405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 8305 wits83 (by omega) rfl
private def wits84 : List ℕ := [13, 17, 5, 7, 3, 13, 37, 5, 29, 37, 29, 17, 13, 17, 5, 13, 5, 5, 7, 3, 11, 7, 3, 19, 31, 11, 7, 3, 5, 5, 7, 3, 5, 37, 17, 13, 67, 5, 17, 13, 11, 5, 3, 5, 7, 3, 17, 13, 19, 5]
private lemma chunk84 : ∀ p : ℕ, p % 2 = 1 → 8405 ≤ p → p < 8505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 8405 wits84 (by omega) rfl
private def wits85 : List ℕ := [11, 7, 3, 5, 3, 3, 7, 3, 5, 7, 3, 23, 19, 31, 11, 7, 3, 29, 11, 7, 3, 5, 19, 5, 11, 7, 3, 5, 37, 11, 7, 3, 29, 17, 13, 17, 5, 31, 5, 17, 13, 17, 5, 7, 3, 13, 13, 5, 5, 3]
private lemma chunk85 : ∀ p : ℕ, p % 2 = 1 → 8505 ≤ p → p < 8605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 8505 wits85 (by omega) rfl
private def wits86 : List ℕ := [29, 17, 13, 17, 5, 61, 5, 19, 79, 11, 7, 3, 41, 29, 61, 23, 17, 13, 11, 5, 3, 5, 19, 19, 11, 7, 3, 3, 5, 7, 3, 7, 3, 17, 5, 37, 5, 19, 31, 11, 7, 3, 5, 5, 3, 3, 7, 3, 17, 11]
private lemma chunk86 : ∀ p : ℕ, p % 2 = 1 → 8605 ≤ p → p < 8705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 8605 wits86 (by omega) rfl
private def wits87 : List ℕ := [7, 3, 13, 61, 5, 13, 37, 5, 7, 3, 17, 13, 13, 5, 5, 7, 3, 5, 7, 3, 7, 3, 11, 7, 3, 29, 5, 61, 17, 13, 43, 5, 13, 31, 5, 19, 19, 11, 7, 3, 3, 5, 3, 17, 11, 7, 3, 11, 7, 3]
private lemma chunk87 : ∀ p : ℕ, p % 2 = 1 → 8705 ≤ p → p < 8805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 8705 wits87 (by omega) rfl
private def wits88 : List ℕ := [13, 13, 5, 5, 31, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 11, 7, 3, 31, 43, 17, 13, 31, 5, 7, 3, 23, 11, 7, 3, 7, 3, 11, 5, 3, 11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 17, 13, 29, 5, 31]
private lemma chunk88 : ∀ p : ℕ, p % 2 = 1 → 8805 ≤ p → p < 8905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 8805 wits88 (by omega) rfl
private def wits89 : List ℕ := [17, 13, 19, 5, 11, 7, 3, 13, 61, 5, 13, 37, 5, 19, 37, 11, 7, 3, 29, 5, 13, 17, 5, 7, 3, 11, 7, 3, 7, 3, 29, 5, 19, 17, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 3, 23, 19, 43, 11, 7]
private lemma chunk89 : ∀ p : ℕ, p % 2 = 1 → 8905 ≤ p → p < 9005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 8905 wits89 (by omega) rfl
private def wits90 : List ℕ := [3, 29, 23, 19, 17, 11, 7, 3, 5, 3, 11, 5, 3, 59, 11, 7, 3, 11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 5, 5, 3, 47, 5, 7, 3, 19, 37, 11, 7, 3, 11, 7, 3, 17, 5, 43, 5, 13, 31, 5]
private lemma chunk90 : ∀ p : ℕ, p % 2 = 1 → 9005 ≤ p → p < 9105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 9005 wits90 (by omega) rfl
private def wits91 : List ℕ := [7, 3, 5, 7, 3, 3, 17, 13, 11, 5, 3, 3, 11, 7, 3, 17, 13, 11, 5, 3, 11, 7, 3, 5, 5, 3, 53, 11, 7, 3, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 31, 5, 19, 19, 11, 7, 3, 3, 11, 7]
private lemma chunk91 : ∀ p : ℕ, p % 2 = 1 → 9105 ≤ p → p < 9205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 9105 wits91 (by omega) rfl
private def wits92 : List ℕ := [3, 13, 43, 5, 7, 3, 5, 5, 19, 5, 7, 3, 3, 19, 37, 11, 7, 3, 11, 7, 3, 23, 5, 19, 11, 7, 3, 3, 17, 13, 11, 5, 3, 11, 7, 3, 29, 29, 31, 17, 13, 13, 5, 5, 7, 3, 23, 19, 59, 11]
private lemma chunk92 : ∀ p : ℕ, p % 2 = 1 → 9205 ≤ p → p < 9305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 9205 wits92 (by omega) rfl
private def wits93 : List ℕ := [7, 3, 19, 79, 11, 7, 3, 23, 19, 67, 11, 7, 3, 17, 5, 31, 5, 13, 19, 5, 11, 7, 3, 11, 7, 3, 5, 13, 71, 5, 13, 23, 5, 7, 3, 7, 3, 29, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 37, 53]
private lemma chunk93 : ∀ p : ℕ, p % 2 = 1 → 9305 ≤ p → p < 9405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 9305 wits93 (by omega) rfl
private def wits94 : List ℕ := [29, 97, 41, 17, 13, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 29, 37, 41, 17, 13, 23, 5, 13, 11, 5, 3, 3, 29, 37, 47, 17, 13, 41, 5, 13, 23, 5, 43, 11, 7, 3, 5, 23, 19, 23, 11, 7, 3, 7, 3]
private lemma chunk94 : ∀ p : ℕ, p % 2 = 1 → 9405 ≤ p → p < 9505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 9405 wits94 (by omega) rfl
private def wits95 : List ℕ := [3, 17, 13, 29, 5, 7, 3, 13, 31, 5, 19, 19, 11, 7, 3, 3, 5, 3, 5, 53, 31, 47, 23, 19, 101, 11, 7, 3, 17, 13, 11, 5, 3, 41, 11, 7, 3, 5, 19, 17, 11, 7, 3, 29, 73, 17, 13, 13, 5, 5]
private lemma chunk95 : ∀ p : ℕ, p % 2 = 1 → 9505 ≤ p → p < 9605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 9505 wits95 (by omega) rfl
private def wits96 : List ℕ := [3, 5, 13, 37, 5, 7, 3, 11, 7, 3, 17, 5, 31, 5, 7, 3, 59, 11, 7, 3, 11, 7, 3, 7, 3, 23, 5, 61, 11, 7, 3, 47, 41, 31, 41, 23, 19, 23, 11, 7, 3, 5, 3, 5, 5, 13, 23, 5, 19, 11]
private lemma chunk96 : ∀ p : ℕ, p % 2 = 1 → 9605 ≤ p → p < 9705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 9605 wits96 (by omega) rfl
private def wits97 : List ℕ := [7, 3, 3, 5, 3, 3, 7, 3, 5, 11, 7, 3, 5, 7, 3, 7, 3, 5, 7, 3, 11, 7, 3, 5, 37, 31, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 5, 13, 41, 5, 7, 3, 5, 79, 11, 7, 3, 5, 7, 3]
private lemma chunk97 : ∀ p : ℕ, p % 2 = 1 → 9705 ≤ p → p < 9805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 9705 wits97 (by omega) rfl
private def wits98 : List ℕ := [71, 47, 43, 59, 61, 31, 47, 23, 19, 41, 11, 7, 3, 19, 31, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 41, 5, 13, 23, 5, 13, 11, 5, 3, 5, 5, 31, 11, 7, 3, 23, 11, 7, 3, 7, 3, 11, 7]
private lemma chunk98 : ∀ p : ℕ, p % 2 = 1 → 9805 ≤ p → p < 9905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 9805 wits98 (by omega) rfl
private def wits99 : List ℕ := [3, 5, 23, 19, 17, 11, 7, 3, 11, 7, 3, 7, 3, 5, 23, 19, 17, 11, 7, 3, 23, 19, 29, 11, 7, 3, 5, 19, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5, 13, 11, 5, 3, 3, 13, 19, 5]
private lemma chunk99 : ∀ p : ℕ, p % 2 = 1 → 9905 ≤ p → p < 10005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 9905 wits99 (by omega) rfl
private def wits100 : List ℕ := [11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 13, 17, 5, 61, 5, 19, 43, 11, 7, 3, 11, 7, 3, 5, 7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 3, 11, 7, 3, 11, 7, 3, 3, 5, 19, 47, 11, 7, 3, 17, 13]
private lemma chunk100 : ∀ p : ℕ, p % 2 = 1 → 10005 ≤ p → p < 10105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 10005 wits100 (by omega) rfl
private def wits101 : List ℕ := [23, 5, 13, 11, 5, 3, 53, 11, 7, 3, 11, 7, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 29, 31, 17, 13, 13, 5, 5, 7, 3, 7, 3, 5, 7, 3, 3, 11, 7, 3, 19, 19, 11, 7, 3, 3, 5, 13, 5, 5]
private lemma chunk101 : ∀ p : ℕ, p % 2 = 1 → 10105 ≤ p → p < 10205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 10105 wits101 (by omega) rfl
private def wits102 : List ℕ := [31, 17, 13, 19, 5, 11, 7, 3, 37, 31, 29, 23, 19, 17, 11, 7, 3, 5, 61, 23, 17, 13, 11, 5, 3, 11, 7, 3, 11, 7, 3, 17, 5, 7, 3, 13, 73, 5, 31, 61, 23, 19, 61, 11, 7, 3, 5, 13, 37, 5]
private lemma chunk102 : ∀ p : ℕ, p % 2 = 1 → 10205 ≤ p → p < 10305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 10205 wits102 (by omega) rfl
private def wits103 : List ℕ := [17, 13, 23, 5, 13, 11, 5, 3, 89, 17, 13, 53, 5, 19, 41, 11, 7, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 31, 5, 13, 13, 5, 5, 3, 3, 5, 13, 11, 5, 3, 83, 11, 7, 3, 17, 13, 11, 5, 3]
private lemma chunk103 : ∀ p : ℕ, p % 2 = 1 → 10305 ≤ p → p < 10405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 10305 wits103 (by omega) rfl
private def wits104 : List ℕ := [47, 43, 31, 107, 23, 19, 23, 11, 7, 3, 7, 3, 29, 11, 7, 3, 5, 19, 5, 11, 7, 3, 5, 19, 23, 11, 7, 3, 7, 3, 17, 5, 43, 5, 13, 13, 5, 5, 19, 17, 11, 7, 3, 19, 31, 11, 7, 3, 11, 5]
private lemma chunk104 : ∀ p : ℕ, p % 2 = 1 → 10405 ≤ p → p < 10505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 10405 wits104 (by omega) rfl
private def wits105 : List ℕ := [3, 3, 5, 37, 5, 29, 67, 23, 17, 13, 11, 5, 3, 5, 23, 19, 47, 11, 7, 3, 11, 7, 3, 5, 37, 11, 7, 3, 17, 13, 13, 5, 5, 7, 3, 7, 3, 5, 7, 3, 17, 5, 13, 5, 5, 3, 17, 13, 19, 5]
private lemma chunk105 : ∀ p : ℕ, p % 2 = 1 → 10505 ≤ p → p < 10605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 10505 wits105 (by omega) rfl
private def wits106 : List ℕ := [11, 7, 3, 5, 43, 17, 13, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 5, 31, 31, 23, 19, 19, 11, 7, 3, 3, 5, 19, 53, 11, 7, 3, 5, 31, 29, 23, 19, 17, 11, 7, 3, 5, 19, 5, 7, 3, 3, 5, 13]
private lemma chunk106 : ∀ p : ℕ, p % 2 = 1 → 10605 ≤ p → p < 10705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 10605 wits106 (by omega) rfl
private def wits107 : List ℕ := [23, 5, 73, 11, 7, 3, 47, 29, 61, 41, 17, 13, 23, 5, 37, 11, 7, 3, 5, 5, 3, 5, 5, 19, 11, 7, 3, 3, 7, 3, 29, 23, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 11, 5, 3, 11, 5, 3, 11, 5]
private lemma chunk107 : ∀ p : ℕ, p % 2 = 1 → 10705 ≤ p → p < 10805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 10705 wits107 (by omega) rfl
private def wits108 : List ℕ := [3, 3, 29, 61, 23, 17, 13, 11, 5, 3, 11, 7, 3, 11, 7, 3, 53, 5, 19, 41, 11, 7, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 31, 5, 7, 3, 29, 5, 7, 3, 13, 43, 5, 13, 13, 5, 5, 19, 11]
private lemma chunk108 : ∀ p : ℕ, p % 2 = 1 → 10805 ≤ p → p < 10905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 10805 wits108 (by omega) rfl
private def wits109 : List ℕ := [7, 3, 3, 17, 13, 11, 5, 3, 17, 5, 13, 5, 5, 19, 5, 11, 7, 3, 11, 7, 3, 17, 13, 41, 5, 19, 23, 11, 7, 3, 7, 3, 5, 19, 31, 11, 7, 3, 29, 11, 7, 3, 13, 31, 5, 7, 3, 5, 11, 7]
private lemma chunk109 : ∀ p : ℕ, p % 2 = 1 → 10905 ≤ p → p < 11005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 10905 wits109 (by omega) rfl
private def wits110 : List ℕ := [3, 13, 13, 5, 5, 7, 3, 13, 31, 5, 13, 13, 5, 5, 7, 3, 5, 13, 11, 5, 3, 17, 11, 7, 3, 13, 19, 5, 7, 3, 3, 13, 19, 5, 7, 3, 3, 13, 31, 5, 19, 19, 11, 7, 3, 3, 53, 31, 71, 23]
private lemma chunk110 : ∀ p : ℕ, p % 2 = 1 → 11005 ≤ p → p < 11105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 11005 wits110 (by omega) rfl
private def wits111 : List ℕ := [19, 59, 11, 7, 3, 17, 13, 41, 5, 13, 23, 5, 13, 11, 5, 3, 3, 5, 61, 5, 13, 13, 5, 5, 37, 59, 29, 31, 47, 17, 13, 47, 5, 7, 3, 17, 13, 11, 5, 3, 11, 7, 3, 59, 5, 7, 3, 11, 7, 3]
private lemma chunk111 : ∀ p : ℕ, p % 2 = 1 → 11105 ≤ p → p < 11205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 11105 wits111 (by omega) rfl
private def wits112 : List ℕ := [23, 19, 23, 11, 7, 3, 7, 3, 5, 7, 3, 29, 11, 7, 3, 11, 7, 3, 19, 127, 11, 7, 3, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 3, 47, 41, 31, 53, 23, 19, 23, 11, 7]
private lemma chunk112 : ∀ p : ℕ, p % 2 = 1 → 11205 ≤ p → p < 11305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 11205 wits112 (by omega) rfl
private def wits113 : List ℕ := [3, 5, 3, 17, 11, 7, 3, 5, 37, 5, 19, 37, 11, 7, 3, 29, 5, 13, 17, 5, 7, 3, 11, 7, 3, 7, 3, 3, 5, 13, 11, 5, 3, 41, 5, 19, 23, 11, 7, 3, 7, 3, 5, 5, 31, 17, 13, 13, 5, 5]
private lemma chunk113 : ∀ p : ℕ, p % 2 = 1 → 11305 ≤ p → p < 11405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 11305 wits113 (by omega) rfl
private def wits114 : List ℕ := [7, 3, 41, 31, 137, 23, 19, 23, 11, 7, 3, 5, 3, 59, 5, 7, 3, 23, 19, 107, 11, 7, 3, 5, 31, 11, 7, 3, 41, 11, 7, 3, 5, 19, 17, 11, 7, 3, 11, 7, 3, 19, 43, 11, 7, 3, 17, 5, 19, 5]
private lemma chunk114 : ∀ p : ℕ, p % 2 = 1 → 11405 ≤ p → p < 11505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 11405 wits114 (by omega) rfl
private def wits115 : List ℕ := [7, 3, 3, 5, 3, 11, 5, 3, 11, 7, 3, 3, 5, 19, 5, 11, 7, 3, 5, 13, 41, 5, 19, 29, 11, 7, 3, 13, 37, 5, 13, 67, 5, 17, 13, 17, 5, 31, 5, 7, 3, 23, 11, 7, 3, 7, 3, 3, 7, 3]
private lemma chunk115 : ∀ p : ℕ, p % 2 = 1 → 11505 ≤ p → p < 11605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 11505 wits115 (by omega) rfl
private def wits116 : List ℕ := [17, 13, 61, 5, 43, 61, 17, 13, 37, 5, 19, 37, 11, 7, 3, 23, 5, 13, 11, 5, 3, 3, 13, 19, 5, 11, 7, 3, 5, 7, 3, 5, 19, 29, 11, 7, 3, 11, 7, 3, 29, 43, 53, 17, 13, 41, 5, 19, 29, 11]
private lemma chunk116 : ∀ p : ℕ, p % 2 = 1 → 11605 ≤ p → p < 11705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 11605 wits116 (by omega) rfl
private def wits117 : List ℕ := [7, 3, 13, 37, 5, 17, 13, 59, 5, 13, 23, 5, 73, 11, 7, 3, 23, 19, 67, 11, 7, 3, 11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 11, 7, 3, 7, 3, 3, 5, 37, 11, 7, 3, 11, 7, 3, 5, 5, 7, 3]
private lemma chunk117 : ∀ p : ℕ, p % 2 = 1 → 11705 ≤ p → p < 11805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 11705 wits117 (by omega) rfl
private def wits118 : List ℕ := [13, 13, 5, 5, 3, 3, 29, 31, 29, 17, 13, 17, 5, 7, 3, 7, 3, 11, 5, 3, 29, 47, 43, 17, 13, 31, 5, 23, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 5, 7, 3, 53, 11, 7, 3, 11, 7, 3, 11, 7]
private lemma chunk118 : ∀ p : ℕ, p % 2 = 1 → 11805 ≤ p → p < 11905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 11805 wits118 (by omega) rfl
private def wits119 : List ℕ := [3, 5, 13, 5, 5, 3, 23, 19, 31, 11, 7, 3, 11, 7, 3, 3, 5, 31, 5, 7, 3, 5, 11, 7, 3, 7, 3, 11, 7, 3, 41, 23, 19, 29, 11, 7, 3, 13, 19, 5, 7, 3, 3, 11, 7, 3, 7, 3, 5, 13]
private lemma chunk119 : ∀ p : ℕ, p % 2 = 1 → 11905 ≤ p → p < 12005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 11905 wits119 (by omega) rfl
private def wits120 : List ℕ := [13, 5, 5, 7, 3, 13, 37, 5, 7, 3, 11, 7, 3, 29, 5, 7, 3, 5, 31, 5, 7, 3, 5, 5, 3, 3, 7, 3, 11, 7, 3, 3, 13, 37, 5, 19, 43, 11, 7, 3, 11, 5, 3, 41, 11, 7, 3, 5, 37, 17]
private lemma chunk120 : ∀ p : ℕ, p % 2 = 1 → 12005 ≤ p → p < 12105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 12005 wits120 (by omega) rfl
private def wits121 : List ℕ := [13, 37, 5, 7, 3, 17, 5, 13, 5, 5, 31, 83, 23, 19, 71, 11, 7, 3, 47, 31, 47, 23, 19, 71, 11, 7, 3, 11, 7, 3, 7, 3, 41, 17, 13, 23, 5, 13, 11, 5, 3, 5, 13, 31, 5, 17, 13, 23, 5, 7]
private lemma chunk121 : ∀ p : ℕ, p % 2 = 1 → 12105 ≤ p → p < 12205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 12105 wits121 (by omega) rfl
private def wits122 : List ℕ := [3, 5, 3, 17, 13, 13, 5, 5, 31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 7, 3, 29, 5, 7, 3, 13, 13, 5, 5, 43, 17, 13, 31, 5, 23, 19, 53, 11, 7, 3, 17, 13, 29, 5]
private lemma chunk122 : ∀ p : ℕ, p % 2 = 1 → 12205 ≤ p → p < 12305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 12205 wits122 (by omega) rfl
private def wits123 : List ℕ := [13, 17, 5, 37, 5, 29, 37, 53, 17, 13, 41, 5, 13, 29, 5, 7, 3, 5, 67, 5, 7, 3, 11, 7, 3, 23, 19, 31, 11, 7, 3, 29, 11, 7, 3, 13, 13, 5, 5, 43, 11, 7, 3, 11, 7, 3, 5, 11, 7, 3]
private lemma chunk123 : ∀ p : ℕ, p % 2 = 1 → 12305 ≤ p → p < 12405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 12305 wits123 (by omega) rfl
private def wits124 : List ℕ := [11, 7, 3, 19, 97, 11, 7, 3, 5, 5, 67, 5, 19, 61, 11, 7, 3, 11, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 13, 13, 5, 5, 7, 3, 11, 7, 3, 23, 19, 59, 11, 7]
private lemma chunk124 : ∀ p : ℕ, p % 2 = 1 → 12405 ≤ p → p < 12505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 12405 wits124 (by omega) rfl
private def wits125 : List ℕ := [3, 17, 13, 11, 5, 3, 3, 19, 31, 11, 7, 3, 29, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 37, 17, 13, 31, 5, 7, 3, 17, 5, 7, 3, 13, 73, 5, 7, 3, 29, 43, 31, 17, 13]
private lemma chunk125 : ∀ p : ℕ, p % 2 = 1 → 12505 ≤ p → p < 12605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 12505 wits125 (by omega) rfl
private def wits126 : List ℕ := [19, 5, 11, 7, 3, 7, 3, 5, 5, 7, 3, 7, 3, 41, 37, 31, 29, 23, 19, 17, 11, 7, 3, 5, 3, 11, 7, 3, 17, 13, 13, 5, 5, 7, 3, 7, 3, 53, 5, 7, 3, 17, 13, 29, 5, 19, 17, 11, 7, 3]
private lemma chunk126 : ∀ p : ℕ, p % 2 = 1 → 12605 ≤ p → p < 12705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 12605 wits126 (by omega) rfl
private def wits127 : List ℕ := [13, 43, 5, 17, 13, 17, 5, 19, 5, 7, 3, 3, 5, 7, 3, 53, 67, 59, 41, 37, 47, 29, 43, 59, 17, 13, 23, 5, 19, 11, 7, 3, 3, 19, 31, 11, 7, 3, 17, 11, 7, 3, 5, 7, 3, 11, 7, 3, 7, 3]
private lemma chunk127 : ∀ p : ℕ, p % 2 = 1 → 12705 ≤ p → p < 12805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 12705 wits127 (by omega) rfl
private def wits128 : List ℕ := [11, 7, 3, 11, 7, 3, 5, 5, 31, 11, 7, 3, 59, 5, 7, 3, 5, 163, 11, 7, 3, 23, 5, 31, 11, 7, 3, 23, 11, 7, 3, 7, 3, 5, 13, 13, 5, 5, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 17, 13]
private lemma chunk128 : ∀ p : ℕ, p % 2 = 1 → 12805 ≤ p → p < 12905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 12805 wits128 (by omega) rfl
private def wits129 : List ℕ := [31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 17, 13, 31, 5, 7, 3, 29, 11, 7, 3, 13, 19, 5, 11, 7, 3, 5, 13, 11, 5, 3, 5, 5, 61, 5, 19, 43, 11, 7, 3, 11, 7, 3, 17, 11, 7, 3, 5, 19, 11]
private lemma chunk129 : ∀ p : ℕ, p % 2 = 1 → 12905 ≤ p → p < 13005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 12905 wits129 (by omega) rfl
private def wits130 : List ℕ := [7, 3, 3, 7, 3, 11, 7, 3, 11, 7, 3, 29, 41, 37, 17, 13, 37, 5, 17, 13, 17, 5, 13, 5, 5, 3, 5, 23, 19, 83, 11, 7, 3, 11, 7, 3, 7, 3, 41, 5, 7, 3, 5, 7, 3, 13, 43, 5, 7, 3]
private lemma chunk130 : ∀ p : ℕ, p % 2 = 1 → 13005 ≤ p → p < 13105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 13005 wits130 (by omega) rfl
private def wits131 : List ℕ := [17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5, 31, 23, 19, 19, 11, 7, 3, 3, 11, 7, 3, 7, 3, 3, 17, 13, 17, 5, 19, 5, 11, 7, 3, 13, 31, 5, 17, 13, 29, 5, 7, 3, 5, 19, 5, 11]
private lemma chunk131 : ∀ p : ℕ, p % 2 = 1 → 13105 ≤ p → p < 13205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 13105 wits131 (by omega) rfl
private def wits132 : List ℕ := [7, 3, 5, 37, 5, 7, 3, 11, 7, 3, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 3, 11, 7, 3, 43, 43, 17, 13, 31, 5, 19, 19, 11, 7, 3, 3, 11, 7, 3, 17, 13, 59, 5, 7, 3, 29, 31, 41]
private lemma chunk132 : ∀ p : ℕ, p % 2 = 1 → 13205 ≤ p → p < 13305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 13205 wits132 (by omega) rfl
private def wits133 : List ℕ := [17, 13, 23, 5, 7, 3, 7, 3, 5, 23, 19, 29, 11, 7, 3, 11, 7, 3, 5, 7, 3, 5, 3, 11, 5, 3, 3, 5, 7, 3, 7, 3, 83, 17, 13, 71, 5, 19, 59, 11, 7, 3, 5, 19, 47, 11, 7, 3, 11, 7]
private lemma chunk133 : ∀ p : ℕ, p % 2 = 1 → 13305 ≤ p → p < 13405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 13305 wits133 (by omega) rfl
private def wits134 : List ℕ := [3, 7, 3, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 17, 13, 11, 5, 3, 11, 5, 3, 53, 5, 19, 41, 11, 7, 3, 5, 61, 17, 13, 13, 5, 5, 3, 5, 23, 19, 101, 11, 7, 3, 5, 7, 3, 17, 13, 29, 5]
private lemma chunk134 : ∀ p : ℕ, p % 2 = 1 → 13405 ≤ p → p < 13505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 13405 wits134 (by omega) rfl
private def wits135 : List ℕ := [7, 3, 13, 37, 5, 13, 43, 5, 17, 13, 11, 5, 3, 5, 7, 3, 3, 13, 61, 5, 13, 13, 5, 5, 3, 17, 13, 61, 5, 17, 13, 107, 5, 37, 107, 29, 37, 53, 17, 13, 41, 5, 13, 29, 5, 7, 3, 13, 37, 5]
private lemma chunk135 : ∀ p : ℕ, p % 2 = 1 → 13505 ≤ p → p < 13605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 13505 wits135 (by omega) rfl
private def wits136 : List ℕ := [29, 67, 23, 17, 13, 11, 5, 3, 11, 7, 3, 5, 13, 19, 5, 7, 3, 3, 17, 13, 47, 5, 31, 59, 23, 19, 23, 11, 7, 3, 7, 3, 23, 19, 61, 11, 7, 3, 5, 31, 37, 23, 19, 67, 11, 7, 3, 11, 5, 3]
private lemma chunk136 : ∀ p : ℕ, p % 2 = 1 → 13605 ≤ p → p < 13705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 13605 wits136 (by omega) rfl
private def wits137 : List ℕ := [17, 13, 13, 5, 5, 7, 3, 11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 5, 23, 19, 47, 11, 7, 3, 17, 13, 11, 5, 3, 11, 5, 3, 41, 5, 31, 29, 23, 19, 17, 11, 7, 3, 29, 31, 41, 17, 13, 29, 5]
private lemma chunk137 : ∀ p : ℕ, p % 2 = 1 → 13705 ≤ p → p < 13805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 13705 wits137 (by omega) rfl
private def wits138 : List ℕ := [7, 3, 13, 31, 5, 17, 13, 53, 5, 7, 3, 19, 31, 11, 7, 3, 17, 11, 7, 3, 7, 3, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 7, 3, 5, 13, 11, 5, 3, 5, 5, 7, 3]
private lemma chunk138 : ∀ p : ℕ, p % 2 = 1 → 13805 ≤ p → p < 13905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 13805 wits138 (by omega) rfl
private def wits139 : List ℕ := [7, 3, 5, 5, 67, 17, 13, 13, 5, 5, 43, 29, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 17, 11, 7, 3, 23, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 5, 17, 13, 23, 5, 19, 11, 7, 3, 3, 17, 13]
private lemma chunk139 : ∀ p : ℕ, p % 2 = 1 → 13905 ≤ p → p < 14005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 13905 wits139 (by omega) rfl
private def wits140 : List ℕ := [17, 5, 13, 5, 5, 67, 17, 13, 67, 5, 7, 3, 11, 7, 3, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 13, 37, 5, 29, 37, 53, 17, 13, 41, 5, 13, 29, 5, 19, 17, 11, 7, 3, 19, 43, 11, 7, 3, 17, 5]
private lemma chunk140 : ∀ p : ℕ, p % 2 = 1 → 14005 ≤ p → p < 14105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 14005 wits140 (by omega) rfl
private def wits141 : List ℕ := [19, 5, 11, 7, 3, 47, 43, 41, 37, 31, 29, 23, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 11, 5, 3, 41, 5, 31, 29, 23, 19, 17, 11, 7, 3, 37, 79, 29, 31, 37, 17, 13, 31, 5, 7, 3, 17, 5, 7, 3]
private lemma chunk141 : ∀ p : ℕ, p % 2 = 1 → 14105 ≤ p → p < 14205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 14105 wits141 (by omega) rfl
private def wits142 : List ℕ := [19, 19, 11, 7, 3, 3, 5, 61, 5, 17, 13, 23, 5, 31, 11, 7, 3, 59, 11, 7, 3, 5, 19, 11, 7, 3, 3, 19, 19, 11, 7, 3, 3, 5, 3, 23, 5, 13, 11, 5, 3, 5, 13, 37, 5, 7, 3, 5, 5, 13]
private lemma chunk142 : ∀ p : ℕ, p % 2 = 1 → 14205 ≤ p → p < 14305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 14205 wits142 (by omega) rfl
private def wits143 : List ℕ := [11, 5, 3, 5, 5, 13, 23, 5, 7, 3, 7, 3, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 157, 5, 13, 37, 5, 7, 3, 23, 17, 13, 11, 5, 3, 5, 13, 31, 5, 19, 19, 11, 7, 3, 3, 13, 19, 5, 7]
private lemma chunk143 : ∀ p : ℕ, p % 2 = 1 → 14305 ≤ p → p < 14405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 14305 wits143 (by omega) rfl
private def wits144 : List ℕ := [3, 3, 19, 37, 11, 7, 3, 5, 17, 13, 17, 5, 13, 5, 5, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 11, 7, 3, 5, 7, 3, 83, 11, 7, 3, 11, 7, 3, 17, 13, 47, 5, 31, 41, 23, 19, 23, 11, 7, 3]
private lemma chunk144 : ∀ p : ℕ, p % 2 = 1 → 14405 ≤ p → p < 14505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 14405 wits144 (by omega) rfl
private def wits145 : List ℕ := [7, 3, 3, 5, 7, 3, 29, 109, 17, 13, 13, 5, 5, 61, 11, 7, 3, 23, 19, 37, 11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 7, 3, 29, 5, 7, 3, 13, 43, 5, 7, 3, 5, 13, 19, 5, 11, 7, 3, 5, 3]
private lemma chunk145 : ∀ p : ℕ, p % 2 = 1 → 14505 ≤ p → p < 14605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 14505 wits145 (by omega) rfl
private def wits146 : List ℕ := [11, 7, 3, 29, 5, 13, 17, 5, 61, 5, 19, 43, 11, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 31, 5, 17, 13, 29, 5, 7, 3, 5, 61, 5, 17, 13, 29, 5, 37, 17, 13, 13, 5, 5, 3, 11, 5, 3, 41, 5]
private lemma chunk146 : ∀ p : ℕ, p % 2 = 1 → 14605 ≤ p → p < 14705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 14605 wits146 (by omega) rfl
private def wits147 : List ℕ := [13, 23, 5, 7, 3, 7, 3, 5, 11, 7, 3, 19, 43, 11, 7, 3, 53, 5, 19, 41, 11, 7, 3, 29, 31, 17, 13, 13, 5, 5, 7, 3, 29, 31, 23, 17, 13, 11, 5, 3, 3, 7, 3, 5, 13, 43, 5, 13, 31, 5]
private lemma chunk147 : ∀ p : ℕ, p % 2 = 1 → 14705 ≤ p → p < 14805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 14705 wits147 (by omega) rfl
private def wits148 : List ℕ := [19, 19, 11, 7, 3, 3, 7, 3, 29, 17, 13, 17, 5, 7, 3, 13, 43, 5, 41, 31, 71, 23, 19, 59, 11, 7, 3, 5, 19, 107, 11, 7, 3, 11, 7, 3, 5, 3, 41, 23, 19, 29, 11, 7, 3, 13, 43, 5, 17, 13]
private lemma chunk148 : ∀ p : ℕ, p % 2 = 1 → 14805 ≤ p → p < 14905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 14805 wits148 (by omega) rfl
private def wits149 : List ℕ := [23, 5, 19, 11, 7, 3, 3, 13, 31, 5, 13, 13, 5, 5, 7, 3, 5, 3, 101, 31, 31, 23, 19, 19, 11, 7, 3, 3, 5, 103, 17, 13, 73, 5, 13, 61, 5, 31, 67, 17, 13, 37, 5, 7, 3, 23, 17, 13, 11, 5]
private lemma chunk149 : ∀ p : ℕ, p % 2 = 1 → 14905 ≤ p → p < 15005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 14905 wits149 (by omega) rfl
private def wits150 : List ℕ := [3, 83, 11, 7, 3, 17, 13, 53, 5, 13, 41, 5, 13, 29, 5, 19, 17, 11, 7, 3, 7, 3, 5, 7, 3, 3, 5, 19, 11, 7, 3, 3, 23, 19, 23, 11, 7, 3, 7, 3, 11, 7, 3, 5, 11, 7, 3, 5, 67, 5]
private lemma chunk150 : ∀ p : ℕ, p % 2 = 1 → 15005 ≤ p → p < 15105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 15005 wits150 (by omega) rfl
private def wits151 : List ℕ := [13, 79, 5, 19, 43, 11, 7, 3, 11, 7, 3, 5, 11, 7, 3, 23, 19, 29, 11, 7, 3, 13, 43, 5, 7, 3, 5, 5, 19, 41, 11, 7, 3, 5, 43, 17, 13, 31, 5, 23, 19, 17, 11, 7, 3, 13, 37, 5, 29, 43]
private lemma chunk151 : ∀ p : ℕ, p % 2 = 1 → 15105 ≤ p → p < 15205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 15105 wits151 (by omega) rfl
private def wits152 : List ℕ := [17, 13, 13, 5, 5, 19, 59, 11, 7, 3, 17, 13, 11, 5, 3, 23, 17, 13, 11, 5, 3, 3, 11, 7, 3, 7, 3, 11, 7, 3, 23, 5, 19, 11, 7, 3, 3, 19, 31, 11, 7, 3, 53, 11, 7, 3, 37, 73, 29, 31]
private lemma chunk152 : ∀ p : ℕ, p % 2 = 1 → 15205 ≤ p → p < 15305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 15205 wits152 (by omega) rfl
private def wits153 : List ℕ := [61, 17, 13, 67, 5, 7, 3, 5, 7, 3, 11, 7, 3, 41, 5, 7, 3, 11, 7, 3, 7, 3, 5, 5, 7, 3, 13, 151, 5, 31, 43, 23, 19, 31, 11, 7, 3, 5, 11, 7, 3, 7, 3, 47, 17, 13, 23, 5, 7, 3]
private lemma chunk153 : ∀ p : ℕ, p % 2 = 1 → 15305 ≤ p → p < 15405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 15305 wits153 (by omega) rfl
private def wits154 : List ℕ := [7, 3, 11, 7, 3, 11, 5, 3, 11, 5, 3, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 17, 13, 29, 5, 31, 17, 13, 19, 5, 7, 3, 3, 7, 3, 83, 17, 13, 71, 5, 7, 3, 5, 31, 47, 23, 19, 41, 11, 7]
private lemma chunk154 : ∀ p : ℕ, p % 2 = 1 → 15405 ≤ p → p < 15505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 15405 wits154 (by omega) rfl
private def wits155 : List ℕ := [3, 5, 61, 11, 7, 3, 5, 13, 37, 5, 13, 37, 5, 7, 3, 11, 5, 3, 41, 5, 31, 29, 23, 19, 17, 11, 7, 3, 17, 13, 17, 5, 13, 5, 5, 3, 5, 19, 19, 11, 7, 3, 3, 7, 3, 3, 29, 61, 17, 13]
private lemma chunk155 : ∀ p : ℕ, p % 2 = 1 → 15505 ≤ p → p < 15605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 15505 wits155 (by omega) rfl
private def wits156 : List ℕ := [13, 5, 5, 31, 5, 7, 3, 11, 5, 3, 3, 5, 13, 5, 5, 7, 3, 29, 37, 41, 17, 13, 23, 5, 13, 11, 5, 3, 5, 7, 3, 3, 19, 37, 11, 7, 3, 29, 17, 13, 17, 5, 13, 5, 5, 3, 3, 71, 67, 71]
private lemma chunk156 : ∀ p : ℕ, p % 2 = 1 → 15605 ≤ p → p < 15705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 15605 wits156 (by omega) rfl
private def wits157 : List ℕ := [59, 67, 59, 47, 43, 47, 43, 31, 47, 23, 19, 23, 11, 7, 3, 7, 3, 3, 7, 3, 23, 17, 13, 11, 5, 3, 3, 13, 19, 5, 11, 7, 3, 5, 37, 17, 13, 43, 5, 7, 3, 53, 5, 19, 41, 11, 7, 3, 5, 37]
private lemma chunk157 : ∀ p : ℕ, p % 2 = 1 → 15705 ≤ p → p < 15805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 15705 wits157 (by omega) rfl
private def wits158 : List ℕ := [17, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 5, 5, 61, 17, 13, 43, 5, 13, 31, 5, 23, 19, 17, 11, 7, 3, 5, 3, 11, 7, 3, 29, 5, 19, 17, 11, 7, 3, 23, 19, 71, 11, 7, 3, 5, 19, 47, 11]
private lemma chunk158 : ∀ p : ℕ, p % 2 = 1 → 15805 ≤ p → p < 15905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 15805 wits158 (by omega) rfl
private def wits159 : List ℕ := [7, 3, 29, 37, 23, 17, 13, 11, 5, 3, 23, 5, 151, 11, 7, 3, 17, 5, 109, 5, 17, 13, 59, 5, 67, 47, 43, 73, 41, 31, 43, 23, 19, 31, 11, 7, 3, 5, 11, 7, 3, 7, 3, 47, 5, 13, 83, 5, 7, 3]
private lemma chunk159 : ∀ p : ℕ, p % 2 = 1 → 15905 ≤ p → p < 16005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 15905 wits159 (by omega) rfl
private def wits160 : List ℕ := [17, 13, 11, 5, 3, 29, 17, 13, 17, 5, 7, 3, 5, 7, 3, 7, 3, 5, 7, 3, 29, 5, 19, 17, 11, 7, 3, 23, 19, 17, 11, 7, 3, 17, 13, 23, 5, 31, 11, 7, 3, 17, 5, 7, 3, 13, 19, 5, 11, 7]
private lemma chunk160 : ∀ p : ℕ, p % 2 = 1 → 16005 ≤ p → p < 16105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 16005 wits160 (by omega) rfl
private def wits161 : List ℕ := [3, 19, 19, 11, 7, 3, 3, 13, 19, 5, 7, 3, 3, 37, 31, 29, 23, 19, 17, 11, 7, 3, 5, 7, 3, 11, 7, 3, 5, 37, 11, 7, 3, 11, 7, 3, 5, 5, 7, 3, 7, 3, 3, 19, 37, 11, 7, 3, 11, 5]
private lemma chunk161 : ∀ p : ℕ, p % 2 = 1 → 16105 ≤ p → p < 16205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 16105 wits161 (by omega) rfl
private def wits162 : List ℕ := [3, 29, 5, 7, 3, 11, 7, 3, 37, 61, 17, 13, 73, 5, 13, 37, 5, 13, 79, 5, 7, 3, 5, 5, 31, 23, 17, 13, 11, 5, 3, 3, 23, 19, 17, 11, 7, 3, 7, 3, 3, 5, 31, 5, 17, 13, 17, 5, 7, 3]
private lemma chunk162 : ∀ p : ℕ, p % 2 = 1 → 16205 ≤ p → p < 16305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 16205 wits162 (by omega) rfl
private def wits163 : List ℕ := [11, 7, 3, 11, 7, 3, 13, 79, 5, 7, 3, 53, 29, 31, 41, 17, 13, 29, 5, 7, 3, 13, 19, 5, 7, 3, 3, 31, 61, 23, 19, 37, 11, 7, 3, 29, 17, 13, 17, 5, 13, 5, 5, 7, 3, 7, 3, 3, 29, 37]
private lemma chunk163 : ∀ p : ℕ, p % 2 = 1 → 16305 ≤ p → p < 16405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 16305 wits163 (by omega) rfl
private def wits164 : List ℕ := [23, 17, 13, 11, 5, 3, 5, 5, 67, 23, 19, 79, 11, 7, 3, 17, 13, 31, 5, 23, 19, 17, 11, 7, 3, 7, 3, 23, 11, 7, 3, 5, 3, 29, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 7, 3, 5, 31, 11, 7]
private lemma chunk164 : ∀ p : ℕ, p % 2 = 1 → 16405 ≤ p → p < 16505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 16405 wits164 (by omega) rfl
private def wits165 : List ℕ := [3, 23, 5, 7, 3, 7, 3, 11, 7, 3, 3, 17, 13, 11, 5, 3, 17, 5, 31, 5, 17, 13, 53, 5, 7, 3, 5, 31, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 17, 13, 11, 5, 3, 17, 5, 13, 5, 5, 109, 5]
private lemma chunk165 : ∀ p : ℕ, p % 2 = 1 → 16505 ≤ p → p < 16605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 16505 wits165 (by omega) rfl
private def wits166 : List ℕ := [13, 73, 5, 67, 61, 17, 13, 73, 5, 41, 37, 47, 29, 67, 23, 17, 13, 11, 5, 3, 11, 7, 3, 29, 5, 7, 3, 11, 7, 3, 13, 13, 5, 5, 3, 3, 5, 19, 29, 11, 7, 3, 13, 31, 5, 13, 19, 5, 7, 3]
private lemma chunk166 : ∀ p : ℕ, p % 2 = 1 → 16605 ≤ p → p < 16705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 16605 wits166 (by omega) rfl
private def wits167 : List ℕ := [3, 13, 43, 5, 31, 31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 17, 5, 43, 5, 7, 3, 53, 5, 19, 23, 11, 7, 3, 7, 3, 3, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 3, 5, 3, 11, 5, 3, 11, 7]
private lemma chunk167 : ∀ p : ℕ, p % 2 = 1 → 16705 ≤ p → p < 16805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 16705 wits167 (by omega) rfl
private def wits168 : List ℕ := [3, 3, 5, 7, 3, 7, 3, 3, 5, 67, 29, 59, 109, 17, 13, 43, 5, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 7, 3, 11, 5, 3, 3, 17, 13, 29, 5, 7, 3, 11, 7, 3]
private lemma chunk168 : ∀ p : ℕ, p % 2 = 1 → 16805 ≤ p → p < 16905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 16805 wits168 (by omega) rfl
private def wits169 : List ℕ := [17, 13, 11, 5, 3, 41, 17, 13, 29, 5, 7, 3, 5, 31, 5, 19, 19, 11, 7, 3, 3, 17, 13, 29, 5, 13, 17, 5, 19, 5, 7, 3, 3, 19, 73, 11, 7, 3, 5, 31, 61, 23, 19, 37, 11, 7, 3, 41, 17, 13]
private lemma chunk169 : ∀ p : ℕ, p % 2 = 1 → 16905 ≤ p → p < 17005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 16905 wits169 (by omega) rfl
private def wits170 : List ℕ := [23, 5, 13, 11, 5, 3, 5, 19, 19, 11, 7, 3, 3, 61, 61, 53, 53, 79, 41, 37, 37, 29, 29, 109, 17, 13, 13, 5, 5, 3, 11, 7, 3, 5, 11, 7, 3, 13, 97, 5, 13, 37, 5, 29, 31, 23, 17, 13, 11, 5]
private lemma chunk170 : ∀ p : ℕ, p % 2 = 1 → 17005 ≤ p → p < 17105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 17005 wits170 (by omega) rfl
private def wits171 : List ℕ := [3, 3, 13, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 5, 7, 3, 23, 5, 19, 11, 7, 3, 3, 11, 7, 3, 5, 19, 5, 11, 7, 3, 13, 19, 5, 11, 7, 3, 5, 3, 11, 7, 3, 47, 17, 13, 89, 5, 19, 23]
private lemma chunk171 : ∀ p : ℕ, p % 2 = 1 → 17105 ≤ p → p < 17205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 17105 wits171 (by omega) rfl
private def wits172 : List ℕ := [11, 7, 3, 7, 3, 41, 5, 19, 29, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 13, 11, 5, 3, 11, 5, 3, 5, 19, 61, 11, 7, 3, 5, 7, 3, 41, 29, 31, 29, 17, 13, 17, 5, 7, 3, 13, 13, 5, 5, 7]
private lemma chunk172 : ∀ p : ℕ, p % 2 = 1 → 17205 ≤ p → p < 17305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 17205 wits172 (by omega) rfl
private def wits173 : List ℕ := [3, 17, 13, 29, 5, 19, 17, 11, 7, 3, 17, 13, 29, 5, 7, 3, 5, 43, 5, 7, 3, 53, 5, 19, 23, 11, 7, 3, 7, 3, 17, 5, 19, 5, 11, 7, 3, 5, 19, 41, 11, 7, 3, 37, 61, 17, 13, 43, 5, 13]
private lemma chunk173 : ∀ p : ℕ, p % 2 = 1 → 17305 ≤ p → p < 17405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 17305 wits173 (by omega) rfl
private def wits174 : List ℕ := [31, 5, 23, 19, 17, 11, 7, 3, 5, 3, 47, 17, 13, 101, 5, 7, 3, 5, 31, 11, 7, 3, 41, 11, 7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 19, 61, 11, 7, 3, 41, 37, 37, 29, 29, 67, 17]
private lemma chunk174 : ∀ p : ℕ, p % 2 = 1 → 17405 ≤ p → p < 17505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 17405 wits174 (by omega) rfl
private def wits175 : List ℕ := [13, 13, 5, 5, 43, 23, 17, 13, 11, 5, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 17, 5, 13, 5, 5, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 3, 5, 13, 59, 5, 31, 47, 23, 19, 41, 11, 7, 3, 19, 61]
private lemma chunk175 : ∀ p : ℕ, p % 2 = 1 → 17505 ≤ p → p < 17605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 17505 wits175 (by omega) rfl
private def wits176 : List ℕ := [11, 7, 3, 5, 31, 37, 17, 13, 37, 5, 7, 3, 23, 5, 13, 11, 5, 3, 29, 5, 37, 17, 13, 37, 5, 7, 3, 5, 5, 13, 23, 5, 43, 11, 7, 3, 47, 5, 19, 41, 11, 7, 3, 11, 7, 3, 7, 3, 5, 13]
private lemma chunk176 : ∀ p : ℕ, p % 2 = 1 → 17605 ≤ p → p < 17705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 17605 wits176 (by omega) rfl
private def wits177 : List ℕ := [13, 5, 5, 109, 11, 7, 3, 11, 5, 3, 11, 7, 3, 29, 41, 37, 17, 13, 61, 5, 17, 13, 11, 5, 3, 11, 7, 3, 5, 5, 3, 3, 5, 31, 23, 19, 19, 11, 7, 3, 3, 17, 13, 11, 5, 3, 3, 5, 127, 11]
private lemma chunk177 : ∀ p : ℕ, p % 2 = 1 → 17705 ≤ p → p < 17805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 17705 wits177 (by omega) rfl
private def wits178 : List ℕ := [7, 3, 53, 107, 103, 41, 37, 109, 29, 31, 79, 17, 13, 67, 5, 7, 3, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 11, 7, 3, 17, 13, 59, 5, 7, 3, 5, 13, 41, 5, 31, 23, 19, 19, 11, 7, 3, 3, 7, 3]
private lemma chunk178 : ∀ p : ℕ, p % 2 = 1 → 17805 ≤ p → p < 17905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 17805 wits178 (by omega) rfl
private def wits179 : List ℕ := [29, 17, 13, 17, 5, 7, 3, 13, 37, 5, 13, 43, 5, 7, 3, 29, 5, 19, 17, 11, 7, 3, 13, 31, 5, 13, 19, 5, 11, 7, 3, 17, 13, 41, 5, 13, 23, 5, 7, 3, 7, 3, 5, 11, 7, 3, 5, 13, 5, 5]
private lemma chunk179 : ∀ p : ℕ, p % 2 = 1 → 17905 ≤ p → p < 18005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 17905 wits179 (by omega) rfl
private def wits180 : List ℕ := [3, 3, 19, 61, 11, 7, 3, 23, 19, 37, 11, 7, 3, 5, 7, 3, 23, 5, 79, 11, 7, 3, 11, 5, 3, 41, 17, 13, 29, 5, 7, 3, 13, 19, 5, 11, 7, 3, 29, 43, 17, 13, 13, 5, 5, 19, 23, 11, 7, 3]
private lemma chunk180 : ∀ p : ℕ, p % 2 = 1 → 18005 ≤ p → p < 18105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 18005 wits180 (by omega) rfl
private def wits181 : List ℕ := [7, 3, 11, 7, 3, 11, 7, 3, 71, 5, 13, 23, 5, 7, 3, 7, 3, 29, 11, 7, 3, 5, 43, 5, 7, 3, 5, 23, 19, 17, 11, 7, 3, 11, 7, 3, 19, 31, 11, 7, 3, 59, 5, 7, 3, 43, 73, 53, 31, 61]
private lemma chunk181 : ∀ p : ℕ, p % 2 = 1 → 18105 ≤ p → p < 18205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 18105 wits181 (by omega) rfl
private def wits182 : List ℕ := [23, 19, 61, 11, 7, 3, 17, 13, 31, 5, 7, 3, 11, 5, 3, 3, 5, 19, 11, 7, 3, 3, 29, 61, 17, 13, 13, 5, 5, 3, 11, 7, 3, 17, 5, 13, 5, 5, 37, 5, 13, 13, 5, 5, 13, 17, 5, 31, 5, 23]
private lemma chunk182 : ∀ p : ℕ, p % 2 = 1 → 18205 ≤ p → p < 18305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 18205 wits182 (by omega) rfl
private def wits183 : List ℕ := [19, 23, 11, 7, 3, 7, 3, 5, 11, 7, 3, 17, 13, 29, 5, 7, 3, 5, 31, 5, 7, 3, 11, 7, 3, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 5, 13, 11, 5, 3, 5, 5, 3, 53, 11, 7, 3]
private lemma chunk183 : ∀ p : ℕ, p % 2 = 1 → 18305 ≤ p → p < 18405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 18305 wits183 (by omega) rfl
private def wits184 : List ℕ := [11, 7, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 37, 5, 7, 3, 23, 5, 13, 11, 5, 3, 11, 7, 3, 5, 5, 7, 3, 13, 13, 5, 5, 67, 23, 19, 61, 11, 7, 3, 5, 19, 31, 11, 7, 3, 5, 11, 7]
private lemma chunk184 : ∀ p : ℕ, p % 2 = 1 → 18405 ≤ p → p < 18505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 18405 wits184 (by omega) rfl
private def wits185 : List ℕ := [3, 5, 3, 17, 13, 19, 5, 11, 7, 3, 7, 3, 3, 61, 31, 17, 13, 19, 5, 11, 7, 3, 19, 37, 11, 7, 3, 5, 17, 13, 29, 5, 43, 17, 13, 31, 5, 13, 19, 5, 11, 7, 3, 7, 3, 11, 5, 3, 41, 11]
private lemma chunk185 : ∀ p : ℕ, p % 2 = 1 → 18505 ≤ p → p < 18605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 18505 wits185 (by omega) rfl
private def wits186 : List ℕ := [7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 19, 19, 11, 7, 3, 3, 29, 31, 23, 17, 13, 11, 5, 3, 3, 7, 3, 17, 11, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 53, 5, 19, 41, 11, 7, 3, 11, 7, 3]
private lemma chunk186 : ∀ p : ℕ, p % 2 = 1 → 18605 ≤ p → p < 18705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 18605 wits186 (by omega) rfl
private def wits187 : List ℕ := [13, 79, 5, 19, 37, 11, 7, 3, 5, 17, 13, 29, 5, 31, 17, 13, 19, 5, 7, 3, 3, 7, 3, 5, 5, 7, 3, 11, 7, 3, 7, 3, 11, 5, 3, 11, 7, 3, 5, 5, 3, 5, 11, 7, 3, 17, 13, 59, 5, 13]
private lemma chunk187 : ∀ p : ℕ, p % 2 = 1 → 18705 ≤ p → p < 18805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 18705 wits187 (by omega) rfl
private def wits188 : List ℕ := [23, 5, 31, 11, 7, 3, 23, 5, 7, 3, 7, 3, 5, 29, 181, 23, 17, 13, 11, 5, 3, 5, 19, 79, 11, 7, 3, 29, 59, 73, 17, 13, 43, 5, 37, 31, 29, 23, 19, 17, 11, 7, 3, 17, 13, 23, 5, 13, 11, 5]
private lemma chunk188 : ∀ p : ℕ, p % 2 = 1 → 18805 ≤ p → p < 18905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 18805 wits188 (by omega) rfl
private def wits189 : List ℕ := [3, 17, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 17, 5, 19, 5, 11, 7, 3, 7, 3, 53, 5, 61, 41, 37, 73, 29, 31, 37, 17, 13, 97, 5, 7, 3, 5, 5, 31, 17, 13, 13, 5, 5, 3, 3, 13, 37, 5]
private lemma chunk189 : ∀ p : ℕ, p % 2 = 1 → 18905 ≤ p → p < 19005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 18905 wits189 (by omega) rfl
private def wits190 : List ℕ := [29, 139, 29, 17, 13, 17, 5, 31, 5, 7, 3, 29, 11, 7, 3, 13, 79, 5, 31, 67, 23, 19, 79, 11, 7, 3, 5, 31, 31, 23, 19, 19, 11, 7, 3, 3, 13, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 3, 17, 13]
private lemma chunk190 : ∀ p : ℕ, p % 2 = 1 → 19005 ≤ p → p < 19105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 19005 wits190 (by omega) rfl
private def wits191 : List ℕ := [29, 5, 13, 17, 5, 7, 3, 23, 19, 41, 11, 7, 3, 11, 7, 3, 7, 3, 5, 13, 13, 5, 5, 19, 11, 7, 3, 3, 5, 3, 3, 17, 13, 29, 5, 43, 17, 13, 31, 5, 7, 3, 53, 11, 7, 3, 37, 61, 29, 41]
private lemma chunk191 : ∀ p : ℕ, p % 2 = 1 → 19105 ≤ p → p < 19205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 19105 wits191 (by omega) rfl
private def wits192 : List ℕ := [37, 17, 13, 31, 5, 17, 13, 11, 5, 3, 3, 5, 3, 107, 101, 31, 83, 23, 19, 71, 11, 7, 3, 41, 37, 47, 29, 43, 47, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 3, 23, 19, 31, 11, 7, 3, 17, 5, 7, 3]
private lemma chunk192 : ∀ p : ℕ, p % 2 = 1 → 19205 ≤ p → p < 19305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 19205 wits192 (by omega) rfl
private def wits193 : List ℕ := [19, 37, 11, 7, 3, 23, 5, 13, 11, 5, 3, 17, 11, 7, 3, 7, 3, 29, 11, 7, 3, 5, 13, 5, 5, 3, 23, 5, 7, 3, 7, 3, 11, 5, 3, 17, 13, 103, 5, 17, 13, 17, 5, 79, 5, 13, 67, 5, 19, 61]
private lemma chunk193 : ∀ p : ℕ, p % 2 = 1 → 19305 ≤ p → p < 19405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 19305 wits193 (by omega) rfl
private def wits194 : List ℕ := [11, 7, 3, 11, 7, 3, 5, 13, 19, 5, 11, 7, 3, 5, 7, 3, 17, 13, 41, 5, 13, 23, 5, 19, 11, 7, 3, 3, 11, 7, 3, 19, 103, 11, 7, 3, 5, 13, 31, 5, 7, 3, 41, 11, 7, 3, 29, 43, 17, 13]
private lemma chunk194 : ∀ p : ℕ, p % 2 = 1 → 19405 ≤ p → p < 19505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 19405 wits194 (by omega) rfl
private def wits195 : List ℕ := [13, 5, 5, 19, 17, 11, 7, 3, 5, 43, 29, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 5, 5, 7, 3, 5, 43, 11, 7, 3, 5, 19, 19, 11, 7, 3, 3, 19, 43, 11, 7, 3, 17, 5, 19, 5, 11, 7, 3]
private lemma chunk195 : ∀ p : ℕ, p % 2 = 1 → 19505 ≤ p → p < 19605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 19505 wits195 (by omega) rfl
private def wits196 : List ℕ := [7, 3, 11, 5, 3, 3, 5, 3, 59, 5, 43, 47, 43, 31, 47, 23, 19, 23, 11, 7, 3, 7, 3, 11, 7, 3, 3, 5, 19, 17, 11, 7, 3, 17, 13, 17, 5, 13, 5, 5, 3, 23, 5, 37, 11, 7, 3, 11, 7, 3]
private lemma chunk196 : ∀ p : ℕ, p % 2 = 1 → 19605 ≤ p → p < 19705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 19605 wits196 (by omega) rfl
private def wits197 : List ℕ := [29, 5, 43, 17, 13, 13, 5, 5, 19, 5, 11, 7, 3, 37, 37, 29, 29, 31, 17, 13, 13, 5, 5, 7, 3, 11, 7, 3, 19, 37, 11, 7, 3, 89, 5, 13, 53, 5, 7, 3, 11, 7, 3, 37, 37, 17, 13, 61, 5, 13]
private lemma chunk197 : ∀ p : ℕ, p % 2 = 1 → 19705 ≤ p → p < 19805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 19705 wits197 (by omega) rfl
private def wits198 : List ℕ := [13, 5, 5, 37, 5, 29, 37, 29, 17, 13, 17, 5, 13, 5, 5, 79, 5, 31, 37, 17, 13, 67, 5, 7, 3, 17, 5, 31, 5, 7, 3, 107, 11, 7, 3, 11, 7, 3, 7, 3, 29, 5, 13, 17, 5, 31, 5, 23, 19, 23]
private lemma chunk198 : ∀ p : ℕ, p % 2 = 1 → 19805 ≤ p → p < 19905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 19805 wits198 (by omega) rfl
private def wits199 : List ℕ := [11, 7, 3, 5, 3, 11, 5, 3, 5, 11, 7, 3, 5, 7, 3, 7, 3, 5, 5, 43, 11, 7, 3, 107, 23, 19, 23, 11, 7, 3, 7, 3, 41, 11, 7, 3, 17, 13, 17, 5, 13, 5, 5, 7, 3, 19, 19, 11, 7, 3]
private lemma chunk199 : ∀ p : ℕ, p % 2 = 1 → 19905 ≤ p → p < 20005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 19905 wits199 (by omega) rfl
private def wits200 : List ℕ := [3, 17, 13, 17, 5, 7, 3, 61, 109, 17, 13, 73, 5, 31, 61, 17, 13, 73, 5, 7, 3, 5, 13, 61, 5, 13, 13, 5, 5, 3, 23, 17, 13, 11, 5, 3, 23, 5, 7, 3, 7, 3, 11, 7, 3, 3, 19, 43, 11, 7]
private lemma chunk200 : ∀ p : ℕ, p % 2 = 1 → 20005 ≤ p → p < 20105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 20005 wits200 (by omega) rfl
private def wits201 : List ℕ := [3, 17, 13, 19, 5, 7, 3, 3, 11, 7, 3, 23, 19, 89, 11, 7, 3, 5, 7, 3, 53, 67, 53, 41, 37, 41, 29, 43, 29, 17, 13, 17, 5, 19, 5, 7, 3, 3, 61, 61, 17, 13, 109, 5, 37, 37, 29, 29, 31, 17]
private lemma chunk201 : ∀ p : ℕ, p % 2 = 1 → 20105 ≤ p → p < 20205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 20105 wits201 (by omega) rfl
private def wits202 : List ℕ := [13, 13, 5, 5, 3, 3, 37, 61, 17, 13, 37, 5, 13, 31, 5, 13, 13, 5, 5, 7, 3, 5, 31, 5, 13, 19, 5, 11, 7, 3, 13, 43, 5, 17, 13, 41, 5, 19, 29, 11, 7, 3, 5, 127, 5, 7, 3, 11, 7, 3]
private lemma chunk202 : ∀ p : ℕ, p % 2 = 1 → 20205 ≤ p → p < 20305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 20205 wits202 (by omega) rfl
private def wits203 : List ℕ := [17, 13, 19, 5, 11, 7, 3, 59, 67, 47, 43, 43, 41, 31, 31, 23, 19, 19, 11, 7, 3, 3, 11, 7, 3, 29, 37, 41, 17, 13, 29, 5, 13, 17, 5, 13, 5, 5, 61, 5, 17, 13, 23, 5, 37, 11, 7, 3, 11, 7]
private lemma chunk203 : ∀ p : ℕ, p % 2 = 1 → 20305 ≤ p → p < 20405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 20305 wits203 (by omega) rfl
private def wits204 : List ℕ := [3, 5, 5, 7, 3, 11, 7, 3, 5, 3, 3, 13, 103, 5, 13, 13, 5, 5, 67, 11, 7, 3, 5, 31, 43, 17, 13, 31, 5, 7, 3, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 19, 61, 11, 7, 3, 17, 13, 37, 5]
private lemma chunk204 : ∀ p : ℕ, p % 2 = 1 → 20405 ≤ p → p < 20505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 20405 wits204 (by omega) rfl
private def wits205 : List ℕ := [7, 3, 5, 17, 13, 17, 5, 13, 5, 5, 7, 3, 19, 19, 11, 7, 3, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 13, 19, 5, 11, 7, 3, 7, 3, 11, 7, 3, 17, 11, 7, 3, 5, 7, 3, 11, 7, 3, 11, 7]
private lemma chunk205 : ∀ p : ℕ, p % 2 = 1 → 20505 ≤ p → p < 20605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 20505 wits205 (by omega) rfl
private def wits206 : List ℕ := [3, 7, 3, 5, 5, 3, 23, 5, 109, 11, 7, 3, 5, 7, 3, 11, 7, 3, 17, 13, 43, 5, 43, 31, 83, 23, 19, 23, 11, 7, 3, 7, 3, 47, 5, 7, 3, 23, 19, 23, 11, 7, 3, 5, 3, 23, 5, 13, 11, 5]
private lemma chunk206 : ∀ p : ℕ, p % 2 = 1 → 20605 ≤ p → p < 20705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 20605 wits206 (by omega) rfl
private def wits207 : List ℕ := [3, 29, 61, 31, 17, 13, 19, 5, 11, 7, 3, 13, 61, 5, 13, 37, 5, 13, 31, 5, 17, 13, 23, 5, 7, 3, 5, 3, 17, 13, 13, 5, 5, 7, 3, 29, 43, 53, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 7, 3]
private lemma chunk207 : ∀ p : ℕ, p % 2 = 1 → 20705 ≤ p → p < 20805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 20705 wits207 (by omega) rfl
private def wits208 : List ℕ := [7, 3, 3, 5, 43, 11, 7, 3, 5, 5, 19, 5, 11, 7, 3, 11, 7, 3, 5, 43, 29, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 47, 5, 7, 3, 23, 19, 23, 11, 7, 3, 7, 3]
private lemma chunk208 : ∀ p : ℕ, p % 2 = 1 → 20805 ≤ p → p < 20905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 20805 wits208 (by omega) rfl
private def wits209 : List ℕ := [3, 29, 31, 29, 17, 13, 17, 5, 7, 3, 13, 43, 5, 17, 13, 17, 5, 19, 5, 7, 3, 3, 5, 67, 5, 17, 13, 23, 5, 31, 11, 7, 3, 5, 7, 3, 3, 11, 7, 3, 11, 7, 3, 17, 13, 23, 5, 19, 11, 7]
private lemma chunk209 : ∀ p : ℕ, p % 2 = 1 → 20905 ≤ p → p < 21005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 20905 wits209 (by omega) rfl
private def wits210 : List ℕ := [3, 3, 5, 61, 17, 13, 37, 5, 19, 37, 11, 7, 3, 11, 5, 3, 83, 5, 7, 3, 11, 7, 3, 29, 73, 29, 17, 13, 17, 5, 67, 5, 19, 37, 11, 7, 3, 11, 7, 3, 11, 5, 3, 5, 7, 3, 3, 11, 7, 3]
private lemma chunk210 : ∀ p : ℕ, p % 2 = 1 → 21005 ≤ p → p < 21105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 21005 wits210 (by omega) rfl
private def wits211 : List ℕ := [11, 7, 3, 5, 13, 53, 5, 19, 41, 11, 7, 3, 23, 19, 17, 11, 7, 3, 11, 7, 3, 5, 61, 5, 17, 13, 17, 5, 37, 5, 7, 3, 11, 7, 3, 23, 5, 79, 11, 7, 3, 5, 13, 61, 5, 7, 3, 5, 5, 3]
private lemma chunk211 : ∀ p : ℕ, p % 2 = 1 → 21105 ≤ p → p < 21205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 21105 wits211 (by omega) rfl
private def wits212 : List ℕ := [23, 19, 19, 11, 7, 3, 3, 5, 19, 5, 7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 19, 5, 11, 7, 3, 23, 19, 53, 11, 7, 3, 23, 19, 29, 11, 7, 3, 11, 7, 3, 7, 3, 11, 7, 3, 53, 17, 13, 41, 5]
private lemma chunk212 : ∀ p : ℕ, p % 2 = 1 → 21205 ≤ p → p < 21305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 21205 wits212 (by omega) rfl
private def wits213 : List ℕ := [31, 29, 23, 19, 17, 11, 7, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 3, 7, 3, 17, 5, 19, 5, 11, 7, 3, 5, 31, 5, 17, 13, 29, 5, 7, 3, 13, 19, 5, 7, 3, 3, 23, 19, 23]
private lemma chunk213 : ∀ p : ℕ, p % 2 = 1 → 21305 ≤ p → p < 21405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 21305 wits213 (by omega) rfl
private def wits214 : List ℕ := [11, 7, 3, 7, 3, 11, 5, 3, 11, 7, 3, 5, 5, 37, 71, 29, 79, 23, 17, 13, 11, 5, 3, 41, 17, 13, 23, 5, 7, 3, 7, 3, 5, 11, 7, 3, 7, 3, 5, 13, 19, 5, 11, 7, 3, 13, 19, 5, 11, 7]
private lemma chunk214 : ∀ p : ℕ, p % 2 = 1 → 21405 ≤ p → p < 21505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 21405 wits214 (by omega) rfl
private def wits215 : List ℕ := [3, 5, 19, 29, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 37, 23, 19, 73, 11, 7, 3, 23, 5, 31, 11, 7, 3, 41, 11, 7, 3, 17, 13, 17, 5, 73, 5, 19, 61, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5, 17]
private lemma chunk215 : ∀ p : ℕ, p % 2 = 1 → 21505 ≤ p → p < 21605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 21505 wits215 (by omega) rfl
private def wits216 : List ℕ := [13, 23, 5, 61, 11, 7, 3, 23, 19, 37, 11, 7, 3, 29, 5, 13, 17, 5, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 89, 5, 61, 107, 53, 61, 53, 41, 37, 41, 29, 31, 29, 17, 13, 17, 5, 7, 3, 5, 79, 5]
private lemma chunk216 : ∀ p : ℕ, p % 2 = 1 → 21605 ≤ p → p < 21705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 21605 wits216 (by omega) rfl
private def wits217 : List ℕ := [17, 13, 23, 5, 31, 11, 7, 3, 101, 5, 7, 3, 23, 19, 107, 11, 7, 3, 5, 13, 53, 5, 19, 41, 11, 7, 3, 23, 19, 17, 11, 7, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 13, 31, 5, 7, 3, 11, 5, 3]
private lemma chunk217 : ∀ p : ℕ, p % 2 = 1 → 21705 ≤ p → p < 21805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 21705 wits217 (by omega) rfl
private def wits218 : List ℕ := [3, 13, 31, 5, 7, 3, 17, 11, 7, 3, 11, 7, 3, 7, 3, 41, 17, 13, 29, 5, 31, 17, 13, 19, 5, 7, 3, 3, 31, 61, 23, 19, 43, 11, 7, 3, 5, 19, 19, 11, 7, 3, 3, 5, 3, 3, 7, 3, 89, 47]
private lemma chunk218 : ∀ p : ℕ, p % 2 = 1 → 21805 ≤ p → p < 21905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 21805 wits218 (by omega) rfl
private def wits219 : List ℕ := [43, 53, 71, 31, 41, 23, 19, 29, 11, 7, 3, 13, 31, 5, 23, 19, 17, 11, 7, 3, 23, 19, 53, 11, 7, 3, 19, 43, 11, 7, 3, 17, 5, 19, 5, 11, 7, 3, 7, 3, 3, 13, 13, 5, 5, 7, 3, 19, 19, 11]
private lemma chunk219 : ∀ p : ℕ, p % 2 = 1 → 21905 ≤ p → p < 22005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 21905 wits219 (by omega) rfl
private def wits220 : List ℕ := [7, 3, 3, 5, 3, 11, 7, 3, 11, 7, 3, 5, 13, 61, 5, 17, 13, 11, 5, 3, 11, 7, 3, 17, 5, 13, 5, 5, 7, 3, 29, 37, 41, 17, 13, 29, 5, 13, 17, 5, 19, 5, 11, 7, 3, 11, 7, 3, 5, 43]
private lemma chunk220 : ∀ p : ℕ, p % 2 = 1 → 22005 ≤ p → p < 22105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 22005 wits220 (by omega) rfl
private def wits221 : List ℕ := [11, 7, 3, 41, 23, 19, 23, 11, 7, 3, 7, 3, 5, 5, 3, 3, 5, 3, 11, 7, 3, 89, 53, 79, 83, 41, 37, 53, 29, 31, 41, 17, 13, 29, 5, 7, 3, 13, 19, 5, 11, 7, 3, 7, 3, 59, 23, 19, 47, 11]
private lemma chunk221 : ∀ p : ℕ, p % 2 = 1 → 22105 ≤ p → p < 22205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 22105 wits221 (by omega) rfl
private def wits222 : List ℕ := [7, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 29, 43, 29, 17, 13, 17, 5, 19, 5, 7, 3, 3, 5, 13, 23, 5, 13, 11, 5, 3, 3, 5, 7, 3, 13, 67, 5, 17, 13, 17, 5, 43, 5, 31, 31, 23, 19, 19, 11]
private lemma chunk222 : ∀ p : ℕ, p % 2 = 1 → 22205 ≤ p → p < 22305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 22205 wits222 (by omega) rfl
private def wits223 : List ℕ := [7, 3, 3, 11, 7, 3, 7, 3, 5, 5, 7, 3, 29, 37, 17, 13, 13, 5, 5, 13, 11, 5, 3, 71, 5, 19, 59, 11, 7, 3, 11, 7, 3, 11, 7, 3, 17, 13, 11, 5, 3, 3, 11, 7, 3, 7, 3, 11, 7, 3]
private lemma chunk223 : ∀ p : ℕ, p % 2 = 1 → 22305 ≤ p → p < 22405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 22305 wits223 (by omega) rfl
private def wits224 : List ℕ := [29, 5, 61, 17, 13, 13, 5, 5, 37, 5, 17, 13, 29, 5, 13, 17, 5, 31, 5, 7, 3, 23, 11, 7, 3, 7, 3, 41, 5, 13, 23, 5, 139, 11, 7, 3, 5, 5, 157, 5, 13, 13, 5, 5, 67, 17, 13, 79, 5, 7]
private lemma chunk224 : ∀ p : ℕ, p % 2 = 1 → 22405 ≤ p → p < 22505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 22405 wits224 (by omega) rfl
private def wits225 : List ℕ := [3, 47, 43, 31, 101, 23, 19, 23, 11, 7, 3, 7, 3, 59, 11, 7, 3, 5, 37, 41, 29, 37, 23, 17, 13, 11, 5, 3, 5, 5, 7, 3, 23, 19, 101, 11, 7, 3, 17, 13, 11, 5, 3, 107, 5, 7, 3, 61, 31, 41]
private lemma chunk225 : ∀ p : ℕ, p % 2 = 1 → 22505 ≤ p → p < 22605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 22505 wits225 (by omega) rfl
private def wits226 : List ℕ := [23, 19, 29, 11, 7, 3, 13, 43, 5, 13, 13, 5, 5, 19, 23, 11, 7, 3, 7, 3, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 7, 3, 3, 19, 31, 11, 7, 3, 41, 11, 7, 3, 11, 7, 3, 13, 19, 5, 11, 7]
private lemma chunk226 : ∀ p : ℕ, p % 2 = 1 → 22605 ≤ p → p < 22705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 22605 wits226 (by omega) rfl
private def wits227 : List ℕ := [3, 13, 73, 5, 7, 3, 5, 43, 61, 107, 31, 37, 23, 19, 31, 11, 7, 3, 41, 5, 7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 11, 7, 3, 3, 11, 7, 3, 17, 13, 11, 5, 3, 23, 5, 43, 11, 7]
private lemma chunk227 : ∀ p : ℕ, p % 2 = 1 → 22705 ≤ p → p < 22805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 22705 wits227 (by omega) rfl
private def wits228 : List ℕ := [3, 17, 13, 19, 5, 11, 7, 3, 17, 13, 17, 5, 19, 5, 7, 3, 3, 13, 97, 5, 7, 3, 53, 5, 31, 41, 23, 19, 29, 11, 7, 3, 13, 37, 5, 7, 3, 5, 5, 13, 47, 5, 43, 41, 31, 31, 23, 19, 19, 11]
private lemma chunk228 : ∀ p : ℕ, p % 2 = 1 → 22805 ≤ p → p < 22905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 22805 wits228 (by omega) rfl
private def wits229 : List ℕ := [7, 3, 3, 5, 7, 3, 7, 3, 11, 7, 3, 89, 5, 7, 3, 17, 13, 71, 5, 7, 3, 59, 61, 41, 37, 43, 29, 31, 31, 17, 13, 19, 5, 7, 3, 3, 5, 13, 17, 5, 19, 5, 11, 7, 3, 31, 67, 23, 19, 43]
private lemma chunk229 : ∀ p : ℕ, p % 2 = 1 → 22905 ≤ p → p < 23005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 22905 wits229 (by omega) rfl
private def wits230 : List ℕ := [11, 7, 3, 5, 23, 19, 17, 11, 7, 3, 11, 7, 3, 11, 7, 3, 17, 13, 11, 5, 3, 5, 5, 31, 41, 23, 19, 23, 11, 7, 3, 7, 3, 5, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 13, 29, 5, 31, 17, 13]
private lemma chunk230 : ∀ p : ℕ, p % 2 = 1 → 23005 ≤ p → p < 23105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 23005 wits230 (by omega) rfl
private def wits231 : List ℕ := [19, 5, 11, 7, 3, 7, 3, 23, 19, 61, 11, 7, 3, 11, 5, 3, 5, 23, 19, 23, 11, 7, 3, 5, 3, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 31, 97, 23, 19, 73, 11, 7, 3, 17, 13, 61, 5, 13, 37, 5]
private lemma chunk231 : ∀ p : ℕ, p % 2 = 1 → 23105 ≤ p → p < 23205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 23105 wits231 (by omega) rfl
private def wits232 : List ℕ := [29, 37, 23, 17, 13, 11, 5, 3, 5, 5, 7, 3, 13, 37, 5, 7, 3, 11, 7, 3, 17, 5, 13, 5, 5, 13, 53, 5, 37, 23, 19, 67, 11, 7, 3, 17, 5, 31, 5, 7, 3, 17, 11, 7, 3, 11, 7, 3, 17, 13]
private lemma chunk232 : ∀ p : ℕ, p % 2 = 1 → 23205 ≤ p → p < 23305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 23205 wits232 (by omega) rfl
private def wits233 : List ℕ := [23, 5, 31, 11, 7, 3, 5, 5, 7, 3, 13, 37, 5, 17, 13, 11, 5, 3, 5, 5, 13, 29, 5, 67, 17, 13, 13, 5, 5, 31, 17, 13, 13, 5, 5, 7, 3, 11, 7, 3, 37, 37, 29, 29, 31, 17, 13, 13, 5, 5]
private lemma chunk233 : ∀ p : ℕ, p % 2 = 1 → 23305 ≤ p → p < 23405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 23305 wits233 (by omega) rfl
private def wits234 : List ℕ := [7, 3, 11, 7, 3, 23, 19, 23, 11, 7, 3, 7, 3, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 17, 13, 23, 5, 79, 11, 7, 3, 23, 19, 109, 11, 7, 3, 59, 31, 31, 23, 19, 19, 11, 7, 3, 3, 19, 109, 11]
private lemma chunk234 : ∀ p : ℕ, p % 2 = 1 → 23405 ≤ p → p < 23505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 23405 wits234 (by omega) rfl
private def wits235 : List ℕ := [7, 3, 23, 19, 31, 11, 7, 3, 17, 5, 7, 3, 29, 31, 53, 17, 13, 41, 5, 7, 3, 17, 13, 17, 5, 13, 5, 5, 7, 3, 7, 3, 5, 5, 3, 11, 7, 3, 59, 23, 19, 47, 11, 7, 3, 17, 13, 23, 5, 31]
private lemma chunk235 : ∀ p : ℕ, p % 2 = 1 → 23505 ≤ p → p < 23605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 23505 wits235 (by omega) rfl
private def wits236 : List ℕ := [11, 7, 3, 29, 11, 7, 3, 13, 37, 5, 19, 43, 11, 7, 3, 17, 5, 19, 5, 7, 3, 3, 5, 7, 3, 7, 3, 71, 17, 13, 23, 5, 13, 11, 5, 3, 53, 5, 19, 23, 11, 7, 3, 5, 3, 17, 13, 19, 5, 11]
private lemma chunk236 : ∀ p : ℕ, p % 2 = 1 → 23605 ≤ p → p < 23705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 23605 wits236 (by omega) rfl
private def wits237 : List ℕ := [7, 3, 13, 19, 5, 11, 7, 3, 17, 13, 41, 5, 43, 29, 31, 31, 17, 13, 19, 5, 7, 3, 3, 5, 7, 3, 7, 3, 5, 7, 3, 29, 5, 67, 17, 13, 37, 5, 7, 3, 11, 7, 3, 17, 5, 19, 5, 11, 7, 3]
private lemma chunk237 : ∀ p : ℕ, p % 2 = 1 → 23705 ≤ p → p < 23805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 23705 wits237 (by omega) rfl
private def wits238 : List ℕ := [13, 43, 5, 7, 3, 23, 5, 19, 11, 7, 3, 3, 23, 19, 47, 11, 7, 3, 17, 13, 11, 5, 3, 11, 5, 3, 3, 19, 19, 11, 7, 3, 3, 37, 31, 29, 23, 19, 17, 11, 7, 3, 13, 37, 5, 7, 3, 11, 5, 3]
private lemma chunk238 : ∀ p : ℕ, p % 2 = 1 → 23805 ≤ p → p < 23905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 23805 wits238 (by omega) rfl
private def wits239 : List ℕ := [47, 5, 19, 47, 11, 7, 3, 5, 61, 11, 7, 3, 11, 7, 3, 11, 7, 3, 29, 17, 13, 17, 5, 31, 5, 7, 3, 29, 11, 7, 3, 5, 13, 5, 5, 13, 23, 5, 7, 3, 7, 3, 3, 41, 31, 59, 23, 19, 47, 11]
private lemma chunk239 : ∀ p : ℕ, p % 2 = 1 → 23905 ≤ p → p < 24005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 23905 wits239 (by omega) rfl
private def wits240 : List ℕ := [7, 3, 5, 7, 3, 19, 97, 11, 7, 3, 23, 19, 61, 11, 7, 3, 5, 13, 37, 5, 19, 37, 11, 7, 3, 11, 5, 3, 41, 5, 67, 23, 19, 37, 11, 7, 3, 5, 17, 13, 17, 5, 19, 5, 7, 3, 3, 23, 19, 41]
private lemma chunk240 : ∀ p : ℕ, p % 2 = 1 → 24005 ≤ p → p < 24105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 24005 wits240 (by omega) rfl
private def wits241 : List ℕ := [11, 7, 3, 17, 13, 17, 5, 43, 5, 13, 31, 5, 13, 19, 5, 11, 7, 3, 17, 13, 23, 5, 13, 11, 5, 3, 23, 19, 19, 11, 7, 3, 3, 11, 7, 3, 17, 13, 47, 5, 13, 23, 5, 31, 11, 7, 3, 11, 5, 3]
private lemma chunk241 : ∀ p : ℕ, p % 2 = 1 → 24105 ≤ p → p < 24205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 24105 wits241 (by omega) rfl
private def wits242 : List ℕ := [3, 23, 19, 41, 11, 7, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 5, 3, 5, 5, 7, 3, 29, 31, 17, 13, 13, 5, 5, 7, 3, 5, 3, 29, 17, 13, 17, 5, 31, 5, 19, 19, 11, 7, 3, 3, 17, 13, 17, 5]
private lemma chunk242 : ∀ p : ℕ, p % 2 = 1 → 24205 ≤ p → p < 24305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 24205 wits242 (by omega) rfl
private def wits243 : List ℕ := [13, 5, 5, 109, 23, 17, 13, 11, 5, 3, 11, 7, 3, 11, 7, 3, 3, 53, 79, 47, 41, 37, 53, 29, 61, 23, 17, 13, 11, 5, 3, 17, 13, 19, 5, 7, 3, 3, 5, 13, 11, 5, 3, 5, 13, 19, 5, 11, 7, 3]
private lemma chunk243 : ∀ p : ℕ, p % 2 = 1 → 24305 ≤ p → p < 24405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 24305 wits243 (by omega) rfl
private def wits244 : List ℕ := [7, 3, 3, 37, 31, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 13, 73, 5, 7, 3, 17, 13, 139, 5, 41, 37, 59, 29, 31, 47, 17, 13, 53, 5, 7, 3, 19, 31, 11, 7, 3, 17, 11, 7, 3, 13, 37, 5, 7, 3]
private lemma chunk244 : ∀ p : ℕ, p % 2 = 1 → 24405 ≤ p → p < 24505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 24405 wits244 (by omega) rfl
private def wits245 : List ℕ := [23, 5, 13, 11, 5, 3, 3, 5, 61, 11, 7, 3, 11, 7, 3, 11, 7, 3, 41, 17, 13, 23, 5, 7, 3, 7, 3, 3, 17, 13, 41, 5, 19, 29, 11, 7, 3, 11, 7, 3, 7, 3, 23, 11, 7, 3, 5, 3, 5, 5]
private lemma chunk245 : ∀ p : ℕ, p % 2 = 1 → 24505 ≤ p → p < 24605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 24505 wits245 (by omega) rfl
private def wits246 : List ℕ := [13, 47, 5, 31, 53, 23, 19, 23, 11, 7, 3, 7, 3, 17, 11, 7, 3, 19, 109, 11, 7, 3, 41, 5, 61, 23, 17, 13, 11, 5, 3, 5, 29, 67, 17, 13, 13, 5, 5, 3, 23, 17, 13, 11, 5, 3, 17, 11, 7, 3]
private lemma chunk246 : ∀ p : ℕ, p % 2 = 1 → 24605 ≤ p → p < 24705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 24605 wits246 (by omega) rfl
private def wits247 : List ℕ := [7, 3, 11, 7, 3, 3, 17, 13, 17, 5, 13, 5, 5, 19, 11, 7, 3, 3, 17, 13, 41, 5, 31, 29, 17, 13, 17, 5, 7, 3, 7, 3, 11, 5, 3, 47, 5, 109, 41, 31, 43, 23, 19, 31, 11, 7, 3, 5, 11, 7]
private lemma chunk247 : ∀ p : ℕ, p % 2 = 1 → 24705 ≤ p → p < 24805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 24705 wits247 (by omega) rfl
private def wits248 : List ℕ := [3, 13, 79, 5, 7, 3, 5, 29, 97, 17, 13, 13, 5, 5, 3, 11, 7, 3, 29, 11, 7, 3, 13, 37, 5, 17, 13, 23, 5, 13, 11, 5, 3, 5, 11, 7, 3, 29, 61, 17, 13, 13, 5, 5, 3, 11, 7, 3, 5, 5]
private lemma chunk248 : ∀ p : ℕ, p % 2 = 1 → 24805 ≤ p → p < 24905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 24805 wits248 (by omega) rfl
private def wits249 : List ℕ := [13, 17, 5, 31, 5, 13, 19, 5, 11, 7, 3, 17, 13, 29, 5, 7, 3, 13, 37, 5, 29, 43, 23, 17, 13, 11, 5, 3, 5, 11, 7, 3, 5, 79, 11, 7, 3, 41, 29, 67, 23, 17, 13, 11, 5, 3, 5, 23, 19, 17]
private lemma chunk249 : ∀ p : ℕ, p % 2 = 1 → 24905 ≤ p → p < 25005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 24905 wits249 (by omega) rfl
private def wits250 : List ℕ := [11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 3, 23, 11, 7, 3, 7, 3, 23, 5, 7, 3, 7, 3, 17, 5, 13, 5, 5, 7, 3, 17, 13, 83, 5, 7, 3, 5, 19, 59, 11, 7, 3, 29, 79, 41, 17, 13, 23, 5, 67]
private lemma chunk250 : ∀ p : ℕ, p % 2 = 1 → 25005 ≤ p → p < 25105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 25005 wits250 (by omega) rfl
private def wits251 : List ℕ := [11, 7, 3, 5, 5, 31, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 3, 7, 3, 17, 13, 13, 5, 5, 61, 11, 7, 3, 5, 5, 31, 71, 17, 13, 59, 5]
private lemma chunk251 : ∀ p : ℕ, p % 2 = 1 → 25105 ≤ p → p < 25205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 25105 wits251 (by omega) rfl
private def wits252 : List ℕ := [7, 3, 5, 19, 71, 11, 7, 3, 17, 13, 11, 5, 3, 41, 31, 43, 23, 19, 31, 11, 7, 3, 5, 11, 7, 3, 13, 31, 5, 13, 13, 5, 5, 7, 3, 31, 37, 23, 19, 61, 11, 7, 3, 5, 5, 3, 5, 29, 139, 41]
private lemma chunk252 : ∀ p : ℕ, p % 2 = 1 → 25205 ≤ p → p < 25305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 25205 wits252 (by omega) rfl
private def wits253 : List ℕ := [17, 13, 29, 5, 97, 17, 13, 13, 5, 5, 73, 17, 13, 61, 5, 13, 67, 5, 41, 37, 17, 13, 43, 5, 17, 13, 53, 5, 19, 41, 11, 7, 3, 11, 7, 3, 13, 19, 5, 7, 3, 3, 11, 7, 3, 31, 73, 23, 19, 43]
private lemma chunk253 : ∀ p : ℕ, p % 2 = 1 → 25305 ≤ p → p < 25405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 25305 wits253 (by omega) rfl
private def wits254 : List ℕ := [11, 7, 3, 11, 7, 3, 5, 11, 7, 3, 7, 3, 71, 5, 7, 3, 17, 13, 11, 5, 3, 29, 11, 7, 3, 13, 37, 5, 7, 3, 41, 17, 13, 29, 5, 7, 3, 11, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 29, 37]
private lemma chunk254 : ∀ p : ℕ, p % 2 = 1 → 25405 ≤ p → p < 25505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 25405 wits254 (by omega) rfl
private def wits255 : List ℕ := [37, 17, 13, 37, 5, 13, 13, 5, 5, 13, 11, 5, 3, 47, 5, 61, 59, 31, 157, 23, 19, 37, 11, 7, 3, 23, 17, 13, 11, 5, 3, 3, 13, 61, 5, 7, 3, 11, 7, 3, 23, 19, 19, 11, 7, 3, 3, 5, 37, 11]
private lemma chunk255 : ∀ p : ℕ, p % 2 = 1 → 25505 ≤ p → p < 25605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 25505 wits255 (by omega) rfl
private def wits256 : List ℕ := [7, 3, 11, 7, 3, 11, 5, 3, 41, 11, 7, 3, 5, 67, 17, 13, 13, 5, 5, 43, 17, 13, 31, 5, 23, 19, 29, 11, 7, 3, 11, 7, 3, 5, 3, 11, 7, 3, 59, 17, 13, 47, 5, 31, 41, 17, 13, 23, 5, 7]
private lemma chunk256 : ∀ p : ℕ, p % 2 = 1 → 25605 ≤ p → p < 25705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 25605 wits256 (by omega) rfl
private def wits257 : List ℕ := [3, 5, 3, 5, 5, 7, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5, 3, 5, 17, 13, 17, 5, 19, 5, 7, 3, 3, 17, 13, 47, 5, 13, 71, 5, 13, 23, 5, 19, 11, 7, 3, 3, 11, 7, 3, 5, 61, 5, 7]
private lemma chunk257 : ∀ p : ℕ, p % 2 = 1 → 25705 ≤ p → p < 25805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 25705 wits257 (by omega) rfl
private def wits258 : List ℕ := [3, 17, 13, 37, 5, 7, 3, 41, 5, 13, 23, 5, 61, 11, 7, 3, 5, 5, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 47, 23, 19, 53, 11, 7, 3, 17, 13, 11, 5, 3, 17, 13, 19, 5, 11, 7, 3, 5, 37, 11]
private lemma chunk258 : ∀ p : ℕ, p % 2 = 1 → 25805 ≤ p → p < 25905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 25805 wits258 (by omega) rfl
private def wits259 : List ℕ := [7, 3, 11, 5, 3, 23, 5, 31, 11, 7, 3, 5, 11, 7, 3, 23, 19, 29, 11, 7, 3, 5, 31, 5, 7, 3, 59, 11, 7, 3, 11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 3, 13, 139, 5, 19, 73, 11, 7, 3]
private lemma chunk259 : ∀ p : ℕ, p % 2 = 1 → 25905 ≤ p → p < 26005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 25905 wits259 (by omega) rfl
private def wits260 : List ℕ := [11, 7, 3, 5, 31, 37, 17, 13, 61, 5, 7, 3, 11, 5, 3, 11, 7, 3, 71, 17, 13, 53, 5, 19, 41, 11, 7, 3, 5, 37, 17, 13, 43, 5, 7, 3, 23, 5, 19, 11, 7, 3, 3, 7, 3, 11, 7, 3, 47, 17]
private lemma chunk260 : ∀ p : ℕ, p % 2 = 1 → 26005 ≤ p → p < 26105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 26005 wits260 (by omega) rfl
private def wits261 : List ℕ := [13, 23, 5, 31, 11, 7, 3, 11, 7, 3, 3, 5, 31, 5, 23, 19, 17, 11, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 41, 37, 31, 29, 23, 19, 17, 11, 7, 3, 7, 3, 17, 5, 13, 5, 5, 43, 59, 59, 31, 47]
private lemma chunk261 : ∀ p : ℕ, p % 2 = 1 → 26105 ≤ p → p < 26205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 26105 wits261 (by omega) rfl
private def wits262 : List ℕ := [23, 19, 71, 11, 7, 3, 19, 19, 11, 7, 3, 3, 31, 67, 23, 19, 37, 11, 7, 3, 11, 7, 3, 41, 5, 7, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 5, 5, 13, 5, 5, 109, 23, 19, 37, 11, 7, 3]
private lemma chunk262 : ∀ p : ℕ, p % 2 = 1 → 26205 ≤ p → p < 26305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 26205 wits262 (by omega) rfl
private def wits263 : List ℕ := [17, 13, 13, 5, 5, 37, 5, 29, 31, 101, 17, 13, 53, 5, 7, 3, 17, 13, 29, 5, 7, 3, 11, 7, 3, 11, 7, 3, 5, 7, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 13, 43, 5, 31, 31, 17, 13, 19, 5, 7]
private lemma chunk263 : ∀ p : ℕ, p % 2 = 1 → 26305 ≤ p → p < 26405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 26305 wits263 (by omega) rfl
private def wits264 : List ℕ := [3, 3, 19, 37, 11, 7, 3, 23, 17, 13, 11, 5, 3, 17, 13, 13, 5, 5, 7, 3, 11, 7, 3, 17, 13, 41, 5, 19, 29, 11, 7, 3, 13, 31, 5, 7, 3, 5, 5, 7, 3, 7, 3, 17, 13, 13, 5, 5, 67, 11]
private lemma chunk264 : ∀ p : ℕ, p % 2 = 1 → 26405 ≤ p → p < 26505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 26405 wits264 (by omega) rfl
private def wits265 : List ℕ := [7, 3, 29, 29, 43, 17, 13, 13, 5, 5, 19, 23, 11, 7, 3, 7, 3, 11, 5, 3, 3, 7, 3, 11, 7, 3, 3, 11, 7, 3, 17, 13, 11, 5, 3, 11, 7, 3, 11, 5, 3, 23, 11, 7, 3, 7, 3, 3, 29, 61]
private lemma chunk265 : ∀ p : ℕ, p % 2 = 1 → 26505 ≤ p → p < 26605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 26505 wits265 (by omega) rfl
private def wits266 : List ℕ := [23, 17, 13, 11, 5, 3, 5, 29, 37, 23, 17, 13, 11, 5, 3, 11, 5, 3, 17, 13, 19, 5, 11, 7, 3, 13, 13, 5, 5, 127, 23, 19, 43, 11, 7, 3, 5, 19, 19, 11, 7, 3, 3, 19, 67, 11, 7, 3, 5, 5]
private lemma chunk266 : ∀ p : ℕ, p % 2 = 1 → 26605 ≤ p → p < 26705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 26605 wits266 (by omega) rfl
private def wits267 : List ℕ := [31, 5, 19, 19, 11, 7, 3, 3, 11, 7, 3, 53, 139, 17, 13, 37, 5, 29, 67, 17, 13, 13, 5, 5, 43, 17, 13, 31, 5, 23, 19, 17, 11, 7, 3, 19, 37, 11, 7, 3, 23, 17, 13, 11, 5, 3, 3, 11, 7, 3]
private lemma chunk267 : ∀ p : ℕ, p % 2 = 1 → 26705 ≤ p → p < 26805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 26705 wits267 (by omega) rfl
private def wits268 : List ℕ := [7, 3, 5, 7, 3, 3, 5, 19, 11, 7, 3, 3, 23, 19, 53, 11, 7, 3, 11, 7, 3, 5, 19, 17, 11, 7, 3, 13, 37, 5, 29, 43, 53, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 31, 5, 23, 19, 59, 11, 7]
private lemma chunk268 : ∀ p : ℕ, p % 2 = 1 → 26805 ≤ p → p < 26905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 26805 wits268 (by omega) rfl
private def wits269 : List ℕ := [3, 5, 13, 59, 5, 19, 23, 11, 7, 3, 7, 3, 3, 19, 31, 11, 7, 3, 5, 5, 7, 3, 19, 37, 11, 7, 3, 5, 5, 13, 29, 5, 13, 17, 5, 37, 5, 29, 31, 47, 17, 13, 23, 5, 7, 3, 7, 3, 11, 5]
private lemma chunk269 : ∀ p : ℕ, p % 2 = 1 → 26905 ≤ p → p < 27005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 26905 wits269 (by omega) rfl
private def wits270 : List ℕ := [3, 23, 19, 37, 11, 7, 3, 11, 7, 3, 41, 5, 43, 29, 17, 13, 17, 5, 19, 5, 11, 7, 3, 19, 61, 11, 7, 3, 11, 7, 3, 5, 13, 109, 5, 13, 13, 5, 5, 103, 11, 7, 3, 11, 7, 3, 23, 19, 67, 11]
private lemma chunk270 : ∀ p : ℕ, p % 2 = 1 → 27005 ≤ p → p < 27105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 27005 wits270 (by omega) rfl
private def wits271 : List ℕ := [7, 3, 59, 29, 43, 47, 17, 13, 89, 5, 19, 23, 11, 7, 3, 7, 3, 41, 5, 7, 3, 17, 13, 17, 5, 13, 5, 5, 79, 5, 17, 13, 23, 5, 31, 11, 7, 3, 5, 5, 7, 3, 23, 19, 17, 11, 7, 3, 7, 3]
private lemma chunk271 : ∀ p : ℕ, p % 2 = 1 → 27105 ≤ p → p < 27205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 27105 wits271 (by omega) rfl
private def wits272 : List ℕ := [3, 5, 3, 47, 11, 7, 3, 5, 7, 3, 19, 43, 11, 7, 3, 23, 19, 19, 11, 7, 3, 3, 5, 19, 11, 7, 3, 3, 17, 13, 11, 5, 3, 5, 13, 13, 5, 5, 19, 11, 7, 3, 3, 19, 31, 11, 7, 3, 29, 11]
private lemma chunk272 : ∀ p : ℕ, p % 2 = 1 → 27205 ≤ p → p < 27305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 27205 wits272 (by omega) rfl
private def wits273 : List ℕ := [7, 3, 5, 7, 3, 17, 13, 29, 5, 67, 17, 13, 109, 5, 7, 3, 5, 31, 31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 5, 41, 37, 17, 13, 31, 5, 17, 13, 29, 5, 7, 3, 5, 73, 5, 13, 43, 5, 31, 31, 23]
private lemma chunk273 : ∀ p : ℕ, p % 2 = 1 → 27305 ≤ p → p < 27405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 27305 wits273 (by omega) rfl
private def wits274 : List ℕ := [19, 19, 11, 7, 3, 3, 17, 13, 107, 5, 19, 23, 11, 7, 3, 7, 3, 3, 37, 31, 17, 13, 19, 5, 11, 7, 3, 23, 19, 23, 11, 7, 3, 7, 3, 23, 5, 43, 11, 7, 3, 5, 5, 19, 23, 11, 7, 3, 7, 3]
private lemma chunk274 : ∀ p : ℕ, p % 2 = 1 → 27405 ≤ p → p < 27505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 27405 wits274 (by omega) rfl
private def wits275 : List ℕ := [11, 7, 3, 29, 23, 19, 17, 11, 7, 3, 7, 3, 3, 11, 7, 3, 5, 31, 89, 17, 13, 23, 5, 7, 3, 7, 3, 29, 5, 37, 17, 13, 79, 5, 17, 13, 17, 5, 67, 5, 31, 43, 23, 19, 31, 11, 7, 3, 5, 7]
private lemma chunk275 : ∀ p : ℕ, p % 2 = 1 → 27505 ≤ p → p < 27605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 27505 wits275 (by omega) rfl
private def wits276 : List ℕ := [3, 3, 11, 7, 3, 13, 79, 5, 7, 3, 41, 5, 73, 29, 47, 43, 17, 13, 31, 5, 23, 19, 41, 11, 7, 3, 17, 13, 11, 5, 3, 3, 5, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 17, 13, 67, 5, 13, 37, 5]
private lemma chunk276 : ∀ p : ℕ, p % 2 = 1 → 27605 ≤ p → p < 27705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 27605 wits276 (by omega) rfl
private def wits277 : List ℕ := [29, 43, 23, 17, 13, 11, 5, 3, 59, 11, 7, 3, 11, 7, 3, 17, 13, 23, 5, 43, 11, 7, 3, 101, 5, 19, 89, 11, 7, 3, 11, 7, 3, 5, 43, 29, 67, 31, 17, 13, 19, 5, 11, 7, 3, 13, 37, 5, 7, 3]
private lemma chunk277 : ∀ p : ℕ, p % 2 = 1 → 27705 ≤ p → p < 27805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 27705 wits277 (by omega) rfl
private def wits278 : List ℕ := [11, 5, 3, 11, 5, 3, 5, 23, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 29, 5, 7, 3, 13, 19, 5, 7, 3, 3, 11, 7, 3, 29, 61, 71, 17, 13, 53, 5, 31, 41, 17, 13, 29, 5, 7, 3, 5, 19, 5, 7]
private lemma chunk278 : ∀ p : ℕ, p % 2 = 1 → 27805 ≤ p → p < 27905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 27805 wits278 (by omega) rfl
private def wits279 : List ℕ := [3, 3, 5, 7, 3, 7, 3, 5, 7, 3, 47, 17, 13, 41, 5, 19, 23, 11, 7, 3, 7, 3, 3, 19, 43, 11, 7, 3, 5, 5, 3, 53, 11, 7, 3, 17, 13, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 5, 7, 3]
private lemma chunk279 : ∀ p : ℕ, p % 2 = 1 → 27905 ≤ p → p < 28005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 27905 wits279 (by omega) rfl
private def wits280 : List ℕ := [29, 67, 23, 17, 13, 11, 5, 3, 11, 7, 3, 47, 23, 19, 47, 11, 7, 3, 5, 7, 3, 5, 3, 11, 7, 3, 17, 5, 127, 5, 19, 37, 11, 7, 3, 17, 13, 13, 5, 5, 37, 5, 19, 67, 11, 7, 3, 11, 5, 3]
private lemma chunk280 : ∀ p : ℕ, p % 2 = 1 → 28005 ≤ p → p < 28105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 28005 wits280 (by omega) rfl
private def wits281 : List ℕ := [29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 3, 29, 37, 139, 17, 13, 43, 5, 13, 31, 5, 23, 19, 41, 11, 7, 3, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 5, 11, 7, 3, 7, 3, 29, 11]
private lemma chunk281 : ∀ p : ℕ, p % 2 = 1 → 28105 ≤ p → p < 28205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 28105 wits281 (by omega) rfl
private def wits282 : List ℕ := [7, 3, 13, 31, 5, 7, 3, 5, 11, 7, 3, 13, 19, 5, 7, 3, 3, 11, 7, 3, 11, 7, 3, 7, 3, 17, 5, 13, 5, 5, 3, 137, 5, 139, 23, 19, 37, 11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 13, 31, 5]
private lemma chunk282 : ∀ p : ℕ, p % 2 = 1 → 28205 ≤ p → p < 28305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 28205 wits282 (by omega) rfl
private def wits283 : List ℕ := [19, 19, 11, 7, 3, 3, 29, 43, 17, 13, 13, 5, 5, 19, 5, 11, 7, 3, 5, 61, 11, 7, 3, 11, 5, 3, 17, 13, 61, 5, 7, 3, 29, 5, 37, 17, 13, 139, 5, 7, 3, 5, 5, 31, 23, 17, 13, 11, 5, 3]
private lemma chunk283 : ∀ p : ℕ, p % 2 = 1 → 28305 ≤ p → p < 28405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 28305 wits283 (by omega) rfl
private def wits284 : List ℕ := [3, 7, 3, 5, 17, 13, 23, 5, 31, 11, 7, 3, 53, 11, 7, 3, 17, 13, 11, 5, 3, 3, 11, 7, 3, 11, 7, 3, 7, 3, 11, 7, 3, 41, 5, 7, 3, 5, 31, 17, 13, 19, 5, 7, 3, 3, 5, 43, 71, 31]
private lemma chunk284 : ∀ p : ℕ, p % 2 = 1 → 28405 ≤ p → p < 28505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 28405 wits284 (by omega) rfl
private def wits285 : List ℕ := [31, 23, 19, 19, 11, 7, 3, 3, 5, 13, 23, 5, 19, 11, 7, 3, 3, 11, 7, 3, 7, 3, 41, 5, 13, 29, 5, 13, 17, 5, 13, 5, 5, 7, 3, 13, 19, 5, 11, 7, 3, 5, 13, 11, 5, 3, 29, 5, 19, 17]
private lemma chunk285 : ∀ p : ℕ, p % 2 = 1 → 28505 ≤ p → p < 28605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 28505 wits285 (by omega) rfl
private def wits286 : List ℕ := [11, 7, 3, 19, 43, 11, 7, 3, 17, 5, 19, 5, 11, 7, 3, 13, 13, 5, 5, 43, 11, 7, 3, 29, 23, 19, 17, 11, 7, 3, 17, 13, 11, 5, 3, 17, 13, 31, 5, 7, 3, 23, 5, 7, 3, 7, 3, 29, 11, 7]
private lemma chunk286 : ∀ p : ℕ, p % 2 = 1 → 28605 ≤ p → p < 28705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 28605 wits286 (by omega) rfl
private def wits287 : List ℕ := [3, 13, 109, 5, 31, 37, 23, 19, 61, 11, 7, 3, 29, 5, 37, 17, 13, 79, 5, 7, 3, 107, 5, 139, 23, 17, 13, 11, 5, 3, 29, 23, 19, 17, 11, 7, 3, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 47, 31]
private lemma chunk287 : ∀ p : ℕ, p % 2 = 1 → 28705 ≤ p → p < 28805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 28705 wits287 (by omega) rfl
private def wits288 : List ℕ := [31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 3, 13, 31, 5, 13, 19, 5, 11, 7, 3, 7, 3, 11, 7, 3, 3, 5, 13, 5, 5, 7, 3, 13, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 5, 5, 3, 53, 5, 7, 3]
private lemma chunk288 : ∀ p : ℕ, p % 2 = 1 → 28805 ≤ p → p < 28905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 28805 wits288 (by omega) rfl
private def wits289 : List ℕ := [19, 67, 11, 7, 3, 17, 5, 43, 5, 7, 3, 5, 23, 19, 107, 11, 7, 3, 17, 13, 11, 5, 3, 41, 11, 7, 3, 5, 109, 17, 13, 13, 5, 5, 31, 23, 19, 19, 11, 7, 3, 3, 13, 31, 5, 23, 19, 29, 11, 7]
private lemma chunk289 : ∀ p : ℕ, p % 2 = 1 → 28905 ≤ p → p < 29005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 28905 wits289 (by omega) rfl
private def wits290 : List ℕ := [3, 13, 13, 5, 5, 13, 23, 5, 7, 3, 7, 3, 3, 5, 7, 3, 37, 31, 17, 13, 19, 5, 11, 7, 3, 19, 37, 11, 7, 3, 17, 13, 13, 5, 5, 3, 17, 11, 7, 3, 19, 19, 11, 7, 3, 3, 5, 13, 5, 5]
private lemma chunk290 : ∀ p : ℕ, p % 2 = 1 → 29005 ≤ p → p < 29105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 29005 wits290 (by omega) rfl
private def wits291 : List ℕ := [7, 3, 11, 7, 3, 7, 3, 5, 29, 67, 59, 17, 13, 47, 5, 43, 47, 31, 31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 41, 11, 7, 3, 29, 37, 17, 13, 13, 5, 5, 3, 23, 5, 13, 11, 5, 3, 17, 5, 37, 5]
private lemma chunk291 : ∀ p : ℕ, p % 2 = 1 → 29105 ≤ p → p < 29205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 29105 wits291 (by omega) rfl
private def wits292 : List ℕ := [7, 3, 23, 5, 13, 11, 5, 3, 11, 5, 3, 23, 19, 19, 11, 7, 3, 3, 29, 127, 47, 17, 13, 41, 5, 103, 23, 19, 79, 11, 7, 3, 5, 7, 3, 17, 13, 43, 5, 7, 3, 5, 23, 19, 17, 11, 7, 3, 11, 7]
private lemma chunk292 : ∀ p : ℕ, p % 2 = 1 → 29205 ≤ p → p < 29305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 29205 wits292 (by omega) rfl
private def wits293 : List ℕ := [3, 17, 13, 71, 5, 31, 23, 19, 19, 11, 7, 3, 3, 17, 13, 17, 5, 79, 5, 7, 3, 5, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 29, 11, 7, 3, 5, 127, 5, 17, 13, 11, 5, 3, 41, 37, 103, 29, 83]
private lemma chunk293 : ∀ p : ℕ, p % 2 = 1 → 29305 ≤ p → p < 29405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 29305 wits293 (by omega) rfl
private def wits294 : List ℕ := [79, 17, 13, 67, 5, 59, 67, 59, 47, 43, 47, 43, 31, 47, 23, 19, 23, 11, 7, 3, 7, 3, 3, 5, 3, 3, 7, 3, 41, 11, 7, 3, 5, 37, 17, 13, 13, 5, 5, 13, 41, 5, 13, 29, 5, 7, 3, 11, 7, 3]
private lemma chunk294 : ∀ p : ℕ, p % 2 = 1 → 29405 ≤ p → p < 29505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 29405 wits294 (by omega) rfl
private def wits295 : List ℕ := [11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 23, 5, 7, 3, 7, 3, 5, 11, 7, 3, 13, 43, 5, 7, 3, 5, 5, 19, 23, 11, 7, 3, 7, 3, 17, 5, 61, 5, 17, 13, 23, 5, 37, 11, 7, 3, 11, 5, 3]
private lemma chunk295 : ∀ p : ℕ, p % 2 = 1 → 29505 ≤ p → p < 29605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 29505 wits295 (by omega) rfl
private def wits296 : List ℕ := [11, 5, 3, 11, 7, 3, 5, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 59, 47, 43, 47, 43, 31, 53, 23, 19, 23, 11, 7, 3, 7, 3, 17, 5, 7, 3, 11, 7, 3, 7, 3, 29, 5, 7, 3, 5, 19, 5, 11]
private lemma chunk296 : ∀ p : ℕ, p % 2 = 1 → 29605 ≤ p → p < 29705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 29605 wits296 (by omega) rfl
private def wits297 : List ℕ := [7, 3, 23, 19, 17, 11, 7, 3, 5, 7, 3, 13, 13, 5, 5, 3, 23, 19, 31, 11, 7, 3, 11, 7, 3, 3, 43, 43, 17, 13, 31, 5, 19, 19, 11, 7, 3, 3, 5, 61, 11, 7, 3, 29, 31, 31, 17, 13, 19, 5]
private lemma chunk297 : ∀ p : ℕ, p % 2 = 1 → 29705 ≤ p → p < 29805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 29705 wits297 (by omega) rfl
private def wits298 : List ℕ := [7, 3, 3, 5, 3, 29, 17, 13, 17, 5, 13, 5, 5, 7, 3, 23, 19, 29, 11, 7, 3, 5, 31, 5, 17, 13, 29, 5, 7, 3, 13, 13, 5, 5, 7, 3, 17, 13, 17, 5, 109, 5, 13, 97, 5, 7, 3, 11, 7, 3]
private lemma chunk298 : ∀ p : ℕ, p % 2 = 1 → 29805 ≤ p → p < 29905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 29805 wits298 (by omega) rfl
private def wits299 : List ℕ := [23, 19, 61, 11, 7, 3, 29, 41, 37, 17, 13, 67, 5, 17, 13, 17, 5, 43, 5, 43, 31, 197, 23, 19, 23, 11, 7, 3, 7, 3, 41, 17, 13, 29, 5, 7, 3, 13, 19, 5, 11, 7, 3, 17, 13, 23, 5, 19, 11, 7]
private lemma chunk299 : ∀ p : ℕ, p % 2 = 1 → 29905 ≤ p → p < 30005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 29905 wits299 (by omega) rfl
private def wits300 : List ℕ := [3, 3, 11, 7, 3, 7, 3, 3, 41, 31, 41, 23, 19, 29, 11, 7, 3, 5, 7, 3, 11, 7, 3, 5, 43, 17, 13, 31, 5, 7, 3, 5, 11, 7, 3, 11, 7, 3, 5, 3, 47, 43, 31, 41, 23, 19, 23, 11, 7, 3]
private lemma chunk300 : ∀ p : ℕ, p % 2 = 1 → 30005 ≤ p → p < 30105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 30005 wits300 (by omega) rfl
private def wits301 : List ℕ := [7, 3, 5, 29, 31, 29, 17, 13, 17, 5, 7, 3, 13, 31, 5, 19, 19, 11, 7, 3, 3, 23, 19, 29, 11, 7, 3, 13, 31, 5, 7, 3, 5, 11, 7, 3, 19, 139, 11, 7, 3, 23, 5, 31, 11, 7, 3, 29, 11, 7]
private lemma chunk301 : ∀ p : ℕ, p % 2 = 1 → 30105 ≤ p → p < 30205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 30105 wits301 (by omega) rfl
private def wits302 : List ℕ := [3, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 131, 31, 31, 23, 19, 19, 11, 7, 3, 3, 11, 7, 3, 11, 7, 3, 5, 13, 59, 5, 73, 47, 43, 61, 47, 31, 61, 23, 19, 37, 11, 7, 3, 11, 7, 3, 5, 5]
private lemma chunk302 : ∀ p : ℕ, p % 2 = 1 → 30205 ≤ p → p < 30305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 30205 wits302 (by omega) rfl
private def wits303 : List ℕ := [7, 3, 5, 37, 5, 7, 3, 11, 5, 3, 11, 5, 3, 17, 13, 19, 5, 11, 7, 3, 13, 43, 5, 17, 13, 17, 5, 19, 5, 7, 3, 3, 19, 19, 11, 7, 3, 3, 11, 7, 3, 5, 43, 11, 7, 3, 17, 13, 19, 5]
private lemma chunk303 : ∀ p : ℕ, p % 2 = 1 → 30305 ≤ p → p < 30405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 30305 wits303 (by omega) rfl
private def wits304 : List ℕ := [11, 7, 3, 37, 43, 29, 53, 31, 17, 13, 19, 5, 11, 7, 3, 17, 13, 11, 5, 3, 11, 5, 3, 11, 7, 3, 3, 5, 31, 11, 7, 3, 5, 11, 7, 3, 7, 3, 89, 41, 31, 53, 23, 19, 41, 11, 7, 3, 5, 37]
private lemma chunk304 : ∀ p : ℕ, p % 2 = 1 → 30405 ≤ p → p < 30505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 30405 wits304 (by omega) rfl
private def wits305 : List ℕ := [17, 13, 13, 5, 5, 13, 17, 5, 79, 5, 7, 3, 41, 29, 103, 29, 17, 13, 17, 5, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 11, 7, 3, 11, 5, 3, 107, 11, 7, 3, 41, 37, 53, 29, 37, 41, 17, 13, 29, 5]
private lemma chunk305 : ∀ p : ℕ, p % 2 = 1 → 30505 ≤ p → p < 30605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 30505 wits305 (by omega) rfl
private def wits306 : List ℕ := [13, 17, 5, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 29, 17, 13, 17, 5, 61, 5, 7, 3, 41, 29, 37, 23, 17, 13, 11, 5, 3, 5, 5, 37, 11, 7, 3, 5, 17, 13, 11, 5, 3, 59, 17, 13, 23, 5, 7, 3]
private lemma chunk306 : ∀ p : ℕ, p % 2 = 1 → 30605 ≤ p → p < 30705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 30605 wits306 (by omega) rfl
private def wits307 : List ℕ := [7, 3, 23, 19, 37, 11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 13, 13, 5, 5, 7, 3, 13, 13, 5, 5, 37, 5, 29, 31, 17, 13, 13, 5, 5, 7, 3, 5, 3, 41, 17, 13, 29, 5, 31, 17, 13, 19, 5, 7, 3]
private lemma chunk307 : ∀ p : ℕ, p % 2 = 1 → 30705 ≤ p → p < 30805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 30705 wits307 (by omega) rfl
private def wits308 : List ℕ := [3, 13, 13, 5, 5, 7, 3, 5, 31, 5, 7, 3, 23, 5, 7, 3, 7, 3, 5, 17, 13, 23, 5, 79, 11, 7, 3, 5, 7, 3, 83, 17, 13, 71, 5, 7, 3, 23, 19, 47, 11, 7, 3, 31, 163, 23, 19, 73, 11, 7]
private lemma chunk308 : ∀ p : ℕ, p % 2 = 1 → 30805 ≤ p → p < 30905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 30805 wits308 (by omega) rfl
private def wits309 : List ℕ := [3, 5, 19, 127, 11, 7, 3, 5, 19, 103, 11, 7, 3, 17, 5, 79, 5, 31, 67, 23, 19, 67, 11, 7, 3, 17, 13, 31, 5, 7, 3, 47, 11, 7, 3, 11, 7, 3, 5, 13, 11, 5, 3, 5, 5, 13, 17, 5, 37, 5]
private lemma chunk309 : ∀ p : ℕ, p % 2 = 1 → 30905 ≤ p → p < 31005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 30905 wits309 (by omega) rfl
private def wits310 : List ℕ := [7, 3, 29, 17, 13, 17, 5, 19, 5, 7, 3, 3, 13, 19, 5, 11, 7, 3, 17, 13, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 3, 29, 43, 41, 17, 13, 29, 5, 19, 17, 11, 7, 3, 11, 7, 3, 5, 7]
private lemma chunk310 : ∀ p : ℕ, p % 2 = 1 → 31005 ≤ p → p < 31105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 31005 wits310 (by omega) rfl
private def wits311 : List ℕ := [3, 5, 79, 11, 7, 3, 89, 59, 31, 53, 23, 19, 41, 11, 7, 3, 23, 19, 17, 11, 7, 3, 5, 157, 5, 13, 13, 5, 5, 97, 17, 13, 13, 5, 5, 67, 29, 43, 61, 17, 13, 43, 5, 19, 31, 11, 7, 3, 71, 11]
private lemma chunk311 : ∀ p : ℕ, p % 2 = 1 → 31105 ≤ p → p < 31205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 31105 wits311 (by omega) rfl
private def wits312 : List ℕ := [7, 3, 5, 37, 41, 29, 43, 29, 17, 13, 17, 5, 19, 5, 7, 3, 3, 5, 19, 11, 7, 3, 3, 5, 43, 23, 19, 31, 11, 7, 3, 5, 11, 7, 3, 13, 37, 5, 19, 31, 11, 7, 3, 71, 5, 7, 3, 5, 31, 11]
private lemma chunk312 : ∀ p : ℕ, p % 2 = 1 → 31205 ≤ p → p < 31305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 31205 wits312 (by omega) rfl
private def wits313 : List ℕ := [7, 3, 41, 5, 7, 3, 5, 163, 11, 7, 3, 5, 29, 61, 17, 13, 13, 5, 5, 37, 11, 7, 3, 29, 17, 13, 17, 5, 31, 5, 13, 19, 5, 11, 7, 3, 7, 3, 11, 7, 3, 17, 13, 19, 5, 11, 7, 3, 17, 13]
private lemma chunk313 : ∀ p : ℕ, p % 2 = 1 → 31305 ≤ p → p < 31405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 31305 wits313 (by omega) rfl
private def wits314 : List ℕ := [17, 5, 43, 5, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 3, 23, 19, 47, 11, 7, 3, 5, 19, 23, 11, 7, 3, 5, 3, 41, 5, 31, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 5, 3, 41, 37, 31, 29, 23]
private lemma chunk314 : ∀ p : ℕ, p % 2 = 1 → 31405 ≤ p → p < 31505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 31405 wits314 (by omega) rfl
private def wits315 : List ℕ := [19, 17, 11, 7, 3, 29, 79, 29, 17, 13, 17, 5, 73, 5, 7, 3, 5, 19, 31, 11, 7, 3, 5, 11, 7, 3, 13, 13, 5, 5, 19, 107, 11, 7, 3, 29, 43, 41, 17, 13, 29, 5, 19, 17, 11, 7, 3, 13, 79, 5]
private lemma chunk315 : ∀ p : ℕ, p % 2 = 1 → 31505 ≤ p → p < 31605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 31505 wits315 (by omega) rfl
private def wits316 : List ℕ := [31, 67, 23, 19, 73, 11, 7, 3, 5, 31, 31, 23, 19, 19, 11, 7, 3, 3, 17, 13, 23, 5, 13, 11, 5, 3, 3, 13, 31, 5, 7, 3, 23, 5, 7, 3, 7, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 11, 7, 3]
private lemma chunk316 : ∀ p : ℕ, p % 2 = 1 → 31605 ≤ p → p < 31705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 31605 wits316 (by omega) rfl
private def wits317 : List ℕ := [11, 5, 3, 17, 13, 13, 5, 5, 31, 17, 13, 13, 5, 5, 7, 3, 13, 43, 5, 7, 3, 5, 23, 19, 53, 11, 7, 3, 5, 7, 3, 7, 3, 17, 13, 37, 5, 19, 37, 11, 7, 3, 11, 5, 3, 11, 5, 3, 5, 5]
private lemma chunk317 : ∀ p : ℕ, p % 2 = 1 → 31705 ≤ p → p < 31805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 31705 wits317 (by omega) rfl
private def wits318 : List ℕ := [7, 3, 11, 7, 3, 17, 13, 11, 5, 3, 17, 5, 13, 5, 5, 19, 17, 11, 7, 3, 7, 3, 5, 7, 3, 17, 5, 19, 5, 11, 7, 3, 5, 19, 47, 11, 7, 3, 11, 7, 3, 7, 3, 11, 7, 3, 5, 5, 7, 3]
private lemma chunk318 : ∀ p : ℕ, p % 2 = 1 → 31805 ≤ p → p < 31905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 31805 wits318 (by omega) rfl
private def wits319 : List ℕ := [13, 43, 5, 17, 13, 11, 5, 3, 11, 7, 3, 3, 5, 67, 41, 31, 103, 23, 19, 43, 11, 7, 3, 5, 7, 3, 83, 11, 7, 3, 19, 43, 11, 7, 3, 47, 23, 19, 71, 11, 7, 3, 19, 31, 11, 7, 3, 83, 5, 7]
private lemma chunk319 : ∀ p : ℕ, p % 2 = 1 → 31905 ≤ p → p < 32005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 31905 wits319 (by omega) rfl
private def wits320 : List ℕ := [3, 5, 19, 11, 7, 3, 3, 29, 67, 17, 13, 13, 5, 5, 43, 11, 7, 3, 41, 5, 19, 29, 11, 7, 3, 13, 37, 5, 29, 31, 23, 17, 13, 11, 5, 3, 3, 13, 61, 5, 17, 13, 11, 5, 3, 41, 23, 19, 29, 11]
private lemma chunk320 : ∀ p : ℕ, p % 2 = 1 → 32005 ≤ p → p < 32105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 32005 wits320 (by omega) rfl
private def wits321 : List ℕ := [7, 3, 5, 61, 5, 7, 3, 41, 29, 37, 29, 17, 13, 17, 5, 13, 5, 5, 19, 17, 11, 7, 3, 17, 13, 17, 5, 181, 5, 7, 3, 47, 43, 31, 53, 23, 19, 23, 11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 31, 47]
private lemma chunk321 : ∀ p : ℕ, p % 2 = 1 → 32105 ≤ p → p < 32205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 32105 wits321 (by omega) rfl
private def wits322 : List ℕ := [23, 19, 71, 11, 7, 3, 5, 13, 11, 5, 3, 29, 31, 37, 17, 13, 79, 5, 7, 3, 23, 5, 79, 11, 7, 3, 53, 59, 31, 41, 23, 19, 29, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 19, 5, 11, 7, 3, 7, 3]
private lemma chunk322 : ∀ p : ℕ, p % 2 = 1 → 32205 ≤ p → p < 32305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 32205 wits322 (by omega) rfl
private def wits323 : List ℕ := [3, 7, 3, 5, 7, 3, 29, 23, 19, 17, 11, 7, 3, 5, 13, 23, 5, 31, 11, 7, 3, 23, 11, 7, 3, 7, 3, 29, 41, 37, 17, 13, 43, 5, 17, 13, 29, 5, 19, 17, 11, 7, 3, 11, 7, 3, 17, 13, 47, 5]
private lemma chunk323 : ∀ p : ℕ, p % 2 = 1 → 32305 ≤ p → p < 32405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 32305 wits323 (by omega) rfl
private def wits324 : List ℕ := [7, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 17, 13, 17, 5, 7, 3, 13, 19, 5, 11, 7, 3, 17, 13, 11, 5, 3, 5, 11, 7, 3, 13, 61, 5, 19, 43, 11, 7, 3, 41, 23, 19, 29, 11, 7, 3, 5, 31, 5]
private lemma chunk324 : ∀ p : ℕ, p % 2 = 1 → 32405 ≤ p → p < 32505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 32405 wits324 (by omega) rfl
private def wits325 : List ℕ := [17, 13, 11, 5, 3, 3, 19, 61, 11, 7, 3, 17, 5, 37, 5, 19, 37, 11, 7, 3, 11, 5, 3, 17, 5, 13, 5, 5, 7, 3, 11, 7, 3, 5, 37, 17, 13, 13, 5, 5, 3, 5, 5, 31, 17, 13, 19, 5, 11, 7]
private lemma chunk325 : ∀ p : ℕ, p % 2 = 1 → 32505 ≤ p → p < 32605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 32505 wits325 (by omega) rfl
private def wits326 : List ℕ := [3, 43, 109, 17, 13, 37, 5, 19, 67, 11, 7, 3, 11, 5, 3, 17, 13, 31, 5, 7, 3, 29, 11, 7, 3, 13, 13, 5, 5, 31, 23, 19, 19, 11, 7, 3, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 13, 139, 5, 7]
private lemma chunk326 : ∀ p : ℕ, p % 2 = 1 → 32605 ≤ p → p < 32705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 32605 wits326 (by omega) rfl
private def wits327 : List ℕ := [3, 5, 5, 97, 11, 7, 3, 11, 5, 3, 29, 43, 61, 17, 13, 67, 5, 19, 37, 11, 7, 3, 23, 17, 13, 11, 5, 3, 17, 11, 7, 3, 5, 37, 5, 7, 3, 5, 17, 13, 11, 5, 3, 5, 13, 19, 5, 11, 7, 3]
private lemma chunk327 : ∀ p : ℕ, p % 2 = 1 → 32705 ≤ p → p < 32805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 32705 wits327 (by omega) rfl
private def wits328 : List ℕ := [7, 3, 11, 7, 3, 3, 13, 13, 5, 5, 7, 3, 19, 37, 11, 7, 3, 23, 5, 13, 11, 5, 3, 5, 7, 3, 3, 11, 7, 3, 31, 43, 23, 19, 31, 11, 7, 3, 47, 11, 7, 3, 11, 7, 3, 19, 37, 11, 7, 3]
private lemma chunk328 : ∀ p : ℕ, p % 2 = 1 → 32805 ≤ p → p < 32905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 32805 wits328 (by omega) rfl
private def wits329 : List ℕ := [17, 13, 13, 5, 5, 7, 3, 5, 79, 5, 17, 13, 23, 5, 61, 11, 7, 3, 17, 13, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 53, 17, 13, 41, 5, 7, 3, 5, 19, 17, 11, 7, 3, 11, 7, 3, 43, 31, 101, 23]
private lemma chunk329 : ∀ p : ℕ, p % 2 = 1 → 32905 ≤ p → p < 33005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 32905 wits329 (by omega) rfl
private def wits330 : List ℕ := [19, 23, 11, 7, 3, 7, 3, 3, 5, 37, 17, 13, 13, 5, 5, 13, 29, 5, 7, 3, 13, 13, 5, 5, 3, 59, 23, 19, 47, 11, 7, 3, 23, 19, 23, 11, 7, 3, 7, 3, 3, 5, 13, 89, 5, 31, 107, 23, 19, 131]
private lemma chunk330 : ∀ p : ℕ, p % 2 = 1 → 33005 ≤ p → p < 33105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 33005 wits330 (by omega) rfl
private def wits331 : List ℕ := [11, 7, 3, 17, 13, 41, 5, 109, 29, 47, 43, 17, 13, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 41, 31, 37, 23, 19, 37, 11, 7, 3, 5, 5, 13, 11, 5, 3, 11, 7, 3, 3, 5, 31, 17, 13, 19, 5, 11, 7]
private lemma chunk331 : ∀ p : ℕ, p % 2 = 1 → 33105 ≤ p → p < 33205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 33105 wits331 (by omega) rfl
private def wits332 : List ℕ := [3, 17, 13, 41, 5, 19, 23, 11, 7, 3, 7, 3, 5, 5, 43, 29, 17, 13, 17, 5, 19, 5, 11, 7, 3, 13, 19, 5, 7, 3, 3, 7, 3, 11, 7, 3, 17, 11, 7, 3, 17, 13, 23, 5, 7, 3, 7, 3, 41, 11]
private lemma chunk332 : ∀ p : ℕ, p % 2 = 1 → 33205 ≤ p → p < 33305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 33205 wits332 (by omega) rfl
private def wits333 : List ℕ := [7, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 29, 43, 59, 17, 13, 23, 5, 19, 11, 7, 3, 3, 11, 7, 3, 7, 3, 11, 7, 3, 5, 11, 7, 3, 13, 37, 5, 29, 31, 71, 17, 13, 59, 5, 7, 3, 11, 7, 3]
private lemma chunk333 : ∀ p : ℕ, p % 2 = 1 → 33305 ≤ p → p < 33405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 33305 wits333 (by omega) rfl
private def wits334 : List ℕ := [11, 7, 3, 19, 37, 11, 7, 3, 11, 5, 3, 23, 5, 61, 11, 7, 3, 5, 7, 3, 29, 29, 61, 17, 13, 13, 5, 5, 37, 5, 13, 13, 5, 5, 3, 23, 5, 19, 11, 7, 3, 3, 43, 61, 17, 13, 67, 5, 19, 37]
private lemma chunk334 : ∀ p : ℕ, p % 2 = 1 → 33405 ≤ p → p < 33505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 33405 wits334 (by omega) rfl
private def wits335 : List ℕ := [11, 7, 3, 11, 7, 3, 23, 5, 7, 3, 7, 3, 3, 11, 7, 3, 5, 43, 47, 17, 13, 47, 5, 19, 23, 11, 7, 3, 7, 3, 11, 5, 3, 11, 7, 3, 3, 11, 7, 3, 11, 7, 3, 5, 3, 23, 17, 13, 11, 5]
private lemma chunk335 : ∀ p : ℕ, p % 2 = 1 → 33505 ≤ p → p < 33605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 33505 wits335 (by omega) rfl
private def wits336 : List ℕ := [3, 3, 13, 67, 5, 17, 13, 23, 5, 43, 11, 7, 3, 11, 5, 3, 137, 11, 7, 3, 17, 13, 41, 5, 37, 29, 29, 31, 17, 13, 13, 5, 5, 7, 3, 19, 37, 11, 7, 3, 29, 17, 13, 17, 5, 19, 5, 11, 7, 3]
private lemma chunk336 : ∀ p : ℕ, p % 2 = 1 → 33605 ≤ p → p < 33705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 33605 wits336 (by omega) rfl
private def wits337 : List ℕ := [11, 7, 3, 5, 3, 3, 13, 43, 5, 7, 3, 23, 19, 19, 11, 7, 3, 3, 7, 3, 3, 5, 13, 29, 5, 13, 17, 5, 37, 5, 7, 3, 29, 5, 13, 17, 5, 19, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5, 13]
private lemma chunk337 : ∀ p : ℕ, p % 2 = 1 → 33705 ≤ p → p < 33805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 33705 wits337 (by omega) rfl
private def wits338 : List ℕ := [41, 5, 13, 29, 5, 79, 17, 13, 37, 5, 29, 79, 41, 17, 13, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 13, 19, 5, 11, 7, 3, 7, 3, 17, 5, 7, 3, 5, 67, 11, 7, 3, 5, 7, 3, 11, 7, 3, 5, 13]
private lemma chunk338 : ∀ p : ℕ, p % 2 = 1 → 33805 ≤ p → p < 33905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 33805 wits338 (by omega) rfl
private def wits339 : List ℕ := [19, 5, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 43, 5, 17, 13, 17, 5, 19, 5, 11, 7, 3, 29, 37, 17, 13, 13, 5, 5, 3, 5, 5, 19, 11, 7, 3, 3, 5, 13, 17, 5, 109, 5, 7, 3, 29, 43, 97, 17]
private lemma chunk339 : ∀ p : ℕ, p % 2 = 1 → 33905 ≤ p → p < 34005 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 33905 wits339 (by omega) rfl
private def wits340 : List ℕ := [13, 73, 5, 19, 61, 11, 7, 3, 11, 7, 3, 5, 13, 37, 5, 17, 13, 83, 5, 13, 23, 5, 13, 11, 5, 3, 47, 23, 19, 83, 11, 7, 3, 5, 61, 11, 7, 3, 47, 5, 37, 53, 29, 31, 23, 17, 13, 11, 5, 3]
private lemma chunk340 : ∀ p : ℕ, p % 2 = 1 → 34005 ≤ p → p < 34105 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 34005 wits340 (by omega) rfl
private def wits341 : List ℕ := [3, 5, 43, 5, 13, 31, 5, 23, 19, 83, 11, 7, 3, 17, 13, 11, 5, 3, 29, 43, 61, 17, 13, 97, 5, 19, 37, 11, 7, 3, 41, 17, 13, 29, 5, 97, 17, 13, 37, 5, 19, 73, 11, 7, 3, 47, 5, 79, 41, 31]
private lemma chunk341 : ∀ p : ℕ, p % 2 = 1 → 34105 ≤ p → p < 34205 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 34105 wits341 (by omega) rfl
private def wits342 : List ℕ := [37, 23, 19, 61, 11, 7, 3, 5, 5, 3, 23, 19, 19, 11, 7, 3, 3, 5, 7, 3, 11, 7, 3, 5, 37, 11, 7, 3, 17, 5, 13, 5, 5, 97, 113, 17, 13, 23, 5, 31, 11, 7, 3, 29, 11, 7, 3, 13, 31, 5]
private lemma chunk342 : ∀ p : ℕ, p % 2 = 1 → 34205 ≤ p → p < 34305 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 34205 wits342 (by omega) rfl
private def wits343 : List ℕ := [23, 19, 41, 11, 7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 13, 13, 5, 5, 13, 23, 5, 13, 11, 5, 3, 23, 11, 7, 3, 7, 3, 5, 7, 3, 17, 13, 13, 5, 5, 7, 3, 13, 31, 5, 23, 19, 23, 11, 7]
private lemma chunk343 : ∀ p : ℕ, p % 2 = 1 → 34305 ≤ p → p < 34405 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 34305 wits343 (by omega) rfl
private def wits344 : List ℕ := [3, 5, 3, 41, 37, 61, 29, 41, 37, 17, 13, 37, 5, 17, 13, 11, 5, 3, 17, 5, 7, 3, 5, 7, 3, 7, 3, 29, 5, 37, 17, 13, 73, 5, 17, 13, 47, 5, 31, 53, 23, 19, 23, 11, 7, 3, 7, 3, 17, 5]
private lemma chunk344 : ∀ p : ℕ, p % 2 = 1 → 34405 ≤ p → p < 34505 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 34405 wits344 (by omega) rfl
private def wits345 : List ℕ := [19, 5, 11, 7, 3, 31, 109, 23, 19, 73, 11, 7, 3, 5, 7, 3, 53, 31, 37, 23, 19, 97, 11, 7, 3, 17, 5, 31, 5, 17, 13, 17, 5, 7, 3, 13, 37, 5, 29, 31, 23, 17, 13, 11, 5, 3, 3, 5, 19, 41]
private lemma chunk345 : ∀ p : ℕ, p % 2 = 1 → 34505 ≤ p → p < 34605 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 34505 wits345 (by omega) rfl
private def wits346 : List ℕ := [11, 7, 3, 11, 7, 3, 5, 19, 5, 11, 7, 3, 5, 79, 47, 43, 43, 59, 31, 31, 23, 19, 19, 11, 7, 3, 3, 19, 19, 11, 7, 3, 3, 29, 37, 29, 17, 13, 17, 5, 13, 5, 5, 7, 3, 11, 7, 3, 29, 61]
private lemma chunk346 : ∀ p : ℕ, p % 2 = 1 → 34605 ≤ p → p < 34705 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 34605 wits346 (by omega) rfl
private def wits347 : List ℕ := [17, 13, 13, 5, 5, 37, 5, 19, 31, 11, 7, 3, 5, 5, 7, 3, 7, 3, 11, 5, 3, 3, 41, 37, 191, 29, 43, 173, 17, 13, 131, 5, 19, 149, 11, 7, 3, 103, 31, 131, 23, 19, 83, 11, 7, 3, 29, 79, 59, 17]
private lemma chunk347 : ∀ p : ℕ, p % 2 = 1 → 34705 ≤ p → p < 34805 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 34705 wits347 (by omega) rfl
private def wits348 : List ℕ := [13, 47, 5, 31, 71, 23, 19, 23, 11, 7, 3, 7, 3, 29, 11, 7, 3, 13, 79, 5, 7, 3, 11, 7, 3, 29, 23, 19, 17, 11, 7, 3, 23, 19, 17, 11, 7, 3, 5, 13, 59, 5, 31, 47, 23, 19, 53, 11, 7, 3]
private lemma chunk348 : ∀ p : ℕ, p % 2 = 1 → 34805 ≤ p → p < 34905 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 34805 wits348 (by omega) rfl
private def wits349 : List ℕ := [11, 7, 3, 5, 3, 3, 13, 19, 5, 11, 7, 3, 19, 37, 11, 7, 3, 53, 17, 13, 41, 5, 13, 29, 5, 19, 17, 11, 7, 3, 11, 7, 3, 17, 13, 41, 5, 43, 29, 31, 31, 17, 13, 19, 5, 7, 3, 3]
private lemma chunk349 : ∀ p : ℕ, p % 2 = 1 → 34905 ≤ p → p < 35001 → 0 < OMA.S_oeis_a306995.countPrimes p :=
  checkOddWits_sound 34905 wits349 (by omega) rfl

theorem OMA.solution : OMA.R_oeis_a306995_R1.H1 := by
  intro p hp hp5 hp35000
  have hodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  if hb1 : p < 17505 then
    if hb2 : p < 8805 then
      if hb3 : p < 4405 then
        if hb4 : p < 2205 then
          if hb5 : p < 1105 then
            if hb6 : p < 605 then
              if hb7 : p < 305 then
                if hb8 : p < 205 then
                  if hb9 : p < 105 then
                    exact chunk0 p hodd (by omega) (by omega)
                  else
                    exact chunk1 p hodd (by omega) (by omega)
                else
                  exact chunk2 p hodd (by omega) (by omega)
              else
                if hb10 : p < 505 then
                  if hb11 : p < 405 then
                    exact chunk3 p hodd (by omega) (by omega)
                  else
                    exact chunk4 p hodd (by omega) (by omega)
                else
                  exact chunk5 p hodd (by omega) (by omega)
            else
              if hb12 : p < 905 then
                if hb13 : p < 805 then
                  if hb14 : p < 705 then
                    exact chunk6 p hodd (by omega) (by omega)
                  else
                    exact chunk7 p hodd (by omega) (by omega)
                else
                  exact chunk8 p hodd (by omega) (by omega)
              else
                if hb15 : p < 1005 then
                  exact chunk9 p hodd (by omega) (by omega)
                else
                  exact chunk10 p hodd (by omega) (by omega)
          else
            if hb16 : p < 1705 then
              if hb17 : p < 1405 then
                if hb18 : p < 1305 then
                  if hb19 : p < 1205 then
                    exact chunk11 p hodd (by omega) (by omega)
                  else
                    exact chunk12 p hodd (by omega) (by omega)
                else
                  exact chunk13 p hodd (by omega) (by omega)
              else
                if hb20 : p < 1605 then
                  if hb21 : p < 1505 then
                    exact chunk14 p hodd (by omega) (by omega)
                  else
                    exact chunk15 p hodd (by omega) (by omega)
                else
                  exact chunk16 p hodd (by omega) (by omega)
            else
              if hb22 : p < 2005 then
                if hb23 : p < 1905 then
                  if hb24 : p < 1805 then
                    exact chunk17 p hodd (by omega) (by omega)
                  else
                    exact chunk18 p hodd (by omega) (by omega)
                else
                  exact chunk19 p hodd (by omega) (by omega)
              else
                if hb25 : p < 2105 then
                  exact chunk20 p hodd (by omega) (by omega)
                else
                  exact chunk21 p hodd (by omega) (by omega)
        else
          if hb26 : p < 3305 then
            if hb27 : p < 2805 then
              if hb28 : p < 2505 then
                if hb29 : p < 2405 then
                  if hb30 : p < 2305 then
                    exact chunk22 p hodd (by omega) (by omega)
                  else
                    exact chunk23 p hodd (by omega) (by omega)
                else
                  exact chunk24 p hodd (by omega) (by omega)
              else
                if hb31 : p < 2705 then
                  if hb32 : p < 2605 then
                    exact chunk25 p hodd (by omega) (by omega)
                  else
                    exact chunk26 p hodd (by omega) (by omega)
                else
                  exact chunk27 p hodd (by omega) (by omega)
            else
              if hb33 : p < 3105 then
                if hb34 : p < 3005 then
                  if hb35 : p < 2905 then
                    exact chunk28 p hodd (by omega) (by omega)
                  else
                    exact chunk29 p hodd (by omega) (by omega)
                else
                  exact chunk30 p hodd (by omega) (by omega)
              else
                if hb36 : p < 3205 then
                  exact chunk31 p hodd (by omega) (by omega)
                else
                  exact chunk32 p hodd (by omega) (by omega)
          else
            if hb37 : p < 3905 then
              if hb38 : p < 3605 then
                if hb39 : p < 3505 then
                  if hb40 : p < 3405 then
                    exact chunk33 p hodd (by omega) (by omega)
                  else
                    exact chunk34 p hodd (by omega) (by omega)
                else
                  exact chunk35 p hodd (by omega) (by omega)
              else
                if hb41 : p < 3805 then
                  if hb42 : p < 3705 then
                    exact chunk36 p hodd (by omega) (by omega)
                  else
                    exact chunk37 p hodd (by omega) (by omega)
                else
                  exact chunk38 p hodd (by omega) (by omega)
            else
              if hb43 : p < 4205 then
                if hb44 : p < 4105 then
                  if hb45 : p < 4005 then
                    exact chunk39 p hodd (by omega) (by omega)
                  else
                    exact chunk40 p hodd (by omega) (by omega)
                else
                  exact chunk41 p hodd (by omega) (by omega)
              else
                if hb46 : p < 4305 then
                  exact chunk42 p hodd (by omega) (by omega)
                else
                  exact chunk43 p hodd (by omega) (by omega)
      else
        if hb47 : p < 6605 then
          if hb48 : p < 5505 then
            if hb49 : p < 5005 then
              if hb50 : p < 4705 then
                if hb51 : p < 4605 then
                  if hb52 : p < 4505 then
                    exact chunk44 p hodd (by omega) (by omega)
                  else
                    exact chunk45 p hodd (by omega) (by omega)
                else
                  exact chunk46 p hodd (by omega) (by omega)
              else
                if hb53 : p < 4905 then
                  if hb54 : p < 4805 then
                    exact chunk47 p hodd (by omega) (by omega)
                  else
                    exact chunk48 p hodd (by omega) (by omega)
                else
                  exact chunk49 p hodd (by omega) (by omega)
            else
              if hb55 : p < 5305 then
                if hb56 : p < 5205 then
                  if hb57 : p < 5105 then
                    exact chunk50 p hodd (by omega) (by omega)
                  else
                    exact chunk51 p hodd (by omega) (by omega)
                else
                  exact chunk52 p hodd (by omega) (by omega)
              else
                if hb58 : p < 5405 then
                  exact chunk53 p hodd (by omega) (by omega)
                else
                  exact chunk54 p hodd (by omega) (by omega)
          else
            if hb59 : p < 6105 then
              if hb60 : p < 5805 then
                if hb61 : p < 5705 then
                  if hb62 : p < 5605 then
                    exact chunk55 p hodd (by omega) (by omega)
                  else
                    exact chunk56 p hodd (by omega) (by omega)
                else
                  exact chunk57 p hodd (by omega) (by omega)
              else
                if hb63 : p < 6005 then
                  if hb64 : p < 5905 then
                    exact chunk58 p hodd (by omega) (by omega)
                  else
                    exact chunk59 p hodd (by omega) (by omega)
                else
                  exact chunk60 p hodd (by omega) (by omega)
            else
              if hb65 : p < 6405 then
                if hb66 : p < 6305 then
                  if hb67 : p < 6205 then
                    exact chunk61 p hodd (by omega) (by omega)
                  else
                    exact chunk62 p hodd (by omega) (by omega)
                else
                  exact chunk63 p hodd (by omega) (by omega)
              else
                if hb68 : p < 6505 then
                  exact chunk64 p hodd (by omega) (by omega)
                else
                  exact chunk65 p hodd (by omega) (by omega)
        else
          if hb69 : p < 7705 then
            if hb70 : p < 7205 then
              if hb71 : p < 6905 then
                if hb72 : p < 6805 then
                  if hb73 : p < 6705 then
                    exact chunk66 p hodd (by omega) (by omega)
                  else
                    exact chunk67 p hodd (by omega) (by omega)
                else
                  exact chunk68 p hodd (by omega) (by omega)
              else
                if hb74 : p < 7105 then
                  if hb75 : p < 7005 then
                    exact chunk69 p hodd (by omega) (by omega)
                  else
                    exact chunk70 p hodd (by omega) (by omega)
                else
                  exact chunk71 p hodd (by omega) (by omega)
            else
              if hb76 : p < 7505 then
                if hb77 : p < 7405 then
                  if hb78 : p < 7305 then
                    exact chunk72 p hodd (by omega) (by omega)
                  else
                    exact chunk73 p hodd (by omega) (by omega)
                else
                  exact chunk74 p hodd (by omega) (by omega)
              else
                if hb79 : p < 7605 then
                  exact chunk75 p hodd (by omega) (by omega)
                else
                  exact chunk76 p hodd (by omega) (by omega)
          else
            if hb80 : p < 8305 then
              if hb81 : p < 8005 then
                if hb82 : p < 7905 then
                  if hb83 : p < 7805 then
                    exact chunk77 p hodd (by omega) (by omega)
                  else
                    exact chunk78 p hodd (by omega) (by omega)
                else
                  exact chunk79 p hodd (by omega) (by omega)
              else
                if hb84 : p < 8205 then
                  if hb85 : p < 8105 then
                    exact chunk80 p hodd (by omega) (by omega)
                  else
                    exact chunk81 p hodd (by omega) (by omega)
                else
                  exact chunk82 p hodd (by omega) (by omega)
            else
              if hb86 : p < 8605 then
                if hb87 : p < 8505 then
                  if hb88 : p < 8405 then
                    exact chunk83 p hodd (by omega) (by omega)
                  else
                    exact chunk84 p hodd (by omega) (by omega)
                else
                  exact chunk85 p hodd (by omega) (by omega)
              else
                if hb89 : p < 8705 then
                  exact chunk86 p hodd (by omega) (by omega)
                else
                  exact chunk87 p hodd (by omega) (by omega)
    else
      if hb90 : p < 13205 then
        if hb91 : p < 11005 then
          if hb92 : p < 9905 then
            if hb93 : p < 9405 then
              if hb94 : p < 9105 then
                if hb95 : p < 9005 then
                  if hb96 : p < 8905 then
                    exact chunk88 p hodd (by omega) (by omega)
                  else
                    exact chunk89 p hodd (by omega) (by omega)
                else
                  exact chunk90 p hodd (by omega) (by omega)
              else
                if hb97 : p < 9305 then
                  if hb98 : p < 9205 then
                    exact chunk91 p hodd (by omega) (by omega)
                  else
                    exact chunk92 p hodd (by omega) (by omega)
                else
                  exact chunk93 p hodd (by omega) (by omega)
            else
              if hb99 : p < 9705 then
                if hb100 : p < 9605 then
                  if hb101 : p < 9505 then
                    exact chunk94 p hodd (by omega) (by omega)
                  else
                    exact chunk95 p hodd (by omega) (by omega)
                else
                  exact chunk96 p hodd (by omega) (by omega)
              else
                if hb102 : p < 9805 then
                  exact chunk97 p hodd (by omega) (by omega)
                else
                  exact chunk98 p hodd (by omega) (by omega)
          else
            if hb103 : p < 10505 then
              if hb104 : p < 10205 then
                if hb105 : p < 10105 then
                  if hb106 : p < 10005 then
                    exact chunk99 p hodd (by omega) (by omega)
                  else
                    exact chunk100 p hodd (by omega) (by omega)
                else
                  exact chunk101 p hodd (by omega) (by omega)
              else
                if hb107 : p < 10405 then
                  if hb108 : p < 10305 then
                    exact chunk102 p hodd (by omega) (by omega)
                  else
                    exact chunk103 p hodd (by omega) (by omega)
                else
                  exact chunk104 p hodd (by omega) (by omega)
            else
              if hb109 : p < 10805 then
                if hb110 : p < 10705 then
                  if hb111 : p < 10605 then
                    exact chunk105 p hodd (by omega) (by omega)
                  else
                    exact chunk106 p hodd (by omega) (by omega)
                else
                  exact chunk107 p hodd (by omega) (by omega)
              else
                if hb112 : p < 10905 then
                  exact chunk108 p hodd (by omega) (by omega)
                else
                  exact chunk109 p hodd (by omega) (by omega)
        else
          if hb113 : p < 12105 then
            if hb114 : p < 11605 then
              if hb115 : p < 11305 then
                if hb116 : p < 11205 then
                  if hb117 : p < 11105 then
                    exact chunk110 p hodd (by omega) (by omega)
                  else
                    exact chunk111 p hodd (by omega) (by omega)
                else
                  exact chunk112 p hodd (by omega) (by omega)
              else
                if hb118 : p < 11505 then
                  if hb119 : p < 11405 then
                    exact chunk113 p hodd (by omega) (by omega)
                  else
                    exact chunk114 p hodd (by omega) (by omega)
                else
                  exact chunk115 p hodd (by omega) (by omega)
            else
              if hb120 : p < 11905 then
                if hb121 : p < 11805 then
                  if hb122 : p < 11705 then
                    exact chunk116 p hodd (by omega) (by omega)
                  else
                    exact chunk117 p hodd (by omega) (by omega)
                else
                  exact chunk118 p hodd (by omega) (by omega)
              else
                if hb123 : p < 12005 then
                  exact chunk119 p hodd (by omega) (by omega)
                else
                  exact chunk120 p hodd (by omega) (by omega)
          else
            if hb124 : p < 12705 then
              if hb125 : p < 12405 then
                if hb126 : p < 12305 then
                  if hb127 : p < 12205 then
                    exact chunk121 p hodd (by omega) (by omega)
                  else
                    exact chunk122 p hodd (by omega) (by omega)
                else
                  exact chunk123 p hodd (by omega) (by omega)
              else
                if hb128 : p < 12605 then
                  if hb129 : p < 12505 then
                    exact chunk124 p hodd (by omega) (by omega)
                  else
                    exact chunk125 p hodd (by omega) (by omega)
                else
                  exact chunk126 p hodd (by omega) (by omega)
            else
              if hb130 : p < 13005 then
                if hb131 : p < 12905 then
                  if hb132 : p < 12805 then
                    exact chunk127 p hodd (by omega) (by omega)
                  else
                    exact chunk128 p hodd (by omega) (by omega)
                else
                  exact chunk129 p hodd (by omega) (by omega)
              else
                if hb133 : p < 13105 then
                  exact chunk130 p hodd (by omega) (by omega)
                else
                  exact chunk131 p hodd (by omega) (by omega)
      else
        if hb134 : p < 15405 then
          if hb135 : p < 14305 then
            if hb136 : p < 13805 then
              if hb137 : p < 13505 then
                if hb138 : p < 13405 then
                  if hb139 : p < 13305 then
                    exact chunk132 p hodd (by omega) (by omega)
                  else
                    exact chunk133 p hodd (by omega) (by omega)
                else
                  exact chunk134 p hodd (by omega) (by omega)
              else
                if hb140 : p < 13705 then
                  if hb141 : p < 13605 then
                    exact chunk135 p hodd (by omega) (by omega)
                  else
                    exact chunk136 p hodd (by omega) (by omega)
                else
                  exact chunk137 p hodd (by omega) (by omega)
            else
              if hb142 : p < 14105 then
                if hb143 : p < 14005 then
                  if hb144 : p < 13905 then
                    exact chunk138 p hodd (by omega) (by omega)
                  else
                    exact chunk139 p hodd (by omega) (by omega)
                else
                  exact chunk140 p hodd (by omega) (by omega)
              else
                if hb145 : p < 14205 then
                  exact chunk141 p hodd (by omega) (by omega)
                else
                  exact chunk142 p hodd (by omega) (by omega)
          else
            if hb146 : p < 14905 then
              if hb147 : p < 14605 then
                if hb148 : p < 14505 then
                  if hb149 : p < 14405 then
                    exact chunk143 p hodd (by omega) (by omega)
                  else
                    exact chunk144 p hodd (by omega) (by omega)
                else
                  exact chunk145 p hodd (by omega) (by omega)
              else
                if hb150 : p < 14805 then
                  if hb151 : p < 14705 then
                    exact chunk146 p hodd (by omega) (by omega)
                  else
                    exact chunk147 p hodd (by omega) (by omega)
                else
                  exact chunk148 p hodd (by omega) (by omega)
            else
              if hb152 : p < 15205 then
                if hb153 : p < 15105 then
                  if hb154 : p < 15005 then
                    exact chunk149 p hodd (by omega) (by omega)
                  else
                    exact chunk150 p hodd (by omega) (by omega)
                else
                  exact chunk151 p hodd (by omega) (by omega)
              else
                if hb155 : p < 15305 then
                  exact chunk152 p hodd (by omega) (by omega)
                else
                  exact chunk153 p hodd (by omega) (by omega)
        else
          if hb156 : p < 16505 then
            if hb157 : p < 16005 then
              if hb158 : p < 15705 then
                if hb159 : p < 15605 then
                  if hb160 : p < 15505 then
                    exact chunk154 p hodd (by omega) (by omega)
                  else
                    exact chunk155 p hodd (by omega) (by omega)
                else
                  exact chunk156 p hodd (by omega) (by omega)
              else
                if hb161 : p < 15905 then
                  if hb162 : p < 15805 then
                    exact chunk157 p hodd (by omega) (by omega)
                  else
                    exact chunk158 p hodd (by omega) (by omega)
                else
                  exact chunk159 p hodd (by omega) (by omega)
            else
              if hb163 : p < 16305 then
                if hb164 : p < 16205 then
                  if hb165 : p < 16105 then
                    exact chunk160 p hodd (by omega) (by omega)
                  else
                    exact chunk161 p hodd (by omega) (by omega)
                else
                  exact chunk162 p hodd (by omega) (by omega)
              else
                if hb166 : p < 16405 then
                  exact chunk163 p hodd (by omega) (by omega)
                else
                  exact chunk164 p hodd (by omega) (by omega)
          else
            if hb167 : p < 17005 then
              if hb168 : p < 16805 then
                if hb169 : p < 16705 then
                  if hb170 : p < 16605 then
                    exact chunk165 p hodd (by omega) (by omega)
                  else
                    exact chunk166 p hodd (by omega) (by omega)
                else
                  exact chunk167 p hodd (by omega) (by omega)
              else
                if hb171 : p < 16905 then
                  exact chunk168 p hodd (by omega) (by omega)
                else
                  exact chunk169 p hodd (by omega) (by omega)
            else
              if hb172 : p < 17305 then
                if hb173 : p < 17205 then
                  if hb174 : p < 17105 then
                    exact chunk170 p hodd (by omega) (by omega)
                  else
                    exact chunk171 p hodd (by omega) (by omega)
                else
                  exact chunk172 p hodd (by omega) (by omega)
              else
                if hb175 : p < 17405 then
                  exact chunk173 p hodd (by omega) (by omega)
                else
                  exact chunk174 p hodd (by omega) (by omega)
  else
    if hb176 : p < 26305 then
      if hb177 : p < 21905 then
        if hb178 : p < 19705 then
          if hb179 : p < 18605 then
            if hb180 : p < 18105 then
              if hb181 : p < 17805 then
                if hb182 : p < 17705 then
                  if hb183 : p < 17605 then
                    exact chunk175 p hodd (by omega) (by omega)
                  else
                    exact chunk176 p hodd (by omega) (by omega)
                else
                  exact chunk177 p hodd (by omega) (by omega)
              else
                if hb184 : p < 18005 then
                  if hb185 : p < 17905 then
                    exact chunk178 p hodd (by omega) (by omega)
                  else
                    exact chunk179 p hodd (by omega) (by omega)
                else
                  exact chunk180 p hodd (by omega) (by omega)
            else
              if hb186 : p < 18405 then
                if hb187 : p < 18305 then
                  if hb188 : p < 18205 then
                    exact chunk181 p hodd (by omega) (by omega)
                  else
                    exact chunk182 p hodd (by omega) (by omega)
                else
                  exact chunk183 p hodd (by omega) (by omega)
              else
                if hb189 : p < 18505 then
                  exact chunk184 p hodd (by omega) (by omega)
                else
                  exact chunk185 p hodd (by omega) (by omega)
          else
            if hb190 : p < 19205 then
              if hb191 : p < 18905 then
                if hb192 : p < 18805 then
                  if hb193 : p < 18705 then
                    exact chunk186 p hodd (by omega) (by omega)
                  else
                    exact chunk187 p hodd (by omega) (by omega)
                else
                  exact chunk188 p hodd (by omega) (by omega)
              else
                if hb194 : p < 19105 then
                  if hb195 : p < 19005 then
                    exact chunk189 p hodd (by omega) (by omega)
                  else
                    exact chunk190 p hodd (by omega) (by omega)
                else
                  exact chunk191 p hodd (by omega) (by omega)
            else
              if hb196 : p < 19505 then
                if hb197 : p < 19405 then
                  if hb198 : p < 19305 then
                    exact chunk192 p hodd (by omega) (by omega)
                  else
                    exact chunk193 p hodd (by omega) (by omega)
                else
                  exact chunk194 p hodd (by omega) (by omega)
              else
                if hb199 : p < 19605 then
                  exact chunk195 p hodd (by omega) (by omega)
                else
                  exact chunk196 p hodd (by omega) (by omega)
        else
          if hb200 : p < 20805 then
            if hb201 : p < 20305 then
              if hb202 : p < 20005 then
                if hb203 : p < 19905 then
                  if hb204 : p < 19805 then
                    exact chunk197 p hodd (by omega) (by omega)
                  else
                    exact chunk198 p hodd (by omega) (by omega)
                else
                  exact chunk199 p hodd (by omega) (by omega)
              else
                if hb205 : p < 20205 then
                  if hb206 : p < 20105 then
                    exact chunk200 p hodd (by omega) (by omega)
                  else
                    exact chunk201 p hodd (by omega) (by omega)
                else
                  exact chunk202 p hodd (by omega) (by omega)
            else
              if hb207 : p < 20605 then
                if hb208 : p < 20505 then
                  if hb209 : p < 20405 then
                    exact chunk203 p hodd (by omega) (by omega)
                  else
                    exact chunk204 p hodd (by omega) (by omega)
                else
                  exact chunk205 p hodd (by omega) (by omega)
              else
                if hb210 : p < 20705 then
                  exact chunk206 p hodd (by omega) (by omega)
                else
                  exact chunk207 p hodd (by omega) (by omega)
          else
            if hb211 : p < 21405 then
              if hb212 : p < 21105 then
                if hb213 : p < 21005 then
                  if hb214 : p < 20905 then
                    exact chunk208 p hodd (by omega) (by omega)
                  else
                    exact chunk209 p hodd (by omega) (by omega)
                else
                  exact chunk210 p hodd (by omega) (by omega)
              else
                if hb215 : p < 21305 then
                  if hb216 : p < 21205 then
                    exact chunk211 p hodd (by omega) (by omega)
                  else
                    exact chunk212 p hodd (by omega) (by omega)
                else
                  exact chunk213 p hodd (by omega) (by omega)
            else
              if hb217 : p < 21705 then
                if hb218 : p < 21605 then
                  if hb219 : p < 21505 then
                    exact chunk214 p hodd (by omega) (by omega)
                  else
                    exact chunk215 p hodd (by omega) (by omega)
                else
                  exact chunk216 p hodd (by omega) (by omega)
              else
                if hb220 : p < 21805 then
                  exact chunk217 p hodd (by omega) (by omega)
                else
                  exact chunk218 p hodd (by omega) (by omega)
      else
        if hb221 : p < 24105 then
          if hb222 : p < 23005 then
            if hb223 : p < 22505 then
              if hb224 : p < 22205 then
                if hb225 : p < 22105 then
                  if hb226 : p < 22005 then
                    exact chunk219 p hodd (by omega) (by omega)
                  else
                    exact chunk220 p hodd (by omega) (by omega)
                else
                  exact chunk221 p hodd (by omega) (by omega)
              else
                if hb227 : p < 22405 then
                  if hb228 : p < 22305 then
                    exact chunk222 p hodd (by omega) (by omega)
                  else
                    exact chunk223 p hodd (by omega) (by omega)
                else
                  exact chunk224 p hodd (by omega) (by omega)
            else
              if hb229 : p < 22805 then
                if hb230 : p < 22705 then
                  if hb231 : p < 22605 then
                    exact chunk225 p hodd (by omega) (by omega)
                  else
                    exact chunk226 p hodd (by omega) (by omega)
                else
                  exact chunk227 p hodd (by omega) (by omega)
              else
                if hb232 : p < 22905 then
                  exact chunk228 p hodd (by omega) (by omega)
                else
                  exact chunk229 p hodd (by omega) (by omega)
          else
            if hb233 : p < 23605 then
              if hb234 : p < 23305 then
                if hb235 : p < 23205 then
                  if hb236 : p < 23105 then
                    exact chunk230 p hodd (by omega) (by omega)
                  else
                    exact chunk231 p hodd (by omega) (by omega)
                else
                  exact chunk232 p hodd (by omega) (by omega)
              else
                if hb237 : p < 23505 then
                  if hb238 : p < 23405 then
                    exact chunk233 p hodd (by omega) (by omega)
                  else
                    exact chunk234 p hodd (by omega) (by omega)
                else
                  exact chunk235 p hodd (by omega) (by omega)
            else
              if hb239 : p < 23905 then
                if hb240 : p < 23805 then
                  if hb241 : p < 23705 then
                    exact chunk236 p hodd (by omega) (by omega)
                  else
                    exact chunk237 p hodd (by omega) (by omega)
                else
                  exact chunk238 p hodd (by omega) (by omega)
              else
                if hb242 : p < 24005 then
                  exact chunk239 p hodd (by omega) (by omega)
                else
                  exact chunk240 p hodd (by omega) (by omega)
        else
          if hb243 : p < 25205 then
            if hb244 : p < 24705 then
              if hb245 : p < 24405 then
                if hb246 : p < 24305 then
                  if hb247 : p < 24205 then
                    exact chunk241 p hodd (by omega) (by omega)
                  else
                    exact chunk242 p hodd (by omega) (by omega)
                else
                  exact chunk243 p hodd (by omega) (by omega)
              else
                if hb248 : p < 24605 then
                  if hb249 : p < 24505 then
                    exact chunk244 p hodd (by omega) (by omega)
                  else
                    exact chunk245 p hodd (by omega) (by omega)
                else
                  exact chunk246 p hodd (by omega) (by omega)
            else
              if hb250 : p < 25005 then
                if hb251 : p < 24905 then
                  if hb252 : p < 24805 then
                    exact chunk247 p hodd (by omega) (by omega)
                  else
                    exact chunk248 p hodd (by omega) (by omega)
                else
                  exact chunk249 p hodd (by omega) (by omega)
              else
                if hb253 : p < 25105 then
                  exact chunk250 p hodd (by omega) (by omega)
                else
                  exact chunk251 p hodd (by omega) (by omega)
          else
            if hb254 : p < 25805 then
              if hb255 : p < 25505 then
                if hb256 : p < 25405 then
                  if hb257 : p < 25305 then
                    exact chunk252 p hodd (by omega) (by omega)
                  else
                    exact chunk253 p hodd (by omega) (by omega)
                else
                  exact chunk254 p hodd (by omega) (by omega)
              else
                if hb258 : p < 25705 then
                  if hb259 : p < 25605 then
                    exact chunk255 p hodd (by omega) (by omega)
                  else
                    exact chunk256 p hodd (by omega) (by omega)
                else
                  exact chunk257 p hodd (by omega) (by omega)
            else
              if hb260 : p < 26105 then
                if hb261 : p < 26005 then
                  if hb262 : p < 25905 then
                    exact chunk258 p hodd (by omega) (by omega)
                  else
                    exact chunk259 p hodd (by omega) (by omega)
                else
                  exact chunk260 p hodd (by omega) (by omega)
              else
                if hb263 : p < 26205 then
                  exact chunk261 p hodd (by omega) (by omega)
                else
                  exact chunk262 p hodd (by omega) (by omega)
    else
      if hb264 : p < 30705 then
        if hb265 : p < 28505 then
          if hb266 : p < 27405 then
            if hb267 : p < 26905 then
              if hb268 : p < 26605 then
                if hb269 : p < 26505 then
                  if hb270 : p < 26405 then
                    exact chunk263 p hodd (by omega) (by omega)
                  else
                    exact chunk264 p hodd (by omega) (by omega)
                else
                  exact chunk265 p hodd (by omega) (by omega)
              else
                if hb271 : p < 26805 then
                  if hb272 : p < 26705 then
                    exact chunk266 p hodd (by omega) (by omega)
                  else
                    exact chunk267 p hodd (by omega) (by omega)
                else
                  exact chunk268 p hodd (by omega) (by omega)
            else
              if hb273 : p < 27205 then
                if hb274 : p < 27105 then
                  if hb275 : p < 27005 then
                    exact chunk269 p hodd (by omega) (by omega)
                  else
                    exact chunk270 p hodd (by omega) (by omega)
                else
                  exact chunk271 p hodd (by omega) (by omega)
              else
                if hb276 : p < 27305 then
                  exact chunk272 p hodd (by omega) (by omega)
                else
                  exact chunk273 p hodd (by omega) (by omega)
          else
            if hb277 : p < 28005 then
              if hb278 : p < 27705 then
                if hb279 : p < 27605 then
                  if hb280 : p < 27505 then
                    exact chunk274 p hodd (by omega) (by omega)
                  else
                    exact chunk275 p hodd (by omega) (by omega)
                else
                  exact chunk276 p hodd (by omega) (by omega)
              else
                if hb281 : p < 27905 then
                  if hb282 : p < 27805 then
                    exact chunk277 p hodd (by omega) (by omega)
                  else
                    exact chunk278 p hodd (by omega) (by omega)
                else
                  exact chunk279 p hodd (by omega) (by omega)
            else
              if hb283 : p < 28305 then
                if hb284 : p < 28205 then
                  if hb285 : p < 28105 then
                    exact chunk280 p hodd (by omega) (by omega)
                  else
                    exact chunk281 p hodd (by omega) (by omega)
                else
                  exact chunk282 p hodd (by omega) (by omega)
              else
                if hb286 : p < 28405 then
                  exact chunk283 p hodd (by omega) (by omega)
                else
                  exact chunk284 p hodd (by omega) (by omega)
        else
          if hb287 : p < 29605 then
            if hb288 : p < 29105 then
              if hb289 : p < 28805 then
                if hb290 : p < 28705 then
                  if hb291 : p < 28605 then
                    exact chunk285 p hodd (by omega) (by omega)
                  else
                    exact chunk286 p hodd (by omega) (by omega)
                else
                  exact chunk287 p hodd (by omega) (by omega)
              else
                if hb292 : p < 29005 then
                  if hb293 : p < 28905 then
                    exact chunk288 p hodd (by omega) (by omega)
                  else
                    exact chunk289 p hodd (by omega) (by omega)
                else
                  exact chunk290 p hodd (by omega) (by omega)
            else
              if hb294 : p < 29405 then
                if hb295 : p < 29305 then
                  if hb296 : p < 29205 then
                    exact chunk291 p hodd (by omega) (by omega)
                  else
                    exact chunk292 p hodd (by omega) (by omega)
                else
                  exact chunk293 p hodd (by omega) (by omega)
              else
                if hb297 : p < 29505 then
                  exact chunk294 p hodd (by omega) (by omega)
                else
                  exact chunk295 p hodd (by omega) (by omega)
          else
            if hb298 : p < 30205 then
              if hb299 : p < 29905 then
                if hb300 : p < 29805 then
                  if hb301 : p < 29705 then
                    exact chunk296 p hodd (by omega) (by omega)
                  else
                    exact chunk297 p hodd (by omega) (by omega)
                else
                  exact chunk298 p hodd (by omega) (by omega)
              else
                if hb302 : p < 30105 then
                  if hb303 : p < 30005 then
                    exact chunk299 p hodd (by omega) (by omega)
                  else
                    exact chunk300 p hodd (by omega) (by omega)
                else
                  exact chunk301 p hodd (by omega) (by omega)
            else
              if hb304 : p < 30505 then
                if hb305 : p < 30405 then
                  if hb306 : p < 30305 then
                    exact chunk302 p hodd (by omega) (by omega)
                  else
                    exact chunk303 p hodd (by omega) (by omega)
                else
                  exact chunk304 p hodd (by omega) (by omega)
              else
                if hb307 : p < 30605 then
                  exact chunk305 p hodd (by omega) (by omega)
                else
                  exact chunk306 p hodd (by omega) (by omega)
      else
        if hb308 : p < 32905 then
          if hb309 : p < 31805 then
            if hb310 : p < 31305 then
              if hb311 : p < 31005 then
                if hb312 : p < 30905 then
                  if hb313 : p < 30805 then
                    exact chunk307 p hodd (by omega) (by omega)
                  else
                    exact chunk308 p hodd (by omega) (by omega)
                else
                  exact chunk309 p hodd (by omega) (by omega)
              else
                if hb314 : p < 31205 then
                  if hb315 : p < 31105 then
                    exact chunk310 p hodd (by omega) (by omega)
                  else
                    exact chunk311 p hodd (by omega) (by omega)
                else
                  exact chunk312 p hodd (by omega) (by omega)
            else
              if hb316 : p < 31605 then
                if hb317 : p < 31505 then
                  if hb318 : p < 31405 then
                    exact chunk313 p hodd (by omega) (by omega)
                  else
                    exact chunk314 p hodd (by omega) (by omega)
                else
                  exact chunk315 p hodd (by omega) (by omega)
              else
                if hb319 : p < 31705 then
                  exact chunk316 p hodd (by omega) (by omega)
                else
                  exact chunk317 p hodd (by omega) (by omega)
          else
            if hb320 : p < 32405 then
              if hb321 : p < 32105 then
                if hb322 : p < 32005 then
                  if hb323 : p < 31905 then
                    exact chunk318 p hodd (by omega) (by omega)
                  else
                    exact chunk319 p hodd (by omega) (by omega)
                else
                  exact chunk320 p hodd (by omega) (by omega)
              else
                if hb324 : p < 32305 then
                  if hb325 : p < 32205 then
                    exact chunk321 p hodd (by omega) (by omega)
                  else
                    exact chunk322 p hodd (by omega) (by omega)
                else
                  exact chunk323 p hodd (by omega) (by omega)
            else
              if hb326 : p < 32705 then
                if hb327 : p < 32605 then
                  if hb328 : p < 32505 then
                    exact chunk324 p hodd (by omega) (by omega)
                  else
                    exact chunk325 p hodd (by omega) (by omega)
                else
                  exact chunk326 p hodd (by omega) (by omega)
              else
                if hb329 : p < 32805 then
                  exact chunk327 p hodd (by omega) (by omega)
                else
                  exact chunk328 p hodd (by omega) (by omega)
        else
          if hb330 : p < 34005 then
            if hb331 : p < 33505 then
              if hb332 : p < 33205 then
                if hb333 : p < 33105 then
                  if hb334 : p < 33005 then
                    exact chunk329 p hodd (by omega) (by omega)
                  else
                    exact chunk330 p hodd (by omega) (by omega)
                else
                  exact chunk331 p hodd (by omega) (by omega)
              else
                if hb335 : p < 33405 then
                  if hb336 : p < 33305 then
                    exact chunk332 p hodd (by omega) (by omega)
                  else
                    exact chunk333 p hodd (by omega) (by omega)
                else
                  exact chunk334 p hodd (by omega) (by omega)
            else
              if hb337 : p < 33805 then
                if hb338 : p < 33705 then
                  if hb339 : p < 33605 then
                    exact chunk335 p hodd (by omega) (by omega)
                  else
                    exact chunk336 p hodd (by omega) (by omega)
                else
                  exact chunk337 p hodd (by omega) (by omega)
              else
                if hb340 : p < 33905 then
                  exact chunk338 p hodd (by omega) (by omega)
                else
                  exact chunk339 p hodd (by omega) (by omega)
          else
            if hb341 : p < 34505 then
              if hb342 : p < 34305 then
                if hb343 : p < 34205 then
                  if hb344 : p < 34105 then
                    exact chunk340 p hodd (by omega) (by omega)
                  else
                    exact chunk341 p hodd (by omega) (by omega)
                else
                  exact chunk342 p hodd (by omega) (by omega)
              else
                if hb345 : p < 34405 then
                  exact chunk343 p hodd (by omega) (by omega)
                else
                  exact chunk344 p hodd (by omega) (by omega)
            else
              if hb346 : p < 34805 then
                if hb347 : p < 34705 then
                  if hb348 : p < 34605 then
                    exact chunk345 p hodd (by omega) (by omega)
                  else
                    exact chunk346 p hodd (by omega) (by omega)
                else
                  exact chunk347 p hodd (by omega) (by omega)
              else
                if hb349 : p < 34905 then
                  exact chunk348 p hodd (by omega) (by omega)
                else
                  exact chunk349 p hodd (by omega) (by omega)
