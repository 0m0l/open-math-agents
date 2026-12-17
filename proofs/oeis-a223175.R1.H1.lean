import OMAReductions.R_oeis_a223175_R1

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
private def primesLeB1 : List ℕ := [179, 181, 191, 193, 197, 199]
private lemma primesLeB1_prime : ∀ p ∈ primesLeB1, p.Prime := by
  intro p hp; simp only [primesLeB1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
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
private def goodQ0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 181, 199]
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
private def isGoodQ (q : ℕ) : Bool := goodQ0.contains q
private lemma isGoodQ_prime {q : ℕ} (h : isGoodQ q = true) : q.Prime := by
  simp only [isGoodQ, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  exact goodQ0_prime q h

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

private lemma primorialB_covers : ∀ d : ℕ, 2 ≤ d → d ≤ 200 → ∃ q, (q ∈ primesLeB0 ∨ q ∈ primesLeB1) ∧ q ∣ d := by
  intro d hlo hhi
  if hr1 : d < 52 then exact checkRange_sound 2 50 rfl d hlo hr1
  else if hr2 : d < 102 then exact checkRange_sound 52 50 rfl d (by omega) hr2
  else if hr3 : d < 152 then exact checkRange_sound 102 50 rfl d (by omega) hr3
  else exact checkRange_sound 152 49 rfl d (by omega) (by omega)

private lemma isPrimeFast_sound {n : ℕ} (h : (inPrimesLeB n || (200 < n && n < 40401 && (primesLeB0.all (fun q => n % q != 0) && primesLeB1.all (fun q => n % q != 0)))) = true) :
    n.Prime := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with hmem | ⟨⟨hlo, hhi⟩, hgcd⟩
  · exact inPrimesLeB_prime hmem
  · by_contra hnp
    have hn1 : n ≠ 1 := by omega
    have hn0 : 0 < n := by omega
    have hmin_prime : n.minFac.Prime := Nat.minFac_prime hn1
    have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hn0 hnp
    have hmin_le : n.minFac ≤ 200 := by nlinarith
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
    let p := start - 8 * q
    isGoodQ q && (8 * q < start) &&
      (inPrimesLeB p || (200 < p && p < 40401 && (primesLeB0.all (fun q => p % q != 0) && primesLeB1.all (fun q => p % q != 0)))) &&
      checkOddWits (start + 2) qs

private lemma checkOddWits_sound :
    ∀ (start : ℕ) (ws : List ℕ), start % 2 = 1 → checkOddWits start ws = true →
      ∀ m : ℕ, m % 2 = 1 → start ≤ m → m < start + 2 * ws.length →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q
  | _, [], _, _, m, _, h1, h2 => by simp at h2; omega
  | start, q :: qs, hst, h, m, hm, h1, h2 => by
    simp only [checkOddWits, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases heq : m = start
    · subst heq
      obtain ⟨⟨⟨hqg, hlt⟩, hpb⟩, _⟩ := h
      exact ⟨m - 8 * q, q, isPrimeFast_sound hpb, isGoodQ_prime hqg, by omega⟩
    · exact checkOddWits_sound (start + 2) qs (by omega) h.2 m hm (by omega) (by simp at h2; omega)

private def wits0 : List ℕ := [5, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 7, 2, 2, 7, 5, 2, 3, 2, 2, 3, 5, 2, 3, 2, 5, 3, 2, 3, 7, 5, 2, 7, 2, 2, 3, 2, 2, 3, 2, 3, 3, 7, 3, 7, 5, 2, 7, 2, 5]
private lemma chunk0 : ∀ m : ℕ, m % 2 = 1 → 51 ≤ m → m < 151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 51 wits0 (by omega) rfl
private def wits1 : List ℕ := [3, 2, 2, 7, 7, 3, 3, 2, 2, 7, 5, 2, 3, 5, 2, 3, 2, 11, 3, 2, 3, 7, 2, 2, 19, 11, 3, 3, 2, 2, 13, 2, 2, 3, 5, 3, 3, 11, 2, 7, 5, 5, 3, 5, 2, 13, 2, 2, 3, 2]
private lemma chunk1 : ∀ m : ℕ, m % 2 = 1 → 151 ≤ m → m < 251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 151 wits1 (by omega) rfl
private def wits2 : List ℕ := [3, 3, 2, 2, 19, 11, 3, 3, 2, 5, 13, 2, 3, 13, 2, 3, 7, 2, 2, 7, 5, 2, 3, 2, 2, 3, 5, 3, 3, 2, 5, 7, 11, 3, 7, 5, 2, 7, 2, 2, 3, 2, 3, 3, 7, 3, 13, 11, 2, 7]
private lemma chunk2 : ∀ m : ℕ, m % 2 = 1 → 251 ≤ m → m < 351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 251 wits2 (by omega) rfl
private def wits3 : List ℕ := [5, 2, 3, 5, 11, 3, 2, 2, 7, 2, 3, 3, 2, 3, 19, 11, 2, 13, 5, 2, 3, 5, 2, 3, 2, 11, 3, 2, 3, 7, 13, 2, 7, 2, 5, 3, 5, 2, 31, 5, 29, 3, 2, 2, 7, 5, 3, 3, 2, 2]
private lemma chunk3 : ∀ m : ℕ, m % 2 = 1 → 351 ≤ m → m < 451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 351 wits3 (by omega) rfl
private def wits4 : List ℕ := [13, 7, 2, 3, 2, 5, 3, 2, 3, 19, 5, 2, 7, 2, 2, 3, 2, 3, 3, 5, 3, 13, 2, 5, 7, 5, 2, 7, 2, 11, 3, 7, 2, 7, 2, 11, 3, 2, 3, 31, 5, 3, 7, 2, 2, 19, 5, 3, 3, 5]
private lemma chunk4 : ∀ m : ℕ, m % 2 = 1 → 451 ≤ m → m < 551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 451 wits4 (by omega) rfl
private def wits5 : List ℕ := [11, 13, 7, 2, 7, 5, 2, 3, 11, 17, 3, 2, 11, 7, 2, 3, 13, 2, 2, 37, 11, 2, 3, 5, 17, 3, 2, 23, 13, 2, 3, 7, 2, 2, 7, 29, 2, 3, 5, 2, 3, 2, 2, 3, 5, 3, 3, 11, 2, 7]
private lemma chunk5 : ∀ m : ℕ, m % 2 = 1 → 551 ≤ m → m < 651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 551 wits5 (by omega) rfl
private def wits6 : List ℕ := [11, 5, 3, 2, 2, 13, 2, 3, 3, 2, 3, 7, 2, 2, 31, 5, 3, 3, 5, 2, 13, 2, 11, 3, 2, 3, 7, 11, 2, 7, 13, 5, 3, 2, 11, 13, 5, 2, 31, 7, 5, 3, 2, 17, 7, 5, 2, 13, 7, 2]
private lemma chunk6 : ∀ m : ℕ, m % 2 = 1 → 651 ≤ m → m < 751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 651 wits6 (by omega) rfl
private def wits7 : List ℕ := [3, 17, 2, 3, 2, 11, 3, 7, 2, 19, 11, 2, 3, 2, 5, 3, 5, 2, 13, 2, 5, 3, 7, 3, 7, 5, 2, 13, 7, 5, 3, 2, 11, 7, 17, 3, 13, 2, 2, 7, 11, 3, 3, 2, 2, 31, 2, 2, 3, 5]
private lemma chunk7 : ∀ m : ℕ, m % 2 = 1 → 751 ≤ m → m < 851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 751 wits7 (by omega) rfl
private def wits8 : List ℕ := [3, 3, 2, 11, 37, 5, 3, 7, 5, 2, 19, 2, 2, 3, 2, 3, 3, 7, 3, 31, 13, 2, 7, 2, 2, 3, 2, 3, 3, 7, 3, 7, 7, 5, 7, 5, 2, 13, 2, 41, 3, 7, 2, 7, 7, 11, 3, 2, 5, 19]
private lemma chunk8 : ∀ m : ℕ, m % 2 = 1 → 851 ≤ m → m < 951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 851 wits8 (by omega) rfl
private def wits9 : List ℕ := [5, 2, 37, 2, 5, 3, 2, 3, 7, 2, 3, 19, 7, 3, 19, 5, 2, 7, 2, 17, 3, 2, 3, 7, 2, 3, 7, 19, 2, 7, 5, 2, 3, 5, 17, 3, 5, 2, 7, 2, 5, 3, 2, 2, 7, 11, 3, 3, 2, 2]
private lemma chunk9 : ∀ m : ℕ, m % 2 = 1 → 951 ≤ m → m < 1051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 951 wits9 (by omega) rfl
private def wits10 : List ℕ := [13, 5, 2, 3, 5, 5, 3, 2, 2, 7, 5, 3, 3, 2, 2, 13, 17, 2, 3, 5, 5, 3, 7, 11, 19, 5, 2, 7, 2, 2, 3, 2, 3, 3, 2, 3, 13, 2, 3, 19, 5, 2, 13, 5, 2, 3, 5, 2, 3, 5]
private lemma chunk10 : ∀ m : ℕ, m % 2 = 1 → 1051 ≤ m → m < 1151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 1051 wits10 (by omega) rfl
private def wits11 : List ℕ := [11, 3, 13, 5, 7, 19, 5, 7, 2, 2, 19, 7, 3, 3, 2, 11, 19, 7, 2, 31, 5, 5, 3, 2, 17, 13, 2, 3, 7, 2, 3, 13, 19, 2, 7, 5, 17, 3, 5, 2, 31, 2, 23, 3, 2, 3, 7, 2, 2, 7]
private lemma chunk11 : ∀ m : ℕ, m % 2 = 1 → 1151 ≤ m → m < 1251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 1151 wits11 (by omega) rfl
private def wits12 : List ℕ := [11, 2, 3, 5, 11, 3, 5, 2, 13, 5, 5, 3, 2, 5, 7, 11, 3, 7, 7, 5, 13, 2, 2, 13, 2, 3, 3, 2, 2, 31, 11, 2, 3, 2, 2, 3, 2, 3, 3, 5, 3, 7, 2, 2, 7, 5, 2, 3, 5, 17]
private lemma chunk12 : ∀ m : ℕ, m % 2 = 1 → 1251 ≤ m → m < 1351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 1251 wits12 (by omega) rfl
private def wits13 : List ℕ := [3, 7, 23, 7, 5, 5, 7, 11, 5, 19, 11, 17, 7, 2, 11, 13, 2, 3, 13, 2, 3, 13, 11, 2, 31, 5, 29, 3, 5, 11, 13, 5, 2, 7, 17, 5, 3, 2, 17, 7, 13, 3, 19, 7, 2, 19, 2, 2, 3, 2]
private lemma chunk13 : ∀ m : ℕ, m % 2 = 1 → 1351 ≤ m → m < 1451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 1351 wits13 (by omega) rfl
private def wits14 : List ℕ := [3, 3, 2, 3, 19, 11, 2, 7, 2, 2, 3, 5, 2, 3, 5, 23, 3, 7, 2, 7, 5, 5, 3, 2, 2, 61, 2, 2, 3, 2, 3, 3, 2, 3, 19, 5, 3, 19, 2, 5, 13, 5, 3, 7, 2, 11, 7, 7, 2, 7]
private lemma chunk14 : ∀ m : ℕ, m % 2 = 1 → 1451 ≤ m → m < 1551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 1451 wits14 (by omega) rfl
private def wits15 : List ℕ := [5, 29, 3, 13, 2, 19, 5, 2, 3, 2, 5, 3, 2, 3, 7, 11, 2, 13, 2, 5, 3, 5, 2, 13, 2, 59, 3, 7, 3, 7, 5, 2, 7, 2, 5, 3, 2, 2, 7, 2, 3, 3, 2, 2, 7, 5, 2, 3, 5, 5]
private lemma chunk15 : ∀ m : ℕ, m % 2 = 1 → 1551 ≤ m → m < 1651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 1551 wits15 (by omega) rfl
private def wits16 : List ℕ := [3, 2, 11, 7, 5, 3, 7, 7, 5, 7, 11, 2, 7, 5, 2, 3, 2, 2, 3, 11, 3, 3, 11, 5, 31, 11, 5, 13, 5, 2, 13, 2, 2, 3, 7, 3, 3, 2, 23, 31, 13, 3, 19, 2, 2, 13, 17, 3, 3, 2]
private lemma chunk16 : ∀ m : ℕ, m % 2 = 1 → 1651 ≤ m → m < 1751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 1651 wits16 (by omega) rfl
private def wits17 : List ℕ := [11, 7, 7, 2, 19, 5, 2, 3, 13, 2, 3, 5, 2, 3, 7, 5, 3, 11, 5, 7, 23, 2, 37, 7, 2, 3, 2, 2, 3, 7, 3, 3, 7, 2, 19, 11, 5, 3, 2, 5, 31, 7, 3, 13, 2, 5, 7, 7, 2, 19]
private lemma chunk17 : ∀ m : ℕ, m % 2 = 1 → 1751 ≤ m → m < 1851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 1751 wits17 (by omega) rfl
private def wits18 : List ℕ := [5, 23, 3, 7, 17, 19, 2, 11, 7, 17, 3, 19, 11, 2, 7, 13, 2, 3, 2, 2, 3, 2, 2, 3, 11, 3, 3, 2, 5, 37, 5, 3, 13, 2, 5, 61, 2, 3, 7, 2, 3, 7, 7, 3, 19, 5, 23, 7, 2, 2]
private lemma chunk18 : ∀ m : ℕ, m % 2 = 1 → 1851 ≤ m → m < 1951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 1851 wits18 (by omega) rfl
private def wits19 : List ℕ := [13, 5, 3, 3, 11, 11, 7, 2, 2, 7, 5, 3, 3, 11, 29, 13, 13, 23, 7, 2, 5, 13, 2, 3, 19, 11, 2, 7, 7, 2, 3, 2, 2, 3, 2, 3, 3, 17, 2, 7, 19, 2, 3, 5, 5, 3, 2, 2, 61, 7]
private lemma chunk19 : ∀ m : ℕ, m % 2 = 1 → 1951 ≤ m → m < 2051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 1951 wits19 (by omega) rfl
private def wits20 : List ℕ := [3, 3, 2, 5, 7, 11, 3, 19, 5, 2, 31, 7, 11, 3, 2, 11, 7, 2, 3, 61, 11, 3, 7, 2, 2, 13, 2, 2, 3, 5, 3, 3, 2, 11, 7, 5, 3, 7, 2, 2, 13, 13, 3, 3, 5, 11, 7, 2, 2, 19]
private lemma chunk20 : ∀ m : ℕ, m % 2 = 1 → 2051 ≤ m → m < 2151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 2051 wits20 (by omega) rfl
private def wits21 : List ℕ := [5, 2, 3, 2, 2, 3, 17, 3, 3, 2, 5, 13, 11, 2, 19, 5, 5, 3, 7, 17, 13, 5, 2, 7, 7, 5, 3, 17, 41, 7, 23, 23, 13, 7, 2, 19, 2, 11, 3, 2, 3, 13, 7, 2, 19, 11, 5, 3, 5, 11]
private lemma chunk21 : ∀ m : ℕ, m % 2 = 1 → 2151 ≤ m → m < 2251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 2151 wits21 (by omega) rfl
private def wits22 : List ℕ := [19, 2, 2, 13, 2, 3, 3, 13, 2, 7, 23, 17, 3, 5, 5, 19, 2, 2, 31, 2, 3, 3, 7, 2, 7, 11, 2, 3, 5, 2, 3, 2, 17, 3, 29, 3, 7, 2, 2, 7, 11, 3, 3, 5, 11, 13, 7, 23, 13, 2]
private lemma chunk22 : ∀ m : ℕ, m % 2 = 1 → 2251 ≤ m → m < 2351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 2251 wits22 (by omega) rfl
private def wits23 : List ℕ := [5, 7, 2, 2, 19, 11, 2, 3, 2, 11, 3, 2, 3, 13, 5, 3, 37, 11, 2, 7, 5, 2, 3, 2, 2, 3, 7, 2, 3, 2, 5, 3, 2, 3, 19, 5, 3, 19, 2, 5, 43, 2, 3, 7, 2, 3, 13, 7, 3, 7]
private lemma chunk23 : ∀ m : ℕ, m % 2 = 1 → 2351 ≤ m → m < 2451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 2351 wits23 (by omega) rfl
private def wits24 : List ℕ := [5, 2, 7, 2, 11, 3, 2, 3, 7, 11, 3, 7, 2, 5, 7, 5, 2, 13, 5, 2, 3, 2, 23, 3, 5, 3, 7, 11, 5, 19, 11, 5, 7, 5, 2, 13, 7, 11, 3, 7, 23, 7, 11, 2, 37, 13, 5, 3, 2, 41]
private lemma chunk24 : ∀ m : ℕ, m % 2 = 1 → 2451 ≤ m → m < 2551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 2451 wits24 (by omega) rfl
private def wits25 : List ℕ := [13, 17, 2, 31, 2, 5, 3, 2, 2, 19, 5, 2, 3, 7, 5, 3, 5, 53, 7, 5, 5, 19, 2, 5, 7, 23, 3, 7, 2, 2, 19, 7, 3, 3, 5, 23, 67, 2, 11, 19, 5, 2, 7, 2, 11, 3, 13, 3, 7, 2]
private lemma chunk25 : ∀ m : ℕ, m % 2 = 1 → 2551 ≤ m → m < 2651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 2551 wits25 (by omega) rfl
private def wits26 : List ℕ := [23, 13, 13, 3, 31, 5, 2, 7, 11, 29, 3, 2, 2, 7, 2, 3, 3, 17, 2, 7, 19, 2, 3, 5, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 7, 11, 2, 13, 2, 2, 3, 5, 2, 3, 5, 23, 3, 2, 2, 7]
private lemma chunk26 : ∀ m : ℕ, m % 2 = 1 → 2651 ≤ m → m < 2751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 2651 wits26 (by omega) rfl
private def wits27 : List ℕ := [5, 3, 3, 2, 5, 13, 7, 2, 7, 2, 5, 3, 7, 3, 31, 5, 2, 7, 7, 5, 3, 2, 11, 7, 11, 3, 13, 2, 2, 7, 13, 2, 3, 2, 2, 3, 7, 3, 3, 5, 5, 7, 2, 5, 19, 5, 3, 7, 7, 2]
private lemma chunk27 : ∀ m : ℕ, m % 2 = 1 → 2751 ≤ m → m < 2851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 2751 wits27 (by omega) rfl
private def wits28 : List ℕ := [19, 2, 11, 3, 2, 3, 19, 11, 2, 31, 13, 2, 3, 2, 11, 3, 5, 3, 37, 7, 5, 7, 2, 5, 7, 5, 2, 13, 7, 29, 3, 2, 23, 7, 2, 3, 13, 2, 3, 19, 11, 2, 7, 5, 11, 3, 2, 11, 13, 5]
private lemma chunk28 : ∀ m : ℕ, m % 2 = 1 → 2851 ≤ m → m < 2951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 2851 wits28 (by omega) rfl
private def wits29 : List ℕ := [3, 7, 2, 5, 7, 13, 3, 7, 5, 2, 19, 2, 11, 3, 2, 3, 7, 2, 2, 19, 11, 3, 3, 5, 29, 13, 5, 11, 13, 5, 5, 7, 2, 2, 7, 13, 3, 3, 2, 29, 13, 17, 2, 31, 2, 5, 3, 11, 3, 19]
private lemma chunk29 : ∀ m : ℕ, m % 2 = 1 → 2951 ≤ m → m < 3051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 2951 wits29 (by omega) rfl
private def wits30 : List ℕ := [5, 2, 7, 2, 5, 3, 5, 2, 7, 19, 23, 3, 7, 2, 7, 5, 2, 3, 11, 5, 3, 7, 2, 7, 2, 5, 3, 2, 3, 19, 11, 3, 13, 7, 5, 19, 5, 2, 13, 5, 41, 3, 2, 2, 7, 13, 3, 3, 17, 5]
private lemma chunk30 : ∀ m : ℕ, m % 2 = 1 → 3051 ≤ m → m < 3151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 3051 wits30 (by omega) rfl
private def wits31 : List ℕ := [19, 2, 11, 31, 5, 3, 19, 7, 11, 67, 11, 17, 7, 5, 2, 43, 2, 2, 3, 19, 3, 3, 23, 2, 37, 19, 2, 3, 2, 5, 3, 13, 3, 31, 2, 5, 7, 2, 3, 61, 5, 2, 19, 2, 59, 3, 5, 2, 7, 5]
private lemma chunk31 : ∀ m : ℕ, m % 2 = 1 → 3151 ≤ m → m < 3251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 3151 wits31 (by omega) rfl
private def wits32 : List ℕ := [11, 3, 11, 5, 7, 5, 23, 7, 2, 2, 13, 2, 2, 3, 11, 3, 3, 7, 2, 19, 5, 5, 3, 5, 5, 43, 17, 11, 7, 7, 5, 7, 2, 2, 19, 13, 2, 3, 7, 2, 3, 13, 2, 3, 2, 5, 3, 2, 2, 61]
private lemma chunk32 : ∀ m : ℕ, m % 2 = 1 → 3251 ≤ m → m < 3351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 3251 wits32 (by omega) rfl
private def wits33 : List ℕ := [23, 3, 3, 7, 2, 13, 2, 17, 3, 5, 3, 19, 2, 2, 7, 19, 3, 3, 2, 2, 61, 17, 3, 3, 5, 5, 7, 2, 2, 19, 5, 3, 3, 7, 11, 73, 2, 47, 7, 2, 3, 13, 11, 3, 31, 23, 17, 7, 5, 2]
private lemma chunk33 : ∀ m : ℕ, m % 2 = 1 → 3351 ≤ m → m < 3451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 3351 wits33 (by omega) rfl
private def wits34 : List ℕ := [13, 5, 17, 3, 11, 11, 7, 2, 17, 7, 19, 2, 13, 2, 2, 3, 2, 2, 3, 5, 3, 3, 11, 5, 19, 5, 5, 7, 2, 5, 13, 7, 2, 7, 7, 11, 3, 7, 2, 61, 5, 2, 3, 11, 5, 3, 2, 2, 7, 2]
private lemma chunk34 : ∀ m : ℕ, m % 2 = 1 → 3451 ≤ m → m < 3551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 3451 wits34 (by omega) rfl
private def wits35 : List ℕ := [3, 3, 2, 2, 19, 13, 2, 3, 5, 5, 3, 2, 2, 31, 5, 3, 3, 7, 2, 7, 23, 17, 3, 2, 2, 19, 7, 3, 3, 2, 5, 7, 7, 3, 19, 5, 2, 37, 7, 2, 3, 2, 11, 3, 2, 3, 13, 11, 2, 7]
private lemma chunk35 : ∀ m : ℕ, m % 2 = 1 → 3551 ≤ m → m < 3651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 3551 wits35 (by omega) rfl
private def wits36 : List ℕ := [13, 2, 3, 5, 2, 3, 5, 17, 3, 7, 5, 7, 2, 5, 7, 11, 3, 13, 2, 2, 19, 2, 3, 3, 5, 3, 37, 11, 2, 19, 5, 2, 3, 2, 11, 3, 19, 2, 7, 7, 5, 3, 2, 5, 31, 5, 2, 19, 7, 2]
private lemma chunk36 : ∀ m : ℕ, m % 2 = 1 → 3651 ≤ m → m < 3751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 3651 wits36 (by omega) rfl
private def wits37 : List ℕ := [3, 7, 2, 3, 5, 11, 3, 7, 5, 19, 29, 5, 7, 2, 5, 13, 2, 2, 31, 7, 3, 3, 2, 11, 79, 5, 3, 13, 5, 2, 19, 2, 11, 3, 2, 3, 7, 7, 3, 19, 13, 5, 7, 2, 2, 31, 5, 3, 3, 2]
private lemma chunk37 : ∀ m : ℕ, m % 2 = 1 → 3751 ≤ m → m < 3851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 3751 wits37 (by omega) rfl
private def wits38 : List ℕ := [83, 7, 11, 3, 7, 5, 2, 13, 2, 2, 3, 5, 3, 3, 2, 11, 13, 11, 3, 7, 5, 2, 61, 2, 41, 3, 5, 2, 7, 7, 11, 3, 17, 5, 7, 5, 2, 13, 2, 5, 3, 2, 2, 7, 2, 3, 3, 2, 2, 19]
private lemma chunk38 : ∀ m : ℕ, m % 2 = 1 → 3851 ≤ m → m < 3951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 3851 wits38 (by omega) rfl
private def wits39 : List ℕ := [5, 3, 3, 5, 2, 43, 2, 11, 3, 5, 3, 7, 7, 11, 7, 13, 2, 7, 5, 17, 3, 13, 11, 37, 7, 29, 7, 2, 5, 31, 11, 3, 13, 2, 2, 13, 2, 3, 3, 2, 3, 13, 2, 2, 79, 5, 2, 3, 5, 47]
private lemma chunk39 : ∀ m : ℕ, m % 2 = 1 → 3951 ≤ m → m < 4051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 3951 wits39 (by omega) rfl
private def wits40 : List ℕ := [3, 5, 11, 7, 5, 5, 7, 2, 2, 7, 13, 2, 3, 7, 17, 3, 7, 29, 151, 2, 5, 13, 2, 3, 19, 11, 3, 7, 2, 2, 13, 5, 2, 3, 5, 29, 3, 13, 2, 7, 5, 5, 3, 11, 5, 19, 2, 2, 7, 2]
private lemma chunk40 : ∀ m : ℕ, m % 2 = 1 → 4051 ≤ m → m < 4151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 4051 wits40 (by omega) rfl
private def wits41 : List ℕ := [3, 3, 2, 3, 19, 11, 3, 19, 5, 2, 19, 2, 2, 3, 5, 3, 3, 7, 11, 7, 23, 2, 7, 5, 5, 3, 13, 23, 37, 7, 23, 7, 7, 2, 37, 11, 47, 3, 2, 17, 13, 2, 2, 13, 29, 3, 3, 2, 2, 31]
private lemma chunk41 : ∀ m : ℕ, m % 2 = 1 → 4151 ≤ m → m < 4251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 4151 wits41 (by omega) rfl
private def wits42 : List ℕ := [5, 3, 3, 2, 2, 13, 13, 3, 3, 2, 5, 7, 2, 2, 19, 5, 3, 3, 2, 2, 19, 5, 3, 3, 2, 5, 37, 2, 3, 7, 5, 2, 7, 7, 11, 3, 5, 29, 7, 5, 11, 13, 13, 5, 7, 11, 2, 7, 11, 11]
private lemma chunk42 : ∀ m : ℕ, m % 2 = 1 → 4251 ≤ m → m < 4351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 4251 wits42 (by omega) rfl
private def wits43 : List ℕ := [3, 2, 2, 13, 11, 3, 3, 2, 5, 19, 11, 2, 13, 5, 2, 3, 7, 11, 3, 2, 29, 7, 7, 3, 61, 13, 5, 7, 2, 17, 19, 2, 3, 43, 7, 3, 19, 2, 11, 7, 5, 3, 19, 2, 2, 13, 13, 3, 3, 5]
private lemma chunk43 : ∀ m : ℕ, m % 2 = 1 → 4351 ≤ m → m < 4451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 4351 wits43 (by omega) rfl
private def wits44 : List ℕ := [11, 7, 23, 2, 31, 5, 2, 3, 2, 47, 3, 2, 3, 7, 2, 3, 43, 11, 3, 19, 5, 17, 13, 2, 2, 13, 5, 3, 3, 2, 11, 7, 19, 3, 7, 5, 2, 13, 13, 2, 3, 2, 2, 3, 2, 3, 3, 11, 3, 7]
private lemma chunk44 : ∀ m : ℕ, m % 2 = 1 → 4451 ≤ m → m < 4551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 4451 wits44 (by omega) rfl
private def wits45 : List ℕ := [11, 5, 13, 5, 5, 13, 2, 2, 13, 7, 3, 3, 7, 2, 7, 11, 2, 3, 5, 5, 3, 17, 11, 13, 2, 5, 7, 7, 2, 19, 11, 2, 3, 7, 2, 3, 5, 23, 3, 17, 5, 19, 11, 2, 7, 23, 5, 3, 7, 11]
private lemma chunk45 : ∀ m : ℕ, m % 2 = 1 → 4551 ≤ m → m < 4651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 4551 wits45 (by omega) rfl
private def wits46 : List ℕ := [13, 2, 2, 31, 2, 3, 3, 2, 2, 19, 11, 2, 3, 5, 2, 3, 5, 11, 3, 2, 5, 7, 2, 3, 7, 13, 3, 7, 2, 11, 31, 5, 3, 37, 2, 53, 73, 11, 3, 7, 5, 17, 7, 2, 2, 13, 5, 2, 3, 2]
private lemma chunk46 : ∀ m : ℕ, m % 2 = 1 → 4651 ≤ m → m < 4751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 4651 wits46 (by omega) rfl
private def wits47 : List ℕ := [11, 3, 13, 3, 7, 5, 5, 31, 2, 5, 31, 5, 2, 7, 7, 23, 3, 7, 17, 7, 5, 17, 13, 31, 2, 19, 2, 2, 3, 2, 3, 3, 2, 2, 37, 11, 3, 3, 5, 2, 19, 2, 23, 3, 5, 3, 7, 7, 2, 7]
private lemma chunk47 : ∀ m : ℕ, m % 2 = 1 → 4751 ≤ m → m < 4851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 4751 wits47 (by omega) rfl
private def wits48 : List ℕ := [31, 5, 3, 5, 17, 43, 13, 17, 43, 7, 5, 7, 11, 2, 37, 11, 29, 3, 2, 11, 13, 2, 3, 13, 31, 3, 13, 2, 23, 61, 5, 3, 79, 5, 2, 13, 17, 2, 3, 5, 41, 3, 2, 17, 19, 19, 3, 7, 2, 2]
private lemma chunk48 : ∀ m : ℕ, m % 2 = 1 → 4851 ≤ m → m < 4951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 4851 wits48 (by omega) rfl
private def wits49 : List ℕ := [19, 2, 3, 3, 2, 3, 103, 7, 2, 19, 5, 2, 3, 5, 41, 3, 2, 2, 7, 2, 3, 3, 43, 3, 7, 23, 2, 61, 5, 2, 3, 5, 2, 3, 2, 11, 3, 2, 2, 7, 11, 3, 3, 2, 2, 13, 5, 3, 3, 5]
private lemma chunk49 : ∀ m : ℕ, m % 2 = 1 → 4951 ≤ m → m < 5051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 4951 wits49 (by omega) rfl
private def wits50 : List ℕ := [5, 67, 2, 11, 7, 5, 3, 7, 2, 17, 13, 13, 2, 7, 5, 11, 3, 19, 11, 19, 5, 2, 7, 2, 5, 3, 2, 3, 7, 11, 3, 13, 2, 2, 19, 5, 2, 3, 5, 2, 3, 7, 2, 3, 5, 5, 3, 17, 5, 79]
private lemma chunk50 : ∀ m : ℕ, m % 2 = 1 → 5051 ≤ m → m < 5151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 5051 wits50 (by omega) rfl
private def wits51 : List ℕ := [19, 5, 7, 7, 5, 19, 2, 11, 31, 2, 3, 19, 7, 3, 31, 13, 2, 13, 2, 11, 3, 5, 2, 97, 29, 11, 3, 2, 5, 7, 5, 2, 31, 13, 5, 3, 7, 2, 7, 5, 29, 3, 7, 5, 19, 11, 2, 7, 2, 2]
private lemma chunk51 : ∀ m : ℕ, m % 2 = 1 → 5151 ≤ m → m < 5251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 5151 wits51 (by omega) rfl
private def wits52 : List ℕ := [3, 2, 3, 3, 11, 3, 37, 7, 5, 31, 5, 5, 13, 2, 41, 43, 7, 3, 7, 2, 23, 7, 2, 2, 19, 5, 3, 3, 17, 29, 43, 2, 11, 7, 2, 3, 19, 2, 3, 7, 13, 3, 7, 5, 2, 13, 5, 17, 3, 2]
private lemma chunk52 : ∀ m : ℕ, m % 2 = 1 → 5251 ≤ m → m < 5351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 5251 wits52 (by omega) rfl
private def wits53 : List ℕ := [23, 7, 23, 3, 7, 11, 2, 7, 2, 11, 3, 5, 3, 13, 7, 23, 13, 11, 5, 7, 5, 23, 31, 2, 29, 13, 2, 3, 7, 2, 3, 13, 2, 3, 31, 5, 2, 19, 5, 2, 3, 2, 2, 3, 5, 3, 3, 17, 2, 7]
private lemma chunk53 : ∀ m : ℕ, m % 2 = 1 → 5351 ≤ m → m < 5451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 5351 wits53 (by omega) rfl
private def wits54 : List ℕ := [13, 2, 3, 2, 2, 3, 7, 2, 3, 7, 5, 3, 7, 5, 31, 5, 5, 13, 2, 5, 13, 2, 2, 7, 2, 3, 3, 7, 3, 31, 5, 29, 43, 2, 2, 13, 2, 3, 3, 11, 3, 7, 2, 2, 7, 5, 2, 3, 2, 17]
private lemma chunk54 : ∀ m : ℕ, m % 2 = 1 → 5451 ≤ m → m < 5551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 5451 wits54 (by omega) rfl
private def wits55 : List ℕ := [3, 13, 3, 7, 5, 5, 7, 11, 5, 19, 5, 2, 7, 7, 2, 3, 7, 2, 3, 2, 11, 3, 11, 2, 31, 19, 5, 3, 2, 5, 13, 5, 3, 43, 7, 5, 13, 7, 23, 7, 5, 23, 13, 7, 2, 31, 17, 11, 3, 29]
private lemma chunk55 : ∀ m : ℕ, m % 2 = 1 → 5551 ≤ m → m < 5651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 5551 wits55 (by omega) rfl
private def wits56 : List ℕ := [11, 19, 2, 2, 19, 11, 2, 3, 2, 2, 3, 2, 2, 3, 5, 3, 3, 2, 5, 31, 5, 3, 7, 5, 2, 103, 7, 2, 3, 2, 11, 3, 7, 2, 31, 19, 5, 3, 2, 5, 31, 2, 3, 37, 7, 3, 13, 7, 11, 7]
private lemma chunk56 : ∀ m : ℕ, m % 2 = 1 → 5651 ≤ m → m < 5751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 5651 wits56 (by omega) rfl
private def wits57 : List ℕ := [5, 2, 13, 2, 2, 3, 13, 2, 3, 31, 11, 3, 17, 5, 31, 5, 5, 43, 13, 5, 19, 7, 2, 7, 2, 29, 3, 7, 2, 19, 19, 29, 3, 2, 5, 13, 2, 3, 37, 2, 3, 67, 7, 2, 7, 5, 2, 3, 5, 41]
private lemma chunk57 : ∀ m : ℕ, m % 2 = 1 → 5751 ≤ m → m < 5851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 5751 wits57 (by omega) rfl
private def wits58 : List ℕ := [3, 5, 2, 7, 2, 5, 3, 2, 2, 7, 11, 2, 3, 2, 5, 3, 2, 2, 13, 5, 3, 3, 2, 2, 7, 5, 3, 3, 5, 5, 13, 2, 11, 7, 2, 3, 7, 7, 3, 61, 11, 23, 7, 5, 2, 31, 2, 11, 3, 11]
private lemma chunk58 : ∀ m : ℕ, m % 2 = 1 → 5851 ≤ m → m < 5951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 5851 wits58 (by omega) rfl
private def wits59 : List ℕ := [3, 7, 2, 11, 7, 13, 3, 13, 5, 2, 13, 13, 17, 3, 5, 29, 7, 11, 17, 31, 11, 5, 7, 2, 47, 13, 2, 3, 13, 7, 3, 19, 11, 17, 19, 5, 2, 73, 2, 41, 3, 17, 3, 7, 17, 11, 7, 2, 5, 19]
private lemma chunk59 : ∀ m : ℕ, m % 2 = 1 → 5951 ≤ m → m < 6051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 5951 wits59 (by omega) rfl
private def wits60 : List ℕ := [5, 2, 19, 13, 2, 3, 2, 23, 3, 2, 3, 79, 11, 3, 19, 23, 2, 7, 5, 2, 3, 5, 2, 3, 7, 29, 3, 2, 2, 7, 13, 3, 3, 2, 5, 103, 7, 3, 31, 2, 5, 13, 7, 2, 19, 5, 17, 3, 2, 2]
private lemma chunk60 : ∀ m : ℕ, m % 2 = 1 → 6051 ≤ m → m < 6151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 6051 wits60 (by omega) rfl
private def wits61 : List ℕ := [13, 5, 3, 3, 2, 5, 19, 17, 2, 7, 5, 5, 3, 7, 2, 19, 5, 29, 3, 2, 5, 13, 13, 3, 7, 11, 5, 13, 7, 11, 43, 2, 2, 13, 2, 3, 3, 13, 2, 7, 11, 2, 3, 2, 5, 3, 5, 2, 13, 17]
private lemma chunk61 : ∀ m : ℕ, m % 2 = 1 → 6151 ≤ m → m < 6251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 6151 wits61 (by omega) rfl
private def wits62 : List ℕ := [5, 3, 7, 5, 7, 5, 2, 19, 7, 5, 3, 2, 23, 7, 2, 3, 19, 2, 2, 61, 11, 2, 3, 5, 11, 3, 2, 11, 13, 5, 3, 7, 2, 2, 7, 13, 3, 3, 2, 47, 43, 2, 3, 31, 2, 3, 7, 2, 3, 19]
private lemma chunk62 : ∀ m : ℕ, m % 2 = 1 → 6251 ≤ m → m < 6351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 6251 wits62 (by omega) rfl
private def wits63 : List ℕ := [5, 2, 7, 5, 2, 3, 5, 11, 3, 2, 41, 7, 2, 2, 7, 13, 2, 3, 11, 2, 3, 5, 2, 3, 5, 5, 3, 2, 5, 7, 11, 2, 7, 7, 5, 3, 7, 11, 13, 5, 11, 13, 7, 2, 19, 11, 2, 3, 11, 11]
private lemma chunk63 : ∀ m : ℕ, m % 2 = 1 → 6351 ≤ m → m < 6451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 6351 wits63 (by omega) rfl
private def wits64 : List ℕ := [3, 7, 11, 13, 17, 5, 13, 2, 2, 19, 13, 3, 3, 7, 17, 19, 7, 2, 43, 2, 5, 3, 17, 2, 37, 13, 17, 3, 2, 5, 19, 5, 3, 31, 19, 5, 67, 7, 23, 7, 5, 17, 31, 2, 11, 19, 23, 2, 7, 19]
private lemma chunk64 : ∀ m : ℕ, m % 2 = 1 → 6451 ≤ m → m < 6551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 6451 wits64 (by omega) rfl
private def wits65 : List ℕ := [23, 3, 13, 11, 31, 5, 2, 31, 2, 2, 3, 13, 3, 3, 2, 23, 37, 2, 2, 61, 5, 2, 3, 2, 29, 3, 5, 3, 7, 5, 5, 37, 2, 5, 7, 5, 2, 7, 7, 29, 3, 7, 2, 7, 5, 11, 3, 31, 5, 37]
private lemma chunk65 : ∀ m : ℕ, m % 2 = 1 → 6551 ≤ m → m < 6651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 6551 wits65 (by omega) rfl
private def wits66 : List ℕ := [11, 2, 7, 11, 5, 3, 7, 11, 13, 2, 41, 13, 2, 2, 67, 13, 3, 3, 11, 2, 61, 5, 2, 3, 5, 5, 3, 2, 2, 7, 13, 3, 3, 2, 2, 19, 13, 2, 3, 5, 5, 3, 2, 23, 31, 5, 3, 7, 7, 2]
private lemma chunk66 : ∀ m : ℕ, m % 2 = 1 → 6651 ≤ m → m < 6751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 6651 wits66 (by omega) rfl
private def wits67 : List ℕ := [19, 2, 17, 3, 5, 3, 13, 7, 11, 31, 19, 5, 7, 2, 2, 73, 13, 3, 3, 7, 11, 7, 2, 2, 31, 5, 3, 3, 2, 2, 19, 13, 3, 3, 2, 5, 13, 11, 3, 31, 5, 5, 7, 7, 2, 13, 2, 2, 3, 2]
private lemma chunk67 : ∀ m : ℕ, m % 2 = 1 → 6751 ≤ m → m < 6851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 6751 wits67 (by omega) rfl
private def wits68 : List ℕ := [3, 3, 17, 2, 7, 19, 5, 3, 5, 5, 19, 2, 23, 37, 2, 3, 7, 2, 2, 7, 11, 3, 3, 5, 2, 31, 5, 29, 3, 5, 5, 7, 2, 11, 7, 11, 2, 7, 2, 11, 3, 2, 3, 13, 5, 3, 19, 11, 5, 31]
private lemma chunk68 : ∀ m : ℕ, m % 2 = 1 → 6851 ≤ m → m < 6951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 6851 wits68 (by omega) rfl
private def wits69 : List ℕ := [5, 47, 7, 5, 11, 13, 2, 2, 7, 17, 3, 3, 2, 2, 19, 19, 2, 3, 2, 5, 3, 2, 3, 37, 2, 3, 7, 7, 2, 19, 5, 2, 3, 2, 17, 3, 5, 3, 7, 2, 5, 7, 2, 3, 7, 5, 2, 43, 7, 11]
private lemma chunk69 : ∀ m : ℕ, m % 2 = 1 → 6951 ≤ m → m < 7051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 6951 wits69 (by omega) rfl
private def wits70 : List ℕ := [3, 5, 2, 7, 2, 29, 3, 11, 3, 7, 11, 2, 7, 31, 5, 3, 5, 2, 13, 11, 23, 3, 2, 5, 7, 11, 3, 13, 11, 5, 19, 7, 11, 13, 2, 41, 13, 2, 3, 19, 11, 3, 7, 2, 29, 61, 2, 2, 13, 5]
private lemma chunk70 : ∀ m : ℕ, m % 2 = 1 → 7051 ≤ m → m < 7151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 7051 wits70 (by omega) rfl
private def wits71 : List ℕ := [3, 3, 17, 11, 7, 5, 17, 7, 2, 5, 19, 13, 2, 7, 17, 23, 3, 7, 53, 61, 5, 2, 19, 11, 5, 3, 2, 17, 7, 2, 3, 13, 7, 3, 31, 19, 2, 13, 2, 2, 3, 5, 2, 3, 11, 23, 3, 2, 5, 7]
private lemma chunk71 : ∀ m : ℕ, m % 2 = 1 → 7151 ≤ m → m < 7251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 7151 wits71 (by omega) rfl
private def wits72 : List ℕ := [5, 2, 13, 17, 2, 3, 2, 11, 3, 2, 3, 19, 7, 3, 19, 11, 5, 7, 5, 29, 13, 5, 11, 13, 2, 11, 7, 23, 3, 7, 13, 2, 13, 11, 41, 3, 2, 2, 31, 17, 3, 3, 11, 2, 7, 11, 17, 3, 2, 2]
private lemma chunk72 : ∀ m : ℕ, m % 2 = 1 → 7251 ≤ m → m < 7351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 7251 wits72 (by omega) rfl
private def wits73 : List ℕ := [13, 7, 3, 3, 19, 5, 7, 2, 2, 31, 5, 3, 3, 7, 17, 19, 17, 2, 7, 5, 5, 3, 11, 11, 19, 13, 23, 7, 7, 2, 13, 13, 47, 3, 11, 11, 37, 7, 2, 97, 23, 2, 3, 11, 11, 3, 17, 17, 37, 2]
private lemma chunk73 : ∀ m : ℕ, m % 2 = 1 → 7351 ≤ m → m < 7451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 7351 wits73 (by omega) rfl
private def wits74 : List ℕ := [5, 13, 13, 3, 19, 19, 53, 43, 2, 17, 43, 2, 2, 31, 29, 3, 3, 17, 17, 7, 5, 2, 31, 2, 5, 3, 2, 2, 7, 37, 3, 3, 2, 5, 67, 5, 2, 37, 5, 5, 3, 2, 23, 7, 2, 3, 7, 2, 3, 37]
private lemma chunk74 : ∀ m : ℕ, m % 2 = 1 → 7451 ≤ m → m < 7551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 7451 wits74 (by omega) rfl
private def wits75 : List ℕ := [43, 2, 7, 2, 71, 3, 2, 2, 61, 5, 3, 3, 2, 2, 7, 5, 3, 3, 5, 2, 13, 2, 11, 3, 2, 3, 7, 2, 2, 19, 11, 3, 3, 5, 2, 13, 2, 11, 3, 5, 3, 7, 11, 2, 7, 13, 5, 3, 5, 11]
private lemma chunk75 : ∀ m : ℕ, m % 2 = 1 → 7551 ≤ m → m < 7651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 7551 wits75 (by omega) rfl
private def wits76 : List ℕ := [13, 13, 2, 67, 2, 5, 3, 2, 3, 19, 11, 3, 19, 7, 5, 13, 5, 2, 13, 2, 11, 3, 7, 2, 7, 19, 2, 3, 2, 5, 3, 5, 2, 61, 2, 5, 3, 7, 3, 7, 5, 2, 19, 7, 2, 3, 2, 23, 3, 29]
private lemma chunk76 : ∀ m : ℕ, m % 2 = 1 → 7651 ≤ m → m < 7751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 7651 wits76 (by omega) rfl
private def wits77 : List ℕ := [3, 13, 7, 2, 7, 11, 5, 3, 5, 2, 31, 2, 2, 3, 7, 3, 3, 13, 11, 31, 11, 5, 13, 5, 5, 19, 13, 2, 13, 2, 11, 3, 7, 3, 37, 13, 17, 19, 13, 5, 13, 2, 17, 31, 2, 3, 19, 2, 3, 7]
private lemma chunk77 : ∀ m : ℕ, m % 2 = 1 → 7751 ≤ m → m < 7851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 7751 wits77 (by omega) rfl
private def wits78 : List ℕ := [19, 3, 19, 2, 17, 13, 5, 3, 43, 2, 23, 7, 19, 3, 7, 5, 2, 7, 23, 2, 3, 2, 2, 3, 2, 3, 3, 11, 3, 7, 11, 5, 73, 2, 5, 13, 2, 3, 13, 7, 3, 7, 2, 23, 7, 5, 2, 13, 5, 2]
private lemma chunk78 : ∀ m : ℕ, m % 2 = 1 → 7851 ≤ m → m < 7951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 7851 wits78 (by omega) rfl
private def wits79 : List ℕ := [3, 2, 11, 3, 5, 3, 7, 2, 2, 19, 11, 3, 3, 5, 2, 13, 7, 29, 3, 5, 5, 7, 11, 41, 37, 23, 5, 7, 7, 2, 13, 17, 11, 3, 7, 11, 13, 2, 2, 19, 13, 2, 3, 11, 11, 3, 17, 41, 43, 5]
private lemma chunk79 : ∀ m : ℕ, m % 2 = 1 → 7951 ≤ m → m < 8051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 7951 wits79 (by omega) rfl
private def wits80 : List ℕ := [5, 13, 2, 5, 19, 23, 3, 7, 7, 2, 19, 7, 2, 3, 5, 11, 3, 2, 17, 19, 23, 3, 7, 2, 5, 19, 2, 2, 73, 2, 3, 3, 7, 2, 37, 5, 53, 3, 2, 5, 31, 2, 3, 7, 2, 3, 7, 7, 3, 7]
private lemma chunk80 : ∀ m : ℕ, m % 2 = 1 → 8051 ≤ m → m < 8151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 8051 wits80 (by omega) rfl
private def wits81 : List ℕ := [5, 17, 31, 5, 29, 19, 2, 29, 7, 11, 3, 7, 11, 2, 7, 11, 2, 3, 2, 11, 3, 13, 2, 13, 11, 5, 3, 11, 2, 67, 5, 53, 3, 7, 5, 13, 7, 2, 7, 17, 5, 3, 2, 2, 19, 19, 3, 3, 2, 2]
private lemma chunk81 : ∀ m : ℕ, m % 2 = 1 → 8151 ≤ m → m < 8251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 8151 wits81 (by omega) rfl
private def wits82 : List ℕ := [13, 2, 3, 3, 2, 3, 19, 7, 3, 19, 5, 5, 7, 5, 2, 43, 5, 2, 3, 2, 29, 3, 13, 3, 7, 23, 2, 37, 2, 2, 3, 2, 3, 3, 7, 3, 13, 7, 2, 7, 5, 2, 3, 5, 41, 3, 7, 2, 7, 7]
private lemma chunk82 : ∀ m : ℕ, m % 2 = 1 → 8251 ≤ m → m < 8351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 8251 wits82 (by omega) rfl
private def wits83 : List ℕ := [5, 3, 17, 5, 31, 11, 23, 31, 7, 2, 19, 7, 11, 3, 2, 11, 19, 2, 3, 19, 13, 2, 13, 13, 11, 3, 2, 2, 37, 5, 3, 3, 13, 5, 7, 13, 17, 7, 5, 5, 43, 7, 2, 43, 2, 11, 3, 2, 2, 19]
private lemma chunk83 : ∀ m : ℕ, m % 2 = 1 → 8351 ≤ m → m < 8451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 8351 wits83 (by omega) rfl
private def wits84 : List ℕ := [11, 3, 3, 11, 2, 43, 2, 11, 3, 5, 3, 13, 7, 2, 7, 13, 2, 3, 5, 17, 3, 13, 23, 61, 7, 5, 7, 17, 5, 79, 11, 17, 19, 2, 11, 19, 7, 3, 13, 2, 11, 13, 11, 2, 19, 5, 2, 3, 13, 11]
private lemma chunk84 : ∀ m : ℕ, m % 2 = 1 → 8451 ≤ m → m < 8551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 8451 wits84 (by omega) rfl
private def wits85 : List ℕ := [3, 2, 2, 7, 2, 3, 3, 13, 3, 7, 13, 23, 19, 5, 2, 19, 5, 29, 3, 2, 41, 7, 7, 2, 7, 11, 5, 3, 23, 11, 31, 2, 2, 13, 7, 3, 3, 2, 11, 7, 11, 3, 31, 5, 2, 13, 2, 2, 3, 5]
private lemma chunk85 : ∀ m : ℕ, m % 2 = 1 → 8551 ≤ m → m < 8651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 8551 wits85 (by omega) rfl
private def wits86 : List ℕ := [3, 3, 7, 2, 37, 11, 2, 3, 5, 5, 3, 17, 17, 13, 2, 5, 7, 2, 3, 19, 19, 2, 19, 2, 17, 3, 5, 2, 43, 2, 11, 3, 2, 3, 7, 5, 2, 7, 13, 2, 3, 5, 2, 3, 5, 53, 3, 7, 2, 7]
private lemma chunk86 : ∀ m : ℕ, m % 2 = 1 → 8651 ≤ m → m < 8751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 8651 wits86 (by omega) rfl
private def wits87 : List ℕ := [11, 2, 3, 2, 5, 3, 2, 3, 13, 2, 3, 13, 7, 2, 19, 5, 17, 3, 5, 41, 31, 5, 2, 7, 2, 5, 3, 17, 3, 7, 13, 17, 19, 7, 2, 19, 2, 11, 3, 11, 3, 19, 2, 2, 7, 11, 3, 3, 2, 11]
private lemma chunk87 : ∀ m : ℕ, m % 2 = 1 → 8751 ≤ m → m < 8851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 8751 wits87 (by omega) rfl
private def wits88 : List ℕ := [13, 2, 2, 13, 5, 3, 3, 2, 11, 37, 5, 3, 7, 2, 2, 43, 2, 3, 3, 5, 3, 7, 7, 17, 19, 5, 2, 7, 5, 2, 3, 19, 17, 3, 7, 23, 7, 11, 5, 31, 19, 5, 13, 11, 2, 13, 7, 2, 3, 2]
private lemma chunk88 : ∀ m : ℕ, m % 2 = 1 → 8851 ≤ m → m < 8951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 8851 wits88 (by omega) rfl
private def wits89 : List ℕ := [11, 3, 11, 2, 19, 31, 5, 3, 2, 5, 13, 5, 3, 37, 2, 5, 19, 2, 2, 7, 5, 3, 3, 7, 17, 19, 5, 23, 7, 5, 5, 19, 2, 2, 7, 11, 2, 3, 2, 2, 3, 13, 3, 3, 5, 5, 37, 2, 5, 37]
private lemma chunk89 : ∀ m : ℕ, m % 2 = 1 → 8951 ≤ m → m < 9051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 8951 wits89 (by omega) rfl
private def wits90 : List ℕ := [5, 3, 7, 2, 2, 61, 7, 2, 3, 5, 23, 3, 2, 17, 31, 5, 2, 7, 11, 5, 3, 19, 11, 7, 5, 11, 13, 7, 2, 31, 13, 23, 3, 11, 2, 19, 7, 2, 3, 11, 5, 3, 17, 11, 97, 31, 2, 13, 7, 2]
private lemma chunk90 : ∀ m : ℕ, m % 2 = 1 → 9051 ≤ m → m < 9151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 9051 wits90 (by omega) rfl
private def wits91 : List ℕ := [3, 2, 11, 3, 7, 3, 13, 7, 2, 61, 13, 2, 3, 2, 11, 3, 7, 3, 61, 2, 5, 7, 13, 2, 31, 5, 2, 3, 7, 59, 3, 5, 2, 7, 2, 5, 3, 2, 3, 7, 13, 3, 61, 2, 5, 13, 2, 3, 31, 5]
private lemma chunk91 : ∀ m : ℕ, m % 2 = 1 → 9151 ≤ m → m < 9251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 9151 wits91 (by omega) rfl
private def wits92 : List ℕ := [3, 73, 2, 2, 7, 5, 3, 3, 5, 11, 61, 2, 11, 7, 5, 3, 7, 13, 11, 19, 11, 2, 7, 2, 2, 3, 13, 3, 3, 2, 23, 7, 11, 3, 61, 5, 5, 13, 2, 11, 13, 5, 2, 7, 2, 23, 3, 11, 3, 7]
private lemma chunk92 : ∀ m : ℕ, m % 2 = 1 → 9251 ≤ m → m < 9351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 9251 wits92 (by omega) rfl
private def wits93 : List ℕ := [5, 2, 19, 2, 2, 3, 5, 2, 3, 11, 11, 3, 7, 5, 7, 5, 5, 13, 2, 5, 19, 2, 3, 7, 7, 3, 43, 7, 2, 19, 5, 2, 3, 5, 2, 3, 13, 11, 3, 2, 5, 7, 2, 2, 61, 13, 3, 3, 2, 2]
private lemma chunk93 : ∀ m : ℕ, m % 2 = 1 → 9351 ≤ m → m < 9451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 9351 wits93 (by omega) rfl
private def wits94 : List ℕ := [31, 2, 2, 3, 5, 3, 3, 11, 23, 7, 5, 5, 7, 2, 2, 13, 2, 3, 3, 2, 3, 7, 2, 3, 37, 5, 3, 31, 2, 11, 199, 2, 3, 7, 5, 3, 7, 11, 2, 7, 5, 17, 3, 2, 17, 13, 13, 3, 7, 2]
private lemma chunk94 : ∀ m : ℕ, m % 2 = 1 → 9451 ≤ m → m < 9551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 9451 wits94 (by omega) rfl
private def wits95 : List ℕ := [5, 7, 2, 3, 31, 5, 2, 13, 2, 17, 3, 5, 3, 7, 5, 23, 13, 11, 5, 7, 5, 83, 7, 17, 11, 13, 2, 23, 7, 11, 3, 19, 13, 2, 19, 11, 23, 3, 5, 2, 19, 17, 2, 3, 2, 5, 3, 2, 2, 19]
private lemma chunk95 : ∀ m : ℕ, m % 2 = 1 → 9551 ≤ m → m < 9651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 9551 wits95 (by omega) rfl
private def wits96 : List ℕ := [13, 3, 3, 7, 2, 31, 5, 2, 3, 5, 5, 3, 7, 2, 7, 23, 5, 3, 7, 5, 13, 2, 2, 61, 7, 3, 3, 2, 11, 31, 11, 2, 31, 5, 5, 3, 13, 41, 13, 5, 11, 7, 2, 2, 19, 41, 3, 3, 13, 2]
private lemma chunk96 : ∀ m : ℕ, m % 2 = 1 → 9651 ≤ m → m < 9751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 9651 wits96 (by omega) rfl
private def wits97 : List ℕ := [151, 7, 2, 3, 2, 5, 3, 2, 3, 31, 19, 3, 7, 7, 5, 13, 2, 2, 31, 5, 3, 3, 7, 2, 7, 13, 2, 3, 2, 5, 3, 17, 3, 37, 2, 5, 7, 7, 2, 19, 5, 2, 3, 7, 41, 3, 5, 2, 7, 2]
private lemma chunk97 : ∀ m : ℕ, m % 2 = 1 → 9751 ≤ m → m < 9851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 9751 wits97 (by omega) rfl
private def wits98 : List ℕ := [5, 3, 2, 3, 7, 23, 3, 43, 2, 5, 13, 2, 2, 31, 5, 3, 3, 7, 2, 7, 5, 29, 3, 5, 2, 19, 2, 11, 3, 29, 3, 7, 7, 2, 19, 11, 2, 3, 5, 29, 3, 13, 53, 13, 2, 5, 7, 2, 2, 61]
private lemma chunk98 : ∀ m : ℕ, m % 2 = 1 → 9851 ≤ m → m < 9951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 9851 wits98 (by omega) rfl
private def wits99 : List ℕ := [23, 3, 3, 2, 11, 13, 5, 2, 31, 5, 5, 3, 11, 41, 7, 5, 2, 7, 7, 2, 3, 17, 11, 3, 29, 23, 19, 7, 5, 19, 11, 5, 31, 11, 11, 43, 2, 2, 13, 7, 3, 3, 13, 11, 19, 23, 17, 13, 5, 5]
private lemma chunk99 : ∀ m : ℕ, m % 2 = 1 → 9951 ≤ m → m < 10051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 9951 wits99 (by omega) rfl
private def wits100 : List ℕ := [31, 2, 2, 67, 17, 3, 3, 7, 17, 67, 13, 47, 19, 2, 5, 19, 2, 2, 31, 29, 3, 3, 2, 11, 31, 5, 3, 31, 2, 2, 13, 13, 2, 3, 2, 53, 3, 7, 2, 37, 5, 5, 3, 61, 5, 13, 5, 17, 7, 2]
private lemma chunk100 : ∀ m : ℕ, m % 2 = 1 → 10051 ≤ m → m < 10151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 10051 wits100 (by omega) rfl
private def wits101 : List ℕ := [5, 37, 2, 2, 7, 19, 3, 3, 2, 59, 13, 5, 2, 31, 2, 5, 3, 2, 3, 7, 5, 2, 7, 2, 5, 3, 5, 3, 7, 2, 41, 19, 7, 3, 7, 5, 23, 7, 2, 11, 19, 5, 3, 7, 2, 29, 13, 13, 3, 7]
private lemma chunk101 : ∀ m : ℕ, m % 2 = 1 → 10151 ≤ m → m < 10251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 10151 wits101 (by omega) rfl
private def wits102 : List ℕ := [5, 23, 13, 11, 2, 73, 2, 11, 3, 2, 3, 13, 2, 3, 7, 11, 2, 13, 2, 2, 3, 5, 3, 3, 5, 29, 7, 2, 5, 7, 5, 3, 7, 2, 2, 19, 7, 3, 3, 2, 11, 19, 11, 2, 31, 5, 5, 3, 2, 2]
private lemma chunk102 : ∀ m : ℕ, m % 2 = 1 → 10251 ≤ m → m < 10351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 10251 wits102 (by omega) rfl
private def wits103 : List ℕ := [13, 2, 3, 3, 2, 3, 13, 23, 3, 7, 5, 2, 13, 5, 17, 3, 5, 2, 7, 7, 11, 3, 17, 5, 7, 11, 17, 13, 2, 5, 19, 7, 2, 13, 11, 11, 3, 7, 23, 31, 5, 53, 13, 13, 5, 13, 2, 2, 7, 2]
private lemma chunk103 : ∀ m : ℕ, m % 2 = 1 → 10351 ≤ m → m < 10451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 10351 wits103 (by omega) rfl
private def wits104 : List ℕ := [3, 3, 7, 3, 31, 13, 53, 19, 5, 2, 31, 2, 2, 3, 2, 3, 3, 7, 3, 7, 29, 2, 13, 5, 5, 3, 2, 17, 31, 7, 3, 7, 2, 2, 7, 11, 3, 3, 5, 2, 13, 7, 17, 3, 5, 5, 7, 2, 2, 31]
private lemma chunk104 : ∀ m : ℕ, m % 2 = 1 → 10451 ≤ m → m < 10551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 10451 wits104 (by omega) rfl
private def wits105 : List ℕ := [11, 3, 3, 7, 131, 13, 13, 11, 13, 5, 5, 67, 2, 71, 19, 13, 2, 7, 7, 11, 3, 17, 17, 37, 5, 11, 13, 2, 5, 19, 19, 2, 7, 2, 11, 3, 2, 3, 37, 2, 3, 13, 13, 3, 19, 5, 2, 7, 2, 17]
private lemma chunk105 : ∀ m : ℕ, m % 2 = 1 → 10551 ≤ m → m < 10651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 10551 wits105 (by omega) rfl
private def wits106 : List ℕ := [3, 5, 2, 7, 29, 23, 3, 17, 2, 7, 5, 2, 3, 11, 2, 3, 2, 11, 3, 11, 3, 13, 7, 5, 61, 11, 2, 13, 2, 29, 3, 7, 3, 13, 7, 89, 7, 2, 2, 37, 5, 3, 3, 17, 2, 19, 7, 2, 3, 2]
private lemma chunk106 : ∀ m : ℕ, m % 2 = 1 → 10651 ≤ m → m < 10751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 10651 wits106 (by omega) rfl
private def wits107 : List ℕ := [5, 3, 2, 3, 19, 13, 3, 7, 7, 2, 13, 5, 11, 3, 5, 23, 19, 7, 2, 7, 13, 5, 3, 2, 11, 43, 17, 2, 31, 7, 5, 3, 2, 11, 19, 5, 3, 37, 7, 5, 43, 13, 23, 7, 5, 11, 13, 7, 2, 31]
private lemma chunk107 : ∀ m : ℕ, m % 2 = 1 → 10751 ≤ m → m < 10851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 10751 wits107 (by omega) rfl
private def wits108 : List ℕ := [23, 2, 3, 13, 11, 3, 2, 17, 67, 2, 3, 43, 2, 2, 31, 19, 2, 3, 5, 17, 3, 5, 23, 37, 2, 5, 7, 2, 2, 7, 31, 3, 3, 7, 2, 61, 5, 2, 3, 5, 5, 3, 11, 23, 7, 11, 5, 7, 7, 5]
private lemma chunk108 : ∀ m : ℕ, m % 2 = 1 → 10851 ≤ m → m < 10951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 10851 wits108 (by omega) rfl
private def wits109 : List ℕ := [13, 2, 2, 13, 7, 3, 3, 2, 17, 67, 11, 2, 43, 5, 5, 3, 17, 29, 13, 2, 11, 7, 2, 3, 19, 31, 2, 7, 13, 2, 3, 5, 23, 3, 2, 23, 67, 11, 3, 7, 23, 5, 7, 11, 17, 13, 2, 11, 31, 7]
private lemma chunk109 : ∀ m : ℕ, m % 2 = 1 → 10951 ≤ m → m < 11051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 10951 wits109 (by omega) rfl
private def wits110 : List ℕ := [3, 13, 19, 41, 7, 11, 2, 67, 5, 29, 3, 2, 2, 13, 29, 3, 3, 2, 2, 19, 11, 3, 3, 5, 2, 19, 2, 47, 3, 2, 3, 7, 7, 3, 61, 23, 5, 7, 5, 2, 13, 2, 2, 3, 7, 3, 3, 11, 2, 7]
private lemma chunk110 : ∀ m : ℕ, m % 2 = 1 → 11051 ≤ m → m < 11151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 11051 wits110 (by omega) rfl
private def wits111 : List ℕ := [13, 5, 3, 5, 5, 13, 13, 2, 67, 7, 5, 3, 2, 2, 19, 11, 3, 3, 2, 2, 13, 2, 3, 3, 5, 3, 43, 7, 11, 19, 5, 2, 7, 5, 11, 3, 13, 29, 7, 2, 23, 7, 13, 3, 19, 23, 23, 19, 11, 11]
private lemma chunk111 : ∀ m : ℕ, m % 2 = 1 → 11151 ≤ m → m < 11251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 11151 wits111 (by omega) rfl
private def wits112 : List ℕ := [31, 5, 2, 103, 2, 11, 3, 11, 2, 7, 19, 2, 3, 2, 5, 3, 5, 3, 61, 2, 5, 43, 2, 3, 7, 5, 2, 31, 7, 17, 3, 5, 2, 7, 5, 41, 3, 19, 2, 7, 11, 2, 3, 2, 5, 3, 7, 2, 13, 11]
private lemma chunk112 : ∀ m : ℕ, m % 2 = 1 → 11251 ≤ m → m < 11351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 11251 wits112 (by omega) rfl
private def wits113 : List ℕ := [5, 3, 7, 5, 109, 5, 29, 13, 2, 2, 43, 7, 3, 3, 17, 23, 13, 2, 11, 37, 5, 3, 19, 17, 2, 43, 13, 11, 3, 2, 41, 19, 2, 3, 31, 13, 3, 7, 2, 29, 19, 5, 3, 43, 2, 11, 73, 23, 3, 7]
private lemma chunk113 : ∀ m : ℕ, m % 2 = 1 → 11351 ≤ m → m < 11451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 11351 wits113 (by omega) rfl
private def wits114 : List ℕ := [5, 2, 7, 11, 2, 3, 2, 17, 3, 19, 3, 13, 29, 5, 7, 11, 2, 67, 2, 17, 3, 7, 3, 13, 2, 23, 7, 2, 2, 31, 5, 2, 3, 43, 2, 3, 5, 11, 3, 5, 5, 73, 2, 5, 7, 13, 2, 7, 7, 29]
private lemma chunk114 : ∀ m : ℕ, m % 2 = 1 → 11451 ≤ m → m < 11551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 11451 wits114 (by omega) rfl
private def wits115 : List ℕ := [3, 7, 11, 37, 5, 29, 19, 2, 2, 31, 11, 3, 3, 11, 11, 61, 7, 11, 13, 5, 5, 13, 2, 53, 19, 13, 2, 7, 7, 2, 3, 2, 11, 3, 5, 3, 13, 17, 5, 67, 13, 2, 7, 2, 11, 3, 7, 3, 31, 2]
private lemma chunk115 : ∀ m : ℕ, m % 2 = 1 → 11551 ≤ m → m < 11651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 11551 wits115 (by omega) rfl
private def wits116 : List ℕ := [23, 7, 13, 3, 31, 5, 17, 37, 11, 29, 19, 2, 11, 7, 19, 3, 13, 11, 17, 7, 13, 2, 31, 2, 29, 3, 19, 2, 37, 11, 23, 3, 2, 2, 31, 5, 3, 3, 41, 5, 19, 2, 2, 7, 5, 3, 3, 7, 2, 19]
private lemma chunk116 : ∀ m : ℕ, m % 2 = 1 → 11651 ≤ m → m < 11751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 11651 wits116 (by omega) rfl
private def wits117 : List ℕ := [29, 17, 3, 5, 2, 13, 23, 11, 3, 11, 5, 7, 7, 11, 37, 13, 5, 13, 7, 11, 43, 2, 2, 31, 2, 3, 3, 2, 3, 19, 29, 3, 37, 2, 5, 13, 2, 3, 31, 2, 3, 7, 7, 2, 7, 5, 2, 3, 2, 2]
private lemma chunk117 : ∀ m : ℕ, m % 2 = 1 → 11751 ≤ m → m < 11851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 11751 wits117 (by omega) rfl
private def wits118 : List ℕ := [3, 5, 2, 3, 47, 5, 3, 11, 5, 7, 5, 5, 37, 7, 2, 13, 2, 23, 3, 7, 3, 13, 7, 71, 61, 11, 2, 13, 5, 11, 3, 2, 11, 13, 2, 3, 7, 2, 3, 19, 13, 3, 13, 5, 2, 19, 2, 41, 3, 2]
private lemma chunk118 : ∀ m : ℕ, m % 2 = 1 → 11851 ≤ m → m < 11951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 11851 wits118 (by omega) rfl
private def wits119 : List ℕ := [3, 7, 2, 2, 7, 23, 3, 3, 5, 2, 13, 5, 2, 3, 5, 5, 3, 2, 2, 7, 11, 3, 3, 2, 5, 13, 2, 3, 13, 5, 3, 13, 7, 23, 19, 5, 2, 7, 2, 11, 3, 17, 3, 7, 17, 11, 7, 13, 5, 19]
private lemma chunk119 : ∀ m : ℕ, m % 2 = 1 → 11951 ≤ m → m < 12051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 11951 wits119 (by omega) rfl
private def wits120 : List ℕ := [5, 2, 19, 2, 2, 3, 7, 2, 3, 11, 23, 3, 11, 5, 19, 5, 5, 13, 2, 2, 13, 7, 3, 3, 7, 53, 37, 7, 17, 37, 5, 2, 13, 2, 29, 3, 2, 2, 7, 2, 3, 3, 2, 3, 19, 5, 3, 13, 5, 5]
private lemma chunk120 : ∀ m : ℕ, m % 2 = 1 → 12051 ≤ m → m < 12151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 12051 wits120 (by omega) rfl
private def wits121 : List ℕ := [31, 5, 23, 7, 2, 11, 7, 2, 3, 7, 23, 2, 7, 2, 2, 3, 5, 3, 3, 5, 23, 19, 11, 5, 7, 5, 5, 7, 11, 17, 13, 2, 41, 7, 2, 3, 13, 19, 2, 31, 11, 17, 3, 5, 29, 43, 2, 11, 13, 11]
private lemma chunk121 : ∀ m : ℕ, m % 2 = 1 → 12151 ≤ m → m < 12251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 12151 wits121 (by omega) rfl
private def wits122 : List ℕ := [3, 7, 2, 2, 7, 13, 3, 3, 2, 2, 19, 29, 3, 3, 2, 5, 7, 2, 3, 31, 5, 2, 7, 2, 11, 3, 5, 2, 7, 5, 53, 3, 11, 2, 7, 5, 107, 3, 11, 5, 13, 7, 41, 7, 2, 5, 13, 2, 3, 19]
private lemma chunk122 : ∀ m : ℕ, m % 2 = 1 → 12251 ≤ m → m < 12351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 12251 wits122 (by omega) rfl
private def wits123 : List ℕ := [11, 3, 13, 7, 2, 31, 2, 11, 3, 5, 3, 13, 17, 11, 7, 13, 5, 7, 5, 2, 19, 2, 2, 3, 7, 3, 3, 13, 2, 31, 11, 5, 3, 2, 5, 19, 23, 2, 13, 2, 5, 3, 7, 2, 37, 5, 29, 3, 7, 2]
private lemma chunk123 : ∀ m : ℕ, m % 2 = 1 → 12351 ≤ m → m < 12451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 12351 wits123 (by omega) rfl
private def wits124 : List ℕ := [13, 2, 71, 3, 17, 3, 43, 7, 2, 7, 29, 2, 3, 5, 11, 3, 13, 23, 31, 2, 5, 7, 2, 3, 19, 11, 2, 13, 2, 11, 3, 2, 3, 13, 2, 3, 37, 11, 2, 7, 5, 2, 3, 5, 11, 3, 2, 11, 7, 17]
private lemma chunk124 : ∀ m : ℕ, m % 2 = 1 → 12451 ≤ m → m < 12551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 12451 wits124 (by omega) rfl
private def wits125 : List ℕ := [3, 7, 2, 2, 7, 11, 2, 3, 5, 2, 3, 7, 11, 3, 5, 5, 7, 2, 5, 19, 11, 2, 7, 7, 2, 3, 7, 2, 3, 5, 29, 3, 11, 2, 37, 13, 5, 3, 2, 2, 13, 7, 2, 3, 7, 5, 3, 7, 17, 19]
private lemma chunk125 : ∀ m : ℕ, m % 2 = 1 → 12551 ≤ m → m < 12651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 12551 wits125 (by omega) rfl
private def wits126 : List ℕ := [5, 2, 19, 2, 5, 3, 2, 3, 7, 2, 3, 13, 2, 3, 19, 5, 3, 31, 2, 11, 19, 5, 3, 7, 5, 11, 7, 2, 11, 7, 5, 2, 7, 13, 2, 3, 13, 11, 3, 2, 23, 37, 11, 2, 31, 11, 5, 3, 11, 17]
private lemma chunk126 : ∀ m : ℕ, m % 2 = 1 → 12651 ≤ m → m < 12751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 12651 wits126 (by omega) rfl
private def wits127 : List ℕ := [13, 5, 2, 13, 2, 5, 3, 19, 3, 7, 19, 2, 13, 7, 2, 3, 5, 11, 3, 17, 11, 13, 7, 2, 7, 11, 5, 3, 2, 11, 19, 7, 2, 13, 7, 5, 3, 2, 11, 79, 5, 3, 37, 2, 2, 19, 13, 2, 3, 5]
private lemma chunk127 : ∀ m : ℕ, m % 2 = 1 → 12751 ≤ m → m < 12851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 12751 wits127 (by omega) rfl
private def wits128 : List ℕ := [11, 3, 7, 2, 31, 5, 5, 3, 13, 2, 43, 19, 17, 3, 7, 5, 43, 7, 11, 31, 19, 5, 13, 7, 17, 31, 13, 2, 31, 2, 11, 3, 2, 3, 31, 29, 2, 13, 2, 5, 3, 2, 2, 31, 2, 3, 3, 7, 3, 7]
private lemma chunk128 : ∀ m : ℕ, m % 2 = 1 → 12851 ≤ m → m < 12951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 12851 wits128 (by omega) rfl
private def wits129 : List ℕ := [5, 29, 7, 2, 5, 19, 5, 3, 7, 2, 29, 7, 2, 3, 7, 5, 2, 37, 11, 2, 3, 5, 2, 3, 2, 53, 3, 11, 3, 7, 11, 5, 7, 2, 2, 13, 2, 2, 3, 7, 3, 3, 7, 23, 7, 5, 5, 13, 5, 2]
private lemma chunk129 : ∀ m : ℕ, m % 2 = 1 → 12951 ≤ m → m < 13051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 12951 wits129 (by omega) rfl
private def wits130 : List ℕ := [19, 2, 11, 3, 2, 3, 7, 2, 3, 19, 11, 3, 19, 5, 2, 73, 5, 29, 3, 5, 11, 7, 11, 11, 7, 23, 5, 7, 13, 2, 13, 13, 2, 3, 2, 11, 3, 2, 3, 61, 11, 3, 19, 2, 5, 13, 2, 3, 13, 5]
private lemma chunk130 : ∀ m : ℕ, m % 2 = 1 → 13051 ≤ m → m < 13151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 13051 wits130 (by omega) rfl
private def wits131 : List ℕ := [3, 13, 7, 23, 7, 5, 2, 7, 2, 17, 3, 17, 2, 7, 2, 11, 3, 17, 2, 19, 5, 2, 3, 11, 2, 3, 2, 29, 3, 11, 3, 13, 7, 5, 7, 23, 5, 13, 5, 17, 13, 2, 2, 37, 7, 3, 3, 2, 11, 31]
private lemma chunk131 : ∀ m : ℕ, m % 2 = 1 → 13151 ≤ m → m < 13251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 13151 wits131 (by omega) rfl
private def wits132 : List ℕ := [11, 3, 13, 2, 5, 19, 13, 2, 13, 5, 11, 3, 2, 23, 19, 5, 2, 7, 13, 5, 3, 23, 17, 7, 5, 41, 19, 7, 2, 61, 19, 2, 3, 11, 17, 3, 7, 2, 43, 2, 5, 3, 19, 3, 19, 29, 2, 13, 2, 5]
private lemma chunk132 : ∀ m : ℕ, m % 2 = 1 → 13251 ≤ m → m < 13351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 13251 wits132 (by omega) rfl
private def wits133 : List ℕ := [3, 2, 2, 31, 29, 3, 3, 7, 5, 7, 5, 107, 31, 5, 5, 19, 2, 11, 7, 37, 3, 7, 7, 2, 31, 11, 17, 3, 5, 29, 19, 2, 2, 13, 11, 3, 3, 11, 2, 61, 13, 2, 3, 2, 5, 3, 13, 3, 37, 17]
private lemma chunk133 : ∀ m : ℕ, m % 2 = 1 → 13351 ≤ m → m < 13451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 13351 wits133 (by omega) rfl
private def wits134 : List ℕ := [5, 7, 7, 2, 37, 5, 17, 3, 2, 11, 13, 2, 3, 7, 2, 3, 19, 2, 3, 19, 5, 2, 43, 5, 11, 3, 2, 11, 7, 5, 3, 7, 2, 5, 7, 13, 3, 7, 5, 2, 43, 7, 17, 3, 2, 29, 7, 11, 3, 19]
private lemma chunk134 : ∀ m : ℕ, m % 2 = 1 → 13451 ≤ m → m < 13551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 13451 wits134 (by omega) rfl
private def wits135 : List ℕ := [11, 2, 7, 11, 29, 3, 5, 11, 13, 2, 29, 13, 11, 3, 7, 13, 2, 31, 11, 101, 3, 2, 23, 61, 17, 3, 13, 17, 2, 7, 11, 2, 3, 5, 41, 3, 7, 11, 13, 2, 5, 7, 2, 3, 19, 11, 2, 31, 7, 2]
private lemma chunk135 : ∀ m : ℕ, m % 2 = 1 → 13551 ≤ m → m < 13651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 13551 wits135 (by omega) rfl
private def wits136 : List ℕ := [3, 5, 11, 3, 5, 23, 37, 2, 5, 7, 13, 3, 7, 37, 11, 13, 7, 2, 67, 5, 53, 3, 2, 2, 31, 11, 2, 3, 2, 2, 3, 2, 3, 3, 5, 3, 13, 2, 2, 19, 5, 3, 3, 2, 2, 43, 7, 2, 3, 5]
private lemma chunk136 : ∀ m : ℕ, m % 2 = 1 → 13651 ≤ m → m < 13751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 13651 wits136 (by omega) rfl
private def wits137 : List ℕ := [5, 3, 17, 11, 37, 5, 5, 7, 2, 5, 19, 2, 2, 7, 2, 3, 3, 7, 3, 109, 5, 47, 13, 2, 5, 13, 5, 2, 7, 11, 11, 3, 2, 11, 7, 5, 2, 13, 13, 5, 3, 13, 53, 7, 5, 41, 19, 2, 2, 19]
private lemma chunk137 : ∀ m : ℕ, m % 2 = 1 → 13751 ≤ m → m < 13851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 13751 wits137 (by omega) rfl
private def wits138 : List ℕ := [11, 3, 3, 2, 17, 13, 7, 3, 13, 5, 5, 19, 2, 11, 97, 5, 3, 7, 7, 2, 79, 2, 2, 3, 2, 3, 3, 23, 3, 19, 13, 5, 7, 2, 2, 43, 2, 3, 3, 2, 3, 7, 7, 2, 7, 5, 5, 3, 2, 2]
private lemma chunk138 : ∀ m : ℕ, m % 2 = 1 → 13851 ≤ m → m < 13951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 13851 wits138 (by omega) rfl
private def wits139 : List ℕ := [19, 5, 3, 3, 7, 5, 7, 11, 11, 7, 5, 5, 37, 7, 2, 13, 2, 59, 3, 7, 3, 19, 11, 41, 31, 11, 5, 13, 5, 11, 13, 2, 2, 13, 7, 3, 3, 2, 2, 19, 19, 3, 3, 5, 5, 43, 17, 2, 31, 2]
private lemma chunk139 : ∀ m : ℕ, m % 2 = 1 → 13951 ≤ m → m < 14051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 13951 wits139 (by omega) rfl
private def wits140 : List ℕ := [5, 3, 7, 3, 19, 23, 23, 7, 2, 5, 13, 2, 3, 31, 31, 3, 19, 7, 2, 7, 5, 53, 3, 2, 2, 13, 2, 3, 3, 29, 3, 7, 13, 11, 19, 5, 2, 31, 5, 89, 3, 13, 17, 7, 7, 59, 7, 11, 5, 19]
private lemma chunk140 : ∀ m : ℕ, m % 2 = 1 → 14051 ≤ m → m < 14151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 14051 wits140 (by omega) rfl
private def wits141 : List ℕ := [19, 29, 13, 41, 2, 13, 7, 2, 3, 2, 11, 3, 2, 3, 31, 19, 3, 13, 13, 2, 13, 2, 11, 3, 5, 3, 19, 7, 17, 7, 13, 2, 7, 5, 17, 3, 2, 89, 37, 7, 3, 7, 19, 2, 19, 11, 17, 3, 5, 41]
private lemma chunk141 : ∀ m : ℕ, m % 2 = 1 → 14151 ≤ m → m < 14251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 14151 wits141 (by omega) rfl
private def wits142 : List ℕ := [43, 7, 23, 13, 2, 5, 7, 2, 2, 61, 23, 3, 3, 7, 17, 13, 5, 11, 61, 5, 5, 37, 11, 2, 7, 13, 29, 3, 7, 2, 13, 17, 29, 3, 2, 5, 79, 13, 3, 19, 11, 5, 31, 2, 2, 43, 2, 3, 3, 7]
private lemma chunk142 : ∀ m : ℕ, m % 2 = 1 → 14251 ≤ m → m < 14351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 14251 wits142 (by omega) rfl
private def wits143 : List ℕ := [3, 13, 13, 2, 7, 5, 2, 3, 5, 11, 3, 19, 29, 7, 7, 5, 7, 2, 5, 61, 11, 3, 19, 7, 41, 19, 2, 2, 13, 5, 3, 3, 11, 2, 61, 31, 2, 3, 2, 5, 3, 19, 2, 67, 2, 5, 3, 7, 2, 37]
private lemma chunk143 : ∀ m : ℕ, m % 2 = 1 → 14351 ≤ m → m < 14451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 14351 wits143 (by omega) rfl
private def wits144 : List ℕ := [5, 2, 3, 7, 5, 3, 2, 2, 7, 31, 3, 3, 7, 2, 7, 29, 17, 3, 5, 5, 13, 7, 2, 31, 11, 5, 3, 2, 11, 79, 11, 3, 13, 7, 2, 19, 13, 11, 3, 5, 23, 67, 2, 11, 19, 13, 3, 7, 17, 2]
private lemma chunk144 : ∀ m : ℕ, m % 2 = 1 → 14451 ≤ m → m < 14551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 14451 wits144 (by omega) rfl
private def wits145 : List ℕ := [13, 2, 17, 3, 2, 3, 19, 2, 2, 31, 19, 2, 3, 2, 2, 3, 5, 3, 3, 5, 5, 7, 23, 5, 7, 5, 5, 7, 2, 2, 139, 7, 3, 3, 7, 11, 13, 11, 47, 79, 5, 5, 31, 2, 11, 13, 2, 2, 7, 2]
private lemma chunk145 : ∀ m : ℕ, m % 2 = 1 → 14551 ≤ m → m < 14651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 14551 wits145 (by omega) rfl
private def wits146 : List ℕ := [3, 3, 2, 3, 31, 5, 3, 13, 5, 2, 19, 2, 41, 3, 5, 3, 7, 2, 17, 7, 43, 3, 7, 5, 2, 19, 19, 53, 3, 5, 29, 7, 2, 11, 37, 11, 3, 7, 11, 2, 13, 2, 23, 3, 2, 3, 13, 11, 2, 109]
private lemma chunk146 : ∀ m : ℕ, m % 2 = 1 → 14651 ≤ m → m < 14751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 14651 wits146 (by omega) rfl
private def wits147 : List ℕ := [29, 2, 3, 2, 41, 3, 2, 3, 31, 2, 3, 7, 2, 3, 7, 5, 2, 19, 2, 17, 3, 5, 2, 7, 2, 11, 3, 11, 3, 7, 5, 2, 7, 13, 5, 3, 5, 11, 7, 2, 41, 37, 7, 2, 7, 11, 2, 3, 2, 17]
private lemma chunk147 : ∀ m : ℕ, m % 2 = 1 → 14751 ≤ m → m < 14851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 14751 wits147 (by omega) rfl
private def wits148 : List ℕ := [3, 5, 3, 13, 2, 5, 13, 19, 2, 7, 5, 17, 3, 7, 41, 31, 2, 2, 7, 17, 3, 3, 2, 23, 7, 11, 2, 19, 2, 5, 3, 2, 3, 13, 5, 3, 7, 7, 5, 37, 5, 17, 7, 5, 2, 139, 7, 2, 3, 17]
private lemma chunk148 : ∀ m : ℕ, m % 2 = 1 → 14851 ≤ m → m < 14951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 14851 wits148 (by omega) rfl
private def wits149 : List ℕ := [23, 3, 2, 11, 67, 31, 2, 19, 2, 5, 3, 2, 3, 43, 5, 3, 13, 2, 5, 31, 5, 3, 7, 5, 2, 13, 7, 17, 3, 5, 11, 7, 17, 11, 19, 19, 5, 7, 11, 2, 19, 2, 11, 3, 7, 3, 13, 11, 2, 19]
private lemma chunk149 : ∀ m : ℕ, m % 2 = 1 → 14951 ≤ m → m < 15051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 14951 wits149 (by omega) rfl
private def wits150 : List ℕ := [13, 5, 3, 5, 17, 13, 23, 17, 37, 2, 5, 7, 17, 2, 31, 19, 17, 3, 7, 2, 19, 2, 41, 3, 2, 3, 19, 11, 2, 7, 29, 5, 3, 2, 11, 13, 2, 3, 31, 7, 3, 7, 13, 2, 7, 5, 47, 3, 2, 11]
private lemma chunk150 : ∀ m : ℕ, m % 2 = 1 → 15051 ≤ m → m < 15151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 15051 wits150 (by omega) rfl
private def wits151 : List ℕ := [79, 2, 2, 7, 41, 3, 3, 2, 17, 19, 5, 3, 37, 2, 5, 13, 19, 3, 7, 2, 53, 7, 7, 3, 31, 5, 2, 7, 41, 2, 3, 5, 2, 3, 11, 53, 3, 11, 5, 7, 31, 2, 13, 11, 5, 3, 2, 23, 37, 2]
private lemma chunk151 : ∀ m : ℕ, m % 2 = 1 → 15151 ≤ m → m < 15251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 15151 wits151 (by omega) rfl
private def wits152 : List ℕ := [3, 13, 7, 2, 19, 11, 29, 3, 5, 59, 61, 5, 2, 13, 2, 5, 3, 2, 2, 7, 13, 2, 3, 7, 5, 3, 2, 2, 67, 5, 3, 3, 2, 5, 7, 11, 2, 7, 5, 2, 3, 7, 2, 3, 5, 41, 3, 2, 2, 31]
private lemma chunk152 : ∀ m : ℕ, m % 2 = 1 → 15251 ≤ m → m < 15351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 15251 wits152 (by omega) rfl
private def wits153 : List ℕ := [11, 3, 3, 11, 5, 43, 7, 2, 13, 5, 5, 3, 2, 2, 19, 13, 3, 3, 7, 2, 13, 2, 11, 3, 2, 3, 13, 7, 2, 31, 13, 5, 3, 2, 11, 19, 5, 3, 37, 2, 5, 7, 13, 3, 7, 5, 2, 37, 7, 11]
private lemma chunk153 : ∀ m : ℕ, m % 2 = 1 → 15351 ≤ m → m < 15451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 15351 wits153 (by omega) rfl
private def wits154 : List ℕ := [3, 5, 2, 7, 2, 11, 3, 11, 2, 7, 11, 23, 3, 2, 5, 13, 2, 3, 13, 2, 3, 43, 7, 3, 7, 5, 23, 13, 5, 2, 19, 2, 11, 3, 17, 3, 7, 19, 2, 7, 11, 5, 3, 5, 11, 61, 2, 23, 13, 7]
private lemma chunk154 : ∀ m : ℕ, m % 2 = 1 → 15451 ≤ m → m < 15551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 15451 wits154 (by omega) rfl
private def wits155 : List ℕ := [3, 7, 11, 2, 37, 11, 17, 3, 2, 41, 13, 37, 2, 13, 17, 5, 3, 2, 17, 61, 5, 3, 19, 2, 2, 13, 17, 3, 3, 5, 23, 19, 7, 2, 19, 5, 2, 3, 23, 11, 3, 17, 2, 7, 7, 5, 3, 2, 5, 19]
private lemma chunk155 : ∀ m : ℕ, m % 2 = 1 → 15551 ≤ m → m < 15651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 15551 wits155 (by omega) rfl
private def wits156 : List ℕ := [23, 3, 13, 2, 2, 31, 2, 2, 3, 5, 3, 3, 7, 2, 19, 5, 2, 3, 2, 5, 3, 19, 2, 7, 2, 5, 3, 7, 3, 31, 5, 53, 31, 7, 5, 19, 5, 23, 7, 11, 11, 13, 7, 11, 7, 31, 2, 13, 2, 2]
private lemma chunk156 : ∀ m : ℕ, m % 2 = 1 → 15651 ≤ m → m < 15751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 15651 wits156 (by omega) rfl
private def wits157 : List ℕ := [3, 2, 2, 3, 11, 3, 3, 2, 5, 37, 5, 3, 13, 2, 5, 19, 2, 3, 7, 2, 3, 7, 7, 3, 19, 5, 2, 7, 2, 71, 3, 2, 3, 7, 2, 3, 7, 2, 3, 7, 5, 2, 13, 5, 2, 3, 5, 23, 3, 5]
private lemma chunk157 : ∀ m : ℕ, m % 2 = 1 → 15751 ≤ m → m < 15851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 15751 wits157 (by omega) rfl
private def wits158 : List ℕ := [23, 7, 11, 5, 7, 11, 5, 7, 17, 17, 13, 7, 2, 13, 7, 29, 3, 11, 41, 19, 11, 2, 13, 2, 5, 3, 2, 2, 13, 17, 3, 3, 7, 2, 19, 5, 2, 3, 5, 2, 3, 7, 2, 3, 2, 5, 3, 7, 3, 19]
private lemma chunk158 : ∀ m : ℕ, m % 2 = 1 → 15851 ≤ m → m < 15951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 15851 wits158 (by omega) rfl
private def wits159 : List ℕ := [23, 2, 19, 7, 5, 3, 5, 11, 37, 7, 23, 43, 2, 5, 7, 13, 3, 13, 2, 2, 13, 7, 3, 3, 5, 11, 67, 13, 2, 31, 5, 5, 3, 2, 29, 31, 2, 3, 7, 7, 3, 19, 29, 17, 19, 5, 17, 31, 5, 2]
private lemma chunk159 : ∀ m : ℕ, m % 2 = 1 → 15951 ≤ m → m < 16051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 15951 wits159 (by omega) rfl
private def wits160 : List ℕ := [31, 19, 17, 3, 11, 11, 7, 19, 41, 37, 19, 2, 13, 2, 2, 3, 2, 2, 3, 2, 3, 3, 11, 3, 37, 5, 2, 13, 2, 5, 3, 2, 3, 7, 2, 3, 7, 7, 2, 7, 5, 29, 3, 5, 29, 43, 2, 11, 7, 11]
private lemma chunk160 : ∀ m : ℕ, m % 2 = 1 → 16051 ≤ m → m < 16151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 16051 wits160 (by omega) rfl
private def wits161 : List ℕ := [3, 7, 2, 2, 7, 11, 3, 3, 5, 17, 13, 13, 11, 13, 5, 5, 7, 11, 41, 97, 11, 17, 7, 7, 2, 13, 2, 2, 3, 2, 3, 3, 11, 3, 19, 19, 5, 19, 5, 5, 13, 2, 41, 61, 2, 3, 7, 2, 2, 7]
private lemma chunk161 : ∀ m : ℕ, m % 2 = 1 → 16151 ≤ m → m < 16251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 16151 wits161 (by omega) rfl
private def wits162 : List ℕ := [23, 3, 3, 5, 59, 61, 5, 2, 37, 2, 5, 3, 11, 3, 7, 11, 2, 7, 7, 2, 3, 5, 23, 3, 29, 29, 37, 7, 5, 7, 11, 5, 31, 2, 11, 13, 7, 3, 13, 7, 53, 13, 2, 11, 19, 5, 3, 19, 47, 2]
private lemma chunk162 : ∀ m : ℕ, m % 2 = 1 → 16251 ≤ m → m < 16351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 16251 wits162 (by omega) rfl
private def wits163 : List ℕ := [31, 13, 2, 3, 5, 11, 3, 2, 17, 19, 13, 3, 7, 2, 2, 19, 19, 2, 3, 5, 41, 3, 7, 2, 37, 5, 5, 3, 11, 5, 43, 23, 23, 7, 7, 5, 13, 7, 2, 79, 31, 2, 3, 2, 41, 3, 2, 3, 43, 2]
private lemma chunk163 : ∀ m : ℕ, m % 2 = 1 → 16351 ≤ m → m < 16451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 16351 wits163 (by omega) rfl
private def wits164 : List ℕ := [3, 13, 17, 3, 61, 5, 2, 13, 2, 2, 3, 5, 3, 3, 31, 29, 7, 13, 5, 7, 5, 2, 61, 2, 11, 3, 2, 3, 7, 2, 3, 19, 11, 3, 37, 5, 23, 13, 5, 59, 13, 5, 2, 7, 11, 11, 3, 2, 17, 7]
private lemma chunk164 : ∀ m : ℕ, m % 2 = 1 → 16451 ≤ m → m < 16551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 16451 wits164 (by omega) rfl
private def wits165 : List ℕ := [13, 3, 13, 13, 5, 43, 2, 11, 31, 2, 3, 19, 7, 2, 19, 11, 2, 3, 5, 2, 3, 5, 23, 3, 19, 5, 7, 19, 5, 7, 23, 5, 37, 7, 2, 103, 2, 47, 3, 7, 3, 13, 2, 23, 19, 11, 3, 19, 2, 2]
private lemma chunk165 : ∀ m : ℕ, m % 2 = 1 → 16551 ≤ m → m < 16651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 16551 wits165 (by omega) rfl
private def wits166 : List ℕ := [13, 29, 3, 3, 5, 11, 7, 2, 2, 31, 5, 2, 3, 2, 29, 3, 17, 3, 7, 2, 5, 43, 11, 3, 19, 5, 17, 7, 2, 2, 13, 5, 2, 3, 2, 11, 3, 19, 3, 7, 5, 5, 13, 11, 5, 31, 5, 2, 7, 7]
private lemma chunk166 : ∀ m : ℕ, m % 2 = 1 → 16651 ≤ m → m < 16751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 16651 wits166 (by omega) rfl
private def wits167 : List ℕ := [23, 3, 7, 2, 7, 11, 2, 3, 17, 5, 3, 37, 2, 13, 2, 5, 3, 7, 3, 37, 11, 17, 13, 7, 5, 19, 2, 29, 13, 17, 3, 19, 7, 11, 7, 31, 47, 19, 2, 11, 43, 13, 3, 43, 2, 23, 7, 2, 2, 37]
private lemma chunk167 : ∀ m : ℕ, m % 2 = 1 → 16751 ≤ m → m < 16851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 16751 wits167 (by omega) rfl
private def wits168 : List ℕ := [5, 3, 3, 23, 2, 79, 5, 17, 3, 5, 5, 43, 11, 17, 7, 19, 5, 7, 2, 29, 13, 19, 2, 31, 2, 41, 3, 2, 3, 31, 5, 3, 13, 2, 2, 31, 5, 3, 3, 5, 11, 13, 7, 2, 7, 5, 2, 3, 2, 47]
private lemma chunk168 : ∀ m : ℕ, m % 2 = 1 → 16851 ≤ m → m < 16951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 16851 wits168 (by omega) rfl
private def wits169 : List ℕ := [3, 2, 3, 7, 2, 3, 19, 17, 3, 37, 5, 29, 13, 5, 2, 19, 5, 41, 3, 11, 11, 7, 2, 2, 7, 41, 2, 3, 13, 2, 3, 23, 11, 3, 5, 5, 19, 11, 2, 67, 11, 5, 3, 2, 17, 13, 2, 2, 13, 2]
private lemma chunk169 : ∀ m : ℕ, m % 2 = 1 → 16951 ≤ m → m < 17051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 16951 wits169 (by omega) rfl
private def wits170 : List ℕ := [3, 3, 19, 2, 31, 5, 2, 3, 5, 2, 3, 5, 11, 3, 17, 5, 7, 7, 5, 7, 13, 2, 19, 7, 11, 3, 7, 23, 37, 2, 23, 73, 2, 3, 31, 11, 2, 13, 23, 11, 3, 2, 11, 13, 2, 3, 67, 13, 3, 7]
private lemma chunk170 : ∀ m : ℕ, m % 2 = 1 → 17051 ≤ m → m < 17151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 17051 wits170 (by omega) rfl
private def wits171 : List ℕ := [13, 2, 7, 5, 29, 3, 5, 11, 37, 17, 23, 7, 2, 5, 7, 11, 2, 19, 11, 17, 3, 7, 11, 13, 2, 59, 13, 2, 2, 67, 11, 3, 3, 23, 2, 13, 2, 2, 3, 5, 3, 3, 17, 23, 7, 13, 5, 7, 2, 5]
private lemma chunk171 : ∀ m : ℕ, m % 2 = 1 → 17151 ≤ m → m < 17251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 17151 wits171 (by omega) rfl
private def wits172 : List ℕ := [19, 17, 2, 73, 7, 23, 3, 7, 53, 19, 5, 2, 19, 11, 5, 3, 23, 29, 7, 19, 11, 13, 7, 5, 61, 23, 17, 79, 2, 2, 13, 7, 2, 3, 11, 23, 3, 17, 11, 37, 5, 2, 13, 2, 5, 3, 2, 3, 7, 2]
private lemma chunk172 : ∀ m : ℕ, m % 2 = 1 → 17251 ≤ m → m < 17351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 17251 wits172 (by omega) rfl
private def wits173 : List ℕ := [3, 103, 7, 2, 19, 5, 47, 3, 2, 29, 31, 5, 2, 7, 11, 5, 3, 31, 11, 7, 5, 2, 13, 7, 2, 3, 2, 2, 3, 2, 3, 3, 7, 2, 37, 11, 5, 3, 5, 5, 13, 2, 2, 13, 7, 3, 3, 7, 2, 7]
private lemma chunk173 : ∀ m : ℕ, m % 2 = 1 → 17351 ≤ m → m < 17451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 17351 wits173 (by omega) rfl
private def wits174 : List ℕ := [19, 17, 3, 5, 2, 43, 13, 2, 3, 17, 5, 3, 7, 11, 19, 11, 2, 19, 2, 5, 3, 2, 3, 13, 2, 3, 19, 2, 2, 61, 5, 2, 3, 5, 11, 3, 5, 2, 7, 5, 5, 3, 2, 5, 7, 19, 3, 7, 7, 5]
private lemma chunk174 : ∀ m : ℕ, m % 2 = 1 → 17451 ≤ m → m < 17551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 17451 wits174 (by omega) rfl
private def wits175 : List ℕ := [43, 7, 2, 67, 5, 23, 3, 7, 2, 19, 11, 23, 3, 11, 5, 13, 19, 2, 13, 2, 5, 3, 2, 2, 31, 13, 3, 3, 7, 5, 61, 2, 2, 37, 5, 3, 3, 2, 11, 7, 31, 3, 7, 5, 2, 19, 2, 17, 3, 5]
private lemma chunk175 : ∀ m : ℕ, m % 2 = 1 → 17551 ≤ m → m < 17651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 17551 wits175 (by omega) rfl
private def wits176 : List ℕ := [3, 7, 7, 11, 67, 11, 5, 7, 5, 11, 19, 2, 2, 13, 7, 3, 3, 2, 11, 37, 19, 3, 43, 2, 2, 13, 13, 3, 3, 5, 11, 7, 7, 17, 31, 5, 2, 7, 13, 2, 3, 17, 17, 3, 7, 29, 67, 2, 5, 19]
private lemma chunk176 : ∀ m : ℕ, m % 2 = 1 → 17651 ≤ m → m < 17751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 17651 wits176 (by omega) rfl
private def wits177 : List ℕ := [19, 2, 79, 11, 17, 3, 2, 2, 31, 5, 3, 3, 19, 2, 19, 23, 23, 3, 5, 5, 73, 7, 11, 97, 2, 5, 7, 2, 2, 19, 13, 3, 3, 7, 17, 19, 2, 11, 31, 5, 3, 13, 11, 11, 7, 13, 2, 7, 5, 11]
private lemma chunk177 : ∀ m : ℕ, m % 2 = 1 → 17751 ≤ m → m < 17851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 17751 wits177 (by omega) rfl
private def wits178 : List ℕ := [3, 2, 2, 31, 19, 3, 3, 13, 2, 37, 11, 17, 3, 5, 2, 19, 7, 17, 3, 19, 5, 7, 7, 2, 19, 19, 5, 3, 2, 41, 13, 19, 3, 31, 2, 5, 37, 2, 2, 31, 5, 3, 3, 2, 2, 13, 5, 2, 3, 5]
private lemma chunk178 : ∀ m : ℕ, m % 2 = 1 → 17851 ≤ m → m < 17951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 17851 wits178 (by omega) rfl
private def wits179 : List ℕ := [5, 3, 2, 47, 7, 5, 3, 7, 7, 5, 43, 2, 2, 7, 5, 3, 3, 7, 2, 19, 11, 2, 3, 2, 5, 3, 2, 2, 13, 11, 3, 3, 7, 5, 67, 5, 23, 13, 5, 2, 31, 7, 23, 3, 17, 41, 7, 7, 11, 79]
private lemma chunk179 : ∀ m : ℕ, m % 2 = 1 → 17951 ≤ m → m < 18051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 17951 wits179 (by omega) rfl
private def wits180 : List ℕ := [43, 5, 19, 2, 2, 13, 2, 2, 3, 7, 3, 3, 2, 2, 37, 5, 3, 3, 5, 5, 13, 2, 17, 7, 5, 3, 7, 2, 17, 19, 19, 2, 7, 5, 41, 3, 17, 17, 43, 5, 11, 7, 2, 2, 19, 19, 2, 3, 2, 2]
private lemma chunk180 : ∀ m : ℕ, m % 2 = 1 → 18051 ≤ m → m < 18151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 18051 wits180 (by omega) rfl
private def wits181 : List ℕ := [3, 7, 3, 3, 2, 5, 13, 2, 3, 31, 5, 3, 7, 7, 17, 13, 5, 2, 7, 5, 29, 3, 17, 2, 7, 13, 29, 3, 2, 5, 19, 17, 2, 37, 11, 5, 3, 7, 2, 19, 5, 2, 3, 7, 2, 3, 23, 2, 3, 2]
private lemma chunk181 : ∀ m : ℕ, m % 2 = 1 → 18151 ≤ m → m < 18251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 18151 wits181 (by omega) rfl
private def wits182 : List ℕ := [5, 3, 7, 3, 79, 23, 5, 43, 2, 2, 19, 2, 3, 3, 7, 3, 19, 2, 11, 7, 5, 3, 13, 5, 11, 19, 2, 2, 7, 5, 3, 3, 13, 2, 67, 11, 2, 3, 2, 2, 3, 13, 3, 3, 11, 5, 7, 2, 5, 97]
private lemma chunk182 : ∀ m : ℕ, m % 2 = 1 → 18251 ≤ m → m < 18351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 18251 wits182 (by omega) rfl
private def wits183 : List ℕ := [5, 3, 13, 2, 17, 13, 7, 3, 7, 2, 41, 13, 11, 3, 31, 5, 2, 7, 2, 11, 3, 5, 2, 7, 11, 11, 3, 13, 5, 7, 5, 2, 13, 2, 5, 3, 7, 3, 7, 2, 29, 13, 7, 3, 19, 5, 2, 13, 17, 2]
private lemma chunk183 : ∀ m : ℕ, m % 2 = 1 → 18351 ≤ m → m < 18451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 18351 wits183 (by omega) rfl
private def wits184 : List ℕ := [3, 5, 2, 3, 2, 29, 3, 17, 2, 7, 13, 2, 3, 2, 5, 3, 5, 3, 37, 7, 5, 19, 7, 2, 7, 5, 17, 3, 7, 2, 163, 7, 11, 3, 2, 5, 19, 23, 3, 37, 11, 2, 31, 2, 2, 3, 5, 3, 3, 7]
private lemma chunk184 : ∀ m : ℕ, m % 2 = 1 → 18451 ≤ m → m < 18551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 18451 wits184 (by omega) rfl
private def wits185 : List ℕ := [23, 19, 2, 2, 7, 5, 3, 3, 43, 2, 73, 7, 17, 3, 5, 5, 37, 13, 17, 31, 11, 5, 7, 7, 2, 31, 2, 11, 3, 2, 3, 19, 31, 3, 31, 13, 5, 13, 5, 11, 43, 2, 23, 37, 7, 3, 7, 13, 53, 7]
private lemma chunk185 : ∀ m : ℕ, m % 2 = 1 → 18551 ≤ m → m < 18651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 18551 wits185 (by omega) rfl
private def wits186 : List ℕ := [43, 2, 19, 5, 17, 3, 37, 23, 37, 19, 11, 7, 11, 2, 61, 11, 29, 3, 2, 17, 13, 7, 2, 13, 31, 5, 3, 11, 2, 31, 5, 29, 3, 2, 5, 13, 17, 3, 7, 2, 5, 73, 2, 3, 19, 5, 3, 19, 2, 11]
private lemma chunk186 : ∀ m : ℕ, m % 2 = 1 → 18651 ≤ m → m < 18751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 18651 wits186 (by omega) rfl
private def wits187 : List ℕ := [31, 5, 3, 7, 2, 41, 79, 2, 3, 7, 5, 2, 7, 23, 11, 3, 5, 29, 7, 2, 53, 67, 13, 3, 7, 11, 2, 7, 11, 2, 3, 2, 17, 3, 2, 3, 13, 29, 3, 7, 11, 5, 13, 5, 59, 31, 5, 11, 13, 7]
private lemma chunk187 : ∀ m : ℕ, m % 2 = 1 → 18751 ≤ m → m < 18851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 18751 wits187 (by omega) rfl
private def wits188 : List ℕ := [41, 7, 2, 47, 7, 11, 3, 19, 17, 29, 19, 59, 2, 13, 5, 11, 3, 2, 83, 37, 11, 3, 7, 13, 5, 13, 23, 53, 13, 5, 29, 37, 2, 47, 31, 41, 3, 7, 2, 2, 43, 2, 2, 3, 5, 3, 3, 19, 11, 19]
private lemma chunk188 : ∀ m : ℕ, m % 2 = 1 → 18851 ≤ m → m < 18951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 18851 wits188 (by omega) rfl
private def wits189 : List ℕ := [5, 5, 7, 5, 5, 31, 2, 41, 7, 7, 3, 7, 2, 23, 31, 23, 3, 73, 5, 2, 19, 47, 2, 3, 5, 11, 3, 11, 11, 37, 19, 5, 7, 2, 5, 13, 13, 2, 37, 2, 83, 3, 7, 3, 37, 5, 23, 31, 2, 5]
private lemma chunk189 : ∀ m : ℕ, m % 2 = 1 → 18951 ≤ m → m < 19051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 18951 wits189 (by omega) rfl
private def wits190 : List ℕ := [13, 2, 3, 7, 41, 3, 13, 7, 2, 7, 5, 107, 3, 5, 89, 61, 13, 2, 7, 2, 5, 3, 2, 2, 19, 11, 2, 3, 7, 5, 3, 5, 17, 13, 5, 5, 67, 7, 5, 7, 19, 47, 7, 2, 11, 13, 7, 3, 31, 17]
private lemma chunk190 : ∀ m : ℕ, m % 2 = 1 → 19051 ≤ m → m < 19151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 19051 wits190 (by omega) rfl
private def wits191 : List ℕ := [29, 19, 2, 2, 31, 5, 3, 3, 11, 11, 73, 2, 11, 7, 2, 3, 13, 13, 3, 19, 13, 23, 7, 2, 2, 61, 5, 3, 3, 11, 29, 7, 17, 17, 7, 5, 2, 13, 2, 2, 3, 19, 2, 3, 7, 29, 3, 11, 2, 31]
private lemma chunk191 : ∀ m : ℕ, m % 2 = 1 → 19151 ≤ m → m < 19251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 19151 wits191 (by omega) rfl
private def wits192 : List ℕ := [5, 2, 3, 17, 5, 3, 7, 2, 7, 7, 5, 3, 2, 5, 31, 61, 2, 13, 7, 2, 3, 7, 11, 3, 5, 11, 43, 2, 5, 19, 13, 3, 7, 2, 11, 31, 7, 2, 31, 5, 59, 3, 2, 11, 67, 5, 3, 7, 11, 2]
private lemma chunk192 : ∀ m : ℕ, m % 2 = 1 → 19251 ≤ m → m < 19351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 19251 wits192 (by omega) rfl
private def wits193 : List ℕ := [79, 13, 11, 3, 5, 11, 13, 7, 17, 31, 13, 5, 7, 11, 41, 43, 19, 17, 31, 2, 23, 13, 2, 2, 61, 19, 2, 3, 2, 17, 3, 5, 3, 37, 2, 5, 13, 17, 3, 7, 5, 2, 7, 2, 2, 3, 2, 2, 3, 2]
private lemma chunk193 : ∀ m : ℕ, m % 2 = 1 → 19351 ≤ m → m < 19451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 19351 wits193 (by omega) rfl
private def wits194 : List ℕ := [3, 3, 17, 2, 7, 5, 2, 3, 5, 5, 3, 2, 11, 7, 2, 3, 7, 2, 2, 7, 11, 2, 3, 5, 2, 3, 5, 2, 3, 5, 5, 3, 11, 2, 7, 11, 2, 3, 7, 5, 3, 7, 11, 13, 7, 5, 19, 7, 2, 31]
private lemma chunk194 : ∀ m : ℕ, m % 2 = 1 → 19451 ≤ m → m < 19551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 19451 wits194 (by omega) rfl
private def wits195 : List ℕ := [11, 17, 3, 2, 2, 13, 7, 3, 3, 2, 5, 13, 2, 3, 19, 5, 3, 19, 2, 11, 79, 2, 3, 7, 2, 3, 43, 13, 3, 7, 5, 2, 7, 5, 2, 3, 5, 2, 3, 11, 11, 3, 13, 5, 7, 11, 5, 13, 11, 5]
private lemma chunk195 : ∀ m : ℕ, m % 2 = 1 → 19551 ≤ m → m < 19651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 19551 wits195 (by omega) rfl
private def wits196 : List ℕ := [31, 7, 23, 13, 7, 23, 13, 7, 17, 31, 11, 23, 13, 2, 17, 13, 19, 3, 13, 17, 11, 19, 17, 2, 37, 5, 2, 3, 13, 29, 3, 2, 2, 7, 17, 3, 3, 2, 5, 19, 31, 2, 19, 5, 5, 3, 2, 17, 43, 5]
private lemma chunk196 : ∀ m : ℕ, m % 2 = 1 → 19651 ≤ m → m < 19751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 19651 wits196 (by omega) rfl
private def wits197 : List ℕ := [3, 7, 2, 5, 37, 19, 3, 7, 2, 2, 43, 7, 2, 3, 2, 23, 3, 11, 3, 31, 5, 2, 7, 11, 5, 3, 5, 11, 7, 2, 41, 13, 7, 2, 7, 13, 17, 3, 11, 2, 13, 5, 2, 3, 11, 5, 3, 17, 11, 7]
private lemma chunk197 : ∀ m : ℕ, m % 2 = 1 → 19751 ≤ m → m < 19851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 19751 wits197 (by omega) rfl
private def wits198 : List ℕ := [11, 5, 13, 2, 2, 19, 13, 3, 3, 2, 23, 37, 7, 2, 19, 5, 2, 3, 17, 11, 3, 5, 17, 7, 7, 5, 19, 2, 2, 7, 19, 3, 3, 7, 29, 43, 7, 41, 43, 2, 5, 79, 2, 3, 67, 11, 2, 7, 7, 11]
private lemma chunk198 : ∀ m : ℕ, m % 2 = 1 → 19851 ≤ m → m < 19951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 19851 wits198 (by omega) rfl
private def wits199 : List ℕ := [3, 2, 11, 13, 5, 3, 67, 2, 5, 7, 13, 3, 7, 2, 2, 103, 7, 3, 3, 2, 29, 7, 2, 3, 31, 5, 3, 7, 2, 2, 31, 2, 3, 3, 5, 3, 13, 11, 2, 7, 5, 5, 3, 2, 2, 13, 19, 2, 3, 7]
private lemma chunk199 : ∀ m : ℕ, m % 2 = 1 → 19951 ≤ m → m < 20051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 19951 wits199 (by omega) rfl
private def wits200 : List ℕ := [5, 3, 17, 47, 37, 5, 2, 13, 2, 5, 3, 17, 3, 7, 2, 11, 13, 7, 2, 19, 5, 29, 3, 13, 11, 13, 5, 2, 7, 11, 5, 3, 13, 2, 7, 23, 2, 3, 7, 2, 3, 2, 11, 3, 2, 3, 19, 2, 3, 19]
private lemma chunk200 : ∀ m : ℕ, m % 2 = 1 → 20051 ≤ m → m < 20151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 20051 wits200 (by omega) rfl
private def wits201 : List ℕ := [11, 3, 13, 5, 2, 31, 2, 2, 3, 5, 3, 3, 13, 2, 7, 19, 5, 3, 5, 2, 79, 2, 11, 3, 2, 3, 7, 7, 3, 31, 11, 5, 19, 2, 41, 13, 5, 3, 13, 7, 11, 7, 2, 11, 7, 5, 3, 31, 2, 2]
private lemma chunk201 : ∀ m : ℕ, m % 2 = 1 → 20151 ≤ m → m < 20251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 20151 wits201 (by omega) rfl
private def wits202 : List ℕ := [13, 13, 3, 3, 5, 11, 43, 2, 47, 19, 5, 3, 7, 2, 17, 13, 17, 2, 7, 5, 23, 3, 19, 17, 19, 5, 2, 7, 11, 5, 3, 2, 53, 7, 11, 3, 13, 7, 5, 19, 23, 23, 13, 5, 2, 43, 2, 23, 3, 2]
private lemma chunk202 : ∀ m : ℕ, m % 2 = 1 → 20251 ≤ m → m < 20351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 20251 wits202 (by omega) rfl
private def wits203 : List ℕ := [3, 7, 17, 2, 37, 23, 2, 3, 5, 2, 3, 2, 2, 3, 7, 3, 3, 2, 5, 7, 13, 3, 31, 5, 5, 13, 7, 2, 43, 2, 11, 3, 2, 3, 37, 11, 2, 7, 2, 5, 3, 5, 3, 13, 5, 11, 37, 7, 2, 7]
private lemma chunk203 : ∀ m : ℕ, m % 2 = 1 → 20351 ≤ m → m < 20451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 20351 wits203 (by omega) rfl
private def wits204 : List ℕ := [5, 23, 3, 2, 2, 13, 7, 3, 3, 17, 5, 13, 19, 11, 19, 5, 5, 19, 7, 17, 43, 2, 2, 7, 2, 3, 3, 17, 3, 19, 13, 53, 13, 5, 5, 19, 2, 2, 37, 11, 3, 3, 7, 2, 7, 19, 17, 3, 5, 2]
private lemma chunk204 : ∀ m : ℕ, m % 2 = 1 → 20451 ≤ m → m < 20551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 20451 wits204 (by omega) rfl
private def wits205 : List ℕ := [19, 23, 29, 3, 2, 5, 7, 2, 2, 79, 11, 3, 3, 7, 2, 13, 5, 29, 3, 5, 5, 19, 11, 11, 7, 29, 5, 7, 7, 2, 13, 13, 2, 3, 7, 11, 3, 13, 2, 19, 11, 5, 3, 11, 5, 31, 2, 17, 13, 7]
private lemma chunk205 : ∀ m : ℕ, m % 2 = 1 → 20551 ≤ m → m < 20651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 20551 wits205 (by omega) rfl
private def wits206 : List ℕ := [3, 13, 2, 2, 19, 19, 3, 3, 5, 17, 43, 19, 29, 43, 2, 5, 7, 17, 3, 31, 23, 23, 7, 2, 11, 19, 5, 3, 37, 2, 29, 43, 11, 3, 7, 5, 2, 31, 11, 11, 3, 2, 2, 7, 29, 3, 3, 13, 2, 7]
private lemma chunk206 : ∀ m : ℕ, m % 2 = 1 → 20651 ≤ m → m < 20751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 20651 wits206 (by omega) rfl
private def wits207 : List ℕ := [11, 29, 3, 5, 2, 73, 2, 2, 3, 2, 3, 3, 2, 3, 19, 11, 3, 13, 2, 2, 19, 5, 3, 3, 5, 71, 7, 2, 11, 7, 5, 3, 7, 17, 11, 13, 2, 2, 7, 5, 3, 3, 11, 11, 37, 11, 17, 7, 5, 5]
private lemma chunk207 : ∀ m : ℕ, m % 2 = 1 → 20751 ≤ m → m < 20851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 20751 wits207 (by omega) rfl
private def wits208 : List ℕ := [13, 13, 17, 13, 11, 11, 7, 2, 17, 19, 19, 2, 13, 11, 17, 3, 17, 17, 31, 2, 23, 13, 2, 3, 19, 19, 2, 7, 17, 17, 3, 2, 2, 73, 2, 3, 3, 17, 3, 7, 23, 23, 7, 2, 5, 19, 5, 2, 67, 29]
private lemma chunk208 : ∀ m : ℕ, m % 2 = 1 → 20851 ≤ m → m < 20951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 20851 wits208 (by omega) rfl
private def wits209 : List ℕ := [29, 3, 2, 23, 7, 5, 2, 31, 11, 5, 3, 23, 2, 7, 2, 29, 3, 7, 3, 37, 11, 17, 7, 2, 2, 13, 5, 3, 3, 11, 71, 37, 7, 2, 7, 5, 5, 3, 2, 2, 19, 2, 2, 3, 2, 3, 3, 37, 2, 19]
private lemma chunk209 : ∀ m : ℕ, m % 2 = 1 → 20951 ≤ m → m < 21051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 20951 wits209 (by omega) rfl
private def wits210 : List ℕ := [5, 5, 3, 5, 5, 43, 5, 17, 7, 7, 5, 7, 2, 2, 7, 19, 2, 3, 7, 11, 3, 43, 17, 31, 5, 5, 37, 2, 5, 79, 11, 3, 7, 2, 11, 13, 2, 3, 13, 5, 3, 19, 13, 2, 79, 5, 23, 3, 5, 11]
private lemma chunk210 : ∀ m : ℕ, m % 2 = 1 → 21051 ≤ m → m < 21151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 21051 wits210 (by omega) rfl
private def wits211 : List ℕ := [31, 17, 2, 7, 2, 5, 3, 2, 3, 19, 13, 2, 19, 7, 2, 3, 5, 2, 3, 5, 29, 3, 2, 5, 7, 23, 2, 7, 2, 2, 3, 7, 3, 3, 5, 59, 43, 7, 2, 31, 5, 5, 3, 2, 101, 19, 2, 3, 7, 7]
private lemma chunk211 : ∀ m : ℕ, m % 2 = 1 → 21151 ≤ m → m < 21251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 21151 wits211 (by omega) rfl
private def wits212 : List ℕ := [3, 13, 29, 11, 19, 5, 2, 31, 5, 137, 3, 13, 11, 7, 11, 11, 7, 2, 5, 67, 13, 2, 13, 13, 2, 3, 7, 17, 3, 5, 41, 37, 11, 5, 37, 19, 5, 7, 17, 2, 13, 2, 2, 3, 2, 3, 3, 19, 3, 31]
private lemma chunk212 : ∀ m : ℕ, m % 2 = 1 → 21251 ≤ m → m < 21351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 21251 wits212 (by omega) rfl
private def wits213 : List ℕ := [13, 5, 31, 2, 5, 43, 2, 3, 43, 7, 3, 7, 7, 23, 7, 5, 17, 37, 5, 29, 31, 2, 2, 7, 2, 3, 3, 11, 2, 61, 11, 2, 3, 2, 5, 3, 2, 3, 13, 11, 3, 7, 2, 5, 7, 5, 3, 13, 5, 2]
private lemma chunk213 : ∀ m : ℕ, m % 2 = 1 → 21351 ≤ m → m < 21451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 21351 wits213 (by omega) rfl
private def wits214 : List ℕ := [13, 7, 17, 3, 5, 23, 7, 11, 11, 19, 11, 5, 7, 17, 11, 13, 2, 11, 13, 7, 3, 19, 11, 2, 19, 13, 2, 3, 2, 2, 3, 17, 2, 3, 2, 5, 3, 23, 3, 19, 5, 2, 19, 2, 2, 3, 5, 2, 3, 7]
private lemma chunk214 : ∀ m : ℕ, m % 2 = 1 → 21451 ≤ m → m < 21551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 21451 wits214 (by omega) rfl
private def wits215 : List ℕ := [29, 3, 7, 5, 7, 5, 5, 31, 23, 5, 13, 2, 2, 7, 2, 3, 3, 2, 3, 31, 11, 2, 13, 5, 5, 3, 2, 2, 13, 5, 3, 3, 2, 2, 7, 13, 3, 3, 2, 2, 31, 2, 3, 3, 5, 3, 7, 7, 11, 31]
private lemma chunk215 : ∀ m : ℕ, m % 2 = 1 → 21551 ≤ m → m < 21651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 21551 wits215 (by omega) rfl
private def wits216 : List ℕ := [5, 5, 7, 5, 17, 13, 2, 2, 7, 7, 3, 3, 11, 2, 37, 13, 23, 3, 5, 2, 13, 13, 17, 3, 2, 5, 7, 7, 3, 19, 19, 5, 13, 2, 29, 13, 5, 3, 43, 2, 29, 73, 11, 3, 7, 5, 2, 43, 17, 11]
private lemma chunk216 : ∀ m : ℕ, m % 2 = 1 → 21651 ≤ m → m < 21751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 21651 wits216 (by omega) rfl
private def wits217 : List ℕ := [3, 2, 2, 7, 47, 3, 3, 13, 2, 7, 11, 2, 3, 5, 5, 3, 2, 17, 13, 2, 3, 7, 7, 3, 19, 11, 2, 13, 5, 17, 3, 5, 2, 13, 2, 29, 3, 11, 3, 7, 13, 2, 19, 2, 5, 3, 5, 3, 31, 17]
private lemma chunk217 : ∀ m : ℕ, m % 2 = 1 → 21751 ≤ m → m < 21851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 21751 wits217 (by omega) rfl
private def wits218 : List ℕ := [41, 19, 2, 2, 7, 5, 3, 3, 2, 47, 13, 7, 2, 7, 2, 5, 3, 23, 2, 19, 5, 17, 3, 2, 5, 43, 5, 3, 7, 2, 5, 37, 7, 3, 7, 5, 17, 13, 2, 11, 31, 5, 3, 7, 11, 23, 13, 2, 11, 7]
private lemma chunk218 : ∀ m : ℕ, m % 2 = 1 → 21851 ≤ m → m < 21951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 21851 wits218 (by omega) rfl
private def wits219 : List ℕ := [5, 2, 13, 17, 2, 3, 13, 47, 3, 5, 23, 19, 13, 2, 37, 11, 5, 3, 17, 29, 19, 2, 17, 13, 7, 3, 19, 23, 2, 37, 19, 2, 3, 5, 2, 3, 19, 11, 3, 2, 5, 7, 23, 3, 67, 13, 2, 19, 2, 11]
private lemma chunk219 : ∀ m : ℕ, m % 2 = 1 → 21951 ≤ m → m < 22051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 21951 wits219 (by omega) rfl
private def wits220 : List ℕ := [3, 2, 2, 43, 7, 3, 3, 11, 2, 7, 5, 17, 3, 5, 2, 13, 2, 11, 3, 2, 3, 7, 2, 3, 31, 11, 3, 61, 2, 2, 31, 5, 3, 3, 5, 23, 7, 2, 2, 7, 5, 3, 3, 37, 2, 13, 13, 2, 3, 2]
private lemma chunk220 : ∀ m : ℕ, m % 2 = 1 → 22051 ≤ m → m < 22151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 22051 wits220 (by omega) rfl
private def wits221 : List ℕ := [5, 3, 11, 3, 31, 11, 2, 7, 7, 2, 3, 2, 2, 3, 7, 3, 3, 7, 2, 7, 19, 5, 3, 5, 5, 61, 7, 2, 37, 2, 5, 3, 7, 3, 19, 11, 23, 19, 7, 5, 19, 5, 11, 13, 31, 11, 19, 2, 11, 7]
private lemma chunk221 : ∀ m : ℕ, m % 2 = 1 → 22151 ≤ m → m < 22251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 22151 wits221 (by omega) rfl
private def wits222 : List ℕ := [13, 3, 43, 13, 11, 13, 2, 17, 73, 5, 3, 37, 2, 11, 31, 11, 3, 7, 2, 2, 61, 2, 2, 3, 2, 3, 3, 19, 2, 19, 5, 5, 3, 5, 2, 31, 2, 17, 3, 7, 3, 7, 7, 23, 7, 19, 5, 19, 5, 107]
private lemma chunk222 : ∀ m : ℕ, m % 2 = 1 → 22251 ≤ m → m < 22351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 22251 wits222 (by omega) rfl
private def wits223 : List ℕ := [13, 47, 23, 31, 2, 11, 7, 2, 3, 37, 11, 3, 13, 13, 11, 13, 2, 2, 13, 5, 3, 3, 11, 2, 7, 31, 29, 3, 2, 5, 13, 2, 3, 43, 17, 3, 7, 2, 17, 19, 5, 3, 19, 5, 17, 31, 17, 107, 7, 2]
private lemma chunk223 : ∀ m : ℕ, m % 2 = 1 → 22351 ≤ m → m < 22451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 22351 wits223 (by omega) rfl
private def wits224 : List ℕ := [41, 7, 11, 2, 19, 23, 2, 3, 23, 2, 3, 5, 23, 3, 11, 5, 79, 2, 5, 7, 23, 3, 13, 2, 2, 13, 7, 3, 3, 5, 29, 13, 29, 2, 19, 5, 5, 3, 2, 11, 31, 17, 3, 7, 7, 5, 19, 13, 2, 19]
private lemma chunk224 : ∀ m : ℕ, m % 2 = 1 → 22451 ≤ m → m < 22551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 22451 wits224 (by omega) rfl
private def wits225 : List ℕ := [5, 23, 3, 2, 2, 19, 59, 2, 3, 11, 5, 3, 23, 17, 37, 5, 2, 13, 2, 2, 3, 19, 3, 3, 7, 29, 37, 7, 5, 67, 5, 5, 13, 17, 11, 19, 7, 23, 7, 2, 11, 19, 2, 2, 31, 29, 3, 3, 13, 47]
private lemma chunk225 : ∀ m : ℕ, m % 2 = 1 → 22551 ≤ m → m < 22651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 22551 wits225 (by omega) rfl
private def wits226 : List ℕ := [43, 2, 2, 31, 2, 3, 3, 23, 2, 7, 13, 29, 3, 5, 5, 31, 5, 2, 37, 31, 5, 3, 2, 41, 7, 11, 3, 37, 2, 5, 43, 2, 2, 13, 5, 3, 3, 2, 11, 31, 5, 2, 7, 2, 5, 3, 2, 3, 7, 5]
private lemma chunk226 : ∀ m : ℕ, m % 2 = 1 → 22651 ≤ m → m < 22751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 22651 wits226 (by omega) rfl
private def wits227 : List ℕ := [3, 7, 2, 2, 31, 5, 3, 3, 2, 41, 19, 7, 3, 7, 5, 5, 7, 2, 11, 19, 5, 2, 7, 7, 2, 3, 2, 11, 3, 5, 3, 13, 11, 5, 31, 13, 2, 7, 2, 11, 3, 2, 3, 37, 7, 3, 7, 13, 5, 19]
private lemma chunk227 : ∀ m : ℕ, m % 2 = 1 → 22751 ≤ m → m < 22851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 22751 wits227 (by omega) rfl
private def wits228 : List ℕ := [5, 17, 13, 5, 41, 19, 7, 11, 7, 2, 11, 7, 2, 2, 19, 13, 3, 3, 2, 131, 13, 2, 3, 61, 5, 3, 19, 11, 47, 7, 5, 17, 7, 2, 17, 13, 2, 3, 7, 19, 3, 7, 19, 2, 19, 5, 17, 3, 5, 11]
private lemma chunk228 : ∀ m : ℕ, m % 2 = 1 → 22851 ≤ m → m < 22951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 22851 wits228 (by omega) rfl
private def wits229 : List ℕ := [73, 2, 53, 7, 2, 3, 7, 11, 3, 19, 23, 29, 13, 2, 2, 13, 5, 3, 3, 2, 23, 7, 11, 3, 7, 5, 5, 13, 17, 2, 13, 5, 29, 3, 2, 59, 19, 11, 2, 7, 11, 2, 3, 2, 29, 3, 2, 2, 13, 7]
private lemma chunk229 : ∀ m : ℕ, m % 2 = 1 → 22951 ≤ m → m < 23051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 22951 wits229 (by omega) rfl
private def wits230 : List ℕ := [3, 3, 2, 2, 7, 5, 3, 3, 5, 2, 43, 2, 2, 3, 2, 3, 3, 7, 2, 19, 11, 5, 3, 2, 5, 31, 2, 3, 13, 7, 3, 7, 2, 11, 7, 5, 3, 13, 5, 11, 13, 2, 41, 7, 5, 3, 7, 11, 2, 31]
private lemma chunk230 : ∀ m : ℕ, m % 2 = 1 → 23051 ≤ m → m < 23151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 23051 wits230 (by omega) rfl
private def wits231 : List ℕ := [11, 17, 3, 5, 2, 13, 13, 17, 3, 11, 5, 7, 2, 17, 19, 19, 2, 13, 7, 2, 3, 17, 17, 3, 5, 23, 13, 2, 5, 19, 19, 2, 7, 2, 2, 3, 7, 2, 3, 5, 11, 3, 13, 5, 19, 5, 2, 7, 11, 5]
private lemma chunk231 : ∀ m : ℕ, m % 2 = 1 → 23151 ≤ m → m < 23251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 23151 wits231 (by omega) rfl
private def wits232 : List ℕ := [3, 7, 11, 7, 7, 11, 13, 7, 2, 19, 13, 29, 3, 11, 17, 43, 7, 2, 31, 11, 5, 3, 2, 11, 37, 13, 3, 13, 2, 2, 19, 2, 3, 3, 5, 3, 37, 7, 2, 31, 5, 5, 3, 2, 11, 19, 2, 3, 7, 2]
private lemma chunk232 : ∀ m : ℕ, m % 2 = 1 → 23251 ≤ m → m < 23351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 23251 wits232 (by omega) rfl
private def wits233 : List ℕ := [3, 7, 2, 3, 37, 5, 3, 31, 5, 41, 43, 2, 29, 7, 5, 3, 7, 2, 2, 7, 29, 3, 3, 5, 11, 13, 19, 17, 31, 5, 5, 7, 2, 47, 79, 11, 3, 7, 7, 17, 13, 2, 23, 13, 5, 3, 13, 11, 2, 19]
private lemma chunk233 : ∀ m : ℕ, m % 2 = 1 → 23351 ≤ m → m < 23451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 23351 wits233 (by omega) rfl
private def wits234 : List ℕ := [31, 23, 3, 5, 11, 13, 2, 53, 97, 17, 3, 7, 2, 23, 19, 23, 3, 19, 5, 2, 19, 17, 23, 3, 5, 29, 7, 11, 17, 19, 23, 2, 7, 23, 11, 3, 19, 2, 31, 7, 41, 3, 11, 5, 31, 23, 29, 31, 2, 5]
private lemma chunk234 : ∀ m : ℕ, m % 2 = 1 → 23451 ≤ m → m < 23551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 23451 wits234 (by omega) rfl
private def wits235 : List ℕ := [13, 2, 2, 67, 29, 3, 3, 2, 17, 19, 5, 2, 31, 2, 2, 3, 2, 3, 3, 5, 3, 7, 7, 2, 19, 5, 5, 3, 5, 2, 19, 7, 2, 3, 2, 5, 3, 2, 3, 37, 23, 3, 13, 7, 2, 13, 2, 2, 3, 2]
private lemma chunk235 : ∀ m : ℕ, m % 2 = 1 → 23551 ≤ m → m < 23651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 23551 wits235 (by omega) rfl
private def wits236 : List ℕ := [3, 3, 7, 3, 7, 13, 5, 7, 5, 5, 13, 5, 17, 43, 2, 11, 7, 2, 2, 7, 11, 2, 3, 11, 17, 3, 2, 2, 13, 5, 3, 3, 11, 5, 7, 11, 23, 7, 5, 5, 13, 7, 2, 13, 17, 23, 3, 7, 23, 79]
private lemma chunk236 : ∀ m : ℕ, m % 2 = 1 → 23651 ≤ m → m < 23751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 23651 wits236 (by omega) rfl
private def wits237 : List ℕ := [11, 89, 19, 2, 2, 19, 2, 3, 3, 2, 3, 13, 7, 2, 19, 5, 2, 3, 5, 2, 3, 5, 29, 3, 7, 5, 7, 2, 5, 7, 23, 3, 19, 2, 71, 19, 7, 3, 37, 2, 11, 37, 2, 3, 19, 5, 2, 7, 2, 2]
private lemma chunk237 : ∀ m : ℕ, m % 2 = 1 → 23751 ≤ m → m < 23851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 23751 wits237 (by omega) rfl
private def wits238 : List ℕ := [3, 5, 3, 3, 5, 11, 37, 13, 5, 7, 5, 2, 7, 11, 17, 3, 7, 2, 7, 2, 41, 3, 2, 3, 19, 11, 2, 13, 11, 2, 3, 5, 2, 3, 5, 11, 3, 2, 2, 7, 13, 2, 3, 13, 5, 3, 7, 2, 43, 5]
private lemma chunk238 : ∀ m : ℕ, m % 2 = 1 → 23851 ≤ m → m < 23951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 23851 wits238 (by omega) rfl
private def wits239 : List ℕ := [5, 3, 7, 5, 37, 11, 17, 7, 7, 5, 19, 2, 11, 13, 19, 3, 13, 7, 2, 31, 13, 2, 3, 2, 11, 3, 13, 3, 43, 2, 5, 7, 13, 2, 61, 5, 2, 3, 7, 17, 3, 5, 2, 7, 2, 5, 3, 2, 3, 7]
private lemma chunk239 : ∀ m : ℕ, m % 2 = 1 → 23951 ≤ m → m < 24051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 23951 wits239 (by omega) rfl
private def wits240 : List ℕ := [19, 3, 61, 7, 2, 13, 5, 2, 3, 5, 23, 3, 7, 2, 7, 11, 5, 3, 2, 5, 43, 2, 3, 13, 2, 3, 67, 7, 2, 19, 5, 2, 3, 5, 2, 3, 2, 2, 3, 2, 3, 3, 31, 2, 7, 23, 5, 3, 5, 2]
private lemma chunk240 : ∀ m : ℕ, m % 2 = 1 → 24051 ≤ m → m < 24151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 24051 wits240 (by omega) rfl
private def wits241 : List ℕ := [61, 2, 17, 3, 7, 3, 7, 7, 2, 7, 11, 5, 3, 5, 11, 13, 37, 2, 13, 7, 5, 3, 2, 2, 67, 11, 3, 3, 7, 5, 13, 2, 41, 13, 2, 3, 19, 7, 3, 19, 43, 17, 7, 5, 2, 13, 5, 2, 3, 17]
private lemma chunk241 : ∀ m : ℕ, m % 2 = 1 → 24151 ≤ m → m < 24251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 24151 wits241 (by omega) rfl
private def wits242 : List ℕ := [29, 3, 2, 11, 7, 19, 2, 19, 2, 5, 3, 13, 3, 31, 5, 23, 13, 7, 5, 19, 5, 23, 7, 2, 41, 13, 7, 3, 7, 29, 11, 97, 17, 11, 31, 5, 29, 31, 11, 29, 19, 2, 11, 7, 11, 3, 13, 2, 41, 19]
private lemma chunk242 : ∀ m : ℕ, m % 2 = 1 → 24251 ≤ m → m < 24351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 24251 wits242 (by omega) rfl
private def wits243 : List ℕ := [13, 2, 13, 5, 17, 3, 23, 17, 37, 5, 41, 7, 2, 5, 37, 19, 3, 7, 2, 2, 19, 7, 2, 3, 5, 29, 3, 11, 2, 37, 5, 5, 3, 11, 5, 13, 2, 11, 7, 2, 3, 13, 2, 2, 97, 13, 3, 3, 5, 41]
private lemma chunk243 : ∀ m : ℕ, m % 2 = 1 → 24351 ≤ m → m < 24451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 24351 wits243 (by omega) rfl
private def wits244 : List ℕ := [31, 5, 2, 43, 2, 5, 3, 17, 3, 7, 29, 17, 7, 7, 5, 19, 5, 2, 31, 2, 59, 3, 7, 2, 7, 11, 113, 3, 11, 5, 13, 5, 2, 13, 37, 5, 3, 2, 11, 7, 11, 2, 37, 7, 5, 3, 2, 47, 13, 2]
private lemma chunk244 : ∀ m : ℕ, m % 2 = 1 → 24451 ≤ m → m < 24551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 24451 wits244 (by omega) rfl
private def wits245 : List ℕ := [3, 127, 7, 3, 19, 11, 2, 7, 2, 11, 3, 5, 3, 13, 17, 59, 7, 13, 2, 7, 5, 53, 3, 11, 47, 61, 7, 11, 7, 2, 5, 13, 11, 3, 31, 11, 23, 19, 2, 71, 13, 5, 3, 13, 2, 59, 67, 17, 2, 7]
private lemma chunk245 : ∀ m : ℕ, m % 2 = 1 → 24551 ≤ m → m < 24651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 24551 wits245 (by omega) rfl
private def wits246 : List ℕ := [5, 17, 3, 23, 11, 19, 5, 23, 7, 17, 5, 43, 2, 71, 7, 11, 3, 19, 2, 71, 31, 2, 3, 13, 2, 3, 19, 29, 2, 37, 5, 2, 3, 5, 11, 3, 5, 2, 7, 17, 5, 3, 13, 5, 7, 29, 107, 19, 7, 2]
private lemma chunk246 : ∀ m : ℕ, m % 2 = 1 → 24651 ≤ m → m < 24751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 24651 wits246 (by omega) rfl
private def wits247 : List ℕ := [43, 7, 23, 3, 11, 53, 13, 2, 17, 37, 11, 3, 13, 23, 2, 13, 2, 11, 3, 5, 3, 157, 13, 2, 31, 13, 5, 3, 5, 2, 19, 13, 2, 3, 7, 5, 3, 2, 17, 19, 53, 3, 19, 2, 5, 31, 19, 3, 37, 5]
private lemma chunk247 : ∀ m : ℕ, m % 2 = 1 → 24751 ≤ m → m < 24851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 24751 wits247 (by omega) rfl
private def wits248 : List ℕ := [11, 13, 7, 2, 31, 5, 2, 3, 2, 11, 3, 67, 2, 7, 31, 5, 3, 13, 5, 37, 5, 2, 43, 7, 5, 3, 7, 2, 7, 11, 59, 3, 7, 5, 19, 41, 2, 13, 37, 5, 3, 2, 2, 43, 2, 3, 3, 7, 3, 67]
private lemma chunk248 : ∀ m : ℕ, m % 2 = 1 → 24851 ≤ m → m < 24951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 24851 wits248 (by omega) rfl
private def wits249 : List ℕ := [13, 59, 13, 5, 2, 19, 5, 11, 3, 2, 53, 7, 7, 3, 7, 13, 2, 109, 2, 59, 3, 2, 2, 31, 7, 3, 3, 2, 5, 7, 5, 3, 31, 5, 5, 13, 7, 17, 7, 2, 11, 7, 7, 3, 61, 11, 17, 7, 2, 2]
private lemma chunk249 : ∀ m : ℕ, m % 2 = 1 → 24951 ≤ m → m < 25051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 24951 wits249 (by omega) rfl
private def wits250 : List ℕ := [79, 2, 3, 3, 11, 3, 37, 11, 11, 7, 5, 2, 13, 5, 17, 3, 13, 47, 7, 2, 23, 7, 19, 3, 31, 11, 2, 19, 17, 29, 3, 2, 17, 13, 11, 3, 19, 11, 2, 7, 19, 2, 3, 2, 29, 3, 2, 3, 37, 17]
private lemma chunk250 : ∀ m : ℕ, m % 2 = 1 → 25051 ≤ m → m < 25151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 25051 wits250 (by omega) rfl
private def wits251 : List ℕ := [3, 7, 23, 5, 61, 5, 2, 19, 5, 2, 3, 7, 11, 3, 2, 59, 7, 2, 2, 19, 13, 3, 3, 23, 2, 13, 5, 2, 3, 5, 5, 3, 11, 23, 7, 13, 5, 7, 7, 5, 13, 17, 2, 31, 7, 11, 3, 2, 17, 19]
private lemma chunk251 : ∀ m : ℕ, m % 2 = 1 → 25151 ≤ m → m < 25251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 25151 wits251 (by omega) rfl
private def wits252 : List ℕ := [11, 2, 61, 11, 2, 3, 2, 29, 3, 2, 3, 13, 7, 2, 19, 23, 5, 3, 5, 17, 79, 5, 23, 43, 7, 5, 7, 17, 11, 7, 23, 53, 19, 2, 2, 19, 2, 2, 3, 29, 3, 3, 11, 2, 61, 5, 5, 3, 5, 5]
private lemma chunk252 : ∀ m : ℕ, m % 2 = 1 → 25251 ≤ m → m < 25351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 25251 wits252 (by omega) rfl
private def wits253 : List ℕ := [13, 23, 2, 7, 2, 5, 3, 2, 3, 31, 19, 2, 31, 7, 5, 3, 2, 29, 67, 2, 3, 37, 7, 3, 7, 29, 23, 7, 2, 11, 13, 5, 3, 31, 31, 23, 7, 2, 2, 7, 5, 3, 3, 11, 2, 43, 13, 11, 3, 5]
private lemma chunk253 : ∀ m : ℕ, m % 2 = 1 → 25351 ≤ m → m < 25451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 25351 wits253 (by omega) rfl
private def wits254 : List ℕ := [5, 13, 2, 17, 19, 11, 2, 7, 7, 2, 3, 2, 17, 3, 2, 3, 79, 2, 2, 67, 19, 3, 3, 5, 11, 19, 5, 23, 43, 5, 5, 7, 13, 41, 7, 53, 23, 7, 7, 47, 109, 23, 11, 73, 2, 11, 13, 11, 3, 31]
private lemma chunk254 : ∀ m : ℕ, m % 2 = 1 → 25451 ≤ m → m < 25551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 25451 wits254 (by omega) rfl
private def wits255 : List ℕ := [11, 2, 31, 2, 11, 3, 5, 3, 13, 31, 29, 13, 13, 2, 7, 5, 17, 3, 31, 17, 19, 2, 2, 7, 2, 3, 3, 2, 3, 19, 11, 3, 19, 2, 2, 19, 5, 2, 3, 5, 23, 3, 7, 2, 7, 5, 5, 3, 23, 2]
private lemma chunk255 : ∀ m : ℕ, m % 2 = 1 → 25551 ≤ m → m < 25651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 25551 wits255 (by omega) rfl
private def wits256 : List ℕ := [43, 23, 2, 3, 2, 5, 3, 7, 3, 37, 11, 2, 19, 7, 5, 3, 2, 29, 13, 2, 3, 13, 2, 3, 7, 29, 3, 13, 5, 2, 31, 5, 17, 3, 2, 11, 7, 13, 3, 7, 11, 2, 7, 13, 17, 3, 5, 11, 13, 2]
private lemma chunk256 : ∀ m : ℕ, m % 2 = 1 → 25651 ≤ m → m < 25751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 25651 wits256 (by omega) rfl
private def wits257 : List ℕ := [41, 19, 11, 2, 7, 11, 2, 3, 11, 17, 3, 5, 2, 13, 2, 5, 3, 19, 2, 7, 11, 17, 3, 7, 5, 43, 5, 11, 13, 2, 5, 43, 2, 2, 7, 11, 3, 3, 7, 11, 19, 5, 2, 13, 5, 5, 3, 13, 11, 7]
private lemma chunk257 : ∀ m : ℕ, m % 2 = 1 → 25751 ≤ m → m < 25851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 25751 wits257 (by omega) rfl
private def wits258 : List ℕ := [11, 17, 7, 2, 5, 61, 2, 2, 13, 17, 3, 3, 7, 17, 37, 5, 2, 19, 5, 2, 3, 19, 17, 3, 17, 23, 7, 2, 5, 67, 19, 3, 19, 23, 2, 31, 7, 23, 3, 2, 23, 43, 2, 3, 37, 31, 3, 7, 2, 2]
private lemma chunk258 : ∀ m : ℕ, m % 2 = 1 → 25851 ≤ m → m < 25951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 25851 wits258 (by omega) rfl
private def wits259 : List ℕ := [13, 5, 2, 3, 2, 11, 3, 29, 2, 7, 5, 5, 3, 11, 5, 31, 5, 2, 7, 7, 5, 3, 7, 2, 7, 11, 17, 3, 7, 5, 31, 2, 2, 13, 2, 3, 3, 7, 3, 37, 11, 2, 13, 2, 5, 3, 5, 2, 13, 17]
private lemma chunk259 : ∀ m : ℕ, m % 2 = 1 → 25951 ≤ m → m < 26051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 25951 wits259 (by omega) rfl
private def wits260 : List ℕ := [23, 3, 7, 2, 7, 5, 53, 3, 17, 2, 19, 7, 17, 3, 17, 5, 19, 7, 11, 31, 11, 5, 19, 7, 2, 13, 13, 11, 3, 7, 59, 67, 2, 11, 67, 13, 2, 13, 2, 2, 3, 13, 2, 3, 5, 11, 3, 13, 5, 19]
private lemma chunk260 : ∀ m : ℕ, m % 2 = 1 → 26051 ≤ m → m < 26151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 26051 wits260 (by omega) rfl
private def wits261 : List ℕ := [5, 5, 7, 2, 5, 31, 7, 3, 7, 2, 11, 19, 7, 2, 31, 5, 23, 3, 2, 17, 31, 2, 3, 7, 2, 3, 13, 2, 3, 7, 5, 3, 13, 5, 2, 61, 5, 2, 3, 5, 29, 3, 17, 23, 7, 11, 2, 7, 17, 5]
private lemma chunk261 : ∀ m : ℕ, m % 2 = 1 → 26151 ≤ m → m < 26251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 26151 wits261 (by omega) rfl
private def wits262 : List ℕ := [3, 2, 17, 13, 7, 3, 19, 2, 2, 31, 11, 3, 3, 2, 2, 13, 2, 3, 3, 5, 3, 7, 23, 11, 37, 5, 5, 7, 5, 2, 79, 2, 11, 3, 7, 3, 7, 2, 41, 19, 13, 2, 19, 2, 11, 3, 29, 3, 31, 5]
private lemma chunk262 : ∀ m : ℕ, m % 2 = 1 → 26251 ≤ m → m < 26351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 26251 wits262 (by omega) rfl
private def wits263 : List ℕ := [11, 7, 2, 5, 31, 5, 2, 7, 13, 41, 3, 2, 47, 7, 5, 3, 67, 11, 2, 19, 59, 23, 3, 5, 17, 13, 2, 11, 37, 2, 3, 7, 2, 3, 19, 13, 2, 13, 5, 17, 3, 2, 11, 31, 2, 3, 7, 11, 2, 7]
private lemma chunk263 : ∀ m : ℕ, m % 2 = 1 → 26351 ≤ m → m < 26451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 26351 wits263 (by omega) rfl
private def wits264 : List ℕ := [13, 2, 3, 5, 11, 3, 5, 2, 37, 19, 5, 3, 2, 5, 7, 11, 3, 31, 7, 5, 13, 7, 2, 13, 5, 23, 3, 2, 17, 19, 11, 2, 7, 2, 5, 3, 17, 3, 13, 2, 23, 37, 7, 3, 19, 5, 17, 7, 11, 29]
private lemma chunk264 : ∀ m : ℕ, m % 2 = 1 → 26451 ≤ m → m < 26551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 26451 wits264 (by omega) rfl
private def wits265 : List ℕ := [19, 5, 2, 7, 17, 89, 3, 31, 11, 7, 23, 2, 19, 2, 5, 3, 13, 3, 31, 2, 23, 13, 7, 3, 61, 5, 29, 13, 2, 71, 19, 2, 3, 7, 29, 3, 97, 17, 11, 7, 5, 17, 31, 5, 29, 19, 2, 11, 7, 2]
private lemma chunk265 : ∀ m : ℕ, m % 2 = 1 → 26551 ≤ m → m < 26651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 26551 wits265 (by omega) rfl
private def wits266 : List ℕ := [3, 7, 29, 2, 61, 11, 2, 3, 5, 29, 3, 5, 17, 13, 11, 5, 7, 2, 5, 7, 19, 3, 13, 2, 2, 13, 2, 3, 3, 2, 3, 19, 2, 2, 37, 5, 3, 3, 2, 2, 13, 2, 3, 3, 2, 3, 7, 2, 2, 7]
private lemma chunk266 : ∀ m : ℕ, m % 2 = 1 → 26651 ≤ m → m < 26751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 26651 wits266 (by omega) rfl
private def wits267 : List ℕ := [5, 2, 3, 5, 41, 3, 5, 41, 7, 5, 5, 7, 2, 5, 7, 11, 3, 7, 7, 11, 13, 2, 53, 13, 2, 3, 13, 11, 3, 31, 11, 47, 7, 2, 11, 13, 5, 3, 13, 2, 23, 7, 13, 2, 7, 5, 59, 3, 11, 2]
private lemma chunk267 : ∀ m : ℕ, m % 2 = 1 → 26751 ≤ m → m < 26851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 26751 wits267 (by omega) rfl
private def wits268 : List ℕ := [19, 5, 2, 3, 17, 5, 3, 2, 17, 7, 11, 3, 19, 2, 2, 13, 19, 3, 3, 5, 83, 37, 2, 2, 79, 5, 3, 3, 2, 2, 19, 17, 3, 3, 2, 5, 37, 13, 3, 19, 5, 5, 7, 2, 71, 31, 2, 3, 7, 7]
private lemma chunk268 : ∀ m : ℕ, m % 2 = 1 → 26851 ≤ m → m < 26951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 26851 wits268 (by omega) rfl
private def wits269 : List ℕ := [3, 13, 29, 17, 7, 5, 2, 13, 2, 2, 3, 19, 2, 3, 11, 11, 3, 13, 5, 37, 5, 5, 13, 2, 5, 19, 2, 3, 7, 2, 3, 19, 7, 3, 37, 5, 23, 13, 2, 17, 13, 2, 3, 7, 11, 3, 7, 19, 2, 7]
private lemma chunk269 : ∀ m : ℕ, m % 2 = 1 → 26951 ≤ m → m < 27051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 26951 wits269 (by omega) rfl
private def wits270 : List ℕ := [5, 29, 3, 5, 2, 31, 13, 23, 3, 11, 5, 7, 2, 2, 19, 11, 2, 3, 7, 2, 3, 2, 17, 3, 5, 3, 19, 11, 2, 31, 19, 5, 3, 5, 2, 13, 2, 2, 3, 7, 3, 3, 13, 23, 19, 31, 2, 19, 5, 5]
private lemma chunk270 : ∀ m : ℕ, m % 2 = 1 → 27051 ≤ m → m < 27151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 27051 wits270 (by omega) rfl
private def wits271 : List ℕ := [3, 17, 11, 37, 2, 11, 7, 7, 3, 19, 13, 59, 31, 13, 11, 13, 5, 29, 37, 37, 11, 43, 2, 11, 7, 23, 3, 43, 2, 17, 13, 2, 3, 37, 5, 3, 37, 19, 2, 19, 5, 149, 3, 5, 17, 31, 17, 17, 7, 29]
private lemma chunk271 : ∀ m : ℕ, m % 2 = 1 → 27151 ≤ m → m < 27251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 27151 wits271 (by omega) rfl
private def wits272 : List ℕ := [5, 7, 2, 2, 19, 19, 3, 3, 7, 2, 43, 53, 2, 3, 5, 5, 3, 11, 2, 37, 23, 2, 3, 2, 2, 3, 43, 3, 3, 7, 5, 37, 2, 5, 67, 5, 3, 31, 7, 11, 19, 7, 29, 7, 5, 11, 13, 2, 11, 19]
private lemma chunk272 : ∀ m : ℕ, m % 2 = 1 → 27251 ≤ m → m < 27351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 27251 wits272 (by omega) rfl
private def wits273 : List ℕ := [31, 2, 7, 13, 11, 3, 13, 11, 61, 5, 11, 37, 13, 2, 61, 13, 2, 3, 11, 17, 3, 7, 17, 67, 37, 5, 13, 19, 5, 61, 19, 2, 61, 7, 17, 3, 2, 2, 31, 19, 3, 3, 17, 5, 31, 13, 2, 31, 2, 5]
private lemma chunk273 : ∀ m : ℕ, m % 2 = 1 → 27351 ≤ m → m < 27451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 27351 wits273 (by omega) rfl
private def wits274 : List ℕ := [3, 2, 3, 67, 31, 3, 7, 2, 5, 61, 5, 2, 37, 5, 47, 3, 7, 11, 7, 5, 29, 7, 2, 2, 61, 13, 2, 3, 31, 29, 3, 7, 11, 67, 5, 5, 43, 2, 5, 31, 13, 3, 7, 7, 41, 13, 2, 2, 31, 5]
private lemma chunk274 : ∀ m : ℕ, m % 2 = 1 → 27451 ≤ m → m < 27551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 27451 wits274 (by omega) rfl
private def wits275 : List ℕ := [3, 3, 2, 2, 19, 13, 3, 3, 2, 5, 73, 17, 3, 31, 5, 5, 7, 7, 41, 19, 5, 17, 7, 2, 2, 19, 43, 3, 3, 19, 23, 13, 11, 11, 79, 5, 5, 37, 2, 11, 13, 2, 3, 7, 7, 3, 13, 13, 2, 79]
private lemma chunk275 : ∀ m : ℕ, m % 2 = 1 → 27551 ≤ m → m < 27651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 27551 wits275 (by omega) rfl
private def wits276 : List ℕ := [5, 47, 3, 5, 29, 19, 2, 17, 7, 2, 3, 7, 17, 3, 19, 19, 53, 13, 5, 2, 19, 5, 41, 3, 11, 53, 7, 2, 2, 7, 23, 2, 3, 2, 11, 3, 23, 3, 31, 5, 5, 19, 11, 5, 79, 5, 47, 7, 7, 2]
private lemma chunk276 : ∀ m : ℕ, m % 2 = 1 → 27651 ≤ m → m < 27751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 27651 wits276 (by omega) rfl
private def wits277 : List ℕ := [13, 2, 2, 3, 2, 3, 3, 2, 2, 19, 29, 3, 3, 5, 2, 43, 2, 11, 3, 2, 3, 7, 2, 3, 7, 13, 3, 7, 2, 2, 79, 5, 2, 3, 2, 11, 3, 2, 3, 7, 5, 2, 7, 11, 2, 3, 2, 71, 3, 5]
private lemma chunk277 : ∀ m : ℕ, m % 2 = 1 → 27751 ≤ m → m < 27851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 27751 wits277 (by omega) rfl
private def wits278 : List ℕ := [3, 13, 7, 5, 7, 11, 2, 7, 2, 17, 3, 7, 3, 13, 7, 11, 7, 17, 5, 19, 5, 149, 13, 11, 2, 19, 7, 11, 3, 2, 11, 13, 11, 2, 19, 13, 5, 3, 13, 17, 13, 2, 2, 31, 7, 3, 3, 17, 23, 7]
private lemma chunk278 : ∀ m : ℕ, m % 2 = 1 → 27851 ≤ m → m < 27951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 27851 wits278 (by omega) rfl
private def wits279 : List ℕ := [13, 17, 13, 2, 2, 19, 2, 3, 3, 2, 3, 7, 7, 2, 19, 5, 2, 3, 5, 11, 3, 5, 29, 7, 2, 5, 7, 11, 3, 7, 23, 2, 31, 2, 17, 3, 5, 3, 31, 11, 11, 37, 2, 5, 7, 5, 2, 13, 2, 11]
private lemma chunk279 : ∀ m : ℕ, m % 2 = 1 → 27951 ≤ m → m < 28051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 27951 wits279 (by omega) rfl
private def wits280 : List ℕ := [3, 7, 3, 7, 5, 41, 37, 13, 2, 19, 5, 2, 3, 17, 17, 3, 7, 2, 7, 11, 5, 3, 19, 2, 19, 13, 2, 3, 7, 5, 3, 2, 2, 43, 11, 3, 3, 2, 2, 139, 13, 3, 3, 5, 2, 31, 7, 11, 3, 5]
private lemma chunk280 : ∀ m : ℕ, m % 2 = 1 → 28051 ≤ m → m < 28151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 28051 wits280 (by omega) rfl
private def wits281 : List ℕ := [5, 7, 7, 11, 79, 13, 5, 7, 2, 11, 19, 13, 3, 61, 2, 23, 19, 11, 3, 31, 5, 17, 31, 2, 2, 13, 5, 3, 3, 19, 11, 13, 13, 2, 7, 5, 5, 3, 2, 29, 31, 17, 2, 7, 7, 5, 3, 2, 17, 19]
private lemma chunk281 : ∀ m : ℕ, m % 2 = 1 → 28151 ≤ m → m < 28251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 28151 wits281 (by omega) rfl
private def wits282 : List ℕ := [5, 3, 13, 7, 5, 19, 19, 23, 7, 5, 11, 67, 7, 47, 31, 23, 23, 7, 13, 11, 43, 2, 2, 37, 2, 3, 3, 2, 3, 67, 41, 2, 13, 5, 5, 3, 2, 2, 37, 5, 3, 3, 2, 5, 7, 29, 3, 7, 5, 5]
private lemma chunk282 : ∀ m : ℕ, m % 2 = 1 → 28251 ≤ m → m < 28351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 28251 wits282 (by omega) rfl
private def wits283 : List ℕ := [73, 7, 17, 31, 5, 71, 7, 2, 2, 79, 11, 3, 3, 11, 41, 13, 13, 11, 13, 5, 5, 13, 11, 11, 31, 13, 2, 7, 7, 2, 3, 13, 17, 3, 2, 53, 13, 2, 2, 19, 19, 3, 3, 11, 11, 19, 5, 2, 37, 2]
private lemma chunk283 : ∀ m : ℕ, m % 2 = 1 → 28351 ≤ m → m < 28451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 28351 wits283 (by omega) rfl
private def wits284 : List ℕ := [5, 3, 2, 3, 7, 19, 2, 7, 7, 5, 3, 5, 11, 31, 2, 11, 67, 7, 3, 7, 11, 2, 7, 11, 11, 3, 5, 53, 13, 2, 29, 13, 2, 3, 7, 11, 3, 31, 11, 2, 31, 2, 11, 3, 5, 3, 13, 17, 17, 7]
private lemma chunk284 : ∀ m : ℕ, m % 2 = 1 → 28451 ≤ m → m < 28551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 28451 wits284 (by omega) rfl
private def wits285 : List ℕ := [11, 2, 7, 2, 47, 3, 2, 2, 13, 7, 3, 3, 2, 5, 37, 5, 3, 19, 2, 2, 19, 7, 2, 3, 5, 11, 3, 7, 2, 109, 5, 2, 3, 13, 2, 3, 2, 11, 3, 7, 3, 43, 2, 2, 61, 13, 2, 3, 2, 17]
private lemma chunk285 : ∀ m : ℕ, m % 2 = 1 → 28551 ≤ m → m < 28651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 28551 wits285 (by omega) rfl
private def wits286 : List ℕ := [3, 7, 3, 31, 2, 5, 7, 2, 3, 19, 5, 2, 7, 2, 2, 3, 5, 2, 3, 5, 11, 3, 11, 5, 7, 5, 2, 7, 11, 5, 3, 2, 11, 7, 2, 3, 13, 7, 2, 37, 11, 17, 3, 5, 2, 31, 5, 2, 3, 11]
private lemma chunk286 : ∀ m : ℕ, m % 2 = 1 → 28651 ≤ m → m < 28751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 28651 wits286 (by omega) rfl
private def wits287 : List ℕ := [5, 3, 17, 11, 7, 13, 5, 13, 2, 2, 19, 13, 2, 3, 7, 23, 3, 7, 2, 31, 5, 5, 3, 17, 5, 13, 23, 2, 7, 2, 5, 3, 7, 3, 31, 19, 2, 67, 7, 2, 3, 2, 29, 3, 11, 3, 37, 7, 5, 7]
private lemma chunk287 : ∀ m : ℕ, m % 2 = 1 → 28751 ≤ m → m < 28851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 28751 wits287 (by omega) rfl
private def wits288 : List ℕ := [29, 2, 13, 5, 2, 3, 7, 17, 3, 7, 23, 7, 2, 5, 31, 11, 2, 43, 2, 17, 3, 7, 2, 13, 5, 11, 3, 11, 5, 31, 5, 23, 7, 2, 5, 13, 7, 2, 7, 17, 11, 3, 7, 2, 37, 5, 2, 3, 11, 2]
private lemma chunk288 : ∀ m : ℕ, m % 2 = 1 → 28851 ≤ m → m < 28951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 28851 wits288 (by omega) rfl
private def wits289 : List ℕ := [3, 17, 11, 3, 11, 5, 13, 2, 5, 19, 13, 3, 13, 2, 17, 61, 7, 3, 43, 5, 23, 37, 2, 11, 31, 5, 3, 7, 17, 11, 19, 13, 11, 7, 5, 11, 19, 2, 23, 61, 13, 2, 7, 2, 2, 3, 2, 3, 3, 2]
private lemma chunk289 : ∀ m : ℕ, m % 2 = 1 → 28951 ≤ m → m < 29051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 28951 wits289 (by omega) rfl
private def wits290 : List ℕ := [3, 13, 23, 3, 61, 5, 5, 7, 5, 17, 79, 5, 2, 7, 2, 41, 3, 17, 3, 7, 29, 2, 43, 11, 5, 3, 5, 11, 31, 11, 11, 13, 7, 2, 7, 11, 89, 3, 13, 47, 13, 7, 41, 13, 2, 5, 67, 2, 2, 31]
private lemma chunk290 : ∀ m : ℕ, m % 2 = 1 → 29051 ≤ m → m < 29151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 29051 wits290 (by omega) rfl
private def wits291 : List ℕ := [11, 2, 3, 7, 17, 3, 2, 11, 13, 2, 3, 19, 19, 3, 7, 13, 2, 7, 5, 2, 3, 5, 2, 3, 17, 23, 3, 13, 2, 7, 11, 5, 3, 2, 5, 109, 2, 2, 13, 7, 3, 3, 7, 2, 61, 5, 23, 3, 2, 5]
private lemma chunk291 : ∀ m : ℕ, m % 2 = 1 → 29151 ≤ m → m < 29251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 29151 wits291 (by omega) rfl
private def wits292 : List ℕ := [13, 19, 3, 7, 2, 5, 7, 7, 2, 31, 5, 17, 3, 7, 11, 19, 5, 2, 7, 11, 5, 3, 11, 11, 7, 61, 2, 13, 7, 5, 3, 2, 17, 37, 2, 3, 37, 7, 2, 37, 11, 29, 3, 5, 11, 103, 2, 17, 13, 2]
private lemma chunk292 : ∀ m : ℕ, m % 2 = 1 → 29251 ≤ m → m < 29351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 29251 wits292 (by omega) rfl
private def wits293 : List ℕ := [3, 7, 2, 3, 7, 19, 2, 43, 5, 29, 3, 5, 11, 31, 2, 59, 7, 11, 3, 7, 11, 23, 7, 37, 2, 13, 2, 2, 3, 47, 3, 3, 2, 2, 7, 11, 3, 3, 2, 5, 13, 17, 3, 13, 2, 5, 7, 2, 3, 19]
private lemma chunk293 : ∀ m : ℕ, m % 2 = 1 → 29351 ≤ m → m < 29451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 29351 wits293 (by omega) rfl
private def wits294 : List ℕ := [5, 2, 7, 7, 2, 3, 5, 41, 3, 2, 11, 43, 11, 3, 7, 23, 5, 7, 11, 2, 13, 5, 23, 3, 2, 29, 13, 13, 3, 7, 11, 5, 13, 2, 17, 61, 5, 3, 13, 7, 11, 13, 17, 17, 7, 5, 2, 31, 2, 41]
private lemma chunk294 : ∀ m : ℕ, m % 2 = 1 → 29451 ≤ m → m < 29551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 29451 wits294 (by omega) rfl
private def wits295 : List ℕ := [3, 2, 3, 7, 17, 3, 19, 17, 5, 67, 5, 17, 19, 5, 17, 19, 2, 2, 7, 2, 3, 3, 19, 2, 37, 59, 2, 3, 5, 5, 3, 5, 2, 61, 11, 5, 3, 7, 2, 7, 13, 29, 3, 7, 5, 13, 7, 2, 31, 2]
private lemma chunk295 : ∀ m : ℕ, m % 2 = 1 → 29551 ≤ m → m < 29651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 29551 wits295 (by omega) rfl
private def wits296 : List ℕ := [5, 3, 7, 2, 31, 11, 17, 3, 7, 5, 13, 5, 11, 13, 2, 5, 19, 2, 2, 7, 13, 3, 3, 7, 2, 31, 5, 17, 3, 5, 5, 73, 13, 11, 7, 11, 5, 7, 7, 11, 31, 2, 17, 13, 2, 3, 43, 13, 3, 31]
private lemma chunk296 : ∀ m : ℕ, m % 2 = 1 → 29651 ≤ m → m < 29751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 29651 wits296 (by omega) rfl
private def wits297 : List ℕ := [11, 23, 43, 2, 11, 79, 5, 3, 13, 2, 11, 7, 2, 2, 7, 5, 3, 3, 13, 71, 61, 5, 23, 7, 5, 5, 97, 2, 17, 7, 11, 3, 7, 7, 2, 13, 19, 23, 3, 5, 29, 37, 2, 71, 67, 11, 3, 7, 11, 2]
private lemma chunk297 : ∀ m : ℕ, m % 2 = 1 → 29751 ≤ m → m < 29851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 29751 wits297 (by omega) rfl
private def wits298 : List ℕ := [61, 2, 23, 3, 5, 3, 13, 13, 2, 19, 43, 5, 3, 5, 2, 31, 2, 83, 3, 2, 3, 7, 2, 2, 61, 23, 3, 3, 5, 41, 19, 5, 29, 31, 5, 5, 7, 11, 41, 7, 31, 2, 7, 2, 11, 3, 2, 3, 67, 29]
private lemma chunk298 : ∀ m : ℕ, m % 2 = 1 → 29851 ≤ m → m < 29951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 29851 wits298 (by omega) rfl
private def wits299 : List ℕ := [3, 103, 11, 5, 37, 5, 2, 31, 5, 11, 3, 7, 2, 7, 37, 89, 3, 13, 5, 19, 29, 29, 73, 41, 2, 31, 7, 2, 3, 11, 41, 3, 7, 17, 19, 13, 5, 13, 2, 2, 13, 19, 3, 3, 7, 59, 79, 2, 11, 37]
private lemma chunk299 : ∀ m : ℕ, m % 2 = 1 → 29951 ≤ m → m < 30051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 29951 wits299 (by omega) rfl
private def wits300 : List ℕ := [5, 3, 37, 17, 47, 43, 2, 23, 7, 5, 3, 19, 2, 11, 19, 31, 3, 7, 2, 41, 139, 13, 3, 43, 5, 11, 7, 2, 2, 67, 5, 2, 3, 11, 2, 3, 67, 2, 3, 2, 5, 3, 2, 3, 97, 19, 3, 7, 7, 2]
private lemma chunk300 : ∀ m : ℕ, m % 2 = 1 → 30051 ≤ m → m < 30151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 30051 wits300 (by omega) rfl
private def wits301 : List ℕ := [13, 2, 2, 3, 5, 3, 3, 7, 23, 7, 61, 5, 7, 2, 5, 19, 17, 2, 97, 7, 11, 3, 7, 2, 19, 5, 2, 3, 11, 5, 3, 2, 29, 7, 2, 3, 13, 7, 2, 61, 23, 17, 3, 5, 2, 13, 5, 17, 3, 11]
private lemma chunk301 : ∀ m : ℕ, m % 2 = 1 → 30151 ≤ m → m < 30251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 30151 wits301 (by omega) rfl
private def wits302 : List ℕ := [5, 7, 17, 2, 7, 19, 5, 3, 7, 2, 19, 13, 2, 3, 7, 5, 3, 2, 2, 19, 11, 3, 3, 7, 5, 13, 23, 17, 13, 2, 5, 19, 7, 3, 31, 19, 2, 7, 7, 2, 3, 5, 2, 3, 2, 11, 3, 13, 3, 7]
private lemma chunk302 : ∀ m : ℕ, m % 2 = 1 → 30251 ≤ m → m < 30351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 30251 wits302 (by omega) rfl
private def wits303 : List ℕ := [29, 5, 19, 2, 5, 31, 2, 3, 31, 7, 3, 13, 7, 17, 7, 5, 2, 31, 5, 17, 3, 19, 11, 7, 37, 11, 7, 2, 2, 31, 11, 3, 3, 13, 2, 19, 7, 23, 3, 5, 5, 37, 11, 23, 97, 41, 2, 7, 2, 17]
private lemma chunk303 : ∀ m : ℕ, m % 2 = 1 → 30351 ≤ m → m < 30451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 30351 wits303 (by omega) rfl
private def wits304 : List ℕ := [3, 23, 3, 37, 7, 41, 43, 2, 5, 79, 5, 3, 19, 11, 11, 43, 2, 2, 7, 5, 3, 3, 13, 23, 19, 29, 17, 7, 2, 2, 73, 2, 3, 3, 11, 3, 7, 2, 17, 97, 5, 2, 13, 5, 17, 3, 19, 2, 7, 5]
private lemma chunk304 : ∀ m : ℕ, m % 2 = 1 → 30451 ≤ m → m < 30551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 30451 wits304 (by omega) rfl
private def wits305 : List ℕ := [23, 3, 2, 5, 61, 31, 3, 7, 17, 2, 13, 2, 2, 3, 5, 3, 3, 7, 23, 31, 59, 2, 7, 5, 5, 3, 17, 11, 61, 2, 23, 7, 7, 3, 19, 13, 29, 61, 11, 17, 73, 5, 29, 31, 31, 11, 13, 11, 2, 7]
private lemma chunk305 : ∀ m : ℕ, m % 2 = 1 → 30551 ≤ m → m < 30651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 30551 wits305 (by omega) rfl
private def wits306 : List ℕ := [23, 2, 3, 13, 2, 3, 13, 2, 3, 19, 5, 3, 17, 2, 31, 11, 5, 3, 2, 5, 19, 2, 3, 13, 7, 3, 73, 2, 71, 19, 5, 2, 31, 5, 2, 3, 2, 11, 3, 2, 3, 7, 13, 3, 31, 13, 2, 7, 5, 11]
private lemma chunk306 : ∀ m : ℕ, m % 2 = 1 → 30651 ≤ m → m < 30751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 30651 wits306 (by omega) rfl
private def wits307 : List ℕ := [3, 5, 41, 31, 7, 23, 7, 11, 5, 7, 29, 2, 13, 11, 2, 3, 7, 11, 3, 2, 11, 13, 11, 2, 109, 11, 5, 3, 13, 29, 13, 5, 11, 13, 2, 5, 19, 2, 3, 7, 13, 2, 37, 7, 17, 3, 5, 2, 97, 5]
private lemma chunk307 : ∀ m : ℕ, m % 2 = 1 → 30751 ≤ m → m < 30851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 30751 wits307 (by omega) rfl
private def wits308 : List ℕ := [11, 3, 2, 2, 7, 11, 3, 3, 2, 2, 103, 7, 2, 3, 5, 5, 3, 2, 2, 37, 5, 3, 3, 2, 5, 43, 29, 3, 7, 2, 5, 13, 7, 3, 31, 5, 83, 7, 2, 11, 73, 5, 3, 7, 11, 11, 13, 13, 2, 7]
private lemma chunk308 : ∀ m : ℕ, m % 2 = 1 → 30851 ≤ m → m < 30951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 30851 wits308 (by omega) rfl
private def wits309 : List ℕ := [5, 2, 3, 2, 11, 3, 13, 2, 7, 11, 5, 3, 13, 5, 61, 5, 53, 13, 2, 5, 19, 2, 3, 7, 2, 3, 19, 7, 3, 37, 5, 23, 13, 5, 11, 19, 5, 11, 7, 2, 41, 7, 2, 3, 7, 13, 3, 13, 17, 2]
private lemma chunk309 : ∀ m : ℕ, m % 2 = 1 → 30951 ≤ m → m < 31051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 30951 wits309 (by omega) rfl
private def wits310 : List ℕ := [31, 5, 2, 3, 5, 29, 3, 11, 2, 7, 11, 5, 3, 17, 2, 13, 19, 2, 3, 7, 5, 3, 2, 2, 31, 11, 3, 3, 2, 5, 181, 17, 3, 13, 5, 5, 13, 7, 11, 19, 5, 23, 7, 2, 2, 31, 13, 3, 3, 17]
private lemma chunk310 : ∀ m : ℕ, m % 2 = 1 → 31051 ≤ m → m < 31151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 31051 wits310 (by omega) rfl
private def wits311 : List ℕ := [11, 43, 2, 11, 31, 5, 2, 19, 2, 2, 3, 13, 2, 3, 5, 29, 3, 13, 5, 31, 5, 2, 7, 2, 2, 3, 7, 2, 3, 2, 11, 3, 7, 3, 31, 5, 5, 13, 11, 5, 19, 5, 2, 7, 2, 11, 3, 7, 2, 7]
private lemma chunk311 : ∀ m : ℕ, m % 2 = 1 → 31151 ≤ m → m < 31251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 31151 wits311 (by omega) rfl
private def wits312 : List ℕ := [13, 2, 3, 13, 5, 3, 2, 2, 31, 2, 3, 3, 2, 3, 7, 11, 2, 13, 2, 5, 3, 2, 3, 13, 5, 3, 7, 7, 5, 7, 5, 17, 7, 5, 11, 43, 2, 11, 7, 17, 3, 7, 2, 2, 31, 11, 2, 3, 5, 2]
private lemma chunk312 : ∀ m : ℕ, m % 2 = 1 → 31251 ≤ m → m < 31351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 31251 wits312 (by omega) rfl
private def wits313 : List ℕ := [3, 2, 11, 3, 5, 3, 7, 11, 5, 31, 13, 2, 7, 5, 29, 3, 7, 17, 31, 7, 29, 7, 2, 5, 19, 19, 2, 19, 2, 2, 3, 2, 3, 3, 5, 3, 13, 11, 5, 19, 5, 5, 7, 5, 47, 13, 7, 11, 7, 7]
private lemma chunk313 : ∀ m : ℕ, m % 2 = 1 → 31351 ≤ m → m < 31451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 31351 wits313 (by omega) rfl
private def wits314 : List ℕ := [23, 7, 17, 17, 19, 13, 17, 43, 11, 17, 19, 17, 11, 37, 11, 11, 13, 2, 41, 19, 13, 2, 13, 2, 29, 3, 23, 2, 31, 5, 23, 3, 17, 5, 31, 5, 17, 7, 2, 2, 19, 2, 3, 3, 19, 3, 19, 7, 2, 19]
private lemma chunk314 : ∀ m : ℕ, m % 2 = 1 → 31451 ≤ m → m < 31551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 31451 wits314 (by omega) rfl
private def wits315 : List ℕ := [5, 5, 3, 2, 2, 73, 2, 3, 3, 7, 3, 7, 23, 11, 61, 5, 2, 13, 5, 2, 3, 13, 41, 3, 2, 11, 7, 11, 3, 61, 29, 5, 13, 2, 11, 13, 2, 3, 31, 7, 3, 19, 11, 71, 7, 5, 2, 13, 5, 17]
private lemma chunk315 : ∀ m : ℕ, m % 2 = 1 → 31551 ≤ m → m < 31651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 31551 wits315 (by omega) rfl
private def wits316 : List ℕ := [3, 17, 11, 7, 2, 11, 7, 2, 3, 19, 11, 2, 37, 13, 2, 3, 2, 41, 3, 5, 3, 19, 11, 5, 7, 23, 2, 7, 5, 17, 3, 7, 2, 31, 7, 29, 3, 19, 5, 31, 11, 47, 19, 2, 2, 43, 2, 2, 3, 29]
private lemma chunk316 : ∀ m : ℕ, m % 2 = 1 → 31651 ≤ m → m < 31751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 31651 wits316 (by omega) rfl
private def wits317 : List ℕ := [3, 3, 7, 2, 19, 5, 5, 3, 2, 5, 13, 29, 3, 7, 7, 5, 7, 2, 2, 31, 5, 3, 3, 7, 17, 19, 13, 29, 7, 2, 5, 37, 2, 3, 19, 31, 3, 7, 7, 11, 13, 2, 17, 37, 5, 3, 37, 13, 23, 7]
private lemma chunk317 : ∀ m : ℕ, m % 2 = 1 → 31751 ≤ m → m < 31851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 31751 wits317 (by omega) rfl
private def wits318 : List ℕ := [19, 47, 7, 5, 11, 43, 2, 2, 61, 37, 3, 3, 2, 17, 19, 11, 3, 43, 5, 2, 31, 19, 29, 3, 2, 41, 7, 7, 2, 79, 23, 5, 3, 43, 29, 13, 2, 23, 43, 7, 3, 67, 11, 11, 7, 53, 47, 19, 5, 47]
private lemma chunk318 : ∀ m : ℕ, m % 2 = 1 → 31851 ≤ m → m < 31951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 31851 wits318 (by omega) rfl
private def wits319 : List ℕ := [13, 13, 23, 61, 29, 11, 7, 53, 53, 19, 11, 2, 31, 13, 2, 3, 17, 17, 3, 2, 41, 43, 11, 2, 19, 19, 5, 3, 2, 17, 13, 5, 3, 31, 2, 5, 37, 2, 3, 7, 5, 3, 19, 7, 47, 31, 2, 2, 7, 5]
private lemma chunk319 : ∀ m : ℕ, m % 2 = 1 → 31951 ≤ m → m < 32051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 31951 wits319 (by omega) rfl
private def wits320 : List ℕ := [3, 3, 41, 23, 7, 11, 47, 7, 2, 5, 43, 2, 2, 13, 2, 3, 3, 2, 3, 37, 5, 2, 13, 5, 2, 3, 5, 2, 3, 5, 53, 3, 2, 5, 7, 31, 3, 7, 17, 5, 13, 2, 2, 43, 5, 3, 3, 7, 11, 79]
private lemma chunk320 : ∀ m : ℕ, m % 2 = 1 → 32051 ≤ m → m < 32151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 32051 wits320 (by omega) rfl
private def wits321 : List ℕ := [11, 53, 7, 2, 2, 13, 13, 3, 3, 37, 11, 7, 2, 11, 19, 5, 3, 67, 11, 2, 43, 13, 17, 3, 2, 41, 13, 2, 2, 19, 19, 3, 3, 43, 2, 13, 5, 17, 3, 2, 5, 73, 17, 3, 7, 19, 5, 7, 7, 2]
private lemma chunk321 : ∀ m : ℕ, m % 2 = 1 → 32151 ≤ m → m < 32251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 32151 wits321 (by omega) rfl
private def wits322 : List ℕ := [19, 2, 17, 3, 7, 3, 13, 59, 2, 7, 11, 2, 3, 2, 11, 3, 23, 3, 13, 7, 5, 7, 13, 5, 31, 5, 23, 31, 7, 17, 19, 2, 2, 7, 2, 3, 3, 2, 3, 67, 29, 3, 19, 2, 2, 13, 2, 3, 3, 5]
private lemma chunk322 : ∀ m : ℕ, m % 2 = 1 → 32251 ≤ m → m < 32351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 32251 wits322 (by omega) rfl
private def wits323 : List ℕ := [3, 7, 7, 2, 7, 5, 5, 3, 5, 2, 43, 17, 2, 3, 2, 5, 3, 2, 2, 19, 11, 2, 3, 2, 5, 3, 5, 3, 13, 5, 5, 13, 7, 2, 7, 5, 29, 3, 2, 2, 13, 7, 3, 3, 2, 5, 43, 2, 3, 19]
private lemma chunk323 : ∀ m : ℕ, m % 2 = 1 → 32351 ≤ m → m < 32451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 32351 wits323 (by omega) rfl
private def wits324 : List ℕ := [5, 3, 19, 2, 2, 19, 5, 3, 3, 5, 41, 13, 13, 17, 7, 5, 2, 7, 23, 11, 3, 19, 2, 7, 7, 11, 3, 13, 2, 31, 11, 2, 3, 11, 2, 3, 2, 23, 3, 11, 3, 13, 7, 5, 61, 29, 5, 13, 2, 2]
private lemma chunk324 : ∀ m : ℕ, m % 2 = 1 → 32451 ≤ m → m < 32551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 32451 wits324 (by omega) rfl
private def wits325 : List ℕ := [31, 2, 3, 3, 7, 3, 7, 17, 11, 31, 5, 5, 19, 2, 2, 19, 13, 2, 3, 2, 11, 3, 2, 3, 37, 5, 2, 37, 13, 5, 3, 5, 17, 7, 2, 11, 37, 2, 2, 7, 19, 3, 3, 2, 17, 13, 5, 3, 43, 2]
private lemma chunk325 : ∀ m : ℕ, m % 2 = 1 → 32551 ≤ m → m < 32651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 32551 wits325 (by omega) rfl
private def wits326 : List ℕ := [5, 43, 19, 3, 7, 5, 2, 7, 7, 2, 3, 5, 11, 3, 47, 23, 13, 19, 5, 7, 11, 5, 67, 11, 11, 61, 2, 17, 13, 2, 3, 13, 13, 3, 37, 11, 2, 13, 5, 2, 3, 2, 2, 3, 17, 3, 3, 17, 5, 7]
private lemma chunk326 : ∀ m : ℕ, m % 2 = 1 → 32651 ≤ m → m < 32751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 32651 wits326 (by omega) rfl
private def wits327 : List ℕ := [13, 5, 19, 5, 5, 19, 7, 2, 43, 7, 23, 3, 7, 47, 31, 11, 17, 19, 2, 5, 13, 23, 2, 13, 2, 11, 3, 2, 3, 31, 5, 2, 61, 2, 2, 3, 5, 3, 3, 5, 23, 37, 7, 5, 7, 5, 5, 7, 2, 2]
private lemma chunk327 : ∀ m : ℕ, m % 2 = 1 → 32751 ≤ m → m < 32851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 32751 wits327 (by omega) rfl
private def wits328 : List ℕ := [31, 7, 2, 3, 2, 41, 3, 19, 3, 19, 5, 5, 13, 11, 5, 31, 5, 2, 7, 7, 11, 3, 7, 23, 7, 13, 2, 13, 13, 5, 3, 43, 17, 37, 11, 11, 19, 2, 2, 37, 11, 2, 3, 13, 17, 3, 7, 29, 13, 2]
private lemma chunk328 : ∀ m : ℕ, m % 2 = 1 → 32851 ≤ m → m < 32951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 32851 wits328 (by omega) rfl
private def wits329 : List ℕ := [5, 19, 2, 2, 67, 31, 3, 3, 7, 17, 109, 2, 11, 43, 5, 3, 19, 2, 2, 7, 13, 3, 3, 5, 2, 79, 2, 11, 3, 2, 3, 7, 2, 3, 31, 11, 3, 7, 5, 2, 31, 5, 29, 3, 2, 41, 7, 2, 3, 7]
private lemma chunk329 : ∀ m : ℕ, m % 2 = 1 → 32951 ≤ m → m < 33051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 32951 wits329 (by omega) rfl
private def wits330 : List ℕ := [31, 2, 7, 11, 11, 3, 5, 2, 37, 2, 11, 3, 11, 3, 7, 11, 47, 7, 2, 2, 13, 5, 3, 3, 2, 11, 13, 7, 2, 7, 5, 5, 3, 11, 17, 19, 2, 11, 7, 2, 3, 13, 2, 3, 7, 11, 3, 19, 5, 17]
private lemma chunk330 : ∀ m : ℕ, m % 2 = 1 → 33051 ≤ m → m < 33151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 33051 wits330 (by omega) rfl
private def wits331 : List ℕ := [19, 5, 23, 13, 5, 11, 7, 2, 2, 7, 11, 3, 3, 2, 11, 19, 23, 3, 13, 5, 5, 73, 2, 2, 97, 5, 3, 3, 2, 17, 13, 23, 2, 7, 2, 5, 3, 19, 2, 37, 5, 23, 3, 7, 2, 31, 5, 29, 3, 11]
private lemma chunk331 : ∀ m : ℕ, m % 2 = 1 → 33151 ≤ m → m < 33251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 33151 wits331 (by omega) rfl
private def wits332 : List ℕ := [5, 13, 7, 23, 7, 29, 2, 13, 7, 11, 3, 59, 23, 31, 7, 29, 13, 13, 5, 37, 11, 47, 13, 17, 11, 19, 2, 2, 13, 37, 3, 3, 13, 2, 31, 31, 29, 3, 2, 5, 19, 2, 3, 43, 17, 3, 7, 2, 2, 37]
private lemma chunk332 : ∀ m : ℕ, m % 2 = 1 → 33251 ≤ m → m < 33351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 33251 wits332 (by omega) rfl
private def wits333 : List ℕ := [5, 3, 3, 5, 2, 31, 2, 2, 3, 2, 3, 3, 2, 3, 37, 29, 3, 7, 5, 5, 13, 2, 23, 31, 5, 3, 7, 7, 2, 7, 29, 29, 3, 5, 2, 13, 17, 2, 3, 2, 5, 3, 11, 3, 19, 11, 2, 37, 7, 5]
private lemma chunk333 : ∀ m : ℕ, m % 2 = 1 → 33351 ≤ m → m < 33451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 33351 wits333 (by omega) rfl
private def wits334 : List ℕ := [3, 5, 29, 13, 7, 53, 13, 7, 5, 7, 23, 2, 37, 2, 11, 3, 7, 2, 37, 17, 11, 3, 2, 5, 19, 5, 2, 19, 13, 2, 3, 7, 11, 3, 2, 29, 43, 7, 3, 19, 13, 5, 7, 2, 17, 61, 5, 2, 43, 2]
private lemma chunk334 : ∀ m : ℕ, m % 2 = 1 → 33451 ≤ m → m < 33551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 33451 wits334 (by omega) rfl
private def wits335 : List ℕ := [41, 3, 19, 3, 7, 5, 2, 13, 11, 5, 3, 5, 11, 7, 2, 11, 13, 2, 3, 7, 11, 2, 31, 2, 47, 3, 2, 2, 13, 5, 3, 3, 2, 2, 7, 5, 3, 3, 5, 2, 19, 2, 2, 3, 2, 3, 3, 2, 3, 37]
private lemma chunk335 : ∀ m : ℕ, m % 2 = 1 → 33551 ≤ m → m < 33651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 33551 wits335 (by omega) rfl
private def wits336 : List ℕ := [11, 2, 7, 2, 5, 3, 2, 3, 13, 5, 3, 7, 7, 5, 7, 5, 17, 7, 5, 11, 13, 7, 2, 7, 17, 11, 3, 11, 11, 31, 11, 17, 19, 11, 2, 13, 13, 11, 3, 2, 23, 13, 7, 2, 19, 13, 5, 3, 23, 17]
private lemma chunk336 : ∀ m : ℕ, m % 2 = 1 → 33651 ≤ m → m < 33751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 33651 wits336 (by omega) rfl
private def wits337 : List ℕ := [13, 5, 2, 37, 7, 5, 3, 2, 2, 7, 19, 2, 3, 7, 5, 3, 2, 2, 73, 2, 3, 3, 7, 3, 19, 11, 23, 7, 2, 5, 31, 2, 3, 13, 29, 3, 7, 2, 2, 7, 5, 3, 3, 5, 11, 61, 2, 2, 7, 5]
private lemma chunk337 : ∀ m : ℕ, m % 2 = 1 → 33751 ≤ m → m < 33851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 33751 wits337 (by omega) rfl
private def wits338 : List ℕ := [3, 3, 11, 11, 37, 11, 23, 7, 2, 5, 13, 2, 3, 13, 2, 3, 7, 7, 2, 31, 5, 17, 3, 5, 11, 13, 5, 2, 7, 2, 5, 3, 11, 3, 7, 19, 23, 19, 2, 5, 13, 5, 3, 37, 2, 23, 19, 7, 2, 7]
private lemma chunk338 : ∀ m : ℕ, m % 2 = 1 → 33851 ≤ m → m < 33951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 33851 wits338 (by omega) rfl
private def wits339 : List ℕ := [5, 2, 3, 2, 11, 3, 5, 3, 7, 31, 5, 43, 13, 2, 7, 5, 2, 3, 7, 29, 3, 7, 23, 7, 11, 5, 19, 29, 5, 19, 11, 2, 13, 7, 11, 3, 7, 11, 13, 11, 41, 109, 2, 5, 31, 13, 3, 13, 2, 2]
private lemma chunk339 : ∀ m : ℕ, m % 2 = 1 → 33951 ≤ m → m < 34051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 33951 wits339 (by omega) rfl
private def wits340 : List ℕ := [61, 7, 2, 3, 5, 29, 3, 13, 17, 37, 5, 2, 7, 2, 5, 3, 19, 3, 7, 7, 59, 19, 7, 5, 31, 5, 17, 31, 11, 59, 31, 7, 23, 7, 11, 11, 13, 23, 11, 61, 71, 17, 13, 13, 2, 31, 2, 2, 3, 11]
private lemma chunk340 : ∀ m : ℕ, m % 2 = 1 → 34051 ≤ m → m < 34151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 34051 wits340 (by omega) rfl
private def wits341 : List ℕ := [3, 3, 17, 2, 31, 13, 2, 3, 5, 5, 3, 2, 2, 67, 7, 3, 3, 7, 2, 31, 19, 17, 3, 5, 2, 43, 7, 47, 3, 19, 5, 7, 7, 11, 37, 41, 5, 73, 2, 2, 13, 2, 3, 3, 7, 3, 157, 11, 2, 67]
private lemma chunk341 : ∀ m : ℕ, m % 2 = 1 → 34151 ≤ m → m < 34251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 34151 wits341 (by omega) rfl
private def wits342 : List ℕ := [5, 5, 3, 5, 11, 13, 13, 17, 7, 2, 5, 7, 2, 2, 19, 19, 2, 3, 7, 2, 3, 5, 17, 3, 2, 5, 67, 11, 3, 7, 19, 2, 7, 2, 2, 3, 5, 3, 3, 2, 23, 67, 2, 3, 7, 5, 2, 61, 11, 11]
private lemma chunk342 : ∀ m : ℕ, m % 2 = 1 → 34251 ≤ m → m < 34351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 34251 wits342 (by omega) rfl
private def wits343 : List ℕ := [3, 2, 11, 7, 5, 3, 13, 13, 2, 7, 11, 29, 3, 2, 29, 61, 2, 2, 13, 11, 3, 3, 17, 2, 61, 5, 17, 3, 5, 5, 19, 19, 11, 7, 2, 5, 7, 7, 3, 61, 13, 17, 19, 2, 11, 13, 5, 2, 67, 11]
private lemma chunk343 : ∀ m : ℕ, m % 2 = 1 → 34351 ≤ m → m < 34451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 34351 wits343 (by omega) rfl
private def wits344 : List ℕ := [23, 3, 2, 11, 7, 5, 3, 13, 23, 5, 13, 2, 41, 7, 5, 3, 79, 2, 2, 19, 11, 3, 3, 5, 2, 31, 2, 17, 3, 5, 3, 7, 2, 2, 19, 19, 3, 3, 2, 2, 31, 13, 2, 3, 5, 5, 3, 11, 47, 31]
private lemma chunk344 : ∀ m : ℕ, m % 2 = 1 → 34451 ≤ m → m < 34551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 34451 wits344 (by omega) rfl
private def wits345 : List ℕ := [5, 2, 7, 7, 2, 3, 37, 2, 3, 7, 11, 3, 7, 5, 37, 19, 5, 31, 11, 5, 13, 7, 41, 37, 2, 11, 13, 2, 2, 19, 41, 3, 3, 13, 2, 19, 2, 11, 3, 2, 3, 37, 17, 3, 7, 13, 5, 7, 2, 17]
private lemma chunk345 : ∀ m : ℕ, m % 2 = 1 → 34551 ≤ m → m < 34651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 34551 wits345 (by omega) rfl
private def wits346 : List ℕ := [19, 5, 3, 37, 7, 29, 7, 2, 2, 7, 5, 3, 3, 11, 11, 43, 2, 17, 7, 2, 3, 13, 2, 3, 37, 11, 2, 7, 5, 2, 3, 5, 29, 3, 2, 23, 7, 17, 3, 7, 29, 5, 7, 2, 11, 19, 5, 2, 31, 7]
private lemma chunk346 : ∀ m : ℕ, m % 2 = 1 → 34651 ≤ m → m < 34751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 34651 wits346 (by omega) rfl
private def wits347 : List ℕ := [29, 3, 2, 41, 7, 5, 2, 19, 11, 5, 3, 2, 2, 7, 2, 3, 3, 7, 3, 61, 11, 53, 7, 2, 5, 19, 5, 3, 13, 11, 41, 7, 7, 11, 7, 5, 2, 13, 11, 17, 3, 13, 2, 7, 17, 41, 3, 11, 5, 61]
private lemma chunk347 : ∀ m : ℕ, m % 2 = 1 → 34751 ≤ m → m < 34851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 34751 wits347 (by omega) rfl
private def wits348 : List ℕ := [11, 53, 19, 2, 2, 13, 2, 2, 3, 11, 3, 3, 7, 23, 31, 5, 5, 13, 2, 5, 19, 2, 3, 7, 2, 3, 7, 7, 3, 19, 5, 2, 19, 5, 29, 3, 5, 29, 7, 2, 11, 7, 2, 3, 7, 23, 3, 13, 13, 71]
private lemma chunk348 : ∀ m : ℕ, m % 2 = 1 → 34851 ≤ m → m < 34951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 34851 wits348 (by omega) rfl
private def wits349 : List ℕ := [13, 5, 2, 43, 5, 29, 3, 2, 47, 7, 11, 3, 7, 2, 2, 13, 17, 3, 3, 5, 23, 19, 7, 2, 19, 5, 5, 3, 11, 59, 31, 17, 41, 7, 7, 5, 13, 23, 11, 19, 23, 17, 19, 7, 2, 73, 2, 83, 3, 11]
private lemma chunk349 : ∀ m : ℕ, m % 2 = 1 → 34951 ≤ m → m < 35051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 34951 wits349 (by omega) rfl
private def wits350 : List ℕ := [3, 13, 17, 41, 37, 23, 5, 13, 2, 2, 19, 29, 2, 3, 7, 23, 3, 2, 41, 31, 5, 3, 31, 2, 2, 19, 23, 2, 3, 5, 11, 3, 2, 17, 31, 5, 2, 7, 2, 5, 3, 2, 3, 7, 5, 3, 37, 2, 5, 67]
private lemma chunk350 : ∀ m : ℕ, m % 2 = 1 → 35051 ≤ m → m < 35151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 35051 wits350 (by omega) rfl
private def wits351 : List ℕ := [5, 3, 7, 2, 17, 31, 7, 2, 7, 2, 11, 3, 2, 3, 19, 5, 3, 7, 2, 5, 43, 5, 3, 7, 5, 59, 13, 7, 23, 7, 5, 29, 7, 2, 17, 13, 47, 3, 7, 11, 53, 13, 17, 2, 67, 5, 2, 3, 11, 89]
private lemma chunk351 : ∀ m : ℕ, m % 2 = 1 → 35151 ≤ m → m < 35251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 35151 wits351 (by omega) rfl
private def wits352 : List ℕ := [3, 13, 29, 7, 11, 5, 13, 17, 2, 19, 31, 2, 3, 7, 59, 3, 2, 17, 73, 11, 3, 19, 2, 2, 31, 19, 3, 3, 2, 11, 19, 7, 3, 31, 5, 5, 7, 13, 2, 31, 5, 2, 3, 7, 2, 3, 2, 11, 3, 29]
private lemma chunk352 : ∀ m : ℕ, m % 2 = 1 → 35251 ≤ m → m < 35351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 35251 wits352 (by omega) rfl
private def wits353 : List ℕ := [3, 19, 2, 5, 31, 13, 3, 31, 5, 2, 13, 7, 71, 3, 2, 29, 7, 13, 3, 31, 29, 5, 7, 2, 11, 31, 5, 3, 31, 2, 11, 37, 11, 2, 7, 5, 2, 3, 11, 47, 3, 5, 2, 7, 2, 5, 3, 37, 3, 7]
private lemma chunk353 : ∀ m : ℕ, m % 2 = 1 → 35351 ≤ m → m < 35451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 35351 wits353 (by omega) rfl
private def wits354 : List ℕ := [11, 2, 37, 7, 5, 3, 2, 2, 13, 11, 3, 3, 7, 2, 7, 11, 29, 3, 5, 5, 19, 7, 11, 13, 17, 5, 7, 7, 2, 79, 11, 29, 3, 7, 89, 109, 2, 2, 13, 17, 3, 3, 11, 2, 31, 13, 2, 3, 2, 2]
private lemma chunk354 : ∀ m : ℕ, m % 2 = 1 → 35451 ≤ m → m < 35551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 35451 wits354 (by omega) rfl
private def wits355 : List ℕ := [3, 2, 3, 3, 2, 3, 7, 7, 3, 61, 5, 5, 19, 5, 11, 79, 5, 2, 7, 2, 23, 3, 11, 3, 7, 19, 23, 61, 2, 2, 13, 2, 3, 3, 2, 3, 37, 7, 3, 7, 5, 2, 13, 5, 29, 3, 5, 17, 7, 7]
private lemma chunk355 : ∀ m : ℕ, m % 2 = 1 → 35551 ≤ m → m < 35651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 35551 wits355 (by omega) rfl
private def wits356 : List ℕ := [29, 7, 29, 5, 7, 11, 17, 67, 17, 17, 31, 7, 23, 13, 11, 11, 19, 11, 2, 19, 11, 2, 3, 13, 47, 3, 37, 11, 13, 17, 5, 73, 23, 5, 37, 13, 29, 19, 7, 17, 79, 7, 41, 43, 17, 29, 19, 2, 2, 19]
private lemma chunk356 : ∀ m : ℕ, m % 2 = 1 → 35651 ≤ m → m < 35751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 35651 wits356 (by omega) rfl
private def wits357 : List ℕ := [41, 3, 3, 23, 11, 79, 2, 11, 43, 2, 3, 79, 2, 3, 31, 13, 3, 7, 2, 41, 31, 5, 3, 127, 5, 23, 7, 29, 17, 7, 5, 2, 7, 2, 2, 3, 19, 2, 3, 19, 53, 3, 11, 5, 31, 5, 5, 31, 2, 5]
private lemma chunk357 : ∀ m : ℕ, m % 2 = 1 → 35751 ≤ m → m < 35851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 35751 wits357 (by omega) rfl
private def wits358 : List ℕ := [13, 2, 2, 7, 7, 3, 3, 7, 2, 37, 5, 53, 3, 5, 2, 19, 17, 2, 3, 11, 5, 3, 2, 11, 19, 13, 3, 13, 7, 5, 19, 2, 2, 43, 5, 3, 3, 7, 2, 67, 23, 17, 3, 5, 2, 13, 13, 17, 3, 2]
private lemma chunk358 : ∀ m : ℕ, m % 2 = 1 → 35851 ≤ m → m < 35951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 35851 wits358 (by omega) rfl
private def wits359 : List ℕ := [5, 7, 7, 3, 67, 19, 5, 73, 2, 47, 79, 5, 3, 31, 2, 23, 13, 2, 3, 7, 5, 2, 31, 53, 2, 3, 5, 17, 3, 2, 11, 79, 2, 3, 7, 11, 2, 7, 2, 2, 3, 2, 3, 3, 5, 3, 37, 31, 5, 7]
private lemma chunk359 : ∀ m : ℕ, m % 2 = 1 → 35951 ≤ m → m < 36051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 35951 wits359 (by omega) rfl
private def wits360 : List ℕ := [5, 2, 7, 5, 17, 3, 7, 11, 7, 7, 11, 7, 19, 2, 31, 11, 2, 3, 11, 2, 3, 7, 11, 3, 2, 5, 13, 11, 3, 67, 13, 2, 13, 7, 17, 3, 2, 2, 31, 7, 3, 3, 17, 5, 7, 13, 17, 19, 2, 5]
private lemma chunk360 : ∀ m : ℕ, m % 2 = 1 → 36051 ≤ m → m < 36151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 36051 wits360 (by omega) rfl
private def wits361 : List ℕ := [19, 2, 3, 73, 19, 3, 7, 7, 2, 19, 5, 17, 3, 2, 41, 31, 23, 3, 7, 19, 5, 7, 11, 11, 31, 5, 2, 79, 2, 17, 3, 13, 3, 7, 11, 23, 43, 2, 5, 37, 5, 2, 13, 83, 11, 3, 7, 2, 7, 5]
private lemma chunk361 : ∀ m : ℕ, m % 2 = 1 → 36151 ≤ m → m < 36251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 36151 wits361 (by omega) rfl
private def wits362 : List ℕ := [23, 3, 13, 2, 19, 19, 53, 3, 2, 5, 103, 7, 3, 43, 2, 5, 19, 2, 3, 19, 5, 2, 13, 7, 29, 3, 5, 11, 7, 2, 41, 13, 2, 3, 7, 13, 2, 7, 17, 2, 3, 5, 2, 3, 5, 29, 3, 13, 5, 7]
private lemma chunk362 : ∀ m : ℕ, m % 2 = 1 → 36251 ≤ m → m < 36351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 36251 wits362 (by omega) rfl
private def wits363 : List ℕ := [11, 5, 7, 2, 2, 19, 7, 3, 3, 2, 23, 13, 7, 3, 31, 5, 5, 31, 11, 2, 79, 5, 11, 3, 2, 11, 13, 2, 3, 7, 13, 3, 19, 13, 29, 19, 5, 23, 37, 5, 11, 37, 17, 41, 7, 11, 17, 7, 13, 2]
private lemma chunk363 : ∀ m : ℕ, m % 2 = 1 → 36351 ≤ m → m < 36451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 36351 wits363 (by omega) rfl
private def wits364 : List ℕ := [19, 23, 17, 3, 19, 11, 73, 19, 2, 67, 11, 2, 3, 11, 17, 3, 2, 2, 13, 2, 3, 3, 2, 3, 31, 29, 3, 19, 5, 2, 31, 2, 41, 3, 5, 3, 7, 7, 23, 7, 29, 5, 7, 5, 2, 19, 2, 2, 3, 7]
private lemma chunk364 : ∀ m : ℕ, m % 2 = 1 → 36451 ≤ m → m < 36551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 36451 wits364 (by omega) rfl
private def wits365 : List ℕ := [3, 3, 11, 2, 37, 11, 5, 3, 2, 5, 13, 13, 2, 13, 2, 5, 3, 7, 2, 31, 5, 17, 3, 7, 2, 13, 2, 17, 3, 17, 3, 43, 2, 11, 7, 19, 2, 19, 5, 11, 3, 13, 23, 31, 5, 23, 7, 2, 5, 19]
private lemma chunk365 : ∀ m : ℕ, m % 2 = 1 → 36551 ≤ m → m < 36651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 36551 wits365 (by omega) rfl
private def wits366 : List ℕ := [11, 2, 7, 23, 2, 3, 7, 17, 3, 2, 11, 67, 11, 3, 19, 19, 5, 7, 2, 29, 13, 2, 3, 43, 2, 3, 13, 29, 2, 7, 5, 2, 3, 5, 17, 3, 5, 2, 7, 2, 5, 3, 17, 2, 7, 11, 17, 3, 7, 5]
private lemma chunk366 : ∀ m : ℕ, m % 2 = 1 → 36651 ≤ m → m < 36751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 36651 wits366 (by omega) rfl
private def wits367 : List ℕ := [19, 5, 2, 13, 11, 5, 3, 2, 23, 7, 11, 3, 13, 2, 5, 13, 2, 3, 13, 5, 3, 37, 2, 2, 31, 5, 2, 3, 2, 2, 3, 13, 3, 3, 5, 5, 7, 2, 5, 19, 5, 3, 7, 2, 29, 43, 7, 3, 7, 2]
private lemma chunk367 : ∀ m : ℕ, m % 2 = 1 → 36751 ≤ m → m < 36851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 36751 wits367 (by omega) rfl
private def wits368 : List ℕ := [41, 13, 11, 3, 37, 5, 2, 7, 11, 11, 3, 2, 11, 7, 11, 3, 13, 13, 2, 7, 13, 2, 3, 5, 41, 3, 2, 23, 43, 11, 3, 7, 2, 2, 19, 11, 3, 3, 5, 2, 19, 7, 2, 3, 2, 5, 3, 2, 2, 37]
private lemma chunk368 : ∀ m : ℕ, m % 2 = 1 → 36851 ≤ m → m < 36951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 36851 wits368 (by omega) rfl
private def wits369 : List ℕ := [13, 3, 3, 7, 2, 13, 2, 11, 3, 5, 3, 19, 7, 23, 7, 13, 5, 7, 5, 2, 13, 17, 2, 3, 7, 11, 3, 13, 11, 19, 11, 2, 31, 11, 2, 3, 13, 29, 3, 2, 11, 13, 2, 2, 19, 23, 3, 3, 13, 17]
private lemma chunk369 : ∀ m : ℕ, m % 2 = 1 → 36951 ≤ m → m < 37051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 36951 wits369 (by omega) rfl
private def wits370 : List ℕ := [13, 5, 2, 31, 5, 5, 3, 2, 11, 7, 19, 2, 7, 2, 5, 3, 13, 3, 37, 5, 11, 43, 7, 5, 19, 5, 2, 7, 11, 11, 3, 2, 17, 7, 29, 3, 13, 13, 5, 37, 19, 2, 31, 5, 2, 3, 7, 11, 3, 11]
private lemma chunk370 : ∀ m : ℕ, m % 2 = 1 → 37051 ≤ m → m < 37151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 37051 wits370 (by omega) rfl
private def wits371 : List ℕ := [29, 7, 2, 5, 61, 13, 3, 13, 31, 47, 19, 7, 2, 31, 5, 23, 3, 11, 2, 67, 13, 17, 3, 2, 5, 13, 23, 2, 67, 19, 5, 3, 2, 2, 37, 5, 3, 3, 7, 5, 43, 2, 29, 7, 2, 3, 13, 7, 3, 19]
private lemma chunk371 : ∀ m : ℕ, m % 2 = 1 → 37151 ≤ m → m < 37251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 37151 wits371 (by omega) rfl
private def wits372 : List ℕ := [29, 17, 7, 5, 2, 31, 5, 59, 3, 2, 23, 7, 13, 3, 7, 23, 5, 13, 11, 2, 19, 2, 17, 3, 7, 3, 13, 11, 17, 7, 11, 5, 37, 5, 29, 13, 2, 2, 13, 2, 3, 3, 17, 2, 97, 11, 23, 3, 5, 5]
private lemma chunk372 : ∀ m : ℕ, m % 2 = 1 → 37251 ≤ m → m < 37351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 37251 wits372 (by omega) rfl
private def wits373 : List ℕ := [19, 2, 2, 13, 17, 3, 3, 7, 41, 7, 29, 2, 19, 2, 2, 3, 23, 2, 3, 17, 29, 3, 2, 5, 79, 5, 3, 19, 23, 5, 13, 2, 41, 7, 5, 3, 67, 2, 11, 19, 29, 3, 7, 5, 2, 13, 13, 11, 3, 5]
private lemma chunk373 : ∀ m : ℕ, m % 2 = 1 → 37351 ≤ m → m < 37451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 37351 wits373 (by omega) rfl
private def wits374 : List ℕ := [11, 7, 29, 2, 19, 13, 2, 3, 11, 59, 3, 13, 17, 37, 2, 5, 13, 11, 3, 19, 19, 17, 37, 7, 2, 13, 5, 2, 3, 2, 11, 3, 17, 2, 7, 19, 2, 3, 2, 5, 3, 2, 3, 61, 7, 3, 43, 2, 5, 7]
private lemma chunk374 : ∀ m : ℕ, m % 2 = 1 → 37451 ≤ m → m < 37551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 37451 wits374 (by omega) rfl
private def wits375 : List ℕ := [5, 2, 31, 5, 17, 3, 2, 2, 7, 5, 3, 3, 19, 2, 79, 11, 2, 3, 2, 2, 3, 7, 2, 3, 11, 5, 3, 2, 2, 31, 5, 3, 3, 7, 5, 13, 2, 11, 7, 5, 3, 13, 2, 11, 109, 13, 3, 7, 5, 2]
private lemma chunk375 : ∀ m : ℕ, m % 2 = 1 → 37551 ≤ m → m < 37651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 37551 wits375 (by omega) rfl
private def wits376 : List ℕ := [13, 13, 11, 3, 2, 11, 7, 2, 3, 19, 13, 2, 7, 11, 2, 3, 5, 17, 3, 5, 23, 13, 11, 5, 7, 19, 5, 7, 2, 2, 13, 7, 2, 3, 7, 11, 3, 17, 17, 79, 5, 2, 67, 11, 5, 3, 17, 11, 7, 7]
private lemma chunk376 : ∀ m : ℕ, m % 2 = 1 → 37651 ≤ m → m < 37751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 37651 wits376 (by omega) rfl
private def wits377 : List ℕ := [11, 13, 7, 5, 19, 13, 2, 31, 13, 17, 3, 7, 23, 31, 11, 11, 73, 17, 5, 37, 23, 17, 13, 2, 2, 19, 7, 3, 3, 19, 29, 37, 2, 23, 31, 5, 3, 37, 2, 2, 79, 23, 3, 3, 5, 23, 19, 19, 2, 61]
private lemma chunk377 : ∀ m : ℕ, m % 2 = 1 → 37751 ≤ m → m < 37851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 37751 wits377 (by omega) rfl
private def wits378 : List ℕ := [5, 5, 3, 37, 47, 43, 2, 29, 7, 2, 3, 43, 23, 2, 139, 29, 17, 3, 2, 29, 31, 5, 2, 31, 11, 5, 3, 2, 41, 7, 5, 2, 13, 7, 5, 3, 2, 29, 7, 5, 3, 19, 7, 5, 31, 11, 47, 7, 5, 11]
private lemma chunk378 : ∀ m : ℕ, m % 2 = 1 → 37851 ≤ m → m < 37951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 37851 wits378 (by omega) rfl
private def wits379 : List ℕ := [13, 7, 47, 13, 11, 41, 7, 13, 2, 79, 41, 2, 3, 11, 2, 3, 2, 11, 3, 17, 3, 13, 11, 5, 19, 13, 2, 19, 2, 2, 3, 2, 3, 3, 7, 3, 7, 17, 2, 31, 5, 5, 3, 5, 11, 19, 7, 11, 7, 7]
private lemma chunk379 : ∀ m : ℕ, m % 2 = 1 → 37951 ≤ m → m < 38051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 37951 wits379 (by omega) rfl
private def wits380 : List ℕ := [5, 7, 2, 53, 19, 13, 2, 67, 7, 2, 3, 23, 11, 3, 5, 11, 67, 2, 5, 97, 13, 3, 7, 13, 2, 13, 7, 59, 3, 5, 29, 73, 13, 53, 19, 29, 5, 7, 11, 2, 61, 17, 2, 3, 7, 11, 3, 19, 17, 19]
private lemma chunk380 : ∀ m : ℕ, m % 2 = 1 → 38051 ≤ m → m < 38151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 38051 wits380 (by omega) rfl
private def wits381 : List ℕ := [13, 5, 31, 11, 5, 79, 19, 2, 37, 2, 11, 3, 7, 3, 61, 23, 2, 37, 13, 5, 3, 2, 23, 43, 2, 3, 37, 2, 3, 7, 31, 2, 31, 2, 17, 3, 5, 3, 67, 5, 23, 7, 2, 5, 7, 5, 3, 7, 2, 17]
private lemma chunk381 : ∀ m : ℕ, m % 2 = 1 → 38151 ≤ m → m < 38251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 38151 wits381 (by omega) rfl
private def wits382 : List ℕ := [43, 2, 2, 7, 5, 3, 3, 11, 23, 61, 5, 47, 7, 2, 5, 13, 37, 3, 7, 2, 41, 7, 7, 2, 61, 5, 2, 3, 11, 101, 3, 5, 2, 7, 2, 5, 3, 11, 3, 7, 31, 2, 13, 2, 5, 3, 2, 2, 67, 2]
private lemma chunk382 : ∀ m : ℕ, m % 2 = 1 → 38251 ≤ m → m < 38351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 38251 wits382 (by omega) rfl
private def wits383 : List ℕ := [3, 3, 7, 3, 7, 5, 47, 13, 2, 5, 19, 5, 3, 7, 37, 23, 7, 7, 2, 7, 5, 2, 3, 17, 29, 3, 13, 11, 7, 2, 5, 19, 11, 3, 97, 11, 17, 13, 7, 29, 13, 5, 17, 13, 11, 41, 67, 23, 2, 7]
private lemma chunk383 : ∀ m : ℕ, m % 2 = 1 → 38351 ≤ m → m < 38451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 38351 wits383 (by omega) rfl
private def wits384 : List ℕ := [19, 17, 3, 17, 11, 109, 2, 2, 31, 2, 3, 3, 2, 2, 19, 11, 3, 3, 5, 5, 73, 5, 41, 13, 5, 5, 7, 7, 17, 7, 23, 17, 7, 2, 11, 31, 19, 3, 37, 17, 29, 37, 11, 11, 79, 5, 47, 19, 11, 11]
private lemma chunk384 : ∀ m : ℕ, m % 2 = 1 → 38451 ≤ m → m < 38551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 38451 wits384 (by omega) rfl
private def wits385 : List ℕ := [13, 13, 23, 7, 2, 23, 13, 13, 3, 31, 61, 2, 31, 2, 71, 3, 2, 2, 97, 11, 3, 3, 17, 5, 7, 5, 29, 13, 5, 2, 19, 7, 23, 3, 2, 53, 7, 2, 2, 37, 11, 3, 3, 17, 59, 31, 5, 2, 13, 5]
private lemma chunk385 : ∀ m : ℕ, m % 2 = 1 → 38551 ≤ m → m < 38651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 38551 wits385 (by omega) rfl
private def wits386 : List ℕ := [5, 3, 2, 11, 7, 13, 3, 7, 2, 2, 13, 13, 3, 3, 5, 11, 97, 2, 2, 37, 5, 2, 3, 11, 11, 3, 17, 17, 7, 2, 5, 13, 2, 3, 19, 19, 2, 7, 2, 2, 3, 5, 3, 3, 2, 11, 13, 2, 3, 7]
private lemma chunk386 : ∀ m : ℕ, m % 2 = 1 → 38651 ≤ m → m < 38751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 38651 wits386 (by omega) rfl
private def wits387 : List ℕ := [5, 2, 7, 11, 11, 3, 2, 2, 7, 5, 3, 3, 13, 5, 7, 11, 2, 7, 5, 5, 3, 7, 11, 13, 2, 11, 7, 7, 2, 31, 11, 17, 3, 11, 2, 19, 5, 11, 3, 17, 5, 13, 11, 2, 7, 13, 5, 3, 7, 2]
private lemma chunk387 : ∀ m : ℕ, m % 2 = 1 → 38751 ≤ m → m < 38851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 38751 wits387 (by omega) rfl
private def wits388 : List ℕ := [13, 13, 2, 3, 7, 5, 3, 17, 2, 67, 11, 5, 3, 2, 5, 19, 2, 3, 13, 2, 3, 79, 7, 3, 19, 5, 17, 37, 2, 11, 43, 5, 3, 7, 2, 11, 7, 13, 3, 7, 5, 2, 19, 2, 2, 3, 5, 3, 3, 2]
private lemma chunk388 : ∀ m : ℕ, m % 2 = 1 → 38851 ≤ m → m < 38951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 38851 wits388 (by omega) rfl
private def wits389 : List ℕ := [23, 43, 11, 3, 7, 5, 5, 13, 23, 2, 13, 5, 2, 3, 7, 29, 3, 19, 2, 7, 11, 2, 3, 17, 5, 3, 17, 11, 13, 2, 5, 19, 7, 3, 19, 11, 23, 13, 7, 47, 31, 5, 2, 13, 2, 11, 3, 23, 3, 7]
private lemma chunk389 : ∀ m : ℕ, m % 2 = 1 → 38951 ≤ m → m < 39051 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 38951 wits389 (by omega) rfl
private def wits390 : List ℕ := [23, 17, 19, 2, 2, 103, 2, 3, 3, 17, 3, 19, 7, 41, 7, 5, 5, 19, 5, 17, 43, 29, 2, 7, 7, 23, 3, 2, 11, 31, 11, 2, 31, 23, 2, 3, 2, 47, 3, 2, 3, 79, 2, 3, 31, 59, 3, 7, 5, 2]
private lemma chunk390 : ∀ m : ℕ, m % 2 = 1 → 39051 ≤ m → m < 39151 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 39051 wits390 (by omega) rfl
private def wits391 : List ℕ := [13, 5, 2, 3, 5, 23, 3, 29, 11, 7, 19, 2, 7, 2, 2, 3, 13, 3, 3, 7, 11, 13, 7, 2, 19, 5, 5, 3, 2, 29, 13, 7, 2, 7, 7, 5, 3, 2, 11, 37, 5, 2, 43, 7, 5, 3, 2, 2, 7, 2]
private lemma chunk391 : ∀ m : ℕ, m % 2 = 1 → 39151 ≤ m → m < 39251 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 39151 wits391 (by omega) rfl
private def wits392 : List ℕ := [3, 3, 2, 2, 19, 13, 3, 3, 2, 5, 19, 5, 3, 43, 5, 5, 7, 7, 11, 7, 5, 17, 7, 7, 17, 79, 13, 11, 7, 2, 29, 13, 11, 2, 37, 11, 23, 3, 11, 2, 13, 2, 17, 3, 2, 3, 13, 13, 3, 7]
private lemma chunk392 : ∀ m : ℕ, m % 2 = 1 → 39251 ≤ m → m < 39351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 39251 wits392 (by omega) rfl
private def wits393 : List ℕ := [19, 5, 13, 2, 2, 19, 5, 3, 3, 7, 29, 7, 2, 17, 7, 5, 2, 19, 2, 2, 3, 19, 3, 3, 2, 11, 19, 11, 3, 31, 5, 2, 7, 13, 47, 3, 5, 2, 7, 7, 11, 3, 2, 5, 7, 29, 3, 13, 11, 5]
private lemma chunk393 : ∀ m : ℕ, m % 2 = 1 → 39351 ≤ m → m < 39451 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 39351 wits393 (by omega) rfl
private def wits394 : List ℕ := [43, 7, 2, 31, 2, 11, 3, 7, 2, 19, 11, 29, 3, 2, 5, 31, 5, 3, 13, 31, 5, 19, 7, 11, 7, 5, 17, 37, 7, 17, 19, 13, 2, 7, 2, 53, 3, 2, 2, 37, 11, 3, 3, 2, 5, 31, 5, 3, 13, 5]
private lemma chunk394 : ∀ m : ℕ, m % 2 = 1 → 39451 ≤ m → m < 39551 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 39451 wits394 (by omega) rfl
private def wits395 : List ℕ := [5, 43, 7, 2, 7, 5, 53, 3, 2, 41, 19, 29, 3, 7, 2, 5, 43, 2, 3, 31, 5, 3, 19, 2, 11, 61, 5, 3, 7, 5, 59, 13, 13, 47, 7, 5, 2, 7, 23, 11, 3, 53, 2, 7, 2, 29, 3, 13, 2, 61]
private lemma chunk395 : ∀ m : ℕ, m % 2 = 1 → 39551 ≤ m → m < 39651 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 39551 wits395 (by omega) rfl
private def wits396 : List ℕ := [11, 53, 3, 11, 5, 19, 5, 53, 13, 11, 5, 13, 2, 17, 7, 59, 2, 13, 2, 47, 3, 19, 2, 61, 5, 41, 3, 17, 5, 31, 5, 59, 7, 17, 2, 19, 7, 2, 3, 61, 29, 3, 2, 41, 37, 29, 2, 67, 11, 2]
private lemma chunk396 : ∀ m : ℕ, m % 2 = 1 → 39651 ≤ m → m < 39751 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 39651 wits396 (by omega) rfl
private def wits397 : List ℕ := [3, 23, 11, 3, 5, 83, 13, 2, 5, 31, 13, 3, 7, 2, 41, 61, 7, 2, 43, 5, 11, 3, 2, 11, 31, 5, 3, 7, 2, 5, 19, 13, 2, 7, 5, 11, 3, 7, 41, 31, 5, 53, 7, 2, 5, 79, 2, 2, 7, 11]
private lemma chunk397 : ∀ m : ℕ, m % 2 = 1 → 39751 ≤ m → m < 39851 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 39751 wits397 (by omega) rfl
private def wits398 : List ℕ := [3, 3, 2, 2, 37, 5, 2, 3, 5, 5, 3, 2, 47, 7, 2, 3, 7, 2, 3, 97, 29, 2, 7, 5, 2, 3, 2, 17, 3, 5, 3, 7, 11, 2, 7, 19, 5, 3, 5, 11, 13, 7, 11, 97, 7, 5, 7, 2, 41, 61]
private lemma chunk398 : ∀ m : ℕ, m % 2 = 1 → 39851 ≤ m → m < 39951 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 39851 wits398 (by omega) rfl
private def wits399 : List ℕ := [11, 2, 37, 7, 29, 3, 17, 11, 13, 2, 11, 13, 11, 3, 19, 13, 17, 7, 2, 11, 13, 5, 2, 31, 2, 29]
private lemma chunk399 : ∀ m : ℕ, m % 2 = 1 → 39951 ≤ m → m < 40003 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q :=
  checkOddWits_sound 39951 wits399 (by omega) rfl

theorem OMA.solution : OMA.R_oeis_a223175_R1.H1 := by
  intro m hodd h17 h25 h49 hhi
  have hm_odd : m % 2 = 1 := Nat.odd_iff.mp hodd
  if h51 : m < 51 then
    have hsm : m = 19 ∨ m = 21 ∨ m = 23 ∨ m = 27 ∨ m = 29 ∨ m = 31 ∨ m = 33 ∨ m = 35 ∨ m = 37 ∨ m = 39 ∨ m = 41 ∨ m = 43 ∨ m = 45 ∨ m = 47 := by omega
    rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, 2, by norm_num, by norm_num, rfl⟩
    · exact ⟨5, 2, by norm_num, by norm_num, rfl⟩
    · exact ⟨7, 2, by norm_num, by norm_num, rfl⟩
    · exact ⟨11, 2, by norm_num, by norm_num, rfl⟩
    · exact ⟨13, 2, by norm_num, by norm_num, rfl⟩
    · exact ⟨7, 3, by norm_num, by norm_num, rfl⟩
    · exact ⟨17, 2, by norm_num, by norm_num, rfl⟩
    · exact ⟨19, 2, by norm_num, by norm_num, rfl⟩
    · exact ⟨13, 3, by norm_num, by norm_num, rfl⟩
    · exact ⟨23, 2, by norm_num, by norm_num, rfl⟩
    · exact ⟨17, 3, by norm_num, by norm_num, rfl⟩
    · exact ⟨19, 3, by norm_num, by norm_num, rfl⟩
    · exact ⟨29, 2, by norm_num, by norm_num, rfl⟩
    · exact ⟨31, 2, by norm_num, by norm_num, rfl⟩
  else
    if hb1 : m < 20051 then
      if hb2 : m < 10051 then
        if hb3 : m < 5051 then
          if hb4 : m < 2551 then
            if hb5 : m < 1351 then
              if hb6 : m < 751 then
                if hb7 : m < 451 then
                  if hb8 : m < 251 then
                    if hb9 : m < 151 then
                      exact chunk0 m hm_odd (by omega) (by omega)
                    else
                      exact chunk1 m hm_odd (by omega) (by omega)
                  else
                    if hb10 : m < 351 then
                      exact chunk2 m hm_odd (by omega) (by omega)
                    else
                      exact chunk3 m hm_odd (by omega) (by omega)
                else
                  if hb11 : m < 651 then
                    if hb12 : m < 551 then
                      exact chunk4 m hm_odd (by omega) (by omega)
                    else
                      exact chunk5 m hm_odd (by omega) (by omega)
                  else
                    exact chunk6 m hm_odd (by omega) (by omega)
              else
                if hb13 : m < 1051 then
                  if hb14 : m < 951 then
                    if hb15 : m < 851 then
                      exact chunk7 m hm_odd (by omega) (by omega)
                    else
                      exact chunk8 m hm_odd (by omega) (by omega)
                  else
                    exact chunk9 m hm_odd (by omega) (by omega)
                else
                  if hb16 : m < 1251 then
                    if hb17 : m < 1151 then
                      exact chunk10 m hm_odd (by omega) (by omega)
                    else
                      exact chunk11 m hm_odd (by omega) (by omega)
                  else
                    exact chunk12 m hm_odd (by omega) (by omega)
            else
              if hb18 : m < 1951 then
                if hb19 : m < 1651 then
                  if hb20 : m < 1551 then
                    if hb21 : m < 1451 then
                      exact chunk13 m hm_odd (by omega) (by omega)
                    else
                      exact chunk14 m hm_odd (by omega) (by omega)
                  else
                    exact chunk15 m hm_odd (by omega) (by omega)
                else
                  if hb22 : m < 1851 then
                    if hb23 : m < 1751 then
                      exact chunk16 m hm_odd (by omega) (by omega)
                    else
                      exact chunk17 m hm_odd (by omega) (by omega)
                  else
                    exact chunk18 m hm_odd (by omega) (by omega)
              else
                if hb24 : m < 2251 then
                  if hb25 : m < 2151 then
                    if hb26 : m < 2051 then
                      exact chunk19 m hm_odd (by omega) (by omega)
                    else
                      exact chunk20 m hm_odd (by omega) (by omega)
                  else
                    exact chunk21 m hm_odd (by omega) (by omega)
                else
                  if hb27 : m < 2451 then
                    if hb28 : m < 2351 then
                      exact chunk22 m hm_odd (by omega) (by omega)
                    else
                      exact chunk23 m hm_odd (by omega) (by omega)
                  else
                    exact chunk24 m hm_odd (by omega) (by omega)
          else
            if hb29 : m < 3851 then
              if hb30 : m < 3251 then
                if hb31 : m < 2951 then
                  if hb32 : m < 2751 then
                    if hb33 : m < 2651 then
                      exact chunk25 m hm_odd (by omega) (by omega)
                    else
                      exact chunk26 m hm_odd (by omega) (by omega)
                  else
                    if hb34 : m < 2851 then
                      exact chunk27 m hm_odd (by omega) (by omega)
                    else
                      exact chunk28 m hm_odd (by omega) (by omega)
                else
                  if hb35 : m < 3151 then
                    if hb36 : m < 3051 then
                      exact chunk29 m hm_odd (by omega) (by omega)
                    else
                      exact chunk30 m hm_odd (by omega) (by omega)
                  else
                    exact chunk31 m hm_odd (by omega) (by omega)
              else
                if hb37 : m < 3551 then
                  if hb38 : m < 3451 then
                    if hb39 : m < 3351 then
                      exact chunk32 m hm_odd (by omega) (by omega)
                    else
                      exact chunk33 m hm_odd (by omega) (by omega)
                  else
                    exact chunk34 m hm_odd (by omega) (by omega)
                else
                  if hb40 : m < 3751 then
                    if hb41 : m < 3651 then
                      exact chunk35 m hm_odd (by omega) (by omega)
                    else
                      exact chunk36 m hm_odd (by omega) (by omega)
                  else
                    exact chunk37 m hm_odd (by omega) (by omega)
            else
              if hb42 : m < 4451 then
                if hb43 : m < 4151 then
                  if hb44 : m < 4051 then
                    if hb45 : m < 3951 then
                      exact chunk38 m hm_odd (by omega) (by omega)
                    else
                      exact chunk39 m hm_odd (by omega) (by omega)
                  else
                    exact chunk40 m hm_odd (by omega) (by omega)
                else
                  if hb46 : m < 4351 then
                    if hb47 : m < 4251 then
                      exact chunk41 m hm_odd (by omega) (by omega)
                    else
                      exact chunk42 m hm_odd (by omega) (by omega)
                  else
                    exact chunk43 m hm_odd (by omega) (by omega)
              else
                if hb48 : m < 4751 then
                  if hb49 : m < 4651 then
                    if hb50 : m < 4551 then
                      exact chunk44 m hm_odd (by omega) (by omega)
                    else
                      exact chunk45 m hm_odd (by omega) (by omega)
                  else
                    exact chunk46 m hm_odd (by omega) (by omega)
                else
                  if hb51 : m < 4951 then
                    if hb52 : m < 4851 then
                      exact chunk47 m hm_odd (by omega) (by omega)
                    else
                      exact chunk48 m hm_odd (by omega) (by omega)
                  else
                    exact chunk49 m hm_odd (by omega) (by omega)
        else
          if hb53 : m < 7551 then
            if hb54 : m < 6351 then
              if hb55 : m < 5751 then
                if hb56 : m < 5451 then
                  if hb57 : m < 5251 then
                    if hb58 : m < 5151 then
                      exact chunk50 m hm_odd (by omega) (by omega)
                    else
                      exact chunk51 m hm_odd (by omega) (by omega)
                  else
                    if hb59 : m < 5351 then
                      exact chunk52 m hm_odd (by omega) (by omega)
                    else
                      exact chunk53 m hm_odd (by omega) (by omega)
                else
                  if hb60 : m < 5651 then
                    if hb61 : m < 5551 then
                      exact chunk54 m hm_odd (by omega) (by omega)
                    else
                      exact chunk55 m hm_odd (by omega) (by omega)
                  else
                    exact chunk56 m hm_odd (by omega) (by omega)
              else
                if hb62 : m < 6051 then
                  if hb63 : m < 5951 then
                    if hb64 : m < 5851 then
                      exact chunk57 m hm_odd (by omega) (by omega)
                    else
                      exact chunk58 m hm_odd (by omega) (by omega)
                  else
                    exact chunk59 m hm_odd (by omega) (by omega)
                else
                  if hb65 : m < 6251 then
                    if hb66 : m < 6151 then
                      exact chunk60 m hm_odd (by omega) (by omega)
                    else
                      exact chunk61 m hm_odd (by omega) (by omega)
                  else
                    exact chunk62 m hm_odd (by omega) (by omega)
            else
              if hb67 : m < 6951 then
                if hb68 : m < 6651 then
                  if hb69 : m < 6551 then
                    if hb70 : m < 6451 then
                      exact chunk63 m hm_odd (by omega) (by omega)
                    else
                      exact chunk64 m hm_odd (by omega) (by omega)
                  else
                    exact chunk65 m hm_odd (by omega) (by omega)
                else
                  if hb71 : m < 6851 then
                    if hb72 : m < 6751 then
                      exact chunk66 m hm_odd (by omega) (by omega)
                    else
                      exact chunk67 m hm_odd (by omega) (by omega)
                  else
                    exact chunk68 m hm_odd (by omega) (by omega)
              else
                if hb73 : m < 7251 then
                  if hb74 : m < 7151 then
                    if hb75 : m < 7051 then
                      exact chunk69 m hm_odd (by omega) (by omega)
                    else
                      exact chunk70 m hm_odd (by omega) (by omega)
                  else
                    exact chunk71 m hm_odd (by omega) (by omega)
                else
                  if hb76 : m < 7451 then
                    if hb77 : m < 7351 then
                      exact chunk72 m hm_odd (by omega) (by omega)
                    else
                      exact chunk73 m hm_odd (by omega) (by omega)
                  else
                    exact chunk74 m hm_odd (by omega) (by omega)
          else
            if hb78 : m < 8851 then
              if hb79 : m < 8251 then
                if hb80 : m < 7951 then
                  if hb81 : m < 7751 then
                    if hb82 : m < 7651 then
                      exact chunk75 m hm_odd (by omega) (by omega)
                    else
                      exact chunk76 m hm_odd (by omega) (by omega)
                  else
                    if hb83 : m < 7851 then
                      exact chunk77 m hm_odd (by omega) (by omega)
                    else
                      exact chunk78 m hm_odd (by omega) (by omega)
                else
                  if hb84 : m < 8151 then
                    if hb85 : m < 8051 then
                      exact chunk79 m hm_odd (by omega) (by omega)
                    else
                      exact chunk80 m hm_odd (by omega) (by omega)
                  else
                    exact chunk81 m hm_odd (by omega) (by omega)
              else
                if hb86 : m < 8551 then
                  if hb87 : m < 8451 then
                    if hb88 : m < 8351 then
                      exact chunk82 m hm_odd (by omega) (by omega)
                    else
                      exact chunk83 m hm_odd (by omega) (by omega)
                  else
                    exact chunk84 m hm_odd (by omega) (by omega)
                else
                  if hb89 : m < 8751 then
                    if hb90 : m < 8651 then
                      exact chunk85 m hm_odd (by omega) (by omega)
                    else
                      exact chunk86 m hm_odd (by omega) (by omega)
                  else
                    exact chunk87 m hm_odd (by omega) (by omega)
            else
              if hb91 : m < 9451 then
                if hb92 : m < 9151 then
                  if hb93 : m < 9051 then
                    if hb94 : m < 8951 then
                      exact chunk88 m hm_odd (by omega) (by omega)
                    else
                      exact chunk89 m hm_odd (by omega) (by omega)
                  else
                    exact chunk90 m hm_odd (by omega) (by omega)
                else
                  if hb95 : m < 9351 then
                    if hb96 : m < 9251 then
                      exact chunk91 m hm_odd (by omega) (by omega)
                    else
                      exact chunk92 m hm_odd (by omega) (by omega)
                  else
                    exact chunk93 m hm_odd (by omega) (by omega)
              else
                if hb97 : m < 9751 then
                  if hb98 : m < 9651 then
                    if hb99 : m < 9551 then
                      exact chunk94 m hm_odd (by omega) (by omega)
                    else
                      exact chunk95 m hm_odd (by omega) (by omega)
                  else
                    exact chunk96 m hm_odd (by omega) (by omega)
                else
                  if hb100 : m < 9951 then
                    if hb101 : m < 9851 then
                      exact chunk97 m hm_odd (by omega) (by omega)
                    else
                      exact chunk98 m hm_odd (by omega) (by omega)
                  else
                    exact chunk99 m hm_odd (by omega) (by omega)
      else
        if hb102 : m < 15051 then
          if hb103 : m < 12551 then
            if hb104 : m < 11351 then
              if hb105 : m < 10751 then
                if hb106 : m < 10451 then
                  if hb107 : m < 10251 then
                    if hb108 : m < 10151 then
                      exact chunk100 m hm_odd (by omega) (by omega)
                    else
                      exact chunk101 m hm_odd (by omega) (by omega)
                  else
                    if hb109 : m < 10351 then
                      exact chunk102 m hm_odd (by omega) (by omega)
                    else
                      exact chunk103 m hm_odd (by omega) (by omega)
                else
                  if hb110 : m < 10651 then
                    if hb111 : m < 10551 then
                      exact chunk104 m hm_odd (by omega) (by omega)
                    else
                      exact chunk105 m hm_odd (by omega) (by omega)
                  else
                    exact chunk106 m hm_odd (by omega) (by omega)
              else
                if hb112 : m < 11051 then
                  if hb113 : m < 10951 then
                    if hb114 : m < 10851 then
                      exact chunk107 m hm_odd (by omega) (by omega)
                    else
                      exact chunk108 m hm_odd (by omega) (by omega)
                  else
                    exact chunk109 m hm_odd (by omega) (by omega)
                else
                  if hb115 : m < 11251 then
                    if hb116 : m < 11151 then
                      exact chunk110 m hm_odd (by omega) (by omega)
                    else
                      exact chunk111 m hm_odd (by omega) (by omega)
                  else
                    exact chunk112 m hm_odd (by omega) (by omega)
            else
              if hb117 : m < 11951 then
                if hb118 : m < 11651 then
                  if hb119 : m < 11551 then
                    if hb120 : m < 11451 then
                      exact chunk113 m hm_odd (by omega) (by omega)
                    else
                      exact chunk114 m hm_odd (by omega) (by omega)
                  else
                    exact chunk115 m hm_odd (by omega) (by omega)
                else
                  if hb121 : m < 11851 then
                    if hb122 : m < 11751 then
                      exact chunk116 m hm_odd (by omega) (by omega)
                    else
                      exact chunk117 m hm_odd (by omega) (by omega)
                  else
                    exact chunk118 m hm_odd (by omega) (by omega)
              else
                if hb123 : m < 12251 then
                  if hb124 : m < 12151 then
                    if hb125 : m < 12051 then
                      exact chunk119 m hm_odd (by omega) (by omega)
                    else
                      exact chunk120 m hm_odd (by omega) (by omega)
                  else
                    exact chunk121 m hm_odd (by omega) (by omega)
                else
                  if hb126 : m < 12451 then
                    if hb127 : m < 12351 then
                      exact chunk122 m hm_odd (by omega) (by omega)
                    else
                      exact chunk123 m hm_odd (by omega) (by omega)
                  else
                    exact chunk124 m hm_odd (by omega) (by omega)
          else
            if hb128 : m < 13851 then
              if hb129 : m < 13251 then
                if hb130 : m < 12951 then
                  if hb131 : m < 12751 then
                    if hb132 : m < 12651 then
                      exact chunk125 m hm_odd (by omega) (by omega)
                    else
                      exact chunk126 m hm_odd (by omega) (by omega)
                  else
                    if hb133 : m < 12851 then
                      exact chunk127 m hm_odd (by omega) (by omega)
                    else
                      exact chunk128 m hm_odd (by omega) (by omega)
                else
                  if hb134 : m < 13151 then
                    if hb135 : m < 13051 then
                      exact chunk129 m hm_odd (by omega) (by omega)
                    else
                      exact chunk130 m hm_odd (by omega) (by omega)
                  else
                    exact chunk131 m hm_odd (by omega) (by omega)
              else
                if hb136 : m < 13551 then
                  if hb137 : m < 13451 then
                    if hb138 : m < 13351 then
                      exact chunk132 m hm_odd (by omega) (by omega)
                    else
                      exact chunk133 m hm_odd (by omega) (by omega)
                  else
                    exact chunk134 m hm_odd (by omega) (by omega)
                else
                  if hb139 : m < 13751 then
                    if hb140 : m < 13651 then
                      exact chunk135 m hm_odd (by omega) (by omega)
                    else
                      exact chunk136 m hm_odd (by omega) (by omega)
                  else
                    exact chunk137 m hm_odd (by omega) (by omega)
            else
              if hb141 : m < 14451 then
                if hb142 : m < 14151 then
                  if hb143 : m < 14051 then
                    if hb144 : m < 13951 then
                      exact chunk138 m hm_odd (by omega) (by omega)
                    else
                      exact chunk139 m hm_odd (by omega) (by omega)
                  else
                    exact chunk140 m hm_odd (by omega) (by omega)
                else
                  if hb145 : m < 14351 then
                    if hb146 : m < 14251 then
                      exact chunk141 m hm_odd (by omega) (by omega)
                    else
                      exact chunk142 m hm_odd (by omega) (by omega)
                  else
                    exact chunk143 m hm_odd (by omega) (by omega)
              else
                if hb147 : m < 14751 then
                  if hb148 : m < 14651 then
                    if hb149 : m < 14551 then
                      exact chunk144 m hm_odd (by omega) (by omega)
                    else
                      exact chunk145 m hm_odd (by omega) (by omega)
                  else
                    exact chunk146 m hm_odd (by omega) (by omega)
                else
                  if hb150 : m < 14951 then
                    if hb151 : m < 14851 then
                      exact chunk147 m hm_odd (by omega) (by omega)
                    else
                      exact chunk148 m hm_odd (by omega) (by omega)
                  else
                    exact chunk149 m hm_odd (by omega) (by omega)
        else
          if hb152 : m < 17551 then
            if hb153 : m < 16351 then
              if hb154 : m < 15751 then
                if hb155 : m < 15451 then
                  if hb156 : m < 15251 then
                    if hb157 : m < 15151 then
                      exact chunk150 m hm_odd (by omega) (by omega)
                    else
                      exact chunk151 m hm_odd (by omega) (by omega)
                  else
                    if hb158 : m < 15351 then
                      exact chunk152 m hm_odd (by omega) (by omega)
                    else
                      exact chunk153 m hm_odd (by omega) (by omega)
                else
                  if hb159 : m < 15651 then
                    if hb160 : m < 15551 then
                      exact chunk154 m hm_odd (by omega) (by omega)
                    else
                      exact chunk155 m hm_odd (by omega) (by omega)
                  else
                    exact chunk156 m hm_odd (by omega) (by omega)
              else
                if hb161 : m < 16051 then
                  if hb162 : m < 15951 then
                    if hb163 : m < 15851 then
                      exact chunk157 m hm_odd (by omega) (by omega)
                    else
                      exact chunk158 m hm_odd (by omega) (by omega)
                  else
                    exact chunk159 m hm_odd (by omega) (by omega)
                else
                  if hb164 : m < 16251 then
                    if hb165 : m < 16151 then
                      exact chunk160 m hm_odd (by omega) (by omega)
                    else
                      exact chunk161 m hm_odd (by omega) (by omega)
                  else
                    exact chunk162 m hm_odd (by omega) (by omega)
            else
              if hb166 : m < 16951 then
                if hb167 : m < 16651 then
                  if hb168 : m < 16551 then
                    if hb169 : m < 16451 then
                      exact chunk163 m hm_odd (by omega) (by omega)
                    else
                      exact chunk164 m hm_odd (by omega) (by omega)
                  else
                    exact chunk165 m hm_odd (by omega) (by omega)
                else
                  if hb170 : m < 16851 then
                    if hb171 : m < 16751 then
                      exact chunk166 m hm_odd (by omega) (by omega)
                    else
                      exact chunk167 m hm_odd (by omega) (by omega)
                  else
                    exact chunk168 m hm_odd (by omega) (by omega)
              else
                if hb172 : m < 17251 then
                  if hb173 : m < 17151 then
                    if hb174 : m < 17051 then
                      exact chunk169 m hm_odd (by omega) (by omega)
                    else
                      exact chunk170 m hm_odd (by omega) (by omega)
                  else
                    exact chunk171 m hm_odd (by omega) (by omega)
                else
                  if hb175 : m < 17451 then
                    if hb176 : m < 17351 then
                      exact chunk172 m hm_odd (by omega) (by omega)
                    else
                      exact chunk173 m hm_odd (by omega) (by omega)
                  else
                    exact chunk174 m hm_odd (by omega) (by omega)
          else
            if hb177 : m < 18851 then
              if hb178 : m < 18251 then
                if hb179 : m < 17951 then
                  if hb180 : m < 17751 then
                    if hb181 : m < 17651 then
                      exact chunk175 m hm_odd (by omega) (by omega)
                    else
                      exact chunk176 m hm_odd (by omega) (by omega)
                  else
                    if hb182 : m < 17851 then
                      exact chunk177 m hm_odd (by omega) (by omega)
                    else
                      exact chunk178 m hm_odd (by omega) (by omega)
                else
                  if hb183 : m < 18151 then
                    if hb184 : m < 18051 then
                      exact chunk179 m hm_odd (by omega) (by omega)
                    else
                      exact chunk180 m hm_odd (by omega) (by omega)
                  else
                    exact chunk181 m hm_odd (by omega) (by omega)
              else
                if hb185 : m < 18551 then
                  if hb186 : m < 18451 then
                    if hb187 : m < 18351 then
                      exact chunk182 m hm_odd (by omega) (by omega)
                    else
                      exact chunk183 m hm_odd (by omega) (by omega)
                  else
                    exact chunk184 m hm_odd (by omega) (by omega)
                else
                  if hb188 : m < 18751 then
                    if hb189 : m < 18651 then
                      exact chunk185 m hm_odd (by omega) (by omega)
                    else
                      exact chunk186 m hm_odd (by omega) (by omega)
                  else
                    exact chunk187 m hm_odd (by omega) (by omega)
            else
              if hb190 : m < 19451 then
                if hb191 : m < 19151 then
                  if hb192 : m < 19051 then
                    if hb193 : m < 18951 then
                      exact chunk188 m hm_odd (by omega) (by omega)
                    else
                      exact chunk189 m hm_odd (by omega) (by omega)
                  else
                    exact chunk190 m hm_odd (by omega) (by omega)
                else
                  if hb194 : m < 19351 then
                    if hb195 : m < 19251 then
                      exact chunk191 m hm_odd (by omega) (by omega)
                    else
                      exact chunk192 m hm_odd (by omega) (by omega)
                  else
                    exact chunk193 m hm_odd (by omega) (by omega)
              else
                if hb196 : m < 19751 then
                  if hb197 : m < 19651 then
                    if hb198 : m < 19551 then
                      exact chunk194 m hm_odd (by omega) (by omega)
                    else
                      exact chunk195 m hm_odd (by omega) (by omega)
                  else
                    exact chunk196 m hm_odd (by omega) (by omega)
                else
                  if hb199 : m < 19951 then
                    if hb200 : m < 19851 then
                      exact chunk197 m hm_odd (by omega) (by omega)
                    else
                      exact chunk198 m hm_odd (by omega) (by omega)
                  else
                    exact chunk199 m hm_odd (by omega) (by omega)
    else
      if hb201 : m < 30051 then
        if hb202 : m < 25051 then
          if hb203 : m < 22551 then
            if hb204 : m < 21351 then
              if hb205 : m < 20751 then
                if hb206 : m < 20451 then
                  if hb207 : m < 20251 then
                    if hb208 : m < 20151 then
                      exact chunk200 m hm_odd (by omega) (by omega)
                    else
                      exact chunk201 m hm_odd (by omega) (by omega)
                  else
                    if hb209 : m < 20351 then
                      exact chunk202 m hm_odd (by omega) (by omega)
                    else
                      exact chunk203 m hm_odd (by omega) (by omega)
                else
                  if hb210 : m < 20651 then
                    if hb211 : m < 20551 then
                      exact chunk204 m hm_odd (by omega) (by omega)
                    else
                      exact chunk205 m hm_odd (by omega) (by omega)
                  else
                    exact chunk206 m hm_odd (by omega) (by omega)
              else
                if hb212 : m < 21051 then
                  if hb213 : m < 20951 then
                    if hb214 : m < 20851 then
                      exact chunk207 m hm_odd (by omega) (by omega)
                    else
                      exact chunk208 m hm_odd (by omega) (by omega)
                  else
                    exact chunk209 m hm_odd (by omega) (by omega)
                else
                  if hb215 : m < 21251 then
                    if hb216 : m < 21151 then
                      exact chunk210 m hm_odd (by omega) (by omega)
                    else
                      exact chunk211 m hm_odd (by omega) (by omega)
                  else
                    exact chunk212 m hm_odd (by omega) (by omega)
            else
              if hb217 : m < 21951 then
                if hb218 : m < 21651 then
                  if hb219 : m < 21551 then
                    if hb220 : m < 21451 then
                      exact chunk213 m hm_odd (by omega) (by omega)
                    else
                      exact chunk214 m hm_odd (by omega) (by omega)
                  else
                    exact chunk215 m hm_odd (by omega) (by omega)
                else
                  if hb221 : m < 21851 then
                    if hb222 : m < 21751 then
                      exact chunk216 m hm_odd (by omega) (by omega)
                    else
                      exact chunk217 m hm_odd (by omega) (by omega)
                  else
                    exact chunk218 m hm_odd (by omega) (by omega)
              else
                if hb223 : m < 22251 then
                  if hb224 : m < 22151 then
                    if hb225 : m < 22051 then
                      exact chunk219 m hm_odd (by omega) (by omega)
                    else
                      exact chunk220 m hm_odd (by omega) (by omega)
                  else
                    exact chunk221 m hm_odd (by omega) (by omega)
                else
                  if hb226 : m < 22451 then
                    if hb227 : m < 22351 then
                      exact chunk222 m hm_odd (by omega) (by omega)
                    else
                      exact chunk223 m hm_odd (by omega) (by omega)
                  else
                    exact chunk224 m hm_odd (by omega) (by omega)
          else
            if hb228 : m < 23851 then
              if hb229 : m < 23251 then
                if hb230 : m < 22951 then
                  if hb231 : m < 22751 then
                    if hb232 : m < 22651 then
                      exact chunk225 m hm_odd (by omega) (by omega)
                    else
                      exact chunk226 m hm_odd (by omega) (by omega)
                  else
                    if hb233 : m < 22851 then
                      exact chunk227 m hm_odd (by omega) (by omega)
                    else
                      exact chunk228 m hm_odd (by omega) (by omega)
                else
                  if hb234 : m < 23151 then
                    if hb235 : m < 23051 then
                      exact chunk229 m hm_odd (by omega) (by omega)
                    else
                      exact chunk230 m hm_odd (by omega) (by omega)
                  else
                    exact chunk231 m hm_odd (by omega) (by omega)
              else
                if hb236 : m < 23551 then
                  if hb237 : m < 23451 then
                    if hb238 : m < 23351 then
                      exact chunk232 m hm_odd (by omega) (by omega)
                    else
                      exact chunk233 m hm_odd (by omega) (by omega)
                  else
                    exact chunk234 m hm_odd (by omega) (by omega)
                else
                  if hb239 : m < 23751 then
                    if hb240 : m < 23651 then
                      exact chunk235 m hm_odd (by omega) (by omega)
                    else
                      exact chunk236 m hm_odd (by omega) (by omega)
                  else
                    exact chunk237 m hm_odd (by omega) (by omega)
            else
              if hb241 : m < 24451 then
                if hb242 : m < 24151 then
                  if hb243 : m < 24051 then
                    if hb244 : m < 23951 then
                      exact chunk238 m hm_odd (by omega) (by omega)
                    else
                      exact chunk239 m hm_odd (by omega) (by omega)
                  else
                    exact chunk240 m hm_odd (by omega) (by omega)
                else
                  if hb245 : m < 24351 then
                    if hb246 : m < 24251 then
                      exact chunk241 m hm_odd (by omega) (by omega)
                    else
                      exact chunk242 m hm_odd (by omega) (by omega)
                  else
                    exact chunk243 m hm_odd (by omega) (by omega)
              else
                if hb247 : m < 24751 then
                  if hb248 : m < 24651 then
                    if hb249 : m < 24551 then
                      exact chunk244 m hm_odd (by omega) (by omega)
                    else
                      exact chunk245 m hm_odd (by omega) (by omega)
                  else
                    exact chunk246 m hm_odd (by omega) (by omega)
                else
                  if hb250 : m < 24951 then
                    if hb251 : m < 24851 then
                      exact chunk247 m hm_odd (by omega) (by omega)
                    else
                      exact chunk248 m hm_odd (by omega) (by omega)
                  else
                    exact chunk249 m hm_odd (by omega) (by omega)
        else
          if hb252 : m < 27551 then
            if hb253 : m < 26351 then
              if hb254 : m < 25751 then
                if hb255 : m < 25451 then
                  if hb256 : m < 25251 then
                    if hb257 : m < 25151 then
                      exact chunk250 m hm_odd (by omega) (by omega)
                    else
                      exact chunk251 m hm_odd (by omega) (by omega)
                  else
                    if hb258 : m < 25351 then
                      exact chunk252 m hm_odd (by omega) (by omega)
                    else
                      exact chunk253 m hm_odd (by omega) (by omega)
                else
                  if hb259 : m < 25651 then
                    if hb260 : m < 25551 then
                      exact chunk254 m hm_odd (by omega) (by omega)
                    else
                      exact chunk255 m hm_odd (by omega) (by omega)
                  else
                    exact chunk256 m hm_odd (by omega) (by omega)
              else
                if hb261 : m < 26051 then
                  if hb262 : m < 25951 then
                    if hb263 : m < 25851 then
                      exact chunk257 m hm_odd (by omega) (by omega)
                    else
                      exact chunk258 m hm_odd (by omega) (by omega)
                  else
                    exact chunk259 m hm_odd (by omega) (by omega)
                else
                  if hb264 : m < 26251 then
                    if hb265 : m < 26151 then
                      exact chunk260 m hm_odd (by omega) (by omega)
                    else
                      exact chunk261 m hm_odd (by omega) (by omega)
                  else
                    exact chunk262 m hm_odd (by omega) (by omega)
            else
              if hb266 : m < 26951 then
                if hb267 : m < 26651 then
                  if hb268 : m < 26551 then
                    if hb269 : m < 26451 then
                      exact chunk263 m hm_odd (by omega) (by omega)
                    else
                      exact chunk264 m hm_odd (by omega) (by omega)
                  else
                    exact chunk265 m hm_odd (by omega) (by omega)
                else
                  if hb270 : m < 26851 then
                    if hb271 : m < 26751 then
                      exact chunk266 m hm_odd (by omega) (by omega)
                    else
                      exact chunk267 m hm_odd (by omega) (by omega)
                  else
                    exact chunk268 m hm_odd (by omega) (by omega)
              else
                if hb272 : m < 27251 then
                  if hb273 : m < 27151 then
                    if hb274 : m < 27051 then
                      exact chunk269 m hm_odd (by omega) (by omega)
                    else
                      exact chunk270 m hm_odd (by omega) (by omega)
                  else
                    exact chunk271 m hm_odd (by omega) (by omega)
                else
                  if hb275 : m < 27451 then
                    if hb276 : m < 27351 then
                      exact chunk272 m hm_odd (by omega) (by omega)
                    else
                      exact chunk273 m hm_odd (by omega) (by omega)
                  else
                    exact chunk274 m hm_odd (by omega) (by omega)
          else
            if hb277 : m < 28851 then
              if hb278 : m < 28251 then
                if hb279 : m < 27951 then
                  if hb280 : m < 27751 then
                    if hb281 : m < 27651 then
                      exact chunk275 m hm_odd (by omega) (by omega)
                    else
                      exact chunk276 m hm_odd (by omega) (by omega)
                  else
                    if hb282 : m < 27851 then
                      exact chunk277 m hm_odd (by omega) (by omega)
                    else
                      exact chunk278 m hm_odd (by omega) (by omega)
                else
                  if hb283 : m < 28151 then
                    if hb284 : m < 28051 then
                      exact chunk279 m hm_odd (by omega) (by omega)
                    else
                      exact chunk280 m hm_odd (by omega) (by omega)
                  else
                    exact chunk281 m hm_odd (by omega) (by omega)
              else
                if hb285 : m < 28551 then
                  if hb286 : m < 28451 then
                    if hb287 : m < 28351 then
                      exact chunk282 m hm_odd (by omega) (by omega)
                    else
                      exact chunk283 m hm_odd (by omega) (by omega)
                  else
                    exact chunk284 m hm_odd (by omega) (by omega)
                else
                  if hb288 : m < 28751 then
                    if hb289 : m < 28651 then
                      exact chunk285 m hm_odd (by omega) (by omega)
                    else
                      exact chunk286 m hm_odd (by omega) (by omega)
                  else
                    exact chunk287 m hm_odd (by omega) (by omega)
            else
              if hb290 : m < 29451 then
                if hb291 : m < 29151 then
                  if hb292 : m < 29051 then
                    if hb293 : m < 28951 then
                      exact chunk288 m hm_odd (by omega) (by omega)
                    else
                      exact chunk289 m hm_odd (by omega) (by omega)
                  else
                    exact chunk290 m hm_odd (by omega) (by omega)
                else
                  if hb294 : m < 29351 then
                    if hb295 : m < 29251 then
                      exact chunk291 m hm_odd (by omega) (by omega)
                    else
                      exact chunk292 m hm_odd (by omega) (by omega)
                  else
                    exact chunk293 m hm_odd (by omega) (by omega)
              else
                if hb296 : m < 29751 then
                  if hb297 : m < 29651 then
                    if hb298 : m < 29551 then
                      exact chunk294 m hm_odd (by omega) (by omega)
                    else
                      exact chunk295 m hm_odd (by omega) (by omega)
                  else
                    exact chunk296 m hm_odd (by omega) (by omega)
                else
                  if hb299 : m < 29951 then
                    if hb300 : m < 29851 then
                      exact chunk297 m hm_odd (by omega) (by omega)
                    else
                      exact chunk298 m hm_odd (by omega) (by omega)
                  else
                    exact chunk299 m hm_odd (by omega) (by omega)
      else
        if hb301 : m < 35051 then
          if hb302 : m < 32551 then
            if hb303 : m < 31351 then
              if hb304 : m < 30751 then
                if hb305 : m < 30451 then
                  if hb306 : m < 30251 then
                    if hb307 : m < 30151 then
                      exact chunk300 m hm_odd (by omega) (by omega)
                    else
                      exact chunk301 m hm_odd (by omega) (by omega)
                  else
                    if hb308 : m < 30351 then
                      exact chunk302 m hm_odd (by omega) (by omega)
                    else
                      exact chunk303 m hm_odd (by omega) (by omega)
                else
                  if hb309 : m < 30651 then
                    if hb310 : m < 30551 then
                      exact chunk304 m hm_odd (by omega) (by omega)
                    else
                      exact chunk305 m hm_odd (by omega) (by omega)
                  else
                    exact chunk306 m hm_odd (by omega) (by omega)
              else
                if hb311 : m < 31051 then
                  if hb312 : m < 30951 then
                    if hb313 : m < 30851 then
                      exact chunk307 m hm_odd (by omega) (by omega)
                    else
                      exact chunk308 m hm_odd (by omega) (by omega)
                  else
                    exact chunk309 m hm_odd (by omega) (by omega)
                else
                  if hb314 : m < 31251 then
                    if hb315 : m < 31151 then
                      exact chunk310 m hm_odd (by omega) (by omega)
                    else
                      exact chunk311 m hm_odd (by omega) (by omega)
                  else
                    exact chunk312 m hm_odd (by omega) (by omega)
            else
              if hb316 : m < 31951 then
                if hb317 : m < 31651 then
                  if hb318 : m < 31551 then
                    if hb319 : m < 31451 then
                      exact chunk313 m hm_odd (by omega) (by omega)
                    else
                      exact chunk314 m hm_odd (by omega) (by omega)
                  else
                    exact chunk315 m hm_odd (by omega) (by omega)
                else
                  if hb320 : m < 31851 then
                    if hb321 : m < 31751 then
                      exact chunk316 m hm_odd (by omega) (by omega)
                    else
                      exact chunk317 m hm_odd (by omega) (by omega)
                  else
                    exact chunk318 m hm_odd (by omega) (by omega)
              else
                if hb322 : m < 32251 then
                  if hb323 : m < 32151 then
                    if hb324 : m < 32051 then
                      exact chunk319 m hm_odd (by omega) (by omega)
                    else
                      exact chunk320 m hm_odd (by omega) (by omega)
                  else
                    exact chunk321 m hm_odd (by omega) (by omega)
                else
                  if hb325 : m < 32451 then
                    if hb326 : m < 32351 then
                      exact chunk322 m hm_odd (by omega) (by omega)
                    else
                      exact chunk323 m hm_odd (by omega) (by omega)
                  else
                    exact chunk324 m hm_odd (by omega) (by omega)
          else
            if hb327 : m < 33851 then
              if hb328 : m < 33251 then
                if hb329 : m < 32951 then
                  if hb330 : m < 32751 then
                    if hb331 : m < 32651 then
                      exact chunk325 m hm_odd (by omega) (by omega)
                    else
                      exact chunk326 m hm_odd (by omega) (by omega)
                  else
                    if hb332 : m < 32851 then
                      exact chunk327 m hm_odd (by omega) (by omega)
                    else
                      exact chunk328 m hm_odd (by omega) (by omega)
                else
                  if hb333 : m < 33151 then
                    if hb334 : m < 33051 then
                      exact chunk329 m hm_odd (by omega) (by omega)
                    else
                      exact chunk330 m hm_odd (by omega) (by omega)
                  else
                    exact chunk331 m hm_odd (by omega) (by omega)
              else
                if hb335 : m < 33551 then
                  if hb336 : m < 33451 then
                    if hb337 : m < 33351 then
                      exact chunk332 m hm_odd (by omega) (by omega)
                    else
                      exact chunk333 m hm_odd (by omega) (by omega)
                  else
                    exact chunk334 m hm_odd (by omega) (by omega)
                else
                  if hb338 : m < 33751 then
                    if hb339 : m < 33651 then
                      exact chunk335 m hm_odd (by omega) (by omega)
                    else
                      exact chunk336 m hm_odd (by omega) (by omega)
                  else
                    exact chunk337 m hm_odd (by omega) (by omega)
            else
              if hb340 : m < 34451 then
                if hb341 : m < 34151 then
                  if hb342 : m < 34051 then
                    if hb343 : m < 33951 then
                      exact chunk338 m hm_odd (by omega) (by omega)
                    else
                      exact chunk339 m hm_odd (by omega) (by omega)
                  else
                    exact chunk340 m hm_odd (by omega) (by omega)
                else
                  if hb344 : m < 34351 then
                    if hb345 : m < 34251 then
                      exact chunk341 m hm_odd (by omega) (by omega)
                    else
                      exact chunk342 m hm_odd (by omega) (by omega)
                  else
                    exact chunk343 m hm_odd (by omega) (by omega)
              else
                if hb346 : m < 34751 then
                  if hb347 : m < 34651 then
                    if hb348 : m < 34551 then
                      exact chunk344 m hm_odd (by omega) (by omega)
                    else
                      exact chunk345 m hm_odd (by omega) (by omega)
                  else
                    exact chunk346 m hm_odd (by omega) (by omega)
                else
                  if hb349 : m < 34951 then
                    if hb350 : m < 34851 then
                      exact chunk347 m hm_odd (by omega) (by omega)
                    else
                      exact chunk348 m hm_odd (by omega) (by omega)
                  else
                    exact chunk349 m hm_odd (by omega) (by omega)
        else
          if hb351 : m < 37551 then
            if hb352 : m < 36351 then
              if hb353 : m < 35751 then
                if hb354 : m < 35451 then
                  if hb355 : m < 35251 then
                    if hb356 : m < 35151 then
                      exact chunk350 m hm_odd (by omega) (by omega)
                    else
                      exact chunk351 m hm_odd (by omega) (by omega)
                  else
                    if hb357 : m < 35351 then
                      exact chunk352 m hm_odd (by omega) (by omega)
                    else
                      exact chunk353 m hm_odd (by omega) (by omega)
                else
                  if hb358 : m < 35651 then
                    if hb359 : m < 35551 then
                      exact chunk354 m hm_odd (by omega) (by omega)
                    else
                      exact chunk355 m hm_odd (by omega) (by omega)
                  else
                    exact chunk356 m hm_odd (by omega) (by omega)
              else
                if hb360 : m < 36051 then
                  if hb361 : m < 35951 then
                    if hb362 : m < 35851 then
                      exact chunk357 m hm_odd (by omega) (by omega)
                    else
                      exact chunk358 m hm_odd (by omega) (by omega)
                  else
                    exact chunk359 m hm_odd (by omega) (by omega)
                else
                  if hb363 : m < 36251 then
                    if hb364 : m < 36151 then
                      exact chunk360 m hm_odd (by omega) (by omega)
                    else
                      exact chunk361 m hm_odd (by omega) (by omega)
                  else
                    exact chunk362 m hm_odd (by omega) (by omega)
            else
              if hb365 : m < 36951 then
                if hb366 : m < 36651 then
                  if hb367 : m < 36551 then
                    if hb368 : m < 36451 then
                      exact chunk363 m hm_odd (by omega) (by omega)
                    else
                      exact chunk364 m hm_odd (by omega) (by omega)
                  else
                    exact chunk365 m hm_odd (by omega) (by omega)
                else
                  if hb369 : m < 36851 then
                    if hb370 : m < 36751 then
                      exact chunk366 m hm_odd (by omega) (by omega)
                    else
                      exact chunk367 m hm_odd (by omega) (by omega)
                  else
                    exact chunk368 m hm_odd (by omega) (by omega)
              else
                if hb371 : m < 37251 then
                  if hb372 : m < 37151 then
                    if hb373 : m < 37051 then
                      exact chunk369 m hm_odd (by omega) (by omega)
                    else
                      exact chunk370 m hm_odd (by omega) (by omega)
                  else
                    exact chunk371 m hm_odd (by omega) (by omega)
                else
                  if hb374 : m < 37451 then
                    if hb375 : m < 37351 then
                      exact chunk372 m hm_odd (by omega) (by omega)
                    else
                      exact chunk373 m hm_odd (by omega) (by omega)
                  else
                    exact chunk374 m hm_odd (by omega) (by omega)
          else
            if hb376 : m < 38851 then
              if hb377 : m < 38251 then
                if hb378 : m < 37951 then
                  if hb379 : m < 37751 then
                    if hb380 : m < 37651 then
                      exact chunk375 m hm_odd (by omega) (by omega)
                    else
                      exact chunk376 m hm_odd (by omega) (by omega)
                  else
                    if hb381 : m < 37851 then
                      exact chunk377 m hm_odd (by omega) (by omega)
                    else
                      exact chunk378 m hm_odd (by omega) (by omega)
                else
                  if hb382 : m < 38151 then
                    if hb383 : m < 38051 then
                      exact chunk379 m hm_odd (by omega) (by omega)
                    else
                      exact chunk380 m hm_odd (by omega) (by omega)
                  else
                    exact chunk381 m hm_odd (by omega) (by omega)
              else
                if hb384 : m < 38551 then
                  if hb385 : m < 38451 then
                    if hb386 : m < 38351 then
                      exact chunk382 m hm_odd (by omega) (by omega)
                    else
                      exact chunk383 m hm_odd (by omega) (by omega)
                  else
                    exact chunk384 m hm_odd (by omega) (by omega)
                else
                  if hb387 : m < 38751 then
                    if hb388 : m < 38651 then
                      exact chunk385 m hm_odd (by omega) (by omega)
                    else
                      exact chunk386 m hm_odd (by omega) (by omega)
                  else
                    exact chunk387 m hm_odd (by omega) (by omega)
            else
              if hb389 : m < 39451 then
                if hb390 : m < 39151 then
                  if hb391 : m < 39051 then
                    if hb392 : m < 38951 then
                      exact chunk388 m hm_odd (by omega) (by omega)
                    else
                      exact chunk389 m hm_odd (by omega) (by omega)
                  else
                    exact chunk390 m hm_odd (by omega) (by omega)
                else
                  if hb393 : m < 39351 then
                    if hb394 : m < 39251 then
                      exact chunk391 m hm_odd (by omega) (by omega)
                    else
                      exact chunk392 m hm_odd (by omega) (by omega)
                  else
                    exact chunk393 m hm_odd (by omega) (by omega)
              else
                if hb395 : m < 39751 then
                  if hb396 : m < 39651 then
                    if hb397 : m < 39551 then
                      exact chunk394 m hm_odd (by omega) (by omega)
                    else
                      exact chunk395 m hm_odd (by omega) (by omega)
                  else
                    exact chunk396 m hm_odd (by omega) (by omega)
                else
                  if hb398 : m < 39951 then
                    if hb399 : m < 39851 then
                      exact chunk397 m hm_odd (by omega) (by omega)
                    else
                      exact chunk398 m hm_odd (by omega) (by omega)
                  else
                    exact chunk399 m hm_odd (by omega) (by omega)
