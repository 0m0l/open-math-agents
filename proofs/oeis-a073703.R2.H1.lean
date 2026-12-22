import OMAReductions.R_oeis_a073703_R2

private def primesLeB : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241]
private def goodPs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 137, 139, 151, 157, 163, 181, 197]

private lemma primesLeB_prime : ∀ p ∈ primesLeB, p.Prime := by
  intro p hp
  simp only [primesLeB, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private lemma goodPs_prime : ∀ p ∈ goodPs, p.Prime := by
  intro p hp
  simp only [goodPs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private def checkRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (primesLeB.any (fun q => (start + k) % q == 0)) && checkRange start k

private lemma checkRange_sound (start : ℕ) :
    ∀ k : ℕ, checkRange start k = true → ∀ d : ℕ, start ≤ d → d < start + k → ∃ q ∈ primesLeB, q ∣ d
  | 0, _, d, h1, h2 => by omega
  | k + 1, h, d, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    by_cases heq : d = start + k
    · subst heq
      rcases h.1 with ⟨q, hqm, hmod⟩
      exact ⟨q, hqm, Nat.dvd_of_mod_eq_zero hmod⟩
    · exact checkRange_sound start k h.2 d h1 (by omega)

private lemma primorialB_covers : ∀ d : ℕ, 2 ≤ d → d ≤ 246 → ∃ q ∈ primesLeB, q ∣ d := by
  intro d hlo hhi
  if hr1 : d < 52 then exact checkRange_sound 2 50 rfl d hlo hr1
  else if hr2 : d < 102 then exact checkRange_sound 52 50 rfl d (by omega) hr2
  else if hr3 : d < 152 then exact checkRange_sound 102 50 rfl d (by omega) hr3
  else if hr4 : d < 202 then exact checkRange_sound 152 50 rfl d (by omega) hr4
  else exact checkRange_sound 202 45 rfl d (by omega) (by omega)

private lemma isPrimeFast_sound {n : ℕ} (h : (primesLeB.contains n || (246 < n && n < 61009 && primesLeB.all (fun q => n % q != 0))) = true) :
    n.Prime := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with hmem | ⟨⟨hlo, hhi⟩, hgcd⟩
  · exact primesLeB_prime n hmem
  · by_contra hnp
    have hn1 : n ≠ 1 := by omega
    have hn0 : 0 < n := by omega
    have hmin_prime : n.minFac.Prime := Nat.minFac_prime hn1
    have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hn0 hnp
    have hmin_le : n.minFac ≤ 246 := by nlinarith
    rcases primorialB_covers n.minFac hmin_prime.two_le hmin_le with ⟨q, hqm, hqdvd⟩
    have hq_dvd_n : q ∣ n := hqdvd.trans (Nat.minFac_dvd n)
    have hmod0 : n % q = 0 := Nat.dvd_iff_mod_eq_zero.mp hq_dvd_n
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hgcd
    exact hgcd q hqm hmod0

private def checkOddWits (start : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    let val := p + 2 * start
    (goodPs.contains p) &&
      (primesLeB.contains val || (246 < val && val < 61009 && primesLeB.all (fun q => val % q != 0))) &&
      checkOddWits (start + 2) ps

private lemma checkOddWits_sound :
    ∀ (start : ℕ) (ws : List ℕ), start % 2 = 1 → checkOddWits start ws = true →
      ∀ q : ℕ, q % 2 = 1 → start ≤ q → q < start + 2 * ws.length →
        ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime
  | _, [], _, _, q, _, h1, h2 => by simp at h2; omega
  | start, p :: ps, hst, h, q, hq, h1, h2 => by
    simp only [checkOddWits, Bool.and_eq_true] at h
    by_cases heq : q = start
    · subst heq
      obtain ⟨⟨hpm, hvalb⟩, _⟩ := h
      simp only [List.contains_eq_mem, decide_eq_true_eq] at hpm
      exact ⟨p, goodPs_prime p hpm, isPrimeFast_sound hvalb⟩
    · exact checkOddWits_sound (start + 2) ps (by omega) h.2 q hq (by omega) (by simp at h2; omega)

private def wits0 : List ℕ := [5, 3, 3, 5, 7, 3, 7, 3, 3, 5, 7, 3, 5, 3, 5, 5, 3, 5, 5, 7, 3, 7, 3, 3, 5, 3, 3, 13, 13, 5, 5, 7, 3, 11, 7, 3, 7, 3, 5, 5, 7, 3, 5, 3, 11, 5, 3, 3, 13, 31]
private lemma chunk0 : ∀ q : ℕ, q % 2 = 1 → 3 ≤ q → q < 103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 3 wits0 (by omega) rfl
private def wits1 : List ℕ := [5, 13, 13, 5, 5, 3, 3, 5, 3, 29, 5, 7, 3, 5, 7, 3, 7, 3, 3, 11, 7, 3, 13, 13, 5, 5, 3, 3, 13, 31, 5, 7, 3, 11, 5, 3, 3, 5, 31, 5, 7, 3, 5, 5, 7, 3, 7, 3, 3, 7]
private lemma chunk1 : ∀ q : ℕ, q % 2 = 1 → 103 ≤ q → q < 203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 103 wits1 (by omega) rfl
private def wits2 : List ℕ := [3, 11, 5, 3, 11, 5, 3, 5, 5, 7, 3, 7, 3, 3, 5, 13, 17, 5, 13, 5, 5, 13, 5, 5, 7, 3, 11, 7, 3, 19, 31, 11, 7, 3, 5, 11, 7, 3, 5, 7, 3, 7, 3, 23, 5, 7, 3, 5, 3, 5]
private lemma chunk2 : ∀ q : ℕ, q % 2 = 1 → 203 ≤ q → q < 303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 203 wits2 (by omega) rfl
private def wits3 : List ℕ := [7, 3, 3, 13, 19, 5, 11, 7, 3, 5, 7, 3, 5, 3, 11, 7, 3, 3, 5, 19, 5, 11, 7, 3, 7, 3, 17, 5, 43, 5, 7, 3, 5, 5, 19, 5, 7, 3, 3, 7, 3, 3, 13, 19, 5, 11, 7, 3, 11, 7]
private lemma chunk3 : ∀ q : ℕ, q % 2 = 1 → 303 ≤ q → q < 403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 303 wits3 (by omega) rfl
private def wits4 : List ℕ := [3, 11, 7, 3, 5, 3, 23, 5, 19, 11, 7, 3, 3, 5, 19, 11, 7, 3, 3, 5, 43, 17, 13, 13, 5, 5, 19, 5, 11, 7, 3, 7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 7, 3, 5, 31, 5, 7, 3, 11, 7]
private lemma chunk4 : ∀ q : ℕ, q % 2 = 1 → 403 ≤ q → q < 503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 403 wits4 (by omega) rfl
private def wits5 : List ℕ := [3, 3, 5, 3, 11, 5, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 3, 3, 5, 7, 3, 7, 3, 5, 7, 3, 23, 17, 13, 11, 5, 3, 17, 5, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 11]
private lemma chunk5 : ∀ q : ℕ, q % 2 = 1 → 503 ≤ q → q < 603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 503 wits5 (by omega) rfl
private def wits6 : List ℕ := [7, 3, 3, 5, 7, 3, 7, 3, 11, 7, 3, 29, 5, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 3, 5, 13, 11, 5, 3, 5, 41, 31, 47, 23, 19, 53, 11, 7, 3, 5, 7, 3, 7, 3, 17, 13, 19, 5, 11, 7]
private lemma chunk6 : ∀ q : ℕ, q % 2 = 1 → 603 ≤ q → q < 703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 603 wits6 (by omega) rfl
private def wits7 : List ℕ := [3, 13, 13, 5, 5, 3, 3, 5, 13, 5, 5, 3, 5, 13, 19, 5, 11, 7, 3, 5, 3, 3, 5, 13, 29, 5, 13, 17, 5, 31, 5, 13, 19, 5, 7, 3, 3, 5, 13, 5, 5, 13, 5, 5, 19, 11, 7, 3, 3, 5]
private lemma chunk7 : ∀ q : ℕ, q % 2 = 1 → 703 ≤ q → q < 803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 703 wits7 (by omega) rfl
private def wits8 : List ℕ := [3, 3, 5, 3, 5, 11, 7, 3, 19, 67, 11, 7, 3, 5, 5, 3, 23, 19, 19, 11, 7, 3, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 5, 7, 3, 5, 19, 61, 11, 7, 3, 5, 5, 3, 11, 7, 3, 29]
private lemma chunk8 : ∀ q : ℕ, q % 2 = 1 → 803 ≤ q → q < 903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 803 wits8 (by omega) rfl
private def wits9 : List ℕ := [5, 13, 17, 5, 67, 5, 17, 13, 23, 5, 31, 11, 7, 3, 5, 5, 3, 3, 11, 7, 3, 11, 7, 3, 5, 7, 3, 17, 13, 11, 5, 3, 17, 11, 7, 3, 23, 19, 29, 11, 7, 3, 5, 19, 5, 7, 3, 3, 5, 37]
private lemma chunk9 : ∀ q : ℕ, q % 2 = 1 → 903 ≤ q → q < 1003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 903 wits9 (by omega) rfl
private def wits10 : List ℕ := [5, 7, 3, 11, 5, 3, 23, 5, 31, 11, 7, 3, 29, 5, 7, 3, 11, 7, 3, 5, 3, 23, 5, 13, 11, 5, 3, 17, 11, 7, 3, 7, 3, 3, 11, 7, 3, 7, 3, 17, 13, 37, 5, 29, 31, 17, 13, 13, 5, 5]
private lemma chunk10 : ∀ q : ℕ, q % 2 = 1 → 1003 ≤ q → q < 1103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 1003 wits10 (by omega) rfl
private def wits11 : List ℕ := [7, 3, 7, 3, 17, 11, 7, 3, 5, 31, 5, 17, 13, 11, 5, 3, 3, 7, 3, 5, 7, 3, 3, 11, 7, 3, 23, 19, 23, 11, 7, 3, 5, 3, 5, 5, 7, 3, 13, 19, 5, 7, 3, 3, 7, 3, 3, 5, 13, 71]
private lemma chunk11 : ∀ q : ℕ, q % 2 = 1 → 1103 ≤ q → q < 1203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 1103 wits11 (by omega) rfl
private def wits12 : List ℕ := [5, 7, 3, 5, 19, 11, 7, 3, 3, 5, 13, 17, 5, 19, 5, 7, 3, 3, 43, 61, 17, 13, 37, 5, 19, 37, 11, 7, 3, 17, 5, 13, 5, 5, 7, 3, 7, 3, 59, 17, 13, 23, 5, 13, 11, 5, 3, 23, 11, 7]
private lemma chunk12 : ∀ q : ℕ, q % 2 = 1 → 1203 ≤ q → q < 1303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 1203 wits12 (by omega) rfl
private def wits13 : List ℕ := [3, 7, 3, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 5, 31, 5, 7, 3, 5, 5, 3, 3, 5, 13, 5, 5, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 7, 3, 3, 17]
private lemma chunk13 : ∀ q : ℕ, q % 2 = 1 → 1303 ≤ q → q < 1403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 1303 wits13 (by omega) rfl
private def wits14 : List ℕ := [13, 23, 5, 19, 11, 7, 3, 3, 5, 19, 5, 7, 3, 3, 17, 13, 17, 5, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 53, 5, 13, 23, 5, 19, 11, 7, 3, 3, 5, 7, 3, 29, 37, 23, 17, 13, 11, 5, 3, 17]
private lemma chunk14 : ∀ q : ℕ, q % 2 = 1 → 1403 ≤ q → q < 1503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 1403 wits14 (by omega) rfl
private def wits15 : List ℕ := [5, 13, 5, 5, 19, 11, 7, 3, 3, 7, 3, 11, 7, 3, 5, 13, 13, 5, 5, 7, 3, 19, 43, 11, 7, 3, 11, 5, 3, 41, 11, 7, 3, 29, 61, 17, 13, 13, 5, 5, 3, 11, 7, 3, 5, 5, 13, 23, 5, 7]
private lemma chunk15 : ∀ q : ℕ, q % 2 = 1 → 1503 ≤ q → q < 1603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 1503 wits15 (by omega) rfl
private def wits16 : List ℕ := [3, 7, 3, 3, 7, 3, 23, 17, 13, 11, 5, 3, 3, 13, 37, 5, 29, 73, 23, 17, 13, 11, 5, 3, 5, 7, 3, 5, 5, 7, 3, 13, 13, 5, 5, 13, 11, 5, 3, 11, 5, 3, 17, 11, 7, 3, 17, 13, 59, 5]
private lemma chunk16 : ∀ q : ℕ, q % 2 = 1 → 1603 ≤ q → q < 1703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 1603 wits16 (by omega) rfl
private def wits17 : List ℕ := [7, 3, 19, 31, 11, 7, 3, 23, 11, 7, 3, 7, 3, 3, 5, 3, 29, 17, 13, 17, 5, 37, 5, 13, 31, 5, 7, 3, 11, 5, 3, 3, 5, 3, 5, 11, 7, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 13, 19, 5]
private lemma chunk17 : ∀ q : ℕ, q % 2 = 1 → 1703 ≤ q → q < 1803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 1703 wits17 (by omega) rfl
private def wits18 : List ℕ := [7, 3, 3, 5, 37, 5, 7, 3, 5, 17, 13, 23, 5, 13, 11, 5, 3, 3, 13, 19, 5, 7, 3, 3, 7, 3, 17, 5, 43, 5, 7, 3, 5, 23, 19, 23, 11, 7, 3, 5, 3, 23, 5, 19, 11, 7, 3, 3, 5, 19]
private lemma chunk18 : ∀ q : ℕ, q % 2 = 1 → 1803 ≤ q → q < 1903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 1803 wits18 (by omega) rfl
private def wits19 : List ℕ := [17, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 3, 23, 5, 19, 11, 7, 3, 3, 7, 3, 17, 13, 13, 5, 5, 7, 3, 5, 7, 3, 13, 13, 5, 5, 43, 17, 13, 31, 5, 23, 19, 29, 11, 7, 3, 11, 7, 3, 5]
private lemma chunk19 : ∀ q : ℕ, q % 2 = 1 → 1903 ≤ q → q < 2003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 1903 wits19 (by omega) rfl
private def wits20 : List ℕ := [7, 3, 5, 3, 5, 23, 19, 17, 11, 7, 3, 7, 3, 41, 11, 7, 3, 5, 13, 11, 5, 3, 5, 13, 31, 5, 17, 13, 11, 5, 3, 3, 5, 19, 11, 7, 3, 3, 19, 67, 11, 7, 3, 23, 19, 31, 11, 7, 3, 17]
private lemma chunk20 : ∀ q : ℕ, q % 2 = 1 → 2003 ≤ q → q < 2103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 2003 wits20 (by omega) rfl
private def wits21 : List ℕ := [5, 7, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5, 3, 11, 5, 3, 23, 5, 7, 3, 7, 3, 29, 37, 31, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 7, 3, 5, 11, 7, 3, 17, 13, 41, 5, 7, 3, 11, 7]
private lemma chunk21 : ∀ q : ℕ, q % 2 = 1 → 2103 ≤ q → q < 2203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 2103 wits21 (by omega) rfl
private def wits22 : List ℕ := [3, 11, 7, 3, 19, 31, 11, 7, 3, 5, 5, 7, 3, 5, 19, 17, 11, 7, 3, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 61, 23, 17, 13, 11, 5, 3, 11, 7, 3, 5, 17, 13, 17, 5, 61, 5, 7, 3, 5, 19]
private lemma chunk22 : ∀ q : ℕ, q % 2 = 1 → 2203 ≤ q → q < 2303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 2203 wits22 (by omega) rfl
private def wits23 : List ℕ := [31, 11, 7, 3, 17, 11, 7, 3, 5, 7, 3, 7, 3, 5, 11, 7, 3, 5, 13, 41, 5, 13, 29, 5, 19, 17, 11, 7, 3, 7, 3, 3, 17, 13, 17, 5, 37, 5, 29, 31, 17, 13, 13, 5, 5, 3, 3, 5, 3, 11]
private lemma chunk23 : ∀ q : ℕ, q % 2 = 1 → 2303 ≤ q → q < 2403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 2303 wits23 (by omega) rfl
private def wits24 : List ℕ := [7, 3, 3, 13, 67, 5, 31, 37, 23, 19, 31, 11, 7, 3, 41, 5, 7, 3, 11, 7, 3, 13, 37, 5, 7, 3, 23, 5, 13, 11, 5, 3, 3, 5, 31, 5, 7, 3, 11, 5, 3, 3, 13, 31, 5, 7, 3, 5, 5, 7]
private lemma chunk24 : ∀ q : ℕ, q % 2 = 1 → 2403 ≤ q → q < 2503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 2403 wits24 (by omega) rfl
private def wits25 : List ℕ := [3, 11, 7, 3, 17, 13, 29, 5, 13, 17, 5, 31, 5, 19, 19, 11, 7, 3, 3, 5, 13, 11, 5, 3, 5, 7, 3, 5, 29, 31, 41, 17, 13, 29, 5, 7, 3, 13, 13, 5, 5, 19, 5, 11, 7, 3, 7, 3, 11, 7]
private lemma chunk25 : ∀ q : ℕ, q % 2 = 1 → 2503 ≤ q → q < 2603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 2503 wits25 (by omega) rfl
private def wits26 : List ℕ := [3, 17, 13, 13, 5, 5, 3, 3, 23, 19, 101, 11, 7, 3, 11, 7, 3, 5, 3, 41, 11, 7, 3, 5, 7, 3, 13, 19, 5, 11, 7, 3, 13, 13, 5, 5, 31, 53, 23, 19, 41, 11, 7, 3, 5, 7, 3, 5, 19, 5]
private lemma chunk26 : ∀ q : ℕ, q % 2 = 1 → 2603 ≤ q → q < 2703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 2603 wits26 (by omega) rfl
private def wits27 : List ℕ := [7, 3, 3, 13, 19, 5, 7, 3, 3, 7, 3, 29, 17, 13, 17, 5, 7, 3, 5, 19, 17, 11, 7, 3, 5, 13, 11, 5, 3, 5, 5, 43, 23, 19, 31, 11, 7, 3, 5, 7, 3, 3, 7, 3, 41, 5, 61, 29, 41, 37]
private lemma chunk27 : ∀ q : ℕ, q % 2 = 1 → 2703 ≤ q → q < 2803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 2703 wits27 (by omega) rfl
private def wits28 : List ℕ := [17, 13, 37, 5, 17, 13, 11, 5, 3, 5, 5, 3, 3, 11, 7, 3, 13, 19, 5, 7, 3, 3, 7, 3, 41, 5, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 29, 29, 43, 17, 13, 13, 5, 5, 19, 5, 11, 7, 3, 5]
private lemma chunk28 : ∀ q : ℕ, q % 2 = 1 → 2803 ≤ q → q < 2903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 2803 wits28 (by omega) rfl
private def wits29 : List ℕ := [7, 3, 7, 3, 5, 13, 13, 5, 5, 7, 3, 7, 3, 3, 5, 3, 11, 5, 3, 41, 11, 7, 3, 5, 37, 17, 13, 13, 5, 5, 13, 23, 5, 43, 11, 7, 3, 53, 23, 19, 41, 11, 7, 3, 5, 43, 17, 13, 13, 5]
private lemma chunk29 : ∀ q : ℕ, q % 2 = 1 → 2903 ≤ q → q < 3003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 2903 wits29 (by omega) rfl
private def wits30 : List ℕ := [5, 19, 23, 11, 7, 3, 7, 3, 5, 5, 7, 3, 13, 31, 5, 7, 3, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 11, 5, 3, 17, 5, 31, 5, 13, 19, 5, 11, 7, 3, 23, 19, 17, 11, 7, 3, 5, 19]
private lemma chunk30 : ∀ q : ℕ, q % 2 = 1 → 3003 ≤ q → q < 3103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 3003 wits30 (by omega) rfl
private def wits31 : List ℕ := [5, 7, 3, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 23, 5, 13, 11, 5, 3, 41, 5, 7, 3, 5, 7, 3, 7, 3, 5, 11, 7, 3, 5, 3, 5, 7, 3, 5, 11, 7, 3, 7, 3, 23, 19]
private lemma chunk31 : ∀ q : ℕ, q % 2 = 1 → 3103 ≤ q → q < 3203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 3103 wits31 (by omega) rfl
private def wits32 : List ℕ := [43, 11, 7, 3, 5, 23, 19, 17, 11, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 47, 5, 31, 53, 23, 19, 23, 11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 3, 17, 5, 7, 3, 7, 3, 3, 17, 13, 17, 5, 61, 5]
private lemma chunk32 : ∀ q : ℕ, q % 2 = 1 → 3203 ≤ q → q < 3303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 3203 wits32 (by omega) rfl
private def wits33 : List ℕ := [13, 43, 5, 19, 31, 11, 7, 3, 23, 11, 7, 3, 5, 3, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 23, 5, 19, 11, 7, 3, 3, 23, 19, 17, 11, 7, 3, 17, 13, 11, 5, 3, 11, 5, 3, 29, 5, 31]
private lemma chunk33 : ∀ q : ℕ, q % 2 = 1 → 3303 ≤ q → q < 3403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 3303 wits33 (by omega) rfl
private def wits34 : List ℕ := [17, 13, 13, 5, 5, 3, 3, 7, 3, 29, 11, 7, 3, 5, 7, 3, 13, 37, 5, 17, 13, 17, 5, 13, 5, 5, 7, 3, 29, 37, 23, 17, 13, 11, 5, 3, 11, 5, 3, 5, 5, 7, 3, 5, 19, 5, 7, 3, 3, 11]
private lemma chunk34 : ∀ q : ℕ, q % 2 = 1 → 3403 ≤ q → q < 3503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 3403 wits34 (by omega) rfl
private def wits35 : List ℕ := [7, 3, 5, 61, 5, 13, 13, 5, 5, 37, 11, 7, 3, 11, 7, 3, 59, 5, 31, 47, 17, 13, 83, 5, 7, 3, 11, 7, 3, 5, 3, 29, 17, 13, 17, 5, 37, 5, 19, 31, 11, 7, 3, 29, 5, 7, 3, 13, 13, 5]
private lemma chunk35 : ∀ q : ℕ, q % 2 = 1 → 3503 ≤ q → q < 3603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 3503 wits35 (by omega) rfl
private def wits36 : List ℕ := [5, 3, 5, 11, 7, 3, 7, 3, 5, 5, 7, 3, 29, 73, 47, 17, 13, 23, 5, 67, 11, 7, 3, 11, 5, 3, 11, 7, 3, 11, 5, 3, 17, 11, 7, 3, 19, 79, 11, 7, 3, 23, 19, 73, 11, 7, 3, 17, 13, 31]
private lemma chunk36 : ∀ q : ℕ, q % 2 = 1 → 3603 ≤ q → q < 3703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 3603 wits36 (by omega) rfl
private def wits37 : List ℕ := [5, 7, 3, 41, 11, 7, 3, 17, 13, 17, 5, 7, 3, 19, 19, 11, 7, 3, 3, 5, 3, 17, 5, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 3, 5, 3, 11, 5, 3, 11, 7, 3, 3, 5, 7, 3, 13, 13, 5, 5]
private lemma chunk37 : ∀ q : ℕ, q % 2 = 1 → 3703 ≤ q → q < 3803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 3703 wits37 (by omega) rfl
private def wits38 : List ℕ := [37, 11, 7, 3, 17, 13, 13, 5, 5, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 5, 5, 13, 5, 5, 127, 11, 7, 3, 5, 5, 31, 11, 7, 3, 11, 7, 3, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 23, 19, 71]
private lemma chunk38 : ∀ q : ℕ, q % 2 = 1 → 3803 ≤ q → q < 3903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 3803 wits38 (by omega) rfl
private def wits39 : List ℕ := [11, 7, 3, 5, 7, 3, 11, 7, 3, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 19, 41, 11, 7, 3, 5, 13, 17, 5, 19, 5, 7, 3, 3, 11, 7, 3, 13, 127, 5, 31, 43, 23, 19, 31, 11, 7, 3, 17, 11, 7]
private lemma chunk39 : ∀ q : ℕ, q % 2 = 1 → 3903 ≤ q → q < 4003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 3903 wits39 (by omega) rfl
private def wits40 : List ℕ := [3, 7, 3, 41, 17, 13, 23, 5, 31, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 5, 3, 3, 7, 3, 59, 5, 7, 3, 5, 97, 41, 17, 13, 23, 5, 73, 11, 7, 3, 5, 5, 61, 5, 13, 37, 5, 19, 37, 11, 7]
private lemma chunk40 : ∀ q : ℕ, q % 2 = 1 → 4003 ≤ q → q < 4103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 4003 wits40 (by omega) rfl
private def wits41 : List ℕ := [3, 11, 5, 3, 11, 5, 3, 3, 5, 31, 17, 13, 19, 5, 7, 3, 3, 13, 13, 5, 5, 3, 3, 13, 61, 5, 7, 3, 11, 7, 3, 23, 19, 31, 11, 7, 3, 23, 5, 7, 3, 7, 3, 11, 5, 3, 29, 29, 31, 17]
private lemma chunk41 : ∀ q : ℕ, q % 2 = 1 → 4103 ≤ q → q < 4203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 4103 wits41 (by omega) rfl
private def wits42 : List ℕ := [13, 13, 5, 5, 7, 3, 13, 13, 5, 5, 67, 11, 7, 3, 5, 47, 31, 47, 23, 19, 41, 11, 7, 3, 11, 7, 3, 7, 3, 5, 11, 7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 17, 11, 7, 3, 11, 7]
private lemma chunk42 : ∀ q : ℕ, q % 2 = 1 → 4203 ≤ q → q < 4303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 4203 wits42 (by omega) rfl
private def wits43 : List ℕ := [3, 13, 13, 5, 5, 3, 11, 7, 3, 5, 17, 13, 23, 5, 7, 3, 7, 3, 3, 7, 3, 3, 5, 43, 5, 7, 3, 5, 13, 19, 5, 7, 3, 3, 5, 7, 3, 7, 3, 17, 13, 13, 5, 5, 37, 17, 13, 13, 5, 5]
private lemma chunk43 : ∀ q : ℕ, q % 2 = 1 → 4303 ≤ q → q < 4403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 4303 wits43 (by omega) rfl
private def wits44 : List ℕ := [13, 11, 5, 3, 17, 5, 7, 3, 11, 7, 3, 11, 7, 3, 5, 67, 17, 13, 73, 5, 7, 3, 29, 31, 31, 17, 13, 19, 5, 7, 3, 3, 7, 3, 29, 5, 13, 17, 5, 7, 3, 29, 37, 23, 17, 13, 11, 5, 3, 5]
private lemma chunk44 : ∀ q : ℕ, q % 2 = 1 → 4403 ≤ q → q < 4503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 4403 wits44 (by omega) rfl
private def wits45 : List ℕ := [5, 3, 29, 11, 7, 3, 11, 7, 3, 7, 3, 17, 5, 79, 5, 37, 67, 17, 13, 79, 5, 13, 43, 5, 7, 3, 17, 13, 19, 5, 7, 3, 3, 13, 19, 5, 7, 3, 3, 11, 7, 3, 7, 3, 5, 13, 13, 5, 5, 7]
private lemma chunk45 : ∀ q : ℕ, q % 2 = 1 → 4503 ≤ q → q < 4603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 4503 wits45 (by omega) rfl
private def wits46 : List ℕ := [3, 11, 7, 3, 5, 13, 11, 5, 3, 41, 11, 7, 3, 19, 19, 11, 7, 3, 3, 11, 7, 3, 17, 13, 17, 5, 13, 5, 5, 19, 11, 7, 3, 3, 7, 3, 41, 17, 13, 29, 5, 7, 3, 13, 31, 5, 7, 3, 5, 11]
private lemma chunk46 : ∀ q : ℕ, q % 2 = 1 → 4603 ≤ q → q < 4703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 4603 wits46 (by omega) rfl
private def wits47 : List ℕ := [7, 3, 5, 3, 11, 5, 3, 3, 23, 19, 17, 11, 7, 3, 5, 7, 3, 5, 13, 29, 5, 7, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 5, 13, 5, 5, 37, 47, 29, 61, 47, 17, 13, 23, 5, 37, 11, 7, 3, 11]
private lemma chunk47 : ∀ q : ℕ, q % 2 = 1 → 4703 ≤ q → q < 4803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 4703 wits47 (by omega) rfl
private def wits48 : List ℕ := [7, 3, 5, 5, 7, 3, 13, 43, 5, 7, 3, 11, 7, 3, 17, 11, 7, 3, 11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 11, 7, 3, 5, 5, 7, 3, 17, 13, 11, 5, 3, 11, 7, 3, 5, 5, 13, 17, 5, 31]
private lemma chunk48 : ∀ q : ℕ, q % 2 = 1 → 4803 ≤ q → q < 4903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 4803 wits48 (by omega) rfl
private def wits49 : List ℕ := [5, 7, 3, 11, 7, 3, 3, 5, 13, 17, 5, 7, 3, 13, 61, 5, 13, 13, 5, 5, 37, 11, 7, 3, 5, 17, 13, 17, 5, 7, 3, 11, 7, 3, 7, 3, 17, 13, 79, 5, 7, 3, 137, 29, 79, 23, 17, 13, 11, 5]
private lemma chunk49 : ∀ q : ℕ, q % 2 = 1 → 4903 ≤ q → q < 5003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 4903 wits49 (by omega) rfl
private def wits50 : List ℕ := [3, 29, 23, 19, 17, 11, 7, 3, 23, 19, 23, 11, 7, 3, 5, 3, 23, 5, 13, 11, 5, 3, 5, 5, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 17, 5, 13, 5, 5, 7, 3, 7, 3, 3, 11, 7, 3, 17, 13, 41]
private lemma chunk50 : ∀ q : ℕ, q % 2 = 1 → 5003 ≤ q → q < 5103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 5003 wits50 (by omega) rfl
private def wits51 : List ℕ := [5, 13, 29, 5, 31, 17, 13, 13, 5, 5, 7, 3, 5, 13, 5, 5, 3, 29, 11, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 11, 5, 3, 3, 5, 157, 11, 7, 3, 11, 7, 3, 29, 17, 13, 17, 5, 37, 5, 29, 31]
private lemma chunk51 : ∀ q : ℕ, q % 2 = 1 → 5103 ≤ q → q < 5203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 5103 wits51 (by omega) rfl
private def wits52 : List ℕ := [23, 17, 13, 11, 5, 3, 3, 19, 19, 11, 7, 3, 3, 5, 37, 11, 7, 3, 23, 5, 13, 11, 5, 3, 11, 7, 3, 17, 11, 7, 3, 29, 67, 29, 17, 13, 17, 5, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 3, 5]
private lemma chunk52 : ∀ q : ℕ, q % 2 = 1 → 5203 ≤ q → q < 5303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 5203 wits52 (by omega) rfl
private def wits53 : List ℕ := [7, 3, 13, 13, 5, 5, 37, 5, 13, 67, 5, 7, 3, 5, 5, 43, 17, 13, 13, 5, 5, 19, 17, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 43, 11, 7, 3, 17, 13, 19, 5, 11, 7, 3, 7, 3, 41, 5, 61, 29]
private lemma chunk53 : ∀ q : ℕ, q % 2 = 1 → 5303 ≤ q → q < 5403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 5303 wits53 (by omega) rfl
private def wits54 : List ℕ := [31, 37, 17, 13, 31, 5, 7, 3, 23, 5, 7, 3, 5, 3, 5, 17, 13, 17, 5, 7, 3, 13, 43, 5, 7, 3, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 7, 3, 29, 11, 7, 3, 5, 79, 5, 7, 3, 53, 5, 67]
private lemma chunk54 : ∀ q : ℕ, q % 2 = 1 → 5403 ≤ q → q < 5503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 5403 wits54 (by omega) rfl
private def wits55 : List ℕ := [41, 17, 13, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 7, 3, 19, 19, 11, 7, 3, 3, 13, 37, 5, 19, 37, 11, 7, 3, 11, 5, 3, 11, 5, 3, 3, 19, 31, 11, 7, 3, 41, 11]
private lemma chunk55 : ∀ q : ℕ, q % 2 = 1 → 5503 ≤ q → q < 5603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 5503 wits55 (by omega) rfl
private def wits56 : List ℕ := [7, 3, 29, 43, 17, 13, 13, 5, 5, 19, 5, 7, 3, 3, 11, 7, 3, 5, 43, 5, 13, 31, 5, 13, 19, 5, 7, 3, 3, 7, 3, 23, 17, 13, 11, 5, 3, 29, 11, 7, 3, 13, 19, 5, 11, 7, 3, 5, 13, 41]
private lemma chunk56 : ∀ q : ℕ, q % 2 = 1 → 5603 ≤ q → q < 5703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 5603 wits56 (by omega) rfl
private def wits57 : List ℕ := [5, 13, 23, 5, 61, 11, 7, 3, 5, 5, 37, 17, 13, 13, 5, 5, 13, 17, 5, 7, 3, 7, 3, 5, 17, 13, 17, 5, 31, 5, 23, 19, 17, 11, 7, 3, 29, 43, 29, 17, 13, 17, 5, 19, 5, 7, 3, 3, 19, 19]
private lemma chunk57 : ∀ q : ℕ, q % 2 = 1 → 5703 ≤ q → q < 5803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 5703 wits57 (by omega) rfl
private def wits58 : List ℕ := [11, 7, 3, 3, 11, 7, 3, 23, 19, 47, 11, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 11, 5, 3, 17, 11, 7, 3, 13, 61, 5, 13, 43, 5, 37, 31, 29, 23, 19, 17, 11, 7, 3, 5, 7, 3, 11, 7, 3, 5]
private lemma chunk58 : ∀ q : ℕ, q % 2 = 1 → 5803 ≤ q → q < 5903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 5803 wits58 (by omega) rfl
private def wits59 : List ℕ := [7, 3, 7, 3, 5, 5, 3, 5, 29, 61, 17, 13, 13, 5, 5, 31, 17, 13, 19, 5, 11, 7, 3, 5, 7, 3, 13, 13, 5, 5, 7, 3, 5, 3, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 5, 127, 17, 13, 13, 5]
private lemma chunk59 : ∀ q : ℕ, q % 2 = 1 → 5903 ≤ q → q < 6003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 5903 wits59 (by omega) rfl
private def wits60 : List ℕ := [5, 31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 23, 17, 13, 11, 5, 3, 23, 19, 19, 11, 7, 3, 3, 5, 3, 3, 5, 31, 41, 17, 13, 23, 5, 7, 3, 7, 3, 3, 41, 31, 41, 23, 19, 29, 11, 7, 3, 5, 37]
private lemma chunk60 : ∀ q : ℕ, q % 2 = 1 → 6003 ≤ q → q < 6103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 6003 wits60 (by omega) rfl
private def wits61 : List ℕ := [5, 17, 13, 23, 5, 13, 11, 5, 3, 11, 5, 3, 23, 5, 7, 3, 7, 3, 3, 7, 3, 11, 7, 3, 41, 17, 13, 29, 5, 7, 3, 13, 13, 5, 5, 31, 23, 19, 19, 11, 7, 3, 3, 13, 19, 5, 11, 7, 3, 7]
private lemma chunk61 : ∀ q : ℕ, q % 2 = 1 → 6103 ≤ q → q < 6203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 6103 wits61 (by omega) rfl
private def wits62 : List ℕ := [3, 3, 7, 3, 11, 7, 3, 3, 13, 31, 5, 7, 3, 29, 11, 7, 3, 5, 13, 5, 5, 7, 3, 5, 37, 5, 7, 3, 23, 5, 13, 11, 5, 3, 5, 7, 3, 23, 11, 7, 3, 7, 3, 5, 7, 3, 11, 7, 3, 11]
private lemma chunk62 : ∀ q : ℕ, q % 2 = 1 → 6203 ≤ q → q < 6303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 6203 wits62 (by omega) rfl
private def wits63 : List ℕ := [5, 3, 5, 19, 19, 11, 7, 3, 3, 5, 7, 3, 5, 13, 41, 5, 19, 23, 11, 7, 3, 7, 3, 5, 11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 67, 11, 7, 3, 5, 19, 43, 11, 7, 3, 17, 5, 19, 5, 11, 7]
private lemma chunk63 : ∀ q : ℕ, q % 2 = 1 → 6303 ≤ q → q < 6403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 6303 wits63 (by omega) rfl
private def wits64 : List ℕ := [3, 11, 7, 3, 7, 3, 11, 7, 3, 11, 7, 3, 53, 31, 31, 23, 19, 19, 11, 7, 3, 3, 5, 13, 5, 5, 7, 3, 5, 19, 41, 11, 7, 3, 11, 7, 3, 5, 43, 5, 7, 3, 5, 5, 19, 17, 11, 7, 3, 5]
private lemma chunk64 : ∀ q : ℕ, q % 2 = 1 → 6403 ≤ q → q < 6503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 6403 wits64 (by omega) rfl
private def wits65 : List ℕ := [3, 23, 19, 19, 11, 7, 3, 3, 5, 7, 3, 13, 67, 5, 31, 37, 23, 19, 31, 11, 7, 3, 5, 5, 7, 3, 11, 7, 3, 5, 37, 17, 13, 13, 5, 5, 13, 5, 5, 67, 5, 7, 3, 5, 5, 31, 29, 23, 19, 17]
private lemma chunk65 : ∀ q : ℕ, q % 2 = 1 → 6503 ≤ q → q < 6603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 6503 wits65 (by omega) rfl
private def wits66 : List ℕ := [11, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 17, 5, 73, 5, 31, 43, 17, 13, 31, 5, 7, 3, 11, 7, 3, 3, 13, 13, 5, 5, 7, 3, 29, 79, 53, 17, 13, 23, 5, 31, 11, 7, 3, 17, 11, 7, 3, 13, 19]
private lemma chunk66 : ∀ q : ℕ, q % 2 = 1 → 6603 ≤ q → q < 6703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 6603 wits66 (by omega) rfl
private def wits67 : List ℕ := [5, 7, 3, 3, 19, 31, 11, 7, 3, 71, 5, 7, 3, 5, 7, 3, 7, 3, 59, 5, 13, 23, 5, 79, 11, 7, 3, 23, 5, 31, 11, 7, 3, 29, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 31, 5, 7, 3, 29, 11]
private lemma chunk67 : ∀ q : ℕ, q % 2 = 1 → 6703 ≤ q → q < 6803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 6703 wits67 (by omega) rfl
private def wits68 : List ℕ := [7, 3, 5, 31, 5, 7, 3, 47, 11, 7, 3, 19, 37, 11, 7, 3, 11, 5, 3, 5, 5, 3, 3, 11, 7, 3, 11, 7, 3, 7, 3, 29, 17, 13, 17, 5, 7, 3, 5, 19, 23, 11, 7, 3, 7, 3, 17, 5, 31, 5]
private lemma chunk68 : ∀ q : ℕ, q % 2 = 1 → 6803 ≤ q → q < 6903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 6803 wits68 (by omega) rfl
private def wits69 : List ℕ := [23, 19, 17, 11, 7, 3, 11, 7, 3, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 11, 5, 3, 29, 29, 67, 17, 13, 13, 5, 5, 31, 29, 23, 19, 17, 11, 7, 3, 11, 7]
private lemma chunk69 : ∀ q : ℕ, q % 2 = 1 → 6903 ≤ q → q < 7003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 6903 wits69 (by omega) rfl
private def wits70 : List ℕ := [3, 19, 19, 11, 7, 3, 3, 17, 13, 29, 5, 7, 3, 13, 19, 5, 11, 7, 3, 5, 67, 17, 13, 61, 5, 37, 43, 29, 31, 31, 17, 13, 19, 5, 7, 3, 3, 5, 19, 11, 7, 3, 3, 19, 61, 11, 7, 3, 23, 5]
private lemma chunk70 : ∀ q : ℕ, q % 2 = 1 → 7003 ≤ q → q < 7103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 7003 wits70 (by omega) rfl
private def wits71 : List ℕ := [37, 11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 31, 67, 23, 19, 37, 11, 7, 3, 11, 7, 3, 29, 5, 19, 17, 11, 7, 3, 5, 43, 11, 7, 3, 5, 23, 19, 47, 11, 7, 3, 17, 13, 11, 5, 3, 11, 7, 3, 5]
private lemma chunk71 : ∀ q : ℕ, q % 2 = 1 → 7103 ≤ q → q < 7203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 7103 wits71 (by omega) rfl
private def wits72 : List ℕ := [5, 13, 5, 5, 67, 5, 7, 3, 11, 5, 3, 11, 7, 3, 17, 13, 19, 5, 11, 7, 3, 13, 43, 5, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 7, 3, 7, 3, 3, 29, 61, 23, 17, 13, 11, 5, 3, 59, 23, 19]
private lemma chunk72 : ∀ q : ℕ, q % 2 = 1 → 7203 ≤ q → q < 7303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 7203 wits72 (by omega) rfl
private def wits73 : List ℕ := [23, 11, 7, 3, 5, 3, 3, 5, 19, 11, 7, 3, 3, 11, 7, 3, 13, 43, 5, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 19, 5, 7, 3, 3, 5, 7, 3, 5, 13, 5, 5, 13, 5, 5, 31, 11, 7, 3, 23, 11]
private lemma chunk73 : ∀ q : ℕ, q % 2 = 1 → 7303 ≤ q → q < 7403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 7303 wits73 (by omega) rfl
private def wits74 : List ℕ := [7, 3, 7, 3, 5, 5, 13, 17, 5, 37, 5, 17, 13, 11, 5, 3, 17, 5, 13, 5, 5, 7, 3, 31, 37, 17, 13, 37, 5, 7, 3, 17, 5, 13, 5, 5, 7, 3, 11, 7, 3, 13, 43, 5, 31, 31, 23, 19, 19, 11]
private lemma chunk74 : ∀ q : ℕ, q % 2 = 1 → 7403 ≤ q → q < 7503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 7403 wits74 (by omega) rfl
private def wits75 : List ℕ := [7, 3, 3, 13, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 11, 7, 3, 3, 5, 19, 5, 11, 7, 3, 5, 31, 11, 7, 3, 17, 5, 7, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 13, 109, 5, 7, 3, 5, 19, 31]
private lemma chunk75 : ∀ q : ℕ, q % 2 = 1 → 7503 ≤ q → q < 7603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 7503 wits75 (by omega) rfl
private def wits76 : List ℕ := [11, 7, 3, 23, 5, 7, 3, 7, 3, 17, 13, 13, 5, 5, 7, 3, 7, 3, 11, 5, 3, 17, 5, 31, 5, 7, 3, 5, 11, 7, 3, 19, 43, 11, 7, 3, 11, 5, 3, 11, 7, 3, 3, 5, 19, 5, 11, 7, 3, 11]
private lemma chunk76 : ∀ q : ℕ, q % 2 = 1 → 7603 ≤ q → q < 7703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 7603 wits76 (by omega) rfl
private def wits77 : List ℕ := [7, 3, 13, 43, 5, 13, 13, 5, 5, 19, 5, 11, 7, 3, 5, 7, 3, 19, 19, 11, 7, 3, 3, 13, 67, 5, 17, 13, 23, 5, 43, 11, 7, 3, 17, 5, 19, 5, 11, 7, 3, 11, 7, 3, 19, 43, 11, 7, 3, 5]
private lemma chunk77 : ∀ q : ℕ, q % 2 = 1 → 7703 ≤ q → q < 7803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 7703 wits77 (by omega) rfl
private def wits78 : List ℕ := [13, 19, 5, 11, 7, 3, 11, 7, 3, 5, 3, 11, 7, 3, 5, 5, 13, 5, 5, 67, 41, 37, 37, 29, 29, 31, 17, 13, 13, 5, 5, 3, 3, 11, 7, 3, 11, 7, 3, 5, 7, 3, 13, 13, 5, 5, 7, 3, 5, 7]
private lemma chunk78 : ∀ q : ℕ, q % 2 = 1 → 7803 ≤ q → q < 7903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 7803 wits78 (by omega) rfl
private def wits79 : List ℕ := [3, 7, 3, 5, 37, 61, 29, 43, 43, 17, 13, 31, 5, 19, 19, 11, 7, 3, 3, 5, 3, 11, 7, 3, 5, 7, 3, 5, 5, 37, 11, 7, 3, 53, 17, 13, 23, 5, 13, 11, 5, 3, 17, 13, 19, 5, 11, 7, 3, 5]
private lemma chunk79 : ∀ q : ℕ, q % 2 = 1 → 7903 ≤ q → q < 8003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 7903 wits79 (by omega) rfl
private def wits80 : List ℕ := [61, 23, 19, 43, 11, 7, 3, 23, 19, 19, 11, 7, 3, 3, 5, 3, 3, 13, 13, 5, 5, 7, 3, 5, 37, 5, 17, 13, 23, 5, 13, 11, 5, 3, 41, 37, 37, 29, 29, 31, 17, 13, 13, 5, 5, 3, 3, 23, 19, 29]
private lemma chunk80 : ∀ q : ℕ, q % 2 = 1 → 8003 ≤ q → q < 8103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 8003 wits80 (by omega) rfl
private def wits81 : List ℕ := [11, 7, 3, 5, 7, 3, 19, 19, 11, 7, 3, 3, 13, 43, 5, 7, 3, 59, 23, 19, 47, 11, 7, 3, 17, 13, 23, 5, 31, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 11, 7, 3, 29, 31, 31, 17, 13, 19]
private lemma chunk81 : ∀ q : ℕ, q % 2 = 1 → 8103 ≤ q → q < 8203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 8103 wits81 (by omega) rfl
private def wits82 : List ℕ := [5, 7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 3, 23, 19, 19, 11, 7, 3, 3, 5, 7, 3, 53, 31, 17, 13, 19, 5, 11, 7, 3, 17, 13, 23, 5, 7, 3, 7, 3, 5, 7, 3, 29, 29, 37, 17, 13, 13, 5, 5]
private lemma chunk82 : ∀ q : ℕ, q % 2 = 1 → 8203 ≤ q → q < 8303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 8203 wits82 (by omega) rfl
private def wits83 : List ℕ := [13, 23, 5, 13, 11, 5, 3, 17, 11, 7, 3, 7, 3, 3, 11, 7, 3, 17, 13, 11, 5, 3, 5, 5, 61, 23, 19, 73, 11, 7, 3, 11, 7, 3, 5, 13, 13, 5, 5, 61, 113, 17, 13, 53, 5, 37, 41, 17, 13, 29]
private lemma chunk83 : ∀ q : ℕ, q % 2 = 1 → 8303 ≤ q → q < 8403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 8303 wits83 (by omega) rfl
private def wits84 : List ℕ := [5, 13, 17, 5, 7, 3, 13, 37, 5, 29, 37, 29, 17, 13, 17, 5, 13, 5, 5, 7, 3, 11, 7, 3, 19, 31, 11, 7, 3, 5, 5, 7, 3, 5, 37, 17, 13, 67, 5, 17, 13, 11, 5, 3, 5, 7, 3, 17, 13, 19]
private lemma chunk84 : ∀ q : ℕ, q % 2 = 1 → 8403 ≤ q → q < 8503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 8403 wits84 (by omega) rfl
private def wits85 : List ℕ := [5, 11, 7, 3, 5, 3, 3, 7, 3, 5, 7, 3, 23, 19, 31, 11, 7, 3, 29, 11, 7, 3, 5, 19, 5, 11, 7, 3, 5, 37, 11, 7, 3, 29, 17, 13, 17, 5, 31, 5, 17, 13, 17, 5, 7, 3, 13, 13, 5, 5]
private lemma chunk85 : ∀ q : ℕ, q % 2 = 1 → 8503 ≤ q → q < 8603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 8503 wits85 (by omega) rfl
private def wits86 : List ℕ := [3, 29, 17, 13, 17, 5, 61, 5, 19, 79, 11, 7, 3, 41, 29, 61, 23, 17, 13, 11, 5, 3, 5, 19, 19, 11, 7, 3, 3, 5, 7, 3, 7, 3, 17, 5, 37, 5, 19, 31, 11, 7, 3, 5, 5, 3, 3, 7, 3, 17]
private lemma chunk86 : ∀ q : ℕ, q % 2 = 1 → 8603 ≤ q → q < 8703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 8603 wits86 (by omega) rfl
private def wits87 : List ℕ := [11, 7, 3, 13, 61, 5, 13, 37, 5, 7, 3, 17, 13, 13, 5, 5, 7, 3, 5, 7, 3, 7, 3, 11, 7, 3, 29, 5, 61, 17, 13, 43, 5, 13, 31, 5, 19, 19, 11, 7, 3, 3, 5, 3, 17, 11, 7, 3, 11, 7]
private lemma chunk87 : ∀ q : ℕ, q % 2 = 1 → 8703 ≤ q → q < 8803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 8703 wits87 (by omega) rfl
private def wits88 : List ℕ := [3, 13, 13, 5, 5, 31, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 11, 7, 3, 31, 43, 17, 13, 31, 5, 7, 3, 23, 11, 7, 3, 7, 3, 11, 5, 3, 11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 17, 13, 29, 5]
private lemma chunk88 : ∀ q : ℕ, q % 2 = 1 → 8803 ≤ q → q < 8903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 8803 wits88 (by omega) rfl
private def wits89 : List ℕ := [31, 17, 13, 19, 5, 11, 7, 3, 13, 61, 5, 13, 37, 5, 19, 37, 11, 7, 3, 29, 5, 13, 17, 5, 7, 3, 11, 7, 3, 7, 3, 29, 5, 19, 17, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 3, 23, 19, 43, 11]
private lemma chunk89 : ∀ q : ℕ, q % 2 = 1 → 8903 ≤ q → q < 9003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 8903 wits89 (by omega) rfl
private def wits90 : List ℕ := [7, 3, 29, 23, 19, 17, 11, 7, 3, 5, 3, 11, 5, 3, 59, 11, 7, 3, 11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 5, 5, 3, 47, 5, 7, 3, 19, 37, 11, 7, 3, 11, 7, 3, 17, 5, 43, 5, 13, 31]
private lemma chunk90 : ∀ q : ℕ, q % 2 = 1 → 9003 ≤ q → q < 9103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 9003 wits90 (by omega) rfl
private def wits91 : List ℕ := [5, 7, 3, 5, 7, 3, 3, 17, 13, 11, 5, 3, 3, 11, 7, 3, 17, 13, 11, 5, 3, 11, 7, 3, 5, 5, 3, 53, 11, 7, 3, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 31, 5, 19, 19, 11, 7, 3, 3, 11]
private lemma chunk91 : ∀ q : ℕ, q % 2 = 1 → 9103 ≤ q → q < 9203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 9103 wits91 (by omega) rfl
private def wits92 : List ℕ := [7, 3, 13, 43, 5, 7, 3, 5, 5, 19, 5, 7, 3, 3, 19, 37, 11, 7, 3, 11, 7, 3, 23, 5, 19, 11, 7, 3, 3, 17, 13, 11, 5, 3, 11, 7, 3, 29, 29, 31, 17, 13, 13, 5, 5, 7, 3, 23, 19, 59]
private lemma chunk92 : ∀ q : ℕ, q % 2 = 1 → 9203 ≤ q → q < 9303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 9203 wits92 (by omega) rfl
private def wits93 : List ℕ := [11, 7, 3, 19, 79, 11, 7, 3, 23, 19, 67, 11, 7, 3, 17, 5, 31, 5, 13, 19, 5, 11, 7, 3, 11, 7, 3, 5, 13, 71, 5, 13, 23, 5, 7, 3, 7, 3, 29, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 37]
private lemma chunk93 : ∀ q : ℕ, q % 2 = 1 → 9303 ≤ q → q < 9403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 9303 wits93 (by omega) rfl
private def wits94 : List ℕ := [53, 29, 97, 41, 17, 13, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 29, 37, 41, 17, 13, 23, 5, 13, 11, 5, 3, 3, 29, 37, 47, 17, 13, 41, 5, 13, 23, 5, 43, 11, 7, 3, 5, 23, 19, 23, 11, 7, 3, 7]
private lemma chunk94 : ∀ q : ℕ, q % 2 = 1 → 9403 ≤ q → q < 9503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 9403 wits94 (by omega) rfl
private def wits95 : List ℕ := [3, 3, 17, 13, 29, 5, 7, 3, 13, 31, 5, 19, 19, 11, 7, 3, 3, 5, 3, 5, 53, 31, 47, 23, 19, 101, 11, 7, 3, 17, 13, 11, 5, 3, 41, 11, 7, 3, 5, 19, 17, 11, 7, 3, 29, 73, 17, 13, 13, 5]
private lemma chunk95 : ∀ q : ℕ, q % 2 = 1 → 9503 ≤ q → q < 9603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 9503 wits95 (by omega) rfl
private def wits96 : List ℕ := [5, 3, 5, 13, 37, 5, 7, 3, 11, 7, 3, 17, 5, 31, 5, 7, 3, 59, 11, 7, 3, 11, 7, 3, 7, 3, 23, 5, 61, 11, 7, 3, 47, 41, 31, 41, 23, 19, 23, 11, 7, 3, 5, 3, 5, 5, 13, 23, 5, 19]
private lemma chunk96 : ∀ q : ℕ, q % 2 = 1 → 9603 ≤ q → q < 9703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 9603 wits96 (by omega) rfl
private def wits97 : List ℕ := [11, 7, 3, 3, 5, 3, 3, 7, 3, 5, 11, 7, 3, 5, 7, 3, 7, 3, 5, 7, 3, 11, 7, 3, 5, 37, 31, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 5, 13, 41, 5, 7, 3, 5, 79, 11, 7, 3, 5, 7]
private lemma chunk97 : ∀ q : ℕ, q % 2 = 1 → 9703 ≤ q → q < 9803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 9703 wits97 (by omega) rfl
private def wits98 : List ℕ := [3, 71, 47, 43, 59, 61, 31, 47, 23, 19, 41, 11, 7, 3, 19, 31, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 41, 5, 13, 23, 5, 13, 11, 5, 3, 5, 5, 31, 11, 7, 3, 23, 11, 7, 3, 7, 3, 11]
private lemma chunk98 : ∀ q : ℕ, q % 2 = 1 → 9803 ≤ q → q < 9903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 9803 wits98 (by omega) rfl
private def wits99 : List ℕ := [7, 3, 5, 23, 19, 17, 11, 7, 3, 11, 7, 3, 7, 3, 5, 23, 19, 17, 11, 7, 3, 23, 19, 29, 11, 7, 3, 5, 19, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5, 13, 11, 5, 3, 3, 13, 19]
private lemma chunk99 : ∀ q : ℕ, q % 2 = 1 → 9903 ≤ q → q < 10003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 9903 wits99 (by omega) rfl
private def wits100 : List ℕ := [5, 11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 13, 17, 5, 61, 5, 19, 43, 11, 7, 3, 11, 7, 3, 5, 7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 3, 11, 7, 3, 11, 7, 3, 3, 5, 19, 47, 11, 7, 3, 17]
private lemma chunk100 : ∀ q : ℕ, q % 2 = 1 → 10003 ≤ q → q < 10103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 10003 wits100 (by omega) rfl
private def wits101 : List ℕ := [13, 23, 5, 13, 11, 5, 3, 53, 11, 7, 3, 11, 7, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 29, 31, 17, 13, 13, 5, 5, 7, 3, 7, 3, 5, 7, 3, 3, 11, 7, 3, 19, 19, 11, 7, 3, 3, 5, 13, 5]
private lemma chunk101 : ∀ q : ℕ, q % 2 = 1 → 10103 ≤ q → q < 10203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 10103 wits101 (by omega) rfl
private def wits102 : List ℕ := [5, 31, 17, 13, 19, 5, 11, 7, 3, 37, 31, 29, 23, 19, 17, 11, 7, 3, 5, 61, 23, 17, 13, 11, 5, 3, 11, 7, 3, 11, 7, 3, 17, 5, 7, 3, 13, 73, 5, 31, 61, 23, 19, 61, 11, 7, 3, 5, 13, 37]
private lemma chunk102 : ∀ q : ℕ, q % 2 = 1 → 10203 ≤ q → q < 10303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 10203 wits102 (by omega) rfl
private def wits103 : List ℕ := [5, 17, 13, 23, 5, 13, 11, 5, 3, 89, 17, 13, 53, 5, 19, 41, 11, 7, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 31, 5, 13, 13, 5, 5, 3, 3, 5, 13, 11, 5, 3, 83, 11, 7, 3, 17, 13, 11, 5]
private lemma chunk103 : ∀ q : ℕ, q % 2 = 1 → 10303 ≤ q → q < 10403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 10303 wits103 (by omega) rfl
private def wits104 : List ℕ := [3, 47, 43, 31, 107, 23, 19, 23, 11, 7, 3, 7, 3, 29, 11, 7, 3, 5, 19, 5, 11, 7, 3, 5, 19, 23, 11, 7, 3, 7, 3, 17, 5, 43, 5, 13, 13, 5, 5, 19, 17, 11, 7, 3, 19, 31, 11, 7, 3, 11]
private lemma chunk104 : ∀ q : ℕ, q % 2 = 1 → 10403 ≤ q → q < 10503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 10403 wits104 (by omega) rfl
private def wits105 : List ℕ := [5, 3, 3, 5, 37, 5, 29, 67, 23, 17, 13, 11, 5, 3, 5, 23, 19, 47, 11, 7, 3, 11, 7, 3, 5, 37, 11, 7, 3, 17, 13, 13, 5, 5, 7, 3, 7, 3, 5, 7, 3, 17, 5, 13, 5, 5, 3, 17, 13, 19]
private lemma chunk105 : ∀ q : ℕ, q % 2 = 1 → 10503 ≤ q → q < 10603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 10503 wits105 (by omega) rfl
private def wits106 : List ℕ := [5, 11, 7, 3, 5, 43, 17, 13, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 5, 31, 31, 23, 19, 19, 11, 7, 3, 3, 5, 19, 53, 11, 7, 3, 5, 31, 29, 23, 19, 17, 11, 7, 3, 5, 19, 5, 7, 3, 3, 5]
private lemma chunk106 : ∀ q : ℕ, q % 2 = 1 → 10603 ≤ q → q < 10703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 10603 wits106 (by omega) rfl
private def wits107 : List ℕ := [13, 23, 5, 73, 11, 7, 3, 47, 29, 61, 41, 17, 13, 23, 5, 37, 11, 7, 3, 5, 5, 3, 5, 5, 19, 11, 7, 3, 3, 7, 3, 29, 23, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 11, 5, 3, 11, 5, 3, 11]
private lemma chunk107 : ∀ q : ℕ, q % 2 = 1 → 10703 ≤ q → q < 10803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 10703 wits107 (by omega) rfl
private def wits108 : List ℕ := [5, 3, 3, 29, 61, 23, 17, 13, 11, 5, 3, 11, 7, 3, 11, 7, 3, 53, 5, 19, 41, 11, 7, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 31, 5, 7, 3, 29, 5, 7, 3, 13, 43, 5, 13, 13, 5, 5, 19]
private lemma chunk108 : ∀ q : ℕ, q % 2 = 1 → 10803 ≤ q → q < 10903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 10803 wits108 (by omega) rfl
private def wits109 : List ℕ := [11, 7, 3, 3, 17, 13, 11, 5, 3, 17, 5, 13, 5, 5, 19, 5, 11, 7, 3, 11, 7, 3, 17, 13, 41, 5, 19, 23, 11, 7, 3, 7, 3, 5, 19, 31, 11, 7, 3, 29, 11, 7, 3, 13, 31, 5, 7, 3, 5, 11]
private lemma chunk109 : ∀ q : ℕ, q % 2 = 1 → 10903 ≤ q → q < 11003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 10903 wits109 (by omega) rfl
private def wits110 : List ℕ := [7, 3, 13, 13, 5, 5, 7, 3, 13, 31, 5, 13, 13, 5, 5, 7, 3, 5, 13, 11, 5, 3, 17, 11, 7, 3, 13, 19, 5, 7, 3, 3, 13, 19, 5, 7, 3, 3, 13, 31, 5, 19, 19, 11, 7, 3, 3, 53, 31, 71]
private lemma chunk110 : ∀ q : ℕ, q % 2 = 1 → 11003 ≤ q → q < 11103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 11003 wits110 (by omega) rfl
private def wits111 : List ℕ := [23, 19, 59, 11, 7, 3, 17, 13, 41, 5, 13, 23, 5, 13, 11, 5, 3, 3, 5, 61, 5, 13, 13, 5, 5, 37, 59, 29, 31, 47, 17, 13, 47, 5, 7, 3, 17, 13, 11, 5, 3, 11, 7, 3, 59, 5, 7, 3, 11, 7]
private lemma chunk111 : ∀ q : ℕ, q % 2 = 1 → 11103 ≤ q → q < 11203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 11103 wits111 (by omega) rfl
private def wits112 : List ℕ := [3, 23, 19, 23, 11, 7, 3, 7, 3, 5, 7, 3, 29, 11, 7, 3, 11, 7, 3, 19, 127, 11, 7, 3, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 17, 13, 13, 5, 5, 3, 47, 41, 31, 53, 23, 19, 23, 11]
private lemma chunk112 : ∀ q : ℕ, q % 2 = 1 → 11203 ≤ q → q < 11303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 11203 wits112 (by omega) rfl
private def wits113 : List ℕ := [7, 3, 5, 3, 17, 11, 7, 3, 5, 37, 5, 19, 37, 11, 7, 3, 29, 5, 13, 17, 5, 7, 3, 11, 7, 3, 7, 3, 3, 5, 13, 11, 5, 3, 41, 5, 19, 23, 11, 7, 3, 7, 3, 5, 5, 31, 17, 13, 13, 5]
private lemma chunk113 : ∀ q : ℕ, q % 2 = 1 → 11303 ≤ q → q < 11403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 11303 wits113 (by omega) rfl
private def wits114 : List ℕ := [5, 7, 3, 41, 31, 137, 23, 19, 23, 11, 7, 3, 5, 3, 59, 5, 7, 3, 23, 19, 107, 11, 7, 3, 5, 31, 11, 7, 3, 41, 11, 7, 3, 5, 19, 17, 11, 7, 3, 11, 7, 3, 19, 43, 11, 7, 3, 17, 5, 19]
private lemma chunk114 : ∀ q : ℕ, q % 2 = 1 → 11403 ≤ q → q < 11503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 11403 wits114 (by omega) rfl
private def wits115 : List ℕ := [5, 7, 3, 3, 5, 3, 11, 5, 3, 11, 7, 3, 3, 5, 19, 5, 11, 7, 3, 5, 13, 41, 5, 19, 29, 11, 7, 3, 13, 37, 5, 13, 67, 5, 17, 13, 17, 5, 31, 5, 7, 3, 23, 11, 7, 3, 7, 3, 3, 7]
private lemma chunk115 : ∀ q : ℕ, q % 2 = 1 → 11503 ≤ q → q < 11603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 11503 wits115 (by omega) rfl
private def wits116 : List ℕ := [3, 17, 13, 61, 5, 43, 61, 17, 13, 37, 5, 19, 37, 11, 7, 3, 23, 5, 13, 11, 5, 3, 3, 13, 19, 5, 11, 7, 3, 5, 7, 3, 5, 19, 29, 11, 7, 3, 11, 7, 3, 29, 43, 53, 17, 13, 41, 5, 19, 29]
private lemma chunk116 : ∀ q : ℕ, q % 2 = 1 → 11603 ≤ q → q < 11703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 11603 wits116 (by omega) rfl
private def wits117 : List ℕ := [11, 7, 3, 13, 37, 5, 17, 13, 59, 5, 13, 23, 5, 73, 11, 7, 3, 23, 19, 67, 11, 7, 3, 11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 11, 7, 3, 7, 3, 3, 5, 37, 11, 7, 3, 11, 7, 3, 5, 5, 7]
private lemma chunk117 : ∀ q : ℕ, q % 2 = 1 → 11703 ≤ q → q < 11803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 11703 wits117 (by omega) rfl
private def wits118 : List ℕ := [3, 13, 13, 5, 5, 3, 3, 29, 31, 29, 17, 13, 17, 5, 7, 3, 7, 3, 11, 5, 3, 29, 47, 43, 17, 13, 31, 5, 23, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 5, 7, 3, 53, 11, 7, 3, 11, 7, 3, 11]
private lemma chunk118 : ∀ q : ℕ, q % 2 = 1 → 11803 ≤ q → q < 11903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 11803 wits118 (by omega) rfl
private def wits119 : List ℕ := [7, 3, 5, 13, 5, 5, 3, 23, 19, 31, 11, 7, 3, 11, 7, 3, 3, 5, 31, 5, 7, 3, 5, 11, 7, 3, 7, 3, 11, 7, 3, 41, 23, 19, 29, 11, 7, 3, 13, 19, 5, 7, 3, 3, 11, 7, 3, 7, 3, 5]
private lemma chunk119 : ∀ q : ℕ, q % 2 = 1 → 11903 ≤ q → q < 12003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 11903 wits119 (by omega) rfl
private def wits120 : List ℕ := [13, 13, 5, 5, 7, 3, 13, 37, 5, 7, 3, 11, 7, 3, 29, 5, 7, 3, 5, 31, 5, 7, 3, 5, 5, 3, 3, 7, 3, 11, 7, 3, 3, 13, 37, 5, 19, 43, 11, 7, 3, 11, 5, 3, 41, 11, 7, 3, 5, 37]
private lemma chunk120 : ∀ q : ℕ, q % 2 = 1 → 12003 ≤ q → q < 12103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 12003 wits120 (by omega) rfl
private def wits121 : List ℕ := [17, 13, 37, 5, 7, 3, 17, 5, 13, 5, 5, 31, 83, 23, 19, 71, 11, 7, 3, 47, 31, 47, 23, 19, 71, 11, 7, 3, 11, 7, 3, 7, 3, 41, 17, 13, 23, 5, 13, 11, 5, 3, 5, 13, 31, 5, 17, 13, 23, 5]
private lemma chunk121 : ∀ q : ℕ, q % 2 = 1 → 12103 ≤ q → q < 12203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 12103 wits121 (by omega) rfl
private def wits122 : List ℕ := [7, 3, 5, 3, 17, 13, 13, 5, 5, 31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 7, 3, 29, 5, 7, 3, 13, 13, 5, 5, 43, 17, 13, 31, 5, 23, 19, 53, 11, 7, 3, 17, 13, 29]
private lemma chunk122 : ∀ q : ℕ, q % 2 = 1 → 12203 ≤ q → q < 12303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 12203 wits122 (by omega) rfl
private def wits123 : List ℕ := [5, 13, 17, 5, 37, 5, 29, 37, 53, 17, 13, 41, 5, 13, 29, 5, 7, 3, 5, 67, 5, 7, 3, 11, 7, 3, 23, 19, 31, 11, 7, 3, 29, 11, 7, 3, 13, 13, 5, 5, 43, 11, 7, 3, 11, 7, 3, 5, 11, 7]
private lemma chunk123 : ∀ q : ℕ, q % 2 = 1 → 12303 ≤ q → q < 12403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 12303 wits123 (by omega) rfl
private def wits124 : List ℕ := [3, 11, 7, 3, 19, 97, 11, 7, 3, 5, 5, 67, 5, 19, 61, 11, 7, 3, 11, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 13, 13, 5, 5, 7, 3, 11, 7, 3, 23, 19, 59, 11]
private lemma chunk124 : ∀ q : ℕ, q % 2 = 1 → 12403 ≤ q → q < 12503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 12403 wits124 (by omega) rfl
private def wits125 : List ℕ := [7, 3, 17, 13, 11, 5, 3, 3, 19, 31, 11, 7, 3, 29, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 19, 5, 7, 3, 3, 5, 37, 17, 13, 31, 5, 7, 3, 17, 5, 7, 3, 13, 73, 5, 7, 3, 29, 43, 31, 17]
private lemma chunk125 : ∀ q : ℕ, q % 2 = 1 → 12503 ≤ q → q < 12603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 12503 wits125 (by omega) rfl
private def wits126 : List ℕ := [13, 19, 5, 11, 7, 3, 7, 3, 5, 5, 7, 3, 7, 3, 41, 37, 31, 29, 23, 19, 17, 11, 7, 3, 5, 3, 11, 7, 3, 17, 13, 13, 5, 5, 7, 3, 7, 3, 53, 5, 7, 3, 17, 13, 29, 5, 19, 17, 11, 7]
private lemma chunk126 : ∀ q : ℕ, q % 2 = 1 → 12603 ≤ q → q < 12703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 12603 wits126 (by omega) rfl
private def wits127 : List ℕ := [3, 13, 43, 5, 17, 13, 17, 5, 19, 5, 7, 3, 3, 5, 7, 3, 53, 67, 59, 41, 37, 47, 29, 43, 59, 17, 13, 23, 5, 19, 11, 7, 3, 3, 19, 31, 11, 7, 3, 17, 11, 7, 3, 5, 7, 3, 11, 7, 3, 7]
private lemma chunk127 : ∀ q : ℕ, q % 2 = 1 → 12703 ≤ q → q < 12803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 12703 wits127 (by omega) rfl
private def wits128 : List ℕ := [3, 11, 7, 3, 11, 7, 3, 5, 5, 31, 11, 7, 3, 59, 5, 7, 3, 5, 163, 11, 7, 3, 23, 5, 31, 11, 7, 3, 23, 11, 7, 3, 7, 3, 5, 13, 13, 5, 5, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 17]
private lemma chunk128 : ∀ q : ℕ, q % 2 = 1 → 12803 ≤ q → q < 12903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 12803 wits128 (by omega) rfl
private def wits129 : List ℕ := [13, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 17, 13, 31, 5, 7, 3, 29, 11, 7, 3, 13, 19, 5, 11, 7, 3, 5, 13, 11, 5, 3, 5, 5, 61, 5, 19, 43, 11, 7, 3, 11, 7, 3, 17, 11, 7, 3, 5, 19]
private lemma chunk129 : ∀ q : ℕ, q % 2 = 1 → 12903 ≤ q → q < 13003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 12903 wits129 (by omega) rfl
private def wits130 : List ℕ := [11, 7, 3, 3, 7, 3, 11, 7, 3, 11, 7, 3, 29, 41, 37, 17, 13, 37, 5, 17, 13, 17, 5, 13, 5, 5, 3, 5, 23, 19, 83, 11, 7, 3, 11, 7, 3, 7, 3, 41, 5, 7, 3, 5, 7, 3, 13, 43, 5, 7]
private lemma chunk130 : ∀ q : ℕ, q % 2 = 1 → 13003 ≤ q → q < 13103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 13003 wits130 (by omega) rfl
private def wits131 : List ℕ := [3, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5, 31, 23, 19, 19, 11, 7, 3, 3, 11, 7, 3, 7, 3, 3, 17, 13, 17, 5, 19, 5, 11, 7, 3, 13, 31, 5, 17, 13, 29, 5, 7, 3, 5, 19, 5]
private lemma chunk131 : ∀ q : ℕ, q % 2 = 1 → 13103 ≤ q → q < 13203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 13103 wits131 (by omega) rfl
private def wits132 : List ℕ := [11, 7, 3, 5, 37, 5, 7, 3, 11, 7, 3, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 3, 11, 7, 3, 43, 43, 17, 13, 31, 5, 19, 19, 11, 7, 3, 3, 11, 7, 3, 17, 13, 59, 5, 7, 3, 29, 31]
private lemma chunk132 : ∀ q : ℕ, q % 2 = 1 → 13203 ≤ q → q < 13303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 13203 wits132 (by omega) rfl
private def wits133 : List ℕ := [41, 17, 13, 23, 5, 7, 3, 7, 3, 5, 23, 19, 29, 11, 7, 3, 11, 7, 3, 5, 7, 3, 5, 3, 11, 5, 3, 3, 5, 7, 3, 7, 3, 83, 17, 13, 71, 5, 19, 59, 11, 7, 3, 5, 19, 47, 11, 7, 3, 11]
private lemma chunk133 : ∀ q : ℕ, q % 2 = 1 → 13303 ≤ q → q < 13403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 13303 wits133 (by omega) rfl
private def wits134 : List ℕ := [7, 3, 7, 3, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 17, 13, 11, 5, 3, 11, 5, 3, 53, 5, 19, 41, 11, 7, 3, 5, 61, 17, 13, 13, 5, 5, 3, 5, 23, 19, 101, 11, 7, 3, 5, 7, 3, 17, 13, 29]
private lemma chunk134 : ∀ q : ℕ, q % 2 = 1 → 13403 ≤ q → q < 13503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 13403 wits134 (by omega) rfl
private def wits135 : List ℕ := [5, 7, 3, 13, 37, 5, 13, 43, 5, 17, 13, 11, 5, 3, 5, 7, 3, 3, 13, 61, 5, 13, 13, 5, 5, 3, 17, 13, 61, 5, 17, 13, 107, 5, 37, 107, 29, 37, 53, 17, 13, 41, 5, 13, 29, 5, 7, 3, 13, 37]
private lemma chunk135 : ∀ q : ℕ, q % 2 = 1 → 13503 ≤ q → q < 13603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 13503 wits135 (by omega) rfl
private def wits136 : List ℕ := [5, 29, 67, 23, 17, 13, 11, 5, 3, 11, 7, 3, 5, 13, 19, 5, 7, 3, 3, 17, 13, 47, 5, 31, 59, 23, 19, 23, 11, 7, 3, 7, 3, 23, 19, 61, 11, 7, 3, 5, 31, 37, 23, 19, 67, 11, 7, 3, 11, 5]
private lemma chunk136 : ∀ q : ℕ, q % 2 = 1 → 13603 ≤ q → q < 13703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 13603 wits136 (by omega) rfl
private def wits137 : List ℕ := [3, 17, 13, 13, 5, 5, 7, 3, 11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 5, 23, 19, 47, 11, 7, 3, 17, 13, 11, 5, 3, 11, 5, 3, 41, 5, 31, 29, 23, 19, 17, 11, 7, 3, 29, 31, 41, 17, 13, 29]
private lemma chunk137 : ∀ q : ℕ, q % 2 = 1 → 13703 ≤ q → q < 13803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 13703 wits137 (by omega) rfl
private def wits138 : List ℕ := [5, 7, 3, 13, 31, 5, 17, 13, 53, 5, 7, 3, 19, 31, 11, 7, 3, 17, 11, 7, 3, 7, 3, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 7, 3, 5, 13, 11, 5, 3, 5, 5, 7]
private lemma chunk138 : ∀ q : ℕ, q % 2 = 1 → 13803 ≤ q → q < 13903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 13803 wits138 (by omega) rfl
private def wits139 : List ℕ := [3, 7, 3, 5, 5, 67, 17, 13, 13, 5, 5, 43, 29, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 17, 11, 7, 3, 23, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 5, 17, 13, 23, 5, 19, 11, 7, 3, 3, 17]
private lemma chunk139 : ∀ q : ℕ, q % 2 = 1 → 13903 ≤ q → q < 14003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 13903 wits139 (by omega) rfl
private def wits140 : List ℕ := [13, 17, 5, 13, 5, 5, 67, 17, 13, 67, 5, 7, 3, 11, 7, 3, 11, 7, 3, 5, 11, 7, 3, 11, 7, 3, 13, 37, 5, 29, 37, 53, 17, 13, 41, 5, 13, 29, 5, 19, 17, 11, 7, 3, 19, 43, 11, 7, 3, 17]
private lemma chunk140 : ∀ q : ℕ, q % 2 = 1 → 14003 ≤ q → q < 14103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 14003 wits140 (by omega) rfl
private def wits141 : List ℕ := [5, 19, 5, 11, 7, 3, 47, 43, 41, 37, 31, 29, 23, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 11, 5, 3, 41, 5, 31, 29, 23, 19, 17, 11, 7, 3, 37, 79, 29, 31, 37, 17, 13, 31, 5, 7, 3, 17, 5, 7]
private lemma chunk141 : ∀ q : ℕ, q % 2 = 1 → 14103 ≤ q → q < 14203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 14103 wits141 (by omega) rfl
private def wits142 : List ℕ := [3, 19, 19, 11, 7, 3, 3, 5, 61, 5, 17, 13, 23, 5, 31, 11, 7, 3, 59, 11, 7, 3, 5, 19, 11, 7, 3, 3, 19, 19, 11, 7, 3, 3, 5, 3, 23, 5, 13, 11, 5, 3, 5, 13, 37, 5, 7, 3, 5, 5]
private lemma chunk142 : ∀ q : ℕ, q % 2 = 1 → 14203 ≤ q → q < 14303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 14203 wits142 (by omega) rfl
private def wits143 : List ℕ := [13, 11, 5, 3, 5, 5, 13, 23, 5, 7, 3, 7, 3, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 157, 5, 13, 37, 5, 7, 3, 23, 17, 13, 11, 5, 3, 5, 13, 31, 5, 19, 19, 11, 7, 3, 3, 13, 19, 5]
private lemma chunk143 : ∀ q : ℕ, q % 2 = 1 → 14303 ≤ q → q < 14403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 14303 wits143 (by omega) rfl
private def wits144 : List ℕ := [7, 3, 3, 19, 37, 11, 7, 3, 5, 17, 13, 17, 5, 13, 5, 5, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 11, 7, 3, 5, 7, 3, 83, 11, 7, 3, 11, 7, 3, 17, 13, 47, 5, 31, 41, 23, 19, 23, 11, 7]
private lemma chunk144 : ∀ q : ℕ, q % 2 = 1 → 14403 ≤ q → q < 14503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 14403 wits144 (by omega) rfl
private def wits145 : List ℕ := [3, 7, 3, 3, 5, 7, 3, 29, 109, 17, 13, 13, 5, 5, 61, 11, 7, 3, 23, 19, 37, 11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 7, 3, 29, 5, 7, 3, 13, 43, 5, 7, 3, 5, 13, 19, 5, 11, 7, 3, 5]
private lemma chunk145 : ∀ q : ℕ, q % 2 = 1 → 14503 ≤ q → q < 14603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 14503 wits145 (by omega) rfl
private def wits146 : List ℕ := [3, 11, 7, 3, 29, 5, 13, 17, 5, 61, 5, 19, 43, 11, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 31, 5, 17, 13, 29, 5, 7, 3, 5, 61, 5, 17, 13, 29, 5, 37, 17, 13, 13, 5, 5, 3, 11, 5, 3, 41]
private lemma chunk146 : ∀ q : ℕ, q % 2 = 1 → 14603 ≤ q → q < 14703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 14603 wits146 (by omega) rfl
private def wits147 : List ℕ := [5, 13, 23, 5, 7, 3, 7, 3, 5, 11, 7, 3, 19, 43, 11, 7, 3, 53, 5, 19, 41, 11, 7, 3, 29, 31, 17, 13, 13, 5, 5, 7, 3, 29, 31, 23, 17, 13, 11, 5, 3, 3, 7, 3, 5, 13, 43, 5, 13, 31]
private lemma chunk147 : ∀ q : ℕ, q % 2 = 1 → 14703 ≤ q → q < 14803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 14703 wits147 (by omega) rfl
private def wits148 : List ℕ := [5, 19, 19, 11, 7, 3, 3, 7, 3, 29, 17, 13, 17, 5, 7, 3, 13, 43, 5, 41, 31, 71, 23, 19, 59, 11, 7, 3, 5, 19, 107, 11, 7, 3, 11, 7, 3, 5, 3, 41, 23, 19, 29, 11, 7, 3, 13, 43, 5, 17]
private lemma chunk148 : ∀ q : ℕ, q % 2 = 1 → 14803 ≤ q → q < 14903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 14803 wits148 (by omega) rfl
private def wits149 : List ℕ := [13, 23, 5, 19, 11, 7, 3, 3, 13, 31, 5, 13, 13, 5, 5, 7, 3, 5, 3, 101, 31, 31, 23, 19, 19, 11, 7, 3, 3, 5, 103, 17, 13, 73, 5, 13, 61, 5, 31, 67, 17, 13, 37, 5, 7, 3, 23, 17, 13, 11]
private lemma chunk149 : ∀ q : ℕ, q % 2 = 1 → 14903 ≤ q → q < 15003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 14903 wits149 (by omega) rfl
private def wits150 : List ℕ := [5, 3, 83, 11, 7, 3, 17, 13, 53, 5, 13, 41, 5, 13, 29, 5, 19, 17, 11, 7, 3, 7, 3, 5, 7, 3, 3, 5, 19, 11, 7, 3, 3, 23, 19, 23, 11, 7, 3, 7, 3, 11, 7, 3, 5, 11, 7, 3, 5, 67]
private lemma chunk150 : ∀ q : ℕ, q % 2 = 1 → 15003 ≤ q → q < 15103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 15003 wits150 (by omega) rfl
private def wits151 : List ℕ := [5, 13, 79, 5, 19, 43, 11, 7, 3, 11, 7, 3, 5, 11, 7, 3, 23, 19, 29, 11, 7, 3, 13, 43, 5, 7, 3, 5, 5, 19, 41, 11, 7, 3, 5, 43, 17, 13, 31, 5, 23, 19, 17, 11, 7, 3, 13, 37, 5, 29]
private lemma chunk151 : ∀ q : ℕ, q % 2 = 1 → 15103 ≤ q → q < 15203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 15103 wits151 (by omega) rfl
private def wits152 : List ℕ := [43, 17, 13, 13, 5, 5, 19, 59, 11, 7, 3, 17, 13, 11, 5, 3, 23, 17, 13, 11, 5, 3, 3, 11, 7, 3, 7, 3, 11, 7, 3, 23, 5, 19, 11, 7, 3, 3, 19, 31, 11, 7, 3, 53, 11, 7, 3, 37, 73, 29]
private lemma chunk152 : ∀ q : ℕ, q % 2 = 1 → 15203 ≤ q → q < 15303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 15203 wits152 (by omega) rfl
private def wits153 : List ℕ := [31, 61, 17, 13, 67, 5, 7, 3, 5, 7, 3, 11, 7, 3, 41, 5, 7, 3, 11, 7, 3, 7, 3, 5, 5, 7, 3, 13, 151, 5, 31, 43, 23, 19, 31, 11, 7, 3, 5, 11, 7, 3, 7, 3, 47, 17, 13, 23, 5, 7]
private lemma chunk153 : ∀ q : ℕ, q % 2 = 1 → 15303 ≤ q → q < 15403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 15303 wits153 (by omega) rfl
private def wits154 : List ℕ := [3, 7, 3, 11, 7, 3, 11, 5, 3, 11, 5, 3, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 17, 13, 29, 5, 31, 17, 13, 19, 5, 7, 3, 3, 7, 3, 83, 17, 13, 71, 5, 7, 3, 5, 31, 47, 23, 19, 41, 11]
private lemma chunk154 : ∀ q : ℕ, q % 2 = 1 → 15403 ≤ q → q < 15503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 15403 wits154 (by omega) rfl
private def wits155 : List ℕ := [7, 3, 5, 61, 11, 7, 3, 5, 13, 37, 5, 13, 37, 5, 7, 3, 11, 5, 3, 41, 5, 31, 29, 23, 19, 17, 11, 7, 3, 17, 13, 17, 5, 13, 5, 5, 3, 5, 19, 19, 11, 7, 3, 3, 7, 3, 3, 29, 61, 17]
private lemma chunk155 : ∀ q : ℕ, q % 2 = 1 → 15503 ≤ q → q < 15603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 15503 wits155 (by omega) rfl
private def wits156 : List ℕ := [13, 13, 5, 5, 31, 5, 7, 3, 11, 5, 3, 3, 5, 13, 5, 5, 7, 3, 29, 37, 41, 17, 13, 23, 5, 13, 11, 5, 3, 5, 7, 3, 3, 19, 37, 11, 7, 3, 29, 17, 13, 17, 5, 13, 5, 5, 3, 3, 71, 67]
private lemma chunk156 : ∀ q : ℕ, q % 2 = 1 → 15603 ≤ q → q < 15703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 15603 wits156 (by omega) rfl
private def wits157 : List ℕ := [71, 59, 67, 59, 47, 43, 47, 43, 31, 47, 23, 19, 23, 11, 7, 3, 7, 3, 3, 7, 3, 23, 17, 13, 11, 5, 3, 3, 13, 19, 5, 11, 7, 3, 5, 37, 17, 13, 43, 5, 7, 3, 53, 5, 19, 41, 11, 7, 3, 5]
private lemma chunk157 : ∀ q : ℕ, q % 2 = 1 → 15703 ≤ q → q < 15803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 15703 wits157 (by omega) rfl
private def wits158 : List ℕ := [37, 17, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 5, 5, 61, 17, 13, 43, 5, 13, 31, 5, 23, 19, 17, 11, 7, 3, 5, 3, 11, 7, 3, 29, 5, 19, 17, 11, 7, 3, 23, 19, 71, 11, 7, 3, 5, 19, 47]
private lemma chunk158 : ∀ q : ℕ, q % 2 = 1 → 15803 ≤ q → q < 15903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 15803 wits158 (by omega) rfl
private def wits159 : List ℕ := [11, 7, 3, 29, 37, 23, 17, 13, 11, 5, 3, 23, 5, 151, 11, 7, 3, 17, 5, 109, 5, 17, 13, 59, 5, 67, 47, 43, 73, 41, 31, 43, 23, 19, 31, 11, 7, 3, 5, 11, 7, 3, 7, 3, 47, 5, 13, 83, 5, 7]
private lemma chunk159 : ∀ q : ℕ, q % 2 = 1 → 15903 ≤ q → q < 16003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 15903 wits159 (by omega) rfl
private def wits160 : List ℕ := [3, 17, 13, 11, 5, 3, 29, 17, 13, 17, 5, 7, 3, 5, 7, 3, 7, 3, 5, 7, 3, 29, 5, 19, 17, 11, 7, 3, 23, 19, 17, 11, 7, 3, 17, 13, 23, 5, 31, 11, 7, 3, 17, 5, 7, 3, 13, 19, 5, 11]
private lemma chunk160 : ∀ q : ℕ, q % 2 = 1 → 16003 ≤ q → q < 16103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 16003 wits160 (by omega) rfl
private def wits161 : List ℕ := [7, 3, 19, 19, 11, 7, 3, 3, 13, 19, 5, 7, 3, 3, 37, 31, 29, 23, 19, 17, 11, 7, 3, 5, 7, 3, 11, 7, 3, 5, 37, 11, 7, 3, 11, 7, 3, 5, 5, 7, 3, 7, 3, 3, 19, 37, 11, 7, 3, 11]
private lemma chunk161 : ∀ q : ℕ, q % 2 = 1 → 16103 ≤ q → q < 16203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 16103 wits161 (by omega) rfl
private def wits162 : List ℕ := [5, 3, 29, 5, 7, 3, 11, 7, 3, 37, 61, 17, 13, 73, 5, 13, 37, 5, 13, 79, 5, 7, 3, 5, 5, 31, 23, 17, 13, 11, 5, 3, 3, 23, 19, 17, 11, 7, 3, 7, 3, 3, 5, 31, 5, 17, 13, 17, 5, 7]
private lemma chunk162 : ∀ q : ℕ, q % 2 = 1 → 16203 ≤ q → q < 16303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 16203 wits162 (by omega) rfl
private def wits163 : List ℕ := [3, 11, 7, 3, 11, 7, 3, 13, 79, 5, 7, 3, 53, 29, 31, 41, 17, 13, 29, 5, 7, 3, 13, 19, 5, 7, 3, 3, 31, 61, 23, 19, 37, 11, 7, 3, 29, 17, 13, 17, 5, 13, 5, 5, 7, 3, 7, 3, 3, 29]
private lemma chunk163 : ∀ q : ℕ, q % 2 = 1 → 16303 ≤ q → q < 16403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 16303 wits163 (by omega) rfl
private def wits164 : List ℕ := [37, 23, 17, 13, 11, 5, 3, 5, 5, 67, 23, 19, 79, 11, 7, 3, 17, 13, 31, 5, 23, 19, 17, 11, 7, 3, 7, 3, 23, 11, 7, 3, 5, 3, 29, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 7, 3, 5, 31, 11]
private lemma chunk164 : ∀ q : ℕ, q % 2 = 1 → 16403 ≤ q → q < 16503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 16403 wits164 (by omega) rfl
private def wits165 : List ℕ := [7, 3, 23, 5, 7, 3, 7, 3, 11, 7, 3, 3, 17, 13, 11, 5, 3, 17, 5, 31, 5, 17, 13, 53, 5, 7, 3, 5, 31, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 17, 13, 11, 5, 3, 17, 5, 13, 5, 5, 109]
private lemma chunk165 : ∀ q : ℕ, q % 2 = 1 → 16503 ≤ q → q < 16603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 16503 wits165 (by omega) rfl
private def wits166 : List ℕ := [5, 13, 73, 5, 67, 61, 17, 13, 73, 5, 41, 37, 47, 29, 67, 23, 17, 13, 11, 5, 3, 11, 7, 3, 29, 5, 7, 3, 11, 7, 3, 13, 13, 5, 5, 3, 3, 5, 19, 29, 11, 7, 3, 13, 31, 5, 13, 19, 5, 7]
private lemma chunk166 : ∀ q : ℕ, q % 2 = 1 → 16603 ≤ q → q < 16703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 16603 wits166 (by omega) rfl
private def wits167 : List ℕ := [3, 3, 13, 43, 5, 31, 31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 17, 5, 43, 5, 7, 3, 53, 5, 19, 23, 11, 7, 3, 7, 3, 3, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 3, 5, 3, 11, 5, 3, 11]
private lemma chunk167 : ∀ q : ℕ, q % 2 = 1 → 16703 ≤ q → q < 16803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 16703 wits167 (by omega) rfl
private def wits168 : List ℕ := [7, 3, 3, 5, 7, 3, 7, 3, 3, 5, 67, 29, 59, 109, 17, 13, 43, 5, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 7, 3, 11, 5, 3, 3, 17, 13, 29, 5, 7, 3, 11, 7]
private lemma chunk168 : ∀ q : ℕ, q % 2 = 1 → 16803 ≤ q → q < 16903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 16803 wits168 (by omega) rfl
private def wits169 : List ℕ := [3, 17, 13, 11, 5, 3, 41, 17, 13, 29, 5, 7, 3, 5, 31, 5, 19, 19, 11, 7, 3, 3, 17, 13, 29, 5, 13, 17, 5, 19, 5, 7, 3, 3, 19, 73, 11, 7, 3, 5, 31, 61, 23, 19, 37, 11, 7, 3, 41, 17]
private lemma chunk169 : ∀ q : ℕ, q % 2 = 1 → 16903 ≤ q → q < 17003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 16903 wits169 (by omega) rfl
private def wits170 : List ℕ := [13, 23, 5, 13, 11, 5, 3, 5, 19, 19, 11, 7, 3, 3, 61, 61, 53, 53, 79, 41, 37, 37, 29, 29, 109, 17, 13, 13, 5, 5, 3, 11, 7, 3, 5, 11, 7, 3, 13, 97, 5, 13, 37, 5, 29, 31, 23, 17, 13, 11]
private lemma chunk170 : ∀ q : ℕ, q % 2 = 1 → 17003 ≤ q → q < 17103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 17003 wits170 (by omega) rfl
private def wits171 : List ℕ := [5, 3, 3, 13, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 5, 7, 3, 23, 5, 19, 11, 7, 3, 3, 11, 7, 3, 5, 19, 5, 11, 7, 3, 13, 19, 5, 11, 7, 3, 5, 3, 11, 7, 3, 47, 17, 13, 89, 5, 19]
private lemma chunk171 : ∀ q : ℕ, q % 2 = 1 → 17103 ≤ q → q < 17203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 17103 wits171 (by omega) rfl
private def wits172 : List ℕ := [23, 11, 7, 3, 7, 3, 41, 5, 19, 29, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 13, 11, 5, 3, 11, 5, 3, 5, 19, 61, 11, 7, 3, 5, 7, 3, 41, 29, 31, 29, 17, 13, 17, 5, 7, 3, 13, 13, 5, 5]
private lemma chunk172 : ∀ q : ℕ, q % 2 = 1 → 17203 ≤ q → q < 17303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 17203 wits172 (by omega) rfl
private def wits173 : List ℕ := [7, 3, 17, 13, 29, 5, 19, 17, 11, 7, 3, 17, 13, 29, 5, 7, 3, 5, 43, 5, 7, 3, 53, 5, 19, 23, 11, 7, 3, 7, 3, 17, 5, 19, 5, 11, 7, 3, 5, 19, 41, 11, 7, 3, 37, 61, 17, 13, 43, 5]
private lemma chunk173 : ∀ q : ℕ, q % 2 = 1 → 17303 ≤ q → q < 17403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 17303 wits173 (by omega) rfl
private def wits174 : List ℕ := [13, 31, 5, 23, 19, 17, 11, 7, 3, 5, 3, 47, 17, 13, 101, 5, 7, 3, 5, 31, 11, 7, 3, 41, 11, 7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 19, 61, 11, 7, 3, 41, 37, 37, 29, 29, 67]
private lemma chunk174 : ∀ q : ℕ, q % 2 = 1 → 17403 ≤ q → q < 17503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 17403 wits174 (by omega) rfl
private def wits175 : List ℕ := [17, 13, 13, 5, 5, 43, 23, 17, 13, 11, 5, 3, 5, 11, 7, 3, 11, 7, 3, 7, 3, 17, 5, 13, 5, 5, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 3, 5, 13, 59, 5, 31, 47, 23, 19, 41, 11, 7, 3, 19]
private lemma chunk175 : ∀ q : ℕ, q % 2 = 1 → 17503 ≤ q → q < 17603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 17503 wits175 (by omega) rfl
private def wits176 : List ℕ := [61, 11, 7, 3, 5, 31, 37, 17, 13, 37, 5, 7, 3, 23, 5, 13, 11, 5, 3, 29, 5, 37, 17, 13, 37, 5, 7, 3, 5, 5, 13, 23, 5, 43, 11, 7, 3, 47, 5, 19, 41, 11, 7, 3, 11, 7, 3, 7, 3, 5]
private lemma chunk176 : ∀ q : ℕ, q % 2 = 1 → 17603 ≤ q → q < 17703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 17603 wits176 (by omega) rfl
private def wits177 : List ℕ := [13, 13, 5, 5, 109, 11, 7, 3, 11, 5, 3, 11, 7, 3, 29, 41, 37, 17, 13, 61, 5, 17, 13, 11, 5, 3, 11, 7, 3, 5, 5, 3, 3, 5, 31, 23, 19, 19, 11, 7, 3, 3, 17, 13, 11, 5, 3, 3, 5, 127]
private lemma chunk177 : ∀ q : ℕ, q % 2 = 1 → 17703 ≤ q → q < 17803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 17703 wits177 (by omega) rfl
private def wits178 : List ℕ := [11, 7, 3, 53, 107, 103, 41, 37, 109, 29, 31, 79, 17, 13, 67, 5, 7, 3, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 11, 7, 3, 17, 13, 59, 5, 7, 3, 5, 13, 41, 5, 31, 23, 19, 19, 11, 7, 3, 3, 7]
private lemma chunk178 : ∀ q : ℕ, q % 2 = 1 → 17803 ≤ q → q < 17903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 17803 wits178 (by omega) rfl
private def wits179 : List ℕ := [3, 29, 17, 13, 17, 5, 7, 3, 13, 37, 5, 13, 43, 5, 7, 3, 29, 5, 19, 17, 11, 7, 3, 13, 31, 5, 13, 19, 5, 11, 7, 3, 17, 13, 41, 5, 13, 23, 5, 7, 3, 7, 3, 5, 11, 7, 3, 5, 13, 5]
private lemma chunk179 : ∀ q : ℕ, q % 2 = 1 → 17903 ≤ q → q < 18003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 17903 wits179 (by omega) rfl
private def wits180 : List ℕ := [5, 3, 3, 19, 61, 11, 7, 3, 23, 19, 37, 11, 7, 3, 5, 7, 3, 23, 5, 79, 11, 7, 3, 11, 5, 3, 41, 17, 13, 29, 5, 7, 3, 13, 19, 5, 11, 7, 3, 29, 43, 17, 13, 13, 5, 5, 19, 23, 11, 7]
private lemma chunk180 : ∀ q : ℕ, q % 2 = 1 → 18003 ≤ q → q < 18103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 18003 wits180 (by omega) rfl
private def wits181 : List ℕ := [3, 7, 3, 11, 7, 3, 11, 7, 3, 71, 5, 13, 23, 5, 7, 3, 7, 3, 29, 11, 7, 3, 5, 43, 5, 7, 3, 5, 23, 19, 17, 11, 7, 3, 11, 7, 3, 19, 31, 11, 7, 3, 59, 5, 7, 3, 43, 73, 53, 31]
private lemma chunk181 : ∀ q : ℕ, q % 2 = 1 → 18103 ≤ q → q < 18203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 18103 wits181 (by omega) rfl
private def wits182 : List ℕ := [61, 23, 19, 61, 11, 7, 3, 17, 13, 31, 5, 7, 3, 11, 5, 3, 3, 5, 19, 11, 7, 3, 3, 29, 61, 17, 13, 13, 5, 5, 3, 11, 7, 3, 17, 5, 13, 5, 5, 37, 5, 13, 13, 5, 5, 13, 17, 5, 31, 5]
private lemma chunk182 : ∀ q : ℕ, q % 2 = 1 → 18203 ≤ q → q < 18303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 18203 wits182 (by omega) rfl
private def wits183 : List ℕ := [23, 19, 23, 11, 7, 3, 7, 3, 5, 11, 7, 3, 17, 13, 29, 5, 7, 3, 5, 31, 5, 7, 3, 11, 7, 3, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 5, 13, 11, 5, 3, 5, 5, 3, 53, 11, 7]
private lemma chunk183 : ∀ q : ℕ, q % 2 = 1 → 18303 ≤ q → q < 18403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 18303 wits183 (by omega) rfl
private def wits184 : List ℕ := [3, 11, 7, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 13, 37, 5, 7, 3, 23, 5, 13, 11, 5, 3, 11, 7, 3, 5, 5, 7, 3, 13, 13, 5, 5, 67, 23, 19, 61, 11, 7, 3, 5, 19, 31, 11, 7, 3, 5, 11]
private lemma chunk184 : ∀ q : ℕ, q % 2 = 1 → 18403 ≤ q → q < 18503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 18403 wits184 (by omega) rfl
private def wits185 : List ℕ := [7, 3, 5, 3, 17, 13, 19, 5, 11, 7, 3, 7, 3, 3, 61, 31, 17, 13, 19, 5, 11, 7, 3, 19, 37, 11, 7, 3, 5, 17, 13, 29, 5, 43, 17, 13, 31, 5, 13, 19, 5, 11, 7, 3, 7, 3, 11, 5, 3, 41]
private lemma chunk185 : ∀ q : ℕ, q % 2 = 1 → 18503 ≤ q → q < 18603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 18503 wits185 (by omega) rfl
private def wits186 : List ℕ := [11, 7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 19, 19, 11, 7, 3, 3, 29, 31, 23, 17, 13, 11, 5, 3, 3, 7, 3, 17, 11, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 53, 5, 19, 41, 11, 7, 3, 11, 7]
private lemma chunk186 : ∀ q : ℕ, q % 2 = 1 → 18603 ≤ q → q < 18703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 18603 wits186 (by omega) rfl
private def wits187 : List ℕ := [3, 13, 79, 5, 19, 37, 11, 7, 3, 5, 17, 13, 29, 5, 31, 17, 13, 19, 5, 7, 3, 3, 7, 3, 5, 5, 7, 3, 11, 7, 3, 7, 3, 11, 5, 3, 11, 7, 3, 5, 5, 3, 5, 11, 7, 3, 17, 13, 59, 5]
private lemma chunk187 : ∀ q : ℕ, q % 2 = 1 → 18703 ≤ q → q < 18803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 18703 wits187 (by omega) rfl
private def wits188 : List ℕ := [13, 23, 5, 31, 11, 7, 3, 23, 5, 7, 3, 7, 3, 5, 29, 181, 23, 17, 13, 11, 5, 3, 5, 19, 79, 11, 7, 3, 29, 59, 73, 17, 13, 43, 5, 37, 31, 29, 23, 19, 17, 11, 7, 3, 17, 13, 23, 5, 13, 11]
private lemma chunk188 : ∀ q : ℕ, q % 2 = 1 → 18803 ≤ q → q < 18903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 18803 wits188 (by omega) rfl
private def wits189 : List ℕ := [5, 3, 17, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 17, 5, 19, 5, 11, 7, 3, 7, 3, 53, 5, 61, 41, 37, 73, 29, 31, 37, 17, 13, 97, 5, 7, 3, 5, 5, 31, 17, 13, 13, 5, 5, 3, 3, 13, 37]
private lemma chunk189 : ∀ q : ℕ, q % 2 = 1 → 18903 ≤ q → q < 19003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 18903 wits189 (by omega) rfl
private def wits190 : List ℕ := [5, 29, 139, 29, 17, 13, 17, 5, 31, 5, 7, 3, 29, 11, 7, 3, 13, 79, 5, 31, 67, 23, 19, 79, 11, 7, 3, 5, 31, 31, 23, 19, 19, 11, 7, 3, 3, 13, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 3, 17]
private lemma chunk190 : ∀ q : ℕ, q % 2 = 1 → 19003 ≤ q → q < 19103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 19003 wits190 (by omega) rfl
private def wits191 : List ℕ := [13, 29, 5, 13, 17, 5, 7, 3, 23, 19, 41, 11, 7, 3, 11, 7, 3, 7, 3, 5, 13, 13, 5, 5, 19, 11, 7, 3, 3, 5, 3, 3, 17, 13, 29, 5, 43, 17, 13, 31, 5, 7, 3, 53, 11, 7, 3, 37, 61, 29]
private lemma chunk191 : ∀ q : ℕ, q % 2 = 1 → 19103 ≤ q → q < 19203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 19103 wits191 (by omega) rfl
private def wits192 : List ℕ := [41, 37, 17, 13, 31, 5, 17, 13, 11, 5, 3, 3, 5, 3, 107, 101, 31, 83, 23, 19, 71, 11, 7, 3, 41, 37, 47, 29, 43, 47, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 3, 23, 19, 31, 11, 7, 3, 17, 5, 7]
private lemma chunk192 : ∀ q : ℕ, q % 2 = 1 → 19203 ≤ q → q < 19303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 19203 wits192 (by omega) rfl
private def wits193 : List ℕ := [3, 19, 37, 11, 7, 3, 23, 5, 13, 11, 5, 3, 17, 11, 7, 3, 7, 3, 29, 11, 7, 3, 5, 13, 5, 5, 3, 23, 5, 7, 3, 7, 3, 11, 5, 3, 17, 13, 103, 5, 17, 13, 17, 5, 79, 5, 13, 67, 5, 19]
private lemma chunk193 : ∀ q : ℕ, q % 2 = 1 → 19303 ≤ q → q < 19403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 19303 wits193 (by omega) rfl
private def wits194 : List ℕ := [61, 11, 7, 3, 11, 7, 3, 5, 13, 19, 5, 11, 7, 3, 5, 7, 3, 17, 13, 41, 5, 13, 23, 5, 19, 11, 7, 3, 3, 11, 7, 3, 19, 103, 11, 7, 3, 5, 13, 31, 5, 7, 3, 41, 11, 7, 3, 29, 43, 17]
private lemma chunk194 : ∀ q : ℕ, q % 2 = 1 → 19403 ≤ q → q < 19503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 19403 wits194 (by omega) rfl
private def wits195 : List ℕ := [13, 13, 5, 5, 19, 17, 11, 7, 3, 5, 43, 29, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 5, 5, 7, 3, 5, 43, 11, 7, 3, 5, 19, 19, 11, 7, 3, 3, 19, 43, 11, 7, 3, 17, 5, 19, 5, 11, 7]
private lemma chunk195 : ∀ q : ℕ, q % 2 = 1 → 19503 ≤ q → q < 19603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 19503 wits195 (by omega) rfl
private def wits196 : List ℕ := [3, 7, 3, 11, 5, 3, 3, 5, 3, 59, 5, 43, 47, 43, 31, 47, 23, 19, 23, 11, 7, 3, 7, 3, 11, 7, 3, 3, 5, 19, 17, 11, 7, 3, 17, 13, 17, 5, 13, 5, 5, 3, 23, 5, 37, 11, 7, 3, 11, 7]
private lemma chunk196 : ∀ q : ℕ, q % 2 = 1 → 19603 ≤ q → q < 19703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 19603 wits196 (by omega) rfl
private def wits197 : List ℕ := [3, 29, 5, 43, 17, 13, 13, 5, 5, 19, 5, 11, 7, 3, 37, 37, 29, 29, 31, 17, 13, 13, 5, 5, 7, 3, 11, 7, 3, 19, 37, 11, 7, 3, 89, 5, 13, 53, 5, 7, 3, 11, 7, 3, 37, 37, 17, 13, 61, 5]
private lemma chunk197 : ∀ q : ℕ, q % 2 = 1 → 19703 ≤ q → q < 19803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 19703 wits197 (by omega) rfl
private def wits198 : List ℕ := [13, 13, 5, 5, 37, 5, 29, 37, 29, 17, 13, 17, 5, 13, 5, 5, 79, 5, 31, 37, 17, 13, 67, 5, 7, 3, 17, 5, 31, 5, 7, 3, 107, 11, 7, 3, 11, 7, 3, 7, 3, 29, 5, 13, 17, 5, 31, 5, 23, 19]
private lemma chunk198 : ∀ q : ℕ, q % 2 = 1 → 19803 ≤ q → q < 19903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 19803 wits198 (by omega) rfl
private def wits199 : List ℕ := [23, 11, 7, 3, 5, 3, 11, 5, 3, 5, 11, 7, 3, 5, 7, 3, 7, 3, 5, 5, 43, 11, 7, 3, 107, 23, 19, 23, 11, 7, 3, 7, 3, 41, 11, 7, 3, 17, 13, 17, 5, 13, 5, 5, 7, 3, 19, 19, 11, 7]
private lemma chunk199 : ∀ q : ℕ, q % 2 = 1 → 19903 ≤ q → q < 20003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 19903 wits199 (by omega) rfl
private def wits200 : List ℕ := [3, 3, 17, 13, 17, 5, 7, 3, 61, 109, 17, 13, 73, 5, 31, 61, 17, 13, 73, 5, 7, 3, 5, 13, 61, 5, 13, 13, 5, 5, 3, 23, 17, 13, 11, 5, 3, 23, 5, 7, 3, 7, 3, 11, 7, 3, 3, 19, 43, 11]
private lemma chunk200 : ∀ q : ℕ, q % 2 = 1 → 20003 ≤ q → q < 20103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 20003 wits200 (by omega) rfl
private def wits201 : List ℕ := [7, 3, 17, 13, 19, 5, 7, 3, 3, 11, 7, 3, 23, 19, 89, 11, 7, 3, 5, 7, 3, 53, 67, 53, 41, 37, 41, 29, 43, 29, 17, 13, 17, 5, 19, 5, 7, 3, 3, 61, 61, 17, 13, 109, 5, 37, 37, 29, 29, 31]
private lemma chunk201 : ∀ q : ℕ, q % 2 = 1 → 20103 ≤ q → q < 20203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 20103 wits201 (by omega) rfl
private def wits202 : List ℕ := [17, 13, 13, 5, 5, 3, 3, 37, 61, 17, 13, 37, 5, 13, 31, 5, 13, 13, 5, 5, 7, 3, 5, 31, 5, 13, 19, 5, 11, 7, 3, 13, 43, 5, 17, 13, 41, 5, 19, 29, 11, 7, 3, 5, 127, 5, 7, 3, 11, 7]
private lemma chunk202 : ∀ q : ℕ, q % 2 = 1 → 20203 ≤ q → q < 20303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 20203 wits202 (by omega) rfl
private def wits203 : List ℕ := [3, 17, 13, 19, 5, 11, 7, 3, 59, 67, 47, 43, 43, 41, 31, 31, 23, 19, 19, 11, 7, 3, 3, 11, 7, 3, 29, 37, 41, 17, 13, 29, 5, 13, 17, 5, 13, 5, 5, 61, 5, 17, 13, 23, 5, 37, 11, 7, 3, 11]
private lemma chunk203 : ∀ q : ℕ, q % 2 = 1 → 20303 ≤ q → q < 20403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 20303 wits203 (by omega) rfl
private def wits204 : List ℕ := [7, 3, 5, 5, 7, 3, 11, 7, 3, 5, 3, 3, 13, 103, 5, 13, 13, 5, 5, 67, 11, 7, 3, 5, 31, 43, 17, 13, 31, 5, 7, 3, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 19, 61, 11, 7, 3, 17, 13, 37]
private lemma chunk204 : ∀ q : ℕ, q % 2 = 1 → 20403 ≤ q → q < 20503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 20403 wits204 (by omega) rfl
private def wits205 : List ℕ := [5, 7, 3, 5, 17, 13, 17, 5, 13, 5, 5, 7, 3, 19, 19, 11, 7, 3, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 13, 19, 5, 11, 7, 3, 7, 3, 11, 7, 3, 17, 11, 7, 3, 5, 7, 3, 11, 7, 3, 11]
private lemma chunk205 : ∀ q : ℕ, q % 2 = 1 → 20503 ≤ q → q < 20603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 20503 wits205 (by omega) rfl
private def wits206 : List ℕ := [7, 3, 7, 3, 5, 5, 3, 23, 5, 109, 11, 7, 3, 5, 7, 3, 11, 7, 3, 17, 13, 43, 5, 43, 31, 83, 23, 19, 23, 11, 7, 3, 7, 3, 47, 5, 7, 3, 23, 19, 23, 11, 7, 3, 5, 3, 23, 5, 13, 11]
private lemma chunk206 : ∀ q : ℕ, q % 2 = 1 → 20603 ≤ q → q < 20703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 20603 wits206 (by omega) rfl
private def wits207 : List ℕ := [5, 3, 29, 61, 31, 17, 13, 19, 5, 11, 7, 3, 13, 61, 5, 13, 37, 5, 13, 31, 5, 17, 13, 23, 5, 7, 3, 5, 3, 17, 13, 13, 5, 5, 7, 3, 29, 43, 53, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 7]
private lemma chunk207 : ∀ q : ℕ, q % 2 = 1 → 20703 ≤ q → q < 20803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 20703 wits207 (by omega) rfl
private def wits208 : List ℕ := [3, 7, 3, 3, 5, 43, 11, 7, 3, 5, 5, 19, 5, 11, 7, 3, 11, 7, 3, 5, 43, 29, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 47, 5, 7, 3, 23, 19, 23, 11, 7, 3, 7]
private lemma chunk208 : ∀ q : ℕ, q % 2 = 1 → 20803 ≤ q → q < 20903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 20803 wits208 (by omega) rfl
private def wits209 : List ℕ := [3, 3, 29, 31, 29, 17, 13, 17, 5, 7, 3, 13, 43, 5, 17, 13, 17, 5, 19, 5, 7, 3, 3, 5, 67, 5, 17, 13, 23, 5, 31, 11, 7, 3, 5, 7, 3, 3, 11, 7, 3, 11, 7, 3, 17, 13, 23, 5, 19, 11]
private lemma chunk209 : ∀ q : ℕ, q % 2 = 1 → 20903 ≤ q → q < 21003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 20903 wits209 (by omega) rfl
private def wits210 : List ℕ := [7, 3, 3, 5, 61, 17, 13, 37, 5, 19, 37, 11, 7, 3, 11, 5, 3, 83, 5, 7, 3, 11, 7, 3, 29, 73, 29, 17, 13, 17, 5, 67, 5, 19, 37, 11, 7, 3, 11, 7, 3, 11, 5, 3, 5, 7, 3, 3, 11, 7]
private lemma chunk210 : ∀ q : ℕ, q % 2 = 1 → 21003 ≤ q → q < 21103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 21003 wits210 (by omega) rfl
private def wits211 : List ℕ := [3, 11, 7, 3, 5, 13, 53, 5, 19, 41, 11, 7, 3, 23, 19, 17, 11, 7, 3, 11, 7, 3, 5, 61, 5, 17, 13, 17, 5, 37, 5, 7, 3, 11, 7, 3, 23, 5, 79, 11, 7, 3, 5, 13, 61, 5, 7, 3, 5, 5]
private lemma chunk211 : ∀ q : ℕ, q % 2 = 1 → 21103 ≤ q → q < 21203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 21103 wits211 (by omega) rfl
private def wits212 : List ℕ := [3, 23, 19, 19, 11, 7, 3, 3, 5, 19, 5, 7, 3, 3, 5, 7, 3, 13, 13, 5, 5, 19, 5, 11, 7, 3, 23, 19, 53, 11, 7, 3, 23, 19, 29, 11, 7, 3, 11, 7, 3, 7, 3, 11, 7, 3, 53, 17, 13, 41]
private lemma chunk212 : ∀ q : ℕ, q % 2 = 1 → 21203 ≤ q → q < 21303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 21203 wits212 (by omega) rfl
private def wits213 : List ℕ := [5, 31, 29, 23, 19, 17, 11, 7, 3, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 7, 3, 7, 3, 3, 7, 3, 17, 5, 19, 5, 11, 7, 3, 5, 31, 5, 17, 13, 29, 5, 7, 3, 13, 19, 5, 7, 3, 3, 23, 19]
private lemma chunk213 : ∀ q : ℕ, q % 2 = 1 → 21303 ≤ q → q < 21403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 21303 wits213 (by omega) rfl
private def wits214 : List ℕ := [23, 11, 7, 3, 7, 3, 11, 5, 3, 11, 7, 3, 5, 5, 37, 71, 29, 79, 23, 17, 13, 11, 5, 3, 41, 17, 13, 23, 5, 7, 3, 7, 3, 5, 11, 7, 3, 7, 3, 5, 13, 19, 5, 11, 7, 3, 13, 19, 5, 11]
private lemma chunk214 : ∀ q : ℕ, q % 2 = 1 → 21403 ≤ q → q < 21503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 21403 wits214 (by omega) rfl
private def wits215 : List ℕ := [7, 3, 5, 19, 29, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 37, 23, 19, 73, 11, 7, 3, 23, 5, 31, 11, 7, 3, 41, 11, 7, 3, 17, 13, 17, 5, 73, 5, 19, 61, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5]
private lemma chunk215 : ∀ q : ℕ, q % 2 = 1 → 21503 ≤ q → q < 21603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 21503 wits215 (by omega) rfl
private def wits216 : List ℕ := [17, 13, 23, 5, 61, 11, 7, 3, 23, 19, 37, 11, 7, 3, 29, 5, 13, 17, 5, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 89, 5, 61, 107, 53, 61, 53, 41, 37, 41, 29, 31, 29, 17, 13, 17, 5, 7, 3, 5, 79]
private lemma chunk216 : ∀ q : ℕ, q % 2 = 1 → 21603 ≤ q → q < 21703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 21603 wits216 (by omega) rfl
private def wits217 : List ℕ := [5, 17, 13, 23, 5, 31, 11, 7, 3, 101, 5, 7, 3, 23, 19, 107, 11, 7, 3, 5, 13, 53, 5, 19, 41, 11, 7, 3, 23, 19, 17, 11, 7, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 13, 31, 5, 7, 3, 11, 5]
private lemma chunk217 : ∀ q : ℕ, q % 2 = 1 → 21703 ≤ q → q < 21803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 21703 wits217 (by omega) rfl
private def wits218 : List ℕ := [3, 3, 13, 31, 5, 7, 3, 17, 11, 7, 3, 11, 7, 3, 7, 3, 41, 17, 13, 29, 5, 31, 17, 13, 19, 5, 7, 3, 3, 31, 61, 23, 19, 43, 11, 7, 3, 5, 19, 19, 11, 7, 3, 3, 5, 3, 3, 7, 3, 89]
private lemma chunk218 : ∀ q : ℕ, q % 2 = 1 → 21803 ≤ q → q < 21903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 21803 wits218 (by omega) rfl
private def wits219 : List ℕ := [47, 43, 53, 71, 31, 41, 23, 19, 29, 11, 7, 3, 13, 31, 5, 23, 19, 17, 11, 7, 3, 23, 19, 53, 11, 7, 3, 19, 43, 11, 7, 3, 17, 5, 19, 5, 11, 7, 3, 7, 3, 3, 13, 13, 5, 5, 7, 3, 19, 19]
private lemma chunk219 : ∀ q : ℕ, q % 2 = 1 → 21903 ≤ q → q < 22003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 21903 wits219 (by omega) rfl
private def wits220 : List ℕ := [11, 7, 3, 3, 5, 3, 11, 7, 3, 11, 7, 3, 5, 13, 61, 5, 17, 13, 11, 5, 3, 11, 7, 3, 17, 5, 13, 5, 5, 7, 3, 29, 37, 41, 17, 13, 29, 5, 13, 17, 5, 19, 5, 11, 7, 3, 11, 7, 3, 5]
private lemma chunk220 : ∀ q : ℕ, q % 2 = 1 → 22003 ≤ q → q < 22103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 22003 wits220 (by omega) rfl
private def wits221 : List ℕ := [43, 11, 7, 3, 41, 23, 19, 23, 11, 7, 3, 7, 3, 5, 5, 3, 3, 5, 3, 11, 7, 3, 89, 53, 79, 83, 41, 37, 53, 29, 31, 41, 17, 13, 29, 5, 7, 3, 13, 19, 5, 11, 7, 3, 7, 3, 59, 23, 19, 47]
private lemma chunk221 : ∀ q : ℕ, q % 2 = 1 → 22103 ≤ q → q < 22203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 22103 wits221 (by omega) rfl
private def wits222 : List ℕ := [11, 7, 3, 31, 31, 23, 19, 19, 11, 7, 3, 3, 29, 43, 29, 17, 13, 17, 5, 19, 5, 7, 3, 3, 5, 13, 23, 5, 13, 11, 5, 3, 3, 5, 7, 3, 13, 67, 5, 17, 13, 17, 5, 43, 5, 31, 31, 23, 19, 19]
private lemma chunk222 : ∀ q : ℕ, q % 2 = 1 → 22203 ≤ q → q < 22303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 22203 wits222 (by omega) rfl
private def wits223 : List ℕ := [11, 7, 3, 3, 11, 7, 3, 7, 3, 5, 5, 7, 3, 29, 37, 17, 13, 13, 5, 5, 13, 11, 5, 3, 71, 5, 19, 59, 11, 7, 3, 11, 7, 3, 11, 7, 3, 17, 13, 11, 5, 3, 3, 11, 7, 3, 7, 3, 11, 7]
private lemma chunk223 : ∀ q : ℕ, q % 2 = 1 → 22303 ≤ q → q < 22403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 22303 wits223 (by omega) rfl
private def wits224 : List ℕ := [3, 29, 5, 61, 17, 13, 13, 5, 5, 37, 5, 17, 13, 29, 5, 13, 17, 5, 31, 5, 7, 3, 23, 11, 7, 3, 7, 3, 41, 5, 13, 23, 5, 139, 11, 7, 3, 5, 5, 157, 5, 13, 13, 5, 5, 67, 17, 13, 79, 5]
private lemma chunk224 : ∀ q : ℕ, q % 2 = 1 → 22403 ≤ q → q < 22503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 22403 wits224 (by omega) rfl
private def wits225 : List ℕ := [7, 3, 47, 43, 31, 101, 23, 19, 23, 11, 7, 3, 7, 3, 59, 11, 7, 3, 5, 37, 41, 29, 37, 23, 17, 13, 11, 5, 3, 5, 5, 7, 3, 23, 19, 101, 11, 7, 3, 17, 13, 11, 5, 3, 107, 5, 7, 3, 61, 31]
private lemma chunk225 : ∀ q : ℕ, q % 2 = 1 → 22503 ≤ q → q < 22603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 22503 wits225 (by omega) rfl
private def wits226 : List ℕ := [41, 23, 19, 29, 11, 7, 3, 13, 43, 5, 13, 13, 5, 5, 19, 23, 11, 7, 3, 7, 3, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 7, 3, 3, 19, 31, 11, 7, 3, 41, 11, 7, 3, 11, 7, 3, 13, 19, 5, 11]
private lemma chunk226 : ∀ q : ℕ, q % 2 = 1 → 22603 ≤ q → q < 22703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 22603 wits226 (by omega) rfl
private def wits227 : List ℕ := [7, 3, 13, 73, 5, 7, 3, 5, 43, 61, 107, 31, 37, 23, 19, 31, 11, 7, 3, 41, 5, 7, 3, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 11, 7, 3, 3, 11, 7, 3, 17, 13, 11, 5, 3, 23, 5, 43, 11]
private lemma chunk227 : ∀ q : ℕ, q % 2 = 1 → 22703 ≤ q → q < 22803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 22703 wits227 (by omega) rfl
private def wits228 : List ℕ := [7, 3, 17, 13, 19, 5, 11, 7, 3, 17, 13, 17, 5, 19, 5, 7, 3, 3, 13, 97, 5, 7, 3, 53, 5, 31, 41, 23, 19, 29, 11, 7, 3, 13, 37, 5, 7, 3, 5, 5, 13, 47, 5, 43, 41, 31, 31, 23, 19, 19]
private lemma chunk228 : ∀ q : ℕ, q % 2 = 1 → 22803 ≤ q → q < 22903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 22803 wits228 (by omega) rfl
private def wits229 : List ℕ := [11, 7, 3, 3, 5, 7, 3, 7, 3, 11, 7, 3, 89, 5, 7, 3, 17, 13, 71, 5, 7, 3, 59, 61, 41, 37, 43, 29, 31, 31, 17, 13, 19, 5, 7, 3, 3, 5, 13, 17, 5, 19, 5, 11, 7, 3, 31, 67, 23, 19]
private lemma chunk229 : ∀ q : ℕ, q % 2 = 1 → 22903 ≤ q → q < 23003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 22903 wits229 (by omega) rfl
private def wits230 : List ℕ := [43, 11, 7, 3, 5, 23, 19, 17, 11, 7, 3, 11, 7, 3, 11, 7, 3, 17, 13, 11, 5, 3, 5, 5, 31, 41, 23, 19, 23, 11, 7, 3, 7, 3, 5, 7, 3, 17, 13, 19, 5, 11, 7, 3, 5, 13, 29, 5, 31, 17]
private lemma chunk230 : ∀ q : ℕ, q % 2 = 1 → 23003 ≤ q → q < 23103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 23003 wits230 (by omega) rfl
private def wits231 : List ℕ := [13, 19, 5, 11, 7, 3, 7, 3, 23, 19, 61, 11, 7, 3, 11, 5, 3, 5, 23, 19, 23, 11, 7, 3, 5, 3, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 31, 97, 23, 19, 73, 11, 7, 3, 17, 13, 61, 5, 13, 37]
private lemma chunk231 : ∀ q : ℕ, q % 2 = 1 → 23103 ≤ q → q < 23203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 23103 wits231 (by omega) rfl
private def wits232 : List ℕ := [5, 29, 37, 23, 17, 13, 11, 5, 3, 5, 5, 7, 3, 13, 37, 5, 7, 3, 11, 7, 3, 17, 5, 13, 5, 5, 13, 53, 5, 37, 23, 19, 67, 11, 7, 3, 17, 5, 31, 5, 7, 3, 17, 11, 7, 3, 11, 7, 3, 17]
private lemma chunk232 : ∀ q : ℕ, q % 2 = 1 → 23203 ≤ q → q < 23303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 23203 wits232 (by omega) rfl
private def wits233 : List ℕ := [13, 23, 5, 31, 11, 7, 3, 5, 5, 7, 3, 13, 37, 5, 17, 13, 11, 5, 3, 5, 5, 13, 29, 5, 67, 17, 13, 13, 5, 5, 31, 17, 13, 13, 5, 5, 7, 3, 11, 7, 3, 37, 37, 29, 29, 31, 17, 13, 13, 5]
private lemma chunk233 : ∀ q : ℕ, q % 2 = 1 → 23303 ≤ q → q < 23403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 23303 wits233 (by omega) rfl
private def wits234 : List ℕ := [5, 7, 3, 11, 7, 3, 23, 19, 23, 11, 7, 3, 7, 3, 5, 11, 7, 3, 11, 7, 3, 11, 7, 3, 17, 13, 23, 5, 79, 11, 7, 3, 23, 19, 109, 11, 7, 3, 59, 31, 31, 23, 19, 19, 11, 7, 3, 3, 19, 109]
private lemma chunk234 : ∀ q : ℕ, q % 2 = 1 → 23403 ≤ q → q < 23503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 23403 wits234 (by omega) rfl
private def wits235 : List ℕ := [11, 7, 3, 23, 19, 31, 11, 7, 3, 17, 5, 7, 3, 29, 31, 53, 17, 13, 41, 5, 7, 3, 17, 13, 17, 5, 13, 5, 5, 7, 3, 7, 3, 5, 5, 3, 11, 7, 3, 59, 23, 19, 47, 11, 7, 3, 17, 13, 23, 5]
private lemma chunk235 : ∀ q : ℕ, q % 2 = 1 → 23503 ≤ q → q < 23603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 23503 wits235 (by omega) rfl
private def wits236 : List ℕ := [31, 11, 7, 3, 29, 11, 7, 3, 13, 37, 5, 19, 43, 11, 7, 3, 17, 5, 19, 5, 7, 3, 3, 5, 7, 3, 7, 3, 71, 17, 13, 23, 5, 13, 11, 5, 3, 53, 5, 19, 23, 11, 7, 3, 5, 3, 17, 13, 19, 5]
private lemma chunk236 : ∀ q : ℕ, q % 2 = 1 → 23603 ≤ q → q < 23703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 23603 wits236 (by omega) rfl
private def wits237 : List ℕ := [11, 7, 3, 13, 19, 5, 11, 7, 3, 17, 13, 41, 5, 43, 29, 31, 31, 17, 13, 19, 5, 7, 3, 3, 5, 7, 3, 7, 3, 5, 7, 3, 29, 5, 67, 17, 13, 37, 5, 7, 3, 11, 7, 3, 17, 5, 19, 5, 11, 7]
private lemma chunk237 : ∀ q : ℕ, q % 2 = 1 → 23703 ≤ q → q < 23803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 23703 wits237 (by omega) rfl
private def wits238 : List ℕ := [3, 13, 43, 5, 7, 3, 23, 5, 19, 11, 7, 3, 3, 23, 19, 47, 11, 7, 3, 17, 13, 11, 5, 3, 11, 5, 3, 3, 19, 19, 11, 7, 3, 3, 37, 31, 29, 23, 19, 17, 11, 7, 3, 13, 37, 5, 7, 3, 11, 5]
private lemma chunk238 : ∀ q : ℕ, q % 2 = 1 → 23803 ≤ q → q < 23903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 23803 wits238 (by omega) rfl
private def wits239 : List ℕ := [3, 47, 5, 19, 47, 11, 7, 3, 5, 61, 11, 7, 3, 11, 7, 3, 11, 7, 3, 29, 17, 13, 17, 5, 31, 5, 7, 3, 29, 11, 7, 3, 5, 13, 5, 5, 13, 23, 5, 7, 3, 7, 3, 3, 41, 31, 59, 23, 19, 47]
private lemma chunk239 : ∀ q : ℕ, q % 2 = 1 → 23903 ≤ q → q < 24003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 23903 wits239 (by omega) rfl
private def wits240 : List ℕ := [11, 7, 3, 5, 7, 3, 19, 97, 11, 7, 3, 23, 19, 61, 11, 7, 3, 5, 13, 37, 5, 19, 37, 11, 7, 3, 11, 5, 3, 41, 5, 67, 23, 19, 37, 11, 7, 3, 5, 17, 13, 17, 5, 19, 5, 7, 3, 3, 23, 19]
private lemma chunk240 : ∀ q : ℕ, q % 2 = 1 → 24003 ≤ q → q < 24103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 24003 wits240 (by omega) rfl
private def wits241 : List ℕ := [41, 11, 7, 3, 17, 13, 17, 5, 43, 5, 13, 31, 5, 13, 19, 5, 11, 7, 3, 17, 13, 23, 5, 13, 11, 5, 3, 23, 19, 19, 11, 7, 3, 3, 11, 7, 3, 17, 13, 47, 5, 13, 23, 5, 31, 11, 7, 3, 11, 5]
private lemma chunk241 : ∀ q : ℕ, q % 2 = 1 → 24103 ≤ q → q < 24203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 24103 wits241 (by omega) rfl
private def wits242 : List ℕ := [3, 3, 23, 19, 41, 11, 7, 3, 11, 7, 3, 13, 19, 5, 11, 7, 3, 5, 3, 5, 5, 7, 3, 29, 31, 17, 13, 13, 5, 5, 7, 3, 5, 3, 29, 17, 13, 17, 5, 31, 5, 19, 19, 11, 7, 3, 3, 17, 13, 17]
private lemma chunk242 : ∀ q : ℕ, q % 2 = 1 → 24203 ≤ q → q < 24303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 24203 wits242 (by omega) rfl
private def wits243 : List ℕ := [5, 13, 5, 5, 109, 23, 17, 13, 11, 5, 3, 11, 7, 3, 11, 7, 3, 3, 53, 79, 47, 41, 37, 53, 29, 61, 23, 17, 13, 11, 5, 3, 17, 13, 19, 5, 7, 3, 3, 5, 13, 11, 5, 3, 5, 13, 19, 5, 11, 7]
private lemma chunk243 : ∀ q : ℕ, q % 2 = 1 → 24303 ≤ q → q < 24403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 24303 wits243 (by omega) rfl
private def wits244 : List ℕ := [3, 7, 3, 3, 37, 31, 17, 13, 19, 5, 11, 7, 3, 11, 7, 3, 13, 73, 5, 7, 3, 17, 13, 139, 5, 41, 37, 59, 29, 31, 47, 17, 13, 53, 5, 7, 3, 19, 31, 11, 7, 3, 17, 11, 7, 3, 13, 37, 5, 7]
private lemma chunk244 : ∀ q : ℕ, q % 2 = 1 → 24403 ≤ q → q < 24503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 24403 wits244 (by omega) rfl
private def wits245 : List ℕ := [3, 23, 5, 13, 11, 5, 3, 3, 5, 61, 11, 7, 3, 11, 7, 3, 11, 7, 3, 41, 17, 13, 23, 5, 7, 3, 7, 3, 3, 17, 13, 41, 5, 19, 29, 11, 7, 3, 11, 7, 3, 7, 3, 23, 11, 7, 3, 5, 3, 5]
private lemma chunk245 : ∀ q : ℕ, q % 2 = 1 → 24503 ≤ q → q < 24603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 24503 wits245 (by omega) rfl
private def wits246 : List ℕ := [5, 13, 47, 5, 31, 53, 23, 19, 23, 11, 7, 3, 7, 3, 17, 11, 7, 3, 19, 109, 11, 7, 3, 41, 5, 61, 23, 17, 13, 11, 5, 3, 5, 29, 67, 17, 13, 13, 5, 5, 3, 23, 17, 13, 11, 5, 3, 17, 11, 7]
private lemma chunk246 : ∀ q : ℕ, q % 2 = 1 → 24603 ≤ q → q < 24703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 24603 wits246 (by omega) rfl
private def wits247 : List ℕ := [3, 7, 3, 11, 7, 3, 3, 17, 13, 17, 5, 13, 5, 5, 19, 11, 7, 3, 3, 17, 13, 41, 5, 31, 29, 17, 13, 17, 5, 7, 3, 7, 3, 11, 5, 3, 47, 5, 109, 41, 31, 43, 23, 19, 31, 11, 7, 3, 5, 11]
private lemma chunk247 : ∀ q : ℕ, q % 2 = 1 → 24703 ≤ q → q < 24803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 24703 wits247 (by omega) rfl
private def wits248 : List ℕ := [7, 3, 13, 79, 5, 7, 3, 5, 29, 97, 17, 13, 13, 5, 5, 3, 11, 7, 3, 29, 11, 7, 3, 13, 37, 5, 17, 13, 23, 5, 13, 11, 5, 3, 5, 11, 7, 3, 29, 61, 17, 13, 13, 5, 5, 3, 11, 7, 3, 5]
private lemma chunk248 : ∀ q : ℕ, q % 2 = 1 → 24803 ≤ q → q < 24903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 24803 wits248 (by omega) rfl
private def wits249 : List ℕ := [5, 13, 17, 5, 31, 5, 13, 19, 5, 11, 7, 3, 17, 13, 29, 5, 7, 3, 13, 37, 5, 29, 43, 23, 17, 13, 11, 5, 3, 5, 11, 7, 3, 5, 79, 11, 7, 3, 41, 29, 67, 23, 17, 13, 11, 5, 3, 5, 23, 19]
private lemma chunk249 : ∀ q : ℕ, q % 2 = 1 → 24903 ≤ q → q < 25003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 24903 wits249 (by omega) rfl
private def wits250 : List ℕ := [17, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 3, 23, 11, 7, 3, 7, 3, 23, 5, 7, 3, 7, 3, 17, 5, 13, 5, 5, 7, 3, 17, 13, 83, 5, 7, 3, 5, 19, 59, 11, 7, 3, 29, 79, 41, 17, 13, 23, 5]
private lemma chunk250 : ∀ q : ℕ, q % 2 = 1 → 25003 ≤ q → q < 25103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 25003 wits250 (by omega) rfl
private def wits251 : List ℕ := [67, 11, 7, 3, 5, 5, 31, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 3, 7, 3, 17, 13, 13, 5, 5, 61, 11, 7, 3, 5, 5, 31, 71, 17, 13, 59]
private lemma chunk251 : ∀ q : ℕ, q % 2 = 1 → 25103 ≤ q → q < 25203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 25103 wits251 (by omega) rfl
private def wits252 : List ℕ := [5, 7, 3, 5, 19, 71, 11, 7, 3, 17, 13, 11, 5, 3, 41, 31, 43, 23, 19, 31, 11, 7, 3, 5, 11, 7, 3, 13, 31, 5, 13, 13, 5, 5, 7, 3, 31, 37, 23, 19, 61, 11, 7, 3, 5, 5, 3, 5, 29, 139]
private lemma chunk252 : ∀ q : ℕ, q % 2 = 1 → 25203 ≤ q → q < 25303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 25203 wits252 (by omega) rfl
private def wits253 : List ℕ := [41, 17, 13, 29, 5, 97, 17, 13, 13, 5, 5, 73, 17, 13, 61, 5, 13, 67, 5, 41, 37, 17, 13, 43, 5, 17, 13, 53, 5, 19, 41, 11, 7, 3, 11, 7, 3, 13, 19, 5, 7, 3, 3, 11, 7, 3, 31, 73, 23, 19]
private lemma chunk253 : ∀ q : ℕ, q % 2 = 1 → 25303 ≤ q → q < 25403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 25303 wits253 (by omega) rfl
private def wits254 : List ℕ := [43, 11, 7, 3, 11, 7, 3, 5, 11, 7, 3, 7, 3, 71, 5, 7, 3, 17, 13, 11, 5, 3, 29, 11, 7, 3, 13, 37, 5, 7, 3, 41, 17, 13, 29, 5, 7, 3, 11, 7, 3, 19, 19, 11, 7, 3, 3, 7, 3, 29]
private lemma chunk254 : ∀ q : ℕ, q % 2 = 1 → 25403 ≤ q → q < 25503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 25403 wits254 (by omega) rfl
private def wits255 : List ℕ := [37, 37, 17, 13, 37, 5, 13, 13, 5, 5, 13, 11, 5, 3, 47, 5, 61, 59, 31, 157, 23, 19, 37, 11, 7, 3, 23, 17, 13, 11, 5, 3, 3, 13, 61, 5, 7, 3, 11, 7, 3, 23, 19, 19, 11, 7, 3, 3, 5, 37]
private lemma chunk255 : ∀ q : ℕ, q % 2 = 1 → 25503 ≤ q → q < 25603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 25503 wits255 (by omega) rfl
private def wits256 : List ℕ := [11, 7, 3, 11, 7, 3, 11, 5, 3, 41, 11, 7, 3, 5, 67, 17, 13, 13, 5, 5, 43, 17, 13, 31, 5, 23, 19, 29, 11, 7, 3, 11, 7, 3, 5, 3, 11, 7, 3, 59, 17, 13, 47, 5, 31, 41, 17, 13, 23, 5]
private lemma chunk256 : ∀ q : ℕ, q % 2 = 1 → 25603 ≤ q → q < 25703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 25603 wits256 (by omega) rfl
private def wits257 : List ℕ := [7, 3, 5, 3, 5, 5, 7, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 5, 3, 5, 17, 13, 17, 5, 19, 5, 7, 3, 3, 17, 13, 47, 5, 13, 71, 5, 13, 23, 5, 19, 11, 7, 3, 3, 11, 7, 3, 5, 61, 5]
private lemma chunk257 : ∀ q : ℕ, q % 2 = 1 → 25703 ≤ q → q < 25803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 25703 wits257 (by omega) rfl
private def wits258 : List ℕ := [7, 3, 17, 13, 37, 5, 7, 3, 41, 5, 13, 23, 5, 61, 11, 7, 3, 5, 5, 31, 5, 23, 19, 23, 11, 7, 3, 5, 3, 47, 23, 19, 53, 11, 7, 3, 17, 13, 11, 5, 3, 17, 13, 19, 5, 11, 7, 3, 5, 37]
private lemma chunk258 : ∀ q : ℕ, q % 2 = 1 → 25803 ≤ q → q < 25903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 25803 wits258 (by omega) rfl
private def wits259 : List ℕ := [11, 7, 3, 11, 5, 3, 23, 5, 31, 11, 7, 3, 5, 11, 7, 3, 23, 19, 29, 11, 7, 3, 5, 31, 5, 7, 3, 59, 11, 7, 3, 11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 3, 13, 139, 5, 19, 73, 11, 7]
private lemma chunk259 : ∀ q : ℕ, q % 2 = 1 → 25903 ≤ q → q < 26003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 25903 wits259 (by omega) rfl
private def wits260 : List ℕ := [3, 11, 7, 3, 5, 31, 37, 17, 13, 61, 5, 7, 3, 11, 5, 3, 11, 7, 3, 71, 17, 13, 53, 5, 19, 41, 11, 7, 3, 5, 37, 17, 13, 43, 5, 7, 3, 23, 5, 19, 11, 7, 3, 3, 7, 3, 11, 7, 3, 47]
private lemma chunk260 : ∀ q : ℕ, q % 2 = 1 → 26003 ≤ q → q < 26103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 26003 wits260 (by omega) rfl
private def wits261 : List ℕ := [17, 13, 23, 5, 31, 11, 7, 3, 11, 7, 3, 3, 5, 31, 5, 23, 19, 17, 11, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 41, 37, 31, 29, 23, 19, 17, 11, 7, 3, 7, 3, 17, 5, 13, 5, 5, 43, 59, 59, 31]
private lemma chunk261 : ∀ q : ℕ, q % 2 = 1 → 26103 ≤ q → q < 26203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 26103 wits261 (by omega) rfl
private def wits262 : List ℕ := [47, 23, 19, 71, 11, 7, 3, 19, 19, 11, 7, 3, 3, 31, 67, 23, 19, 37, 11, 7, 3, 11, 7, 3, 41, 5, 7, 3, 11, 7, 3, 11, 7, 3, 11, 7, 3, 7, 3, 5, 5, 13, 5, 5, 109, 23, 19, 37, 11, 7]
private lemma chunk262 : ∀ q : ℕ, q % 2 = 1 → 26203 ≤ q → q < 26303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 26203 wits262 (by omega) rfl
private def wits263 : List ℕ := [3, 17, 13, 13, 5, 5, 37, 5, 29, 31, 101, 17, 13, 53, 5, 7, 3, 17, 13, 29, 5, 7, 3, 11, 7, 3, 11, 7, 3, 5, 7, 3, 13, 19, 5, 11, 7, 3, 11, 7, 3, 13, 43, 5, 31, 31, 17, 13, 19, 5]
private lemma chunk263 : ∀ q : ℕ, q % 2 = 1 → 26303 ≤ q → q < 26403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 26303 wits263 (by omega) rfl
private def wits264 : List ℕ := [7, 3, 3, 19, 37, 11, 7, 3, 23, 17, 13, 11, 5, 3, 17, 13, 13, 5, 5, 7, 3, 11, 7, 3, 17, 13, 41, 5, 19, 29, 11, 7, 3, 13, 31, 5, 7, 3, 5, 5, 7, 3, 7, 3, 17, 13, 13, 5, 5, 67]
private lemma chunk264 : ∀ q : ℕ, q % 2 = 1 → 26403 ≤ q → q < 26503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 26403 wits264 (by omega) rfl
private def wits265 : List ℕ := [11, 7, 3, 29, 29, 43, 17, 13, 13, 5, 5, 19, 23, 11, 7, 3, 7, 3, 11, 5, 3, 3, 7, 3, 11, 7, 3, 3, 11, 7, 3, 17, 13, 11, 5, 3, 11, 7, 3, 11, 5, 3, 23, 11, 7, 3, 7, 3, 3, 29]
private lemma chunk265 : ∀ q : ℕ, q % 2 = 1 → 26503 ≤ q → q < 26603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 26503 wits265 (by omega) rfl
private def wits266 : List ℕ := [61, 23, 17, 13, 11, 5, 3, 5, 29, 37, 23, 17, 13, 11, 5, 3, 11, 5, 3, 17, 13, 19, 5, 11, 7, 3, 13, 13, 5, 5, 127, 23, 19, 43, 11, 7, 3, 5, 19, 19, 11, 7, 3, 3, 19, 67, 11, 7, 3, 5]
private lemma chunk266 : ∀ q : ℕ, q % 2 = 1 → 26603 ≤ q → q < 26703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 26603 wits266 (by omega) rfl
private def wits267 : List ℕ := [5, 31, 5, 19, 19, 11, 7, 3, 3, 11, 7, 3, 53, 139, 17, 13, 37, 5, 29, 67, 17, 13, 13, 5, 5, 43, 17, 13, 31, 5, 23, 19, 17, 11, 7, 3, 19, 37, 11, 7, 3, 23, 17, 13, 11, 5, 3, 3, 11, 7]
private lemma chunk267 : ∀ q : ℕ, q % 2 = 1 → 26703 ≤ q → q < 26803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 26703 wits267 (by omega) rfl
private def wits268 : List ℕ := [3, 7, 3, 5, 7, 3, 3, 5, 19, 11, 7, 3, 3, 23, 19, 53, 11, 7, 3, 11, 7, 3, 5, 19, 17, 11, 7, 3, 13, 37, 5, 29, 43, 53, 17, 13, 23, 5, 19, 11, 7, 3, 3, 5, 31, 5, 23, 19, 59, 11]
private lemma chunk268 : ∀ q : ℕ, q % 2 = 1 → 26803 ≤ q → q < 26903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 26803 wits268 (by omega) rfl
private def wits269 : List ℕ := [7, 3, 5, 13, 59, 5, 19, 23, 11, 7, 3, 7, 3, 3, 19, 31, 11, 7, 3, 5, 5, 7, 3, 19, 37, 11, 7, 3, 5, 5, 13, 29, 5, 13, 17, 5, 37, 5, 29, 31, 47, 17, 13, 23, 5, 7, 3, 7, 3, 11]
private lemma chunk269 : ∀ q : ℕ, q % 2 = 1 → 26903 ≤ q → q < 27003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 26903 wits269 (by omega) rfl
private def wits270 : List ℕ := [5, 3, 23, 19, 37, 11, 7, 3, 11, 7, 3, 41, 5, 43, 29, 17, 13, 17, 5, 19, 5, 11, 7, 3, 19, 61, 11, 7, 3, 11, 7, 3, 5, 13, 109, 5, 13, 13, 5, 5, 103, 11, 7, 3, 11, 7, 3, 23, 19, 67]
private lemma chunk270 : ∀ q : ℕ, q % 2 = 1 → 27003 ≤ q → q < 27103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 27003 wits270 (by omega) rfl
private def wits271 : List ℕ := [11, 7, 3, 59, 29, 43, 47, 17, 13, 89, 5, 19, 23, 11, 7, 3, 7, 3, 41, 5, 7, 3, 17, 13, 17, 5, 13, 5, 5, 79, 5, 17, 13, 23, 5, 31, 11, 7, 3, 5, 5, 7, 3, 23, 19, 17, 11, 7, 3, 7]
private lemma chunk271 : ∀ q : ℕ, q % 2 = 1 → 27103 ≤ q → q < 27203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 27103 wits271 (by omega) rfl
private def wits272 : List ℕ := [3, 3, 5, 3, 47, 11, 7, 3, 5, 7, 3, 19, 43, 11, 7, 3, 23, 19, 19, 11, 7, 3, 3, 5, 19, 11, 7, 3, 3, 17, 13, 11, 5, 3, 5, 13, 13, 5, 5, 19, 11, 7, 3, 3, 19, 31, 11, 7, 3, 29]
private lemma chunk272 : ∀ q : ℕ, q % 2 = 1 → 27203 ≤ q → q < 27303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 27203 wits272 (by omega) rfl
private def wits273 : List ℕ := [11, 7, 3, 5, 7, 3, 17, 13, 29, 5, 67, 17, 13, 109, 5, 7, 3, 5, 31, 31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 5, 41, 37, 17, 13, 31, 5, 17, 13, 29, 5, 7, 3, 5, 73, 5, 13, 43, 5, 31, 31]
private lemma chunk273 : ∀ q : ℕ, q % 2 = 1 → 27303 ≤ q → q < 27403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 27303 wits273 (by omega) rfl
private def wits274 : List ℕ := [23, 19, 19, 11, 7, 3, 3, 17, 13, 107, 5, 19, 23, 11, 7, 3, 7, 3, 3, 37, 31, 17, 13, 19, 5, 11, 7, 3, 23, 19, 23, 11, 7, 3, 7, 3, 23, 5, 43, 11, 7, 3, 5, 5, 19, 23, 11, 7, 3, 7]
private lemma chunk274 : ∀ q : ℕ, q % 2 = 1 → 27403 ≤ q → q < 27503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 27403 wits274 (by omega) rfl
private def wits275 : List ℕ := [3, 11, 7, 3, 29, 23, 19, 17, 11, 7, 3, 7, 3, 3, 11, 7, 3, 5, 31, 89, 17, 13, 23, 5, 7, 3, 7, 3, 29, 5, 37, 17, 13, 79, 5, 17, 13, 17, 5, 67, 5, 31, 43, 23, 19, 31, 11, 7, 3, 5]
private lemma chunk275 : ∀ q : ℕ, q % 2 = 1 → 27503 ≤ q → q < 27603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 27503 wits275 (by omega) rfl
private def wits276 : List ℕ := [7, 3, 3, 11, 7, 3, 13, 79, 5, 7, 3, 41, 5, 73, 29, 47, 43, 17, 13, 31, 5, 23, 19, 41, 11, 7, 3, 17, 13, 11, 5, 3, 3, 5, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 17, 13, 67, 5, 13, 37]
private lemma chunk276 : ∀ q : ℕ, q % 2 = 1 → 27603 ≤ q → q < 27703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 27603 wits276 (by omega) rfl
private def wits277 : List ℕ := [5, 29, 43, 23, 17, 13, 11, 5, 3, 59, 11, 7, 3, 11, 7, 3, 17, 13, 23, 5, 43, 11, 7, 3, 101, 5, 19, 89, 11, 7, 3, 11, 7, 3, 5, 43, 29, 67, 31, 17, 13, 19, 5, 11, 7, 3, 13, 37, 5, 7]
private lemma chunk277 : ∀ q : ℕ, q % 2 = 1 → 27703 ≤ q → q < 27803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 27703 wits277 (by omega) rfl
private def wits278 : List ℕ := [3, 11, 5, 3, 11, 5, 3, 5, 23, 19, 17, 11, 7, 3, 5, 7, 3, 7, 3, 29, 5, 7, 3, 13, 19, 5, 7, 3, 3, 11, 7, 3, 29, 61, 71, 17, 13, 53, 5, 31, 41, 17, 13, 29, 5, 7, 3, 5, 19, 5]
private lemma chunk278 : ∀ q : ℕ, q % 2 = 1 → 27803 ≤ q → q < 27903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 27803 wits278 (by omega) rfl
private def wits279 : List ℕ := [7, 3, 3, 5, 7, 3, 7, 3, 5, 7, 3, 47, 17, 13, 41, 5, 19, 23, 11, 7, 3, 7, 3, 3, 19, 43, 11, 7, 3, 5, 5, 3, 53, 11, 7, 3, 17, 13, 29, 5, 31, 17, 13, 19, 5, 11, 7, 3, 5, 7]
private lemma chunk279 : ∀ q : ℕ, q % 2 = 1 → 27903 ≤ q → q < 28003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 27903 wits279 (by omega) rfl
private def wits280 : List ℕ := [3, 29, 67, 23, 17, 13, 11, 5, 3, 11, 7, 3, 47, 23, 19, 47, 11, 7, 3, 5, 7, 3, 5, 3, 11, 7, 3, 17, 5, 127, 5, 19, 37, 11, 7, 3, 17, 13, 13, 5, 5, 37, 5, 19, 67, 11, 7, 3, 11, 5]
private lemma chunk280 : ∀ q : ℕ, q % 2 = 1 → 28003 ≤ q → q < 28103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 28003 wits280 (by omega) rfl
private def wits281 : List ℕ := [3, 29, 23, 19, 17, 11, 7, 3, 11, 7, 3, 13, 13, 5, 5, 3, 29, 37, 139, 17, 13, 43, 5, 13, 31, 5, 23, 19, 41, 11, 7, 3, 43, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 5, 11, 7, 3, 7, 3, 29]
private lemma chunk281 : ∀ q : ℕ, q % 2 = 1 → 28103 ≤ q → q < 28203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 28103 wits281 (by omega) rfl
private def wits282 : List ℕ := [11, 7, 3, 13, 31, 5, 7, 3, 5, 11, 7, 3, 13, 19, 5, 7, 3, 3, 11, 7, 3, 11, 7, 3, 7, 3, 17, 5, 13, 5, 5, 3, 137, 5, 139, 23, 19, 37, 11, 7, 3, 29, 17, 13, 17, 5, 7, 3, 13, 31]
private lemma chunk282 : ∀ q : ℕ, q % 2 = 1 → 28203 ≤ q → q < 28303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 28203 wits282 (by omega) rfl
private def wits283 : List ℕ := [5, 19, 19, 11, 7, 3, 3, 29, 43, 17, 13, 13, 5, 5, 19, 5, 11, 7, 3, 5, 61, 11, 7, 3, 11, 5, 3, 17, 13, 61, 5, 7, 3, 29, 5, 37, 17, 13, 139, 5, 7, 3, 5, 5, 31, 23, 17, 13, 11, 5]
private lemma chunk283 : ∀ q : ℕ, q % 2 = 1 → 28303 ≤ q → q < 28403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 28303 wits283 (by omega) rfl
private def wits284 : List ℕ := [3, 3, 7, 3, 5, 17, 13, 23, 5, 31, 11, 7, 3, 53, 11, 7, 3, 17, 13, 11, 5, 3, 3, 11, 7, 3, 11, 7, 3, 7, 3, 11, 7, 3, 41, 5, 7, 3, 5, 31, 17, 13, 19, 5, 7, 3, 3, 5, 43, 71]
private lemma chunk284 : ∀ q : ℕ, q % 2 = 1 → 28403 ≤ q → q < 28503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 28403 wits284 (by omega) rfl
private def wits285 : List ℕ := [31, 31, 23, 19, 19, 11, 7, 3, 3, 5, 13, 23, 5, 19, 11, 7, 3, 3, 11, 7, 3, 7, 3, 41, 5, 13, 29, 5, 13, 17, 5, 13, 5, 5, 7, 3, 13, 19, 5, 11, 7, 3, 5, 13, 11, 5, 3, 29, 5, 19]
private lemma chunk285 : ∀ q : ℕ, q % 2 = 1 → 28503 ≤ q → q < 28603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 28503 wits285 (by omega) rfl
private def wits286 : List ℕ := [17, 11, 7, 3, 19, 43, 11, 7, 3, 17, 5, 19, 5, 11, 7, 3, 13, 13, 5, 5, 43, 11, 7, 3, 29, 23, 19, 17, 11, 7, 3, 17, 13, 11, 5, 3, 17, 13, 31, 5, 7, 3, 23, 5, 7, 3, 7, 3, 29, 11]
private lemma chunk286 : ∀ q : ℕ, q % 2 = 1 → 28603 ≤ q → q < 28703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 28603 wits286 (by omega) rfl
private def wits287 : List ℕ := [7, 3, 13, 109, 5, 31, 37, 23, 19, 61, 11, 7, 3, 29, 5, 37, 17, 13, 79, 5, 7, 3, 107, 5, 139, 23, 17, 13, 11, 5, 3, 29, 23, 19, 17, 11, 7, 3, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 47]
private lemma chunk287 : ∀ q : ℕ, q % 2 = 1 → 28703 ≤ q → q < 28803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 28703 wits287 (by omega) rfl
private def wits288 : List ℕ := [31, 31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 3, 13, 31, 5, 13, 19, 5, 11, 7, 3, 7, 3, 11, 7, 3, 3, 5, 13, 5, 5, 7, 3, 13, 31, 5, 23, 19, 23, 11, 7, 3, 7, 3, 5, 5, 3, 53, 5, 7]
private lemma chunk288 : ∀ q : ℕ, q % 2 = 1 → 28803 ≤ q → q < 28903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 28803 wits288 (by omega) rfl
private def wits289 : List ℕ := [3, 19, 67, 11, 7, 3, 17, 5, 43, 5, 7, 3, 5, 23, 19, 107, 11, 7, 3, 17, 13, 11, 5, 3, 41, 11, 7, 3, 5, 109, 17, 13, 13, 5, 5, 31, 23, 19, 19, 11, 7, 3, 3, 13, 31, 5, 23, 19, 29, 11]
private lemma chunk289 : ∀ q : ℕ, q % 2 = 1 → 28903 ≤ q → q < 29003 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 28903 wits289 (by omega) rfl
private def wits290 : List ℕ := [7, 3, 13, 13, 5, 5, 13, 23, 5, 7, 3, 7, 3, 3, 5, 7, 3, 37, 31, 17, 13, 19, 5, 11, 7, 3, 19, 37, 11, 7, 3, 17, 13, 13, 5, 5, 3, 17, 11, 7, 3, 19, 19, 11, 7, 3, 3, 5, 13, 5]
private lemma chunk290 : ∀ q : ℕ, q % 2 = 1 → 29003 ≤ q → q < 29103 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 29003 wits290 (by omega) rfl
private def wits291 : List ℕ := [5, 7, 3, 11, 7, 3, 7, 3, 5, 29, 67, 59, 17, 13, 47, 5, 43, 47, 31, 31, 23, 19, 19, 11, 7, 3, 3, 7, 3, 41, 11, 7, 3, 29, 37, 17, 13, 13, 5, 5, 3, 23, 5, 13, 11, 5, 3, 17, 5, 37]
private lemma chunk291 : ∀ q : ℕ, q % 2 = 1 → 29103 ≤ q → q < 29203 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 29103 wits291 (by omega) rfl
private def wits292 : List ℕ := [5, 7, 3, 23, 5, 13, 11, 5, 3, 11, 5, 3, 23, 19, 19, 11, 7, 3, 3, 29, 127, 47, 17, 13, 41, 5, 103, 23, 19, 79, 11, 7, 3, 5, 7, 3, 17, 13, 43, 5, 7, 3, 5, 23, 19, 17, 11, 7, 3, 11]
private lemma chunk292 : ∀ q : ℕ, q % 2 = 1 → 29203 ≤ q → q < 29303 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 29203 wits292 (by omega) rfl
private def wits293 : List ℕ := [7, 3, 17, 13, 71, 5, 31, 23, 19, 19, 11, 7, 3, 3, 17, 13, 17, 5, 79, 5, 7, 3, 5, 13, 31, 5, 17, 13, 23, 5, 7, 3, 7, 3, 29, 11, 7, 3, 5, 127, 5, 17, 13, 11, 5, 3, 41, 37, 103, 29]
private lemma chunk293 : ∀ q : ℕ, q % 2 = 1 → 29303 ≤ q → q < 29403 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 29303 wits293 (by omega) rfl
private def wits294 : List ℕ := [83, 79, 17, 13, 67, 5, 59, 67, 59, 47, 43, 47, 43, 31, 47, 23, 19, 23, 11, 7, 3, 7, 3, 3, 5, 3, 3, 7, 3, 41, 11, 7, 3, 5, 37, 17, 13, 13, 5, 5, 13, 41, 5, 13, 29, 5, 7, 3, 11, 7]
private lemma chunk294 : ∀ q : ℕ, q % 2 = 1 → 29403 ≤ q → q < 29503 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 29403 wits294 (by omega) rfl
private def wits295 : List ℕ := [3, 11, 7, 3, 7, 3, 23, 17, 13, 11, 5, 3, 23, 5, 7, 3, 7, 3, 5, 11, 7, 3, 13, 43, 5, 7, 3, 5, 5, 19, 23, 11, 7, 3, 7, 3, 17, 5, 61, 5, 17, 13, 23, 5, 37, 11, 7, 3, 11, 5]
private lemma chunk295 : ∀ q : ℕ, q % 2 = 1 → 29503 ≤ q → q < 29603 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 29503 wits295 (by omega) rfl
private def wits296 : List ℕ := [3, 11, 5, 3, 11, 7, 3, 5, 5, 31, 17, 13, 19, 5, 11, 7, 3, 7, 3, 59, 47, 43, 47, 43, 31, 53, 23, 19, 23, 11, 7, 3, 7, 3, 17, 5, 7, 3, 11, 7, 3, 7, 3, 29, 5, 7, 3, 5, 19, 5]
private lemma chunk296 : ∀ q : ℕ, q % 2 = 1 → 29603 ≤ q → q < 29703 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 29603 wits296 (by omega) rfl
private def wits297 : List ℕ := [11, 7, 3, 23, 19, 17, 11, 7, 3, 5, 7, 3, 13, 13, 5, 5, 3, 23, 19, 31, 11, 7, 3, 11, 7, 3, 3, 43, 43, 17, 13, 31, 5, 19, 19, 11, 7, 3, 3, 5, 61, 11, 7, 3, 29, 31, 31, 17, 13, 19]
private lemma chunk297 : ∀ q : ℕ, q % 2 = 1 → 29703 ≤ q → q < 29803 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 29703 wits297 (by omega) rfl
private def wits298 : List ℕ := [5, 7, 3, 3, 5, 3, 29, 17, 13, 17, 5, 13, 5, 5, 7, 3, 23, 19, 29, 11, 7, 3, 5, 31, 5, 17, 13, 29, 5, 7, 3, 13, 13, 5, 5, 7, 3, 17, 13, 17, 5, 109, 5, 13, 97, 5, 7, 3, 11, 7]
private lemma chunk298 : ∀ q : ℕ, q % 2 = 1 → 29803 ≤ q → q < 29903 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 29803 wits298 (by omega) rfl
private def wits299 : List ℕ := [3, 23, 19, 61, 11, 7, 3, 29, 41, 37, 17, 13, 67, 5, 17, 13, 17, 5, 43, 5, 43, 31, 197, 23, 19, 23, 11, 7, 3, 7, 3, 41, 17, 13, 29, 5, 7, 3, 13, 19, 5, 11, 7, 3, 17, 13, 23, 5, 19]
private lemma chunk299 : ∀ q : ℕ, q % 2 = 1 → 29903 ≤ q → q < 30001 → ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime :=
  checkOddWits_sound 29903 wits299 (by omega) rfl

theorem OMA.solution : OMA.R_oeis_a073703_R2.H1 := by
  intro q hq hq30000
  rcases hq.eq_two_or_odd with rfl | hodd
  · exact ⟨3, by norm_num, by norm_num⟩
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    if hb1 : q < 15003 then
      if hb2 : q < 7503 then
        if hb3 : q < 3803 then
          if hb4 : q < 1903 then
            if hb5 : q < 1003 then
              if hb6 : q < 503 then
                if hb7 : q < 303 then
                  if hb8 : q < 203 then
                    if hb9 : q < 103 then
                      exact chunk0 q hodd (by omega) (by omega)
                    else
                      exact chunk1 q hodd (by omega) (by omega)
                  else
                    exact chunk2 q hodd (by omega) (by omega)
                else
                  if hb10 : q < 403 then
                    exact chunk3 q hodd (by omega) (by omega)
                  else
                    exact chunk4 q hodd (by omega) (by omega)
              else
                if hb11 : q < 803 then
                  if hb12 : q < 703 then
                    if hb13 : q < 603 then
                      exact chunk5 q hodd (by omega) (by omega)
                    else
                      exact chunk6 q hodd (by omega) (by omega)
                  else
                    exact chunk7 q hodd (by omega) (by omega)
                else
                  if hb14 : q < 903 then
                    exact chunk8 q hodd (by omega) (by omega)
                  else
                    exact chunk9 q hodd (by omega) (by omega)
            else
              if hb15 : q < 1503 then
                if hb16 : q < 1303 then
                  if hb17 : q < 1203 then
                    if hb18 : q < 1103 then
                      exact chunk10 q hodd (by omega) (by omega)
                    else
                      exact chunk11 q hodd (by omega) (by omega)
                  else
                    exact chunk12 q hodd (by omega) (by omega)
                else
                  if hb19 : q < 1403 then
                    exact chunk13 q hodd (by omega) (by omega)
                  else
                    exact chunk14 q hodd (by omega) (by omega)
              else
                if hb20 : q < 1703 then
                  if hb21 : q < 1603 then
                    exact chunk15 q hodd (by omega) (by omega)
                  else
                    exact chunk16 q hodd (by omega) (by omega)
                else
                  if hb22 : q < 1803 then
                    exact chunk17 q hodd (by omega) (by omega)
                  else
                    exact chunk18 q hodd (by omega) (by omega)
          else
            if hb23 : q < 2903 then
              if hb24 : q < 2403 then
                if hb25 : q < 2203 then
                  if hb26 : q < 2103 then
                    if hb27 : q < 2003 then
                      exact chunk19 q hodd (by omega) (by omega)
                    else
                      exact chunk20 q hodd (by omega) (by omega)
                  else
                    exact chunk21 q hodd (by omega) (by omega)
                else
                  if hb28 : q < 2303 then
                    exact chunk22 q hodd (by omega) (by omega)
                  else
                    exact chunk23 q hodd (by omega) (by omega)
              else
                if hb29 : q < 2703 then
                  if hb30 : q < 2603 then
                    if hb31 : q < 2503 then
                      exact chunk24 q hodd (by omega) (by omega)
                    else
                      exact chunk25 q hodd (by omega) (by omega)
                  else
                    exact chunk26 q hodd (by omega) (by omega)
                else
                  if hb32 : q < 2803 then
                    exact chunk27 q hodd (by omega) (by omega)
                  else
                    exact chunk28 q hodd (by omega) (by omega)
            else
              if hb33 : q < 3403 then
                if hb34 : q < 3203 then
                  if hb35 : q < 3103 then
                    if hb36 : q < 3003 then
                      exact chunk29 q hodd (by omega) (by omega)
                    else
                      exact chunk30 q hodd (by omega) (by omega)
                  else
                    exact chunk31 q hodd (by omega) (by omega)
                else
                  if hb37 : q < 3303 then
                    exact chunk32 q hodd (by omega) (by omega)
                  else
                    exact chunk33 q hodd (by omega) (by omega)
              else
                if hb38 : q < 3603 then
                  if hb39 : q < 3503 then
                    exact chunk34 q hodd (by omega) (by omega)
                  else
                    exact chunk35 q hodd (by omega) (by omega)
                else
                  if hb40 : q < 3703 then
                    exact chunk36 q hodd (by omega) (by omega)
                  else
                    exact chunk37 q hodd (by omega) (by omega)
        else
          if hb41 : q < 5703 then
            if hb42 : q < 4803 then
              if hb43 : q < 4303 then
                if hb44 : q < 4103 then
                  if hb45 : q < 4003 then
                    if hb46 : q < 3903 then
                      exact chunk38 q hodd (by omega) (by omega)
                    else
                      exact chunk39 q hodd (by omega) (by omega)
                  else
                    exact chunk40 q hodd (by omega) (by omega)
                else
                  if hb47 : q < 4203 then
                    exact chunk41 q hodd (by omega) (by omega)
                  else
                    exact chunk42 q hodd (by omega) (by omega)
              else
                if hb48 : q < 4603 then
                  if hb49 : q < 4503 then
                    if hb50 : q < 4403 then
                      exact chunk43 q hodd (by omega) (by omega)
                    else
                      exact chunk44 q hodd (by omega) (by omega)
                  else
                    exact chunk45 q hodd (by omega) (by omega)
                else
                  if hb51 : q < 4703 then
                    exact chunk46 q hodd (by omega) (by omega)
                  else
                    exact chunk47 q hodd (by omega) (by omega)
            else
              if hb52 : q < 5303 then
                if hb53 : q < 5103 then
                  if hb54 : q < 5003 then
                    if hb55 : q < 4903 then
                      exact chunk48 q hodd (by omega) (by omega)
                    else
                      exact chunk49 q hodd (by omega) (by omega)
                  else
                    exact chunk50 q hodd (by omega) (by omega)
                else
                  if hb56 : q < 5203 then
                    exact chunk51 q hodd (by omega) (by omega)
                  else
                    exact chunk52 q hodd (by omega) (by omega)
              else
                if hb57 : q < 5503 then
                  if hb58 : q < 5403 then
                    exact chunk53 q hodd (by omega) (by omega)
                  else
                    exact chunk54 q hodd (by omega) (by omega)
                else
                  if hb59 : q < 5603 then
                    exact chunk55 q hodd (by omega) (by omega)
                  else
                    exact chunk56 q hodd (by omega) (by omega)
          else
            if hb60 : q < 6603 then
              if hb61 : q < 6203 then
                if hb62 : q < 6003 then
                  if hb63 : q < 5903 then
                    if hb64 : q < 5803 then
                      exact chunk57 q hodd (by omega) (by omega)
                    else
                      exact chunk58 q hodd (by omega) (by omega)
                  else
                    exact chunk59 q hodd (by omega) (by omega)
                else
                  if hb65 : q < 6103 then
                    exact chunk60 q hodd (by omega) (by omega)
                  else
                    exact chunk61 q hodd (by omega) (by omega)
              else
                if hb66 : q < 6403 then
                  if hb67 : q < 6303 then
                    exact chunk62 q hodd (by omega) (by omega)
                  else
                    exact chunk63 q hodd (by omega) (by omega)
                else
                  if hb68 : q < 6503 then
                    exact chunk64 q hodd (by omega) (by omega)
                  else
                    exact chunk65 q hodd (by omega) (by omega)
            else
              if hb69 : q < 7103 then
                if hb70 : q < 6903 then
                  if hb71 : q < 6803 then
                    if hb72 : q < 6703 then
                      exact chunk66 q hodd (by omega) (by omega)
                    else
                      exact chunk67 q hodd (by omega) (by omega)
                  else
                    exact chunk68 q hodd (by omega) (by omega)
                else
                  if hb73 : q < 7003 then
                    exact chunk69 q hodd (by omega) (by omega)
                  else
                    exact chunk70 q hodd (by omega) (by omega)
              else
                if hb74 : q < 7303 then
                  if hb75 : q < 7203 then
                    exact chunk71 q hodd (by omega) (by omega)
                  else
                    exact chunk72 q hodd (by omega) (by omega)
                else
                  if hb76 : q < 7403 then
                    exact chunk73 q hodd (by omega) (by omega)
                  else
                    exact chunk74 q hodd (by omega) (by omega)
      else
        if hb77 : q < 11303 then
          if hb78 : q < 9403 then
            if hb79 : q < 8503 then
              if hb80 : q < 8003 then
                if hb81 : q < 7803 then
                  if hb82 : q < 7703 then
                    if hb83 : q < 7603 then
                      exact chunk75 q hodd (by omega) (by omega)
                    else
                      exact chunk76 q hodd (by omega) (by omega)
                  else
                    exact chunk77 q hodd (by omega) (by omega)
                else
                  if hb84 : q < 7903 then
                    exact chunk78 q hodd (by omega) (by omega)
                  else
                    exact chunk79 q hodd (by omega) (by omega)
              else
                if hb85 : q < 8303 then
                  if hb86 : q < 8203 then
                    if hb87 : q < 8103 then
                      exact chunk80 q hodd (by omega) (by omega)
                    else
                      exact chunk81 q hodd (by omega) (by omega)
                  else
                    exact chunk82 q hodd (by omega) (by omega)
                else
                  if hb88 : q < 8403 then
                    exact chunk83 q hodd (by omega) (by omega)
                  else
                    exact chunk84 q hodd (by omega) (by omega)
            else
              if hb89 : q < 9003 then
                if hb90 : q < 8803 then
                  if hb91 : q < 8703 then
                    if hb92 : q < 8603 then
                      exact chunk85 q hodd (by omega) (by omega)
                    else
                      exact chunk86 q hodd (by omega) (by omega)
                  else
                    exact chunk87 q hodd (by omega) (by omega)
                else
                  if hb93 : q < 8903 then
                    exact chunk88 q hodd (by omega) (by omega)
                  else
                    exact chunk89 q hodd (by omega) (by omega)
              else
                if hb94 : q < 9203 then
                  if hb95 : q < 9103 then
                    exact chunk90 q hodd (by omega) (by omega)
                  else
                    exact chunk91 q hodd (by omega) (by omega)
                else
                  if hb96 : q < 9303 then
                    exact chunk92 q hodd (by omega) (by omega)
                  else
                    exact chunk93 q hodd (by omega) (by omega)
          else
            if hb97 : q < 10403 then
              if hb98 : q < 9903 then
                if hb99 : q < 9703 then
                  if hb100 : q < 9603 then
                    if hb101 : q < 9503 then
                      exact chunk94 q hodd (by omega) (by omega)
                    else
                      exact chunk95 q hodd (by omega) (by omega)
                  else
                    exact chunk96 q hodd (by omega) (by omega)
                else
                  if hb102 : q < 9803 then
                    exact chunk97 q hodd (by omega) (by omega)
                  else
                    exact chunk98 q hodd (by omega) (by omega)
              else
                if hb103 : q < 10203 then
                  if hb104 : q < 10103 then
                    if hb105 : q < 10003 then
                      exact chunk99 q hodd (by omega) (by omega)
                    else
                      exact chunk100 q hodd (by omega) (by omega)
                  else
                    exact chunk101 q hodd (by omega) (by omega)
                else
                  if hb106 : q < 10303 then
                    exact chunk102 q hodd (by omega) (by omega)
                  else
                    exact chunk103 q hodd (by omega) (by omega)
            else
              if hb107 : q < 10903 then
                if hb108 : q < 10703 then
                  if hb109 : q < 10603 then
                    if hb110 : q < 10503 then
                      exact chunk104 q hodd (by omega) (by omega)
                    else
                      exact chunk105 q hodd (by omega) (by omega)
                  else
                    exact chunk106 q hodd (by omega) (by omega)
                else
                  if hb111 : q < 10803 then
                    exact chunk107 q hodd (by omega) (by omega)
                  else
                    exact chunk108 q hodd (by omega) (by omega)
              else
                if hb112 : q < 11103 then
                  if hb113 : q < 11003 then
                    exact chunk109 q hodd (by omega) (by omega)
                  else
                    exact chunk110 q hodd (by omega) (by omega)
                else
                  if hb114 : q < 11203 then
                    exact chunk111 q hodd (by omega) (by omega)
                  else
                    exact chunk112 q hodd (by omega) (by omega)
        else
          if hb115 : q < 13203 then
            if hb116 : q < 12303 then
              if hb117 : q < 11803 then
                if hb118 : q < 11603 then
                  if hb119 : q < 11503 then
                    if hb120 : q < 11403 then
                      exact chunk113 q hodd (by omega) (by omega)
                    else
                      exact chunk114 q hodd (by omega) (by omega)
                  else
                    exact chunk115 q hodd (by omega) (by omega)
                else
                  if hb121 : q < 11703 then
                    exact chunk116 q hodd (by omega) (by omega)
                  else
                    exact chunk117 q hodd (by omega) (by omega)
              else
                if hb122 : q < 12103 then
                  if hb123 : q < 12003 then
                    if hb124 : q < 11903 then
                      exact chunk118 q hodd (by omega) (by omega)
                    else
                      exact chunk119 q hodd (by omega) (by omega)
                  else
                    exact chunk120 q hodd (by omega) (by omega)
                else
                  if hb125 : q < 12203 then
                    exact chunk121 q hodd (by omega) (by omega)
                  else
                    exact chunk122 q hodd (by omega) (by omega)
            else
              if hb126 : q < 12803 then
                if hb127 : q < 12603 then
                  if hb128 : q < 12503 then
                    if hb129 : q < 12403 then
                      exact chunk123 q hodd (by omega) (by omega)
                    else
                      exact chunk124 q hodd (by omega) (by omega)
                  else
                    exact chunk125 q hodd (by omega) (by omega)
                else
                  if hb130 : q < 12703 then
                    exact chunk126 q hodd (by omega) (by omega)
                  else
                    exact chunk127 q hodd (by omega) (by omega)
              else
                if hb131 : q < 13003 then
                  if hb132 : q < 12903 then
                    exact chunk128 q hodd (by omega) (by omega)
                  else
                    exact chunk129 q hodd (by omega) (by omega)
                else
                  if hb133 : q < 13103 then
                    exact chunk130 q hodd (by omega) (by omega)
                  else
                    exact chunk131 q hodd (by omega) (by omega)
          else
            if hb134 : q < 14103 then
              if hb135 : q < 13703 then
                if hb136 : q < 13503 then
                  if hb137 : q < 13403 then
                    if hb138 : q < 13303 then
                      exact chunk132 q hodd (by omega) (by omega)
                    else
                      exact chunk133 q hodd (by omega) (by omega)
                  else
                    exact chunk134 q hodd (by omega) (by omega)
                else
                  if hb139 : q < 13603 then
                    exact chunk135 q hodd (by omega) (by omega)
                  else
                    exact chunk136 q hodd (by omega) (by omega)
              else
                if hb140 : q < 13903 then
                  if hb141 : q < 13803 then
                    exact chunk137 q hodd (by omega) (by omega)
                  else
                    exact chunk138 q hodd (by omega) (by omega)
                else
                  if hb142 : q < 14003 then
                    exact chunk139 q hodd (by omega) (by omega)
                  else
                    exact chunk140 q hodd (by omega) (by omega)
            else
              if hb143 : q < 14603 then
                if hb144 : q < 14403 then
                  if hb145 : q < 14303 then
                    if hb146 : q < 14203 then
                      exact chunk141 q hodd (by omega) (by omega)
                    else
                      exact chunk142 q hodd (by omega) (by omega)
                  else
                    exact chunk143 q hodd (by omega) (by omega)
                else
                  if hb147 : q < 14503 then
                    exact chunk144 q hodd (by omega) (by omega)
                  else
                    exact chunk145 q hodd (by omega) (by omega)
              else
                if hb148 : q < 14803 then
                  if hb149 : q < 14703 then
                    exact chunk146 q hodd (by omega) (by omega)
                  else
                    exact chunk147 q hodd (by omega) (by omega)
                else
                  if hb150 : q < 14903 then
                    exact chunk148 q hodd (by omega) (by omega)
                  else
                    exact chunk149 q hodd (by omega) (by omega)
    else
      if hb151 : q < 22503 then
        if hb152 : q < 18803 then
          if hb153 : q < 16903 then
            if hb154 : q < 16003 then
              if hb155 : q < 15503 then
                if hb156 : q < 15303 then
                  if hb157 : q < 15203 then
                    if hb158 : q < 15103 then
                      exact chunk150 q hodd (by omega) (by omega)
                    else
                      exact chunk151 q hodd (by omega) (by omega)
                  else
                    exact chunk152 q hodd (by omega) (by omega)
                else
                  if hb159 : q < 15403 then
                    exact chunk153 q hodd (by omega) (by omega)
                  else
                    exact chunk154 q hodd (by omega) (by omega)
              else
                if hb160 : q < 15803 then
                  if hb161 : q < 15703 then
                    if hb162 : q < 15603 then
                      exact chunk155 q hodd (by omega) (by omega)
                    else
                      exact chunk156 q hodd (by omega) (by omega)
                  else
                    exact chunk157 q hodd (by omega) (by omega)
                else
                  if hb163 : q < 15903 then
                    exact chunk158 q hodd (by omega) (by omega)
                  else
                    exact chunk159 q hodd (by omega) (by omega)
            else
              if hb164 : q < 16503 then
                if hb165 : q < 16303 then
                  if hb166 : q < 16203 then
                    if hb167 : q < 16103 then
                      exact chunk160 q hodd (by omega) (by omega)
                    else
                      exact chunk161 q hodd (by omega) (by omega)
                  else
                    exact chunk162 q hodd (by omega) (by omega)
                else
                  if hb168 : q < 16403 then
                    exact chunk163 q hodd (by omega) (by omega)
                  else
                    exact chunk164 q hodd (by omega) (by omega)
              else
                if hb169 : q < 16703 then
                  if hb170 : q < 16603 then
                    exact chunk165 q hodd (by omega) (by omega)
                  else
                    exact chunk166 q hodd (by omega) (by omega)
                else
                  if hb171 : q < 16803 then
                    exact chunk167 q hodd (by omega) (by omega)
                  else
                    exact chunk168 q hodd (by omega) (by omega)
          else
            if hb172 : q < 17903 then
              if hb173 : q < 17403 then
                if hb174 : q < 17203 then
                  if hb175 : q < 17103 then
                    if hb176 : q < 17003 then
                      exact chunk169 q hodd (by omega) (by omega)
                    else
                      exact chunk170 q hodd (by omega) (by omega)
                  else
                    exact chunk171 q hodd (by omega) (by omega)
                else
                  if hb177 : q < 17303 then
                    exact chunk172 q hodd (by omega) (by omega)
                  else
                    exact chunk173 q hodd (by omega) (by omega)
              else
                if hb178 : q < 17703 then
                  if hb179 : q < 17603 then
                    if hb180 : q < 17503 then
                      exact chunk174 q hodd (by omega) (by omega)
                    else
                      exact chunk175 q hodd (by omega) (by omega)
                  else
                    exact chunk176 q hodd (by omega) (by omega)
                else
                  if hb181 : q < 17803 then
                    exact chunk177 q hodd (by omega) (by omega)
                  else
                    exact chunk178 q hodd (by omega) (by omega)
            else
              if hb182 : q < 18403 then
                if hb183 : q < 18203 then
                  if hb184 : q < 18103 then
                    if hb185 : q < 18003 then
                      exact chunk179 q hodd (by omega) (by omega)
                    else
                      exact chunk180 q hodd (by omega) (by omega)
                  else
                    exact chunk181 q hodd (by omega) (by omega)
                else
                  if hb186 : q < 18303 then
                    exact chunk182 q hodd (by omega) (by omega)
                  else
                    exact chunk183 q hodd (by omega) (by omega)
              else
                if hb187 : q < 18603 then
                  if hb188 : q < 18503 then
                    exact chunk184 q hodd (by omega) (by omega)
                  else
                    exact chunk185 q hodd (by omega) (by omega)
                else
                  if hb189 : q < 18703 then
                    exact chunk186 q hodd (by omega) (by omega)
                  else
                    exact chunk187 q hodd (by omega) (by omega)
        else
          if hb190 : q < 20703 then
            if hb191 : q < 19803 then
              if hb192 : q < 19303 then
                if hb193 : q < 19103 then
                  if hb194 : q < 19003 then
                    if hb195 : q < 18903 then
                      exact chunk188 q hodd (by omega) (by omega)
                    else
                      exact chunk189 q hodd (by omega) (by omega)
                  else
                    exact chunk190 q hodd (by omega) (by omega)
                else
                  if hb196 : q < 19203 then
                    exact chunk191 q hodd (by omega) (by omega)
                  else
                    exact chunk192 q hodd (by omega) (by omega)
              else
                if hb197 : q < 19603 then
                  if hb198 : q < 19503 then
                    if hb199 : q < 19403 then
                      exact chunk193 q hodd (by omega) (by omega)
                    else
                      exact chunk194 q hodd (by omega) (by omega)
                  else
                    exact chunk195 q hodd (by omega) (by omega)
                else
                  if hb200 : q < 19703 then
                    exact chunk196 q hodd (by omega) (by omega)
                  else
                    exact chunk197 q hodd (by omega) (by omega)
            else
              if hb201 : q < 20303 then
                if hb202 : q < 20103 then
                  if hb203 : q < 20003 then
                    if hb204 : q < 19903 then
                      exact chunk198 q hodd (by omega) (by omega)
                    else
                      exact chunk199 q hodd (by omega) (by omega)
                  else
                    exact chunk200 q hodd (by omega) (by omega)
                else
                  if hb205 : q < 20203 then
                    exact chunk201 q hodd (by omega) (by omega)
                  else
                    exact chunk202 q hodd (by omega) (by omega)
              else
                if hb206 : q < 20503 then
                  if hb207 : q < 20403 then
                    exact chunk203 q hodd (by omega) (by omega)
                  else
                    exact chunk204 q hodd (by omega) (by omega)
                else
                  if hb208 : q < 20603 then
                    exact chunk205 q hodd (by omega) (by omega)
                  else
                    exact chunk206 q hodd (by omega) (by omega)
          else
            if hb209 : q < 21603 then
              if hb210 : q < 21203 then
                if hb211 : q < 21003 then
                  if hb212 : q < 20903 then
                    if hb213 : q < 20803 then
                      exact chunk207 q hodd (by omega) (by omega)
                    else
                      exact chunk208 q hodd (by omega) (by omega)
                  else
                    exact chunk209 q hodd (by omega) (by omega)
                else
                  if hb214 : q < 21103 then
                    exact chunk210 q hodd (by omega) (by omega)
                  else
                    exact chunk211 q hodd (by omega) (by omega)
              else
                if hb215 : q < 21403 then
                  if hb216 : q < 21303 then
                    exact chunk212 q hodd (by omega) (by omega)
                  else
                    exact chunk213 q hodd (by omega) (by omega)
                else
                  if hb217 : q < 21503 then
                    exact chunk214 q hodd (by omega) (by omega)
                  else
                    exact chunk215 q hodd (by omega) (by omega)
            else
              if hb218 : q < 22103 then
                if hb219 : q < 21903 then
                  if hb220 : q < 21803 then
                    if hb221 : q < 21703 then
                      exact chunk216 q hodd (by omega) (by omega)
                    else
                      exact chunk217 q hodd (by omega) (by omega)
                  else
                    exact chunk218 q hodd (by omega) (by omega)
                else
                  if hb222 : q < 22003 then
                    exact chunk219 q hodd (by omega) (by omega)
                  else
                    exact chunk220 q hodd (by omega) (by omega)
              else
                if hb223 : q < 22303 then
                  if hb224 : q < 22203 then
                    exact chunk221 q hodd (by omega) (by omega)
                  else
                    exact chunk222 q hodd (by omega) (by omega)
                else
                  if hb225 : q < 22403 then
                    exact chunk223 q hodd (by omega) (by omega)
                  else
                    exact chunk224 q hodd (by omega) (by omega)
      else
        if hb226 : q < 26303 then
          if hb227 : q < 24403 then
            if hb228 : q < 23503 then
              if hb229 : q < 23003 then
                if hb230 : q < 22803 then
                  if hb231 : q < 22703 then
                    if hb232 : q < 22603 then
                      exact chunk225 q hodd (by omega) (by omega)
                    else
                      exact chunk226 q hodd (by omega) (by omega)
                  else
                    exact chunk227 q hodd (by omega) (by omega)
                else
                  if hb233 : q < 22903 then
                    exact chunk228 q hodd (by omega) (by omega)
                  else
                    exact chunk229 q hodd (by omega) (by omega)
              else
                if hb234 : q < 23303 then
                  if hb235 : q < 23203 then
                    if hb236 : q < 23103 then
                      exact chunk230 q hodd (by omega) (by omega)
                    else
                      exact chunk231 q hodd (by omega) (by omega)
                  else
                    exact chunk232 q hodd (by omega) (by omega)
                else
                  if hb237 : q < 23403 then
                    exact chunk233 q hodd (by omega) (by omega)
                  else
                    exact chunk234 q hodd (by omega) (by omega)
            else
              if hb238 : q < 24003 then
                if hb239 : q < 23803 then
                  if hb240 : q < 23703 then
                    if hb241 : q < 23603 then
                      exact chunk235 q hodd (by omega) (by omega)
                    else
                      exact chunk236 q hodd (by omega) (by omega)
                  else
                    exact chunk237 q hodd (by omega) (by omega)
                else
                  if hb242 : q < 23903 then
                    exact chunk238 q hodd (by omega) (by omega)
                  else
                    exact chunk239 q hodd (by omega) (by omega)
              else
                if hb243 : q < 24203 then
                  if hb244 : q < 24103 then
                    exact chunk240 q hodd (by omega) (by omega)
                  else
                    exact chunk241 q hodd (by omega) (by omega)
                else
                  if hb245 : q < 24303 then
                    exact chunk242 q hodd (by omega) (by omega)
                  else
                    exact chunk243 q hodd (by omega) (by omega)
          else
            if hb246 : q < 25403 then
              if hb247 : q < 24903 then
                if hb248 : q < 24703 then
                  if hb249 : q < 24603 then
                    if hb250 : q < 24503 then
                      exact chunk244 q hodd (by omega) (by omega)
                    else
                      exact chunk245 q hodd (by omega) (by omega)
                  else
                    exact chunk246 q hodd (by omega) (by omega)
                else
                  if hb251 : q < 24803 then
                    exact chunk247 q hodd (by omega) (by omega)
                  else
                    exact chunk248 q hodd (by omega) (by omega)
              else
                if hb252 : q < 25203 then
                  if hb253 : q < 25103 then
                    if hb254 : q < 25003 then
                      exact chunk249 q hodd (by omega) (by omega)
                    else
                      exact chunk250 q hodd (by omega) (by omega)
                  else
                    exact chunk251 q hodd (by omega) (by omega)
                else
                  if hb255 : q < 25303 then
                    exact chunk252 q hodd (by omega) (by omega)
                  else
                    exact chunk253 q hodd (by omega) (by omega)
            else
              if hb256 : q < 25903 then
                if hb257 : q < 25703 then
                  if hb258 : q < 25603 then
                    if hb259 : q < 25503 then
                      exact chunk254 q hodd (by omega) (by omega)
                    else
                      exact chunk255 q hodd (by omega) (by omega)
                  else
                    exact chunk256 q hodd (by omega) (by omega)
                else
                  if hb260 : q < 25803 then
                    exact chunk257 q hodd (by omega) (by omega)
                  else
                    exact chunk258 q hodd (by omega) (by omega)
              else
                if hb261 : q < 26103 then
                  if hb262 : q < 26003 then
                    exact chunk259 q hodd (by omega) (by omega)
                  else
                    exact chunk260 q hodd (by omega) (by omega)
                else
                  if hb263 : q < 26203 then
                    exact chunk261 q hodd (by omega) (by omega)
                  else
                    exact chunk262 q hodd (by omega) (by omega)
        else
          if hb264 : q < 28203 then
            if hb265 : q < 27303 then
              if hb266 : q < 26803 then
                if hb267 : q < 26603 then
                  if hb268 : q < 26503 then
                    if hb269 : q < 26403 then
                      exact chunk263 q hodd (by omega) (by omega)
                    else
                      exact chunk264 q hodd (by omega) (by omega)
                  else
                    exact chunk265 q hodd (by omega) (by omega)
                else
                  if hb270 : q < 26703 then
                    exact chunk266 q hodd (by omega) (by omega)
                  else
                    exact chunk267 q hodd (by omega) (by omega)
              else
                if hb271 : q < 27103 then
                  if hb272 : q < 27003 then
                    if hb273 : q < 26903 then
                      exact chunk268 q hodd (by omega) (by omega)
                    else
                      exact chunk269 q hodd (by omega) (by omega)
                  else
                    exact chunk270 q hodd (by omega) (by omega)
                else
                  if hb274 : q < 27203 then
                    exact chunk271 q hodd (by omega) (by omega)
                  else
                    exact chunk272 q hodd (by omega) (by omega)
            else
              if hb275 : q < 27803 then
                if hb276 : q < 27603 then
                  if hb277 : q < 27503 then
                    if hb278 : q < 27403 then
                      exact chunk273 q hodd (by omega) (by omega)
                    else
                      exact chunk274 q hodd (by omega) (by omega)
                  else
                    exact chunk275 q hodd (by omega) (by omega)
                else
                  if hb279 : q < 27703 then
                    exact chunk276 q hodd (by omega) (by omega)
                  else
                    exact chunk277 q hodd (by omega) (by omega)
              else
                if hb280 : q < 28003 then
                  if hb281 : q < 27903 then
                    exact chunk278 q hodd (by omega) (by omega)
                  else
                    exact chunk279 q hodd (by omega) (by omega)
                else
                  if hb282 : q < 28103 then
                    exact chunk280 q hodd (by omega) (by omega)
                  else
                    exact chunk281 q hodd (by omega) (by omega)
          else
            if hb283 : q < 29103 then
              if hb284 : q < 28703 then
                if hb285 : q < 28503 then
                  if hb286 : q < 28403 then
                    if hb287 : q < 28303 then
                      exact chunk282 q hodd (by omega) (by omega)
                    else
                      exact chunk283 q hodd (by omega) (by omega)
                  else
                    exact chunk284 q hodd (by omega) (by omega)
                else
                  if hb288 : q < 28603 then
                    exact chunk285 q hodd (by omega) (by omega)
                  else
                    exact chunk286 q hodd (by omega) (by omega)
              else
                if hb289 : q < 28903 then
                  if hb290 : q < 28803 then
                    exact chunk287 q hodd (by omega) (by omega)
                  else
                    exact chunk288 q hodd (by omega) (by omega)
                else
                  if hb291 : q < 29003 then
                    exact chunk289 q hodd (by omega) (by omega)
                  else
                    exact chunk290 q hodd (by omega) (by omega)
            else
              if hb292 : q < 29603 then
                if hb293 : q < 29403 then
                  if hb294 : q < 29303 then
                    if hb295 : q < 29203 then
                      exact chunk291 q hodd (by omega) (by omega)
                    else
                      exact chunk292 q hodd (by omega) (by omega)
                  else
                    exact chunk293 q hodd (by omega) (by omega)
                else
                  if hb296 : q < 29503 then
                    exact chunk294 q hodd (by omega) (by omega)
                  else
                    exact chunk295 q hodd (by omega) (by omega)
              else
                if hb297 : q < 29803 then
                  if hb298 : q < 29703 then
                    exact chunk296 q hodd (by omega) (by omega)
                  else
                    exact chunk297 q hodd (by omega) (by omega)
                else
                  if hb299 : q < 29903 then
                    exact chunk298 q hodd (by omega) (by omega)
                  else
                    exact chunk299 q hodd (by omega) (by omega)
