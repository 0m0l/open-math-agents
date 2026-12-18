import OMAReductions.R_OeisA233864_conjecture_1_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def primesLeB : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private lemma primesLeB_prime : ∀ p ∈ primesLeB, p.Prime := by
  intro p hp
  simp only [primesLeB, List.mem_cons, List.not_mem_nil, or_false] at hp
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

private lemma primorialB_covers : ∀ d : ℕ, 2 ≤ d → d ≤ 54 → ∃ q ∈ primesLeB, q ∣ d := by
  intro d hlo hhi
  if hr1 : d < 52 then exact checkRange_sound 2 50 rfl d hlo hr1
  else exact checkRange_sound 52 3 rfl d (by omega) (by omega)

private lemma isPrimeFast_sound {n : ℕ} (h : (primesLeB.contains n || (54 < n && n < 3025 && primesLeB.all (fun q => n % q != 0))) = true) :
    n.Prime := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with hmem | ⟨⟨hlo, hhi⟩, hgcd⟩
  · exact primesLeB_prime n hmem
  · by_contra hnp
    have hn1 : n ≠ 1 := by omega
    have hn0 : 0 < n := by omega
    have hmin_prime : n.minFac.Prime := Nat.minFac_prime hn1
    have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hn0 hnp
    have hmin_le : n.minFac ≤ 54 := by nlinarith
    rcases primorialB_covers n.minFac hmin_prime.two_le hmin_le with ⟨q, hqm, hqdvd⟩
    have hq_dvd_n : q ∣ n := hqdvd.trans (Nat.minFac_dvd n)
    have hmod0 : n % q = 0 := Nat.dvd_iff_mod_eq_zero.mp hq_dvd_n
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hgcd
    exact hgcd q hqm hmod0

private def isPrimeFast (n : ℕ) : Bool :=
  primesLeB.contains n || (54 < n && n < 3025 && primesLeB.all (fun q => n % q != 0))

private def checkWits (start : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    let bigN := 2 * start - 1
    let m := p + 1
    (1 ≤ p) && (m < bigN) && isPrimeFast p && isPrimeFast (bigN - m) && isPrimeFast (bigN + m) && checkWits (start + 1) ps

private lemma checkWits_sound :
    ∀ (start : ℕ) (ws : List ℕ), 0 < start → checkWits start ws = true →
      ∀ n : ℕ, start ≤ n → n < start + ws.length → 0 < OeisA233864.a n
  | _, [], _, _, n, h1, h2 => by simp at h2; omega
  | start, p :: ps, hpos, h, n, h1, h2 => by
    simp only [checkWits, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases heq : n = start
    · subst heq
      obtain ⟨⟨⟨⟨⟨hp1, hmlt⟩, hpp⟩, hlo_p⟩, hhi_p⟩, _⟩ := h
      have hp_prime : p.Prime := isPrimeFast_sound hpp
      have hlo_prime : (2 * n - 1 - (p + 1)).Prime := isPrimeFast_sound hlo_p
      have hhi_prime : (2 * n - 1 + (p + 1)).Prime := isPrimeFast_sound hhi_p
      have hsig : σ 1 p = p + 1 := by
        rw [sigma_apply, hp_prime.divisors]
        simp [Finset.sum_pair hp_prime.ne_one.symm, add_comm]
      unfold OeisA233864.a
      rw [if_neg hpos.ne']
      apply Finset.card_pos.mpr
      refine ⟨p + 1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, Finset.mem_Ico.mpr ⟨hp1, by omega⟩, hsig⟩, hmlt, hlo_prime, hhi_prime⟩⟩
    · exact checkWits_sound (start + 1) ps (by omega) h.2 n (by omega) (by simp at h2; omega)

private def wits0 : List ℕ := [29, 79, 11, 23, 37, 41, 83, 31, 83, 11, 37, 29, 11, 19, 17, 17, 19, 17, 29, 7, 47, 5, 7, 53, 17, 37, 5, 17, 43, 41, 11, 3, 17, 29, 19, 11, 5, 7, 23, 29, 7, 233, 11, 13, 29, 17, 3, 5, 23, 19]
private lemma chunk0 : ∀ n : ℕ, 151 ≤ n → n < 201 → 0 < OeisA233864.a n :=
  checkWits_sound 151 wits0 (by omega) rfl
private def wits1 : List ℕ := [17, 5, 3, 23, 11, 31, 29, 5, 43, 29, 11, 43, 5, 5, 19, 11, 23, 3, 5, 17, 7, 23, 11, 13, 17, 11, 3, 5, 83, 19, 17, 23, 43, 23, 29, 7, 5, 11, 13, 11, 17, 3, 5, 53, 31, 11, 5, 3, 5, 41]
private lemma chunk1 : ∀ n : ℕ, 201 ≤ n → n < 251 → 0 < OeisA233864.a n :=
  checkWits_sound 201 wits1 (by omega) rfl
private def wits2 : List ℕ := [61, 53, 17, 109, 47, 11, 73, 5, 29, 79, 41, 23, 37, 59, 41, 31, 23, 11, 79, 17, 101, 19, 23, 23, 7, 41, 53, 7, 89, 11, 37, 5, 41, 3, 47, 29, 3, 11, 29, 7, 11, 59, 7, 29, 11, 67, 5, 17, 3, 41]
private lemma chunk2 : ∀ n : ℕ, 251 ≤ n → n < 301 → 0 < OeisA233864.a n :=
  checkWits_sound 251 wits2 (by omega) rfl
private def wits3 : List ℕ := [29, 3, 11, 5, 7, 41, 5, 37, 23, 11, 19, 23, 5, 13, 11, 11, 13, 17, 5, 7, 41, 29, 13, 5, 41, 7, 5, 53, 3, 17, 29, 19, 11, 5, 7, 11, 53, 43, 23, 47, 19, 89, 23, 3, 11, 17, 79, 47, 53, 97]
private lemma chunk3 : ∀ n : ℕ, 301 ≤ n → n < 351 → 0 < OeisA233864.a n :=
  checkWits_sound 301 wits3 (by omega) rfl
private def wits4 : List ℕ := [17, 29, 3, 53, 17, 97, 29, 23, 43, 41, 11, 3, 47, 83, 67, 11, 5, 7, 59, 11, 31, 83, 5, 3, 47, 17, 19, 53, 29, 67, 59, 5, 3, 5, 17, 37, 53, 47, 19, 17, 29, 13, 11, 179, 19, 17, 59, 43, 23, 11]
private lemma chunk4 : ∀ n : ℕ, 351 ≤ n → n < 401 → 0 < OeisA233864.a n :=
  checkWits_sound 351 wits4 (by omega) rfl
private def wits5 : List ℕ := [61, 5, 17, 19, 11, 41, 43, 5, 5, 7, 59, 53, 3, 29, 89, 7, 5, 23, 103, 17, 11, 13, 17, 59, 37, 11, 23, 31, 29, 47, 109, 23, 11, 13, 11, 11, 13, 11, 89, 67, 59, 23, 61, 23, 29, 37, 53, 11, 13, 11]
private lemma chunk5 : ∀ n : ℕ, 401 ≤ n → n < 451 → 0 < OeisA233864.a n :=
  checkWits_sound 401 wits5 (by omega) rfl
private def wits6 : List ℕ := [17, 43, 23, 29, 31, 29, 5, 3, 29, 89, 61, 59, 41, 19, 17, 101, 3, 5, 29, 31, 11, 23, 7, 5, 41, 31, 23, 131, 19, 11, 101, 139, 11, 29, 61, 41, 89, 7, 5, 11, 127, 29, 47, 3, 41, 71, 109, 17, 89, 31]
private lemma chunk6 : ∀ n : ℕ, 451 ≤ n → n < 501 → 0 < OeisA233864.a n :=
  checkWits_sound 451 wits6 (by omega) rfl
private def wits7 : List ℕ := [17, 5, 7, 23, 11, 19, 83, 5, 3, 41, 11, 139, 5, 5, 19, 17, 179, 3, 23, 29, 7, 59, 5, 13, 101, 11, 43, 5, 5, 37, 29, 23, 3, 83, 17, 19, 23, 11, 13, 17, 11, 13, 23, 149, 19, 59, 23, 7, 5, 29]
private lemma chunk7 : ∀ n : ℕ, 501 ≤ n → n < 551 → 0 < OeisA233864.a n :=
  checkWits_sound 501 wits7 (by omega) rfl
private def wits8 : List ℕ := [7, 5, 11, 43, 167, 17, 3, 101, 53, 31, 29, 5, 37, 23, 41, 61, 29, 17, 13, 41, 11, 19, 41, 23, 31, 41, 59, 31, 5, 41, 31, 53, 47, 3, 17, 41, 19, 11, 23, 7, 227, 29, 31, 5, 59, 37, 29, 41, 3, 17]
private lemma chunk8 : ∀ n : ℕ, 551 ≤ n → n < 601 → 0 < OeisA233864.a n :=
  checkWits_sound 551 wits8 (by omega) rfl
private def wits9 : List ℕ := [29, 73, 11, 5, 7, 17, 83, 13, 233, 17, 7, 5, 11, 3, 47, 17, 3, 41, 83, 37, 17, 5, 13, 29, 47, 37, 23, 23, 19, 29, 29, 13, 41, 29, 19, 11, 23, 43, 83, 41, 79, 5, 5, 3, 11, 11, 3, 5, 5, 7]
private lemma chunk9 : ∀ n : ℕ, 601 ≤ n → n < 651 → 0 < OeisA233864.a n :=
  checkWits_sound 601 wits9 (by omega) rfl
private def wits10 : List ℕ := [17, 23, 13, 293, 11, 7, 5, 11, 163, 41, 107, 3, 41, 239, 31, 29, 263, 31, 29, 41, 19, 23, 53, 19, 59, 29, 73, 53, 239, 67, 71, 59, 43, 5, 89, 67, 53, 47, 3, 59, 89, 103, 23, 59, 61, 17, 89, 13, 29, 71]
private lemma chunk10 : ∀ n : ℕ, 651 ≤ n → n < 701 → 0 < OeisA233864.a n :=
  checkWits_sound 651 wits10 (by omega) rfl
private def wits11 : List ℕ := [79, 29, 23, 79, 41, 11, 13, 107, 113, 19, 11, 23, 97, 53, 29, 7, 5, 11, 13, 11, 11, 3, 5, 23, 151, 41, 5, 3, 23, 11, 31, 23, 5, 13, 17, 11, 13, 23, 5, 7, 29, 59, 3, 5, 41, 7, 5, 47, 13, 11]
private lemma chunk11 : ∀ n : ℕ, 701 ≤ n → n < 751 → 0 < OeisA233864.a n :=
  checkWits_sound 701 wits11 (by omega) rfl
private def wits12 : List ℕ := [29, 19, 5, 23, 61, 11, 29, 43, 5, 29, 31, 29, 41, 3, 29, 47, 73, 23, 5, 67, 17, 53, 13, 23, 17, 7, 29, 11, 13, 47, 17, 3, 5, 263, 37, 11, 5, 3, 5, 29, 31, 23, 41, 19, 17, 101, 13, 11, 29, 19]
private lemma chunk12 : ∀ n : ℕ, 751 ≤ n → n < 801 → 0 < OeisA233864.a n :=
  checkWits_sound 751 wits12 (by omega) rfl
private def wits13 : List ℕ := [17, 5, 3, 5, 11, 211, 5, 5, 3, 17, 41, 3, 11, 29, 7, 179, 23, 151, 29, 17, 181, 23, 17, 19, 47, 41, 43, 41, 89, 37, 47, 5, 43, 29, 71, 61, 59, 17, 19, 41, 11, 13, 47, 59, 19, 131, 29, 37, 89, 41]
private lemma chunk13 : ∀ n : ℕ, 801 ≤ n → n < 851 → 0 < OeisA233864.a n :=
  checkWits_sound 801 wits13 (by omega) rfl
private def wits14 : List ℕ := [7, 5, 41, 13, 11, 11, 19, 5, 23, 151, 11, 23, 61, 5, 29, 181, 113, 11, 3, 71, 17, 43, 131, 5, 127, 137, 5, 31, 89, 17, 61, 149, 11, 19, 101, 11, 13, 137, 23, 31, 167, 5, 37, 89, 11, 31, 83, 5, 13, 11]
private lemma chunk14 : ∀ n : ℕ, 851 ≤ n → n < 901 → 0 < OeisA233864.a n :=
  checkWits_sound 851 wits14 (by omega) rfl
private def wits15 : List ℕ := [59, 19, 17, 23, 61, 89, 53, 31, 5, 41, 67, 89, 41, 3, 17, 29, 43, 11, 113, 7, 29, 89, 43, 23, 17, 19, 233, 23, 73, 11, 71, 109, 41, 5, 7, 59, 5, 3, 29, 131, 7, 5, 101, 13, 11, 59, 13, 5, 113, 31]
private lemma chunk15 : ∀ n : ℕ, 901 ≤ n → n < 951 → 0 < OeisA233864.a n :=
  checkWits_sound 901 wits15 (by omega) rfl
private def wits16 : List ℕ := [11, 29, 43, 5, 41, 37, 89, 83, 163, 11, 89, 139, 23, 59, 67, 17, 53, 61, 59, 59, 7, 29, 71, 79, 47, 191, 19, 23, 173, 79, 11, 29, 13, 59, 17, 97, 23, 23, 103, 47, 29, 3, 11, 233, 37, 11, 5, 7, 83, 11]
private lemma chunk16 : ∀ n : ℕ, 951 ≤ n → n < 1001 → 0 < OeisA233864.a n :=
  checkWits_sound 951 wits16 (by omega) rfl
private def wits17 : List ℕ := [67, 23, 5, 3, 29, 17, 13, 11, 233, 7, 17, 5, 13, 53, 149, 31, 5, 17, 43, 41, 11, 43, 17, 113, 19, 11, 59, 43, 29, 29, 7, 23, 47, 13, 29, 17, 79, 5, 59, 61, 17, 29, 3, 23, 71, 7, 5, 41, 13, 11]
private lemma chunk17 : ∀ n : ℕ, 1001 ≤ n → n < 1051 → 0 < OeisA233864.a n :=
  checkWits_sound 1001 wits17 (by omega) rfl
private def wits18 : List ℕ := [11, 103, 5, 23, 19, 29, 23, 97, 89, 101, 7, 83, 11, 13, 179, 47, 3, 5, 5, 127, 11, 59, 7, 5, 11, 61, 53, 23, 3, 47, 17, 73, 101, 53, 37, 41, 29, 31, 89, 41, 127, 29, 53, 193, 47, 11, 13, 41, 53, 37]
private lemma chunk18 : ∀ n : ℕ, 1051 ≤ n → n < 1101 → 0 < OeisA233864.a n :=
  checkWits_sound 1051 wits18 (by omega) rfl
private def wits19 : List ℕ := [71, 89, 61, 233, 29, 31, 59, 53, 3, 89, 17, 19, 11, 23, 7, 101, 53, 31, 29, 101, 97, 29, 5, 3, 107, 29, 13, 11, 53, 7, 47, 23, 43, 29, 17, 67, 59, 5, 3, 71, 11, 13, 11, 5, 7, 17, 53, 13, 53, 11]
private lemma chunk19 : ∀ n : ℕ, 1101 ≤ n → n < 1151 → 0 < OeisA233864.a n :=
  checkWits_sound 1101 wits19 (by omega) rfl
private def wits20 : List ℕ := [7, 5, 83, 103, 41, 29, 19, 17, 23, 31, 11, 53, 13, 29, 17, 19, 23, 41, 3, 41, 29, 3, 5, 359, 7, 41, 83, 43, 23, 11, 19, 29, 17, 73, 11, 101, 103, 17, 5, 31, 29, 5, 3, 5, 47, 7, 53, 107, 13, 17]
private lemma chunk20 : ∀ n : ℕ, 1151 ≤ n → n < 1201 → 0 < OeisA233864.a n :=
  checkWits_sound 1151 wits20 (by omega) rfl
private def wits21 : List ℕ := [149, 13, 5, 29, 31, 11, 23, 31, 5, 47, 37, 23, 41, 283, 11, 41, 43, 11, 233, 151, 17, 59, 97, 29, 71, 79, 5, 17, 19, 17, 89, 3, 83, 83, 79, 59, 83, 103, 53, 41, 97, 59, 17, 103, 41, 101, 199, 47, 23, 31]
private lemma chunk21 : ∀ n : ℕ, 1201 ≤ n → n < 1251 → 0 < OeisA233864.a n :=
  checkWits_sound 1201 wits21 (by omega) rfl
private def wits22 : List ℕ := [41, 113, 37, 83, 41, 37, 173, 41, 13, 59, 17, 19, 83, 23, 61, 89, 59, 3, 5, 17, 37, 149, 5, 3, 71, 167, 3, 23, 89, 19, 17, 269, 13, 23, 47, 19, 113, 17, 109, 29, 107, 79, 5, 29, 31, 41, 53, 37, 179, 47]
private lemma chunk22 : ∀ n : ℕ, 1251 ≤ n → n < 1301 → 0 < OeisA233864.a n :=
  checkWits_sound 1251 wits22 (by omega) rfl

theorem OMA.solution : OMA.R_OeisA233864_conjecture_1_R1_H2_R1.H1 := by
  intro n hlo hhi
  if hb1 : n < 751 then
    if hb2 : n < 451 then
      if hb3 : n < 301 then
        if hb4 : n < 251 then
          if hb5 : n < 201 then
            exact chunk0 n (by omega) (by omega)
          else
            exact chunk1 n (by omega) (by omega)
        else
          exact chunk2 n (by omega) (by omega)
      else
        if hb6 : n < 401 then
          if hb7 : n < 351 then
            exact chunk3 n (by omega) (by omega)
          else
            exact chunk4 n (by omega) (by omega)
        else
          exact chunk5 n (by omega) (by omega)
    else
      if hb8 : n < 601 then
        if hb9 : n < 551 then
          if hb10 : n < 501 then
            exact chunk6 n (by omega) (by omega)
          else
            exact chunk7 n (by omega) (by omega)
        else
          exact chunk8 n (by omega) (by omega)
      else
        if hb11 : n < 701 then
          if hb12 : n < 651 then
            exact chunk9 n (by omega) (by omega)
          else
            exact chunk10 n (by omega) (by omega)
        else
          exact chunk11 n (by omega) (by omega)
  else
    if hb13 : n < 1051 then
      if hb14 : n < 901 then
        if hb15 : n < 851 then
          if hb16 : n < 801 then
            exact chunk12 n (by omega) (by omega)
          else
            exact chunk13 n (by omega) (by omega)
        else
          exact chunk14 n (by omega) (by omega)
      else
        if hb17 : n < 1001 then
          if hb18 : n < 951 then
            exact chunk15 n (by omega) (by omega)
          else
            exact chunk16 n (by omega) (by omega)
        else
          exact chunk17 n (by omega) (by omega)
    else
      if hb19 : n < 1201 then
        if hb20 : n < 1151 then
          if hb21 : n < 1101 then
            exact chunk18 n (by omega) (by omega)
          else
            exact chunk19 n (by omega) (by omega)
        else
          exact chunk20 n (by omega) (by omega)
      else
        if hb22 : n < 1251 then
          exact chunk21 n (by omega) (by omega)
        else
          exact chunk22 n (by omega) (by omega)
