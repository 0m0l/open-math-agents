import OMAReductions.R_oeis_a238570_R1

open OMA.S_oeis_a238570

private def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > p then true
    else if p % d == 0 then false
    else noDiv p fuel (d + 1)

private lemma noDiv_true_sound (p : ℕ) :
    ∀ fuel d, noDiv p fuel d = true → p < (d + fuel) * (d + fuel) →
      ∀ k, d ≤ k → k * k ≤ p → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ hlt k hdk hkk; nlinarith
  | succ fuel ih =>
    intro d hnd hlt k hdk hkk hdvd
    simp only [noDiv] at hnd
    split_ifs at hnd with h1 h2
    · nlinarith
    · by_cases hkd : k = d
      · subst hkd
        simp only [beq_iff_eq] at h2
        exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) hnd (by ring_nf at hlt ⊢; omega) k (by omega) hkk hdvd

private lemma noDiv_false_sound (p : ℕ) :
    ∀ fuel d, 2 ≤ d → noDiv p fuel d = false → ∃ k, 2 ≤ k ∧ k * k ≤ p ∧ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ h; simp [noDiv] at h
  | succ fuel ih =>
    intro d hd hnd
    simp only [noDiv] at hnd
    split_ifs at hnd with h1 h2
    · exact ⟨d, hd, by omega, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)⟩
    · exact ih (d + 1) (by omega) hnd

private def isPrimeB (p : ℕ) : Bool :=
  2 ≤ p && noDiv p 60 2

private lemma isPrimeB_iff {p : ℕ} (hplt : p ≤ 3600) :
    isPrimeB p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
    by_contra hcomp
    have hp1 : p ≠ 1 := by omega
    have hr : p.minFac.Prime := Nat.minFac_prime hp1
    have hrd : p.minFac ∣ p := Nat.minFac_dvd p
    have hrsq : p.minFac * p.minFac ≤ p := by
      have := Nat.minFac_sq_le_self (by omega) hcomp
      nlinarith
    exact noDiv_true_sound p 60 2 h.2 (by omega) p.minFac hr.two_le hrsq hrd
  · intro hp
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hp.two_le, ?_⟩
    by_contra hne
    have hf : noDiv p 60 2 = false := Bool.eq_false_iff.mpr hne
    obtain ⟨k, hk2, hksq, hkdvd⟩ := noDiv_false_sound p 60 2 (le_refl 2) hf
    rcases hp.eq_one_or_self_of_dvd k hkdvd with h1 | hself
    · omega
    · nlinarith

private def countRange : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, cur, acc => countRange fuel (cur + 1) (acc + if isPrimeB cur then 1 else 0)

private lemma countRange_eq :
    ∀ fuel cur acc, cur + fuel ≤ 3601 →
      countRange fuel cur acc = acc + (Nat.count Nat.Prime (cur + fuel) - Nat.count Nat.Prime cur) := by
  intro fuel
  induction fuel with
  | zero => intro cur acc _; simp [countRange]
  | succ fuel ih =>
    intro cur acc hle
    simp only [countRange]
    have h1 := ih (cur + 1) (acc + if isPrimeB cur then 1 else 0) (by omega)
    have hcur_le : cur ≤ 3600 := by omega
    have hiff : isPrimeB cur = true ↔ cur.Prime := isPrimeB_iff hcur_le
    have hadd : cur + 1 + fuel = cur + (fuel + 1) := by omega
    rw [hadd] at h1
    rw [h1]
    have hmono2 : Nat.count Nat.Prime (cur + 1) ≤ Nat.count Nat.Prime (cur + (fuel + 1)) :=
      Nat.count_monotone Nat.Prime (by omega)
    have hsucc : Nat.count Nat.Prime (cur + 1) = Nat.count Nat.Prime cur + if cur.Prime then 1 else 0 :=
      Nat.count_succ Nat.Prime cur
    by_cases hp : cur.Prime
    · have hb : isPrimeB cur = true := hiff.mpr hp
      simp only [hb, ↓reduceIte, if_pos hp] at hsucc ⊢
      omega
    · have hb : isPrimeB cur = false := Bool.eq_false_iff.mpr (fun h => hp (hiff.mp h))
      simp only [hb, Bool.false_eq_true, ↓reduceIte, if_neg hp] at hsucc ⊢
      omega

private lemma pi_step {a b va vb : ℕ} (ha : a ≤ b) (hb : b ≤ 3600)
    (hva : Nat.primeCounting a = va)
    (hcnt : countRange (b - a) (a + 1) va = vb) :
    Nat.primeCounting b = vb := by
  simp only [Nat.primeCounting, Nat.primeCounting'] at hva ⊢
  have h1 := countRange_eq (b - a) (a + 1) va (by omega)
  have heq : a + 1 + (b - a) = b + 1 := by omega
  rw [heq, hcnt] at h1
  have hmono : Nat.count Nat.Prime (a + 1) ≤ Nat.count Nat.Prime (b + 1) :=
    Nat.count_monotone Nat.Prime (by omega)
  omega

private theorem pi_0 : Nat.primeCounting 0 = 0 := by decide

private theorem pi_1 : Nat.primeCounting (1 ^ 2) = 0 :=
  pi_step (a := 0) (b := 1) (by omega) (by omega) pi_0 (by rfl)
private theorem pi_2 : Nat.primeCounting (2 ^ 2) = 2 :=
  pi_step (a := 1) (b := 4) (by omega) (by omega) pi_1 (by rfl)
private theorem pi_3 : Nat.primeCounting (3 ^ 2) = 4 :=
  pi_step (a := 4) (b := 9) (by omega) (by omega) pi_2 (by rfl)
private theorem pi_4 : Nat.primeCounting (4 ^ 2) = 6 :=
  pi_step (a := 9) (b := 16) (by omega) (by omega) pi_3 (by rfl)
private theorem pi_5 : Nat.primeCounting (5 ^ 2) = 9 :=
  pi_step (a := 16) (b := 25) (by omega) (by omega) pi_4 (by rfl)
private theorem pi_6 : Nat.primeCounting (6 ^ 2) = 11 :=
  pi_step (a := 25) (b := 36) (by omega) (by omega) pi_5 (by rfl)
private theorem pi_7 : Nat.primeCounting (7 ^ 2) = 15 :=
  pi_step (a := 36) (b := 49) (by omega) (by omega) pi_6 (by rfl)
private theorem pi_8 : Nat.primeCounting (8 ^ 2) = 18 :=
  pi_step (a := 49) (b := 64) (by omega) (by omega) pi_7 (by rfl)
private theorem pi_9 : Nat.primeCounting (9 ^ 2) = 22 :=
  pi_step (a := 64) (b := 81) (by omega) (by omega) pi_8 (by rfl)
private theorem pi_10 : Nat.primeCounting (10 ^ 2) = 25 :=
  pi_step (a := 81) (b := 100) (by omega) (by omega) pi_9 (by rfl)
private theorem pi_11 : Nat.primeCounting (11 ^ 2) = 30 :=
  pi_step (a := 100) (b := 121) (by omega) (by omega) pi_10 (by rfl)
private theorem pi_12 : Nat.primeCounting (12 ^ 2) = 34 :=
  pi_step (a := 121) (b := 144) (by omega) (by omega) pi_11 (by rfl)
private theorem pi_13 : Nat.primeCounting (13 ^ 2) = 39 :=
  pi_step (a := 144) (b := 169) (by omega) (by omega) pi_12 (by rfl)
private theorem pi_14 : Nat.primeCounting (14 ^ 2) = 44 :=
  pi_step (a := 169) (b := 196) (by omega) (by omega) pi_13 (by rfl)
private theorem pi_15 : Nat.primeCounting (15 ^ 2) = 48 :=
  pi_step (a := 196) (b := 225) (by omega) (by omega) pi_14 (by rfl)
private theorem pi_16 : Nat.primeCounting (16 ^ 2) = 54 :=
  pi_step (a := 225) (b := 256) (by omega) (by omega) pi_15 (by rfl)
private theorem pi_17 : Nat.primeCounting (17 ^ 2) = 61 :=
  pi_step (a := 256) (b := 289) (by omega) (by omega) pi_16 (by rfl)
private theorem pi_18 : Nat.primeCounting (18 ^ 2) = 66 :=
  pi_step (a := 289) (b := 324) (by omega) (by omega) pi_17 (by rfl)
private theorem pi_19 : Nat.primeCounting (19 ^ 2) = 72 :=
  pi_step (a := 324) (b := 361) (by omega) (by omega) pi_18 (by rfl)
private theorem pi_20 : Nat.primeCounting (20 ^ 2) = 78 :=
  pi_step (a := 361) (b := 400) (by omega) (by omega) pi_19 (by rfl)
private theorem pi_21 : Nat.primeCounting (21 ^ 2) = 85 := by
  have h1 : Nat.primeCounting 435 = 84 := pi_step (a := 400) (b := 435) (by omega) (by omega) pi_20 (by rfl)
  exact pi_step (a := 435) (b := 441) (by omega) (by omega) h1 (by rfl)
private theorem pi_22 : Nat.primeCounting (22 ^ 2) = 92 := by
  have h1 : Nat.primeCounting 476 = 91 := pi_step (a := 441) (b := 476) (by omega) (by omega) pi_21 (by rfl)
  exact pi_step (a := 476) (b := 484) (by omega) (by omega) h1 (by rfl)
private theorem pi_23 : Nat.primeCounting (23 ^ 2) = 99 := by
  have h1 : Nat.primeCounting 519 = 97 := pi_step (a := 484) (b := 519) (by omega) (by omega) pi_22 (by rfl)
  exact pi_step (a := 519) (b := 529) (by omega) (by omega) h1 (by rfl)
private theorem pi_24 : Nat.primeCounting (24 ^ 2) = 105 := by
  have h1 : Nat.primeCounting 564 = 103 := pi_step (a := 529) (b := 564) (by omega) (by omega) pi_23 (by rfl)
  exact pi_step (a := 564) (b := 576) (by omega) (by omega) h1 (by rfl)
private theorem pi_25 : Nat.primeCounting (25 ^ 2) = 114 := by
  have h1 : Nat.primeCounting 611 = 111 := pi_step (a := 576) (b := 611) (by omega) (by omega) pi_24 (by rfl)
  exact pi_step (a := 611) (b := 625) (by omega) (by omega) h1 (by rfl)
private theorem pi_26 : Nat.primeCounting (26 ^ 2) = 122 := by
  have h1 : Nat.primeCounting 660 = 120 := pi_step (a := 625) (b := 660) (by omega) (by omega) pi_25 (by rfl)
  exact pi_step (a := 660) (b := 676) (by omega) (by omega) h1 (by rfl)
private theorem pi_27 : Nat.primeCounting (27 ^ 2) = 129 := by
  have h1 : Nat.primeCounting 711 = 127 := pi_step (a := 676) (b := 711) (by omega) (by omega) pi_26 (by rfl)
  exact pi_step (a := 711) (b := 729) (by omega) (by omega) h1 (by rfl)
private theorem pi_28 : Nat.primeCounting (28 ^ 2) = 137 := by
  have h1 : Nat.primeCounting 764 = 135 := pi_step (a := 729) (b := 764) (by omega) (by omega) pi_27 (by rfl)
  exact pi_step (a := 764) (b := 784) (by omega) (by omega) h1 (by rfl)
private theorem pi_29 : Nat.primeCounting (29 ^ 2) = 146 := by
  have h1 : Nat.primeCounting 819 = 141 := pi_step (a := 784) (b := 819) (by omega) (by omega) pi_28 (by rfl)
  exact pi_step (a := 819) (b := 841) (by omega) (by omega) h1 (by rfl)
private theorem pi_30 : Nat.primeCounting (30 ^ 2) = 154 := by
  have h1 : Nat.primeCounting 876 = 150 := pi_step (a := 841) (b := 876) (by omega) (by omega) pi_29 (by rfl)
  exact pi_step (a := 876) (b := 900) (by omega) (by omega) h1 (by rfl)
private theorem pi_31 : Nat.primeCounting (31 ^ 2) = 162 := by
  have h1 : Nat.primeCounting 935 = 158 := pi_step (a := 900) (b := 935) (by omega) (by omega) pi_30 (by rfl)
  exact pi_step (a := 935) (b := 961) (by omega) (by omega) h1 (by rfl)
private theorem pi_32 : Nat.primeCounting (32 ^ 2) = 172 := by
  have h1 : Nat.primeCounting 996 = 167 := pi_step (a := 961) (b := 996) (by omega) (by omega) pi_31 (by rfl)
  exact pi_step (a := 996) (b := 1024) (by omega) (by omega) h1 (by rfl)
private theorem pi_33 : Nat.primeCounting (33 ^ 2) = 181 := by
  have h1 : Nat.primeCounting 1059 = 177 := pi_step (a := 1024) (b := 1059) (by omega) (by omega) pi_32 (by rfl)
  exact pi_step (a := 1059) (b := 1089) (by omega) (by omega) h1 (by rfl)
private theorem pi_34 : Nat.primeCounting (34 ^ 2) = 191 := by
  have h1 : Nat.primeCounting 1124 = 188 := pi_step (a := 1089) (b := 1124) (by omega) (by omega) pi_33 (by rfl)
  exact pi_step (a := 1124) (b := 1156) (by omega) (by omega) h1 (by rfl)
private theorem pi_35 : Nat.primeCounting (35 ^ 2) = 200 := by
  have h1 : Nat.primeCounting 1191 = 195 := pi_step (a := 1156) (b := 1191) (by omega) (by omega) pi_34 (by rfl)
  exact pi_step (a := 1191) (b := 1225) (by omega) (by omega) h1 (by rfl)
private theorem pi_36 : Nat.primeCounting (36 ^ 2) = 210 := by
  have h1 : Nat.primeCounting 1260 = 205 := pi_step (a := 1225) (b := 1260) (by omega) (by omega) pi_35 (by rfl)
  have h2 : Nat.primeCounting 1295 = 210 := pi_step (a := 1260) (b := 1295) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 1295) (b := 1296) (by omega) (by omega) h2 (by rfl)
private theorem pi_37 : Nat.primeCounting (37 ^ 2) = 219 := by
  have h1 : Nat.primeCounting 1331 = 217 := pi_step (a := 1296) (b := 1331) (by omega) (by omega) pi_36 (by rfl)
  have h2 : Nat.primeCounting 1366 = 218 := pi_step (a := 1331) (b := 1366) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 1366) (b := 1369) (by omega) (by omega) h2 (by rfl)
private theorem pi_38 : Nat.primeCounting (38 ^ 2) = 228 := by
  have h1 : Nat.primeCounting 1404 = 222 := pi_step (a := 1369) (b := 1404) (by omega) (by omega) pi_37 (by rfl)
  have h2 : Nat.primeCounting 1439 = 228 := pi_step (a := 1404) (b := 1439) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 1439) (b := 1444) (by omega) (by omega) h2 (by rfl)
private theorem pi_39 : Nat.primeCounting (39 ^ 2) = 240 := by
  have h1 : Nat.primeCounting 1479 = 233 := pi_step (a := 1444) (b := 1479) (by omega) (by omega) pi_38 (by rfl)
  have h2 : Nat.primeCounting 1514 = 240 := pi_step (a := 1479) (b := 1514) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 1514) (b := 1521) (by omega) (by omega) h2 (by rfl)
private theorem pi_40 : Nat.primeCounting (40 ^ 2) = 251 := by
  have h1 : Nat.primeCounting 1556 = 245 := pi_step (a := 1521) (b := 1556) (by omega) (by omega) pi_39 (by rfl)
  have h2 : Nat.primeCounting 1591 = 250 := pi_step (a := 1556) (b := 1591) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 1591) (b := 1600) (by omega) (by omega) h2 (by rfl)
private theorem pi_41 : Nat.primeCounting (41 ^ 2) = 263 := by
  have h1 : Nat.primeCounting 1635 = 258 := pi_step (a := 1600) (b := 1635) (by omega) (by omega) pi_40 (by rfl)
  have h2 : Nat.primeCounting 1670 = 263 := pi_step (a := 1635) (b := 1670) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 1670) (b := 1681) (by omega) (by omega) h2 (by rfl)
private theorem pi_42 : Nat.primeCounting (42 ^ 2) = 274 := by
  have h1 : Nat.primeCounting 1716 = 267 := pi_step (a := 1681) (b := 1716) (by omega) (by omega) pi_41 (by rfl)
  have h2 : Nat.primeCounting 1751 = 272 := pi_step (a := 1716) (b := 1751) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 1751) (b := 1764) (by omega) (by omega) h2 (by rfl)
private theorem pi_43 : Nat.primeCounting (43 ^ 2) = 283 := by
  have h1 : Nat.primeCounting 1799 = 278 := pi_step (a := 1764) (b := 1799) (by omega) (by omega) pi_42 (by rfl)
  have h2 : Nat.primeCounting 1834 = 282 := pi_step (a := 1799) (b := 1834) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 1834) (b := 1849) (by omega) (by omega) h2 (by rfl)
private theorem pi_44 : Nat.primeCounting (44 ^ 2) = 295 := by
  have h1 : Nat.primeCounting 1884 = 289 := pi_step (a := 1849) (b := 1884) (by omega) (by omega) pi_43 (by rfl)
  have h2 : Nat.primeCounting 1919 = 293 := pi_step (a := 1884) (b := 1919) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 1919) (b := 1936) (by omega) (by omega) h2 (by rfl)
private theorem pi_45 : Nat.primeCounting (45 ^ 2) = 306 := by
  have h1 : Nat.primeCounting 1971 = 297 := pi_step (a := 1936) (b := 1971) (by omega) (by omega) pi_44 (by rfl)
  have h2 : Nat.primeCounting 2006 = 304 := pi_step (a := 1971) (b := 2006) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 2006) (b := 2025) (by omega) (by omega) h2 (by rfl)
private theorem pi_46 : Nat.primeCounting (46 ^ 2) = 319 := by
  have h1 : Nat.primeCounting 2060 = 310 := pi_step (a := 2025) (b := 2060) (by omega) (by omega) pi_45 (by rfl)
  have h2 : Nat.primeCounting 2095 = 316 := pi_step (a := 2060) (b := 2095) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 2095) (b := 2116) (by omega) (by omega) h2 (by rfl)
private theorem pi_47 : Nat.primeCounting (47 ^ 2) = 329 := by
  have h1 : Nat.primeCounting 2151 = 324 := pi_step (a := 2116) (b := 2151) (by omega) (by omega) pi_46 (by rfl)
  have h2 : Nat.primeCounting 2186 = 327 := pi_step (a := 2151) (b := 2186) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 2186) (b := 2209) (by omega) (by omega) h2 (by rfl)
private theorem pi_48 : Nat.primeCounting (48 ^ 2) = 342 := by
  have h1 : Nat.primeCounting 2244 = 334 := pi_step (a := 2209) (b := 2244) (by omega) (by omega) pi_47 (by rfl)
  have h2 : Nat.primeCounting 2279 = 338 := pi_step (a := 2244) (b := 2279) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 2279) (b := 2304) (by omega) (by omega) h2 (by rfl)
private theorem pi_49 : Nat.primeCounting (49 ^ 2) = 357 := by
  have h1 : Nat.primeCounting 2339 = 346 := pi_step (a := 2304) (b := 2339) (by omega) (by omega) pi_48 (by rfl)
  have h2 : Nat.primeCounting 2374 = 351 := pi_step (a := 2339) (b := 2374) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 2374) (b := 2401) (by omega) (by omega) h2 (by rfl)
private theorem pi_50 : Nat.primeCounting (50 ^ 2) = 367 := by
  have h1 : Nat.primeCounting 2436 = 360 := pi_step (a := 2401) (b := 2436) (by omega) (by omega) pi_49 (by rfl)
  have h2 : Nat.primeCounting 2471 = 365 := pi_step (a := 2436) (b := 2471) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 2471) (b := 2500) (by omega) (by omega) h2 (by rfl)
private theorem pi_51 : Nat.primeCounting (51 ^ 2) = 378 := by
  have h1 : Nat.primeCounting 2535 = 370 := pi_step (a := 2500) (b := 2535) (by omega) (by omega) pi_50 (by rfl)
  have h2 : Nat.primeCounting 2570 = 375 := pi_step (a := 2535) (b := 2570) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 2570) (b := 2601) (by omega) (by omega) h2 (by rfl)
private theorem pi_52 : Nat.primeCounting (52 ^ 2) = 393 := by
  have h1 : Nat.primeCounting 2636 = 382 := pi_step (a := 2601) (b := 2636) (by omega) (by omega) pi_51 (by rfl)
  have h2 : Nat.primeCounting 2671 = 387 := pi_step (a := 2636) (b := 2671) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 2671) (b := 2704) (by omega) (by omega) h2 (by rfl)
private theorem pi_53 : Nat.primeCounting (53 ^ 2) = 409 := by
  have h1 : Nat.primeCounting 2739 = 399 := pi_step (a := 2704) (b := 2739) (by omega) (by omega) pi_52 (by rfl)
  have h2 : Nat.primeCounting 2774 = 403 := pi_step (a := 2739) (b := 2774) (by omega) (by omega) h1 (by rfl)
  exact pi_step (a := 2774) (b := 2809) (by omega) (by omega) h2 (by rfl)
private theorem pi_54 : Nat.primeCounting (54 ^ 2) = 421 := by
  have h1 : Nat.primeCounting 2844 = 413 := pi_step (a := 2809) (b := 2844) (by omega) (by omega) pi_53 (by rfl)
  have h2 : Nat.primeCounting 2879 = 417 := pi_step (a := 2844) (b := 2879) (by omega) (by omega) h1 (by rfl)
  have h3 : Nat.primeCounting 2914 = 421 := pi_step (a := 2879) (b := 2914) (by omega) (by omega) h2 (by rfl)
  exact pi_step (a := 2914) (b := 2916) (by omega) (by omega) h3 (by rfl)
private theorem pi_55 : Nat.primeCounting (55 ^ 2) = 434 := by
  have h1 : Nat.primeCounting 2951 = 424 := pi_step (a := 2916) (b := 2951) (by omega) (by omega) pi_54 (by rfl)
  have h2 : Nat.primeCounting 2986 = 429 := pi_step (a := 2951) (b := 2986) (by omega) (by omega) h1 (by rfl)
  have h3 : Nat.primeCounting 3021 = 433 := pi_step (a := 2986) (b := 3021) (by omega) (by omega) h2 (by rfl)
  exact pi_step (a := 3021) (b := 3025) (by omega) (by omega) h3 (by rfl)
private theorem pi_56 : Nat.primeCounting (56 ^ 2) = 445 := by
  have h1 : Nat.primeCounting 3060 = 437 := pi_step (a := 3025) (b := 3060) (by omega) (by omega) pi_55 (by rfl)
  have h2 : Nat.primeCounting 3095 = 442 := pi_step (a := 3060) (b := 3095) (by omega) (by omega) h1 (by rfl)
  have h3 : Nat.primeCounting 3130 = 445 := pi_step (a := 3095) (b := 3130) (by omega) (by omega) h2 (by rfl)
  exact pi_step (a := 3130) (b := 3136) (by omega) (by omega) h3 (by rfl)
private theorem pi_57 : Nat.primeCounting (57 ^ 2) = 457 := by
  have h1 : Nat.primeCounting 3171 = 449 := pi_step (a := 3136) (b := 3171) (by omega) (by omega) pi_56 (by rfl)
  have h2 : Nat.primeCounting 3206 = 453 := pi_step (a := 3171) (b := 3206) (by omega) (by omega) h1 (by rfl)
  have h3 : Nat.primeCounting 3241 = 457 := pi_step (a := 3206) (b := 3241) (by omega) (by omega) h2 (by rfl)
  exact pi_step (a := 3241) (b := 3249) (by omega) (by omega) h3 (by rfl)
private theorem pi_58 : Nat.primeCounting (58 ^ 2) = 474 := by
  have h1 : Nat.primeCounting 3284 = 462 := pi_step (a := 3249) (b := 3284) (by omega) (by omega) pi_57 (by rfl)
  have h2 : Nat.primeCounting 3319 = 467 := pi_step (a := 3284) (b := 3319) (by omega) (by omega) h1 (by rfl)
  have h3 : Nat.primeCounting 3354 = 472 := pi_step (a := 3319) (b := 3354) (by omega) (by omega) h2 (by rfl)
  exact pi_step (a := 3354) (b := 3364) (by omega) (by omega) h3 (by rfl)
private theorem pi_59 : Nat.primeCounting (59 ^ 2) = 487 := by
  have h1 : Nat.primeCounting 3399 = 478 := pi_step (a := 3364) (b := 3399) (by omega) (by omega) pi_58 (by rfl)
  have h2 : Nat.primeCounting 3434 = 481 := pi_step (a := 3399) (b := 3434) (by omega) (by omega) h1 (by rfl)
  have h3 : Nat.primeCounting 3469 = 487 := pi_step (a := 3434) (b := 3469) (by omega) (by omega) h2 (by rfl)
  exact pi_step (a := 3469) (b := 3481) (by omega) (by omega) h3 (by rfl)
private theorem pi_60 : Nat.primeCounting (60 ^ 2) = 503 := by
  have h1 : Nat.primeCounting 3516 = 490 := pi_step (a := 3481) (b := 3516) (by omega) (by omega) pi_59 (by rfl)
  have h2 : Nat.primeCounting 3551 = 497 := pi_step (a := 3516) (b := 3551) (by omega) (by omega) h1 (by rfl)
  have h3 : Nat.primeCounting 3586 = 502 := pi_step (a := 3551) (b := 3586) (by omega) (by omega) h2 (by rfl)
  exact pi_step (a := 3586) (b := 3600) (by omega) (by omega) h3 (by rfl)

private lemma case_of_pi {n k pk pk1 pn : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (h1 : Nat.primeCounting (k ^ 2) = pk)
    (h2 : Nat.primeCounting ((k + 1) ^ 2) = pk1)
    (h3 : Nat.primeCounting (n ^ 2) = pn)
    (hp1 : (pk1 - pk).Prime) (hp2 : (pn - pk).Prime) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧
      (Nat.primeCounting ((k + 1) ^ 2) - Nat.primeCounting (k ^ 2)).Prime ∧
      (Nat.primeCounting (n ^ 2) - Nat.primeCounting (k ^ 2)).Prime :=
  ⟨k, hk0, hkn, by rw [h1, h2]; exact hp1, by rw [h1, h3]; exact hp2⟩

theorem OMA.solution : OMA.R_oeis_a238570_R1.H1 := by
  intro n hle h1
  interval_cases n
  · exact case_of_pi (n := 2) (k := 1) (by omega) (by omega) pi_1 pi_2 pi_2 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 3) (k := 2) (by omega) (by omega) pi_2 pi_3 pi_3 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 4) (k := 3) (by omega) (by omega) pi_3 pi_4 pi_4 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 5) (k := 2) (by omega) (by omega) pi_2 pi_3 pi_5 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 6) (k := 1) (by omega) (by omega) pi_1 pi_2 pi_6 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 7) (k := 2) (by omega) (by omega) pi_2 pi_3 pi_7 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 8) (k := 7) (by omega) (by omega) pi_7 pi_8 pi_8 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 9) (k := 5) (by omega) (by omega) pi_5 pi_6 pi_9 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 10) (k := 2) (by omega) (by omega) pi_2 pi_3 pi_10 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 11) (k := 10) (by omega) (by omega) pi_10 pi_11 pi_11 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 12) (k := 7) (by omega) (by omega) pi_7 pi_8 pi_12 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 13) (k := 2) (by omega) (by omega) pi_2 pi_3 pi_13 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 14) (k := 7) (by omega) (by omega) pi_7 pi_8 pi_14 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 15) (k := 10) (by omega) (by omega) pi_10 pi_11 pi_15 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 16) (k := 10) (by omega) (by omega) pi_10 pi_11 pi_16 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 17) (k := 1) (by omega) (by omega) pi_1 pi_2 pi_17 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 18) (k := 10) (by omega) (by omega) pi_10 pi_11 pi_18 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 19) (k := 10) (by omega) (by omega) pi_10 pi_11 pi_19 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 20) (k := 10) (by omega) (by omega) pi_10 pi_11 pi_20 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 21) (k := 2) (by omega) (by omega) pi_2 pi_3 pi_21 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 22) (k := 5) (by omega) (by omega) pi_5 pi_6 pi_22 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 23) (k := 2) (by omega) (by omega) pi_2 pi_3 pi_23 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 24) (k := 2) (by omega) (by omega) pi_2 pi_3 pi_24 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 25) (k := 10) (by omega) (by omega) pi_10 pi_11 pi_25 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 26) (k := 5) (by omega) (by omega) pi_5 pi_6 pi_26 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 27) (k := 2) (by omega) (by omega) pi_2 pi_3 pi_27 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 28) (k := 1) (by omega) (by omega) pi_1 pi_2 pi_28 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 29) (k := 5) (by omega) (by omega) pi_5 pi_6 pi_29 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 30) (k := 7) (by omega) (by omega) pi_7 pi_8 pi_30 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 31) (k := 10) (by omega) (by omega) pi_10 pi_11 pi_31 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 32) (k := 5) (by omega) (by omega) pi_5 pi_6 pi_32 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 33) (k := 1) (by omega) (by omega) pi_1 pi_2 pi_33 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 34) (k := 1) (by omega) (by omega) pi_1 pi_2 pi_34 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 35) (k := 5) (by omega) (by omega) pi_5 pi_6 pi_35 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 36) (k := 17) (by omega) (by omega) pi_17 pi_18 pi_36 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 37) (k := 9) (by omega) (by omega) pi_9 pi_10 pi_37 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 38) (k := 17) (by omega) (by omega) pi_17 pi_18 pi_38 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 39) (k := 17) (by omega) (by omega) pi_17 pi_18 pi_39 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 40) (k := 1) (by omega) (by omega) pi_1 pi_2 pi_40 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 41) (k := 1) (by omega) (by omega) pi_1 pi_2 pi_41 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 42) (k := 41) (by omega) (by omega) pi_41 pi_42 pi_42 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 43) (k := 1) (by omega) (by omega) pi_1 pi_2 pi_43 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 44) (k := 2) (by omega) (by omega) pi_2 pi_3 pi_44 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 45) (k := 10) (by omega) (by omega) pi_10 pi_11 pi_45 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 46) (k := 2) (by omega) (by omega) pi_2 pi_3 pi_46 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 47) (k := 9) (by omega) (by omega) pi_9 pi_10 pi_47 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 48) (k := 10) (by omega) (by omega) pi_10 pi_11 pi_48 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 49) (k := 3) (by omega) (by omega) pi_3 pi_4 pi_49 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 50) (k := 1) (by omega) (by omega) pi_1 pi_2 pi_50 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 51) (k := 10) (by omega) (by omega) pi_10 pi_11 pi_51 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 52) (k := 3) (by omega) (by omega) pi_3 pi_4 pi_52 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 53) (k := 1) (by omega) (by omega) pi_1 pi_2 pi_53 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 54) (k := 1) (by omega) (by omega) pi_1 pi_2 pi_54 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 55) (k := 7) (by omega) (by omega) pi_7 pi_8 pi_55 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 56) (k := 2) (by omega) (by omega) pi_2 pi_3 pi_56 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 57) (k := 1) (by omega) (by omega) pi_1 pi_2 pi_57 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 58) (k := 10) (by omega) (by omega) pi_10 pi_11 pi_58 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 59) (k := 1) (by omega) (by omega) pi_1 pi_2 pi_59 (by norm_num) (by norm_num)
  · exact case_of_pi (n := 60) (k := 1) (by omega) (by omega) pi_1 pi_2 pi_60 (by norm_num) (by norm_num)
