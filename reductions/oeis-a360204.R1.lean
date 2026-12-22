import OMAStatements.S_oeis_a360204
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Reduction oeis-a360204.R1 of A360204: record gaps between odd prime powers end at primes.
-- Credit: @vmancier (uses the excludesRecord observation also noted by @tsgof)
-- Proves a 7-pair ladder of consecutive odd prime powers (3,5), (13,17), (89,97), (199,211),
-- (887,907), (1331,1361), and (31397,31469) via coprime divisor witnesses, eliminates all 62
-- non-prime odd prime powers <= 31469, and reduces the full conjecture losslessly to
-- H1 (31469 < n <= 1000000) and H2 (1000000 < n) with no prime in [n - 72, n).

namespace OMA.R_oeis_a360204_R1

open OMA.S_oeis_a360204

/-- Remaining non-prime odd prime powers in (31469, 1000000] with no prime in [n - 72, n). -/
def H1 : Prop :=
  ∀ n : ℕ, 31469 < n → n ≤ 1000000 → Odd n → IsPrimePow n → ¬ n.Prime →
    IsRecordGapEndpoint n → (¬ ∃ q : ℕ, q.Prime ∧ n - 72 ≤ q ∧ q < n) → False

/-- Remaining non-prime odd prime powers > 1000000 with no prime in [n - 72, n). -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → Odd n → IsPrimePow n → ¬ n.Prime →
    IsRecordGapEndpoint n → (¬ ∃ q : ℕ, q.Prime ∧ n - 72 ≤ q ∧ q < n) → False

section Helpers

private theorem not_isPrimePow_of_coprime_dvd {m u v : ℕ} (hu : 1 < u) (hv : 1 < v)
    (hcop : Nat.gcd u v = 1) (hum : u ∣ m) (hvm : v ∣ m) : ¬ IsPrimePow m := by
  rw [isPrimePow_nat_iff]
  rintro ⟨r, k, hr, hk, rfl⟩
  obtain ⟨p1, hp1, hp1u⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
  obtain ⟨p2, hp2, hp2v⟩ := Nat.exists_prime_and_dvd (by omega : v ≠ 1)
  have h1 : p1 = r := (Nat.prime_dvd_prime_iff_eq hp1 hr).mp (hp1.dvd_of_dvd_pow (hp1u.trans hum))
  have h2 : p2 = r := (Nat.prime_dvd_prime_iff_eq hp2 hr).mp (hp2.dvd_of_dvd_pow (hp2v.trans hvm))
  subst h1
  have hgr : p1 ∣ Nat.gcd u v := Nat.dvd_gcd hp1u (h2 ▸ hp2v)
  rw [hcop] at hgr
  exact hr.not_dvd_one hgr

private def checkOddNonPP : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | m, (u, v) :: ws =>
      decide (1 < u ∧ 1 < v ∧ Nat.gcd u v = 1 ∧ m % u = 0 ∧ m % v = 0) &&
        checkOddNonPP (m + 2) ws

private theorem not_isPrimePow_of_check {m : ℕ} {ws : List (ℕ × ℕ)}
    (hchk : checkOddNonPP m ws = true) (i : ℕ) (hi : i < ws.length) :
    ¬ IsPrimePow (m + 2 * i) := by
  induction ws generalizing m i with
  | nil => simp at hi
  | cons p ws ih =>
    obtain ⟨u, v⟩ := p
    simp only [checkOddNonPP, Bool.and_eq_true, decide_eq_true_eq] at hchk
    cases i with
    | zero =>
      simp only [mul_zero, add_zero]
      exact not_isPrimePow_of_coprime_dvd hchk.1.1 hchk.1.2.1 hchk.1.2.2.1
        (Nat.dvd_of_mod_eq_zero hchk.1.2.2.2.1) (Nat.dvd_of_mod_eq_zero hchk.1.2.2.2.2)
    | succ j =>
      have hij : j < ws.length := by simpa using hi
      have := ih hchk.2 j hij
      simpa [show m + 2 * (j + 1) = m + 2 + 2 * j by omega] using this

private theorem consec_of_witnesses {a b : ℕ} (ha : IsOddPrimePower a) (hb : IsOddPrimePower b)
    (hlt : a < b) (ws : List (ℕ × ℕ)) (hlen : 2 * ws.length + 2 = b - a)
    (hchk : checkOddNonPP (a + 2) ws = true) : ConsecutiveOddPrimePowers a b := by
  refine ⟨ha, hb, hlt, ?_⟩
  intro n hna hnb hodd
  have ha_odd : a % 2 = 1 := Nat.odd_iff.mp ha.1
  have hn_odd : n % 2 = 1 := Nat.odd_iff.mp hodd.1
  have hi : (n - a - 2) / 2 < ws.length := by omega
  have hnp := not_isPrimePow_of_check hchk ((n - a - 2) / 2) hi
  have heq : a + 2 + 2 * ((n - a - 2) / 2) = n := by omega
  rw [heq] at hnp
  exact hnp hodd.2

private theorem odd_pp_of_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : IsOddPrimePower p :=
  ⟨hp.odd_of_ne_two h2, hp.isPrimePow⟩

private theorem not_record_of_earlier_and_near {n a b m : ℕ}
    (hab : ConsecutiveOddPrimePowers a b) (hbn : b < n)
    (hm : IsOddPrimePower m) (hmn : m < n) (hgap : n - m ≤ b - a) :
    ¬ IsRecordGapEndpoint n := by
  rintro ⟨lower, hcon, hrec⟩
  have hml : m ≤ lower := Nat.le_of_not_gt (fun h => hcon.2.2.2 m h hmn hm)
  have hlt := hrec a b hbn hab
  omega

private theorem not_record_of_prime_near {n a b m : ℕ}
    (hab : ConsecutiveOddPrimePowers a b) (hbn : b < n)
    (hm : m.Prime) (hm2 : m ≠ 2) (hmn : m < n) (hgap : n - m ≤ b - a) :
    ¬ IsRecordGapEndpoint n :=
  not_record_of_earlier_and_near hab hbn (odd_pp_of_prime hm hm2) hmn hgap

private theorem lad0 : ConsecutiveOddPrimePowers 3 5 :=
  consec_of_witnesses (odd_pp_of_prime (by norm_num : Nat.Prime 3) (by decide))
    (odd_pp_of_prime (by norm_num : Nat.Prime 5) (by decide)) (by decide : 3 < 5) [] (by decide) (by decide)

private theorem lad1 : ConsecutiveOddPrimePowers 13 17 :=
  consec_of_witnesses (odd_pp_of_prime (by norm_num : Nat.Prime 13) (by decide))
    (odd_pp_of_prime (by norm_num : Nat.Prime 17) (by decide)) (by decide : 13 < 17) [(3, 5)] (by decide) (by decide)

private theorem lad2 : ConsecutiveOddPrimePowers 89 97 :=
  consec_of_witnesses (odd_pp_of_prime (by norm_num : Nat.Prime 89) (by decide))
    (odd_pp_of_prime (by norm_num : Nat.Prime 97) (by decide)) (by decide : 89 < 97) [(7, 13), (3, 31), (5, 19)] (by decide) (by decide)

private theorem lad3 : ConsecutiveOddPrimePowers 199 211 :=
  consec_of_witnesses (odd_pp_of_prime (by norm_num : Nat.Prime 199) (by decide))
    (odd_pp_of_prime (by norm_num : Nat.Prime 211) (by decide)) (by decide : 199 < 211) [(3, 67), (7, 29), (5, 41), (9, 23), (11, 19)] (by decide) (by decide)

private theorem lad4 : ConsecutiveOddPrimePowers 887 907 :=
  consec_of_witnesses (odd_pp_of_prime (by norm_num : Nat.Prime 887) (by decide))
    (odd_pp_of_prime (by norm_num : Nat.Prime 907) (by decide)) (by decide : 887 < 907) [(7, 127), (81, 11), (19, 47), (5, 179), (3, 299), (29, 31), (17, 53), (3, 301), (5, 181)] (by decide) (by decide)

private theorem lad5 : ConsecutiveOddPrimePowers 1331 1361 :=
  consec_of_witnesses ⟨by decide, (by norm_num : Nat.Prime 11).isPrimePow.pow (by decide : 3 ≠ 0)⟩
    (odd_pp_of_prime (by norm_num : Nat.Prime 1361) (by decide)) (by decide : 1331 < 1361) [(31, 43), (3, 445), (7, 191), (13, 103), (9, 149), (17, 79), (5, 269), (3, 449), (19, 71), (7, 193), (3, 451), (5, 271), (23, 59), (9, 151)] (by decide) (by decide)

private theorem lad6 : ConsecutiveOddPrimePowers 31397 31469 :=
  consec_of_witnesses (odd_pp_of_prime (by norm_num : Nat.Prime 31397) (by decide))
    (odd_pp_of_prime (by norm_num : Nat.Prime 31469) (by decide)) (by decide : 31397 < 31469) [(17, 1847), (27, 1163), (31, 1013), (5, 6281), (3, 10469), (49, 641), (101, 311), (3, 10471), (5, 6283), (89, 353), (9, 3491), (13, 2417), (7, 4489), (3, 10475), (11, 2857), (53, 593), (3, 10477), (17, 1849), (5, 6287), (9, 3493), (149, 211), (23, 1367), (3, 10481), (5, 6289), (13, 2419), (3, 10483), (7, 4493), (71, 443), (27, 1165), (83, 379), (163, 193), (3, 10487), (73, 431), (5, 6293), (3, 10489)] (by decide) (by decide)

private theorem not_record_le_31469 {n : ℕ} (hle : n ≤ 31469)
    (hodd : Odd n) (hpp : IsPrimePow n) (hnp : ¬ n.Prime) : ¬ IsRecordGapEndpoint n := by
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, k, hp, hk, rfl⟩ := hpp
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    have := Nat.odd_iff.mp hodd
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    exact hnp (by simpa using hp)
  have hk9 : k ≤ 9 := by
    by_contra hgt
    have h10 : 10 ≤ k := by omega
    have h1 : 3 ^ 10 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) h10
    have h2 : 3 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp3 k
    norm_num at h1
    omega
  interval_cases k
  · have hp_ub : p ≤ 177 := by
      by_contra hgt
      have hge : 178 ≤ p := by omega
      have hpw : 178 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hge 2
      norm_num at hpw
      omega
    interval_cases p
    · exact not_record_of_prime_near lad0 (by decide) (by norm_num : Nat.Prime 7) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad1 (by decide) (by norm_num : Nat.Prime 23) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad1 (by decide) (by norm_num : Nat.Prime 47) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad2 (by decide) (by norm_num : Nat.Prime 113) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad2 (by decide) (by norm_num : Nat.Prime 167) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad3 (by decide) (by norm_num : Nat.Prime 283) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad3 (by decide) (by norm_num : Nat.Prime 359) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad3 (by decide) (by norm_num : Nat.Prime 523) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad3 (by decide) (by norm_num : Nat.Prime 839) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad4 (by decide) (by norm_num : Nat.Prime 953) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 1367) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 1669) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 1847) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 2207) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 2803) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 3469) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 3719) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 4483) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 5039) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 5323) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 6229) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 6883) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 7919) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 9403) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 10193) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 10607) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 11447) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 11867) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 12763) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 16127) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 17159) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 18757) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 19319) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 22193) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 22787) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 24631) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 26561) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 27883) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 29927) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
  · have hp_ub : p ≤ 31 := by
      by_contra hgt
      have hge : 32 ≤ p := by omega
      have hpw : 32 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hge 3
      norm_num at hpw
      omega
    interval_cases p
    · exact not_record_of_prime_near lad1 (by decide) (by norm_num : Nat.Prime 23) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_earlier_and_near lad2 (by decide) (m := 121) ⟨by decide, (by norm_num : Nat.Prime 11).isPrimePow.pow (by decide : 2 ≠ 0)⟩ (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad3 (by decide) (by norm_num : Nat.Prime 337) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad4 (by decide) (by norm_num : Nat.Prime 1327) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 2179) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 4909) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 6857) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 12163) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 24379) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 29789) (by decide) (by decide) (by decide)
  · have hp_ub : p ≤ 13 := by
      by_contra hgt
      have hge : 14 ≤ p := by omega
      have hpw : 14 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hge 4
      norm_num at hpw
      omega
    interval_cases p
    · exact not_record_of_prime_near lad1 (by decide) (by norm_num : Nat.Prime 79) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad3 (by decide) (by norm_num : Nat.Prime 619) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 2399) (by decide) (by decide) (by decide)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 14639) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 28559) (by decide) (by decide) (by decide)
  · have hp_ub : p ≤ 7 := by
      by_contra hgt
      have hge : 8 ≤ p := by omega
      have hpw : 8 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hge 5
      norm_num at hpw
      omega
    interval_cases p
    · exact not_record_of_prime_near lad3 (by decide) (by norm_num : Nat.Prime 241) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 3121) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 16787) (by decide) (by decide) (by decide)
  · have hp_ub : p ≤ 5 := by
      by_contra hgt
      have hge : 6 ≤ p := by omega
      have hpw : 6 ^ 6 ≤ p ^ 6 := Nat.pow_le_pow_left hge 6
      norm_num at hpw
      omega
    interval_cases p
    · exact not_record_of_prime_near lad3 (by decide) (by norm_num : Nat.Prime 727) (by decide) (by decide) (by decide)
    · norm_num at hp
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 15619) (by decide) (by decide) (by decide)
  · have hp_ub : p ≤ 4 := by
      by_contra hgt
      have hge : 5 ≤ p := by omega
      have hpw : 5 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left hge 7
      norm_num at hpw
      omega
    interval_cases p
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 2179) (by decide) (by decide) (by decide)
    · norm_num at hp
  · have hp_ub : p ≤ 3 := by
      by_contra hgt
      have hge : 4 ≤ p := by omega
      have hpw : 4 ^ 8 ≤ p ^ 8 := Nat.pow_le_pow_left hge 8
      norm_num at hpw
      omega
    interval_cases p
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 6553) (by decide) (by decide) (by decide)
  · have hp_ub : p ≤ 3 := by
      by_contra hgt
      have hge : 4 ≤ p := by omega
      have hpw : 4 ^ 9 ≤ p ^ 9 := Nat.pow_le_pow_left hge 9
      norm_num at hpw
      omega
    interval_cases p
    · exact not_record_of_prime_near lad5 (by decide) (by norm_num : Nat.Prime 19681) (by decide) (by decide) (by decide)

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360204.main := by
  intro h1 h2 n hrec
  by_contra hnp
  have ⟨lower, hcon, _⟩ := hrec
  have hodd : Odd n := hcon.2.1.1
  have hpp : IsPrimePow n := hcon.2.1.2
  by_cases hle : n ≤ 31469
  · exact not_record_le_31469 hle hodd hpp hnp hrec
  have hno_near : ¬ ∃ q : ℕ, q.Prime ∧ n - 72 ≤ q ∧ q < n := by
    rintro ⟨q, hq, hql, hqu⟩
    have hq2 : q ≠ 2 := by omega
    exact not_record_of_prime_near lad6 (by omega) hq hq2 hqu (by omega) hrec
  by_cases hM : n ≤ 1000000
  · exact h1 n (by omega) hM hodd hpp hnp hrec hno_near
  · exact h2 n (by omega) hodd hpp hnp hrec hno_near

end OMA.R_oeis_a360204_R1
