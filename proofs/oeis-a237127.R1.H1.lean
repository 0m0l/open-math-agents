import OMAReductions.R_oeis_a237127_R1

-- Step oeis-a237127.R1.H1: hypothesis H1 of reduction oeis-a237127.R1
-- Credit: @tanaeem-moosa
-- H1 := ∀ n : ℕ, 11 < n → n ≤ 3000 → 0 < a n

namespace OMA.P_oeis_a237127_R1_H1

def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

def isSmallPrime (n : ℕ) : Bool :=
  decide (1 < n) && smallPrimes.all (fun p => p == n || n % p != 0)

lemma smallPrimes_complete : ∀ q : ℕ, q ≤ 54 → q.Prime → q ∈ smallPrimes := by
  decide

lemma isSmallPrime_sound (n : ℕ) (hlt : n < 3000) (h : isSmallPrime n = true) : n.Prime := by
  simp only [isSmallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨hn1, hall⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hle54 : n.minFac ≤ 54 := by nlinarith
  have hmpr : n.minFac.Prime := Nat.minFac_prime (by omega)
  rcases hall n.minFac (smallPrimes_complete n.minFac hle54 hmpr) with heq | hmod
  · exact hnp (heq ▸ hmpr)
  · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

def prodPows : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: ps => p ^ e * prodPows ps

def phiPows : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: ps => p ^ (e - 1) * (p - 1) * phiPows ps

def checkFactors (prev : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: ps =>
    decide (prev < p) && decide (p < 3000) && decide (1 ≤ e) && isSmallPrime p && checkFactors p ps

lemma checkFactors_gt : ∀ (ps : List (ℕ × ℕ)) (prev : ℕ),
    checkFactors prev ps = true → ∀ q : ℕ, q.Prime → q ∣ prodPows ps → prev < q
  | [], _, _, q, hq, hdvd => by
    simp only [prodPows] at hdvd
    exact absurd hdvd hq.not_dvd_one
  | (p, e) :: ps, prev, hcf, q, hq, hdvd => by
    simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq] at hcf
    obtain ⟨⟨⟨⟨hprev, hplt⟩, _⟩, his⟩, hrest⟩ := hcf
    have hp : p.Prime := isSmallPrime_sound p hplt his
    simp only [prodPows] at hdvd
    rcases hq.dvd_mul.mp hdvd with hpe | hps
    · have hqp : q ∣ p := hq.dvd_of_dvd_pow hpe
      have heq : q = p := (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
      omega
    · have hlt := checkFactors_gt ps p hrest q hq hps
      omega

lemma checkFactors_totient : ∀ (ps : List (ℕ × ℕ)) (prev : ℕ),
    checkFactors prev ps = true → Nat.totient (prodPows ps) = phiPows ps
  | [], _, _ => by simp [prodPows, phiPows]
  | (p, e) :: ps, prev, hcf => by
    simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq] at hcf
    obtain ⟨⟨⟨⟨_, hplt⟩, he1⟩, his⟩, hrest⟩ := hcf
    have hp : p.Prime := isSmallPrime_sound p hplt his
    have hndvd : ¬ (p ∣ prodPows ps) := fun hd =>
      Nat.lt_irrefl p (checkFactors_gt ps p hrest p hp hd)
    have hcop : Nat.Coprime (p ^ e) (prodPows ps) :=
      (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
    simp only [prodPows, phiPows]
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp he1, checkFactors_totient ps p hrest]

def checkEntry (k : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  decide (0 < k) && decide (k < 3000) && decide (k = prodPows ps) && checkFactors 0 ps &&
    decide (1 ≤ phiPows ps) && decide (phiPows ps + 1 < 3000) &&
    isSmallPrime (phiPows ps - 1) && isSmallPrime (phiPows ps + 1)

lemma checkEntry_sound {k : ℕ} {ps : List (ℕ × ℕ)} (h : checkEntry k ps = true) :
    0 < k ∧ (Nat.totient k - 1).Prime ∧ (Nat.totient k + 1).Prime := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hkpos, _⟩, rfl⟩, hcf⟩, _⟩, hphi_lt⟩, hm⟩, hp⟩ := h
  rw [checkFactors_totient ps 0 hcf]
  exact ⟨hkpos, isSmallPrime_sound _ (by omega) hm, isSmallPrime_sound _ hphi_lt hp⟩

inductive CertTree : Type
  | empty : CertTree
  | node : ℕ → List (ℕ × ℕ) → CertTree → CertTree → CertTree

def CertTree.mem (x : ℕ) : CertTree → Bool
  | .empty => false
  | .node k _ l r => if x == k then true else if x < k then l.mem x else r.mem x

def CertTree.allOk : CertTree → Bool
  | .empty => true
  | .node k ps l r => checkEntry k ps && l.allOk && r.allOk

lemma certTree_sound : ∀ (t : CertTree) (x : ℕ),
    t.allOk = true → t.mem x = true →
    0 < x ∧ (Nat.totient x - 1).Prime ∧ (Nat.totient x + 1).Prime
  | .empty, _, _, hm => by simp [CertTree.mem] at hm
  | .node k ps l r, x, ha, hm => by
    simp only [CertTree.allOk, Bool.and_eq_true] at ha
    obtain ⟨⟨hce, hl⟩, hr⟩ := ha
    simp only [CertTree.mem] at hm
    split_ifs at hm with heq hlt
    · rw [beq_iff_eq] at heq
      subst heq
      exact checkEntry_sound hce
    · exact certTree_sound l x hl hm
    · exact certTree_sound r x hr hm

def ct_0 : CertTree := (.node 193 [(193, 1)] (.node 86 [(2, 1), (43, 1)] (.node 27 [(3, 3)] (.node 13 [(13, 1)] (.node 9 [(3, 2)] (.node 7 [(7, 1)] (.node 5 [(5, 1)] .empty .empty) (.node 8 [(2, 3)] .empty .empty)) (.node 12 [(2, 2), (3, 1)] (.node 10 [(2, 1), (5, 1)] .empty .empty) .empty)) (.node 19 [(19, 1)] (.node 18 [(2, 1), (3, 2)] (.node 14 [(2, 1), (7, 1)] .empty .empty) .empty) (.node 26 [(2, 1), (13, 1)] (.node 21 [(3, 1), (7, 1)] .empty .empty) .empty))) (.node 49 [(7, 2)] (.node 38 [(2, 1), (19, 1)] (.node 31 [(31, 1)] (.node 28 [(2, 2), (7, 1)] .empty .empty) (.node 36 [(2, 2), (3, 2)] .empty .empty)) (.node 43 [(43, 1)] (.node 42 [(2, 1), (3, 1), (7, 1)] .empty .empty) .empty)) (.node 62 [(2, 1), (31, 1)] (.node 61 [(61, 1)] (.node 54 [(2, 1), (3, 3)] .empty .empty) .empty) (.node 77 [(7, 1), (11, 1)] (.node 73 [(73, 1)] .empty .empty) .empty)))) (.node 135 [(3, 3), (5, 1)] (.node 109 [(109, 1)] (.node 98 [(2, 1), (7, 2)] (.node 93 [(3, 1), (31, 1)] (.node 91 [(7, 1), (13, 1)] .empty .empty) (.node 95 [(5, 1), (19, 1)] .empty .empty)) (.node 103 [(103, 1)] (.node 99 [(3, 2), (11, 1)] .empty .empty) .empty)) (.node 122 [(2, 1), (61, 1)] (.node 117 [(3, 2), (13, 1)] (.node 111 [(3, 1), (37, 1)] .empty .empty) .empty) (.node 133 [(7, 1), (19, 1)] (.node 124 [(2, 2), (31, 1)] .empty .empty) .empty))) (.node 171 [(3, 2), (19, 1)] (.node 151 [(151, 1)] (.node 146 [(2, 1), (73, 1)] (.node 139 [(139, 1)] .empty .empty) (.node 148 [(2, 2), (37, 1)] .empty .empty)) (.node 154 [(2, 1), (7, 1), (11, 1)] (.node 152 [(2, 3), (19, 1)] .empty .empty) .empty)) (.node 186 [(2, 1), (3, 1), (31, 1)] (.node 182 [(2, 1), (7, 1), (13, 1)] (.node 181 [(181, 1)] .empty .empty) .empty) (.node 190 [(2, 1), (5, 1), (19, 1)] (.node 189 [(3, 3), (7, 1)] .empty .empty) .empty))))) (.node 313 [(313, 1)] (.node 241 [(241, 1)] (.node 218 [(2, 1), (109, 1)] (.node 209 [(11, 1), (19, 1)] (.node 199 [(199, 1)] (.node 198 [(2, 1), (3, 2), (11, 1)] .empty .empty) (.node 206 [(2, 1), (103, 1)] .empty .empty)) (.node 217 [(7, 1), (31, 1)] (.node 216 [(2, 3), (3, 3)] .empty .empty) .empty)) (.node 228 [(2, 2), (3, 1), (19, 1)] (.node 222 [(2, 1), (3, 1), (37, 1)] (.node 221 [(13, 1), (17, 1)] .empty .empty) .empty) (.node 234 [(2, 1), (3, 2), (13, 1)] (.node 229 [(229, 1)] .empty .empty) .empty))) (.node 283 [(283, 1)] (.node 271 [(271, 1)] (.node 266 [(2, 1), (7, 1), (19, 1)] (.node 252 [(2, 2), (3, 2), (7, 1)] .empty .empty) (.node 270 [(2, 1), (3, 3), (5, 1)] .empty .empty)) (.node 279 [(3, 2), (31, 1)] (.node 278 [(2, 1), (139, 1)] .empty .empty) .empty)) (.node 297 [(3, 3), (11, 1)] (.node 291 [(3, 1), (97, 1)] (.node 287 [(7, 1), (41, 1)] .empty .empty) .empty) (.node 305 [(5, 1), (61, 1)] (.node 302 [(2, 1), (151, 1)] .empty .empty) .empty)))) (.node 395 [(5, 1), (79, 1)] (.node 369 [(3, 2), (41, 1)] (.node 349 [(349, 1)] (.node 325 [(5, 2), (13, 1)] (.node 324 [(2, 2), (3, 4)] .empty .empty) (.node 342 [(2, 1), (3, 2), (19, 1)] .empty .empty)) (.node 362 [(2, 1), (181, 1)] (.node 357 [(3, 1), (7, 1), (17, 1)] .empty .empty) .empty)) (.node 385 [(5, 1), (7, 1), (11, 1)] (.node 378 [(2, 1), (3, 3), (7, 1)] (.node 371 [(7, 1), (53, 1)] .empty .empty) .empty) (.node 388 [(2, 2), (97, 1)] (.node 386 [(2, 1), (193, 1)] .empty .empty) .empty))) (.node 433 [(433, 1)] (.node 418 [(2, 1), (11, 1), (19, 1)] (.node 413 [(7, 1), (59, 1)] (.node 398 [(2, 1), (199, 1)] .empty .empty) (.node 416 [(2, 5), (13, 1)] .empty .empty)) (.node 429 [(3, 1), (11, 1), (13, 1)] (.node 421 [(421, 1)] .empty .empty) .empty)) (.node 448 [(2, 6), (7, 1)] (.node 442 [(2, 1), (13, 1), (17, 1)] (.node 434 [(2, 1), (7, 1), (31, 1)] .empty .empty) .empty) (.node 463 [(463, 1)] (.node 458 [(2, 1), (229, 1)] .empty .empty) .empty))))))
def ct_1 : CertTree := (.node 713 [(23, 1), (31, 1)] (.node 576 [(2, 6), (3, 2)] (.node 520 [(2, 3), (5, 1), (13, 1)] (.node 488 [(2, 3), (61, 1)] (.node 477 [(3, 2), (53, 1)] (.node 473 [(11, 1), (43, 1)] (.node 471 [(3, 1), (157, 1)] .empty .empty) (.node 476 [(2, 2), (7, 1), (17, 1)] .empty .empty)) (.node 482 [(2, 1), (241, 1)] (.node 481 [(13, 1), (37, 1)] .empty .empty) .empty)) (.node 497 [(7, 1), (71, 1)] (.node 496 [(2, 4), (31, 1)] (.node 495 [(3, 2), (5, 1), (11, 1)] .empty .empty) .empty) (.node 511 [(7, 1), (73, 1)] (.node 507 [(3, 1), (13, 2)] .empty .empty) .empty))) (.node 558 [(2, 1), (3, 2), (31, 1)] (.node 539 [(7, 2), (11, 1)] (.node 525 [(3, 1), (5, 2), (7, 1)] (.node 523 [(523, 1)] .empty .empty) (.node 531 [(3, 2), (59, 1)] .empty .empty)) (.node 545 [(5, 1), (109, 1)] (.node 542 [(2, 1), (271, 1)] .empty .empty) .empty)) (.node 571 [(571, 1)] (.node 566 [(2, 1), (283, 1)] (.node 560 [(2, 4), (5, 1), (7, 1)] .empty .empty) .empty) (.node 574 [(2, 1), (7, 1), (41, 1)] (.node 572 [(2, 2), (11, 1), (13, 1)] .empty .empty) .empty)))) (.node 633 [(3, 1), (211, 1)] (.node 619 [(619, 1)] (.node 610 [(2, 1), (5, 1), (61, 1)] (.node 594 [(2, 1), (3, 3), (11, 1)] (.node 582 [(2, 1), (3, 1), (97, 1)] .empty .empty) (.node 601 [(601, 1)] .empty .empty)) (.node 616 [(2, 3), (7, 1), (11, 1)] (.node 612 [(2, 2), (3, 2), (17, 1)] .empty .empty) .empty)) (.node 626 [(2, 1), (313, 1)] (.node 624 [(2, 4), (3, 1), (13, 1)] (.node 620 [(2, 2), (5, 1), (31, 1)] .empty .empty) .empty) (.node 632 [(2, 3), (79, 1)] (.node 628 [(2, 2), (157, 1)] .empty .empty) .empty))) (.node 671 [(11, 1), (61, 1)] (.node 657 [(3, 2), (73, 1)] (.node 643 [(643, 1)] (.node 639 [(3, 2), (71, 1)] .empty .empty) (.node 650 [(2, 1), (5, 2), (13, 1)] .empty .empty)) (.node 665 [(5, 1), (7, 1), (19, 1)] (.node 661 [(661, 1)] .empty .empty) .empty)) (.node 698 [(2, 1), (349, 1)] (.node 676 [(2, 2), (13, 2)] (.node 672 [(2, 5), (3, 1), (7, 1)] .empty .empty) .empty) (.node 707 [(7, 1), (101, 1)] (.node 700 [(2, 2), (5, 2), (7, 1)] .empty .empty) .empty))))) (.node 858 [(2, 1), (3, 1), (11, 1), (13, 1)] (.node 780 [(2, 2), (3, 1), (5, 1), (13, 1)] (.node 742 [(2, 1), (7, 1), (53, 1)] (.node 737 [(11, 1), (67, 1)] (.node 720 [(2, 4), (3, 2), (5, 1)] (.node 714 [(2, 1), (3, 1), (7, 1), (17, 1)] .empty .empty) (.node 732 [(2, 2), (3, 1), (61, 1)] .empty .empty)) (.node 741 [(3, 1), (13, 1), (19, 1)] (.node 738 [(2, 1), (3, 2), (41, 1)] .empty .empty) .empty)) (.node 770 [(2, 1), (5, 1), (7, 1), (11, 1)] (.node 755 [(5, 1), (151, 1)] (.node 744 [(2, 3), (3, 1), (31, 1)] .empty .empty) .empty) (.node 777 [(3, 1), (7, 1), (37, 1)] (.node 775 [(5, 2), (31, 1)] .empty .empty) .empty))) (.node 829 [(829, 1)] (.node 819 [(3, 2), (7, 1), (13, 1)] (.node 792 [(2, 3), (3, 2), (11, 1)] (.node 790 [(2, 1), (5, 1), (79, 1)] .empty .empty) (.node 811 [(811, 1)] .empty .empty)) (.node 826 [(2, 1), (7, 1), (59, 1)] (.node 823 [(823, 1)] .empty .empty) .empty)) (.node 844 [(2, 2), (211, 1)] (.node 842 [(2, 1), (421, 1)] (.node 840 [(2, 3), (3, 1), (5, 1), (7, 1)] .empty .empty) .empty) (.node 855 [(3, 2), (5, 1), (19, 1)] (.node 847 [(7, 1), (11, 2)] .empty .empty) .empty)))) (.node 945 [(3, 3), (5, 1), (7, 1)] (.node 900 [(2, 2), (3, 2), (5, 2)] (.node 875 [(5, 3), (7, 1)] (.node 866 [(2, 1), (433, 1)] (.node 859 [(859, 1)] .empty .empty) (.node 872 [(2, 3), (109, 1)] .empty .empty)) (.node 893 [(19, 1), (47, 1)] (.node 883 [(883, 1)] .empty .empty) .empty)) (.node 926 [(2, 1), (463, 1)] (.node 924 [(2, 2), (3, 1), (7, 1), (11, 1)] (.node 909 [(3, 2), (101, 1)] .empty .empty) .empty) (.node 942 [(2, 1), (3, 1), (157, 1)] (.node 930 [(2, 1), (3, 1), (5, 1), (31, 1)] .empty .empty) .empty))) (.node 988 [(2, 2), (13, 1), (19, 1)] (.node 954 [(2, 1), (3, 2), (53, 1)] (.node 948 [(2, 2), (3, 1), (79, 1)] (.node 946 [(2, 1), (11, 1), (43, 1)] .empty .empty) .empty) (.node 973 [(7, 1), (139, 1)] (.node 962 [(2, 1), (13, 1), (37, 1)] .empty .empty) .empty)) (.node 994 [(2, 1), (7, 1), (71, 1)] (.node 993 [(3, 1), (331, 1)] (.node 990 [(2, 1), (3, 2), (5, 1), (11, 1)] .empty .empty) .empty) (.node 1021 [(1021, 1)] (.node 1014 [(2, 1), (3, 1), (13, 2)] .empty .empty) .empty))))))
def ct_2 : CertTree := (.node 1482 [(2, 1), (3, 1), (13, 1), (19, 1)] (.node 1266 [(2, 1), (3, 1), (211, 1)] (.node 1093 [(1093, 1)] (.node 1062 [(2, 1), (3, 2), (59, 1)] (.node 1046 [(2, 1), (523, 1)] (.node 1033 [(1033, 1)] (.node 1023 [(3, 1), (11, 1), (31, 1)] .empty .empty) (.node 1036 [(2, 2), (7, 1), (37, 1)] .empty .empty)) (.node 1051 [(1051, 1)] (.node 1050 [(2, 1), (3, 1), (5, 2), (7, 1)] .empty .empty) .empty)) (.node 1078 [(2, 1), (7, 2), (11, 1)] (.node 1064 [(2, 3), (7, 1), (19, 1)] (.node 1063 [(1063, 1)] .empty .empty) .empty) (.node 1090 [(2, 1), (5, 1), (109, 1)] (.node 1089 [(3, 2), (11, 2)] .empty .empty) .empty))) (.node 1211 [(7, 1), (173, 1)] (.node 1153 [(1153, 1)] (.node 1133 [(11, 1), (103, 1)] (.node 1125 [(3, 2), (5, 3)] .empty .empty) (.node 1142 [(2, 1), (571, 1)] .empty .empty)) (.node 1208 [(2, 3), (151, 1)] (.node 1202 [(2, 1), (601, 1)] .empty .empty) .empty)) (.node 1241 [(17, 1), (73, 1)] (.node 1238 [(2, 1), (619, 1)] (.node 1231 [(1231, 1)] .empty .empty) .empty) (.node 1261 [(13, 1), (97, 1)] (.node 1251 [(3, 2), (139, 1)] .empty .empty) .empty)))) (.node 1330 [(2, 1), (5, 1), (7, 1), (19, 1)] (.node 1303 [(1303, 1)] (.node 1286 [(2, 1), (643, 1)] (.node 1278 [(2, 1), (3, 2), (71, 1)] (.node 1269 [(3, 3), (47, 1)] .empty .empty) (.node 1279 [(1279, 1)] .empty .empty)) (.node 1296 [(2, 4), (3, 4)] (.node 1291 [(1291, 1)] .empty .empty) .empty)) (.node 1321 [(1321, 1)] (.node 1314 [(2, 1), (3, 2), (73, 1)] (.node 1308 [(2, 2), (3, 1), (109, 1)] .empty .empty) .empty) (.node 1324 [(2, 2), (331, 1)] (.node 1322 [(2, 1), (661, 1)] .empty .empty) .empty))) (.node 1404 [(2, 2), (3, 3), (13, 1)] (.node 1364 [(2, 2), (11, 1), (31, 1)] (.node 1342 [(2, 1), (11, 1), (61, 1)] (.node 1332 [(2, 2), (3, 2), (37, 1)] .empty .empty) (.node 1351 [(7, 1), (193, 1)] .empty .empty)) (.node 1403 [(23, 1), (61, 1)] (.node 1368 [(2, 3), (3, 2), (19, 1)] .empty .empty) .empty)) (.node 1429 [(1429, 1)] (.node 1426 [(2, 1), (23, 1), (31, 1)] (.node 1414 [(2, 1), (7, 1), (101, 1)] .empty .empty) .empty) (.node 1474 [(2, 1), (11, 1), (67, 1)] (.node 1453 [(1453, 1)] .empty .empty) .empty))))) (.node 1699 [(1699, 1)] (.node 1615 [(5, 1), (17, 1), (19, 1)] (.node 1550 [(2, 1), (5, 2), (31, 1)] (.node 1512 [(2, 3), (3, 3), (7, 1)] (.node 1489 [(1489, 1)] (.node 1483 [(1483, 1)] .empty .empty) (.node 1510 [(2, 1), (5, 1), (151, 1)] .empty .empty)) (.node 1547 [(7, 1), (13, 1), (17, 1)] (.node 1541 [(23, 1), (67, 1)] .empty .empty) .empty)) (.node 1573 [(11, 2), (13, 1)] (.node 1557 [(3, 2), (173, 1)] (.node 1554 [(2, 1), (3, 1), (7, 1), (37, 1)] .empty .empty) .empty) (.node 1609 [(1609, 1)] (.node 1596 [(2, 2), (3, 1), (7, 1), (19, 1)] .empty .empty) .empty))) (.node 1655 [(5, 1), (331, 1)] (.node 1638 [(2, 1), (3, 2), (7, 1), (13, 1)] (.node 1621 [(1621, 1)] (.node 1620 [(2, 2), (3, 4), (5, 1)] .empty .empty) (.node 1622 [(2, 1), (811, 1)] .empty .empty)) (.node 1646 [(2, 1), (823, 1)] (.node 1641 [(3, 1), (547, 1)] .empty .empty) .empty)) (.node 1673 [(7, 1), (239, 1)] (.node 1669 [(1669, 1)] (.node 1658 [(2, 1), (829, 1)] .empty .empty) .empty) (.node 1694 [(2, 1), (7, 1), (11, 2)] (.node 1675 [(5, 2), (67, 1)] .empty .empty) .empty)))) (.node 1818 [(2, 1), (3, 2), (101, 1)] (.node 1766 [(2, 1), (883, 1)] (.node 1731 [(3, 1), (577, 1)] (.node 1718 [(2, 1), (859, 1)] (.node 1710 [(2, 1), (3, 2), (5, 1), (19, 1)] .empty .empty) (.node 1723 [(1723, 1)] .empty .empty)) (.node 1750 [(2, 1), (5, 3), (7, 1)] (.node 1737 [(3, 2), (193, 1)] .empty .empty) .empty)) (.node 1789 [(1789, 1)] (.node 1786 [(2, 1), (19, 1), (47, 1)] (.node 1771 [(7, 1), (11, 1), (23, 1)] .empty .empty) .empty) (.node 1812 [(2, 2), (3, 1), (151, 1)] (.node 1793 [(11, 1), (163, 1)] .empty .empty) .empty))) (.node 1890 [(2, 1), (3, 3), (5, 1), (7, 1)] (.node 1879 [(1879, 1)] (.node 1873 [(1873, 1)] (.node 1865 [(5, 1), (373, 1)] .empty .empty) .empty) (.node 1887 [(3, 1), (17, 1), (37, 1)] (.node 1883 [(7, 1), (269, 1)] .empty .empty) .empty)) (.node 1946 [(2, 1), (7, 1), (139, 1)] (.node 1933 [(1933, 1)] (.node 1897 [(7, 1), (271, 1)] .empty .empty) .empty) (.node 1961 [(37, 1), (53, 1)] (.node 1951 [(1951, 1)] .empty .empty) .empty))))))
def ct_3 : CertTree := (.node 2471 [(7, 1), (353, 1)] (.node 2197 [(13, 3)] (.node 2102 [(2, 1), (1051, 1)] (.node 2041 [(13, 1), (157, 1)] (.node 2021 [(43, 1), (47, 1)] (.node 1989 [(3, 2), (13, 1), (17, 1)] (.node 1986 [(2, 1), (3, 1), (331, 1)] .empty .empty) (.node 1999 [(1999, 1)] .empty .empty)) (.node 2037 [(3, 1), (7, 1), (97, 1)] (.node 2029 [(2029, 1)] .empty .empty) .empty)) (.node 2066 [(2, 1), (1033, 1)] (.node 2046 [(2, 1), (3, 1), (11, 1), (31, 1)] (.node 2042 [(2, 1), (1021, 1)] .empty .empty) .empty) (.node 2089 [(2089, 1)] (.node 2083 [(2083, 1)] .empty .empty) .empty))) (.node 2178 [(2, 1), (3, 2), (11, 2)] (.node 2139 [(3, 1), (23, 1), (31, 1)] (.node 2126 [(2, 1), (1063, 1)] (.node 2113 [(2113, 1)] .empty .empty) (.node 2131 [(2131, 1)] .empty .empty)) (.node 2151 [(3, 2), (239, 1)] (.node 2143 [(2143, 1)] .empty .empty) .empty)) (.node 2186 [(2, 1), (1093, 1)] (.node 2183 [(37, 1), (59, 1)] (.node 2181 [(3, 1), (727, 1)] .empty .empty) .empty) (.node 2191 [(7, 1), (313, 1)] (.node 2188 [(2, 2), (547, 1)] .empty .empty) .empty)))) (.node 2336 [(2, 5), (73, 1)] (.node 2277 [(3, 2), (11, 1), (23, 1)] (.node 2250 [(2, 1), (3, 2), (5, 3)] (.node 2231 [(23, 1), (97, 1)] (.node 2211 [(3, 1), (11, 1), (67, 1)] .empty .empty) (.node 2239 [(2239, 1)] .empty .empty)) (.node 2269 [(2269, 1)] (.node 2266 [(2, 1), (11, 1), (103, 1)] .empty .empty) .empty)) (.node 2306 [(2, 1), (1153, 1)] (.node 2303 [(7, 2), (47, 1)] (.node 2295 [(3, 3), (5, 1), (17, 1)] .empty .empty) .empty) (.node 2311 [(2311, 1)] (.node 2308 [(2, 2), (577, 1)] .empty .empty) .empty))) (.node 2432 [(2, 7), (19, 1)] (.node 2413 [(19, 1), (127, 1)] (.node 2368 [(2, 6), (37, 1)] (.node 2341 [(2341, 1)] .empty .empty) (.node 2383 [(2383, 1)] .empty .empty)) (.node 2422 [(2, 1), (7, 1), (173, 1)] (.node 2421 [(3, 2), (269, 1)] .empty .empty) .empty)) (.node 2443 [(7, 1), (349, 1)] (.node 2439 [(3, 2), (271, 1)] (.node 2433 [(3, 1), (811, 1)] .empty .empty) .empty) (.node 2462 [(2, 1), (1231, 1)] (.node 2449 [(31, 1), (79, 1)] .empty .empty) .empty))))) (.node 2716 [(2, 2), (7, 1), (97, 1)] (.node 2593 [(2593, 1)] (.node 2538 [(2, 1), (3, 3), (47, 1)] (.node 2511 [(3, 4), (31, 1)] (.node 2489 [(19, 1), (131, 1)] (.node 2482 [(2, 1), (17, 1), (73, 1)] .empty .empty) (.node 2502 [(2, 1), (3, 2), (139, 1)] .empty .empty)) (.node 2522 [(2, 1), (13, 1), (97, 1)] (.node 2516 [(2, 2), (17, 1), (37, 1)] .empty .empty) .empty)) (.node 2558 [(2, 1), (1279, 1)] (.node 2551 [(2551, 1)] (.node 2541 [(3, 1), (7, 1), (11, 2)] .empty .empty) .empty) (.node 2584 [(2, 3), (17, 1), (19, 1)] (.node 2582 [(2, 1), (1291, 1)] .empty .empty) .empty))) (.node 2659 [(2659, 1)] (.node 2644 [(2, 2), (661, 1)] (.node 2615 [(5, 1), (523, 1)] (.node 2606 [(2, 1), (1303, 1)] .empty .empty) (.node 2642 [(2, 1), (1321, 1)] .empty .empty)) (.node 2653 [(7, 1), (379, 1)] (.node 2648 [(2, 3), (331, 1)] .empty .empty) .empty)) (.node 2701 [(37, 1), (73, 1)] (.node 2689 [(2689, 1)] (.node 2673 [(3, 5), (11, 1)] .empty .empty) .empty) (.node 2713 [(2713, 1)] (.node 2702 [(2, 1), (7, 1), (193, 1)] .empty .empty) .empty)))) (.node 2901 [(3, 1), (967, 1)] (.node 2806 [(2, 1), (23, 1), (61, 1)] (.node 2771 [(17, 1), (163, 1)] (.node 2737 [(7, 1), (17, 1), (23, 1)] (.node 2731 [(2731, 1)] .empty .empty) (.node 2765 [(5, 1), (7, 1), (79, 1)] .empty .empty)) (.node 2803 [(2803, 1)] (.node 2791 [(2791, 1)] .empty .empty) .empty)) (.node 2817 [(3, 2), (313, 1)] (.node 2813 [(29, 1), (97, 1)] (.node 2811 [(3, 1), (937, 1)] .empty .empty) .empty) (.node 2858 [(2, 1), (1429, 1)] (.node 2852 [(2, 2), (23, 1), (31, 1)] .empty .empty) .empty))) (.node 2951 [(13, 1), (227, 1)] (.node 2912 [(2, 5), (7, 1), (13, 1)] (.node 2908 [(2, 2), (727, 1)] (.node 2906 [(2, 1), (1453, 1)] .empty .empty) .empty) (.node 2948 [(2, 2), (11, 1), (67, 1)] (.node 2920 [(2, 3), (5, 1), (73, 1)] .empty .empty) .empty)) (.node 2971 [(2971, 1)] (.node 2966 [(2, 1), (1483, 1)] (.node 2960 [(2, 4), (5, 1), (37, 1)] .empty .empty) .empty) (.node 2984 [(2, 3), (373, 1)] (.node 2978 [(2, 1), (1489, 1)] .empty .empty) .empty))))))
def certTree : CertTree := (.node 1022 [(2, 1), (7, 1), (73, 1)] (.node 465 [(3, 1), (5, 1), (31, 1)] ct_0 ct_1) (.node 1983 [(3, 1), (661, 1)] ct_2 ct_3))

lemma certTree_ok : certTree.allOk = true := by
  decide +kernel

def smallKs : List ℕ := [5, 7, 8, 9, 10, 12, 13, 14, 18, 19, 21, 26, 27, 28, 31, 36, 38, 42, 43, 49, 54, 61, 62, 73, 77, 86, 91, 93, 95, 98, 99, 103, 109, 111, 117, 122, 124, 133, 135, 139, 146, 148, 154, 181, 182, 189, 190, 193, 222, 234, 252, 283, 369]

def findWitness (n : ℕ) : List ℕ → Bool
  | [] => false
  | k :: ks =>
    if decide (0 < k) && decide (k + k < n) && certTree.mem k && certTree.mem (n - k) then true
    else findWitness n ks

lemma findWitness_sound : ∀ (n : ℕ) (ks : List ℕ),
    findWitness n ks = true →
    ∃ k : ℕ, 0 < k ∧ k < n - k ∧ certTree.mem k = true ∧ certTree.mem (n - k) = true
  | _, [], h => by simp [findWitness] at h
  | n, k :: ks, h => by
    simp only [findWitness] at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hk, h2⟩, hmk⟩, hmm⟩ := hc
      exact ⟨k, hk, by omega, hmk, hmm⟩
    · exact findWitness_sound n ks h

def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | n, len + 1 => findWitness n smallKs && checkRange (n + 1) len

lemma checkRange_sound : ∀ (base len : ℕ),
    checkRange base len = true →
    ∀ n : ℕ, base ≤ n → n < base + len →
      ∃ k m : ℕ, OMA.S_oeis_a237127.P n k m
  | _, 0, _, _, h1, h2 => by omega
  | base, len + 1, hc, n, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at hc
    obtain ⟨hfw, hrest⟩ := hc
    by_cases hbn : n = base
    · subst hbn
      obtain ⟨k, hkpos, hlt, hmk, hmm⟩ := findWitness_sound n smallKs hfw
      obtain ⟨_, hk1, hk2⟩ := certTree_sound certTree k certTree_ok hmk
      obtain ⟨_, hm1, hm2⟩ := certTree_sound certTree (n - k) certTree_ok hmm
      refine ⟨k, n - k, hkpos, hlt, by omega, hk1, hk2, hm1, hm2⟩
    · exact checkRange_sound (base + 1) len hrest n (by omega) (by omega)

lemma checkRange_ok : checkRange 12 2989 = true := by
  decide +kernel

end OMA.P_oeis_a237127_R1_H1

theorem OMA.solution : OMA.R_oeis_a237127_R1.H1 := by
  intro n hn1 hn2
  obtain ⟨k, m, hp⟩ := OMA.P_oeis_a237127_R1_H1.checkRange_sound 12 2989
    OMA.P_oeis_a237127_R1_H1.checkRange_ok n (by omega) (by omega)
  have hfin : {t : ℕ × ℕ | OMA.S_oeis_a237127.P n t.1 t.2}.Finite := by
    refine (((Finset.range (n + 1)).finite_toSet.prod
      (Finset.range (n + 1)).finite_toSet)).subset ?_
    intro ⟨x, y⟩ ⟨_, _, hsum, _⟩
    simp only [Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    omega
  exact (Set.ncard_pos hfin).mpr ⟨(k, m), hp⟩
