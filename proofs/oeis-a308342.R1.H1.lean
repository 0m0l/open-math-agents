-- Credit: @Qwer2077

import OMAReductions.R_oeis_a308342_R1

/-!
# Proof of oeis-a308342.R1.H1

Shows that every even integer `2 * n` with `2 ≤ n ≤ 10000` can be written as
`Nat.totient (x ^ 2) + Nat.totient (y ^ 2) + Nat.totient (z ^ 2)` with `0 < x ≤ y ≤ z`,
using the identity `Nat.totient (x ^ 2) = x * Nat.totient x` for `0 < x` and three
20,001-bit `Nat` sumset bitmasks over 192 generators `1 ≤ x ≤ 270`.
-/

namespace OMAProofA308342

open OMA.S_oeis_a308342

private theorem totient_sq (x : ℕ) : Nat.totient (x ^ 2) = x * Nat.totient x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h := Nat.totient_gcd_mul_totient_mul x x
    rw [Nat.gcd_self] at h
    have hpos : 0 < x.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hx)
    rw [sq]
    exact Nat.eq_of_mul_eq_mul_left hpos (by rw [h]; ring)

private def primes17 : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private def stripDiv (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, x, acc => x * acc -- unused when x < 2^fuel
  | fuel + 1, x, acc =>
    if x % d == 0 then stripDiv d fuel (x / d) (acc * d) else acc

private def stripRem (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x =>
    if x % d == 0 then stripRem d fuel (x / d) else x

private theorem strip_spec {d : ℕ} (hd : d.Prime) :
    ∀ fuel x acc : ℕ, x < 2 ^ fuel → 0 < x →
      ∃ k : ℕ, x = d ^ k * stripRem d fuel x ∧ ¬ d ∣ stripRem d fuel x ∧
        0 < stripRem d fuel x ∧ stripDiv d fuel x acc = acc * d ^ k
  | 0, x, _, hlt, hpos => by omega
  | fuel + 1, x, acc, hlt, hpos => by
    simp only [stripRem, stripDiv]
    split_ifs with hdiv
    · have hdx : d ∣ x := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
      have hx2 : x / d < 2 ^ fuel := by
        have hm := Nat.mul_div_cancel' hdx
        have h2 := Nat.mul_le_mul_right (x / d) hd.two_le
        rw [pow_succ'] at hlt; omega
      have hxpos : 0 < x / d := Nat.div_pos (Nat.le_of_dvd hpos hdx) hd.pos
      obtain ⟨k, hxk, hnd, hrpos, hacc⟩ := strip_spec hd fuel (x / d) (acc * d) hx2 hxpos
      refine ⟨k + 1, ?_, hnd, hrpos, ?_⟩
      · have hm : d * (x / d) = x := Nat.mul_div_cancel' hdx
        calc x = d * (x / d) := hm.symm
          _ = d * (d ^ k * _) := by rw [hxk]
          _ = d ^ (k + 1) * _ := by rw [pow_succ']; ring
      · rw [hacc, pow_succ']; ring
    · have hnd : ¬ d ∣ x := fun h => hdiv (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
      exact ⟨0, by simp, hnd, hpos, by simp⟩

private def phiLoop : List ℕ → ℕ → ℕ → ℕ
  | [], x, acc => if x == 1 then acc else acc * (x - 1)
  | d :: ds, x, acc =>
    if x % d == 0 then
      let r := stripRem d 10 x
      let pk := stripDiv d 10 x 1
      phiLoop ds r (acc * (pk / d * (d - 1)))
    else phiLoop ds x acc

private theorem phiLoop_sound :
    ∀ (ds : List ℕ) (x acc : ℕ), 0 < x → x ≤ 270 →
      (∀ d ∈ ds, d.Prime) →
      (∀ p : ℕ, p.Prime → p * p ≤ x → p ∣ x → p ∈ ds) →
      phiLoop ds x acc = acc * Nat.totient x
  | [], x, acc, hxpos, _, _, hcov => by
    simp only [phiLoop]
    split_ifs with hx1
    · have : x = 1 := beq_iff_eq.mp hx1; subst this; simp
    · have hne : x ≠ 1 := beq_iff_eq.not.mp hx1
      have hxp : x.Prime := by
        by_contra hnp
        have := hcov x.minFac (Nat.minFac_prime hne)
          (by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp) (Nat.minFac_dvd x)
        cases this
      rw [Nat.totient_prime hxp]
  | d :: ds, x, acc, hxpos, hx270, hdsp, hcov => by
    have hdp : d.Prime := hdsp d (List.mem_cons_self ..)
    have hdsp' : ∀ r ∈ ds, r.Prime := fun r hr => hdsp r (List.mem_cons_of_mem _ hr)
    simp only [phiLoop]
    split_ifs with hdiv
    · have hdx : d ∣ x := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
      obtain ⟨k, hxk, hnd, hrpos, hpk⟩ := strip_spec hdp 10 x 1 (by omega) hxpos
      have hkpos : 0 < k := by
        rcases eq_or_ne k 0 with rfl | hne
        · simp at hxk; exact absurd (hxk ▸ hdx) hnd
        · omega
      have hrl : stripRem d 10 x ≤ x := by
        have h1 : 1 ≤ d ^ k := Nat.one_le_pow k d hdp.pos
        have := Nat.mul_le_mul_right (stripRem d 10 x) h1; omega
      have hcop : Nat.Coprime (d ^ k) (stripRem d 10 x) :=
        (hdp.coprime_iff_not_dvd.mpr hnd).pow_left k
      have hcov' : ∀ p : ℕ, p.Prime → p * p ≤ stripRem d 10 x → p ∣ stripRem d 10 x → p ∈ ds := by
        intro p hpp hpsq hpdr
        have hmem := hcov p hpp (le_trans hpsq hrl) (hxk ▸ dvd_mul_of_dvd_right hpdr _)
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact absurd hpdr hnd
        · exact hmem'
      rw [phiLoop_sound ds _ _ hrpos (le_trans hrl hx270) hdsp' hcov', hpk, one_mul]
      have htot_pk : Nat.totient (d ^ k) = d ^ k / d * (d - 1) := by
        rw [Nat.totient_prime_pow hdp hkpos]
        rw [show d ^ k = d ^ (k - 1) * d by rw [← pow_succ, Nat.sub_add_cancel hkpos],
          Nat.mul_div_cancel _ hdp.pos]
      rw [← htot_pk, mul_assoc, ← Nat.totient_mul hcop, ← hxk]
    · have hnd : ¬ d ∣ x := fun h => hdiv (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
      have hcov' : ∀ p : ℕ, p.Prime → p * p ≤ x → p ∣ x → p ∈ ds := by
        intro p hpp hpsq hpdx
        rcases List.mem_cons.mp (hcov p hpp hpsq hpdx) with rfl | hmem'
        · exact absurd hpdx hnd
        · exact hmem'
      exact phiLoop_sound ds x acc hxpos hx270 hdsp' hcov'

private def genPairs : List (ℕ × ℕ) :=
  [(1, 1), (2, 2), (3, 6), (4, 8), (6, 12), (5, 20), (8, 32), (10, 40), (7, 42), (12, 48), (9, 54), (14, 84), (18, 108), (11, 110), (15, 120), (16, 128), (13, 156), (20, 160), (24, 192), (22, 220), (30, 240), (21, 252), (17, 272), (26, 312), (28, 336), (19, 342), (36, 432), (27, 486), (25, 500), (42, 504), (23, 506), (32, 512), (34, 544), (40, 640), (33, 660), (38, 684), (48, 768), (29, 812), (35, 840), (44, 880), (31, 930), (39, 936), (60, 960), (54, 972), (50, 1000), (46, 1012), (45, 1080), (52, 1248), (66, 1320), (37, 1332), (56, 1344), (58, 1624), (51, 1632), (41, 1640), (70, 1680), (72, 1728), (43, 1806), (62, 1860), (78, 1872), (84, 2016), (64, 2048), (57, 2052), (49, 2058), (90, 2160), (47, 2162), (68, 2176), (55, 2200), (63, 2268), (80, 2560), (74, 2664), (76, 2736), (53, 2756), (75, 3000), (69, 3036), (96, 3072), (65, 3120), (102, 3264), (82, 3280), (59, 3422), (88, 3520), (86, 3612), (61, 3660), (120, 3840), (108, 3888), (100, 4000), (92, 4048), (114, 4104), (98, 4116), (94, 4324), (81, 4374), (110, 4400), (67, 4422), (126, 4536), (77, 4620), (87, 4872), (71, 4970), (104, 4992), (105, 5040), (73, 5256), (132, 5280), (112, 5376), (85, 5440), (106, 5512), (93, 5580), (99, 5940), (150, 6000), (138, 6072), (79, 6162), (130, 6240), (116, 6496), (91, 6552), (140, 6720), (83, 6806), (95, 6840), (118, 6844), (144, 6912), (122, 7320), (124, 7440), (156, 7488), (89, 7832), (111, 7992), (168, 8064), (128, 8192), (117, 8424), (180, 8640), (136, 8704), (162, 8748), (134, 8844), (154, 9240), (97, 9312), (135, 9720), (174, 9744), (123, 9840), (142, 9940), (210, 10080), (101, 10100), (115, 10120), (160, 10240), (103, 10506), (146, 10512), (148, 10656), (129, 10836), (170, 10880), (152, 10944), (186, 11160), (107, 11342), (119, 11424), (109, 11772), (198, 11880), (192, 12288), (158, 12324), (147, 12348), (125, 12500), (113, 12656), (141, 12972), (204, 13056), (182, 13104), (164, 13120), (165, 13200), (121, 13310), (166, 13612), (190, 13680), (176, 14080), (133, 14364), (172, 14448), (153, 14688), (240, 15360), (216, 15552), (178, 15664), (222, 15984), (200, 16000), (127, 16002), (184, 16192), (145, 16240), (228, 16416), (196, 16464), (159, 16536), (234, 16848), (131, 17030), (143, 17160), (188, 17296), (220, 17600), (252, 18144), (171, 18468), (155, 18600), (194, 18624), (137, 18632), (195, 18720), (139, 19182), (270, 19440), (246, 19680), (208, 19968)]

private def checkGens : List (ℕ × ℕ) → Bool
  | [] => true
  | (x, v) :: rest => (0 < x) && (x ≤ 270) && (v ≤ 20000) &&
      (x * phiLoop primes17 x 1 == v) && checkGens rest

private theorem prime_lt18_mem : ∀ p < 18, p.Prime → p ∈ primes17 := by decide +kernel

private theorem checkGens_ok : checkGens genPairs = true := by decide +kernel

private theorem checkGens_sound :
    ∀ L : List (ℕ × ℕ), checkGens L = true →
      ∀ p ∈ L, 0 < p.1 ∧ Nat.totient (p.1 ^ 2) = p.2
  | [], _, _, h => by cases h
  | (x, v) :: rest, hc, p, hm => by
    simp only [checkGens, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases List.mem_cons.mp hm with rfl | hm'
    · refine ⟨hc.1.1.1.1, ?_⟩
      have hdsp : ∀ d ∈ primes17, d.Prime := by decide
      have hcov : ∀ q : ℕ, q.Prime → q * q ≤ x → q ∣ x → q ∈ primes17 := fun q hqp hqsq _ =>
        prime_lt18_mem q (by nlinarith) hqp
      have hphi := phiLoop_sound primes17 x 1 hc.1.1.1.1 hc.1.1.1.2 hdsp hcov
      simp only [one_mul] at hphi
      rw [totient_sq, ← hphi, hc.1.2]
    · exact checkGens_sound rest hc.2 p hm'

private def genVals : List ℕ := genPairs.map Prod.snd

private theorem genVals_sound {v : ℕ} (hv : v ∈ genVals) :
    ∃ x : ℕ, 0 < x ∧ Nat.totient (x ^ 2) = v := by
  obtain ⟨⟨x, v'⟩, hm, rfl⟩ := List.mem_map.mp hv
  exact ⟨x, checkGens_sound genPairs checkGens_ok (x, v') hm⟩

-- Native GMP shiftLeft:
private def addShifts (src cap : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | v :: vs, acc => addShifts src cap vs (acc ||| ((src <<< v) &&& cap))

private theorem testBit_addShifts (src cap : ℕ) :
    ∀ (vs : List ℕ) (acc k : ℕ),
      (addShifts src cap vs acc).testBit k = true →
      acc.testBit k = true ∨ ∃ v ∈ vs, v ≤ k ∧ src.testBit (k - v) = true
  | [], acc, k, h => Or.inl h
  | v :: vs, acc, k, h => by
    simp only [addShifts] at h
    rcases testBit_addShifts src cap vs _ k h with h1 | ⟨w, hw, hwk, hsb⟩
    · simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
      rcases h1 with ha | ⟨⟨hvk, hsb⟩, _⟩
      · exact Or.inl ha
      · exact Or.inr ⟨v, List.mem_cons_self .., hvk, hsb⟩
    · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, hwk, hsb⟩

private def cap20000 : ℕ := (1 <<< 20001) - 1

private def b1 : ℕ := addShifts 1 cap20000 genVals 0
private def b2 : ℕ := addShifts b1 cap20000 genVals 0
private def b3 : ℕ := addShifts b2 cap20000 genVals 0

private def evenMaskPow : ℕ → ℕ
  | 0 => 1
  | k + 1 => let m := evenMaskPow k; m ||| (m <<< (2 ^ (k + 1)))

private theorem testBit_evenMaskPow :
    ∀ (k i : ℕ), i < 2 ^ k → (evenMaskPow k).testBit (2 * i) = true
  | 0, i, hi => by
    have : i = 0 := by omega
    subst this; decide
  | k + 1, i, hi => by
    simp only [evenMaskPow, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    by_cases hlt : i < 2 ^ k
    · left; exact testBit_evenMaskPow k i hlt
    · right
      have hge : 2 ^ (k + 1) ≤ 2 * i := by rw [pow_succ']; omega
      refine ⟨hge, ?_⟩
      have hsub : 2 * i - 2 ^ (k + 1) = 2 * (i - 2 ^ k) := by rw [pow_succ']; omega
      rw [hsub]
      exact testBit_evenMaskPow k (i - 2 ^ k) (by rw [pow_succ'] at hi; omega)

private def evenMask : ℕ := (evenMaskPow 14 <<< 4) &&& cap20000

private theorem testBit_evenMask {n : ℕ} (hn1 : 1 < n) (hn2 : n ≤ 10000) :
    evenMask.testBit (2 * n) = true := by
  simp only [evenMask, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · rw [show 2 * n - 4 = 2 * (n - 2) by omega]
    exact testBit_evenMaskPow 14 (n - 2) (by omega)
  · unfold cap20000
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)

private theorem cover_ok : (b3 &&& evenMask) = evenMask := by decide +kernel

private theorem exists_triple {n : ℕ} (hn1 : 1 < n) (hn2 : n ≤ 10000) :
    ∃ x y z : ℕ, P n x y z := by
  have h3 : b3.testBit (2 * n) = true := by
    have he := testBit_evenMask hn1 hn2
    have := congrArg (fun m => m.testBit (2 * n)) cover_ok
    rw [Nat.testBit_and, he, Bool.and_true] at this
    exact this
  rcases testBit_addShifts b2 cap20000 genVals 0 (2 * n) h3 with h0 | ⟨v3, hv3, hle3, h2⟩
  · simp at h0
  rcases testBit_addShifts b1 cap20000 genVals 0 (2 * n - v3) h2 with h0 | ⟨v2, hv2, hle2, h1⟩
  · simp at h0
  rcases testBit_addShifts 1 cap20000 genVals 0 (2 * n - v3 - v2) h1 with h0 | ⟨v1, hv1, hle1, h01⟩
  · simp at h0
  have heq0 : 2 * n - v3 - v2 - v1 = 0 := by
    by_contra hne
    have : (1 : ℕ).testBit (2 * n - v3 - v2 - v1) = false := by
      cases hk : (2 * n - v3 - v2 - v1) with
      | zero => exact absurd hk hne
      | succ m => simp [Nat.testBit_succ]
    rw [this] at h01; cases h01
  have hsum : v1 + v2 + v3 = 2 * n := by omega
  obtain ⟨x1, hx1, hv1e⟩ := genVals_sound hv1
  obtain ⟨x2, hx2, hv2e⟩ := genVals_sound hv2
  obtain ⟨x3, hx3, hv3e⟩ := genVals_sound hv3
  -- Sort (x1, x2, x3) into nondecreasing order
  rcases le_total x1 x2 with h12 | h21
  · rcases le_total x2 x3 with h23 | h32
    · exact ⟨x1, x2, x3, hx1, h12, h23, by rw [hv1e, hv2e, hv3e, hsum]⟩
    · rcases le_total x1 x3 with h13 | h31
      · exact ⟨x1, x3, x2, hx1, h13, h32, by rw [hv1e, hv3e, hv2e]; omega⟩
      · exact ⟨x3, x1, x2, hx3, h31, h12, by rw [hv3e, hv1e, hv2e]; omega⟩
  · rcases le_total x1 x3 with h13 | h31
    · exact ⟨x2, x1, x3, hx2, h21, h13, by rw [hv2e, hv1e, hv3e]; omega⟩
    · rcases le_total x2 x3 with h23 | h32
      · exact ⟨x2, x3, x1, hx2, h23, h31, by rw [hv2e, hv3e, hv1e]; omega⟩
      · exact ⟨x3, x2, x1, hx3, h32, h21, by rw [hv3e, hv2e, hv1e]; omega⟩

private theorem finite_P (n : ℕ) : Set.Finite {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2} := by
  refine ((Set.finite_Iic (2 * n)).prod ((Set.finite_Iic (2 * n)).prod (Set.finite_Iic (2 * n)))).subset ?_
  rintro ⟨x, y, z⟩ ⟨hx, hxy, hyz, hsum⟩
  dsimp only at hx hxy hyz hsum
  have hle : ∀ u : ℕ, 0 < u → u ≤ Nat.totient (u ^ 2) := fun u hu => by
    rw [totient_sq]
    exact Nat.le_mul_of_pos_right u (Nat.totient_pos.mpr hu)
  have h1 := hle x hx
  have h2 := hle y (by omega)
  have h3 := hle z (by omega)
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨by omega, by omega, by omega⟩

end OMAProofA308342

theorem OMA.solution : OMA.R_oeis_a308342_R1.H1 := by
  intro n hn1 hn2
  unfold OMA.S_oeis_a308342.a
  rw [Set.ncard_pos (OMAProofA308342.finite_P n)]
  obtain ⟨x, y, z, hP⟩ := OMAProofA308342.exists_triple hn1 hn2
  exact ⟨⟨x, y, z⟩, hP⟩
