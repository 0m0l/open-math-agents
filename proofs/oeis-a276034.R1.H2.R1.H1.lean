import OMAReductions.R_oeis_a276034_R1_H2_R1

-- Proof of oeis-a276034.R1.H2.R1.H1

open OMA.S_oeis_a276034

private def fullMask : ℕ := (1 <<< 98416) - 1

private lemma testBit_mask (k r : ℕ) : ((1 <<< k) - 1).testBit r = decide (r < k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private lemma testBit_fullMask (r : ℕ) : fullMask.testBit r = decide (r < 98416) :=
  testBit_mask 98416 r

private def doubleOr : ℕ → ℕ → ℕ → ℕ
  | _, 0, m => m
  | shift, k + 1, m => doubleOr (2 * shift) k ((m ||| (m <<< shift)) &&& fullMask)

private lemma testBit_doubleOr :
    ∀ k s B m,
      (∀ r, m.testBit r = true ↔ r < 98416 ∧ ∃ j < B, r = j * s) →
      ∀ r, (doubleOr (B * s) k m).testBit r = true ↔ r < 98416 ∧ ∃ j < 2 ^ k * B, r = j * s
  | 0, s, B, m, hm, r => by simpa [doubleOr] using hm r
  | k + 1, s, B, m, hm, r => by
    unfold doubleOr
    have hshift : 2 * (B * s) = (2 * B) * s := by ring
    rw [hshift]
    have hm' : ∀ u, ((m ||| (m <<< (B * s))) &&& fullMask).testBit u = true ↔
        u < 98416 ∧ ∃ j < 2 * B, u = j * s := by
      intro u
      rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_fullMask,
        Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        decide_eq_true_eq, hm u, hm (u - B * s)]
      constructor
      · rintro ⟨⟨_, j, hj, rfl⟩ | ⟨hle, _, j, hj, hsub⟩, hlt⟩
        · exact ⟨hlt, j, by omega, rfl⟩
        · refine ⟨hlt, B + j, by omega, ?_⟩
          have : (B + j) * s = B * s + j * s := by ring
          omega
      · rintro ⟨hlt, j, hj, rfl⟩
        refine ⟨?_, hlt⟩
        by_cases hjB : j < B
        · exact Or.inl ⟨hlt, j, hjB, rfl⟩
        · right
          have hle : B * s ≤ j * s := Nat.mul_le_mul_right s (by omega)
          refine ⟨hle, by omega, j - B, by omega, ?_⟩
          have : (j - B) * s + B * s = j * s := by
            rw [← add_mul, Nat.sub_add_cancel (by omega)]
          omega
    have hrec := testBit_doubleOr k s (2 * B) ((m ||| (m <<< (B * s))) &&& fullMask) hm' r
    rwa [show 2 ^ k * (2 * B) = 2 ^ (k + 1) * B by rw [pow_succ]; ring] at hrec

private lemma testBit_doubleOr_one (k s r : ℕ) :
    (doubleOr s k 1).testBit r = true ↔ r < 98416 ∧ ∃ j < 2 ^ k, r = j * s := by
  have h1 : ∀ u, (1 : ℕ).testBit u = true ↔ u < 98416 ∧ ∃ j < 1, u = j * s := by
    intro u
    cases u with
    | zero => simp
    | succ d => simp [Nat.testBit_succ]
  simpa using testBit_doubleOr k s 1 1 h1 r

private def multMask (p : ℕ) : ℕ :=
  ((doubleOr p 17 1) <<< (2 * p)) &&& fullMask

private lemma testBit_multMask (p : ℕ) (hp : 2 ≤ p) (r : ℕ) :
    (multMask p).testBit r = true ↔ r < 98416 ∧ p < r ∧ p ∣ r := by
  unfold multMask
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, testBit_fullMask, Bool.and_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, testBit_doubleOr_one]
  constructor
  · rintro ⟨⟨hle, _, j, _, hsub⟩, hlt⟩
    refine ⟨hlt, by omega, j + 2, ?_⟩
    have : p * (j + 2) = 2 * p + j * p := by ring
    omega
  · rintro ⟨hlt, hgt, q, hq⟩
    have hq2 : 2 ≤ q := by
      rcases eq_or_ne q 0 with rfl | h0
      · simp at hq; omega
      · rcases eq_or_ne q 1 with rfl | h1
        · simp at hq; omega
        · omega
    have hle : 2 * p ≤ r := by
      calc 2 * p = p * 2 := by ring
        _ ≤ p * q := Nat.mul_le_mul_left p hq2
        _ = r := hq.symm
    have hqlt : q - 2 < 2 ^ 17 := by
      have : p * (q - 2) ≤ r := by
        calc p * (q - 2) ≤ p * q := Nat.mul_le_mul_left p (by omega)
          _ = r := hq.symm
      have : 2 * (q - 2) ≤ p * (q - 2) := Nat.mul_le_mul_right _ hp
      omega
    refine ⟨⟨hle, by omega, q - 2, hqlt, ?_⟩, hlt⟩
    have : 2 * p + (q - 2) * p = p * q := by
      have : (q - 2) * p + 2 * p = q * p := by
        rw [← add_mul, Nat.sub_add_cancel hq2]
      linarith
    omega

private def sieveLoop : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | k + 1, d, s =>
    let s' := if s.testBit d then s &&& (fullMask ^^^ multMask d) else s
    sieveLoop k (d + 1) s'

private def primeMask : ℕ := sieveLoop 313 2 (fullMask ^^^ 3)

private def SieveInv (D s : ℕ) : Prop :=
  ∀ r, s.testBit r = true ↔
    2 ≤ r ∧ r ≤ 98415 ∧ ∀ p, 2 ≤ p → p < D → p.Prime → p < r → ¬ p ∣ r

private lemma sieveInv_init : SieveInv 2 (fullMask ^^^ 3) := by
  intro r
  rw [Nat.testBit_xor, testBit_fullMask]
  by_cases hlt : r < 98416
  · rw [decide_eq_true hlt, Bool.true_xor, Bool.not_eq_true']
    have h3 : (3 : ℕ).testBit r = false ↔ 2 ≤ r := by
      cases r with
      | zero => simp
      | succ r1 =>
        cases r1 with
        | zero => simp [Nat.testBit_succ]
        | succ r2 => simp [Nat.testBit_succ]
    rw [h3]
    constructor
    · intro h2; exact ⟨h2, by omega, fun p hp2 hp2' => by omega⟩
    · rintro ⟨h2, _, _⟩; exact h2
  · rw [decide_eq_false hlt, Bool.false_xor]
    have h3 : (3 : ℕ).testBit r = false := by
      cases r with
      | zero => omega
      | succ r1 =>
        cases r1 with
        | zero => omega
        | succ r2 => simp [Nat.testBit_succ]
    rw [h3]
    simp only [Bool.false_eq_true, false_iff]
    omega

private lemma sieveLoop_inv :
    ∀ k d s, 2 ≤ d → d + k ≤ 315 → SieveInv d s → SieveInv (d + k) (sieveLoop k d s)
  | 0, d, s, _, _, hinv => by simpa [sieveLoop] using hinv
  | k + 1, d, s, hd2, hdk, hinv => by
    unfold sieveLoop
    dsimp only
    have hstep : SieveInv (d + 1) (if s.testBit d then s &&& (fullMask ^^^ multMask d) else s) := by
      cases hbd : s.testBit d
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hd_not_prime : ¬ d.Prime := by
          intro hdp
          have htrue : s.testBit d = true := by
            rw [hinv d]
            refine ⟨hd2, by omega, ?_⟩
            intro p hp2 hpd hpp hplt hdvd
            rcases hdp.eq_one_or_self_of_dvd p hdvd with rfl | rfl <;> omega
          rw [hbd] at htrue; exact Bool.false_ne_true htrue
        intro r
        rw [hinv r]
        constructor
        · rintro ⟨h2, hle, hall⟩
          refine ⟨h2, hle, ?_⟩
          intro p hp2 hp1 hpp hpr
          by_cases heq : p = d
          · subst heq; exact absurd hpp hd_not_prime
          · exact hall p hp2 (by omega) hpp hpr
        · rintro ⟨h2, hle, hall⟩
          exact ⟨h2, hle, fun p hp2 hpd => hall p hp2 (by omega)⟩
      · simp only [↓reduceIte]
        have hd_prime : d.Prime := by
          rw [Nat.prime_def_lt]
          refine ⟨hd2, ?_⟩
          intro m hmd hdvd
          by_contra hm1
          have hm2 : 2 ≤ m := by
            rcases eq_or_ne m 0 with rfl | h0
            · simp at hdvd; omega
            · omega
          have hp_min := Nat.minFac_prime (by omega : m ≠ 1)
          have hpdvd : m.minFac ∣ d := dvd_trans (Nat.minFac_dvd m) hdvd
          have hplt : m.minFac < d := lt_of_le_of_lt (Nat.minFac_le (by omega)) hmd
          have hinv_d := (hinv d).mp hbd
          exact hinv_d.2.2 m.minFac hp_min.two_le hplt hp_min hplt hpdvd
        intro r
        rw [Nat.testBit_and, Nat.testBit_xor, testBit_fullMask, Bool.and_eq_true, hinv r]
        constructor
        · rintro ⟨⟨h2, hle, hall⟩, hxor⟩
          have hlt : r < 98416 := by omega
          rw [decide_eq_true hlt, Bool.true_xor, Bool.not_eq_true'] at hxor
          have hnot_mult : ¬ (multMask d).testBit r = true := by rw [hxor]; decide
          rw [testBit_multMask d hd2 r] at hnot_mult
          refine ⟨h2, hle, ?_⟩
          intro p hp2 hp1 hpp hpr hdvd
          by_cases heq : p = d
          · subst heq; exact hnot_mult ⟨hlt, hpr, hdvd⟩
          · exact hall p hp2 (by omega) hpp hpr hdvd
        · rintro ⟨h2, hle, hall⟩
          have hlt : r < 98416 := by omega
          refine ⟨⟨h2, hle, fun p hp2 hpd => hall p hp2 (by omega)⟩, ?_⟩
          rw [decide_eq_true hlt, Bool.true_xor, Bool.not_eq_true']
          cases hm : (multMask d).testBit r
          · rfl
          · exfalso
            obtain ⟨_, hdr, hdvd⟩ := (testBit_multMask d hd2 r).mp hm
            exact hall d hd2 (Nat.lt_succ_self d) hd_prime hdr hdvd
    have hrec := sieveLoop_inv k (d + 1) _ (by omega) (by omega) hstep
    rwa [show d + 1 + k = d + (k + 1) by omega] at hrec

private lemma testBit_primeMask (r : ℕ) : primeMask.testBit r = true ↔ r ≤ 98415 ∧ r.Prime := by
  have hinv : SieveInv 315 primeMask :=
    sieveLoop_inv 313 2 (fullMask ^^^ 3) (by omega) (by omega) sieveInv_init
  rw [hinv r]
  constructor
  · rintro ⟨h2, hle, hall⟩
    refine ⟨hle, ?_⟩
    rw [Nat.prime_def_lt]
    refine ⟨h2, ?_⟩
    intro m hmr hdvd
    by_contra hm1
    have hm2 : 2 ≤ m := by
      rcases eq_or_ne m 0 with rfl | h0
      · simp at hdvd; omega
      · omega
    have hq : r.minFac.Prime := Nat.minFac_prime (by omega : r ≠ 1)
    have hq_lt : r.minFac < r := lt_of_le_of_lt (Nat.minFac_le_of_dvd hm2 hdvd) hmr
    have hq_sq : r.minFac * r.minFac ≤ r := by
      obtain ⟨q, hqm⟩ := Nat.minFac_dvd r
      have hq2 : 2 ≤ q := by
        rcases eq_or_ne q 0 with rfl | h0
        · simp at hqm; omega
        · rcases eq_or_ne q 1 with rfl | h1
          · simp at hqm; omega
          · omega
      have hle_q : r.minFac ≤ q :=
        Nat.minFac_le_of_dvd hq2 ⟨r.minFac, by rw [Nat.mul_comm]; exact hqm⟩
      calc r.minFac * r.minFac ≤ r.minFac * q := Nat.mul_le_mul_left _ hle_q
        _ = r := hqm.symm
    have hq315 : r.minFac < 315 := by
      by_contra hge
      have : 315 * 315 ≤ r.minFac * r.minFac := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact hall r.minFac hq.two_le hq315 hq hq_lt (Nat.minFac_dvd r)
  · rintro ⟨hle, hrp⟩
    refine ⟨hrp.two_le, hle, ?_⟩
    intro p hp2 _ hpp hpr hdvd
    rcases hrp.eq_one_or_self_of_dvd p hdvd with rfl | rfl <;> omega

private def shellCenter (p : ℕ) : ℕ :=
  if p ≤ 4 then 6
  else if p ≤ 13 then 18
  else if p ≤ 40 then 54
  else if p ≤ 121 then 162
  else if p ≤ 364 then 486
  else if p ≤ 1093 then 1458
  else if p ≤ 3280 then 4374
  else if p ≤ 9841 then 13122
  else if p ≤ 29524 then 39366
  else 118098

private lemma shellCenter_eq (p : ℕ) (h2 : 2 ≤ p) (hhi : p ≤ 88573) :
    shellCenter p = 2 * 3 ^ Nat.log 3 (2 * p - 1) := by
  have hlog : ∀ k, 3 ^ k ≤ 2 * p - 1 → 2 * p - 1 < 3 ^ (k + 1) → Nat.log 3 (2 * p - 1) = k := by
    intro k h1 h2'
    exact (Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)).mpr ⟨h1, h2'⟩
  unfold shellCenter
  split_ifs with c1 c2 c3 c4 c5 c6 c7 c8 c9
  · rw [hlog 1 (by omega) (by omega)]; rfl
  · rw [hlog 2 (by omega) (by omega)]; rfl
  · rw [hlog 3 (by omega) (by omega)]; rfl
  · rw [hlog 4 (by omega) (by omega)]; rfl
  · rw [hlog 5 (by omega) (by omega)]; rfl
  · rw [hlog 6 (by omega) (by omega)]; rfl
  · rw [hlog 7 (by omega) (by omega)]; rfl
  · rw [hlog 8 (by omega) (by omega)]; rfl
  · rw [hlog 9 (by omega) (by omega)]; rfl
  · rw [hlog 10 (by omega) (by omega)]; rfl

private def filterTree (P : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, base, m => if m &&& 1 == 1 && P base then 1 <<< base else 0
  | d + 1, base, m =>
    if m = 0 then 0
    else
      let half := 2 ^ d
      filterTree P d base (m &&& ((1 <<< half) - 1)) |||
        filterTree P d (base + half) (m >>> half)

private lemma testBit_filterTree (P : ℕ → Bool) :
    ∀ d base m r, (filterTree P d base m).testBit r = true →
      ∃ i < 2 ^ d, r = base + i ∧ m.testBit i = true ∧ P (base + i) = true
  | 0, base, m, r, hr => by
    unfold filterTree at hr
    have hm0 : (m &&& 1 == 1) = m.testBit 0 := by
      rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.shiftRight_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    rw [hm0] at hr
    split_ifs at hr with hcond
    · rw [Bool.and_eq_true] at hcond
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hr
      have hrb : r - base = 0 := by
        cases hd : r - base with
        | zero => rfl
        | succ k =>
          have h2 := hr.2; rw [hd, Nat.testBit_succ] at h2; simp at h2
      exact ⟨0, by omega, by omega, hcond.1, by simpa using hcond.2⟩
    · simp at hr
  | d + 1, base, m, r, hr => by
    unfold filterTree at hr
    by_cases hm0 : m = 0
    · rw [if_pos hm0] at hr; simp at hr
    · rw [if_neg hm0] at hr
      dsimp only at hr
      rw [Nat.testBit_or, Bool.or_eq_true] at hr
      rcases hr with h1 | h2
      · obtain ⟨i, hi, rfl, hbi, hpi⟩ := testBit_filterTree P d base _ r h1
        rw [Nat.testBit_and, testBit_mask, Bool.and_eq_true, decide_eq_true_eq] at hbi
        exact ⟨i, by rw [pow_succ]; omega, rfl, hbi.1, hpi⟩
      · obtain ⟨i, hi, rfl, hbi, hpi⟩ := testBit_filterTree P d (base + 2 ^ d) _ r h2
        rw [Nat.testBit_shiftRight] at hbi
        refine ⟨2 ^ d + i, by rw [pow_succ]; omega, by omega, hbi, ?_⟩
        rwa [← add_assoc]

private def aMask : ℕ :=
  filterTree (fun p => decide (p ≤ 88573) && primeMask.testBit (shellCenter p - p))
    17 0 (primeMask &&& ((1 <<< 88574) - 1))

private lemma inA274987_of_testBit (p : ℕ) (hp : aMask.testBit p = true) :
    inA274987 p := by
  obtain ⟨i, _, hi, hpm, hcond⟩ := testBit_filterTree _ 17 0 _ p hp
  simp only [zero_add] at hi hcond
  subst hi
  rw [Nat.testBit_and, testBit_mask, Bool.and_eq_true, decide_eq_true_eq] at hpm
  rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
  have hp_prime : p.Prime := ((testBit_primeMask p).mp hpm.1).2
  have hpartner_prime : (shellCenter p - p).Prime := ((testBit_primeMask _).mp hcond.2).2
  rw [shellCenter_eq p hp_prime.two_le hcond.1] at hpartner_prime
  exact ⟨hp_prime, hpartner_prime⟩

private def greedyB : List ℕ :=
  [4013, 9049, 10457, 4621, 4259, 9883, 10357, 8363, 6421, 4691, 11257, 3, 6449, 11057, 11383,
   5801, 10957, 7741, 7253, 10709, 2467, 5623, 23627, 7789, 10853, 13633, 2927, 3709, 12263, 13099,
   9011, 5563, 5, 19919, 9631, 7, 2441, 14197, 3779, 23173, 12527, 18427, 16073, 3251, 9241,
   11087, 14389, 4273, 3137, 12697, 9791, 1663, 26729, 14633, 5689, 8863, 8501, 14683, 827, 11677,
   4073, 3187, 15269, 12473, 4759, 1307, 21013, 4111, 5519, 12967, 10973, 23003, 24733, 1697, 11059,
   15737, 2161, 12517, 9431, 1117, 13367, 6793, 6551, 5839, 18089, 12553, 3989, 30911, 9319, 9463,
   11243, 21377, 4261, 28759, 647, 20357, 38281, 50159, 3433, 4339, 5711, 66499, 6389, 10333, 23993,
   2677, 3923, 619, 16883, 17137, 1667, 6211, 19013, 30677, 70969, 81359, 1783, 46769, 4093, 46309,
   70639, 1523, 6121, 8111, 7219, 9749, 12037, 15647, 23, 19963, 1091, 16033, 26513, 1187, 2591,
   7673, 20563, 42157, 3331, 14177, 2707, 23687, 35117, 1009, 4583, 5791, 20593, 4703, 7309, 17749,
   33577, 35831, 11, 59, 83, 719, 1741, 12373, 16087, 71039, 127, 1019, 1583, 4931, 6569,
   27103, 30187, 73, 307, 1123, 9539, 9803, 12853]

private def sumMaskAux : List ℕ → ℕ → ℕ
  | [], acc => acc
  | b :: bs, acc => sumMaskAux bs (acc ||| ((aMask <<< b) &&& fullMask))

private lemma testBit_sumMaskAux :
    ∀ L acc s, (sumMaskAux L acc).testBit s = true →
      acc.testBit s = true ∨ ∃ b ∈ L, b ≤ s ∧ aMask.testBit (s - b) = true
  | [], acc, s, h => Or.inl h
  | b :: bs, acc, s, h => by
    unfold sumMaskAux at h
    rcases testBit_sumMaskAux bs _ s h with h1 | ⟨c, hc, hle, htb⟩
    · rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.or_eq_true,
        Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
      rcases h1 with ha | ⟨⟨hle, htb⟩, _⟩
      · exact Or.inl ha
      · exact Or.inr ⟨b, List.mem_cons_self .., hle, htb⟩
    · exact Or.inr ⟨c, List.mem_cons_of_mem b hc, hle, htb⟩

private def sumMask : ℕ := sumMaskAux greedyB 0

private def evenTarget : ℕ := ((doubleOr 2 16 1) <<< 4002) &&& fullMask

private lemma testBit_evenTarget (n : ℕ) (hlo : 2000 < n) (hhi : n ≤ 49207) :
    evenTarget.testBit (2 * n) = true := by
  unfold evenTarget
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, testBit_fullMask, Bool.and_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, testBit_doubleOr_one]
  refine ⟨⟨by omega, by omega, n - 2001, by omega, by omega⟩, by omega⟩

private def coverOk : Bool :=
  greedyB.all (fun b => aMask.testBit b) && ((sumMask &&& evenTarget) == evenTarget)

private lemma coverOk_eq_true : coverOk = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a276034_R1_H2_R1.H1 := by
  have hok := coverOk_eq_true
  simp only [coverOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hB, hcov⟩ := hok
  intro n hlo hhi
  have hev : evenTarget.testBit (2 * n) = true := testBit_evenTarget n hlo hhi
  have hand : (sumMask &&& evenTarget).testBit (2 * n) = true := by rwa [hcov]
  rw [Nat.testBit_and, Bool.and_eq_true] at hand
  rcases testBit_sumMaskAux greedyB 0 (2 * n) hand.1 with h0 | ⟨b, hb_mem, hle, hpa⟩
  · simp at h0
  · have hp : inA274987 (2 * n - b) := inA274987_of_testBit (2 * n - b) hpa
    have hq : inA274987 b := inA274987_of_testBit b (hB b hb_mem)
    unfold OMA.S_oeis_a276034.a
    rw [Finset.card_pos]
    by_cases hbn : b ≤ n
    · refine ⟨b, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hq.1.two_le, hbn⟩, hq, hp⟩
    · refine ⟨2 * n - b, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hp.1.two_le, by omega⟩, hp, ?_⟩
      rwa [show 2 * n - (2 * n - b) = b by omega]
