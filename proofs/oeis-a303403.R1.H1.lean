import OMAReductions.R_oeis_a303403_R1

-- Proof of oeis-a303403.R1.H1

open OMA.S_oeis_a303403

private def fullMask : ℕ := (1 <<< 100001) - 1

private lemma testBit_mask (k r : ℕ) : ((1 <<< k) - 1).testBit r = decide (r < k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private lemma testBit_fullMask (r : ℕ) : fullMask.testBit r = decide (r < 100001) :=
  testBit_mask 100001 r

private def doubleOr : ℕ → ℕ → ℕ → ℕ
  | _, 0, m => m
  | shift, k + 1, m => doubleOr (2 * shift) k ((m ||| (m <<< shift)) &&& fullMask)

private lemma testBit_doubleOr :
    ∀ k s B m,
      (∀ r, m.testBit r = true ↔ r < 100001 ∧ ∃ j < B, r = j * s) →
      ∀ r, (doubleOr (B * s) k m).testBit r = true ↔ r < 100001 ∧ ∃ j < 2 ^ k * B, r = j * s
  | 0, s, B, m, hm, r => by simpa [doubleOr] using hm r
  | k + 1, s, B, m, hm, r => by
    unfold doubleOr
    have hshift : 2 * (B * s) = (2 * B) * s := by ring
    rw [hshift]
    have hm' : ∀ u, ((m ||| (m <<< (B * s))) &&& fullMask).testBit u = true ↔
        u < 100001 ∧ ∃ j < 2 * B, u = j * s := by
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
    (doubleOr s k 1).testBit r = true ↔ r < 100001 ∧ ∃ j < 2 ^ k, r = j * s := by
  have h1 : ∀ u, (1 : ℕ).testBit u = true ↔ u < 100001 ∧ ∃ j < 1, u = j * s := by
    intro u
    cases u with
    | zero => simp
    | succ d => simp [Nat.testBit_succ]
  simpa using testBit_doubleOr k s 1 1 h1 r

private def multMask (p : ℕ) : ℕ :=
  ((doubleOr p 17 1) <<< (2 * p)) &&& fullMask

private lemma testBit_multMask (p : ℕ) (hp : 2 ≤ p) (r : ℕ) :
    (multMask p).testBit r = true ↔ r < 100001 ∧ p < r ∧ p ∣ r := by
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

private def primeMask : ℕ := sieveLoop 315 2 (fullMask ^^^ 3)

private def SieveInv (D s : ℕ) : Prop :=
  ∀ r, s.testBit r = true ↔
    2 ≤ r ∧ r ≤ 100000 ∧ ∀ p, 2 ≤ p → p < D → p.Prime → p < r → ¬ p ∣ r

private lemma sieveInv_init : SieveInv 2 (fullMask ^^^ 3) := by
  intro r
  rw [Nat.testBit_xor, testBit_fullMask]
  by_cases hlt : r < 100001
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
    ∀ k d s, 2 ≤ d → d + k ≤ 317 → SieveInv d s → SieveInv (d + k) (sieveLoop k d s)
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
          have hlt : r < 100001 := by omega
          rw [decide_eq_true hlt, Bool.true_xor, Bool.not_eq_true'] at hxor
          have hnot_mult : ¬ (multMask d).testBit r = true := by rw [hxor]; decide
          rw [testBit_multMask d hd2 r] at hnot_mult
          refine ⟨h2, hle, ?_⟩
          intro p hp2 hp1 hpp hpr hdvd
          by_cases heq : p = d
          · subst heq; exact hnot_mult ⟨hlt, hpr, hdvd⟩
          · exact hall p hp2 (by omega) hpp hpr hdvd
        · rintro ⟨h2, hle, hall⟩
          have hlt : r < 100001 := by omega
          refine ⟨⟨h2, hle, fun p hp2 hpd => hall p hp2 (by omega)⟩, ?_⟩
          rw [decide_eq_true hlt, Bool.true_xor, Bool.not_eq_true']
          cases hm : (multMask d).testBit r
          · rfl
          · exfalso
            obtain ⟨_, hdr, hdvd⟩ := (testBit_multMask d hd2 r).mp hm
            exact hall d hd2 (Nat.lt_succ_self d) hd_prime hdr hdvd
    have hrec := sieveLoop_inv k (d + 1) _ (by omega) (by omega) hstep
    rwa [show d + 1 + k = d + (k + 1) by omega] at hrec

private lemma testBit_primeMask (r : ℕ) : primeMask.testBit r = true ↔ r ≤ 100000 ∧ r.Prime := by
  have hinv : SieveInv 317 primeMask := sieveLoop_inv 315 2 (fullMask ^^^ 3) (by omega) (by omega) sieveInv_init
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
    have hq317 : r.minFac < 317 := by
      by_contra hge
      have : 317 * 317 ≤ r.minFac * r.minFac := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact hall r.minFac hq.two_le hq317 hq hq_lt (Nat.minFac_dvd r)
  · rintro ⟨hle, hrp⟩
    refine ⟨hrp.two_le, hle, ?_⟩
    intro p hp2 _ hpp hpr hdvd
    rcases hrp.eq_one_or_self_of_dvd p hdvd with rfl | rfl <;> omega

private def buildPip : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, base, cnt, m =>
    if m &&& 1 == 1 then
      let c1 := cnt + 1
      (c1, if primeMask.testBit c1 then 1 <<< base else 0)
    else
      (cnt, 0)
  | d + 1, base, cnt, m =>
    if m = 0 then (cnt, 0)
    else
      let half := 2 ^ d
      let r1 := buildPip d base cnt (m &&& ((1 <<< half) - 1))
      let r2 := buildPip d (base + half) r1.1 (m >>> half)
      (r2.1, r1.2 ||| r2.2)

private lemma buildPip_spec :
    ∀ d base cnt m,
      (buildPip d base cnt m).1 = cnt + ((Finset.range (2 ^ d)).filter (fun i => m.testBit i = true)).card ∧
      ∀ r, (buildPip d base cnt m).2.testBit r = true →
        ∃ i < 2 ^ d, r = base + i ∧ m.testBit i = true ∧
          primeMask.testBit (cnt + ((Finset.range i).filter (fun j => m.testBit j = true)).card + 1) = true
  | 0, base, cnt, m => by
    unfold buildPip
    have hm0 : (m &&& 1 == 1) = m.testBit 0 := by
      rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.shiftRight_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    rw [hm0]
    cases hb : m.testBit 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · have h0 : (Finset.range 1).filter (fun i => m.testBit i = true) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
          rintro ⟨hi, ht⟩
          have : i = 0 := by omega
          subst this; rw [hb] at ht; exact Bool.false_ne_true ht
        rw [show (2 : ℕ) ^ 0 = 1 from rfl, h0]; simp
      · intro r hr; simp at hr
    · simp only [↓reduceIte]
      refine ⟨?_, ?_⟩
      · have h0 : (Finset.range 1).filter (fun i => m.testBit i = true) = {0} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hi, _⟩; omega
          · rintro rfl; exact ⟨by omega, hb⟩
        rw [show (2 : ℕ) ^ 0 = 1 from rfl, h0]; simp
      · intro r hr
        split_ifs at hr with hpc
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hr
          have hrb : r - base = 0 := by
            cases hd : r - base with
            | zero => rfl
            | succ k =>
              have h2 := hr.2; rw [hd, Nat.testBit_succ] at h2; simp at h2
          exact ⟨0, by omega, by omega, hb, by simpa using hpc⟩
        · simp at hr
  | d + 1, base, cnt, m => by
    unfold buildPip
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [if_neg hm0]
      dsimp only
      set half := 2 ^ d
      set lo := m &&& ((1 <<< half) - 1)
      set hi := m >>> half
      have h1 := buildPip_spec d base cnt lo
      have h2 := buildPip_spec d (base + half) (buildPip d base cnt lo).1 hi
      have hlo_bit : ∀ i, lo.testBit i = true ↔ i < half ∧ m.testBit i = true := by
        intro i
        simp only [lo, Nat.testBit_and, testBit_mask, Bool.and_eq_true, decide_eq_true_eq]
        tauto
      have hhi_bit : ∀ i, hi.testBit i = true ↔ m.testBit (half + i) = true := by
        intro i
        simp only [hi, Nat.testBit_shiftRight]
      have hcard_lo : ∀ k, k ≤ half →
          ((Finset.range k).filter (fun i => lo.testBit i = true)).card =
            ((Finset.range k).filter (fun i => m.testBit i = true)).card := by
        intro k hk
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_range, hlo_bit]
        constructor
        · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, h2⟩
      have hcard_split : ∀ k, k ≤ half →
          ((Finset.range (half + k)).filter (fun i => m.testBit i = true)).card =
            ((Finset.range half).filter (fun i => m.testBit i = true)).card +
            ((Finset.range k).filter (fun i => hi.testBit i = true)).card := by
        intro k _
        have hu : Finset.range (half + k) = Finset.range half ∪ Finset.Ico half (half + k) := by
          ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hd : Disjoint (Finset.range half) (Finset.Ico half (half + k)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
        rw [hu, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
        congr 1
        refine Finset.card_bij (fun i _ => i - half) ?_ ?_ ?_
        · intro i hi'
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, hhi_bit] at hi' ⊢
          refine ⟨by omega, ?_⟩
          rw [show half + (i - half) = i by omega]; exact hi'.2
        · intro i1 h1' i2 h2' heq
          simp only [Finset.mem_filter, Finset.mem_Ico] at h1' h2'; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range, hhi_bit] at hj
          refine ⟨half + j, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨by omega, by omega⟩, hj.2⟩
      refine ⟨?_, ?_⟩
      · rw [h2.1, h1.1, add_assoc, hcard_lo half (le_refl _),
          show 2 ^ (d + 1) = half + half by rw [pow_succ]; ring, hcard_split half (le_refl _)]
      · intro r hr
        rw [Nat.testBit_or, Bool.or_eq_true] at hr
        rcases hr with hr1 | hr2
        · obtain ⟨i, hi_lt, rfl, hlo_i, hp_i⟩ := h1.2 r hr1
          rw [hlo_bit] at hlo_i
          rw [hcard_lo i (le_of_lt hi_lt)] at hp_i
          exact ⟨i, by rw [pow_succ]; omega, rfl, hlo_i.2, hp_i⟩
        · obtain ⟨i, hi_lt, rfl, hhi_i, hp_i⟩ := h2.2 r hr2
          have harg : (buildPip d base cnt lo).1 +
              ((Finset.range i).filter (fun j => hi.testBit j = true)).card + 1 =
              cnt + ((Finset.range (half + i)).filter (fun j => m.testBit j = true)).card + 1 := by
            rw [h1.1, hcard_lo half (le_refl _), hcard_split i (le_of_lt hi_lt)]
            omega
          rw [harg] at hp_i
          rw [hhi_bit] at hhi_i
          refine ⟨half + i, by rw [pow_succ]; omega, by omega, hhi_i, hp_i⟩

private def pipMask : ℕ := (buildPip 17 0 0 primeMask).2

private lemma pip_of_testBit (q : ℕ) (hq : pipMask.testBit q = true) :
    IsPrimeIndexedPrime q := by
  obtain ⟨i, _, hi, hprime_bit, hcnt_bit⟩ := (buildPip_spec 17 0 0 primeMask).2 q hq
  simp only [zero_add] at hi hcnt_bit
  subst hi
  obtain ⟨hle, hqp⟩ := (testBit_primeMask q).mp hprime_bit
  have hcnt_eq : ((Finset.range q).filter (fun j => primeMask.testBit j = true)).card =
      Nat.count Nat.Prime q := by
    rw [Nat.count_eq_card_filter_range]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_range, testBit_primeMask]
    constructor
    · rintro ⟨hj, _, hjp⟩; exact ⟨hj, hjp⟩
    · rintro ⟨hj, hjp⟩; exact ⟨hj, by omega, hjp⟩
  rw [hcnt_eq] at hcnt_bit
  have hidx_prime : (Nat.count Nat.Prime q + 1).Prime := ((testBit_primeMask _).mp hcnt_bit).2
  refine ⟨Nat.count Nat.Prime q + 1, hidx_prime, ?_⟩
  simpa using (Nat.nth_count hqp).symm

private def greedyB : List ℕ :=
  [80737, 80783, 80917, 81371, 81233, 81919, 80429, 80557, 82217, 80473, 79559, 80071, 83059, 81203, 81043,
   79151, 81931, 82657, 81707, 80491, 79493, 79159, 72251, 85447, 79817, 82903, 76163, 81013, 84443, 83689,
   77249, 72337, 71471, 83219, 79111, 86171, 76631, 83737, 85133, 82549, 82361, 87121, 73121, 75689, 78919,
   81973, 86263, 78509, 60821, 76913, 74527, 78079, 79907, 73943, 70481, 77101, 75707, 86959, 63313, 67883,
   85843, 73331, 62467, 87739, 68687, 71387, 78283, 52163, 55681, 78721, 76673, 56081, 47857, 58511, 61231,
   65731, 66569, 38917, 65269, 83443, 54251, 73259, 84871, 43787, 71081, 71143, 81077, 47837, 65839, 78203,
   66851, 241, 32911, 49739, 63589, 36451, 43313, 59723, 88301, 49207, 55843, 62273, 57329, 70229, 76403,
   77191, 80341, 83617, 59149, 80207, 6661, 86927, 44111, 55609, 56983, 66089, 53759, 57493, 61979, 89633,
   91387, 28307, 50497, 89923, 547, 47123, 48131, 60373, 64157, 76079, 29269, 49843, 53819, 66959, 71761,
   91009, 93493, 1787, 26371, 52711, 71837, 88589, 401, 31069, 44633, 68099, 73009, 191, 3469, 33191,
   41983, 49139, 55697, 70123, 75211, 84347, 3, 20773, 28279, 30781, 37967, 42043, 64081, 67349, 84809,
   98543, 859, 1597, 2549, 3319, 15511, 22067, 25423, 26489, 44809, 54001, 58217, 431, 509, 2221,
   2909, 3067, 3593, 4759, 5851, 7841, 12421, 14713, 14923, 16703, 17291, 18149, 34919, 39317]

private def sumMaskAux : List ℕ → ℕ → ℕ
  | [], acc => acc
  | b :: bs, acc => sumMaskAux bs (acc ||| ((pipMask <<< b) &&& fullMask))

private lemma testBit_sumMaskAux :
    ∀ L acc n, (sumMaskAux L acc).testBit n = true →
      acc.testBit n = true ∨ ∃ b ∈ L, b ≤ n ∧ pipMask.testBit (n - b) = true
  | [], acc, n, h => Or.inl h
  | b :: bs, acc, n, h => by
    unfold sumMaskAux at h
    rcases testBit_sumMaskAux bs _ n h with h1 | ⟨c, hc, hle, htb⟩
    · rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.or_eq_true,
        Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
      rcases h1 with ha | ⟨⟨hle, htb⟩, _⟩
      · exact Or.inl ha
      · exact Or.inr ⟨b, List.mem_cons_self .., hle, htb⟩
    · exact Or.inr ⟨c, List.mem_cons_of_mem b hc, hle, htb⟩

private def sumMask : ℕ := sumMaskAux greedyB 0

private def evenTarget : ℕ := ((doubleOr 2 14 1) <<< 80614) &&& fullMask

private lemma testBit_evenTarget (n : ℕ) (he : Even n) (hlo : 80612 < n) (hhi : n ≤ 100000) :
    evenTarget.testBit n = true := by
  unfold evenTarget
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, testBit_fullMask, Bool.and_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, testBit_doubleOr_one]
  obtain ⟨k, hk⟩ := he
  refine ⟨⟨by omega, by omega, k - 40307, by omega, by omega⟩, by omega⟩

private def coverOk : Bool :=
  greedyB.all (fun b => pipMask.testBit b) && ((sumMask &&& evenTarget) == evenTarget)

private lemma coverOk_eq_true : coverOk = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a303403_R1.H1 := by
  have hok := coverOk_eq_true
  simp only [coverOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hB, hcov⟩ := hok
  intro n he hlo hhi
  have hev : evenTarget.testBit n = true := testBit_evenTarget n he hlo hhi
  have hand : (sumMask &&& evenTarget).testBit n = true := by rwa [hcov]
  rw [Nat.testBit_and, Bool.and_eq_true] at hand
  rcases testBit_sumMaskAux greedyB 0 n hand.1 with h0 | ⟨b, hb_mem, hle, hpa⟩
  · simp at h0
  · exact ⟨n - b, b, pip_of_testBit (n - b) hpa, pip_of_testBit b (hB b hb_mem), by omega⟩
