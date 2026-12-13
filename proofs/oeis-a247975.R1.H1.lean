-- Credit: @Qwer2077

import OMAReductions.R_oeis_a247975_R1

/-!
# Proof of oeis-a247975.R1.H1

Proves that for every `1 ≤ n ≤ 800`, there exists `m > 0` such that
`m + n ∣ prime m ^ 2 + prime n ^ 2`, where `prime k = Nat.nth Nat.Prime (k - 1)`.

All 800 witnesses satisfy `m ≤ 670,295` and `prime m ≤ 10,091,629 < 10,485,760 = 20 * 524,288`.
We run an **odd-only segmented GMP SWAR Sieve of Eratosthenes** across 20 independent
32 KiB chunk theorems (`K = 262,144` odd integers per segment), chaining the exact running
prime count `Nat.count Nat.Prime (2 * s * K)` via 1024-bit SWAR `pop1024` without storing
any bitmap literal. The table `pnTblLit` of `prime 1 .. prime 800` (13 bits/entry, 1.3 KiB)
is certified directly from the first 3 words of segment 0, and a single 801-bit coverage
bitmask confirms every `2 ≤ n ≤ 800` is witnessed (`n = 1` uses `m = 1`).
-/

namespace OMAProofA247975

open Finset OMA.S_oeis_a247975

private def K : ℕ := 262144
private def capK : ℕ := (1 <<< K) - 1
private def mask1024 : ℕ := (1 <<< 1024) - 1

private theorem testBit_capK {x : ℕ} : capK.testBit x = decide (x < K) := by
  unfold capK
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private theorem testBit_mask1024 {x : ℕ} : mask1024.testBit x = decide (x < 1024) := by
  unfold mask1024
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private def doubleMask (cap : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => m
  | k + 1, sh, m =>
    if K ≤ sh then m
    else doubleMask cap k (sh + sh) ((m ||| (m <<< sh)) &&& cap)

private theorem doubleMask_spec {step : ℕ} (hs : 0 < step) :
    ∀ (k e m : ℕ),
      (∀ t < K, m.testBit t = true ↔ step ∣ t ∧ t < step * 2 ^ e) →
      ∀ t < K, (doubleMask capK k (step * 2 ^ e) m).testBit t = true ↔
        step ∣ t ∧ t < step * 2 ^ (e + k)
  | 0, e, m, hm, t, ht => by simpa [doubleMask] using hm t ht
  | k + 1, e, m, hm, t, ht => by
    simp only [doubleMask]
    split_ifs with hge
    · constructor
      · intro h
        obtain ⟨hd, hlt⟩ := (hm t ht).mp h
        exact ⟨hd, lt_of_lt_of_le hlt
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))⟩
      · intro ⟨hd, _⟩
        exact (hm t ht).mpr ⟨hd, lt_of_lt_of_le ht hge⟩
    · have h2 : step * 2 ^ e + step * 2 ^ e = step * 2 ^ (e + 1) := by rw [pow_succ]; ring
      rw [h2]
      have hm' : ∀ u < K, ((m ||| (m <<< (step * 2 ^ e))) &&& capK).testBit u = true ↔
          step ∣ u ∧ u < step * 2 ^ (e + 1) := by
        intro u hu
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_capK,
          decide_eq_true hu, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro (h | ⟨hle, h⟩)
          · obtain ⟨hd, hlt⟩ := (hm u hu).mp h; exact ⟨hd, by rw [← h2]; omega⟩
          · obtain ⟨hd, hlt⟩ := (hm (u - step * 2 ^ e) (by omega)).mp h
            refine ⟨?_, by rw [← h2]; omega⟩
            rw [← Nat.sub_add_cancel hle]; exact dvd_add hd (dvd_mul_right step _)
        · intro ⟨hd, hlt⟩
          by_cases hu1 : u < step * 2 ^ e
          · left; exact (hm u hu).mpr ⟨hd, hu1⟩
          · right
            refine ⟨by omega, (hm (u - step * 2 ^ e) (by omega)).mpr ⟨?_, by rw [← h2] at hlt; omega⟩⟩
            exact (Nat.dvd_sub_iff_left (by omega) (dvd_mul_right step _)).mpr hd
      have := doubleMask_spec hs k (e + 1) _ hm' t ht
      rwa [show e + 1 + k = e + (k + 1) by omega] at this

private def firstOddIdx (base p : ℕ) : ℕ :=
  let lo := 2 * base + 1
  let psq := p * p
  if lo ≤ psq then (psq - 1) / 2 - base
  else
    let r := lo % p
    let d := if r = 0 then 0 else p - r
    let sh := if d % 2 = 0 then d else d + p
    sh / 2

private theorem firstOddIdx_spec {base p i : ℕ} (hp : 3 ≤ p) (hodd : p % 2 = 1) :
    (firstOddIdx base p ≤ i ∧ p ∣ i - firstOddIdx base p) ↔
      (p * p ≤ 2 * (base + i) + 1 ∧ p ∣ 2 * (base + i) + 1) := by
  have hpsq_odd : (p * p) % 2 = 1 := by
    rw [Nat.mul_mod, hodd]
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h => by
      have := Nat.mod_eq_zero_of_dvd h; omega)
  unfold firstOddIdx
  dsimp only
  by_cases hlo : 2 * base + 1 ≤ p * p
  · rw [if_pos hlo]
    set st := (p * p - 1) / 2 - base
    have hm_eq : 2 * (base + st) + 1 = p * p := by omega
    constructor
    · intro ⟨hle, hd⟩
      have hdiff : 2 * (base + i) + 1 = p * p + 2 * (i - st) := by omega
      rw [hdiff]
      exact ⟨by omega, dvd_add (dvd_mul_left p p) (dvd_mul_of_dvd_right hd 2)⟩
    · intro ⟨hge, hd⟩
      have hle : st ≤ i := by omega
      refine ⟨hle, ?_⟩
      have h2d : p ∣ 2 * (i - st) := by
        have hsub : 2 * (i - st) = (2 * (base + i) + 1) - p * p := by omega
        rw [hsub]
        exact (Nat.dvd_sub_iff_left hge (dvd_mul_left p p)).mpr hd
      exact hcop.dvd_of_dvd_mul_left h2d
  · rw [if_neg hlo]
    set lo := 2 * base + 1
    set r := lo % p
    set d := if r = 0 then 0 else p - r
    set sh := if d % 2 = 0 then d else d + p
    have hd_lt : d < p := by
      dsimp only [d]; split_ifs with hr
      · omega
      · have := Nat.mod_lt lo (by omega : 0 < p); omega
    have hd_dvd : p ∣ lo + d := by
      dsimp only [d]; split_ifs with hr
      · rw [add_zero]; exact Nat.dvd_of_mod_eq_zero hr
      · have hdm : p * (lo / p) + lo % p = lo := Nat.div_add_mod lo p
        have hrl : lo % p < p := Nat.mod_lt lo (by omega : 0 < p)
        exact ⟨lo / p + 1, by
          show lo + (p - lo % p) = p * (lo / p + 1)
          rw [mul_add, mul_one]; omega⟩
    have hsh_even : sh % 2 = 0 := by
      dsimp only [sh]; split_ifs with he
      · exact he
      · omega
    have hsh_lt : sh < 2 * p := by
      dsimp only [sh]; split_ifs <;> omega
    have hsh_dvd : p ∣ lo + sh := by
      dsimp only [sh]; split_ifs
      · exact hd_dvd
      · rw [← add_assoc]; exact dvd_add hd_dvd (dvd_refl p)
    have hm_eq : 2 * (base + sh / 2) + 1 = lo + sh := by omega
    constructor
    · intro ⟨hle, hd⟩
      have hdiff : 2 * (base + i) + 1 = (lo + sh) + 2 * (i - sh / 2) := by omega
      rw [hdiff]
      exact ⟨by omega, dvd_add hsh_dvd (dvd_mul_of_dvd_right hd 2)⟩
    · intro ⟨_, hd⟩
      have hle : sh / 2 ≤ i := by
        by_contra hlt; push Not at hlt
        set diff := (lo + sh) - (2 * (base + i) + 1)
        have hdp : p ∣ diff := (Nat.dvd_sub_iff_left (by omega) hd).mpr hsh_dvd
        have hd2 : 2 ∣ diff := ⟨sh / 2 - i, by omega⟩
        have h2p : p * 2 ∣ diff := hcop.mul_dvd_of_dvd_of_dvd hdp hd2
        have hpos : 0 < diff := by omega
        have hge2p : p * 2 ≤ diff := Nat.le_of_dvd hpos h2p
        omega
      refine ⟨hle, ?_⟩
      have h2d : p ∣ 2 * (i - sh / 2) := by
        have hsub : 2 * (i - sh / 2) = (2 * (base + i) + 1) - (lo + sh) := by omega
        rw [hsub]
        exact (Nat.dvd_sub_iff_left (by omega) hsh_dvd).mpr hd
      exact hcop.dvd_of_dvd_mul_left h2d

private def segSieveLoop (cap base : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | p :: ps, acc =>
    let st := firstOddIdx base p
    if K ≤ st then segSieveLoop cap base ps acc
    else
      let mm := (doubleMask cap 18 p 1 <<< st) &&& cap
      segSieveLoop cap base ps (acc ||| mm)

private theorem segSieveLoop_spec (base : ℕ) :
    ∀ (ps : List ℕ) (acc : ℕ), (∀ p ∈ ps, 3 ≤ p ∧ p % 2 = 1) →
      ∀ i < K, (segSieveLoop capK base ps acc).testBit i = true ↔
        acc.testBit i = true ∨ ∃ p ∈ ps, p * p ≤ 2 * (base + i) + 1 ∧ p ∣ 2 * (base + i) + 1
  | [], acc, _, i, _ => by simp [segSieveLoop]
  | p :: ps, acc, hps, i, hi => by
    have ⟨hp3, hpodd⟩ := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, 3 ≤ q ∧ q % 2 = 1 := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    simp only [segSieveLoop]
    split_ifs with hge
    · rw [segSieveLoop_spec base ps acc hps' i hi]
      have hno : ¬ (p * p ≤ 2 * (base + i) + 1 ∧ p ∣ 2 * (base + i) + 1) := by
        intro h
        have ⟨hle, _⟩ := (firstOddIdx_spec hp3 hpodd).mpr h
        omega
      simp [hno]
    · rw [segSieveLoop_spec base ps _ hps' i hi]
      have hbase : ∀ t < K, (1 : ℕ).testBit t = true ↔ p ∣ t ∧ t < p * 2 ^ 0 := by
        intro t _; simp only [pow_zero, mul_one]
        cases t with
        | zero => simp [show 0 < p by omega]
        | succ m =>
          simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by omega : 1 < 2), Nat.zero_testBit,
            Bool.false_eq_true, false_iff, not_and, not_lt]
          intro hd; exact Nat.le_of_dvd (Nat.succ_pos m) hd
      have hdm := doubleMask_spec (by omega : 0 < p) 18 0 1 hbase
      simp only [pow_zero, mul_one, zero_add] at hdm
      set st := firstOddIdx base p
      have hmm : (((doubleMask capK 18 p 1) <<< st) &&& capK).testBit i = true ↔
          p * p ≤ 2 * (base + i) + 1 ∧ p ∣ 2 * (base + i) + 1 := by
        rw [← firstOddIdx_spec hp3 hpodd]
        simp only [Nat.testBit_and, Nat.testBit_shiftLeft, testBit_capK, decide_eq_true hi,
          Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · intro ⟨hle, h⟩
          exact ⟨hle, ((hdm (i - st) (by omega)).mp h).1⟩
        · intro ⟨hle, hd⟩
          refine ⟨hle, (hdm (i - st) (by omega)).mpr ⟨hd, ?_⟩⟩
          have hK : K ≤ 2 ^ 18 := by decide
          have hp2 : 2 ^ 18 ≤ p * 2 ^ 18 := Nat.le_mul_of_pos_left _ (by omega)
          omega
      simp only [Nat.testBit_or, Bool.or_eq_true, hmm, List.mem_cons, exists_eq_or_imp, or_assoc]

private def segMask (ps : List ℕ) (base : ℕ) : ℕ :=
  capK ^^^ segSieveLoop capK base ps (if base = 0 then 1 else 0)

private theorem segMask_spec {ps : List ℕ} {base : ℕ}
    (hp_ok : ∀ p ∈ ps, p.Prime ∧ p % 2 = 1)
    (hp_cov : ∀ p, p.Prime → p % 2 = 1 → p * p < 2 * (base + K) → p ∈ ps)
    {i : ℕ} (hi : i < K) :
    (segMask ps base).testBit i = true ↔ (2 * (base + i) + 1).Prime := by
  unfold segMask
  rw [Nat.testBit_xor, testBit_capK, decide_eq_true hi, Bool.true_xor, Bool.not_eq_true']
  have hps3 : ∀ p ∈ ps, 3 ≤ p ∧ p % 2 = 1 := fun p hp =>
    ⟨by have := (hp_ok p hp).1.two_le; have := (hp_ok p hp).2; omega, (hp_ok p hp).2⟩
  have hsl := segSieveLoop_spec base ps (if base = 0 then 1 else 0) hps3 i hi
  set x := 2 * (base + i) + 1
  have hinit : ((if base = 0 then (1 : ℕ) else 0).testBit i = true) ↔ x = 1 := by
    split_ifs with hb
    · subst hb
      cases i with
      | zero => simp [x]
      | succ m =>
        simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by omega : 1 < 2), Nat.zero_testBit,
          Bool.false_eq_true, false_iff]
        omega
    · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]; omega
  constructor
  · intro hf
    have hnot : ¬ ((if base = 0 then (1 : ℕ) else 0).testBit i = true ∨
        ∃ p ∈ ps, p * p ≤ x ∧ p ∣ x) := by rw [← hsl, hf]; decide
    push Not at hnot
    have hx1 : x ≠ 1 := fun h => hnot.1 (hinit.mpr h)
    have hx2 : 2 ≤ x := by omega
    by_contra hnp
    set q := x.minFac
    have hqp : q.Prime := Nat.minFac_prime hx1
    have hqd : q ∣ x := Nat.minFac_dvd x
    have hqsq : q * q ≤ x := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hqodd : q % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero h0
        have h2x := Nat.mod_eq_zero_of_dvd (h2q.trans hqd)
        omega
      · exact h1
    have hqmem : q ∈ ps := hp_cov q hqp hqodd (by omega)
    exact hnot.2 q hqmem hqsq hqd
  · intro hxp
    cases h : (segSieveLoop capK base ps (if base = 0 then 1 else 0)).testBit i with
    | false => rfl
    | true =>
      exfalso
      rcases hsl.mp h with h1 | ⟨p, hp, hpsq, hpd⟩
      · exact hxp.ne_one (hinit.mp h1)
      · have heq := (Nat.prime_dvd_prime_iff_eq (hp_ok p hp).1 hxp).mp hpd
        subst heq; have := hxp.two_le; nlinarith

-- 1024-bit SWAR parallel popcount (10 GMP ops per 1024-bit word)
private def repeatMask (pat width : ℕ) : ℕ → ℕ
  | 0 => pat
  | k + 1 => let x := repeatMask pat width k; x ||| (x <<< (width <<< k))

private def swarMask (j : ℕ) : ℕ :=
  repeatMask ((1 <<< (1 <<< j)) - 1) (1 <<< (j + 1)) (9 - j)

private def popStep (j w : ℕ) : ℕ :=
  let m := swarMask j
  (w &&& m) + ((w >>> (1 <<< j)) &&& m)

private def pop1024 (w : ℕ) : ℕ :=
  popStep 9 (popStep 8 (popStep 7 (popStep 6 (popStep 5
    (popStep 4 (popStep 3 (popStep 2 (popStep 1 (popStep 0 w)))))))))

private theorem testBit_repeatMask (pat width : ℕ) (hpat : pat < 2 ^ width) :
    ∀ (k x : ℕ), x < width * 2 ^ k →
      (repeatMask pat width k).testBit x = pat.testBit (x % width)
  | 0, x, hx => by simp only [pow_zero, mul_one] at hx; simp [repeatMask, Nat.mod_eq_of_lt hx]
  | k + 1, x, hx => by
    dsimp only [repeatMask]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.shiftLeft_eq]
    by_cases hlt : x < width * 2 ^ k
    · have hnot : ¬ (width * 2 ^ k ≤ x) := by omega
      rw [decide_eq_false hnot, Bool.false_and, Bool.or_false]
      exact testBit_repeatMask pat width hpat k x hlt
    · have hge : width * 2 ^ k ≤ x := by omega
      have hzero : (repeatMask pat width k).testBit x = false := by
        apply Nat.testBit_eq_false_of_lt
        have hbd : ∀ r : ℕ, repeatMask pat width r < 2 ^ (width * 2 ^ r) := by
          intro r; induction r with
          | zero => simpa [repeatMask] using hpat
          | succ r' ih =>
            simp only [repeatMask]
            apply Nat.or_lt_two_pow
            · exact lt_of_lt_of_le ih
                (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left width (Nat.pow_le_pow_right (by omega) (Nat.le_succ r'))))
            · rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
              have hmul : 2 ^ (width * 2 ^ r') * 2 ^ (width * 2 ^ r') =
                  2 ^ (width * 2 ^ (r' + 1)) := by rw [← pow_add, pow_succ]; congr 1; ring
              rw [← hmul]; exact Nat.mul_lt_mul_of_pos_right ih (pow_pos (by omega) _)
        exact lt_of_lt_of_le (hbd k) (Nat.pow_le_pow_right (by omega) hge)
      have hmod : (x - width * 2 ^ k) % width = x % width := by
        have : x = (x - width * 2 ^ k) + width * 2 ^ k := (Nat.sub_add_cancel hge).symm
        conv_rhs => rw [this, Nat.add_mul_mod_self_left]
      rw [hzero, Bool.false_or, decide_eq_true hge, Bool.true_and,
        testBit_repeatMask pat width hpat k (x - width * 2 ^ k) (by rw [pow_succ, mul_comm (2 ^ k) 2, ← mul_assoc, mul_comm width 2, mul_assoc, two_mul] at hx; omega),
        hmod]

private theorem testBit_swarMask {j x : ℕ} (hj : j ≤ 9) (hx : x < 1024) :
    (swarMask j).testBit x = decide (x % (2 ^ (j + 1)) < 2 ^ j) := by
  unfold swarMask
  have h1 : (1 <<< j) = 2 ^ j := by rw [Nat.shiftLeft_eq, one_mul]
  have h2 : (1 <<< (j + 1)) = 2 ^ (j + 1) := by rw [Nat.shiftLeft_eq, one_mul]
  have h3 : (1 <<< (2 ^ j)) = 2 ^ (2 ^ j) := by rw [Nat.shiftLeft_eq, one_mul]
  rw [h1, h2, h3]
  have hpat : 2 ^ (2 ^ j) - 1 < 2 ^ (2 ^ (j + 1)) := by
    have : 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ]; linarith [Nat.one_le_two_pow (n := j)]
    have hlt := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (le_of_lt this)
    have hp : 1 ≤ 2 ^ (2 ^ j) := Nat.one_le_two_pow
    omega
  have hmul : 2 ^ (j + 1) * 2 ^ (9 - j) = 1024 := by
    rw [← pow_add, show j + 1 + (9 - j) = 10 by omega]; norm_num
  rw [testBit_repeatMask _ _ hpat (9 - j) x (by rw [hmul]; exact hx),
    Nat.testBit_two_pow_sub_one]

private def LaneSum (s n : ℕ) (f : ℕ → ℕ) (w : ℕ) : Prop :=
  w = ∑ i ∈ range n, f i * 2 ^ (s * i) ∧ ∀ i < n, f i ≤ s

private theorem sum_lanes_lt {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℕ) :
    ∀ n : ℕ, (∀ i < n, f i < 2 ^ s) → ∑ i ∈ range n, f i * 2 ^ (s * i) < 2 ^ (s * n)
  | 0, _ => by simp
  | n + 1, hf => by
    rw [sum_range_succ]
    have ih := sum_lanes_lt hs f n (fun i hi => hf i (by omega))
    have hfn : f n + 1 ≤ 2 ^ s := hf n (by omega)
    have hmul := Nat.mul_le_mul_right (2 ^ (s * n)) hfn
    have hpow : 2 ^ s * 2 ^ (s * n) = 2 ^ (s * (n + 1)) := by rw [← pow_add]; congr 1; ring
    nlinarith

private theorem testBit_laneSum {s n : ℕ} (hs : 1 ≤ s) {f : ℕ → ℕ} {w : ℕ}
    (hf : ∀ i < n, f i < 2 ^ s) (hw : w = ∑ i ∈ range n, f i * 2 ^ (s * i))
    {x : ℕ} (hx : x < s * n) :
    w.testBit x = (f (x / s)).testBit (x % s) := by
  set q := x / s
  set r := x % s
  have hqn : q < n := Nat.div_lt_of_lt_mul hx
  have hrs : r < s := Nat.mod_lt x (by omega)
  have hxr : x = s * q + r := (Nat.div_add_mod x s).symm
  have hsplit : w = (∑ i ∈ range q, f i * 2 ^ (s * i)) +
      (f q + (∑ j ∈ range (n - (q + 1)), f (q + 1 + j) * 2 ^ (s * j)) * 2 ^ s) * 2 ^ (s * q) := by
    rw [hw]
    have hn : n = q + 1 + (n - (q + 1)) := by omega
    conv_lhs => rw [hn, sum_range_add, sum_range_succ]
    rw [add_assoc]; congr 1; rw [add_mul, mul_assoc, ← pow_add, sum_mul]
    congr 1; refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add]; congr 1; ring
  have hlo := sum_lanes_lt hs f q (fun i hi => hf i (by omega))
  have hdiv : w / 2 ^ (s * q) =
      f q + (∑ j ∈ range (n - (q + 1)), f (q + 1 + j) * 2 ^ (s * j)) * 2 ^ s := by
    rw [hsplit, Nat.add_mul_div_right _ _ (pow_pos (by omega) _), Nat.div_eq_of_lt hlo, zero_add]
  have htb : w.testBit (s * q + r) = (w / 2 ^ (s * q)).testBit r := by
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      pow_add, Nat.div_div_eq_div_mul]
  rw [hxr, htb, hdiv]
  have hmod2 : (f q + (∑ j ∈ range (n - (q + 1)), f (q + 1 + j) * 2 ^ (s * j)) * 2 ^ s) / 2 ^ r % 2 =
      f q / 2 ^ r % 2 := by
    have hsr : 2 ^ s = 2 ^ (s - r) * 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hrs)]
    rw [hsr, ← mul_assoc, Nat.add_mul_div_right _ _ (pow_pos (by omega) _)]
    have h2dvd : 2 ∣ 2 ^ (s - r) := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := h2dvd
    rw [ht, ← mul_assoc, show _ * 2 * t = (_ * t) * 2 by ring, Nat.add_mul_mod_self_right]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hmod2]

private theorem popStep_spec {j : ℕ} (hj : j ≤ 9) {f : ℕ → ℕ} {w : ℕ}
    (hL : LaneSum (2 ^ j) (2 ^ (10 - j)) f w) :
    LaneSum (2 ^ (j + 1)) (2 ^ (10 - (j + 1))) (fun i => f (2 * i) + f (2 * i + 1)) (popStep j w) := by
  set s := 2 ^ j
  set m := 2 ^ (10 - (j + 1))
  have hs1 : 1 ≤ s := Nat.one_le_two_pow
  have h2s : 2 * s = 2 ^ (j + 1) := by dsimp only [s]; rw [pow_succ']
  have h2m : 2 * m = 2 ^ (10 - j) := by
    dsimp only [m]; rw [← pow_succ', show 10 - (j + 1) + 1 = 10 - j by omega]
  have hsm : s * (2 * m) = 1024 := by
    rw [h2m]; dsimp only [s]; rw [← pow_add, show j + (10 - j) = 10 by omega]; norm_num
  have h2sm : 2 ^ (j + 1) * m = 1024 := by rw [← h2s]; linarith
  have hflt : ∀ i < 2 * m, f i < 2 ^ s := fun i hi =>
    lt_of_le_of_lt (hL.2 i (by rwa [← h2m])) Nat.lt_two_pow_self
  have hflt2 : ∀ i < m, f (2 * i) + f (2 * i + 1) ≤ 2 ^ (j + 1) := fun i hi => by
    have a := hL.2 (2 * i) (by rw [← h2m]; omega)
    have b := hL.2 (2 * i + 1) (by rw [← h2m]; omega)
    rw [← h2s]; omega
  have hwlt : w < 2 ^ 1024 := by
    rw [hL.1, ← h2m, ← hsm]; exact sum_lanes_lt hs1 f (2 * m) hflt
  let ev := ∑ i ∈ range m, f (2 * i) * 2 ^ (2 ^ (j + 1) * i)
  let od := ∑ i ∈ range m, f (2 * i + 1) * 2 ^ (2 ^ (j + 1) * i)
  have hev_f : ∀ i < m, f (2 * i) < 2 ^ (2 ^ (j + 1)) := fun i hi =>
    lt_of_lt_of_le (hflt (2 * i) (by omega)) (Nat.pow_le_pow_right (by omega) (by rw [← h2s]; omega))
  have hod_f : ∀ i < m, f (2 * i + 1) < 2 ^ (2 ^ (j + 1)) := fun i hi =>
    lt_of_lt_of_le (hflt (2 * i + 1) (by omega)) (Nat.pow_le_pow_right (by omega) (by rw [← h2s]; omega))
  have hev_lt : ev < 2 ^ 1024 := by rw [← h2sm]; exact sum_lanes_lt (by omega) _ m hev_f
  have hod_lt : od < 2 ^ 1024 := by rw [← h2sm]; exact sum_lanes_lt (by omega) _ m hod_f
  have hev_eq : w &&& swarMask j = ev := by
    apply Nat.eq_of_testBit_eq; intro x
    by_cases hx : x < 1024
    · rw [Nat.testBit_and, testBit_swarMask hj hx,
        testBit_laneSum hs1 hflt (by rw [h2m]; exact hL.1) (by rw [hsm]; exact hx),
        testBit_laneSum (s := 2 ^ (j + 1)) (n := m) (by omega) hev_f rfl (by rw [h2sm]; exact hx)]
      by_cases hr : x % 2 ^ (j + 1) < s
      · rw [decide_eq_true hr, Bool.and_true]
        have hdm := Nat.div_add_mod x (2 * s); rw [← h2s] at hr ⊢
        have h1 : x = s * (2 * (x / (2 * s))) + x % (2 * s) := by linarith
        have hq : x / s = 2 * (x / (2 * s)) := by
          conv_lhs => rw [h1, Nat.mul_add_div hs1, Nat.div_eq_of_lt hr, add_zero]
        have hrm : x % s = x % (2 * s) := by
          conv_lhs => rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        rw [hq, hrm]
      · rw [decide_eq_false hr, Bool.and_false]; symm
        apply Nat.testBit_eq_false_of_lt
        have hqm : x / 2 ^ (j + 1) < m :=
          Nat.div_lt_of_lt_mul (by rw [h2sm]; exact hx)
        exact lt_of_lt_of_le (hflt (2 * (x / 2 ^ (j + 1))) (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.testBit_and,
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hwlt (Nat.pow_le_pow_right (by omega) (by omega))),
        Bool.false_and]; symm
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hev_lt (Nat.pow_le_pow_right (by omega) (by omega)))
  have hod_eq : (w >>> (1 <<< j)) &&& swarMask j = od := by
    apply Nat.eq_of_testBit_eq; intro x
    rw [show 1 <<< j = s by rw [Nat.shiftLeft_eq, one_mul]]
    by_cases hx : x < 1024
    · rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_swarMask hj hx,
        testBit_laneSum (s := 2 ^ (j + 1)) (n := m) (by omega) hod_f rfl (by rw [h2sm]; exact hx)]
      by_cases hr : x % 2 ^ (j + 1) < s
      · rw [decide_eq_true hr, Bool.and_true]
        have hqm : x / 2 ^ (j + 1) < m :=
          Nat.div_lt_of_lt_mul (by rw [h2sm]; exact hx)
        have hxs : s + x < 1024 := by
          have := Nat.div_add_mod x (2 ^ (j + 1)); nlinarith
        rw [testBit_laneSum hs1 hflt (by rw [h2m]; exact hL.1) (by rw [hsm]; exact hxs)]
        have hdm := Nat.div_add_mod x (2 * s); rw [← h2s] at hr ⊢
        have h1 : x = s * (2 * (x / (2 * s))) + x % (2 * s) := by linarith
        have hq : (s + x) / s = 2 * (x / (2 * s)) + 1 := by
          rw [Nat.add_div_left x hs1]
          conv_lhs => rw [h1, Nat.mul_add_div hs1, Nat.div_eq_of_lt hr, add_zero]
        have hrm : (s + x) % s = x % (2 * s) := by
          rw [Nat.add_mod_left]
          conv_lhs => rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        rw [hq, hrm]
      · rw [decide_eq_false hr, Bool.and_false]; symm
        apply Nat.testBit_eq_false_of_lt
        have hqm : x / 2 ^ (j + 1) < m :=
          Nat.div_lt_of_lt_mul (by rw [h2sm]; exact hx)
        exact lt_of_lt_of_le (hflt (2 * (x / 2 ^ (j + 1)) + 1) (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hwlt (Nat.pow_le_pow_right (by omega) (by omega))),
        Bool.false_and]; symm
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hod_lt (Nat.pow_le_pow_right (by omega) (by omega)))
  refine ⟨?_, hflt2⟩
  unfold popStep; dsimp only; rw [hev_eq, hod_eq]; dsimp only [ev, od]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => by ring

private theorem sum_pair_fold (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) = ∑ i ∈ range (2 * m), f i := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, add_assoc]

private theorem pop1024_spec {w : ℕ} (hw : w < 2 ^ 1024) :
    pop1024 w = ∑ i ∈ range 1024, if w.testBit i then 1 else 0 := by
  let f0 : ℕ → ℕ := fun i => if w.testBit i then 1 else 0
  have h0 : LaneSum (2 ^ 0) (2 ^ 10) f0 w := by
    refine ⟨?_, fun i _ => by dsimp only [f0]; split_ifs <;> omega⟩
    apply Nat.eq_of_testBit_eq; intro x
    by_cases hx : x < 1024
    · change w.testBit x = (∑ i ∈ range 1024, f0 i * 2 ^ (1 * i)).testBit x
      rw [testBit_laneSum (s := 1) (n := 1024) le_rfl
        (fun i _ => by change (if w.testBit i then 1 else 0) < 2; split_ifs <;> omega) rfl (by omega)]
      simp only [Nat.div_one, Nat.mod_one, f0]; cases w.testBit x <;> decide
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)))]
      symm; apply Nat.testBit_eq_false_of_lt
      have := sum_lanes_lt (s := 1) le_rfl f0 1024 (fun i _ => by dsimp only [f0]; split_ifs <;> omega)
      exact lt_of_lt_of_le (by simpa using this) (Nat.pow_le_pow_right (by omega) (by omega))
  let fold : ℕ → (ℕ → ℕ) → ℕ → ℕ := Nat.rec (fun f => f) (fun _ ih f i => ih f (2 * i) + ih f (2 * i + 1))
  have hsum_fold : ∀ (k : ℕ) (m : ℕ),
      ∑ i ∈ range m, fold k f0 i = ∑ i ∈ range (2 ^ k * m), f0 i := by
    intro k; induction k with
    | zero => intro m; simp [fold]
    | succ k' ih =>
      intro m
      change ∑ i ∈ range m, (fold k' f0 (2 * i) + fold k' f0 (2 * i + 1)) = _
      rw [sum_pair_fold, ih, pow_succ, mul_assoc]
  have h1 : LaneSum (2 ^ 1) (2 ^ 9) (fold 1 f0) (popStep 0 w) := popStep_spec (j := 0) (by omega) h0
  have h2 : LaneSum (2 ^ 2) (2 ^ 8) (fold 2 f0) (popStep 1 _) := popStep_spec (j := 1) (by omega) h1
  have h3 : LaneSum (2 ^ 3) (2 ^ 7) (fold 3 f0) (popStep 2 _) := popStep_spec (j := 2) (by omega) h2
  have h4 : LaneSum (2 ^ 4) (2 ^ 6) (fold 4 f0) (popStep 3 _) := popStep_spec (j := 3) (by omega) h3
  have h5 : LaneSum (2 ^ 5) (2 ^ 5) (fold 5 f0) (popStep 4 _) := popStep_spec (j := 4) (by omega) h4
  have h6 : LaneSum (2 ^ 6) (2 ^ 4) (fold 6 f0) (popStep 5 _) := popStep_spec (j := 5) (by omega) h5
  have h7 : LaneSum (2 ^ 7) (2 ^ 3) (fold 7 f0) (popStep 6 _) := popStep_spec (j := 6) (by omega) h6
  have h8 : LaneSum (2 ^ 8) (2 ^ 2) (fold 8 f0) (popStep 7 _) := popStep_spec (j := 7) (by omega) h7
  have h9 : LaneSum (2 ^ 9) (2 ^ 1) (fold 9 f0) (popStep 8 _) := popStep_spec (j := 8) (by omega) h8
  have h10 : LaneSum (2 ^ 10) (2 ^ 0) (fold 10 f0) (popStep 9 _) := popStep_spec (j := 9) (by omega) h9
  have heq : pop1024 w = fold 10 f0 0 := by
    have := h10.1
    simp only [pow_zero, sum_range_one, mul_zero, mul_one] at this
    exact this
  rw [heq, ← sum_range_one (fold 10 f0), hsum_fold 10 1]
  rfl

private theorem pop1024_prefix {word off : ℕ} (hw : word < 2 ^ 1024) (hoff : off ≤ 1024) :
    pop1024 (word &&& ((1 <<< off) - 1)) = ∑ r ∈ range off, if word.testBit r then 1 else 0 := by
  have hlt : word &&& ((1 <<< off) - 1) < 2 ^ 1024 :=
    lt_of_le_of_lt Nat.and_le_left hw
  rw [pop1024_spec hlt]
  have htb : ∀ r : ℕ, (word &&& ((1 <<< off) - 1)).testBit r =
      (word.testBit r && decide (r < off)) := by
    intro r
    rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  simp_rw [htb]
  rw [← sum_range_add_sum_Ico _ hoff]
  have h1 : ∑ r ∈ range off, (if (word.testBit r && decide (r < off)) = true then 1 else 0) =
      ∑ r ∈ range off, (if word.testBit r = true then 1 else 0) := by
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    simp [decide_eq_true hr]
  have h2 : ∑ r ∈ Ico off 1024, (if (word.testBit r && decide (r < off)) = true then 1 else 0) = 0 := by
    refine sum_eq_zero fun r hr => ?_
    rw [mem_Ico] at hr
    simp [decide_eq_false (by omega : ¬ r < off)]
  rw [h1, h2, add_zero]

-- Exact Nat.count Nat.Prime relation with odd sieve bits
private theorem count_prime_two_mul_step (j : ℕ) :
    Nat.count Nat.Prime (2 * (j + 1)) =
      Nat.count Nat.Prime (2 * j) + (if j = 1 then 1 else 0) +
        (if (2 * j + 1).Prime then 1 else 0) := by
  rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.count_succ, Nat.count_succ]
  have hev : (2 * j).Prime ↔ j = 1 := by
    constructor
    · intro hp
      rcases Nat.prime_mul_iff.mp hp with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (by decide)
    · rintro rfl; exact Nat.prime_two
  simp [hev]

private theorem count_prime_two_mul_range (base : ℕ) :
    ∀ t : ℕ,
      Nat.count Nat.Prime (2 * (base + t)) =
        Nat.count Nat.Prime (2 * base) +
          (if base ≤ 1 ∧ 1 < base + t then 1 else 0) +
          ∑ i ∈ range t, if (2 * (base + i) + 1).Prime then 1 else 0
  | 0 => by simp
  | t + 1 => by
    rw [show base + (t + 1) = (base + t) + 1 by omega,
      count_prime_two_mul_step (base + t),
      count_prime_two_mul_range base t, sum_range_succ]
    split_ifs <;> omega

private theorem primeCounting_odd_prime {j : ℕ} (hj : 2 ≤ j) (hp : (2 * j + 1).Prime) :
    Nat.primeCounting (2 * j + 1) = Nat.count Nat.Prime (2 * j) + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting',
    show (2 * j + 1) + 1 = 2 * (j + 1) by omega,
    count_prime_two_mul_step j]
  simp [show j ≠ 1 by omega, hp]



private theorem prime_of_primeCounting {q m : ℕ} (hq : q.Prime) (hm : Nat.primeCounting q = m) :
    0 < m ∧ prime m = q := by
  have hcnt : Nat.count Nat.Prime q + 1 = m := by
    rw [← hm, Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos hq]
  refine ⟨by omega, ?_⟩
  unfold prime
  rw [show m - 1 = Nat.count Nat.Prime q by omega]
  exact Nat.nth_count hq

private lemma and_mask1024_lt (x : ℕ) : x &&& mask1024 < 2 ^ 1024 := by
  unfold mask1024
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))

-- Prime tables (odd primes < 3251; 3251^2 = 10,569,001 > 10,485,760)
private def primesLt59 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53
]
private def oddPrimes : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
  61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
  139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
  229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
  317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
  521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
  619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727,
  733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
  839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947,
  953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051,
  1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171,
  1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289,
  1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
  1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523,
  1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621,
  1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753,
  1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879,
  1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011,
  2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131,
  2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269,
  2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381,
  2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521,
  2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659,
  2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749,
  2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879,
  2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019,
  3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169,
  3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229
]

private theorem oddPrimes_odd_prime : ∀ p ∈ oddPrimes, p.Prime ∧ p % 2 = 1 := by
  have hmem : ∀ q < 59, q.Prime → q ∈ primesLt59 := by decide +kernel
  have hchk : oddPrimes.all (fun p => 3 ≤ p && p < 3481 && p % 2 == 1 &&
      primesLt59.all (fun q => if q * q ≤ p then p % q != 0 else true)) = true := by
    decide +kernel
  intro p hp
  have h1 := List.all_eq_true.mp hchk p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  refine ⟨?_, h1.1.2⟩
  by_contra hnp
  set q := p.minFac
  have hqp := Nat.minFac_prime (by omega : p ≠ 1)
  have hqsq : q * q ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have h2 := List.all_eq_true.mp h1.2 q
    (hmem q (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega) hqp)
  rw [if_pos hqsq] at h2
  simp only [bne_iff_ne, ne_eq] at h2
  exact h2 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

private theorem oddPrimes_complete : ∀ p, p.Prime → p % 2 = 1 → p < 3251 → p ∈ oddPrimes := by
  have hpr : ∀ q ∈ primesLt59, q.Prime := by decide +kernel
  have hchk : (List.range 3251).all (fun p =>
      if 3 ≤ p && p % 2 == 1 &&
          primesLt59.all (fun q => if q * q ≤ p then p % q != 0 else true)
      then oddPrimes.elem p else true) = true := by
    decide +kernel
  intro p hpp hodd hlt
  have h1 := List.all_eq_true.mp hchk p (List.mem_range.mpr hlt)
  have hcond : (3 ≤ p && p % 2 == 1 &&
      primesLt59.all (fun q => if q * q ≤ p then p % q != 0 else true)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
    refine ⟨⟨by have := hpp.two_le; omega, hodd⟩, fun q hq => ?_⟩
    split_ifs with hsq
    · simp only [bne_iff_ne, ne_eq]
      intro hm
      have heq := (Nat.prime_dvd_prime_iff_eq (hpr q hq) hpp).mp (Nat.dvd_of_mod_eq_zero hm)
      subst heq; have h2 := hpp.two_le; have := Nat.mul_le_mul_left q h2; omega
    · rfl
  rw [if_pos hcond] at h1
  exact List.mem_of_elem_eq_true h1

-- Packed 13-bit table of prime 1 .. prime 800
private def pnGet (pt n : ℕ) : ℕ := (pt >>> (n * 13)) &&& 8191

private def pnTblLit : ℕ := 0x17f5bf9dfa6fc37d5be5df26f7f7b9bd9de96f3f79bbcade36ef7777bb1dd76e83733b93dc8ee1f709b7cdbdeddb6ebb72db86db76d9b69db3ed876bdb5adabed5369fb4bda4eceb66fb36d9a6cab64fb22d8f6c73633b12d86ec33615b09d83ec13607afbd75eb9b5c5ae0d6eeb6b59bacbd646b1f583abfd5f6ad7567ab2d57ea93543aa0d4f6a6f52ba94d496a3f517a88d42ea0b4e7a71d3569974bda5bd2c694349fa4cd2368eb471a37d1ae8b344da22d0ee86742fa10d06e7ff3f99f9cfb67d73df9eccf567873bb9d7ce7e73b3939c8ce2e70f3819bdcdb66d33679aecd5e69f3499a2cd0e66f32d993cc6661b30797ecb7e5a32cd960cafe5732b5959cabe52f28f93ec9e64e727192fc94e48f24191bc8c6457229911c87e43b20d8fdc7d63df1e78ebc74638b1c38d5c69e34b1a18cdc6363071818b7c5a62c715f8acc51e28b139896c49e22b10b882c3f61e70f1873c3261830bb858c2be14b0a384ec24e123087842c1ee0f3073834c14607f03d81cc0ae04b02180fc03e006ffd7fdbfbdfd2fd97e9bf45f76fb57d9beb5f4efa37d0be55efef6b7b3bd6deb2f537a7bd35e8ef43798bca5e4af17786bc2de0eef9777bbb5db6ed5768bb0dd72eb7758ba6dd2ae8f743b9f5ceae71735b975cb2e57725b8edc6ae2f713b885c3ae17704b7fdbfadf36f3b795bb6dd56e9b735b92dc76deb6ddb56da36c6b62db0ed856c0b5e5ad2d556a7b4fda7ad2d695b485a3ed13687b40da02cfb67bb3c59d6ce5671b31d976cb965ab2cd93ac95648b225906c77639b1b58c2c5f62db105862c2f612b045816c075fdafd57d2be15eeaf3d796bc35dcaedd736b995c9ae35712b7b5b7ad956bab575a8ad1d67eb2d594ac8d636b15588ac0d5e6af1576ab9d5caad9567ab0557aab5555aaa553ea9954baa4d516a85540a9fd4f6a75537a99d4c6a6152ba92547aa39518a88543ea134fea7dd3ea9ef4f5a78d3b29c74d6a6a534699b4c7a62530a9774b8a5ad2be9594aaa53d29a9494a1a4d525e92b492a48d23a907482a3e51ea8ef474a3851ba8db465a30d17e8bd456a29513e89b441a1c50d285f42ea1650a6851420a0fd066829413a08d042815407a014fee7ed3f59f84fb67d33e79f34f927c33dd9ed4f3e79d3c69e2cef27733b69d84eae7553a89d3ce9674539b9c9ce3e7133849bf4df66f73789b7cdb26d33669b14d766b93569a8cd4269d3429a0ccfe679332996ccaa6533269924c8e64131e98bcc5662330f985cc2260d30397ecbe65e72ed9754ba25cf2e59724b7e5b32d696acb4e59f2cc9654b2658f2c095dcaca55d2ab9544a5e529293946ca2e515288942ca1250327f93f49d64e126a933c99a4c726092f49624a9251927492648b24091fc8d246322e915489e449222910c87e42d2139094836419207902480e3fd1fd8fd47e23e51ef8f5c7a23cb1e38ee47663ad1d48e8472e38f1c58ddc6e63711b68d7c6b63591aa8d1c67a33b19b8cd465632918e8c4c60a30117c8bd45de2e71718b745ae2cf1628af45662ab1528a8452a2931468a1c50628113b89ac4d226512f89644ae251125890447623911988b444621d10588243fa1f70f987ac3ce1df0e9873c39a1c90e086ec36e1b10d786943461990c8863430a17f0bd85d42de1670b085742b61510a584f4272137099849423611908a843c21a10708083ec1e20ef07483941c60df069831c18a0c105f82d41660ad053828c13a09704a822c11208303f81c40da06b03381940c2059029813c09204702180f407603501780ac05202500f807402e0130088034016007002800c004000

private def isP800 (x : ℕ) : Bool :=
  decide (2 ≤ x) && decide (x < 6200) &&
    (List.range 80).all (fun q => if 2 ≤ q && q * q ≤ x then x % q != 0 else true)

private theorem isP800_iff {x : ℕ} (hx : x < 6200) : isP800 x = true ↔ x.Prime := by
  unfold isP800
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hx2, _⟩, hall⟩
    by_contra hnp
    set q := x.minFac
    have hqp := Nat.minFac_prime (by omega : x ≠ 1)
    have hqsq : q * q ≤ x := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hq80 : q < 80 := by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega
    have h := hall q hq80
    rw [if_pos ⟨hqp.two_le, hqsq⟩] at h
    simp only [bne_iff_ne, ne_eq] at h
    exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))
  · intro hxp
    refine ⟨⟨hxp.two_le, hx⟩, fun q _ => ?_⟩
    split_ifs with hq
    · simp only [bne_iff_ne, ne_eq]; intro hm
      rcases hxp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hm) with h1 | heq
      · omega
      · subst heq; have h2 := hxp.two_le; have := Nat.mul_le_mul_left q h2; omega
    · rfl

private def scanPn (pt : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, cnt => cnt == 800
  | rem + 1, x, cnt =>
    if isP800 x then
      let cnt' := cnt + 1
      (pnGet pt cnt' == x) && scanPn pt rem (x + 1) cnt'
    else scanPn pt rem (x + 1) cnt

private theorem scanPn_sound (pt : ℕ) (rem : ℕ) :
    ∀ x cnt, x + rem ≤ 6200 → cnt = Nat.count Nat.Prime x →
      scanPn pt rem x cnt = true →
      ∀ n, cnt < n → n ≤ 800 → pnGet pt n = prime n := by
  induction rem with
  | zero =>
    intro x cnt _ _ hok n hn1 hn2
    simp only [scanPn, beq_iff_eq] at hok; omega
  | succ r ih =>
    intro x cnt hbd hcnt hok n hn1 hn2
    have hstep : scanPn pt (r + 1) x cnt =
        if isP800 x then
          (pnGet pt (cnt + 1) == x) && scanPn pt r (x + 1) (cnt + 1)
        else scanPn pt r (x + 1) cnt := rfl
    rw [hstep] at hok
    by_cases hp : isP800 x = true
    · rw [if_pos hp, Bool.and_eq_true, beq_iff_eq] at hok
      have hxp : x.Prime := (isP800_iff (by omega)).mp hp
      have hcnt' : cnt + 1 = Nat.count Nat.Prime (x + 1) := by
        rw [Nat.count_succ, if_pos hxp, hcnt]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn1) with rfl | hgt
      · rw [hok.1]
        have hpc : Nat.primeCounting x = cnt + 1 := by
          rw [Nat.primeCounting, Nat.primeCounting', ← hcnt']
        exact (prime_of_primeCounting hxp hpc).2.symm
      · exact ih (x + 1) (cnt + 1) (by omega) hcnt' hok.2 n hgt hn2
    · rw [if_neg hp] at hok
      have hnp : ¬ x.Prime := fun h => hp ((isP800_iff (by omega)).mpr h)
      have hcnt' : cnt = Nat.count Nat.Prime (x + 1) := by
        rw [Nat.count_succ, if_neg hnp, hcnt, add_zero]
      exact ih (x + 1) cnt (by omega) hcnt' hok n hn1 hn2

private theorem pnTbl_ok : scanPn pnTblLit 6134 0 0 = true := by decide +kernel

private lemma hpnTblLit : ∀ n, 1 ≤ n → n ≤ 800 → pnGet pnTblLit n = prime n :=
  fun n hn1 hn2 => scanPn_sound pnTblLit 6134 0 0 (by decide) (by decide) pnTbl_ok n (by omega) hn2

-- Per-word witness checker & segment scanner
private def checkWordWits (pt base word baseI cnt : ℕ) : List (ℕ × ℕ) → Bool × List (ℕ × ℕ)
  | [] => (true, [])
  | (i, n) :: rest =>
    if i < baseI + 1024 then
      let off := i - baseI
      let q := 2 * (base + i) + 1
      let m := cnt + pop1024 (word &&& ((1 <<< off) - 1)) + 1
      let pn := pnGet pt n
      if decide (baseI ≤ i) && decide (2 ≤ base + i) && decide (1 ≤ n) && decide (n ≤ 800) &&
          word.testBit off && ((q * q + pn * pn) % (m + n) == 0) then
        checkWordWits pt base word baseI cnt rest
      else (false, [])
    else (true, (i, n) :: rest)

private theorem checkWordWits_sound (pt base mask word baseI cnt c0 : ℕ)
    (hpt : ∀ n, 1 ≤ n → n ≤ 800 → pnGet pt n = prime n)
    (hmask : ∀ x < K, mask.testBit x = true ↔ (2 * (base + x) + 1).Prime)
    (hbaseI : baseI + 1024 ≤ K)
    (hw_lt : word < 2 ^ 1024)
    (hw_tb : ∀ r < 1024, word.testBit r = mask.testBit (baseI + r))
    (hcnt : cnt = c0 + ∑ j ∈ range baseI, if mask.testBit j then 1 else 0)
    (hc0 : ∀ i, 2 ≤ base + i → i < K →
      Nat.count Nat.Prime (2 * (base + i)) = c0 + ∑ j ∈ range i, if mask.testBit j then 1 else 0) :
    ∀ ws : List (ℕ × ℕ),
      (checkWordWits pt base word baseI cnt ws).1 = true →
      ∀ p ∈ ws, p ∈ (checkWordWits pt base word baseI cnt ws).2 ∨
        ∃ m, 0 < m ∧ m + p.2 ∣ prime m ^ 2 + prime p.2 ^ 2
  | [], _, _, hm => absurd hm (by simp)
  | (i, n) :: rest, hok, pr, hx => by
    unfold checkWordWits at hok ⊢
    by_cases hlt : i < baseI + 1024
    · rw [if_pos hlt] at hok ⊢
      dsimp only at hok ⊢
      set off := i - baseI
      set q := 2 * (base + i) + 1
      set m := cnt + pop1024 (word &&& ((1 <<< off) - 1)) + 1
      set pn := pnGet pt n
      by_cases hg : (decide (baseI ≤ i) && decide (2 ≤ base + i) && decide (1 ≤ n) &&
          decide (n ≤ 800) && word.testBit off && ((q * q + pn * pn) % (m + n) == 0)) = true
      · rw [if_pos hg] at hok ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
        obtain ⟨⟨⟨⟨⟨hbi, h2⟩, hn1⟩, hn800⟩, hwt⟩, hmod⟩ := hg
        rcases List.mem_cons.mp hx with hpr | hx'
        · right; rw [hpr]; dsimp only
          have hoff : off < 1024 := by omega
          have hiK : i < K := by omega
          have hmt : mask.testBit i = true := by
            have := hw_tb off hoff
            rw [show baseI + off = i by omega] at this
            rw [← this, hwt]
          have hqp : q.Prime := (hmask i hiK).mp hmt
          have hpop : pop1024 (word &&& ((1 <<< off) - 1)) =
              ∑ r ∈ range off, if mask.testBit (baseI + r) then 1 else 0 := by
            rw [pop1024_prefix hw_lt (by omega)]
            refine sum_congr rfl fun r hr => ?_
            rw [mem_range] at hr
            rw [hw_tb r (by omega)]
          have hsum_eq : (∑ j ∈ range baseI, if mask.testBit j then 1 else 0) +
              (∑ r ∈ range off, if mask.testBit (baseI + r) then 1 else 0) =
              ∑ j ∈ range i, if mask.testBit j then 1 else 0 := by
            rw [show i = baseI + off by omega, sum_range_add]
          have hm_eq : Nat.primeCounting q = m := by
            rw [primeCounting_odd_prime h2 hqp, hc0 i h2 hiK]
            dsimp only [m]; rw [hcnt, hpop]; congr 1; rw [add_assoc, hsum_eq]
          have ⟨hm_pos, hpm⟩ := prime_of_primeCounting hqp hm_eq
          have hpn : pn = prime n := hpt n hn1 hn800
          refine ⟨m, hm_pos, ?_⟩
          rw [hpm, ← hpn, sq, sq]
          exact Nat.dvd_of_mod_eq_zero hmod
        · exact checkWordWits_sound pt base mask word baseI cnt c0
            hpt hmask hbaseI hw_lt hw_tb hcnt hc0 rest hok pr hx'
      · rw [if_neg hg] at hok; simp at hok
    · rw [if_neg hlt] at hok ⊢
      left; exact hx

private def scanWords (pt base : ℕ) : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool × ℕ
  | 0, _, _, cnt, ws => (ws.isEmpty, cnt)
  | r + 1, remMask, wIdx, cnt, ws =>
    let word := remMask &&& mask1024
    let res := checkWordWits pt base word (wIdx * 1024) cnt ws
    if res.1 then
      scanWords pt base r (remMask >>> 1024) (wIdx + 1) (cnt + pop1024 word) res.2
    else (false, 0)

private theorem scanWords_sound (pt base mask c0 : ℕ)
    (hpt : ∀ n, 1 ≤ n → n ≤ 800 → pnGet pt n = prime n)
    (hmask : ∀ x < K, mask.testBit x = true ↔ (2 * (base + x) + 1).Prime)
    (hc0 : ∀ i, 2 ≤ base + i → i ≤ K →
      Nat.count Nat.Prime (2 * (base + i)) = c0 + ∑ j ∈ range i, if mask.testBit j then 1 else 0)
    (wRem : ℕ) :
    ∀ (remMask wIdx cnt : ℕ) (ws : List (ℕ × ℕ)),
      (wIdx + wRem) * 1024 ≤ K →
      (∀ t, remMask.testBit t = mask.testBit (wIdx * 1024 + t)) →
      (cnt = c0 + ∑ j ∈ range (wIdx * 1024), if mask.testBit j then 1 else 0) →
      (scanWords pt base wRem remMask wIdx cnt ws).1 = true →
      ((scanWords pt base wRem remMask wIdx cnt ws).2 =
        c0 + ∑ j ∈ range ((wIdx + wRem) * 1024), if mask.testBit j then 1 else 0) ∧
      (∀ p ∈ ws, ∃ m, 0 < m ∧ m + p.2 ∣ prime m ^ 2 + prime p.2 ^ 2) := by
  induction wRem with
  | zero =>
    intro remMask wIdx cnt ws _ _ hcnt hok
    simp only [scanWords] at hok ⊢
    cases ws with
    | nil => exact ⟨by simpa using hcnt, fun _ hm => absurd hm (by simp)⟩
    | cons _ _ => simp [List.isEmpty] at hok
  | succ r ih =>
    intro remMask wIdx cnt ws hbd hrem hcnt hok
    have hstep : scanWords pt base (r + 1) remMask wIdx cnt ws =
        let word := remMask &&& mask1024
        let res := checkWordWits pt base word (wIdx * 1024) cnt ws
        if res.1 then
          scanWords pt base r (remMask >>> 1024) (wIdx + 1) (cnt + pop1024 word) res.2
        else (false, 0) := rfl
    rw [hstep] at hok ⊢
    dsimp only at hok ⊢
    set word := remMask &&& mask1024
    set res := checkWordWits pt base word (wIdx * 1024) cnt ws
    by_cases hr1 : res.1 = true
    · rw [if_pos hr1] at hok ⊢
      have hbaseI : wIdx * 1024 + 1024 ≤ K := by
        have h1 : wIdx + 1 ≤ wIdx + (r + 1) := Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le r)) wIdx
        have h2 : (wIdx + 1) * 1024 ≤ (wIdx + (r + 1)) * 1024 := Nat.mul_le_mul_right 1024 h1
        rw [add_mul, one_mul] at h2
        exact le_trans h2 hbd
      have hw_lt : word < 2 ^ 1024 := and_mask1024_lt remMask
      have hw_tb : ∀ t < 1024, word.testBit t = mask.testBit (wIdx * 1024 + t) := by
        intro t ht
        dsimp only [word]
        rw [Nat.testBit_and, testBit_mask1024, decide_eq_true ht, Bool.and_true, hrem t]
      have hrem' : ∀ t, (remMask >>> 1024).testBit t = mask.testBit ((wIdx + 1) * 1024 + t) := by
        intro t
        rw [Nat.testBit_shiftRight, hrem (1024 + t)]
        exact congrArg mask.testBit (by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc])
      have hpop : pop1024 word = ∑ t ∈ range 1024, if mask.testBit (wIdx * 1024 + t) then 1 else 0 := by
        rw [pop1024_spec hw_lt]
        refine sum_congr rfl fun t ht => ?_
        rw [mem_range] at ht
        rw [hw_tb t ht]
      have hcnt' : cnt + pop1024 word =
          c0 + ∑ j ∈ range ((wIdx + 1) * 1024), if mask.testBit j then 1 else 0 := by
        rw [hcnt, hpop, add_assoc, add_mul, one_mul, sum_range_add]
      have hidx_eq : wIdx + 1 + r = wIdx + (r + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 r]
      have hbd' : (wIdx + 1 + r) * 1024 ≤ K := by rw [hidx_eq]; exact hbd
      have ⟨hfin, hrest⟩ := ih (remMask >>> 1024) (wIdx + 1) (cnt + pop1024 word) res.2 hbd' hrem' hcnt' hok
      refine ⟨by rwa [hidx_eq] at hfin, fun p hp => ?_⟩
      rcases checkWordWits_sound pt base mask word (wIdx * 1024) cnt c0
          hpt hmask hbaseI hw_lt hw_tb hcnt (fun j hj hjk => hc0 j hj hjk.le) ws hr1 p hp with hmem | hgood
      · exact hrest p hmem
      · exact hgood
    · rw [if_neg hr1] at hok; simp at hok

private def checkSeg (ps : List ℕ) (pt base cIn cOut : ℕ) (ws : List (ℕ × ℕ)) : Bool :=
  let m := segMask ps base
  let r := scanWords pt base 256 m 0 cIn ws
  r.1 && (r.2 == cOut)

private theorem checkSeg_sound_zero {ps : List ℕ} {pt : ℕ}
    (hp_ok : ∀ p ∈ ps, p.Prime ∧ p % 2 = 1)
    (hp_cov : ∀ p, p.Prime → p % 2 = 1 → p * p < 2 * K → p ∈ ps)
    (hpt : ∀ n, 1 ≤ n → n ≤ 800 → pnGet pt n = prime n)
    (cOut : ℕ) (ws : List (ℕ × ℕ))
    (hok : checkSeg ps pt 0 1 cOut ws = true) :
    Nat.count Nat.Prime (2 * K) = cOut ∧
      ∀ p ∈ ws, ∃ m, 0 < m ∧ m + p.2 ∣ prime m ^ 2 + prime p.2 ^ 2 := by
  unfold checkSeg at hok; dsimp only at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  set m := segMask ps 0
  have hmask : ∀ x < K, m.testBit x = true ↔ (2 * (0 + x) + 1).Prime := fun x hx =>
    segMask_spec hp_ok (by simpa using hp_cov) hx
  have hc0 : ∀ i, 2 ≤ 0 + i → i ≤ K →
      Nat.count Nat.Prime (2 * (0 + i)) = 1 + ∑ j ∈ range i, if m.testBit j then 1 else 0 := by
    intro i hi2 hiK
    rw [count_prime_two_mul_range 0 i]
    have h0 : Nat.count Nat.Prime 0 = 0 := by decide
    simp only [mul_zero, zero_add, h0, show (0 ≤ 1 ∧ 1 < i) by omega, and_self, ite_true]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    simp [hmask j (by omega)]
  have ⟨hfin, hws⟩ := scanWords_sound pt 0 m 1 hpt hmask hc0 256 m 0 1 ws
    (by decide) (fun t => by simp) (by simp) hok.1
  have h256 : (0 + 256) * 1024 = K := by decide
  rw [h256] at hfin
  refine ⟨?_, hws⟩
  rw [← hok.2, hfin]
  exact hc0 K (by decide) le_rfl

private theorem checkSeg_sound_pos {ps : List ℕ} {pt : ℕ}
    (hp_ok : ∀ p ∈ ps, p.Prime ∧ p % 2 = 1)
    {base : ℕ}
    (hp_cov : ∀ p, p.Prime → p % 2 = 1 → p * p < 2 * (base + K) → p ∈ ps)
    (hpt : ∀ n, 1 ≤ n → n ≤ 800 → pnGet pt n = prime n)
    (hb : 2 ≤ base) (cIn cOut : ℕ) (ws : List (ℕ × ℕ))
    (hcin : Nat.count Nat.Prime (2 * base) = cIn)
    (hok : checkSeg ps pt base cIn cOut ws = true) :
    Nat.count Nat.Prime (2 * (base + K)) = cOut ∧
      ∀ p ∈ ws, ∃ m, 0 < m ∧ m + p.2 ∣ prime m ^ 2 + prime p.2 ^ 2 := by
  unfold checkSeg at hok; dsimp only at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  set m := segMask ps base
  have hmask : ∀ x < K, m.testBit x = true ↔ (2 * (base + x) + 1).Prime := fun x hx =>
    segMask_spec hp_ok hp_cov hx
  have hc0 : ∀ i, 2 ≤ base + i → i ≤ K →
      Nat.count Nat.Prime (2 * (base + i)) = cIn + ∑ j ∈ range i, if m.testBit j then 1 else 0 := by
    intro i _ hiK
    rw [count_prime_two_mul_range base i, hcin]
    simp only [show ¬ (base ≤ 1 ∧ 1 < base + i) by omega, ite_false, add_zero]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    simp [hmask j (by omega)]
  have ⟨hfin, hws⟩ := scanWords_sound pt base m cIn hpt hmask hc0 256 m 0 cIn ws
    (by decide) (fun t => by simp) (by simp) hok.1
  have h256 : (0 + 256) * 1024 = K := by decide
  rw [h256] at hfin
  refine ⟨?_, hws⟩
  rw [← hok.2, hfin]
  exact hc0 K (by omega) le_rfl

-- 801-bit coverage bitmask
private def markNs : ℕ → List (ℕ × ℕ) → ℕ
  | acc, [] => acc
  | acc, (_, n) :: rest => markNs (acc ||| (1 <<< n)) rest

private theorem markNs_sound {P : ℕ → Prop} :
    ∀ {acc : ℕ} {ws : List (ℕ × ℕ)},
      (∀ n, acc.testBit n = true → P n) →
      (∀ p ∈ ws, P p.2) →
      ∀ n, (markNs acc ws).testBit n = true → P n
  | acc, [], ha, _, n, h => ha n h
  | acc, (i, k) :: rest, ha, hw, n, h => by
    apply markNs_sound (ws := rest) _ (fun p hp => hw p (List.mem_cons_of_mem _ hp)) n h
    intro x hx
    rw [Nat.testBit_or, Bool.or_eq_true] at hx
    rcases hx with h1 | h2
    · exact ha x h1
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
      have hx_eq : x = k := by
        cases hsub : x - k with
        | zero => omega
        | succ d => rw [hsub] at h2; simp [Nat.testBit_succ] at h2
      rw [hx_eq]; exact hw (i, k) (List.mem_cons_self ..)

-- Witness lists across 20 segments (799 entries covering 2 ≤ n ≤ 800)
private def ws0 : List (ℕ × ℕ) := [
  (3, 30), (3, 46), (3, 81), (3, 541), (3, 721), (5, 29), (6, 68), (6, 212), (6, 487), (6, 719),
  (8, 51), (9, 2), (9, 18), (9, 497), (9, 746), (11, 73), (11, 100), (11, 121), (11, 136), (11, 401),
  (11, 592), (14, 15), (14, 163), (15, 39), (15, 639), (15, 783), (18, 13), (18, 278), (20, 12), (20, 61),
  (20, 373), (21, 36), (21, 771), (23, 10), (23, 19), (23, 82), (23, 347), (23, 470), (26, 25), (26, 114),
  (26, 297), (29, 33), (29, 105), (30, 8), (30, 56), (30, 272), (30, 632), (35, 38), (36, 40), (36, 109),
  (39, 108), (39, 148), (39, 183), (39, 199), (41, 42), (44, 362), (48, 16), (48, 201), (50, 672), (51, 31),
  (51, 47), (51, 290), (51, 511), (53, 57), (53, 286), (54, 5), (54, 45), (54, 101), (54, 173), (56, 4),
  (56, 35), (56, 115), (56, 140), (56, 167), (63, 27), (65, 41), (65, 117), (65, 170), (65, 285), (65, 378),
  (68, 17), (69, 79), (74, 71), (75, 14), (75, 37), (75, 134), (81, 20), (81, 467), (83, 11), (83, 26),
  (83, 43), (86, 21), (89, 32), (89, 185), (90, 23), (90, 359), (95, 94), (95, 247), (96, 689), (98, 85),
  (98, 125), (99, 124), (105, 363), (105, 614), (105, 683), (113, 184), (113, 465), (116, 7), (116, 34), (119, 153),
  (120, 132), (120, 165), (125, 76), (125, 196), (125, 263), (128, 75), (128, 147), (128, 403), (128, 730), (134, 28),
  (134, 113), (135, 99), (135, 307), (138, 482), (140, 86), (140, 166), (140, 238), (140, 365), (140, 533), (141, 309),
  (141, 328), (141, 469), (146, 111), (146, 380), (146, 404), (153, 202), (155, 66), (155, 138), (155, 498), (158, 64),
  (165, 103), (168, 6), (168, 761), (174, 460), (176, 774), (179, 149), (183, 9), (183, 300), (186, 291), (186, 368),
  (189, 55), (191, 54), (194, 188), (198, 143), (200, 123), (204, 90), (210, 168), (210, 288), (210, 624), (215, 110),
  (221, 60), (228, 565), (230, 356), (230, 552), (230, 561), (231, 80), (231, 287), (233, 130), (243, 133), (243, 421),
  (245, 91), (249, 726), (249, 750), (251, 161), (254, 129), (254, 513), (260, 303), (260, 603), (261, 58), (270, 262),
  (273, 344), (281, 67), (281, 126), (281, 298), (284, 273), (288, 207), (288, 360), (293, 518), (296, 22), (296, 157),
  (296, 182), (296, 317), (299, 253), (300, 83), (300, 447), (300, 452), (303, 62), (320, 270), (321, 376), (329, 226),
  (329, 361), (341, 502), (354, 198), (354, 499), (363, 97), (366, 144), (371, 53), (371, 734), (375, 93), (375, 400),
  (378, 252), (384, 609), (404, 150), (405, 269), (411, 78), (414, 208), (414, 225), (414, 228), (419, 243), (419, 647),
  (419, 744), (426, 142), (429, 72), (429, 261), (440, 213), (441, 52), (443, 600), (470, 321), (473, 96), (473, 240),
  (483, 703), (491, 244), (495, 59), (509, 694), (531, 266), (531, 575), (534, 593), (548, 49), (551, 104), (561, 77),
  (561, 357), (561, 377), (575, 276), (581, 394), (581, 437), (585, 492), (585, 537), (590, 440), (596, 534), (600, 605),
  (606, 127), (608, 546), (611, 305), (611, 530), (615, 63), (618, 503), (624, 661), (638, 239), (638, 539), (639, 106),
  (641, 145), (644, 740), (645, 424), (651, 152), (653, 796), (704, 355), (704, 427), (714, 120), (719, 566), (726, 323),
  (726, 731), (735, 692), (740, 728), (743, 654), (744, 733), (749, 206), (749, 555), (771, 146), (785, 402), (789, 536),
  (800, 701), (803, 436), (809, 714), (810, 705), (813, 304), (813, 488), (848, 312), (849, 179), (849, 419), (860, 342),
  (861, 141), (861, 156), (861, 189), (866, 116), (873, 573), (879, 471), (879, 696), (888, 426), (891, 190), (891, 281),
  (893, 693), (893, 709), (900, 475), (905, 522), (923, 759), (930, 366), (935, 667), (939, 729), (950, 74), (950, 695),
  (956, 528), (966, 742), (974, 645), (975, 236), (993, 430), (999, 98), (1001, 258), (1005, 200), (1026, 700), (1034, 265),
  (1049, 588), (1065, 160), (1068, 664), (1070, 231), (1070, 687), (1103, 524), (1103, 681), (1106, 571), (1118, 398), (1119, 572),
  (1121, 412), (1148, 268), (1175, 756), (1190, 792), (1191, 715), (1194, 223), (1196, 89), (1199, 205), (1208, 338), (1220, 24),
  (1229, 622), (1236, 284), (1274, 720), (1275, 411), (1275, 516), (1328, 626), (1331, 455), (1346, 417), (1346, 738), (1353, 192),
  (1353, 463), (1364, 332), (1370, 765), (1374, 92), (1376, 248), (1388, 461), (1394, 520), (1416, 374), (1418, 334), (1428, 538),
  (1430, 434), (1439, 392), (1451, 545), (1454, 264), (1458, 428), (1469, 210), (1478, 275), (1484, 422), (1484, 542), (1485, 493),
  (1500, 459), (1511, 416), (1511, 576), (1520, 409), (1539, 194), (1559, 481), (1608, 386), (1626, 431), (1628, 70), (1628, 558),
  (1649, 466), (1659, 174), (1665, 351), (1671, 274), (1685, 279), (1716, 444), (1728, 778), (1758, 582), (1763, 193), (1764, 429),
  (1770, 514), (1770, 781), (1779, 706), (1791, 735), (1796, 203), (1796, 222), (1808, 567), (1815, 649), (1818, 636), (1838, 496),
  (1845, 770), (1854, 107), (1863, 405), (1869, 280), (1880, 543), (1880, 663), (1883, 329), (1898, 293), (1910, 432), (1931, 249),
  (1931, 617), (1940, 415), (1955, 616), (1959, 523), (1964, 420), (2028, 597), (2045, 686), (2049, 88), (2055, 711), (2063, 506),
  (2076, 330), (2078, 333), (2121, 491), (2130, 769), (2169, 180), (2186, 560), (2204, 154), (2220, 602), (2225, 197), (2298, 364),
  (2301, 779), (2319, 384), (2360, 509), (2361, 768), (2396, 296), (2408, 508), (2471, 204), (2483, 322), (2549, 457), (2553, 519),
  (2573, 563), (2585, 44), (2598, 233), (2598, 446), (2604, 277), (2613, 171), (2639, 310), (2651, 387), (2661, 257), (2706, 256),
  (2706, 799), (2706, 800), (2708, 354), (2750, 95), (2751, 798), (2753, 234), (2759, 289), (2778, 237), (2781, 635), (2819, 209),
  (2823, 295), (2826, 346), (2871, 349), (2891, 283), (2924, 637), (2925, 585), (2928, 515), (2961, 483), (2963, 623), (2963, 710),
  (3036, 353), (3050, 214), (3060, 727), (3098, 712), (3110, 139), (3131, 708), (3135, 314), (3135, 601), (3260, 766), (3275, 119),
  (3290, 613), (3329, 544), (3329, 547), (3368, 389), (3428, 743), (3453, 529), (3479, 620), (3488, 704), (3509, 787), (3554, 707),
  (3564, 464), (3579, 69), (3614, 181), (3684, 176), (3729, 745), (3740, 674), (3768, 423), (3779, 723), (3786, 760), (3788, 267),
  (3824, 375), (3878, 410), (3879, 505), (3938, 318), (3939, 758), (3950, 627), (3953, 371), (3953, 586), (4104, 653), (4136, 764),
  (4314, 390), (4314, 642), (4320, 678), (4373, 326), (4430, 658), (4443, 343), (4443, 562), (4466, 294), (4475, 320), (4485, 638),
  (4580, 282), (4580, 549), (4599, 670), (4613, 618), (4655, 589), (4709, 325), (4775, 162), (4809, 335), (4874, 551), (4914, 65),
  (4941, 186), (4974, 679), (5111, 716), (5156, 665), (5166, 630), (5238, 631), (5283, 784), (5298, 158), (5325, 191), (5385, 754),
  (5433, 752), (5441, 271), (5486, 598), (5900, 468), (5910, 688), (5963, 229), (5966, 84), (5979, 776), (6054, 352), (6120, 195),
  (6131, 584), (6150, 219), (6173, 302), (6248, 381), (6369, 794), (6390, 241), (6455, 316), (6489, 619), (6491, 578), (6516, 594),
  (6546, 773), (6633, 737), (6668, 169), (6698, 177), (6698, 685), (6699, 348), (6816, 454), (6839, 451), (6899, 245), (6941, 433),
  (6965, 611), (7146, 397), (7151, 172), (7161, 634), (7356, 345), (7368, 413), (7635, 762), (7638, 725), (7653, 646), (7775, 135),
  (7839, 748), (7943, 367), (7953, 751), (8045, 48), (8048, 131), (8070, 699), (8205, 456), (8226, 673), (8286, 315), (8421, 221),
  (8708, 662), (8733, 717), (8891, 577), (8931, 621), (8979, 399), (8988, 484), (9114, 220), (9153, 747), (9339, 557), (9536, 308),
  (9560, 535), (9578, 388), (9581, 383), (9590, 595), (9615, 224), (9848, 581), (9900, 569), (9926, 644), (10086, 608), (10170, 732),
  (10178, 785), (10658, 633), (10698, 215), (10980, 517), (10988, 671), (11114, 691), (11283, 680), (11405, 525), (11426, 339), (11634, 443),
  (11778, 607), (11835, 112), (11873, 480), (11880, 527), (11996, 337), (12051, 568), (12185, 425), (12236, 369), (12305, 418), (12311, 610),
  (12683, 164), (12810, 507), (12821, 777), (12944, 217), (12990, 407), (13059, 753), (13256, 218), (13563, 795), (13845, 510), (13941, 442),
  (14043, 741), (14144, 793), (14324, 757), (14450, 504), (14669, 350), (14783, 682), (14925, 648), (15344, 763), (15425, 324), (15786, 479),
  (16079, 128), (16389, 211), (17028, 327), (17130, 625), (17925, 521), (18075, 755), (18795, 227), (19059, 564), (19188, 666), (19544, 736),
  (19749, 358), (19839, 453), (20213, 780), (20354, 306), (20588, 782), (20610, 615), (20675, 331), (20693, 175), (20694, 159), (21153, 462),
  (21588, 556), (21980, 532), (22124, 102), (22281, 640), (22463, 473), (22770, 260), (22848, 650), (23219, 540), (23525, 476), (23819, 739),
  (25845, 311), (27161, 559), (27974, 786), (28056, 292), (28134, 652), (28796, 319), (29189, 155), (29616, 591), (30344, 187), (30513, 553),
  (30930, 478), (31896, 472), (31950, 587), (32573, 580), (34130, 495), (34481, 477), (34979, 628), (36105, 439), (36689, 50), (37098, 797),
  (37380, 612), (37445, 659), (37701, 235), (38843, 656), (39389, 548), (40949, 251), (41568, 643), (41868, 791), (42434, 382), (43250, 550),
  (44436, 395), (44594, 772), (44618, 406), (44991, 722), (45291, 657), (45575, 651), (46703, 629), (47696, 230), (48885, 718), (51029, 372),
  (52190, 474), (53186, 396), (53724, 702), (53895, 385), (54639, 301), (55634, 655), (58788, 370), (58979, 512), (59483, 669), (60198, 668),
  (61478, 489), (62825, 500), (63113, 570), (64094, 641), (64584, 448), (67704, 604), (69984, 391), (70896, 526), (71163, 574), (73604, 299),
  (73835, 660), (79035, 118), (79253, 490), (79701, 789), (83459, 690), (83931, 254), (84894, 3), (92036, 675), (92418, 438), (92979, 137),
  (94140, 151), (95586, 749), (95729, 531), (96006, 677), (101928, 767), (106296, 775), (109470, 554), (119805, 494), (120885, 579), (121884, 178),
  (128748, 340), (141071, 393), (148064, 485), (150966, 724), (153984, 486), (155591, 313), (157505, 788), (168344, 698), (168840, 583), (169134, 255),
  (177891, 341), (196778, 441), (201131, 676), (211833, 596), (217415, 246), (250910, 259), (254973, 250)
]
private def ws1 : List (ℕ × ℕ) := [
  (10099, 458), (17120, 216), (46415, 697), (95392, 408), (145229, 450), (228575, 232)
]
private def ws2 : List (ℕ × ℕ) := [
  (23578, 449), (110176, 790), (117036, 713), (209598, 336), (258580, 379)
]
private def ws3 : List (ℕ × ℕ) := [
  (212706, 242), (242288, 684)
]
private def ws4 : List (ℕ × ℕ) := [
  (115, 501), (12499, 445)
]
private def ws5 : List (ℕ × ℕ) := []
private def ws6 : List (ℕ × ℕ) := [
  (167756, 606)
]
private def ws7 : List (ℕ × ℕ) := []
private def ws8 : List (ℕ × ℕ) := []
private def ws9 : List (ℕ × ℕ) := [
  (161789, 87)
]
private def ws10 : List (ℕ × ℕ) := []
private def ws11 : List (ℕ × ℕ) := []
private def ws12 : List (ℕ × ℕ) := [
  (21438, 414)
]
private def ws13 : List (ℕ × ℕ) := []
private def ws14 : List (ℕ × ℕ) := []
private def ws15 : List (ℕ × ℕ) := []
private def ws16 : List (ℕ × ℕ) := [
  (239342, 590)
]
private def ws17 : List (ℕ × ℕ) := []
private def ws18 : List (ℕ × ℕ) := [
  (71367, 122)
]
private def ws19 : List (ℕ × ℕ) := [
  (61919, 599), (65078, 435)
]

-- 20 independent 32 KiB odd-only segmented SWAR sieve + pop1024 checks
private theorem seg0_ok : checkSeg oddPrimes pnTblLit 0 1 43390 ws0 = true := by decide +kernel
private theorem seg1_ok : checkSeg oddPrimes pnTblLit 262144 43390 82025 ws1 = true := by decide +kernel
private theorem seg2_ok : checkSeg oddPrimes pnTblLit 524288 82025 119268 ws2 = true := by decide +kernel
private theorem seg3_ok : checkSeg oddPrimes pnTblLit 786432 119268 155611 ws3 = true := by decide +kernel
private theorem seg4_ok : checkSeg oddPrimes pnTblLit 1048576 155611 191308 ws4 = true := by decide +kernel
private theorem seg5_ok : checkSeg oddPrimes pnTblLit 1310720 191308 226549 ws5 = true := by decide +kernel
private theorem seg6_ok : checkSeg oddPrimes pnTblLit 1572864 226549 261378 ws6 = true := by decide +kernel
private theorem seg7_ok : checkSeg oddPrimes pnTblLit 1835008 261378 295947 ws7 = true := by decide +kernel
private theorem seg8_ok : checkSeg oddPrimes pnTblLit 2097152 295947 330177 ws8 = true := by decide +kernel
private theorem seg9_ok : checkSeg oddPrimes pnTblLit 2359296 330177 364195 ws9 = true := by decide +kernel
private theorem seg10_ok : checkSeg oddPrimes pnTblLit 2621440 364195 397906 ws10 = true := by decide +kernel
private theorem seg11_ok : checkSeg oddPrimes pnTblLit 2883584 397906 431502 ws11 = true := by decide +kernel
private theorem seg12_ok : checkSeg oddPrimes pnTblLit 3145728 431502 464881 ws12 = true := by decide +kernel
private theorem seg13_ok : checkSeg oddPrimes pnTblLit 3407872 464881 498177 ws13 = true := by decide +kernel
private theorem seg14_ok : checkSeg oddPrimes pnTblLit 3670016 498177 531252 ws14 = true := by decide +kernel
private theorem seg15_ok : checkSeg oddPrimes pnTblLit 3932160 531252 564163 ws15 = true := by decide +kernel
private theorem seg16_ok : checkSeg oddPrimes pnTblLit 4194304 564163 597016 ws16 = true := by decide +kernel
private theorem seg17_ok : checkSeg oddPrimes pnTblLit 4456448 597016 629686 ws17 = true := by decide +kernel
private theorem seg18_ok : checkSeg oddPrimes pnTblLit 4718592 629686 662226 ws18 = true := by decide +kernel
private theorem seg19_ok : checkSeg oddPrimes pnTblLit 4980736 662226 694716 ws19 = true := by decide +kernel

private def covMask : ℕ := markNs (markNs (markNs (markNs (markNs (markNs (markNs (markNs (markNs (markNs (markNs (markNs (markNs (markNs (markNs (markNs (markNs (markNs (markNs (markNs (0) ws0) ws1) ws2) ws3) ws4) ws5) ws6) ws7) ws8) ws9) ws10) ws11) ws12) ws13) ws14) ws15) ws16) ws17) ws18) ws19

private theorem covMask_ok : covMask = ((1 <<< 801) - 1) ^^^ 3 := by decide +kernel

private theorem solve : OMA.R_oeis_a247975_R1.H1 := by
  have hK : K = 262144 := rfl
  have ⟨hc1, hw0⟩ := checkSeg_sound_zero (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit 43390 ws0 seg0_ok
  have ⟨hc2, hw1⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 262144) (by omega) 43390 82025 ws1 (by rw [← hc1]; rfl) seg1_ok
  have ⟨hc3, hw2⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 524288) (by omega) 82025 119268 ws2 (by rw [← hc2]; rfl) seg2_ok
  have ⟨hc4, hw3⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 786432) (by omega) 119268 155611 ws3 (by rw [← hc3]; rfl) seg3_ok
  have ⟨hc5, hw4⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 1048576) (by omega) 155611 191308 ws4 (by rw [← hc4]; rfl) seg4_ok
  have ⟨hc6, hw5⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 1310720) (by omega) 191308 226549 ws5 (by rw [← hc5]; rfl) seg5_ok
  have ⟨hc7, hw6⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 1572864) (by omega) 226549 261378 ws6 (by rw [← hc6]; rfl) seg6_ok
  have ⟨hc8, hw7⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 1835008) (by omega) 261378 295947 ws7 (by rw [← hc7]; rfl) seg7_ok
  have ⟨hc9, hw8⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 2097152) (by omega) 295947 330177 ws8 (by rw [← hc8]; rfl) seg8_ok
  have ⟨hc10, hw9⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 2359296) (by omega) 330177 364195 ws9 (by rw [← hc9]; rfl) seg9_ok
  have ⟨hc11, hw10⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 2621440) (by omega) 364195 397906 ws10 (by rw [← hc10]; rfl) seg10_ok
  have ⟨hc12, hw11⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 2883584) (by omega) 397906 431502 ws11 (by rw [← hc11]; rfl) seg11_ok
  have ⟨hc13, hw12⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 3145728) (by omega) 431502 464881 ws12 (by rw [← hc12]; rfl) seg12_ok
  have ⟨hc14, hw13⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 3407872) (by omega) 464881 498177 ws13 (by rw [← hc13]; rfl) seg13_ok
  have ⟨hc15, hw14⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 3670016) (by omega) 498177 531252 ws14 (by rw [← hc14]; rfl) seg14_ok
  have ⟨hc16, hw15⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 3932160) (by omega) 531252 564163 ws15 (by rw [← hc15]; rfl) seg15_ok
  have ⟨hc17, hw16⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 4194304) (by omega) 564163 597016 ws16 (by rw [← hc16]; rfl) seg16_ok
  have ⟨hc18, hw17⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 4456448) (by omega) 597016 629686 ws17 (by rw [← hc17]; rfl) seg17_ok
  have ⟨hc19, hw18⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 4718592) (by omega) 629686 662226 ws18 (by rw [← hc18]; rfl) seg18_ok
  have ⟨hc20, hw19⟩ := checkSeg_sound_pos (ps := oddPrimes) (pt := pnTblLit) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) hpnTblLit (base := 4980736) (by omega) 662226 694716 ws19 (by rw [← hc19]; rfl) seg19_ok
  have hm0 : ∀ n, (0 : ℕ).testBit n = true → ∃ m, 0 < m ∧ m + n ∣ prime m ^ 2 + prime n ^ 2 :=
    fun _ h => by simp at h
  have hm1 := markNs_sound hm0 hw0
  have hm2 := markNs_sound hm1 hw1
  have hm3 := markNs_sound hm2 hw2
  have hm4 := markNs_sound hm3 hw3
  have hm5 := markNs_sound hm4 hw4
  have hm6 := markNs_sound hm5 hw5
  have hm7 := markNs_sound hm6 hw6
  have hm8 := markNs_sound hm7 hw7
  have hm9 := markNs_sound hm8 hw8
  have hm10 := markNs_sound hm9 hw9
  have hm11 := markNs_sound hm10 hw10
  have hm12 := markNs_sound hm11 hw11
  have hm13 := markNs_sound hm12 hw12
  have hm14 := markNs_sound hm13 hw13
  have hm15 := markNs_sound hm14 hw14
  have hm16 := markNs_sound hm15 hw15
  have hm17 := markNs_sound hm16 hw16
  have hm18 := markNs_sound hm17 hw17
  have hm19 := markNs_sound hm18 hw18
  have hm20 := markNs_sound hm19 hw19
  intro n hn1 hn800
  rcases eq_or_lt_of_le hn1 with rfl | hgt
  · refine ⟨1, by omega, ?_⟩
    have hp1 : prime 1 = 2 := by
      rw [← hpnTblLit 1 (by decide) (by decide)]; decide
    rw [hp1]; decide
  · apply hm20 n
    change covMask.testBit n = true
    rw [covMask_ok, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
      decide_eq_true (by omega : n < 801)]
    have h3 : (3 : ℕ).testBit n = false := by
      rcases n with _ | _ | k
      · omega
      · omega
      · simp [Nat.testBit_succ]
    rw [h3]; rfl

end OMAProofA247975

theorem OMA.solution : OMA.R_oeis_a247975_R1.H1 := OMAProofA247975.solve
