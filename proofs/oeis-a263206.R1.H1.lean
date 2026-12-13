-- Credit: @Qwer2077

import OMAReductions.R_oeis_a263206_R1

/-!
# Proof of oeis-a263206.R1.H1

Proves that for every `0 < n ≤ 3000`, there exists a prime-indexed prime `q`
(`q.Prime ∧ (Nat.primeCounting q).Prime`) strictly between `n^2` and `(n + 2)^2`.

A greedy cover uses only 1501 prime-indexed primes up to `9005873`.
To keep peak kernel memory tiny, we run an **odd-only segmented GMP SWAR Sieve of
Eratosthenes** in 18 independent chunk theorems of `K = 262144` odd integers each
(32 KiB bitmap covering 524,288 integers per segment, up to `9,437,184 > 3002^2`).
Within each segment, 1024-bit SWAR parallel `pop1024` chains the exact running prime
count `Nat.count Nat.Prime (2 * s * K)` across segment boundaries without storing any
bitmap literal, certifies `q.Prime` and exact `c = Nat.primeCounting q` for the segment's
witnesses, and checks `c.Prime` by trial division over primes `< 809` (`809^2 > 629686`).
-/

namespace OMAProofA263206

open Finset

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

-- Prime tables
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
  3023, 3037, 3041, 3049, 3061, 3067
]

private def primesLt809 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
  727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797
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
  have h2 := List.all_eq_true.mp h1.2 q (hmem q (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega) hqp)
  rw [if_pos hqsq] at h2
  simp only [bne_iff_ne, ne_eq] at h2
  exact h2 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

private theorem oddPrimes_complete : ∀ p, p.Prime → p % 2 = 1 → p < 3072 → p ∈ oddPrimes := by
  have hpr : ∀ q ∈ primesLt59, q.Prime := by decide +kernel
  have hchk : (List.range 3072).all (fun p =>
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

private theorem primesLt809_complete : ∀ q < 809, q.Prime → q ∈ primesLt809 := by
  have hpr : ∀ r ∈ primesLt59, r.Prime := by decide +kernel
  have hchk : (List.range 809).all (fun p =>
      if 2 ≤ p && primesLt59.all (fun r => if r * r ≤ p then p % r != 0 else true)
      then primesLt809.elem p else true) = true := by
    decide +kernel
  intro q hq hqp
  have h1 := List.all_eq_true.mp hchk q (List.mem_range.mpr hq)
  have hcond : (2 ≤ q && primesLt59.all (fun r => if r * r ≤ q then q % r != 0 else true)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hqp.two_le, fun r hr => ?_⟩
    split_ifs with hsq
    · simp only [bne_iff_ne, ne_eq]
      intro hm
      have heq := (Nat.prime_dvd_prime_iff_eq (hpr r hr) hqp).mp (Nat.dvd_of_mod_eq_zero hm)
      subst heq; have h2 := hqp.two_le; have := Nat.mul_le_mul_left r h2; omega
    · rfl
  rw [if_pos hcond] at h1
  exact List.mem_of_elem_eq_true h1

private def isPrime809 (c : ℕ) : Bool :=
  decide (2 ≤ c) && decide (c < 654481) &&
    primesLt809.all (fun q => if q * q ≤ c then c % q != 0 else true)

private theorem isPrime809_sound {c : ℕ} (hc : isPrime809 c = true) : c.Prime := by
  unfold isPrime809 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hc2, hclt⟩, hall⟩ := hc
  by_contra hnp
  set q := c.minFac
  have hqp := Nat.minFac_prime (by omega : c ≠ 1)
  have hqsq : q * q ≤ c := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have h1 := List.all_eq_true.mp hall q (primesLt809_complete q (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega) hqp)
  rw [if_pos hqsq] at h1
  simp only [bne_iff_ne, ne_eq] at h1
  exact h1 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd c))

-- Per-word witness checker & segment scanner (1024-bit words)
private def checkWordPips (base word baseI cnt : ℕ) : List ℕ → Bool × List ℕ
  | [] => (true, [])
  | i :: rest =>
    if i < baseI + 1024 then
      let off := i - baseI
      let c := cnt + pop1024 (word &&& ((1 <<< off) - 1)) + 1
      if decide (baseI ≤ i) && decide (2 ≤ base + i) && word.testBit off && isPrime809 c then
        checkWordPips base word baseI cnt rest
      else (false, [])
    else (true, i :: rest)

private theorem checkWordPips_sound (base mask word baseI cnt c0 : ℕ)
    (hmask : ∀ x < K, mask.testBit x = true ↔ (2 * (base + x) + 1).Prime)
    (hbaseI : baseI + 1024 ≤ K)
    (hw_lt : word < 2 ^ 1024)
    (hw_tb : ∀ r < 1024, word.testBit r = mask.testBit (baseI + r))
    (hcnt : cnt = c0 + ∑ j ∈ range baseI, if mask.testBit j then 1 else 0)
    (hc0 : ∀ i, 2 ≤ base + i → i < K →
      Nat.count Nat.Prime (2 * (base + i)) = c0 + ∑ j ∈ range i, if mask.testBit j then 1 else 0) :
    ∀ ws : List ℕ,
      (checkWordPips base word baseI cnt ws).1 = true →
      ∀ i ∈ ws, i ∈ (checkWordPips base word baseI cnt ws).2 ∨
        ((2 * (base + i) + 1).Prime ∧ (Nat.primeCounting (2 * (base + i) + 1)).Prime)
  | [], _, _, hm => absurd hm (by simp)
  | i :: rest, hok, x, hx => by
    unfold checkWordPips at hok ⊢
    by_cases hlt : i < baseI + 1024
    · rw [if_pos hlt] at hok ⊢
      dsimp only at hok ⊢
      set off := i - baseI
      set c := cnt + pop1024 (word &&& ((1 <<< off) - 1)) + 1
      by_cases hg : (decide (baseI ≤ i) && decide (2 ≤ base + i) &&
          word.testBit off && isPrime809 c) = true
      · rw [if_pos hg] at hok ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨⟨⟨hbi, h2⟩, hwt⟩, hcp⟩ := hg
        rcases List.mem_cons.mp hx with hxi | hx'
        · right; rw [hxi]
          have hoff : off < 1024 := by omega
          have hiK : i < K := by omega
          have hmt : mask.testBit i = true := by
            have := hw_tb off hoff
            rw [show baseI + off = i by omega] at this
            rw [← this, hwt]
          have hqp : (2 * (base + i) + 1).Prime := (hmask i hiK).mp hmt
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
          have hc_eq : c = Nat.primeCounting (2 * (base + i) + 1) := by
            rw [primeCounting_odd_prime h2 hqp, hc0 i h2 hiK]
            dsimp only [c]; rw [hcnt, hpop]; congr 1; rw [add_assoc, hsum_eq]
          exact ⟨hqp, hc_eq ▸ isPrime809_sound hcp⟩
        · exact checkWordPips_sound base mask word baseI cnt c0
            hmask hbaseI hw_lt hw_tb hcnt hc0 rest hok x hx'
      · rw [if_neg hg] at hok; simp at hok
    · rw [if_neg hlt] at hok ⊢
      left; exact hx

private def scanWords (base : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool × ℕ
  | 0, _, _, cnt, ws => (ws.isEmpty, cnt)
  | r + 1, remMask, wIdx, cnt, ws =>
    let word := remMask &&& mask1024
    let res := checkWordPips base word (wIdx * 1024) cnt ws
    if res.1 then
      scanWords base r (remMask >>> 1024) (wIdx + 1) (cnt + pop1024 word) res.2
    else (false, 0)

private lemma and_mask1024_lt (x : ℕ) : x &&& mask1024 < 2 ^ 1024 := by
  unfold mask1024
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))

private theorem scanWords_sound (base mask c0 : ℕ)
    (hmask : ∀ x < K, mask.testBit x = true ↔ (2 * (base + x) + 1).Prime)
    (hc0 : ∀ i, 2 ≤ base + i → i ≤ K →
      Nat.count Nat.Prime (2 * (base + i)) = c0 + ∑ j ∈ range i, if mask.testBit j then 1 else 0)
    (wRem : ℕ) :
    ∀ (remMask wIdx cnt : ℕ) (ws : List ℕ),
      (wIdx + wRem) * 1024 ≤ K →
      (∀ t, remMask.testBit t = mask.testBit (wIdx * 1024 + t)) →
      (cnt = c0 + ∑ j ∈ range (wIdx * 1024), if mask.testBit j then 1 else 0) →
      (scanWords base wRem remMask wIdx cnt ws).1 = true →
      ((scanWords base wRem remMask wIdx cnt ws).2 =
        c0 + ∑ j ∈ range ((wIdx + wRem) * 1024), if mask.testBit j then 1 else 0) ∧
      (∀ i ∈ ws, (2 * (base + i) + 1).Prime ∧ (Nat.primeCounting (2 * (base + i) + 1)).Prime) := by
  induction wRem with
  | zero =>
    intro remMask wIdx cnt ws _ _ hcnt hok
    simp only [scanWords] at hok ⊢
    cases ws with
    | nil => exact ⟨by simpa using hcnt, fun _ hm => absurd hm (by simp)⟩
    | cons _ _ => simp [List.isEmpty] at hok
  | succ r ih =>
    intro remMask wIdx cnt ws hbd hrem hcnt hok
    have hstep : scanWords base (r + 1) remMask wIdx cnt ws =
        let word := remMask &&& mask1024
        let res := checkWordPips base word (wIdx * 1024) cnt ws
        if res.1 then
          scanWords base r (remMask >>> 1024) (wIdx + 1) (cnt + pop1024 word) res.2
        else (false, 0) := rfl
    rw [hstep] at hok ⊢
    dsimp only at hok ⊢
    set word := remMask &&& mask1024
    set res := checkWordPips base word (wIdx * 1024) cnt ws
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
      refine ⟨by rwa [hidx_eq] at hfin, fun i hi => ?_⟩
      rcases checkWordPips_sound base mask word (wIdx * 1024) cnt c0
          hmask hbaseI hw_lt hw_tb hcnt (fun j hj hjk => hc0 j hj hjk.le) ws hr1 i hi with hmem | hgood
      · exact hrest i hmem
      · exact hgood
    · rw [if_neg hr1] at hok; simp at hok

private def checkSeg (ps : List ℕ) (base cIn cOut : ℕ) (ws : List ℕ) : Bool :=
  let m := segMask ps base
  let r := scanWords base 256 m 0 cIn ws
  r.1 && (r.2 == cOut)

private theorem checkSeg_sound_zero {ps : List ℕ}
    (hp_ok : ∀ p ∈ ps, p.Prime ∧ p % 2 = 1)
    (hp_cov : ∀ p, p.Prime → p % 2 = 1 → p * p < 2 * K → p ∈ ps)
    (cOut : ℕ) (ws : List ℕ)
    (hok : checkSeg ps 0 1 cOut ws = true) :
    Nat.count Nat.Prime (2 * K) = cOut ∧
      ∀ i ∈ ws, (2 * i + 1).Prime ∧ (Nat.primeCounting (2 * i + 1)).Prime := by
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
  have ⟨hfin, hws⟩ := scanWords_sound 0 m 1 hmask hc0 256 m 0 1 ws
    (by decide) (fun t => by simp) (by simp) hok.1
  have h256 : (0 + 256) * 1024 = K := by decide
  rw [h256] at hfin
  refine ⟨?_, fun i hi => by simpa using hws i hi⟩
  rw [← hok.2, hfin]
  exact hc0 K (by decide) le_rfl

private theorem checkSeg_sound_pos {ps : List ℕ}
    (hp_ok : ∀ p ∈ ps, p.Prime ∧ p % 2 = 1)
    {base : ℕ}
    (hp_cov : ∀ p, p.Prime → p % 2 = 1 → p * p < 2 * (base + K) → p ∈ ps)
    (hb : 2 ≤ base) (cIn cOut : ℕ) (ws : List ℕ)
    (hcin : Nat.count Nat.Prime (2 * base) = cIn)
    (hok : checkSeg ps base cIn cOut ws = true) :
    Nat.count Nat.Prime (2 * (base + K)) = cOut ∧
      ∀ i ∈ ws, (2 * (base + i) + 1).Prime ∧ (Nat.primeCounting (2 * (base + i) + 1)).Prime := by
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
  have ⟨hfin, hws⟩ := scanWords_sound base m cIn hmask hc0 256 m 0 cIn ws
    (by decide) (fun t => by simp) (by simp) hok.1
  have h256 : (0 + 256) * 1024 = K := by decide
  rw [h256] at hfin
  refine ⟨?_, hws⟩
  rw [← hok.2, hfin]
  exact hc0 K (by omega) le_rfl

-- Greedy cover verifier (pure structural recursion)
private def checkCover : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, 0, _ => true
  | 0, _, _ + 1, _ => false
  | _ + 1, _, _ + 1, [] => false
  | fuel + 1, n, rem + 1, q :: qs =>
    if n * n < q then
      if q < (n + 2) * (n + 2) then checkCover fuel (n + 1) rem (q :: qs)
      else false
    else checkCover fuel n (rem + 1) qs

private theorem checkCover_sound :
    ∀ (fuel n rem : ℕ) (qs : List ℕ),
      (∀ q ∈ qs, q.Prime ∧ (Nat.primeCounting q).Prime) →
      checkCover fuel n rem qs = true →
      ∀ m, n ≤ m → m < n + rem →
        ∃ q, m ^ 2 < q ∧ q < (m + 2) ^ 2 ∧ q.Prime ∧ (Nat.primeCounting q).Prime
  | _, _, 0, _, _, _, _, h1, h2 => by omega
  | 0, _, _ + 1, _, _, h, _, _, _ => by simp [checkCover] at h
  | _ + 1, _, _ + 1, [], _, h, _, _, _ => by simp [checkCover] at h
  | fuel + 1, n, rem + 1, q :: qs, hqs, h, m, h1, h2 => by
    have hstep : checkCover (fuel + 1) n (rem + 1) (q :: qs) =
        if n * n < q then
          if q < (n + 2) * (n + 2) then checkCover fuel (n + 1) rem (q :: qs)
          else false
        else checkCover fuel n (rem + 1) qs := rfl
    rw [hstep] at h
    split_ifs at h with hlt hhi
    · rcases eq_or_lt_of_le h1 with rfl | hgt
      · have ⟨hp, hcp⟩ := hqs q (List.mem_cons_self ..)
        exact ⟨q, by simpa [sq] using hlt, by simpa [sq] using hhi, hp, hcp⟩
      · exact checkCover_sound fuel (n + 1) rem (q :: qs) hqs h m (by omega) (by omega)
    · exact checkCover_sound fuel n (rem + 1) qs
        (fun x hx => hqs x (List.mem_cons_of_mem _ hx)) h m h1 h2

-- Witness index lists across the 18 segments (1501 prime-indexed primes total)
private def ws0 : List ℕ := [
  2, 8, 20, 33, 54, 78, 105, 141, 176, 215, 254, 308, 354, 398, 459, 543, 608, 648,
  749, 834, 923, 956, 1049, 1134, 1238, 1341, 1454, 1554, 1659, 1796, 1880, 2045, 2169, 2283, 2438, 2553,
  2720, 2874, 3018, 3180, 3345, 3449, 3675, 3849, 4029, 4194, 4403, 4551, 4769, 4986, 5133, 5361, 5454, 5723,
  5933, 6150, 6381, 6608, 6824, 7079, 7295, 7530, 7755, 8063, 8259, 8558, 8829, 9108, 9378, 9606, 9909, 10220,
  10479, 10793, 11046, 11375, 11625, 12009, 12315, 12581, 12959, 13244, 13545, 13923, 14196, 14576, 14901, 15288, 15638, 16001,
  16359, 16734, 17028, 17459, 17808, 18225, 18608, 18983, 19355, 19760, 20144, 20525, 20991, 21348, 21825, 22226, 22664, 22985,
  23375, 23955, 24410, 24833, 25295, 25758, 26181, 26676, 27138, 27500, 28050, 28553, 29033, 29453, 29975, 30471, 30989, 31490,
  31896, 32475, 32940, 33521, 34049, 34581, 35103, 35643, 36168, 36684, 37263, 37715, 38336, 38906, 39459, 40035, 40601, 41180,
  41721, 42275, 42921, 43479, 43995, 44636, 45249, 45885, 46428, 46985, 47733, 48243, 48965, 49574, 50241, 50870, 51476, 52080,
  52764, 53400, 54080, 54693, 55376, 56111, 56768, 57456, 58139, 58781, 59483, 60165, 60804, 61424, 62300, 63006, 63699, 64341,
  65021, 65853, 66606, 67341, 68033, 68796, 69468, 70226, 71015, 71808, 72486, 73263, 74100, 74883, 75495, 76383, 77175, 77904,
  78785, 79461, 80369, 81134, 82005, 82776, 83598, 84434, 85241, 86099, 86933, 87666, 88611, 89409, 90236, 91130, 91986, 92873,
  93735, 94575, 95445, 96338, 97131, 98069, 98915, 99848, 100745, 101691, 102585, 103458, 104369, 105278, 106233, 107181, 108086, 109034,
  109965, 110906, 111818, 112800, 113735, 114623, 115658, 116633, 117590, 118505, 119543, 120381, 121494, 122390, 123503, 124454, 125481, 126485,
  127511, 128304, 129435, 130530, 131535, 132480, 133548, 134670, 135666, 136679, 137811, 138818, 139911, 140933, 141968, 143009, 144174, 145221,
  146244, 147410, 148490, 149585, 150681, 151680, 152796, 153951, 155084, 156200, 157131, 158384, 159600, 160593, 161855, 162975, 163878, 165278,
  166451, 167606, 168645, 169910, 171029, 172211, 173381, 174405, 175821, 177008, 178086, 179363, 180516, 181794, 183000, 184076, 185406, 186636,
  187880, 189011, 190278, 191573, 192735, 194058, 195249, 196515, 197790, 199074, 200208, 201383, 202865, 204111, 205409, 206676, 208011, 209211,
  210464, 211863, 213200, 214488, 215739, 217104, 218444, 219770, 221013, 222443, 223724, 225056, 226265, 227718, 229119, 230304, 231846, 233121,
  234603, 235964, 237266, 238656, 240029, 241478, 242888, 244173, 245664, 247070, 248456, 249864, 251334, 252756, 254183, 255585, 256968, 258336,
  259841, 261344
]
private def ws1 : List ℕ := [
  641, 2099, 3535, 4877, 6499, 7957, 9427, 10814, 12362, 13879, 15302, 16651, 18304, 19727, 21329, 22847, 24337, 25880,
  27364, 28864, 30455, 31916, 33452, 35066, 36559, 38114, 39640, 41275, 42809, 44320, 45940, 47425, 49031, 50674, 52196, 53849,
  55375, 56896, 58630, 60035, 61837, 63425, 65027, 66605, 68302, 69926, 71545, 73225, 74752, 76469, 78139, 79792, 81392, 83122,
  84794, 86365, 88021, 89750, 91495, 93142, 94825, 96526, 98141, 99817, 101605, 103190, 105077, 106777, 108482, 110041, 111961, 113630,
  115394, 117155, 118880, 120644, 122396, 124151, 125857, 127534, 129430, 131015, 132881, 134750, 136522, 138356, 140132, 141670, 143737, 145501,
  147304, 149141, 150881, 152699, 154595, 156392, 158285, 160087, 161921, 163796, 165491, 167410, 169310, 171020, 173057, 174964, 176791, 178592,
  180487, 182461, 184331, 186142, 188149, 189946, 191954, 193840, 195724, 197666, 199529, 201472, 203437, 205282, 207236, 209147, 211051, 213092,
  215051, 217046, 219007, 220984, 222800, 224924, 226804, 228887, 230845, 232835, 234847, 236761, 238847, 240859, 242785, 244852, 246866, 248755,
  250804, 252901, 254972, 256990, 258947, 261040
]
private def ws2 : List ℕ := [
  973, 3045, 5007, 7150, 9106, 11202, 13380, 15448, 17482, 19602, 21630, 23791, 25818, 27883, 30102, 32188, 34267, 36406,
  38476, 40687, 42697, 44940, 47058, 49185, 51330, 53421, 55662, 57822, 59950, 61977, 64146, 66343, 68607, 70851, 73027, 75210,
  77286, 79561, 81678, 84003, 86092, 88398, 90510, 92830, 95085, 97276, 99532, 101688, 103903, 106251, 108517, 110563, 112923, 115278,
  117553, 119730, 121963, 124368, 126636, 128856, 131193, 133507, 135807, 138103, 140415, 142572, 144661, 147340, 149658, 151903, 154216, 156636,
  158977, 161188, 163638, 166023, 168231, 170632, 173086, 175420, 177607, 180093, 182551, 184861, 187333, 189693, 192045, 194452, 196837, 199288,
  201582, 204123, 206467, 208873, 211383, 213786, 216097, 218647, 221070, 223362, 226018, 228471, 230881, 233341, 235825, 238177, 240706, 243123,
  245727, 248041, 250683, 253101, 255693, 258207, 260703
]
private def ws3 : List ℕ := [
  857, 3569, 6051, 8418, 11016, 13661, 16196, 18722, 21207, 23733, 26324, 28803, 31428, 33993, 36579, 39173, 41723, 44283,
  46862, 49314, 51953, 54326, 57191, 59838, 62439, 65007, 67539, 70239, 72927, 75402, 78093, 80781, 83372, 85977, 88701, 91352,
  94004, 96683, 99294, 101987, 104673, 107243, 109614, 112593, 115344, 118058, 120746, 123432, 126066, 128853, 131487, 134259, 136992, 139572,
  142427, 145104, 147911, 150587, 153368, 156054, 158766, 161622, 164271, 167082, 169889, 172569, 175421, 178221, 180984, 183789, 186458, 189318,
  192086, 194948, 197696, 200412, 203337, 206013, 208947, 211739, 214647, 217346, 220313, 222986, 225983, 228824, 231633, 234566, 237438, 240287,
  243006, 246048, 248888, 251639, 254664, 257564, 260394
]
private def ws4 : List ℕ := [
  1198, 3899, 7018, 9857, 12710, 15667, 18524, 21574, 24494, 27458, 30377, 33302, 36233, 39212, 42089, 45047, 48083, 51005,
  53993, 56849, 59854, 62788, 65945, 68915, 71855, 74767, 77872, 80882, 83875, 86914, 89813, 92894, 96005, 99013, 102058, 105053,
  108097, 111158, 114037, 117272, 120194, 123088, 126445, 129523, 132548, 135644, 138500, 141730, 144925, 147962, 150995, 154217, 157019, 160388,
  163438, 166622, 169627, 172739, 176012, 179147, 182288, 185399, 188363, 191713, 194839, 198034, 201199, 204338, 207364, 210674, 213754, 216877,
  220175, 223382, 226583, 229780, 232963, 236209, 239185, 242645, 245449, 249067, 252302, 255497, 258653, 261907
]
private def ws5 : List ℕ := [
  3033, 6208, 9565, 12819, 16054, 19323, 22420, 25878, 29128, 32389, 35601, 38949, 42160, 45438, 48855, 52090, 55483, 58786,
  62005, 65410, 68730, 72055, 75375, 78693, 82011, 85348, 88578, 91801, 95091, 98799, 102150, 105331, 108745, 112206, 115530, 118993,
  122374, 125740, 129034, 132538, 135969, 139309, 142578, 146185, 149604, 152911, 156265, 159841, 163225, 166504, 170109, 173503, 177004, 180376,
  183994, 187383, 190891, 194386, 197656, 201330, 204714, 208123, 211744, 215124, 218718, 222196, 225709, 229249, 232791, 236229, 239814, 243300,
  246810, 250389, 253911, 257494, 260974
]
private def ws6 : List ℕ := [
  2414, 5964, 9339, 13065, 16679, 20217, 23817, 27302, 30872, 34554, 38106, 41726, 45279, 48834, 52461, 56106, 59712, 63324,
  66885, 70439, 74231, 77876, 81419, 85130, 88730, 92427, 95916, 99590, 103316, 107040, 110715, 114351, 118092, 121676, 125382, 129075,
  132792, 136334, 140219, 143865, 147555, 151320, 154932, 158795, 162507, 166172, 169932, 173550, 177299, 181166, 184904, 188691, 192176, 196155,
  199814, 203666, 207420, 211199, 215060, 218790, 222647, 226256, 230187, 233994, 237764, 241631, 245399, 249210, 253034, 256821, 260556
]
private def ws7 : List ℕ := [
  2375, 6172, 10042, 13837, 17707, 21625, 25486, 29348, 33230, 37073, 40853, 44750, 48601, 52513, 56398, 60382, 64283, 68095,
  72095, 75965, 79892, 83692, 87631, 91622, 95461, 99233, 103385, 107395, 111307, 115228, 119225, 123208, 127162, 131111, 134848, 138943,
  142966, 147022, 150935, 154970, 158753, 162917, 166978, 170927, 174836, 178886, 182996, 186880, 191017, 195053, 199133, 203167, 207143, 211213,
  215117, 219226, 223363, 227392, 231476, 235597, 239446, 243728, 247805, 251698, 256001, 259943
]
private def ws8 : List ℕ := [
  1978, 6067, 10191, 14316, 18364, 22422, 26652, 30817, 34861, 39057, 43177, 47344, 51348, 55539, 59778, 63952, 68019, 72283,
  76234, 80566, 84528, 88984, 93097, 97282, 101542, 105696, 109771, 114142, 118287, 122569, 126757, 130666, 135159, 139392, 143529, 147879,
  152142, 156384, 160618, 164847, 168924, 173379, 177601, 181836, 186192, 190434, 194781, 199017, 203278, 207646, 211912, 216201, 220503, 224848,
  229149, 233166, 237804, 241963, 246363, 250747, 255097, 259336
]
private def ws9 : List ℕ := [
  1580, 5912, 10367, 14618, 19035, 23384, 27704, 32184, 36482, 40844, 45222, 49670, 53888, 58490, 62850, 67259, 71648, 76113,
  80523, 84893, 89070, 93792, 98108, 102672, 107088, 111558, 115967, 120222, 124877, 129174, 133818, 138158, 142748, 147215, 151743, 156099,
  160628, 165164, 169643, 174122, 178643, 183209, 187673, 192023, 196643, 201260, 205650, 210332, 214790, 219405, 223967, 228485, 232950, 237594,
  241980, 246713, 251309, 255810, 260417
]
private def ws10 : List ℕ := [
  2834, 7463, 12043, 16433, 21208, 25799, 30454, 35045, 39638, 44171, 48889, 53320, 58151, 62758, 67378, 72020, 76693, 81299,
  85976, 90550, 95273, 99815, 104540, 109195, 113959, 118658, 123316, 128069, 132749, 137435, 142111, 146854, 151516, 156238, 160964, 165524,
  170440, 175114, 179698, 184628, 189368, 194003, 198869, 203515, 208358, 212966, 217880, 222581, 227431, 232199, 236836, 241730, 246563, 251338,
  256058, 260956
]
private def ws11 : List ℕ := [
  3559, 8416, 13204, 18004, 22782, 27462, 32476, 37027, 42162, 46902, 51877, 56667, 61566, 66375, 71206, 76140, 81021, 85867,
  90732, 95575, 100476, 105397, 110275, 115066, 119887, 124902, 129885, 134776, 139597, 144631, 149551, 154527, 159430, 164281, 169276, 174261,
  179002, 184161, 189085, 194091, 199054, 203731, 208965, 213946, 218800, 223815, 228795, 233836, 238824, 243874, 248907, 253900, 258792
]
private def ws12 : List ℕ := [
  1761, 6815, 11652, 16796, 21792, 26945, 31832, 36927, 42050, 47063, 52172, 57095, 62307, 67097, 72270, 77510, 82575, 87471,
  92756, 97833, 102956, 107907, 113058, 118166, 123341, 128495, 133277, 138686, 143760, 148968, 153885, 159258, 164196, 169571, 174680, 179880,
  185027, 190172, 195342, 200546, 205725, 210902, 216083, 221277, 226421, 231647, 236858, 242067, 247158, 252482, 257673
]
private def ws13 : List ℕ := [
  658, 5992, 11144, 16303, 21679, 26654, 32177, 37402, 42608, 47848, 53146, 58393, 63716, 68986, 74234, 79469, 84706, 90053,
  95356, 100709, 106013, 111161, 116606, 121858, 127238, 132581, 137837, 143206, 148472, 153716, 159199, 164488, 169867, 175211, 180481, 185744,
  191351, 196603, 202109, 207466, 212698, 218221, 223558, 228944, 234338, 239827, 245188, 250574, 256003, 261388
]
private def ws14 : List ℕ := [
  4722, 10158, 15292, 20923, 26373, 31663, 37315, 42679, 48153, 53622, 59119, 64363, 70069, 75528, 80917, 86494, 91819, 97473,
  102943, 108459, 113979, 119305, 124990, 130389, 136005, 141342, 146997, 152482, 158064, 163650, 169173, 174579, 180240, 185617, 191307, 196953,
  202458, 207993, 213535, 219195, 224812, 230392, 235939, 241584, 247167, 252709, 258277
]
private def ws15 : List ℕ := [
  1785, 7449, 13059, 18578, 24284, 29928, 35544, 41195, 46826, 52500, 58136, 63713, 69179, 75114, 80669, 86430, 91988, 97754,
  103419, 109011, 114821, 120540, 126120, 131898, 137604, 143351, 149013, 154743, 160359, 166218, 171896, 177600, 183314, 188796, 194684, 200408,
  206349, 212153, 217860, 223503, 229281, 235155, 240528, 246611, 252543, 258164
]
private def ws16 : List ℕ := [
  1994, 7661, 13514, 19247, 24937, 30937, 36820, 42616, 48454, 54274, 60080, 65950, 71806, 77560, 83390, 89344, 95167, 100505,
  106867, 112642, 118456, 124505, 130427, 136316, 142205, 147952, 153925, 159544, 165764, 171707, 177536, 183445, 189391, 195355, 201221, 207044,
  213112, 219047, 224921, 230989, 236819, 242827, 248839, 254680, 260747
]
private def ws17 : List ℕ := [
  4621, 10587, 16386, 22546, 28495, 34546, 40486, 46488
]

-- 18 independent 32 KiB segmented SWAR sieve + pop1024 + trial-division checks
private theorem seg0_ok : checkSeg oddPrimes 0 1 43390 ws0 = true := by decide +kernel
private theorem seg1_ok : checkSeg oddPrimes 262144 43390 82025 ws1 = true := by decide +kernel
private theorem seg2_ok : checkSeg oddPrimes 524288 82025 119268 ws2 = true := by decide +kernel
private theorem seg3_ok : checkSeg oddPrimes 786432 119268 155611 ws3 = true := by decide +kernel
private theorem seg4_ok : checkSeg oddPrimes 1048576 155611 191308 ws4 = true := by decide +kernel
private theorem seg5_ok : checkSeg oddPrimes 1310720 191308 226549 ws5 = true := by decide +kernel
private theorem seg6_ok : checkSeg oddPrimes 1572864 226549 261378 ws6 = true := by decide +kernel
private theorem seg7_ok : checkSeg oddPrimes 1835008 261378 295947 ws7 = true := by decide +kernel
private theorem seg8_ok : checkSeg oddPrimes 2097152 295947 330177 ws8 = true := by decide +kernel
private theorem seg9_ok : checkSeg oddPrimes 2359296 330177 364195 ws9 = true := by decide +kernel
private theorem seg10_ok : checkSeg oddPrimes 2621440 364195 397906 ws10 = true := by decide +kernel
private theorem seg11_ok : checkSeg oddPrimes 2883584 397906 431502 ws11 = true := by decide +kernel
private theorem seg12_ok : checkSeg oddPrimes 3145728 431502 464881 ws12 = true := by decide +kernel
private theorem seg13_ok : checkSeg oddPrimes 3407872 464881 498177 ws13 = true := by decide +kernel
private theorem seg14_ok : checkSeg oddPrimes 3670016 498177 531252 ws14 = true := by decide +kernel
private theorem seg15_ok : checkSeg oddPrimes 3932160 531252 564163 ws15 = true := by decide +kernel
private theorem seg16_ok : checkSeg oddPrimes 4194304 564163 597016 ws16 = true := by decide +kernel
private theorem seg17_ok : checkSeg oddPrimes 4456448 597016 629686 ws17 = true := by decide +kernel

private def allQs : List ℕ :=
  ws0.map (fun i => 2 * (0 + i) + 1) ++ ws1.map (fun i => 2 * (262144 + i) + 1) ++ ws2.map (fun i => 2 * (524288 + i) + 1) ++ ws3.map (fun i => 2 * (786432 + i) + 1) ++ ws4.map (fun i => 2 * (1048576 + i) + 1) ++ ws5.map (fun i => 2 * (1310720 + i) + 1) ++ ws6.map (fun i => 2 * (1572864 + i) + 1) ++ ws7.map (fun i => 2 * (1835008 + i) + 1) ++ ws8.map (fun i => 2 * (2097152 + i) + 1) ++ ws9.map (fun i => 2 * (2359296 + i) + 1) ++ ws10.map (fun i => 2 * (2621440 + i) + 1) ++ ws11.map (fun i => 2 * (2883584 + i) + 1) ++ ws12.map (fun i => 2 * (3145728 + i) + 1) ++ ws13.map (fun i => 2 * (3407872 + i) + 1) ++ ws14.map (fun i => 2 * (3670016 + i) + 1) ++ ws15.map (fun i => 2 * (3932160 + i) + 1) ++ ws16.map (fun i => 2 * (4194304 + i) + 1) ++ ws17.map (fun i => 2 * (4456448 + i) + 1)

private theorem cover_ok : checkCover 5000 1 3000 allQs = true := by decide +kernel

private lemma mem_append_all {P : ℕ → Prop} {l1 l2 : List ℕ}
    (h1 : ∀ x ∈ l1, P x) (h2 : ∀ x ∈ l2, P x) : ∀ x ∈ l1 ++ l2, P x := by
  intro x hx; rcases List.mem_append.mp hx with h | h
  · exact h1 x h
  · exact h2 x h

private lemma mem_map_all {P : ℕ → Prop} {f : ℕ → ℕ} {l : List ℕ}
    (h : ∀ i ∈ l, P (f i)) : ∀ x ∈ l.map f, P x := by
  intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact h i hi

private theorem solve : OMA.R_oeis_a263206_R1.H1 := by
  have hK : K = 262144 := rfl
  have ⟨hc1, hw0⟩ := checkSeg_sound_zero (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) 43390 ws0 seg0_ok
  have ⟨hc2, hw1⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 262144) (by omega) 43390 82025 ws1 (by rw [← hc1]; rfl) seg1_ok
  have ⟨hc3, hw2⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 524288) (by omega) 82025 119268 ws2 (by rw [← hc2]; rfl) seg2_ok
  have ⟨hc4, hw3⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 786432) (by omega) 119268 155611 ws3 (by rw [← hc3]; rfl) seg3_ok
  have ⟨hc5, hw4⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 1048576) (by omega) 155611 191308 ws4 (by rw [← hc4]; rfl) seg4_ok
  have ⟨hc6, hw5⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 1310720) (by omega) 191308 226549 ws5 (by rw [← hc5]; rfl) seg5_ok
  have ⟨hc7, hw6⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 1572864) (by omega) 226549 261378 ws6 (by rw [← hc6]; rfl) seg6_ok
  have ⟨hc8, hw7⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 1835008) (by omega) 261378 295947 ws7 (by rw [← hc7]; rfl) seg7_ok
  have ⟨hc9, hw8⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 2097152) (by omega) 295947 330177 ws8 (by rw [← hc8]; rfl) seg8_ok
  have ⟨hc10, hw9⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 2359296) (by omega) 330177 364195 ws9 (by rw [← hc9]; rfl) seg9_ok
  have ⟨hc11, hw10⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 2621440) (by omega) 364195 397906 ws10 (by rw [← hc10]; rfl) seg10_ok
  have ⟨hc12, hw11⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 2883584) (by omega) 397906 431502 ws11 (by rw [← hc11]; rfl) seg11_ok
  have ⟨hc13, hw12⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 3145728) (by omega) 431502 464881 ws12 (by rw [← hc12]; rfl) seg12_ok
  have ⟨hc14, hw13⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 3407872) (by omega) 464881 498177 ws13 (by rw [← hc13]; rfl) seg13_ok
  have ⟨hc15, hw14⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 3670016) (by omega) 498177 531252 ws14 (by rw [← hc14]; rfl) seg14_ok
  have ⟨hc16, hw15⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 3932160) (by omega) 531252 564163 ws15 (by rw [← hc15]; rfl) seg15_ok
  have ⟨hc17, hw16⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 4194304) (by omega) 564163 597016 ws16 (by rw [← hc16]; rfl) seg16_ok
  have ⟨hc18, hw17⟩ := checkSeg_sound_pos (ps := oddPrimes) oddPrimes_odd_prime (fun p hp ho hsq => oddPrimes_complete p hp ho (by by_contra hge; push Not at hge; have := Nat.mul_le_mul hge hge; omega)) (base := 4456448) (by omega) 597016 629686 ws17 (by rw [← hc17]; rfl) seg17_ok
  have hall : ∀ q ∈ allQs, q.Prime ∧ (Nat.primeCounting q).Prime :=
    mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_append_all (mem_map_all (fun i hi => by simpa using hw0 i hi)) (mem_map_all hw1)) (mem_map_all hw2)) (mem_map_all hw3)) (mem_map_all hw4)) (mem_map_all hw5)) (mem_map_all hw6)) (mem_map_all hw7)) (mem_map_all hw8)) (mem_map_all hw9)) (mem_map_all hw10)) (mem_map_all hw11)) (mem_map_all hw12)) (mem_map_all hw13)) (mem_map_all hw14)) (mem_map_all hw15)) (mem_map_all hw16)) (mem_map_all hw17)
  intro n hn0 hn
  exact checkCover_sound 5000 1 3000 allQs hall cover_ok n (by omega) (by omega)

end OMAProofA263206

theorem OMA.solution : OMA.R_oeis_a263206_R1.H1 := OMAProofA263206.solve
