-- Credit: @Qwer2077

import OMAReductions.R_oeis_a238289_R1

/-!
# Proof of oeis-a238289.R1.H1

For every `1 ≤ n ≤ 100`, certifies an explicit witness `0 < k < 3 * pr n + 9` such that
`pr (k * n) + pr ((k + 2) * n) = 2 * pr ((k + 1) * n)`, where `pr i = Nat.nth Nat.Prime (i - 1)`.
All 351 distinct prime-index identities `Nat.nth Nat.Prime i = p` (with `p < 851968`)
are certified via an `851968`-bit GMP-native Sieve of Eratosthenes and a 1024-bit SWAR parallel
popcount linear sweep over 832 blocks.
-/

namespace OMAProofA238289

open Finset OMA.S_oeis_a238289

private def M : ℕ := 851968
private def capM : ℕ := (1 <<< M) - 1

private theorem testBit_capM {x : ℕ} : capM.testBit x = decide (x < M) := by
  unfold capM
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private def doubleMask (cap : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => m
  | k + 1, sh, m =>
    if M ≤ sh then m
    else doubleMask cap k (sh + sh) ((m ||| (m <<< sh)) &&& cap)

private theorem doubleMask_spec {step : ℕ} (hs : 0 < step) :
    ∀ (k e m : ℕ),
      (∀ t < M, m.testBit t = true ↔ step ∣ t ∧ t < step * 2 ^ e) →
      ∀ t < M, (doubleMask capM k (step * 2 ^ e) m).testBit t = true ↔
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
      have hm' : ∀ u < M, ((m ||| (m <<< (step * 2 ^ e))) &&& capM).testBit u = true ↔
          step ∣ u ∧ u < step * 2 ^ (e + 1) := by
        intro u hu
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_capM,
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

private def sieveLoop : List ℕ → ℕ → ℕ
  | [], acc => acc
  | p :: ps, acc =>
    let mm := (doubleMask capM 20 p 1 <<< (p * p)) &&& capM
    sieveLoop ps (acc ||| mm)

private theorem sieveLoop_spec :
    ∀ (ps : List ℕ) (acc : ℕ), (∀ p ∈ ps, 0 < p) →
      ∀ x < M, (sieveLoop ps acc).testBit x = true ↔
        acc.testBit x = true ∨ ∃ p ∈ ps, p * p ≤ x ∧ p ∣ x
  | [], acc, _, x, _ => by simp [sieveLoop]
  | p :: ps, acc, hpos, x, hx => by
    have hp : 0 < p := hpos p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    simp only [sieveLoop]
    rw [sieveLoop_spec ps _ hps x hx]
    have hbase : ∀ t < M, (1 : ℕ).testBit t = true ↔ p ∣ t ∧ t < p * 2 ^ 0 := by
      intro t _; simp only [pow_zero, mul_one]
      cases t with
      | zero => simp [hp]
      | succ m =>
        simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by omega : 1 < 2), Nat.zero_testBit,
          Bool.false_eq_true, false_iff, not_and, not_lt]
        intro hd; exact Nat.le_of_dvd (Nat.succ_pos m) hd
    have hdm := doubleMask_spec hp 20 0 1 hbase
    simp only [pow_zero, mul_one, zero_add] at hdm
    have hmm : (((doubleMask capM 20 p 1) <<< (p * p)) &&& capM).testBit x = true ↔
        p * p ≤ x ∧ p ∣ x := by
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, testBit_capM, decide_eq_true hx,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨hle, h⟩
        obtain ⟨hd, _⟩ := (hdm (x - p * p) (by omega)).mp h
        exact ⟨hle, by rw [← Nat.sub_add_cancel hle]; exact dvd_add hd (dvd_mul_left p p)⟩
      · intro ⟨hle, hd⟩
        refine ⟨hle, (hdm (x - p * p) (by omega)).mpr ⟨?_, ?_⟩⟩
        · exact (Nat.dvd_sub_iff_left hle (dvd_mul_left p p)).mpr hd
        · have : M ≤ 2 ^ 20 := by decide
          have : 2 ^ 20 ≤ p * 2 ^ 20 := Nat.le_mul_of_pos_left _ hp
          omega
    simp only [Nat.testBit_or, Bool.or_eq_true, hmm, List.mem_cons, exists_eq_or_imp, or_assoc]

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919]

private def primesLt31 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

private theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  have hmem : ∀ q < 31, q.Prime → q ∈ primesLt31 := by decide +kernel
  have hchk : smallPrimes.all (fun p => 2 ≤ p && p < 961 &&
      primesLt31.all (fun q => if q * q ≤ p then p % q != 0 else true)) = true := by
    decide +kernel
  intro p hp
  have h1 := List.all_eq_true.mp hchk p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  by_contra hnp
  set q := p.minFac
  have hqp := Nat.minFac_prime (by omega : p ≠ 1)
  have hqsq : q * q ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have h2 := List.all_eq_true.mp h1.2 q (hmem q (by nlinarith) hqp)
  rw [if_pos hqsq] at h2
  simp only [bne_iff_ne, ne_eq] at h2
  exact h2 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

private theorem prime_le_923_mem : ∀ p < 924, p.Prime → p ∈ smallPrimes := by
  have hpr : ∀ q ∈ primesLt31, q.Prime := by decide
  have hchk : (List.range 924).all (fun p =>
      if 2 ≤ p && primesLt31.all (fun q => if q * q ≤ p then p % q != 0 else true)
      then smallPrimes.elem p else true) = true := by
    decide +kernel
  intro p hp hpp
  have h1 := List.all_eq_true.mp hchk p (List.mem_range.mpr hp)
  have hcond : (2 ≤ p && primesLt31.all (fun q => if q * q ≤ p then p % q != 0 else true)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hpp.two_le, fun q hq => ?_⟩
    split_ifs with hsq
    · simp only [bne_iff_ne, ne_eq]
      intro hm
      have heq := (Nat.prime_dvd_prime_iff_eq (hpr q hq) hpp).mp (Nat.dvd_of_mod_eq_zero hm)
      subst heq; have hq2 := hpp.two_le; have h2 := Nat.mul_le_mul_left q hq2; omega
    · rfl
  rw [if_pos hcond] at h1
  exact List.mem_of_elem_eq_true h1

private def primeMask : ℕ := capM ^^^ sieveLoop smallPrimes 3

private theorem primeMask_spec {x : ℕ} (hx : x < M) :
    primeMask.testBit x = true ↔ x.Prime := by
  unfold primeMask
  rw [Nat.testBit_xor, testBit_capM, decide_eq_true hx, Bool.true_xor, Bool.not_eq_true']
  have hpos : ∀ p ∈ smallPrimes, 0 < p := fun p hp => (smallPrimes_prime p hp).pos
  have hsl := sieveLoop_spec smallPrimes 3 hpos x hx
  constructor
  · intro hf
    have hnot : ¬ ((3 : ℕ).testBit x = true ∨ ∃ p ∈ smallPrimes, p * p ≤ x ∧ p ∣ x) := by
      rw [← hsl, hf]; decide
    push Not at hnot
    have hx2 : 2 ≤ x := by
      rcases x with _ | _ | k
      · exact absurd (by decide : (3 : ℕ).testBit 0 = true) hnot.1
      · exact absurd (by decide : (3 : ℕ).testBit 1 = true) hnot.1
      · omega
    by_contra hnp
    set q := x.minFac
    have hqp := Nat.minFac_prime (by omega : x ≠ 1)
    have hqsq : q * q ≤ x := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hq924 : q < 924 := by have : M = 851968 := rfl; nlinarith
    exact hnot.2 q (prime_le_923_mem q hq924 hqp) hqsq (Nat.minFac_dvd x)
  · intro hxp
    cases h : (sieveLoop smallPrimes 3).testBit x with
    | false => rfl
    | true =>
      exfalso
      rcases hsl.mp h with h3 | ⟨p, hp, hpsq, hpd⟩
      · have hx2 := hxp.two_le
        have : (3 : ℕ).testBit x = false := by
          rcases x with _ | _ | k
          · omega
          · omega
          · simp [Nat.testBit_succ]
        rw [this] at h3; cases h3
      · have heq := (Nat.prime_dvd_prime_iff_eq (smallPrimes_prime p hp) hxp).mp hpd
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

private def mask1024 : ℕ := (1 <<< 1024) - 1

private theorem count_primes_add_block {base off : ℕ} (hoff : off ≤ 1024) (hbd : base + off ≤ M) :
    Nat.count Nat.Prime (base + off) = Nat.count Nat.Prime base +
      pop1024 (((primeMask >>> base) &&& mask1024) &&& ((1 <<< off) - 1)) := by
  have hwlt : ((primeMask >>> base) &&& mask1024) &&& ((1 <<< off) - 1) < 2 ^ 1024 := by
    apply Nat.lt_of_le_of_lt (Nat.and_le_left ..)
    apply Nat.lt_of_le_of_lt (Nat.and_le_right ..)
    unfold mask1024; rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.sub_lt (pow_pos (by omega) _) (by omega)
  rw [pop1024_spec hwlt, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have hsplit : (range (base + off)).filter Nat.Prime =
      (range base).filter Nat.Prime ∪
        ((range off).filter (fun i => (base + i).Prime)).image (base + ·) := by
    ext x; simp only [mem_union, mem_filter, mem_range, mem_image]
    constructor
    · intro ⟨hx, hxp⟩
      by_cases hb : x < base
      · left; exact ⟨hb, hxp⟩
      · right; exact ⟨x - base, ⟨by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩,
          Nat.add_sub_cancel' (by omega)⟩
    · rintro (⟨hx, hxp⟩ | ⟨i, ⟨hi, hip⟩, rfl⟩)
      · exact ⟨by omega, hxp⟩
      · exact ⟨by omega, hip⟩
  have hdisj : Disjoint ((range base).filter Nat.Prime)
      (((range off).filter (fun i => (base + i).Prime)).image (base + ·)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [mem_filter, mem_range, mem_image] at hx1 hx2
    obtain ⟨i, _, rfl⟩ := hx2; omega
  rw [hsplit, card_union_of_disjoint hdisj, card_image_of_injective _ (fun _ _ h => by omega)]
  apply congrArg (Nat.add _)
  have hfilt : ((range off).filter (fun i => (base + i).Prime)).card =
      ∑ i ∈ range 1024, if i < off ∧ (base + i).Prime then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, sum_filter]
    symm
    calc ∑ i ∈ range 1024, (if i < off ∧ (base + i).Prime then 1 else 0)
        = ∑ i ∈ range off, (if i < off ∧ (base + i).Prime then 1 else 0) := by
          symm
          apply Finset.sum_subset (range_mono hoff)
          intro i _ hi; rw [mem_range] at hi; exact if_neg (fun h => hi h.1)
      _ = ∑ i ∈ range off, (if (base + i).Prime then 1 else 0) :=
          Finset.sum_congr rfl fun i hi => by
            rw [mem_range] at hi; simp only [hi, true_and]
  rw [hfilt]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have htb : (((primeMask >>> base) &&& mask1024) &&& ((1 <<< off) - 1)).testBit i = true ↔
      i < off ∧ (base + i).Prime := by
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight]
    have hm1 : mask1024.testBit i = true := by
      unfold mask1024; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hi
    have hm2 : ((1 <<< off) - 1).testBit i = decide (i < off) := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    rw [hm1, Bool.and_true, hm2, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨hpm, hio⟩; exact ⟨hio, (primeMask_spec (by omega)).mp hpm⟩
    · intro ⟨hio, hip⟩; exact ⟨(primeMask_spec (by omega)).mpr hip, hio⟩
  by_cases h : i < off ∧ (base + i).Prime
  · rw [if_pos h, if_pos (htb.mpr h)]
  · have hf : ¬ (((primeMask >>> base) &&& mask1024) &&& ((1 <<< off) - 1)).testBit i = true :=
      fun ht => h (htb.mp ht)
    rw [if_neg h, if_neg hf]

private def checkBlockQ (word base cnt : ℕ) : List (ℕ × ℕ) → Bool × List (ℕ × ℕ)
  | [] => (true, [])
  | (p, idx) :: rest =>
    if p < base + 1024 then
      let off := p - base
      if base ≤ p && word.testBit off && (cnt + pop1024 (word &&& ((1 <<< off) - 1)) == idx) then
        checkBlockQ word base cnt rest
      else (false, [])
    else (true, (p, idx) :: rest)

private theorem checkBlockQ_sound {base : ℕ} (hbd : base + 1024 ≤ M) :
    ∀ (qs : List (ℕ × ℕ)),
      (checkBlockQ ((primeMask >>> base) &&& mask1024) base (Nat.count Nat.Prime base) qs).1 = true →
      ∀ q ∈ qs,
        q ∈ (checkBlockQ ((primeMask >>> base) &&& mask1024) base (Nat.count Nat.Prime base) qs).2 ∨
          Nat.nth Nat.Prime q.2 = q.1
  | [], _, _, h => by cases h
  | (p, idx) :: rest, h, q, hq => by
    simp only [checkBlockQ] at h ⊢
    split_ifs at h ⊢ with hlt hok
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨⟨hpge, htb⟩, hcnt_eq⟩ := hok
      have hoff : p - base < 1024 := by omega
      have hpp : p.Prime := by
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, mask1024, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow_sub_one, decide_eq_true hoff, Bool.and_true] at htb
        rw [Nat.add_sub_cancel' hpge] at htb
        exact (primeMask_spec (by omega)).mp htb
      have hcnt : Nat.count Nat.Prime p = idx := by
        have := count_primes_add_block (base := base) (off := p - base) (by omega) (by omega)
        rw [Nat.add_sub_cancel' hpge] at this; omega
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inr (by rw [← hcnt, Nat.nth_count hpp])
      · exact checkBlockQ_sound hbd rest h q hq'
    · exact Or.inl hq

private def sweepBlocks : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, _, qs => qs.isEmpty
  | k + 1, rem, base, cnt, qs =>
    let word := rem &&& mask1024
    let res := checkBlockQ word base cnt qs
    if res.1 then
      sweepBlocks k (rem >>> 1024) (base + 1024) (cnt + pop1024 word) res.2
    else false

private theorem sweepBlocks_sound :
    ∀ (k base : ℕ) (qs : List (ℕ × ℕ)),
      base + k * 1024 ≤ M →
      sweepBlocks k (primeMask >>> base) base (Nat.count Nat.Prime base) qs = true →
      ∀ q ∈ qs, Nat.nth Nat.Prime q.2 = q.1
  | 0, _, qs, _, h, q, hq => by
    simp only [sweepBlocks, List.isEmpty_iff] at h; subst h; cases hq
  | k + 1, base, qs, hbd, h, q, hq => by
    simp only [sweepBlocks] at h
    split_ifs at h with h1
    · rcases checkBlockQ_sound (by omega) qs h1 q hq with hmem | hok
      · have hsh : (primeMask >>> base) >>> 1024 = primeMask >>> (base + 1024) := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← pow_add]
        have hcnt : Nat.count Nat.Prime base + pop1024 ((primeMask >>> base) &&& mask1024) =
            Nat.count Nat.Prime (base + 1024) := by
          have := count_primes_add_block (base := base) (off := 1024) le_rfl (by omega)
          have hand : ((primeMask >>> base) &&& mask1024) &&& ((1 <<< 1024) - 1) =
              (primeMask >>> base) &&& mask1024 := by
            change ((primeMask >>> base) &&& mask1024) &&& mask1024 = _
            rw [Nat.and_assoc, Nat.and_self]
          rw [hand] at this; exact this.symm
        rw [hsh, hcnt] at h
        exact sweepBlocks_sound k (base + 1024) _ (by linarith) h q hmem
      · exact hok

private def allQueries : List (ℕ × ℕ) := [
  (2, 0),
  (3, 1),
  (5, 2),
  (7, 3),
  (11, 4),
  (13, 5),
  (17, 6),
  (19, 7),
  (23, 8),
  (29, 9),
  (31, 10),
  (37, 11),
  (41, 12),
  (43, 13),
  (47, 14),
  (53, 15),
  (59, 16),
  (61, 17),
  (67, 18),
  (71, 19),
  (73, 20),
  (79, 21),
  (83, 22),
  (89, 23),
  (97, 24),
  (101, 25),
  (103, 26),
  (107, 27),
  (109, 28),
  (113, 29),
  (127, 30),
  (131, 31),
  (137, 32),
  (139, 33),
  (149, 34),
  (151, 35),
  (157, 36),
  (163, 37),
  (167, 38),
  (173, 39),
  (179, 40),
  (181, 41),
  (191, 42),
  (193, 43),
  (197, 44),
  (199, 45),
  (211, 46),
  (223, 47),
  (227, 48),
  (229, 49),
  (233, 50),
  (239, 51),
  (241, 52),
  (251, 53),
  (257, 54),
  (263, 55),
  (269, 56),
  (271, 57),
  (277, 58),
  (281, 59),
  (283, 60),
  (293, 61),
  (307, 62),
  (311, 63),
  (313, 64),
  (317, 65),
  (331, 66),
  (337, 67),
  (347, 68),
  (349, 69),
  (353, 70),
  (359, 71),
  (367, 72),
  (373, 73),
  (379, 74),
  (383, 75),
  (389, 76),
  (397, 77),
  (401, 78),
  (409, 79),
  (419, 80),
  (421, 81),
  (431, 82),
  (433, 83),
  (439, 84),
  (443, 85),
  (449, 86),
  (457, 87),
  (461, 88),
  (463, 89),
  (467, 90),
  (479, 91),
  (487, 92),
  (491, 93),
  (499, 94),
  (503, 95),
  (509, 96),
  (521, 97),
  (523, 98),
  (541, 99),
  (593, 107),
  (643, 116),
  (659, 119),
  (701, 125),
  (719, 127),
  (733, 129),
  (743, 131),
  (823, 142),
  (827, 143),
  (829, 144),
  (863, 149),
  (941, 159),
  (953, 161),
  (1033, 173),
  (1117, 186),
  (1163, 191),
  (1213, 197),
  (1223, 199),
  (1237, 202),
  (1249, 203),
  (1381, 220),
  (1453, 230),
  (1549, 243),
  (1553, 244),
  (1583, 249),
  (1693, 263),
  (1747, 271),
  (1811, 279),
  (1877, 287),
  (1931, 293),
  (2003, 303),
  (2011, 304),
  (2017, 305),
  (2129, 319),
  (2267, 335),
  (2287, 339),
  (2309, 342),
  (2357, 349),
  (2473, 365),
  (2657, 383),
  (2801, 407),
  (2843, 412),
  (2887, 417),
  (2903, 419),
  (2963, 426),
  (2971, 428),
  (3011, 431),
  (3079, 439),
  (3187, 450),
  (3221, 455),
  (3271, 461),
  (3389, 476),
  (3607, 503),
  (3671, 511),
  (3673, 512),
  (3739, 521),
  (3821, 529),
  (4003, 551),
  (4057, 559),
  (4157, 571),
  (4211, 575),
  (4253, 582),
  (4357, 594),
  (4547, 615),
  (4591, 620),
  (4657, 629),
  (4729, 637),
  (4751, 639),
  (4789, 643),
  (4813, 647),
  (4937, 659),
  (4987, 666),
  (5179, 689),
  (5233, 695),
  (5443, 719),
  (5711, 751),
  (5737, 753),
  (5939, 779),
  (6073, 791),
  (6131, 798),
  (6299, 818),
  (6551, 845),
  (6577, 850),
  (6659, 857),
  (6907, 887),
  (7237, 924),
  (10163, 1247),
  (10303, 1263),
  (10531, 1287),
  (10987, 1333),
  (11059, 1339),
  (11083, 1342),
  (11087, 1343),
  (11251, 1359),
  (11443, 1379),
  (11863, 1421),
  (12011, 1439),
  (12739, 1519),
  (12919, 1538),
  (13099, 1557),
  (13633, 1611),
  (14143, 1663),
  (14419, 1689),
  (14653, 1715),
  (15013, 1754),
  (15607, 1819),
  (15733, 1833),
  (15859, 1847),
  (16111, 1875),
  (16363, 1897),
  (16633, 1923),
  (16903, 1949),
  (20357, 2299),
  (20627, 2324),
  (20897, 2349),
  (21401, 2402),
  (22259, 2491),
  (22409, 2507),
  (22709, 2536),
  (23117, 2580),
  (23159, 2583),
  (23291, 2595),
  (23873, 2654),
  (23909, 2659),
  (26399, 2899),
  (27449, 2999),
  (28499, 3099),
  (29033, 3158),
  (29921, 3239),
  (30559, 3299),
  (30809, 3320),
  (30871, 3329),
  (31079, 3347),
  (31183, 3359),
  (31721, 3409),
  (32363, 3471),
  (32423, 3479),
  (32491, 3485),
  (32917, 3527),
  (33317, 3566),
  (33331, 3568),
  (33343, 3569),
  (34171, 3651),
  (34211, 3653),
  (34213, 3654),
  (34549, 3691),
  (35083, 3739),
  (35323, 3762),
  (36097, 3833),
  (38501, 4058),
  (38921, 4099),
  (39341, 4140),
  (40829, 4274),
  (41399, 4331),
  (41969, 4388),
  (44263, 4605),
  (45307, 4699),
  (46351, 4793),
  (47119, 4859),
  (47389, 4886),
  (47659, 4913),
  (48049, 4949),
  (48541, 4994),
  (49033, 5039),
  (52813, 5389),
  (53881, 5487),
  (54949, 5585),
  (61043, 6149),
  (61813, 6215),
  (61991, 6231),
  (62533, 6277),
  (62653, 6289),
  (62939, 6313),
  (63493, 6363),
  (64453, 6449),
  (73681, 7275),
  (74449, 7343),
  (75013, 7394),
  (75217, 7411),
  (75577, 7445),
  (76487, 7523),
  (76919, 7561),
  (77351, 7599),
  (83177, 8119),
  (83813, 8175),
  (84449, 8231),
  (84523, 8240),
  (85333, 8307),
  (86143, 8374),
  (89269, 8645),
  (89983, 8711),
  (90263, 8741),
  (90641, 8772),
  (90697, 8777),
  (91019, 8803),
  (96233, 9270),
  (96953, 9330),
  (97103, 9343),
  (97463, 9373),
  (97973, 9416),
  (101089, 9679),
  (101653, 9734),
  (102217, 9789),
  (105913, 10097),
  (106349, 10136),
  (106501, 10151),
  (107089, 10205),
  (107441, 10229),
  (108533, 10322),
  (118399, 11164),
  (119299, 11241),
  (120199, 11318),
  (137251, 12779),
  (138337, 12869),
  (139423, 12959),
  (150617, 13903),
  (151637, 13991),
  (152657, 14079),
  (178603, 16211),
  (179533, 16295),
  (180463, 16379),
  (189617, 17135),
  (190403, 17198),
  (191189, 17261),
  (222289, 19799),
  (223219, 19874),
  (224149, 19949),
  (259537, 22799),
  (260569, 22879),
  (261601, 22959),
  (292703, 25439),
  (293507, 25499),
  (294311, 25559),
  (379909, 32291),
  (381169, 32383),
  (382429, 32475),
  (630593, 51380),
  (631901, 51479),
  (633209, 51578),
  (634937, 51713),
  (635969, 51791),
  (637001, 51869),
  (643507, 52324),
  (644647, 52415),
  (645787, 52506),
  (690919, 55871),
  (692221, 55968),
  (693523, 56065),
  (848933, 67544),
  (850253, 67639),
  (851573, 67734)
]

set_option maxRecDepth 8192 in
private theorem allQueries_ok :
    sweepBlocks 832 primeMask 0 0 allQueries = true := by
  decide +kernel

private theorem query_sound {p idx : ℕ} (h : (p, idx) ∈ allQueries) :
    Nat.nth Nat.Prime idx = p :=
  sweepBlocks_sound 832 0 allQueries (by decide)
    (by simpa [Nat.count_zero] using allQueries_ok) (p, idx) h

private def witnesses : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (1, 2, 2, 3, 5, 7),
  (2, 2, 3, 7, 13, 19),
  (3, 17, 5, 233, 251, 269),
  (4, 4, 7, 53, 71, 89),
  (5, 1, 11, 11, 29, 47),
  (6, 1, 13, 13, 37, 61),
  (7, 59, 17, 2843, 2903, 2963),
  (8, 3, 19, 89, 131, 173),
  (9, 56, 23, 3607, 3673, 3739),
  (10, 1, 29, 29, 71, 113),
  (11, 39, 31, 2971, 3079, 3187),
  (12, 10, 37, 659, 743, 827),
  (13, 9, 41, 643, 733, 823),
  (14, 130, 43, 15607, 15733, 15859),
  (15, 2, 47, 113, 197, 281),
  (16, 18, 53, 1877, 2003, 2129),
  (17, 11, 59, 1117, 1249, 1381),
  (18, 7, 61, 701, 827, 953),
  (19, 80, 67, 12739, 12919, 13099),
  (20, 67, 71, 11059, 11251, 11443),
  (21, 2, 73, 181, 307, 433),
  (22, 19, 79, 2887, 3079, 3271),
  (23, 27, 83, 4591, 4789, 4987),
  (24, 17, 89, 2801, 3011, 3221),
  (25, 92, 97, 20357, 20627, 20897),
  (26, 73, 101, 16363, 16633, 16903),
  (27, 180, 103, 47119, 47389, 47659),
  (28, 65, 107, 15607, 15859, 16111),
  (29, 5, 109, 829, 1033, 1237),
  (30, 110, 113, 30559, 30871, 31183),
  (31, 282, 127, 90263, 90641, 91019),
  (32, 4, 131, 719, 941, 1163),
  (33, 6, 137, 1213, 1453, 1693),
  (34, 8, 139, 1747, 2017, 2287),
  (35, 16, 149, 4057, 4357, 4657),
  (36, 2, 151, 359, 593, 827),
  (37, 23, 157, 6577, 6907, 7237),
  (38, 198, 163, 76487, 76919, 77351),
  (39, 20, 167, 5939, 6299, 6659),
  (40, 3, 173, 659, 941, 1223),
  (41, 99, 179, 38501, 38921, 39341),
  (42, 83, 181, 32491, 32917, 33343),
  (43, 217, 191, 96953, 97463, 97973),
  (44, 13, 193, 4157, 4547, 4937),
  (45, 110, 197, 48049, 48541, 49033),
  (46, 28, 199, 10531, 10987, 11443),
  (47, 16, 211, 5711, 6131, 6551),
  (48, 6, 223, 1877, 2267, 2657),
  (49, 5, 227, 1553, 1931, 2309),
  (50, 3, 229, 863, 1223, 1583),
  (51, 144, 233, 74449, 75013, 75577),
  (52, 31, 239, 13633, 14143, 14653),
  (53, 9, 241, 3389, 3821, 4253),
  (54, 187, 251, 105913, 106501, 107089),
  (55, 176, 257, 101089, 101653, 102217),
  (56, 145, 263, 83177, 83813, 84449),
  (57, 75, 269, 40829, 41399, 41969),
  (58, 11, 271, 4729, 5233, 5737),
  (59, 43, 277, 22709, 23291, 23873),
  (60, 424, 281, 292703, 293507, 294311),
  (61, 4, 283, 1549, 2011, 2473),
  (62, 54, 293, 31079, 31721, 32363),
  (63, 272, 307, 189617, 190403, 191189),
  (64, 8, 311, 3671, 4211, 4751),
  (65, 26, 313, 14419, 15013, 15607),
  (66, 131, 317, 89269, 89983, 90697),
  (67, 123, 331, 84523, 85333, 86143),
  (68, 107, 337, 73681, 74449, 75217),
  (69, 8, 347, 4003, 4591, 5179),
  (70, 4, 349, 1811, 2357, 2903),
  (71, 52, 353, 34549, 35323, 36097),
  (72, 9, 359, 4813, 5443, 6073),
  (73, 127, 367, 96233, 97103, 97973),
  (74, 84, 373, 61813, 62653, 63493),
  (75, 264, 379, 222289, 223219, 224149),
  (76, 33, 383, 22409, 23159, 23909),
  (77, 145, 389, 118399, 119299, 120199),
  (78, 663, 397, 634937, 635969, 637001),
  (79, 16, 401, 10303, 11083, 11863),
  (80, 285, 409, 259537, 260569, 261601),
  (81, 39, 419, 29033, 29921, 30809),
  (82, 75, 421, 61043, 61991, 62939),
  (83, 42, 431, 32491, 33331, 34171),
  (84, 193, 433, 178603, 179533, 180463),
  (85, 42, 439, 33343, 34213, 35083),
  (86, 73, 443, 62533, 63493, 64453),
  (87, 40, 449, 32423, 33317, 34211),
  (88, 158, 457, 150617, 151637, 152657),
  (89, 27, 461, 21401, 22259, 23117),
  (90, 142, 463, 137251, 138337, 139423),
  (91, 575, 467, 643507, 644647, 645787),
  (92, 351, 479, 379909, 381169, 382429),
  (93, 109, 487, 106349, 107441, 108533),
  (94, 49, 491, 44263, 45307, 46351),
  (95, 711, 499, 848933, 850253, 851573),
  (96, 13, 503, 10163, 11087, 12011),
  (97, 576, 509, 690919, 692221, 693523),
  (98, 55, 521, 52813, 53881, 54949),
  (99, 519, 523, 630593, 631901, 633209),
  (100, 29, 541, 26399, 27449, 28499)
]

private def checkWitnesses : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | i, (n, k, pn, p1, p2, p3) :: rest =>
    (n == i) && (0 < k) && (k < 3 * pn + 9) && (p1 + p3 == 2 * p2) &&
    allQueries.elem (pn, n - 1) &&
    allQueries.elem (p1, k * n - 1) &&
    allQueries.elem (p2, (k + 1) * n - 1) &&
    allQueries.elem (p3, (k + 2) * n - 1) &&
    checkWitnesses (i + 1) rest

private theorem witnesses_len : witnesses.length = 100 := by decide

set_option maxRecDepth 4096 in
private theorem witnesses_ok : checkWitnesses 1 witnesses = true := by decide +kernel

private theorem checkWitnesses_sound :
    ∀ (i : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
      checkWitnesses i L = true →
      ∀ n, i ≤ n → n < i + L.length → 0 < a n ∧ a n < 3 * pr n + 9
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | i, (m, k, pn, p1, p2, p3) :: rest, h, n, h1, h2 => by
    simp only [checkWitnesses, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmi, hkpos⟩, hklt⟩, hap⟩, hqn⟩, hq1⟩, hq2⟩, hq3⟩, _⟩ := h
      subst hmi
      have hpn : pr m = pn := query_sound (List.mem_of_elem_eq_true hqn)
      have hp1 : pr (k * m) = p1 := query_sound (List.mem_of_elem_eq_true hq1)
      have hp2 : pr ((k + 1) * m) = p2 := query_sound (List.mem_of_elem_eq_true hq2)
      have hp3 : pr ((k + 2) * m) = p3 := query_sound (List.mem_of_elem_eq_true hq3)
      let S : Set ℕ := {j : ℕ | 0 < j ∧ pr (j * m) + pr ((j + 2) * m) = 2 * pr ((j + 1) * m)}
      have hkS : k ∈ S := ⟨hkpos, by rw [hp1, hp2, hp3, hap]⟩
      have hmem : a m ∈ S := Nat.sInf_mem ⟨k, hkS⟩
      have hle : a m ≤ k := Nat.sInf_le hkS
      rw [hpn]
      exact ⟨hmem.1, lt_of_le_of_lt hle hklt⟩
    · simp only [List.length_cons] at h2
      exact checkWitnesses_sound (i + 1) rest h.2 n (by omega) (by omega)

end OMAProofA238289

theorem OMA.solution : OMA.R_oeis_a238289_R1.H1 := by
  intro n hn1 hn100
  exact OMAProofA238289.checkWitnesses_sound 1 OMAProofA238289.witnesses
    OMAProofA238289.witnesses_ok n hn1 (by rw [OMAProofA238289.witnesses_len]; omega)
