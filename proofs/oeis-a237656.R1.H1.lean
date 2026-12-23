-- Credit: @Qwer2077

import OMAReductions.R_oeis_a237656_R1

/-!
# Proof of oeis-a237656.R1.H1

Shows that for every `1 ≤ n ≤ 150` and every residue `r < n`, there exists
`1 ≤ k < 2 * Nat.nth Nat.Prime n - 2` with `Nat.primeCounting (k ^ 2) % n = r`.
Certifies all 1,109 values `Nat.primeCounting (k ^ 2)` (`1 ≤ k ≤ 1109`, `k ^ 2 + 1 < 1230848`)
and the first 151 primes (`p_150 = 877 < 1024`) via a 1,230,848-bit GMP-native SWAR Sieve
of Eratosthenes + 1024-bit SWAR parallel popcount linear sweep, then verifies an `n`-bit
complete residue coverage bitmask for each `1 ≤ n ≤ 150`.
-/

namespace OMAProofA237656

open Finset

private def M : ℕ := 1230848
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
    let mm := (doubleMask capM 21 p 1 <<< (p * p)) &&& capM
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
    have hdm := doubleMask_spec hp 21 0 1 hbase
    simp only [pow_zero, mul_one, zero_add] at hdm
    have hmm : (((doubleMask capM 21 p 1) <<< (p * p)) &&& capM).testBit x = true ↔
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
        · have : M ≤ 2 ^ 21 := by decide
          have : 2 ^ 21 ≤ p * 2 ^ 21 := Nat.le_mul_of_pos_left _ hp
          omega
    simp only [Nat.testBit_or, Bool.or_eq_true, hmm, List.mem_cons, exists_eq_or_imp, or_assoc]

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109]

private def primesLt37 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  have hmem : ∀ q < 37, q.Prime → q ∈ primesLt37 := by decide +kernel
  have hchk : smallPrimes.all (fun p => 2 ≤ p && p < 1369 &&
      primesLt37.all (fun q => if q * q ≤ p then p % q != 0 else true)) = true := by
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

set_option maxRecDepth 4096 in
private theorem prime_le_1109_mem : ∀ p < 1110, p.Prime → p ∈ smallPrimes := by
  have hpr : ∀ q ∈ primesLt37, q.Prime := by decide
  have hchk : (List.range 1110).all (fun p =>
      if 2 ≤ p && primesLt37.all (fun q => if q * q ≤ p then p % q != 0 else true)
      then smallPrimes.elem p else true) = true := by
    decide +kernel
  intro p hp hpp
  have h1 := List.all_eq_true.mp hchk p (List.mem_range.mpr hp)
  have hcond : (2 ≤ p && primesLt37.all (fun q => if q * q ≤ p then p % q != 0 else true)) = true := by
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
    have hq1110 : q < 1110 := by have : M = 1230848 := rfl; nlinarith
    exact hnot.2 q (prime_le_1109_mem q hq1110 hqp) hqsq (Nat.minFac_dvd x)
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


private def checkBlockCnt (word base cnt : ℕ) : List (ℕ × ℕ) → Bool × List (ℕ × ℕ)
  | [] => (true, [])
  | (k, c) :: rest =>
    let x := k * k + 1
    if x < base + 1024 then
      let off := x - base
      if base ≤ x && (cnt + pop1024 (word &&& ((1 <<< off) - 1)) == c) then
        checkBlockCnt word base cnt rest
      else (false, [])
    else (true, (k, c) :: rest)

private theorem checkBlockCnt_sound {base : ℕ} (hbd : base + 1024 ≤ M) :
    ∀ (qs : List (ℕ × ℕ)),
      (checkBlockCnt ((primeMask >>> base) &&& mask1024) base (Nat.count Nat.Prime base) qs).1 = true →
      ∀ q ∈ qs,
        q ∈ (checkBlockCnt ((primeMask >>> base) &&& mask1024) base (Nat.count Nat.Prime base) qs).2 ∨
          Nat.primeCounting (q.1 ^ 2) = q.2
  | [], _, _, h => by cases h
  | (k, c) :: rest, h, q, hq => by
    simp only [checkBlockCnt] at h ⊢
    split_ifs at h ⊢ with hlt hok
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨hxge, hcnt_eq⟩ := hok
      have hcnt : Nat.primeCounting (k ^ 2) = c := by
        have := count_primes_add_block (base := base) (off := k * k + 1 - base) (by omega) (by omega)
        rw [Nat.add_sub_cancel' hxge] at this
        have hpc : Nat.primeCounting (k ^ 2) = Nat.count Nat.Prime (k * k + 1) := by
          rw [sq]; rfl
        omega
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inr hcnt
      · exact checkBlockCnt_sound hbd rest h q hq'
    · exact Or.inl hq

private def sweepCnt : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, _, qs => qs.isEmpty
  | j + 1, rem, base, cnt, qs =>
    let word := rem &&& mask1024
    let res := checkBlockCnt word base cnt qs
    if res.1 then
      sweepCnt j (rem >>> 1024) (base + 1024) (cnt + pop1024 word) res.2
    else false

private theorem sweepCnt_sound :
    ∀ (j base : ℕ) (qs : List (ℕ × ℕ)),
      base + j * 1024 ≤ M →
      sweepCnt j (primeMask >>> base) base (Nat.count Nat.Prime base) qs = true →
      ∀ q ∈ qs, Nat.primeCounting (q.1 ^ 2) = q.2
  | 0, _, qs, _, h, q, hq => by
    simp only [sweepCnt, List.isEmpty_iff] at h; subst h; cases hq
  | j + 1, base, qs, hbd, h, q, hq => by
    simp only [sweepCnt] at h
    split_ifs at h with h1
    · rcases checkBlockCnt_sound (by omega) qs h1 q hq with hmem | hok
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
        exact sweepCnt_sound j (base + 1024) _ (by linarith) h q hmem
      · exact hok

private def piSqPart0 : List (ℕ × ℕ) :=
  [(1, 0), (2, 2), (3, 4), (4, 6), (5, 9), (6, 11), (7, 15), (8, 18), (9, 22), (10, 25), (11, 30), (12, 34), (13, 39), (14, 44), (15, 48), (16, 54), (17, 61), (18, 66), (19, 72), (20, 78), (21, 85), (22, 92), (23, 99), (24, 105), (25, 114), (26, 122), (27, 129), (28, 137), (29, 146), (30, 154), (31, 162), (32, 172), (33, 181), (34, 191), (35, 200), (36, 210), (37, 219), (38, 228), (39, 240), (40, 251), (41, 263), (42, 274), (43, 283), (44, 295), (45, 306), (46, 319), (47, 329), (48, 342), (49, 357), (50, 367), (51, 378), (52, 393), (53, 409), (54, 421), (55, 434), (56, 445), (57, 457), (58, 474), (59, 487), (60, 503), (61, 519), (62, 532), (63, 549), (64, 564), (65, 578), (66, 594), (67, 609), (68, 624), (69, 641), (70, 654), (71, 675), (72, 690), (73, 705), (74, 722), (75, 739), (76, 757), (77, 779), (78, 793), (79, 811), (80, 834), (81, 847), (82, 867), (83, 886), (84, 906), (85, 923), (86, 939), (87, 960), (88, 982), (89, 1000), (90, 1018), (91, 1038), (92, 1058), (93, 1077), (94, 1100), (95, 1121), (96, 1142), (97, 1163), (98, 1185), (99, 1208), (100, 1229), (101, 1252), (102, 1274), (103, 1294), (104, 1315), (105, 1336), (106, 1357), (107, 1381), (108, 1400), (109, 1423), (110, 1447), (111, 1471), (112, 1498), (113, 1523), (114, 1547), (115, 1572), (116, 1594), (117, 1617), (118, 1646), (119, 1667), (120, 1686), (121, 1715), (122, 1743), (123, 1766), (124, 1796), (125, 1821), (126, 1848), (127, 1877), (128, 1900), (129, 1924), (130, 1948), (131, 1976), (132, 2004), (133, 2032), (134, 2057), (135, 2088), (136, 2118), (137, 2141), (138, 2163), (139, 2190), (140, 2223), (141, 2248), (142, 2281), (143, 2310), (144, 2334), (145, 2366), (146, 2392), (147, 2426), (148, 2456), (149, 2489), (150, 2515), (151, 2547), (152, 2580), (153, 2607), (154, 2637), (155, 2672), (156, 2702), (157, 2729), (158, 2757), (159, 2788), (160, 2818), (161, 2851), (162, 2883), (163, 2915), (164, 2951), (165, 2980), (166, 3010), (167, 3043), (168, 3076), (169, 3107), (170, 3145), (171, 3178), (172, 3211), (173, 3241), (174, 3274), (175, 3302), (176, 3338), (177, 3377), (178, 3407), (179, 3436), (180, 3476), (181, 3512), (182, 3551), (183, 3585), (184, 3625), (185, 3656), (186, 3695), (187, 3731), (188, 3765), (189, 3795), (190, 3834)]
private def piSqPart1 : List (ℕ × ℕ) :=
  [(191, 3868), (192, 3908), (193, 3945), (194, 3986), (195, 4018), (196, 4052), (197, 4089), (198, 4127), (199, 4164), (200, 4203), (201, 4236), (202, 4271), (203, 4313), (204, 4352), (205, 4396), (206, 4436), (207, 4480), (208, 4515), (209, 4551), (210, 4589), (211, 4627), (212, 4669), (213, 4707), (214, 4743), (215, 4781), (216, 4821), (217, 4857), (218, 4899), (219, 4942), (220, 4978), (221, 5022), (222, 5065), (223, 5106), (224, 5152), (225, 5191), (226, 5229), (227, 5274), (228, 5318), (229, 5356), (230, 5397), (231, 5442), (232, 5483), (233, 5522), (234, 5570), (235, 5611), (236, 5652), (237, 5698), (238, 5743), (239, 5792), (240, 5835), (241, 5882), (242, 5926), (243, 5968), (244, 6018), (245, 6059), (246, 6101), (247, 6147), (248, 6186), (249, 6232), (250, 6275), (251, 6320), (252, 6365), (253, 6414), (254, 6454), (255, 6495), (256, 6542), (257, 6595), (258, 6636), (259, 6684), (260, 6735), (261, 6783), (262, 6823), (263, 6869), (264, 6910), (265, 6960), (266, 7007), (267, 7057), (268, 7108), (269, 7161), (270, 7206), (271, 7252), (272, 7300), (273, 7351), (274, 7399), (275, 7450), (276, 7499), (277, 7544), (278, 7594), (279, 7650), (280, 7694), (281, 7743), (282, 7789), (283, 7842), (284, 7891), (285, 7950), (286, 7999), (287, 8053), (288, 8103), (289, 8152), (290, 8198), (291, 8251), (292, 8303), (293, 8354), (294, 8405), (295, 8452), (296, 8506), (297, 8555), (298, 8600), (299, 8657), (300, 8713), (301, 8769), (302, 8821), (303, 8870), (304, 8928), (305, 8985), (306, 9041), (307, 9089), (308, 9147), (309, 9205), (310, 9260), (311, 9309), (312, 9361), (313, 9416), (314, 9466), (315, 9525), (316, 9580), (317, 9631), (318, 9685), (319, 9745), (320, 9805), (321, 9855), (322, 9907), (323, 9964), (324, 10022), (325, 10077), (326, 10127), (327, 10191), (328, 10238), (329, 10298), (330, 10353), (331, 10415), (332, 10466), (333, 10523), (334, 10580), (335, 10639), (336, 10690), (337, 10756), (338, 10811), (339, 10867), (340, 10921), (341, 10987), (342, 11041), (343, 11098), (344, 11159), (345, 11214), (346, 11274), (347, 11335), (348, 11399), (349, 11460), (350, 11522), (351, 11578), (352, 11641), (353, 11701), (354, 11762), (355, 11823), (356, 11882), (357, 11936), (358, 11998), (359, 12064), (360, 12131), (361, 12187), (362, 12248), (363, 12307), (364, 12366), (365, 12433), (366, 12490), (367, 12553), (368, 12613), (369, 12677), (370, 12751), (371, 12813), (372, 12873), (373, 12934), (374, 12997), (375, 13062), (376, 13129), (377, 13196), (378, 13255), (379, 13314), (380, 13372)]
private def piSqPart2 : List (ℕ × ℕ) :=
  [(381, 13435), (382, 13499), (383, 13566), (384, 13631), (385, 13692), (386, 13756), (387, 13829), (388, 13895), (389, 13960), (390, 14034), (391, 14100), (392, 14164), (393, 14228), (394, 14293), (395, 14360), (396, 14420), (397, 14490), (398, 14552), (399, 14615), (400, 14683), (401, 14752), (402, 14818), (403, 14877), (404, 14951), (405, 15018), (406, 15084), (407, 15146), (408, 15209), (409, 15283), (410, 15346), (411, 15406), (412, 15473), (413, 15548), (414, 15613), (415, 15687), (416, 15758), (417, 15823), (418, 15894), (419, 15953), (420, 16030), (421, 16104), (422, 16165), (423, 16242), (424, 16318), (425, 16393), (426, 16449), (427, 16522), (428, 16594), (429, 16667), (430, 16735), (431, 16813), (432, 16886), (433, 16964), (434, 17027), (435, 17097), (436, 17175), (437, 17243), (438, 17317), (439, 17388), (440, 17463), (441, 17531), (442, 17607), (443, 17678), (444, 17746), (445, 17823), (446, 17897), (447, 17969), (448, 18038), (449, 18108), (450, 18185), (451, 18259), (452, 18324), (453, 18399), (454, 18475), (455, 18549), (456, 18627), (457, 18707), (458, 18784), (459, 18866), (460, 18942), (461, 19012), (462, 19084), (463, 19157), (464, 19231), (465, 19304), (466, 19373), (467, 19451), (468, 19530), (469, 19614), (470, 19688), (471, 19765), (472, 19836), (473, 19918), (474, 19993), (475, 20074), (476, 20148), (477, 20224), (478, 20301), (479, 20385), (480, 20476), (481, 20548), (482, 20621), (483, 20694), (484, 20768), (485, 20851), (486, 20919), (487, 20997), (488, 21068), (489, 21150), (490, 21231), (491, 21310), (492, 21395), (493, 21470), (494, 21549), (495, 21634), (496, 21714), (497, 21799), (498, 21876), (499, 21964), (500, 22044), (501, 22115), (502, 22204), (503, 22282), (504, 22363), (505, 22441), (506, 22529), (507, 22599), (508, 22679), (509, 22765), (510, 22845), (511, 22925), (512, 23000), (513, 23079), (514, 23168), (515, 23247), (516, 23332), (517, 23415), (518, 23511), (519, 23594), (520, 23676), (521, 23760), (522, 23849), (523, 23925), (524, 24000), (525, 24091), (526, 24179), (527, 24258), (528, 24341), (529, 24421), (530, 24507), (531, 24601), (532, 24684), (533, 24760), (534, 24856), (535, 24933), (536, 25018), (537, 25089), (538, 25182), (539, 25267), (540, 25356), (541, 25438), (542, 25516), (543, 25602), (544, 25684), (545, 25775), (546, 25855), (547, 25936), (548, 26020), (549, 26112), (550, 26193), (551, 26290), (552, 26380), (553, 26476), (554, 26565), (555, 26646), (556, 26734), (557, 26820), (558, 26906), (559, 26992), (560, 27082), (561, 27177), (562, 27261), (563, 27356), (564, 27445), (565, 27543), (566, 27641), (567, 27729), (568, 27820), (569, 27903), (570, 27996)]
private def piSqPart3 : List (ℕ × ℕ) :=
  [(571, 28092), (572, 28176), (573, 28274), (574, 28361), (575, 28453), (576, 28546), (577, 28632), (578, 28725), (579, 28818), (580, 28904), (581, 29001), (582, 29096), (583, 29178), (584, 29269), (585, 29361), (586, 29454), (587, 29544), (588, 29636), (589, 29731), (590, 29827), (591, 29914), (592, 30010), (593, 30103), (594, 30201), (595, 30294), (596, 30397), (597, 30482), (598, 30568), (599, 30667), (600, 30757), (601, 30835), (602, 30940), (603, 31033), (604, 31126), (605, 31221), (606, 31324), (607, 31417), (608, 31497), (609, 31587), (610, 31675), (611, 31774), (612, 31864), (613, 31973), (614, 32069), (615, 32157), (616, 32255), (617, 32349), (618, 32442), (619, 32538), (620, 32637), (621, 32736), (622, 32830), (623, 32917), (624, 33013), (625, 33118), (626, 33216), (627, 33326), (628, 33427), (629, 33525), (630, 33613), (631, 33713), (632, 33813), (633, 33910), (634, 33996), (635, 34094), (636, 34193), (637, 34286), (638, 34373), (639, 34478), (640, 34579), (641, 34681), (642, 34786), (643, 34875), (644, 34978), (645, 35083), (646, 35174), (647, 35278), (648, 35383), (649, 35483), (650, 35578), (651, 35684), (652, 35787), (653, 35880), (654, 35977), (655, 36075), (656, 36183), (657, 36287), (658, 36398), (659, 36503), (660, 36615), (661, 36714), (662, 36806), (663, 36903), (664, 37011), (665, 37115), (666, 37227), (667, 37339), (668, 37430), (669, 37525), (670, 37619), (671, 37728), (672, 37837), (673, 37933), (674, 38030), (675, 38136), (676, 38236), (677, 38337), (678, 38442), (679, 38538), (680, 38629), (681, 38734), (682, 38853), (683, 38950), (684, 39053), (685, 39164), (686, 39275), (687, 39387), (688, 39485), (689, 39596), (690, 39715), (691, 39809), (692, 39921), (693, 40026), (694, 40132), (695, 40243), (696, 40348), (697, 40433), (698, 40542), (699, 40654), (700, 40766), (701, 40874), (702, 40978), (703, 41084), (704, 41202), (705, 41306), (706, 41412), (707, 41527), (708, 41643), (709, 41737), (710, 41840), (711, 41957), (712, 42065), (713, 42169), (714, 42275), (715, 42385), (716, 42486), (717, 42602), (718, 42701), (719, 42820), (720, 42938), (721, 43048), (722, 43157), (723, 43274), (724, 43378), (725, 43491), (726, 43610), (727, 43715), (728, 43823), (729, 43934), (730, 44045), (731, 44155), (732, 44256), (733, 44381), (734, 44483), (735, 44588), (736, 44699), (737, 44813), (738, 44921), (739, 45030), (740, 45137), (741, 45251), (742, 45364), (743, 45481), (744, 45589), (745, 45704), (746, 45805), (747, 45922), (748, 46029), (749, 46158), (750, 46257), (751, 46369), (752, 46487), (753, 46596), (754, 46706), (755, 46821), (756, 46940), (757, 47064), (758, 47173), (759, 47287), (760, 47406)]
private def piSqPart4 : List (ℕ × ℕ) :=
  [(761, 47520), (762, 47631), (763, 47753), (764, 47869), (765, 47982), (766, 48100), (767, 48233), (768, 48340), (769, 48446), (770, 48561), (771, 48680), (772, 48801), (773, 48916), (774, 49030), (775, 49145), (776, 49262), (777, 49377), (778, 49501), (779, 49613), (780, 49733), (781, 49857), (782, 49968), (783, 50086), (784, 50203), (785, 50327), (786, 50458), (787, 50568), (788, 50685), (789, 50799), (790, 50916), (791, 51035), (792, 51145), (793, 51256), (794, 51367), (795, 51489), (796, 51609), (797, 51730), (798, 51854), (799, 51967), (800, 52074), (801, 52192), (802, 52306), (803, 52431), (804, 52553), (805, 52676), (806, 52798), (807, 52913), (808, 53037), (809, 53156), (810, 53275), (811, 53397), (812, 53514), (813, 53645), (814, 53761), (815, 53886), (816, 54013), (817, 54129), (818, 54244), (819, 54367), (820, 54495), (821, 54614), (822, 54738), (823, 54858), (824, 54979), (825, 55114), (826, 55234), (827, 55356), (828, 55477), (829, 55602), (830, 55729), (831, 55851), (832, 55969), (833, 56100), (834, 56222), (835, 56350), (836, 56465), (837, 56585), (838, 56707), (839, 56836), (840, 56969), (841, 57097), (842, 57225), (843, 57356), (844, 57482), (845, 57605), (846, 57726), (847, 57848), (848, 57963), (849, 58090), (850, 58225), (851, 58355), (852, 58479), (853, 58608), (854, 58733), (855, 58858), (856, 58986), (857, 59113), (858, 59248), (859, 59372), (860, 59502), (861, 59622), (862, 59746), (863, 59862), (864, 59981), (865, 60105), (866, 60236), (867, 60364), (868, 60490), (869, 60629), (870, 60749), (871, 60872), (872, 61008), (873, 61145), (874, 61269), (875, 61408), (876, 61539), (877, 61670), (878, 61802), (879, 61929), (880, 62061), (881, 62182), (882, 62313), (883, 62444), (884, 62578), (885, 62705), (886, 62838), (887, 62968), (888, 63105), (889, 63229), (890, 63363), (891, 63498), (892, 63632), (893, 63768), (894, 63894), (895, 64040), (896, 64162), (897, 64288), (898, 64432), (899, 64547), (900, 64683), (901, 64820), (902, 64950), (903, 65077), (904, 65215), (905, 65335), (906, 65479), (907, 65616), (908, 65755), (909, 65895), (910, 66032), (911, 66156), (912, 66296), (913, 66436), (914, 66557), (915, 66692), (916, 66824), (917, 66950), (918, 67090), (919, 67230), (920, 67353), (921, 67488), (922, 67626), (923, 67761), (924, 67886), (925, 68018), (926, 68163), (927, 68294), (928, 68436), (929, 68578), (930, 68707), (931, 68848), (932, 68991), (933, 69134), (934, 69264), (935, 69389), (936, 69537), (937, 69669), (938, 69813), (939, 69957), (940, 70089), (941, 70221), (942, 70361), (943, 70503), (944, 70633), (945, 70774), (946, 70913), (947, 71052), (948, 71194), (949, 71319), (950, 71454)]
private def piSqPart5 : List (ℕ × ℕ) :=
  [(951, 71583), (952, 71727), (953, 71879), (954, 72035), (955, 72170), (956, 72291), (957, 72426), (958, 72568), (959, 72709), (960, 72848), (961, 72992), (962, 73146), (963, 73284), (964, 73421), (965, 73558), (966, 73696), (967, 73843), (968, 73979), (969, 74114), (970, 74253), (971, 74399), (972, 74547), (973, 74676), (974, 74812), (975, 74953), (976, 75096), (977, 75236), (978, 75374), (979, 75506), (980, 75647), (981, 75795), (982, 75943), (983, 76082), (984, 76223), (985, 76366), (986, 76520), (987, 76656), (988, 76806), (989, 76938), (990, 77072), (991, 77214), (992, 77354), (993, 77497), (994, 77637), (995, 77780), (996, 77928), (997, 78060), (998, 78208), (999, 78359), (1000, 78498), (1001, 78650), (1002, 78803), (1003, 78941), (1004, 79099), (1005, 79252), (1006, 79390), (1007, 79540), (1008, 79689), (1009, 79830), (1010, 79981), (1011, 80131), (1012, 80273), (1013, 80426), (1014, 80573), (1015, 80721), (1016, 80848), (1017, 81006), (1018, 81154), (1019, 81298), (1020, 81433), (1021, 81588), (1022, 81737), (1023, 81880), (1024, 82025), (1025, 82174), (1026, 82314), (1027, 82462), (1028, 82606), (1029, 82755), (1030, 82896), (1031, 83030), (1032, 83190), (1033, 83334), (1034, 83483), (1035, 83637), (1036, 83782), (1037, 83936), (1038, 84084), (1039, 84231), (1040, 84391), (1041, 84540), (1042, 84683), (1043, 84835), (1044, 84972), (1045, 85131), (1046, 85295), (1047, 85450), (1048, 85597), (1049, 85747), (1050, 85897), (1051, 86047), (1052, 86208), (1053, 86370), (1054, 86514), (1055, 86683), (1056, 86831), (1057, 86976), (1058, 87128), (1059, 87286), (1060, 87419), (1061, 87572), (1062, 87724), (1063, 87883), (1064, 88038), (1065, 88195), (1066, 88349), (1067, 88494), (1068, 88644), (1069, 88792), (1070, 88943), (1071, 89093), (1072, 89241), (1073, 89405), (1074, 89559), (1075, 89705), (1076, 89873), (1077, 90025), (1078, 90187), (1079, 90359), (1080, 90508), (1081, 90665), (1082, 90823), (1083, 90970), (1084, 91124), (1085, 91282), (1086, 91446), (1087, 91613), (1088, 91767), (1089, 91932), (1090, 92089), (1091, 92243), (1092, 92404), (1093, 92557), (1094, 92707), (1095, 92864), (1096, 93022), (1097, 93168), (1098, 93313), (1099, 93468), (1100, 93614), (1101, 93779), (1102, 93944), (1103, 94102), (1104, 94264), (1105, 94419), (1106, 94573), (1107, 94726), (1108, 94883), (1109, 95042)]
private def piSqList : List (ℕ × ℕ) := piSqPart0 ++ piSqPart1 ++ piSqPart2 ++ piSqPart3 ++ piSqPart4 ++ piSqPart5

set_option maxRecDepth 4096 in
private def p151 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877]

private def checkP151 (word : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, p :: rest =>
    (p < 1024) && word.testBit p && (pop1024 (word &&& ((1 <<< p) - 1)) == idx) &&
      checkP151 word (idx + 1) rest

-- Check BOTH in one single theorem so primeMask is computed only ONCE!
set_option maxRecDepth 16384 in
private theorem sieve_both_ok :
    (let pm := primeMask
     checkP151 (pm &&& mask1024) 0 p151 && sweepCnt 1202 pm 0 0 piSqList) = true := by
  decide +kernel

private theorem p151_ok : checkP151 (primeMask &&& mask1024) 0 p151 = true :=
  ((Bool.and_eq_true _ _).mp sieve_both_ok).1

private theorem piSqList_ok : sweepCnt 1202 primeMask 0 0 piSqList = true :=
  ((Bool.and_eq_true _ _).mp sieve_both_ok).2

private theorem piSq_sound {k c : ℕ} (h : (k, c) ∈ piSqList) :
    Nat.primeCounting (k ^ 2) = c :=
  sweepCnt_sound 1202 0 piSqList (by decide)
    (by simpa [Nat.count_zero] using piSqList_ok) (k, c) h

private theorem checkP151_sound :
    ∀ (idx : ℕ) (ps : List ℕ),
      checkP151 (primeMask &&& mask1024) idx ps = true →
      ∀ j, j < ps.length → Nat.nth Nat.Prime (idx + j) = ps.getD j 0
  | _, [], _, _, hj => by simp at hj
  | idx, p :: rest, h, j, hj => by
    simp only [checkP151, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    cases j with
    | zero =>
      simp only [add_zero, List.getD_cons_zero]
      have hplt : p < 1024 := h.1.1.1
      have hpp : p.Prime := by
        have ht := h.1.1.2
        rw [Nat.testBit_and] at ht
        have hm := (Bool.and_eq_true _ _).mp ht
        exact (primeMask_spec (by have : M = 1230848 := rfl; omega)).mp hm.1
      have hcnt : Nat.count Nat.Prime p = idx := by
        have := count_primes_add_block (base := 0) (off := p) (by omega)
          (by have : M = 1230848 := rfl; omega)
        simp only [zero_add, Nat.count_zero, Nat.shiftRight_zero] at this
        omega
      rw [← hcnt, Nat.nth_count hpp]
    | succ j' =>
      simp only [List.length_cons] at hj
      have := checkP151_sound (idx + 1) rest h.2 j' (by omega)
      simpa [show idx + 1 + j' = idx + (j' + 1) by omega] using this

private theorem p151_len : p151.length = 151 := by decide +kernel

private def resMask (n lim : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (k, c) :: rest, acc =>
    if 1 ≤ k && k < lim then
      resMask n lim rest (acc ||| (1 <<< (c % n)))
    else acc

private theorem resMask_sound {n lim : ℕ} :
    ∀ (L : List (ℕ × ℕ)) (acc r : ℕ),
      (∀ q ∈ L, Nat.primeCounting (q.1 ^ 2) = q.2) →
      (resMask n lim L acc).testBit r = true →
      acc.testBit r = true ∨
        ∃ k : ℕ, 1 ≤ k ∧ k < lim ∧ Nat.primeCounting (k ^ 2) % n = r
  | [], acc, _, _, h => Or.inl h
  | (k, c) :: rest, acc, r, hL, h => by
    simp only [resMask] at h
    split_ifs at h with hk
    · rcases resMask_sound rest _ r (fun q hq => hL q (List.mem_cons_of_mem _ hq)) h with h1 | hex
      · rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with ha | hb
        · exact Or.inl ha
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          have hreq : c % n = r := by
            rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
            by_contra hne
            cases hd : r - c % n with
            | zero => omega
            | succ m =>
              rw [hd, Nat.testBit_succ, Nat.div_eq_of_lt (by omega : 1 < 2), Nat.zero_testBit] at hb
              cases hb.2
          have hpc : Nat.primeCounting (k ^ 2) = c := hL (k, c) (List.mem_cons_self ..)
          exact Or.inr ⟨k, hk.1, hk.2, by rw [hpc, hreq]⟩
      · exact Or.inr hex
    · exact Or.inl h

private def checkOneN (n : ℕ) : Bool :=
  let pn := p151.getD n 0
  let lim := 2 * pn - 2
  let target := (1 <<< n) - 1
  (resMask n lim piSqList 0 &&& target) == target

private def checkRangeN : ℕ → ℕ → Bool
  | _, 0 => true
  | n, k + 1 => checkOneN n && checkRangeN (n + 1) k

private theorem checkRangeN_sound :
    ∀ (lo k : ℕ), checkRangeN lo k = true →
      ∀ n, lo ≤ n → n < lo + k → n ≤ 150 →
        ∀ r < n, ∃ m : ℕ, 1 ≤ m ∧ m < 2 * Nat.nth Nat.Prime n - 2 ∧
          Nat.primeCounting (m ^ 2) % n = r
  | _, 0, _, _, h1, h2, _, _, _ => by omega
  | lo, k + 1, h, n, h1, h2, hn150, r, hr => by
    simp only [checkRangeN, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · have hc := h.1
      simp only [checkOneN, beq_iff_eq] at hc
      have hpn : Nat.nth Nat.Prime lo = p151.getD lo 0 := by
        have := checkP151_sound 0 p151 p151_ok lo (by rw [p151_len]; omega)
        simpa using this
      have htb_t : ((1 <<< lo) - 1).testBit r = true := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hr
      have htb_m : (resMask lo (2 * p151.getD lo 0 - 2) piSqList 0).testBit r = true := by
        have := congrArg (fun z => z.testBit r) hc
        rw [Nat.testBit_and, htb_t, Bool.and_true] at this
        exact this
      rcases resMask_sound piSqList 0 r (fun q hq => piSq_sound hq) htb_m with h0 | ⟨m, hm1, hm2, hm3⟩
      · simp at h0
      · exact ⟨m, hm1, by rwa [hpn], hm3⟩
    · exact checkRangeN_sound (lo + 1) k h.2 n (by omega) (by omega) hn150 r hr

set_option maxRecDepth 16384 in
private theorem ok_n_1 : checkRangeN 1 50 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem ok_n_2 : checkRangeN 51 50 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem ok_n_3 : checkRangeN 101 50 = true := by decide +kernel

end OMAProofA237656

theorem OMA.solution : OMA.R_oeis_a237656_R1.H1 := by
  intro n hn0 hn150 r hr
  if h1 : n ≤ 50 then
    exact OMAProofA237656.checkRangeN_sound 1 50 OMAProofA237656.ok_n_1 n (by omega) (by omega) hn150 r hr
  else if h2 : n ≤ 100 then
    exact OMAProofA237656.checkRangeN_sound 51 50 OMAProofA237656.ok_n_2 n (by omega) (by omega) hn150 r hr
  else
    exact OMAProofA237656.checkRangeN_sound 101 50 OMAProofA237656.ok_n_3 n (by omega) (by omega) hn150 r hr
