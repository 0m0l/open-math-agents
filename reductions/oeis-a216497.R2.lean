import OMAStatements.S_oeis_a216497
import Mathlib

/-!
# Prime endpoints of five-term arithmetic progressions

Source: https://oeis.org/A216497
Credit: @sturdy4days

There are exactly 653 exceptional prime endpoints in the interval [0, 100291],
including 100291. The finite certificate tests the primality bits with a sieve,
forms intersections of shifted prime masks for the common differences, and checks
the exceptional progression from 5 on the remaining list.

Every five-prime progression has difference divisible by 6. If its difference
is not divisible by 5, the first prime must be 5 and the endpoint is 5 modulo 24.
The two tail conditions separate this residue class from the classes with no
such candidate. Together they are equivalent to the conjectured existence
of progressions for every prime above 100291.
-/

namespace OMA.R_oeis_a216497_R2
namespace APCertificate
open Finset OMA.S_oeis_a216497

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem finite_count
    (normal : ∀ {p d : ℕ}, p.Prime → 0 < d → 4*d < p → (p-d).Prime →
      (p-2*d).Prime → (p-3*d).Prime → (p-4*d).Prime → 30 ∣ d ∨ p = 4*d+5) :
    (S ∩ Set.Iic 100291).ncard = 653 := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a237656.R1.H1.lean#L20-L20 (via LTS Wiki)
  let M : ℕ := 100292
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a237656.R1.H1.lean#L21-L21 (via LTS Wiki)
  let capM : ℕ := (1 <<< M) - 1

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a237656.R1.H1.lean#L23-L25 (via LTS Wiki)
  have testBit_capM {x : ℕ} : capM.testBit x = decide (x < M) := by
    dsimp only [capM]
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a237656.R1.H1.lean#L27-L31 (via LTS Wiki)
  let doubleMask (cap k : ℕ) : ℕ → ℕ → ℕ :=
    Nat.rec (fun _ m => m)
      (fun _ loop sh m => if M ≤ sh then m
        else loop (sh + sh) ((m ||| (m <<< sh)) &&& cap)) k

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a237656.R1.H1.lean#L33-L69 (via LTS Wiki)
  have doubleMask_spec {step : ℕ} (hs : 0 < step) :
      ∀ (k e m : ℕ),
        (∀ t < M, m.testBit t = true ↔ step ∣ t ∧ t < step * 2 ^ e) →
        ∀ t < M, (doubleMask capM k (step * 2 ^ e) m).testBit t = true ↔
          step ∣ t ∧ t < step * 2 ^ (e + k)
      := by
    intro k
    induction k with
    | zero => intro e m hm t ht; simpa [doubleMask] using hm t ht
    | succ k ih =>
      intro e m hm t ht
      change (if M ≤ step * 2 ^ e then m else
        doubleMask capM k (step * 2 ^ e + step * 2 ^ e)
          ((m ||| (m <<< (step * 2 ^ e))) &&& capM)).testBit t = true ↔ _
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
        have := ih (e + 1) _ hm' t ht
        rwa [show e + 1 + k = e + (k + 1) by omega] at this

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a237656.R1.H1.lean#L71-L75 (via LTS Wiki)
  let sieveLoop (ps : List ℕ) (acc : ℕ) : ℕ :=
    ps.foldl (fun v p => v ||| ((doubleMask capM 21 p 1 <<< (p*p)) &&& capM)) acc

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a237656.R1.H1.lean#L77-L111 (via LTS Wiki)
  have sieveLoop_spec :
      ∀ (ps : List ℕ) (acc : ℕ), (∀ p ∈ ps, 0 < p) →
        ∀ x < M, (sieveLoop ps acc).testBit x = true ↔
          acc.testBit x = true ∨ ∃ p ∈ ps, p * p ≤ x ∧ p ∣ x
      := by
    intro ps
    induction ps with
    | nil => intro acc _ x _; simp [sieveLoop]
    | cons p ps ih =>
      intro acc hpos x hx
      have hp : 0 < p := hpos p (List.mem_cons_self ..)
      have hps : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
      change (sieveLoop ps (acc ||| ((doubleMask capM 21 p 1 <<< (p * p)) &&& capM))).testBit x = true ↔ _
      rw [ih _ hps x hx]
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

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a237656.R1.H1.lean#L113-L114 (via LTS Wiki)
  let smallPrimes : List ℕ :=
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109]

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a237656.R1.H1.lean#L116-L116 (via LTS Wiki)
  let primesLt37 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a237656.R1.H1.lean#L118-L133 (via LTS Wiki)
  have smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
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

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a237656.R1.H1.lean#L135-L154 (via LTS Wiki)
  have prime_le_1109_mem : ∀ p < 1110, p.Prime → p ∈ smallPrimes := by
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

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a237656.R1.H1.lean#L156-L156 (via LTS Wiki)
  let primeMask : ℕ := capM ^^^ sieveLoop smallPrimes 3

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a237656.R1.H1.lean#L158-L194 (via LTS Wiki)
  have primeMask_spec {x : ℕ} (hx : x < M) :
      primeMask.testBit x = true ↔ x.Prime := by
    dsimp only [primeMask]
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
      have hq1110 : q < 1110 := by have : M = 100292 := rfl; nlinarith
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







  /-
  For a fixed positive difference d, each set bit of the intersection of the five
  shifted prime masks is the endpoint of a progression.  The table contains every
  multiple of 30 possible below the cutoff, with nine other differences whose
  progressions are needed to cover the remaining endpoints.  The separate
  start-at-five check rules out the only possible exceptional progression for
  each of the 653 primes left in the list.
  -/
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a352185.lean#L71-L76 (via LTS Wiki)
  have union_bit (l : List ℕ) (mask : ℕ → ℕ) (i : ℕ) :
      (l.foldr (fun d s => mask d ||| s) 0).testBit i = true ↔
        ∃ d ∈ l, (mask d).testBit i = true := by
    induction l with
    | nil => simp
    | cons d l ih => simp [Bool.or_eq_true, ih]

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a387759.lean#L415-L417 (via LTS Wiki)
  let mask (xs : List ℕ) : ℕ := xs.foldr (fun x s => 2^x ||| s) 0

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a387759.lean#L419-L424 (via LTS Wiki)
  have mask_mem (xs : List ℕ) (v : ℕ) : (mask xs).testBit v = true ↔ v ∈ xs := by
    induction xs with
    | nil => simp [mask]
    | cons x xs ih =>
      simp only [mask,List.foldr_cons,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
      exact or_congr eq_comm Iff.rfl

  let badList : List ℕ :=
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 41, 43, 47, 59, 61,
     67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 137, 139, 149, 151,
     163, 167, 179, 181, 191, 193, 199, 211, 223, 229, 233, 239, 241, 263, 269, 277,
     281, 307, 313, 317, 331, 337, 347, 349, 359, 367, 379, 383, 401, 409, 419, 431,
     433, 439, 457, 461, 467, 487, 491, 499, 503, 523, 541, 547, 557, 563, 569, 571,
     577, 593, 599, 601, 619, 631, 641, 643, 647, 653, 659, 683, 701, 709, 727, 733,
     739, 743, 751, 769, 773, 787, 797, 809, 827, 829, 857, 877, 883, 919, 929, 937,
     947, 971, 977, 991, 1009, 1021, 1031, 1033, 1049, 1051, 1061, 1069, 1091, 1093, 1103, 1109,
     1123, 1129, 1163, 1171, 1187, 1201, 1213, 1217, 1231, 1259, 1277, 1279, 1289, 1319, 1321, 1327,
     1361, 1367, 1381, 1409, 1427, 1429, 1451, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523,
     1543, 1549, 1553, 1559, 1567, 1579, 1597, 1601, 1607, 1609, 1627, 1657, 1663, 1697, 1741, 1753,
     1801, 1831, 1847, 1861, 1867, 1877, 1889, 1933, 1951, 1973, 1979, 1987, 1997, 1999, 2003, 2011,
     2029, 2039, 2063, 2069, 2081, 2083, 2099, 2111, 2131, 2153, 2213, 2221, 2237, 2239, 2243, 2251,
     2287, 2297, 2309, 2339, 2347, 2357, 2383, 2389, 2417, 2447, 2467, 2531, 2557, 2579, 2591, 2593,
     2609, 2617, 2621, 2663, 2671, 2677, 2693, 2707, 2729, 2731, 2741, 2767, 2777, 2797, 2837, 2857,
     2879, 2887, 2897, 2903, 2963, 2971, 3001, 3061, 3121, 3163, 3169, 3187, 3191, 3203, 3229, 3253,
     3259, 3271, 3301, 3307, 3347, 3359, 3413, 3433, 3467, 3491, 3527, 3529, 3533, 3541, 3547, 3583,
     3593, 3607, 3613, 3637, 3697, 3733, 3739, 3761, 3821, 3833, 3907, 3911, 3923, 3929, 3947, 3989,
     4073, 4079, 4093, 4099, 4127, 4129, 4133, 4153, 4159, 4211, 4219, 4229, 4273, 4363, 4397, 4409,
     4423, 4451, 4463, 4481, 4519, 4547, 4561, 4591, 4603, 4639, 4649, 4651, 4663, 4673, 4691, 4733,
     4783, 4789, 4793, 4799, 4813, 4903, 4909, 4919, 4951, 4993, 4999, 5003, 5011, 5023, 5099, 5101,
     5147, 5153, 5189, 5227, 5281, 5413, 5419, 5449, 5471, 5477, 5479, 5483, 5501, 5527, 5557, 5569,
     5639, 5641, 5669, 5783, 5801, 5821, 5843, 5849, 5851, 5867, 5879, 5881, 5897, 5903, 6079, 6197,
     6203, 6217, 6263, 6287, 6301, 6311, 6329, 6343, 6361, 6449, 6469, 6481, 6547, 6689, 6733, 6869,
     6871, 6907, 6947, 7013, 7027, 7069, 7109, 7127, 7187, 7207, 7297, 7369, 7433, 7481, 7487, 7489,
     7547, 7549, 7573, 7649, 7681, 7691, 7727, 7753, 7817, 7841, 7867, 7877, 7937, 7951, 8011, 8059,
     8087, 8101, 8123, 8179, 8291, 8329, 8387, 8447, 8521, 8599, 8609, 8627, 8641, 8741, 8807, 8821,
     8831, 8893, 8951, 8971, 9007, 9013, 9067, 9091, 9257, 9281, 9341, 9413, 9511, 9521, 9539, 9613,
     9631, 9649, 9661, 9677, 9697, 9749, 9871, 9887, 9949, 10037, 10061, 10091, 10169, 10181, 10271, 10399,
     10427, 10487, 10589, 10657, 10711, 10753, 10847, 10867, 10949, 10979, 11071, 11131, 11149, 11243, 11287, 11351,
     11483, 11497, 11503, 11833, 11927, 11939, 11941, 11987, 12107, 12109, 12227, 12269, 12457, 12511, 12611, 12641,
     12791, 12841, 12919, 12941, 13001, 13103, 13127, 13313, 13381, 13397, 13399, 13553, 13627, 13711, 13831, 13841,
     13933, 13999, 14029, 14143, 14699, 15013, 15121, 15161, 15277, 15319, 15443, 15527, 15649, 15773, 15791, 15809,
     15823, 15919, 16057, 16073, 16319, 16369, 16417, 16831, 16879, 16883, 16903, 17159, 17401, 17599, 17827, 17903,
     17957, 18269, 18307, 18427, 18521, 18637, 18839, 19013, 19073, 19121, 19469, 19553, 19583, 19609, 19739, 19753,
     19801, 19889, 19891, 20029, 20117, 20129, 20359, 20389, 20543, 20627, 20717, 21283, 21379, 21407, 21661, 21839,
     22147, 22193, 22283, 22391, 22433, 22817, 22871, 23081, 23321, 23623, 23929, 23993, 24359, 25013, 25037, 25127,
     25453, 25541, 25801, 26189, 26497, 26737, 27241, 27259, 27883, 27961, 28387, 28573, 29123, 29191, 30187, 30341,
     30469, 30491, 30577, 31091, 31333, 31643, 32159, 32213, 33391, 33469, 34313, 34369, 34421, 35461, 35491, 36469,
     36931, 38317, 38333, 38737, 39317, 41341, 41521, 41761, 43969, 44519, 45767, 47389, 47881, 48341, 49811, 51197,
     52081, 53239, 55807, 56569, 56629, 61543, 73121, 73433, 76031, 81509, 83561, 100271, 100291]

  let steps : List ℕ :=
    ((List.range 836).map (fun i => 30*(i+1))) ++ [6,12,42,48,96,252,474,594,2574]

  let progressions (d : ℕ) : ℕ :=
    primeMask &&& (primeMask <<< d) &&& (primeMask <<< (2*d)) &&&
      (primeMask <<< (3*d)) &&& (primeMask <<< (4*d))

  let covered := steps.foldr (fun d s => progressions d ||| s) 0

  let startsAtFive (p : ℕ) : Bool :=
    let d := (p-5)/4
    decide (0 < d ∧ p = 4*d+5) && primeMask.testBit (p-d) && primeMask.testBit (p-2*d) &&
      primeMask.testBit (p-3*d) && primeMask.testBit (p-4*d)

  have mask_verified : primeMask ^^^ covered = mask badList := by decide +kernel

  have five_verified : badList.all (fun p => !(startsAtFive p)) = true := by decide +kernel

  have ordered : badList.IsChain (· < ·) := by decide +kernel

  have badListSize : badList.length = 653 := by decide +kernel

  have badListBound : badList.all (fun p => decide (p ≤ 100291)) = true := by decide +kernel

  have stepPositive {d : ℕ} (hd : d ∈ steps) : 0 < d := by
    have h : steps.all (fun d => decide (0 < d)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h d hd)

  have multiples_covered {p d : ℕ} (hp : p ≤ 100291) (hd : 0 < d)
      (hb : 4*d < p) (h30 : 30 ∣ d) : d ∈ steps := by
    obtain ⟨t, rfl⟩ := h30
    apply List.mem_append_left
    apply List.mem_map.mpr
    exact ⟨t-1, List.mem_range.mpr (by omega), by omega⟩

  have progression_bit
      (hprime : ∀ x ≤ 100291, primeMask.testBit x = true ↔ x.Prime)
      {p : ℕ} (hp : p ≤ 100291) (d : ℕ) :
      (progressions d).testBit p = true ↔ p.Prime ∧ 4*d < p ∧ (p-d).Prime ∧
        (p-2*d).Prime ∧ (p-3*d).Prime ∧ (p-4*d).Prime := by
    simp only [progressions, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [hprime _ hp, hprime _ (by omega), hprime _ (by omega), hprime _ (by omega),
      hprime _ (by omega)]
    constructor
    · rintro ⟨⟨⟨⟨hP, _, h1⟩, _, h2⟩, _, h3⟩, h4d, h4⟩
      have := h4.pos
      exact ⟨hP, by omega, h1, h2, h3, h4⟩
    · rintro ⟨hP, hlt, h1, h2, h3, h4⟩
      exact ⟨⟨⟨⟨hP, by omega, h1⟩, by omega, h2⟩, by omega, h3⟩, by omega, h4⟩

  have bad_iff_bits
      (hprime : ∀ x ≤ 100291, primeMask.testBit x = true ↔ x.Prime)
      {p : ℕ} (hp : p ≤ 100291) :
      p ∈ badList ↔ primeMask.testBit p = true ∧ covered.testBit p = false := by
    have impliesPrime : covered.testBit p = true → primeMask.testBit p = true := by
      intro h
      obtain ⟨d, _, hd⟩ := (union_bit steps progressions p).mp h
      exact (hprime p hp).mpr ((progression_bit hprime hp d).mp hd).1
    rw [← mask_mem, ← mask_verified, Nat.testBit_xor]
    cases h1 : primeMask.testBit p <;> cases h2 : covered.testBit p <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, iff_self]
    cases (h1.symm.trans (impliesPrime h2))

  have no_five
      (hprime : ∀ x ≤ 100291, primeMask.testBit x = true ↔ x.Prime)
      {p d : ℕ} (hp : p ≤ 100291) (hm : p ∈ badList)
      (hd : 0 < d) (h5 : p = 4*d+5) (h1 : (p-d).Prime) (h2 : (p-2*d).Prime)
      (h3 : (p-3*d).Prime) (h4 : (p-4*d).Prime) : False := by
    have hn := List.all_eq_true.mp five_verified p hm
    have he : (p-5)/4 = d := by omega
    have hy : startsAtFive p = true := by
      simp only [startsAtFive, he, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨hd, h5⟩, (hprime _ (by omega)).mpr h1⟩, (hprime _ (by omega)).mpr h2⟩,
        (hprime _ (by omega)).mpr h3⟩, (hprime _ (by omega)).mpr h4⟩
    simp [hy] at hn

  have finite_count_from_bits
      (hprime : ∀ x ≤ 100291, primeMask.testBit x = true ↔ x.Prime)
      (normal : ∀ {p d : ℕ}, p.Prime → 0 < d → 4*d < p → (p-d).Prime →
        (p-2*d).Prime → (p-3*d).Prime → (p-4*d).Prime → 30 ∣ d ∨ p = 4*d+5) :
      (S ∩ Set.Iic 100291).ncard = 653 := by
    have ex : S ∩ Set.Iic 100291 = (badList.toFinset : Set ℕ) := by
      ext p
      change (p ∈ S ∧ p ≤ 100291) ↔ p ∈ badList.toFinset
      rw [List.mem_toFinset]
      constructor
      · rintro ⟨⟨pp, noAP⟩, hp⟩
        apply (bad_iff_bits hprime hp).mpr
        refine ⟨(hprime _ hp).mpr pp, ?_⟩
        apply Bool.eq_false_iff.mpr
        intro hc
        obtain ⟨d, hd, hh⟩ := (union_bit steps progressions p).mp hc
        obtain ⟨_, hlt, h1, h2, h3, h4⟩ := (progression_bit hprime hp d).mp hh
        exact noAP ⟨d, stepPositive hd, hlt, h1, h2, h3, h4⟩
      · intro hm
        have hp : p ≤ 100291 := of_decide_eq_true (List.all_eq_true.mp badListBound p hm)
        obtain ⟨pb, hc⟩ := (bad_iff_bits hprime hp).mp hm
        have pp := (hprime _ hp).mp pb
        refine ⟨⟨pp, ?_⟩, hp⟩
        rintro ⟨d, hd, hlt, h1, h2, h3, h4⟩
        rcases normal pp hd hlt h1 h2 h3 h4 with hm30 | h5
        · have mem := multiples_covered hp hd hlt hm30
          have bit := (progression_bit hprime hp d).mpr ⟨pp, hlt, h1, h2, h3, h4⟩
          have t : covered.testBit p = true := (union_bit steps progressions p).mpr ⟨d, mem, bit⟩
          simp [hc] at t
        · exact no_five hprime hp hm hd h5 h1 h2 h3 h4
    rw [ex, Set.ncard_coe_finset, List.toFinset_card_of_nodup]
    · exact badListSize
    · exact (List.isChain_iff_pairwise.mp ordered).nodup
  apply finite_count_from_bits _ normal
  intro x hx
  exact primeMask_spec (by simpa only [M] using Nat.lt_succ_of_le hx)

end APCertificate



private theorem avoid {x q : ℕ} (hp : x.Prime) (hq : 2 ≤ q) (hx : q < x) : x % q ≠ 0 := by
  intro h
  have := (Nat.dvd_prime_two_le hp hq).mp (Nat.dvd_of_mod_eq_zero h)
  omega

set_option maxHeartbeats 2000000 in
/-- A progression of five primes has step divisible by 30 unless it starts at 5. -/
theorem step_residues {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hlt : 4*d < p)
    (h1 : (p-d).Prime) (h2 : (p-2*d).Prime) (h3 : (p-3*d).Prime)
    (h4 : (p-4*d).Prime) : 6 ∣ d ∧ (30 ∣ d ∨ p = 4*d+5) := by
  have low := h4.two_le
  have e0 := avoid hp (q := 2) (by decide) (by omega)
  have e1 := avoid h1 (q := 2) (by decide) (by omega)
  have even : 2 ∣ d := by omega
  have t0 := avoid hp (q := 3) (by decide) (by omega)
  have t1 := avoid h1 (q := 3) (by decide) (by omega)
  have t2 := avoid h2 (q := 3) (by decide) (by omega)
  have three : 3 ∣ d := by
    by_contra h
    have hd3 := Nat.mod_lt d (by decide : 0 < 3)
    have hp3 := Nat.mod_lt p (by decide : 0 < 3)
    have pc := Nat.mod_add_div p 3
    have dc := Nat.mod_add_div d 3
    interval_cases rp : p % 3 <;> interval_cases rd : d % 3 <;> omega
  refine ⟨by omega, ?_⟩
  have f0 := avoid hp (q := 5) (by decide) (by omega)
  have f1 := avoid h1 (q := 5) (by decide) (by omega)
  have f2 := avoid h2 (q := 5) (by decide) (by omega)
  have f3 := avoid h3 (q := 5) (by decide) (by omega)
  by_cases five : 5 ∣ p-4*d
  · right
    have he := (Nat.dvd_prime_two_le h4 (m := 5) (by decide)).mp five
    omega
  · left
    have fiveStep : 5 ∣ d := by
      by_contra h
      clear e0 e1 t0 t1 t2 hp h1 h2 h3 h4 even three
      have hd5 := Nat.mod_lt d (by decide : 0 < 5)
      have hp5 := Nat.mod_lt p (by decide : 0 < 5)
      have pc := Nat.mod_add_div p 5
      have dc := Nat.mod_add_div d 5
      interval_cases rp : p % 5 <;> interval_cases rd : d % 5 <;> omega
    omega


theorem step_cases {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hlt : 4*d < p)
    (h1 : (p-d).Prime) (h2 : (p-2*d).Prime) (h3 : (p-3*d).Prime)
    (h4 : (p-4*d).Prime) : 30 ∣ d ∨ p = 4*d+5 := by
  exact (step_residues hp hd hlt h1 h2 h3 h4).2


-- Only differences of the form 30t survive, and positivity and the endpoint give 1 ≤ t ≤ 835.
set_option maxRecDepth 8192 in
theorem last_bad : 100291 ∈ OMA.S_oeis_a216497.S := by
  have prime : Nat.Prime 100291 := by norm_num
  refine ⟨prime, ?_⟩
  rintro ⟨d, hd, hlt, h1, h2, h3, h4⟩
  rcases step_cases prime hd hlt h1 h2 h3 h4 with ⟨t, rfl⟩ | e
  · have cert : ∀ k : Fin 836, 0 < k.val →
        ¬ (let d := 30 * k.val
          (100291 - d).minFac = 100291 - d ∧ (100291 - 2*d).minFac = 100291 - 2*d ∧
          (100291 - 3*d).minFac = 100291 - 3*d ∧ (100291 - 4*d).minFac = 100291 - 4*d) := by
      decide +kernel
    exact cert ⟨t, by omega⟩ (by change 0 < t; omega) ⟨h1.minFac_eq, h2.minFac_eq, h3.minFac_eq, h4.minFac_eq⟩
  · omega

open OMA.S_oeis_a216497

/-- Away from 5 modulo 24 there is no exceptional progression starting at 5;
a multiple of 30 must work. -/
def H1 : Prop := ∀ p : ℕ, 100291 < p → p.Prime → p % 24 ≠ 5 →
  ∃ t : ℕ, let d := 30*t
    0 < d ∧ 4*d < p ∧ (p-d).Prime ∧ (p-2*d).Prime ∧ (p-3*d).Prime ∧ (p-4*d).Prime

/-- In the exceptional residue class the candidate starting at 5 is tested first.
Only primes which fail this test still require a multiple of 30. -/
def H2 : Prop := ∀ p : ℕ, 100291 < p → p.Prime → p % 24 = 5 →
  let good (d : ℕ) := 0 < d ∧ 4*d < p ∧ (p-d).Prime ∧ (p-2*d).Prime ∧
    (p-3*d).Prime ∧ (p-4*d).Prime
  let d₅ := (p-5)/4
  ¬ (p = 4*d₅+5 ∧ good d₅) → ∃ t : ℕ, good (30*t)

/-- The number of exceptions up through the last endpoint in the OEIS table. -/
theorem initial_count : (S ∩ Set.Iic 100291).ncard = 653 :=
  APCertificate.finite_count step_cases

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216497.main := by
  intro regular exceptional
  let Four (p d : ℕ) : Prop :=
    0 < d ∧ 4*d < p ∧ (p-d).Prime ∧ (p-2*d).Prime ∧
      (p-3*d).Prime ∧ (p-4*d).Prime
  let FromFive (p : ℕ) : Prop :=
    p = 4*((p-5)/4)+5 ∧ Four p ((p-5)/4)
  have endpoint_iff {p : ℕ} (hp : p.Prime) :
      (∃ d, Four p d) ↔ FromFive p ∨ ∃ t, Four p (30*t) := by
    constructor
    · rintro ⟨d, h⟩
      obtain ⟨hd, hlt, h1, h2, h3, h4⟩ := h
      rcases step_cases hp hd hlt h1 h2 h3 h4 with ⟨t, rfl⟩ | h5
      · exact Or.inr ⟨t, hd, hlt, h1, h2, h3, h4⟩
      · have eq : (p-5)/4 = d := by omega
        exact Or.inl ⟨by omega, eq.symm ▸ show Four p d from ⟨hd, hlt, h1, h2, h3, h4⟩⟩
    · rintro (h | ⟨t, ht⟩)
      · exact ⟨_, h.2⟩
      · exact ⟨_, ht⟩
  have fromFive_residue {p : ℕ} (hp : p.Prime) (h : FromFive p) : p % 24 = 5 := by
    rcases h with ⟨he, hd, hlt, h1, h2, h3, h4⟩
    have six := (step_residues hp hd hlt h1 h2 h3 h4).1
    omega
  have tail_iff :
      (∀ p : ℕ, 100291 < p → p.Prime → ∃ d, Four p d) ↔ H1 ∧ H2 := by
    constructor
    · intro all
      constructor
      · intro p above hp other
        rcases (endpoint_iff hp).1 (all p above hp) with special | ordinary
        · exact (other (fromFive_residue hp special)).elim
        · exact ordinary
      · intro p above hp _
        change (¬ FromFive p) → ∃ t, Four p (30*t)
        intro noFive
        exact ((endpoint_iff hp).1 (all p above hp)).resolve_left noFive
    · rintro ⟨regular, exceptional⟩ p above hp
      apply (endpoint_iff hp).2
      by_cases res : p % 24 = 5
      · by_cases special : FromFive p
        · exact Or.inl special
        · exact Or.inr (exceptional p above hp res special)
      · exact Or.inr (regular p above hp res)
  have bound : S ⊆ Set.Iic 100291 := by
    intro p h
    change p ≤ 100291
    by_contra! above
    exact h.2 (tail_iff.2 ⟨regular, exceptional⟩ p above h.1)
  have eq := Set.inter_eq_self_of_subset_left bound
  exact ⟨(Set.finite_Iic 100291).subset bound, by simpa only [eq] using initial_count,
    last_bad, fun _ h => bound h⟩

end OMA.R_oeis_a216497_R2
