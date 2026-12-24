import OMAStatements.S_oeis_a204904

/-!
# The first repeated residue among odd primes

For each positive even gap through one million, a verified sieve supplies a
prime pair early enough to rule out every larger multiple at the first
collision. For the remaining gaps, the exact obstructions are collisions
across twice the gap and across three or more times the gap. The pigeonhole
principle locates the first collision among the first k/2 + 1 odd primes,
without an assumption on consecutive prime gaps.
-/
namespace OMA.R_oeis_a204904_R1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem finite_gap (k : ℕ) (hk : Even k) (hlo : 2 ≤ k) (hhi : k ≤ 1000000) :
    ∃ q : ℕ, 2 < q ∧ q.Prime ∧ (q+k).Prime ∧ q < k+3 := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a237656.R1.H1.lean#L20-L20 (via LTS Wiki)
  let M : ℕ := 1001500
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
      have hq1110 : q < 1110 := by have : M = 1001500 := rfl; nlinarith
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
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/oeis-a352185.lean#L71-L76 (via LTS Wiki)
  have union_bit (l : List ℕ) (mask : ℕ → ℕ) (i : ℕ) :
      (l.foldr (fun d s => mask d ||| s) 0).testBit i = true ↔
        ∃ d ∈ l, (mask d).testBit i = true := by
    induction l with
    | nil => simp
    | cons d l ih => simp [Bool.or_eq_true, ih]


  let seeds : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 31, 41, 53, 59, 67, 71, 79, 83, 101, 109, 113, 127, 131, 137, 139, 149, 151, 167, 173, 179, 191, 193, 211, 223, 227, 229, 241, 271, 331, 349, 367, 431, 439, 443, 487, 569, 607, 617, 659, 769, 881, 919, 1009, 1021, 1033, 1087, 1093, 1097, 1213, 1217, 1289, 1303, 1367, 1373, 1381, 1499]
  have seedOk : seeds.all (fun q => decide (2 < q ∧ q.Prime ∧ q < 1500)) = true := by
    decide +kernel
  let hit (q : ℕ) := (primeMask >>> (q + (q-2))) <<< (q-2)
  let covered := seeds.foldr (fun q acc => hit q ||| acc) 0
  let targets := (doubleMask capM 21 2 1) &&& ((1 <<< 1000001) - 1)
  have cert : targets &&& (covered ||| 1) = targets := by
    decide +kernel
  have hM : k < M := by change k < 1001500; omega
  have seedBit : ∀ t < M, (1 : ℕ).testBit t = true ↔ 2 ∣ t ∧ t < 2*2^0 := by
    intro t _
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
    norm_num
    omega
  have doubled : (doubleMask capM 21 2 1).testBit k = true := by
    apply (doubleMask_spec (show 0 < 2 by decide) 21 0 1 seedBit k hM).mpr
    exact ⟨even_iff_two_dvd.mp hk, by norm_num; omega⟩
  have lowBit (w i : ℕ) (h : i < w) : ((1 <<< w) - 1 : ℕ).testBit i = true := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true h]
  have ht : targets.testBit k = true := by
    dsimp only [targets]
    rw [Nat.testBit_and, doubled, lowBit 1000001 k (by omega)]
    rfl
  have marked := congrArg (fun a : ℕ => a.testBit k) cert
  simp only [Nat.testBit_and, Nat.testBit_or, ht, Bool.true_and, Bool.or_eq_true,
    Nat.testBit_one_eq_true_iff_self_eq_zero] at marked
  have hc : covered.testBit k = true := by rcases marked with h | h; exact h; omega
  obtain ⟨q,hq,hbit⟩ := (union_bit seeds hit k).mp hc
  have hs := of_decide_eq_true (List.all_eq_true.mp seedOk q hq)
  dsimp only [hit] at hbit
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight] at hbit
  have hi : q+(q-2)+(k-(q-2)) = q+k := by omega
  rw [hi] at hbit
  exact ⟨q,hs.1,hs.2.1,(primeMask_spec (by change q+k < 1001500; omega)).mp hbit.2,by omega⟩

open OMA.S_oeis_a204904

/-- Every gap in a collision is a multiple of the least common multiple.
The first-pair law holds without assumptions on consecutive prime gaps
exactly when all the larger-gap collisions have a strictly earlier witness. -/
private theorem first_pair_iff :
    (∀ n : ℕ, 0 < n → ∃ p q : ℕ,
  eligible n p q ∧
    (∀ p' q' : ℕ, eligible n p' q' → p < p' ∨ (p = p' ∧ q ≤ q')) ∧
    p - q = Nat.lcm n 2) ↔
    (∀ k q : ℕ, 1000000 < k → Even k → 2 < q →
    q + 2*k ≤ Nat.nth Nat.Prime (k/2 + 1) → q.Prime → (q + 2*k).Prime →
    ∃ s : ℕ, 2 < s ∧ s.Prime ∧ (s+k).Prime ∧ s+k < q+2*k) ∧
    (∀ k q j : ℕ, 1000000 < k → Even k → 2 < q → 3 ≤ j →
    q + j*k ≤ Nat.nth Nat.Prime (k/2 + 1) → q.Prime → (q+j*k).Prime →
    ∃ s : ℕ, 2 < s ∧ s.Prime ∧ (s+k).Prime ∧ s+k < q+j*k) := by
  constructor
  · intro claim
    have obstacle (k q j : ℕ) (hk : 1000000 < k) (he : Even k) (hq : 2 < q)
        (hj : 2 ≤ j) (hqp : q.Prime) (hp : (q+j*k).Prime) : ∃ s : ℕ, 2 < s ∧ s.Prime ∧ (s+k).Prime ∧ s+k < q+j*k := by
      have hkpos : 0 < k := by omega
      obtain ⟨p, s, hs, firstPair, gap⟩ := claim k hkpos
      rw [Nat.lcm_eq_left_iff_dvd.mpr (even_iff_two_dvd.mp he)] at gap
      obtain ⟨hs', hsp, hspr, hppr, _⟩ := hs
      have pform : p = s+k := by omega
      have smallGap : k < j*k := by
        have := Nat.mul_le_mul_right k hj
        omega
      have contender : eligible k (q+j*k) q :=
        ⟨hq, by omega, hqp, hp, by simp⟩
      obtain h | ⟨htie, hle⟩ := firstPair _ _ contender
      · exact ⟨s, hs', hspr, pform ▸ hppr, by omega⟩
      · omega
    exact ⟨fun k q hk he hq _ hp h2 => obstacle k q 2 hk he hq (by decide) hp h2,
      fun k q j hk he hq hj _ hp h2 => obstacle k q j hk he hq (by omega) hp h2⟩
  · rintro ⟨twoSteps, moreSteps⟩
    classical
    intro n hn
    let k := Nat.lcm n 2
    have hkpos : 0 < k := Nat.lcm_pos hn (by decide)
    have h2k : 2 ∣ k := Nat.dvd_lcm_right _ _
    have hk : 2 ≤ k := Nat.le_of_dvd hkpos h2k
    have heven : Even k := even_iff_two_dvd.mpr h2k
    have hk' : 2 * (k/2) = k := Nat.mul_div_cancel' h2k
    have boundPair : ∃ p q : ℕ, eligible n p q ∧ p ≤ Nat.nth Nat.Prime (k/2+1) := by
      let f (i : Fin (k/2+1)) := Nat.nth Nat.Prime (i.val + 1)
      let r (i : Fin (k/2+1)) : Fin (k/2) := ⟨(f i / 2) % (k/2), Nat.mod_lt _ (by omega)⟩
      have structureAt (i : Fin (k/2+1)) : 2 < f i ∧ (f i).Prime ∧ 2*(f i / 2)+1 = f i := by
        have hpi : (f i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i.val+1)
        have htwo : 2 < f i := by
          rw [← Nat.nth_prime_zero_eq_two]
          exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
        obtain ⟨z, hz⟩ := hpi.odd_of_ne_two (by omega)
        exact ⟨htwo, hpi, by omega⟩
      have pick (i j : Fin (k/2+1)) (hlt : i < j) (he : r i = r j) :
          ∃ p q : ℕ, eligible n p q ∧ p ≤ Nat.nth Nat.Prime (k/2+1) := by
        obtain ⟨htwo, hpi, hi⟩ := structureAt i
        obtain ⟨_, hpj, hj⟩ := structureAt j
        have hlt' : f i < f j :=
          Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_right hlt 1)
        have hh : f i / 2 ≡ f j / 2 [MOD k/2] := congrArg Fin.val he
        have hm := (hh.mul_left' 2).add_right 1
        rw [hk', hi, hj] at hm
        have hd := (Nat.modEq_iff_dvd' hlt'.le).mp hm
        have hindex : j.val + 1 ≤ k/2+1 := by have := j.isLt; omega
        exact ⟨f j, f i, ⟨htwo, hlt', hpi, hpj, (Nat.dvd_lcm_left n 2).trans hd⟩,
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hindex⟩
      obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
      rcases lt_or_gt_of_ne hne with h | h
      · exact pick i j h he
      · exact pick j i h he.symm
    obtain ⟨p₀, q₀, pair₀, bounded₀⟩ := boundPair
    have available : ∃ p q : ℕ, eligible n p q := ⟨p₀, q₀, pair₀⟩
    let p := Nat.find available
    have hasLower : ∃ q : ℕ, eligible n p q := Nat.find_spec available
    let q := Nat.find hasLower
    have witness : eligible n p q := Nat.find_spec hasLower
    have first (p' q' : ℕ) (h : eligible n p' q') :
        p < p' ∨ (p = p' ∧ q ≤ q') := by
      have hp : p ≤ p' := Nat.find_min' available ⟨q', h⟩
      rcases hp.lt_or_eq with ht | rfl
      · exact Or.inl ht
      · exact Or.inr ⟨rfl, Nat.find_min' hasLower h⟩
    refine ⟨p, q, witness, first, ?_⟩
    obtain ⟨hq, hqp, hqprime, hpprime, hdiv⟩ := witness
    have pBound : p ≤ Nat.nth Nat.Prime (k/2+1) :=
      (Nat.find_min' available (show ∃ q : ℕ, eligible n p₀ q from ⟨q₀, pair₀⟩)).trans bounded₀
    obtain ⟨a, ha⟩ := hpprime.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hqprime.odd_of_ne_two (by omega)
    have hgap : k ∣ p-q := Nat.lcm_dvd hdiv (by omega)
    obtain ⟨j, hj⟩ := hgap
    have heq : p = q + j*k := by rw [Nat.mul_comm] at hj; omega
    by_cases hone : j = 1
    · simpa [hone] using hj
    have hnz : j ≠ 0 := by rintro rfl; simp at heq; omega
    have hdouble : 2*k ≤ j*k := Nat.mul_le_mul_right k (by omega)
    have earlier : ∃ s : ℕ, 2 < s ∧ s.Prime ∧ (s+k).Prime ∧ s+k < p := by
      by_cases hsmall : k ≤ 1000000
      · obtain ⟨s, hs, hsp, hsk, hbound⟩ := finite_gap k heven hk hsmall
        exact ⟨s, hs, hsp, hsk, by omega⟩
      · by_cases htwo : j = 2
        · subst j
          rw [heq]
          exact twoSteps k q (by omega) heven hq (heq ▸ pBound) hqprime (heq ▸ hpprime)
        · rw [heq]
          exact moreSteps k q j (by omega) heven hq (by omega) (heq ▸ pBound) hqprime (heq ▸ hpprime)
    obtain ⟨s, hs, hsp, hsk, hbefore⟩ := earlier
    have competitor : eligible n (s+k) s :=
      ⟨hs, by omega, hsp, hsk, by simpa using Nat.dvd_lcm_left n 2⟩
    have hle := first (s+k) s competitor
    omega

/-- A collision across two steps of size k has a strictly earlier exact-gap pair. -/
def H1 : Prop := ∀ k q : ℕ, 1000000 < k → Even k → 2 < q →
    q + 2*k ≤ Nat.nth Nat.Prime (k/2 + 1) → q.Prime → (q + 2*k).Prime →
    ∃ s : ℕ, 2 < s ∧ s.Prime ∧ (s+k).Prime ∧ s+k < q+2*k

/-- The corresponding obstruction for collisions across three or more steps of size k. -/
def H2 : Prop := ∀ k q j : ℕ, 1000000 < k → Even k → 2 < q → 3 ≤ j →
    q + j*k ≤ Nat.nth Nat.Prime (k/2 + 1) → q.Prime → (q+j*k).Prime →
    ∃ s : ℕ, 2 < s ∧ s.Prime ∧ (s+k).Prime ∧ s+k < q+j*k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a204904.main := by
  intro twoSteps moreSteps _
  exact first_pair_iff.mpr ⟨twoSteps, moreSteps⟩

end OMA.R_oeis_a204904_R1
