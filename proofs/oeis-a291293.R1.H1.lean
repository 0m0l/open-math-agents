import OMAReductions.R_oeis_a291293_R1
import Mathlib

-- The upper part is verified by reverse induction. Each start reaches
-- either a larger in-range value or an explicitly checked prime.
namespace OMA.P_oeis_a291293_R1_H1


open ArithmeticFunction

-- The trial-division proof for the small table is adapted from
-- @Falcury's proofs/oeis-a237712.R1.H1.lean.
private def scan (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if Nat.blt p (d*d) then true
    else if Nat.beq (p % d) 0 then false else scan p fuel (d+1)

private theorem scan_spec (p fuel d : ℕ) : scan p fuel d = true ↔
    ∀ m, d ≤ m → m < d + fuel → m*m ≤ p → ¬ m ∣ p := by
  induction fuel generalizing d with
  | zero => simp [scan]; omega
  | succ fuel ih =>
    simp only [scan, Nat.blt_eq, Nat.beq_eq]
    by_cases h : p < d*d
    · simp only [if_pos h, true_iff]
      intro m hdm _ hm
      have := Nat.mul_le_mul hdm hdm
      omega
    · simp only [if_neg h]
      by_cases hd : p % d = 0
      · simp only [if_pos hd, Bool.false_eq_true, false_iff]
        intro hall
        exact hall d le_rfl (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hd)
      · rw [if_neg hd, ih]
        constructor
        · intro tail m hm hb hsq
          rcases eq_or_lt_of_le hm with rfl | hlt
          · exact fun hz => hd (Nat.mod_eq_zero_of_dvd hz)
          · exact tail m hlt (by omega) hsq
        · intro hall m hm hb hsq
          exact hall m (by omega) (by omega) hsq

private def trialPrime (p : ℕ) : Bool := Nat.ble 2 p && scan p p 2

private theorem trialPrime_spec (p : ℕ) : trialPrime p = true ↔ p.Prime := by
  rw [trialPrime, Bool.and_eq_true, Nat.ble_eq, scan_spec, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp, fun m hm hroot => h m hm ?_ (Nat.le_sqrt.mp hroot)⟩
    have := Nat.sqrt_le_self p
    omega
  · rintro ⟨hp,h⟩
    exact ⟨hp, fun m hm _ hsq => h m hm (Nat.le_sqrt.mpr hsq)⟩

private def tiny : ℕ := 0x20808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
private theorem tiny_ok (p : Fin 1001) : tiny.testBit p.val = trialPrime p.val := by
  revert p
  decide +kernel

-- The gcd test rules out every possible small prime factor at once.
private def primeOK (b p : ℕ) : Bool :=
  decide (1 < p ∧ p ≤ b^2 ∧ Nat.gcd p (Nat.factorial b) = 1)

private theorem primeOK_sound {b p : ℕ} (h : primeOK b p = true) : p.Prime := by
  obtain ⟨hp, hb, hg⟩ := of_decide_eq_true h
  have hm : b < p.minFac := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hg
  by_contra hn
  have hf := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  nlinarith

private def prime (n : ℕ) : Bool :=
  if n ≤ 1000 then tiny.testBit n
  else if n ≤ 102400 then primeOK 320 n
  else if n ≤ 360000 then primeOK 600 n
  else if n ≤ 1000000 then primeOK 1000 n
  else primeOK 2100 n

private theorem prime_sound {n : ℕ} (h : prime n = true) : n.Prime := by
  unfold prime at h
  split at h
  · next hn => exact (trialPrime_spec n).mp ((tiny_ok ⟨n, by omega⟩).symm.trans h)
  · split_ifs at h <;> exact primeOK_sound h

-- This is only a search heuristic. Each actual factor is checked below.
private def firstDiv (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => if n%p = 0 then p else firstDiv n ps

private def pick (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 else
  if n % 3 = 0 then 3 else
  if n % 5 = 0 then 5 else
  if n % 7 = 0 then 7 else
  if n % 11 = 0 then 11 else
  if n % 13 = 0 then 13 else
  if n % 17 = 0 then 17 else
  if n % 19 = 0 then 19 else
  if n.gcd 331726556966322934846277 ≠ 1 then
    firstDiv n [23,29,31,37,41,43,47,53,59,61,67,71,73,79]
  else
  if n.gcd 70026230763209398641977360107 ≠ 1 then
    firstDiv n [83,89,97,101,103,107,109,113,127,131,137,139,149,151]
  else
  if n.gcd 84672049808161844349998944474309 ≠ 1 then
    firstDiv n [157,163,167,173,179,181,191,193,197,199,211,223,227,229]
  else
  if n.gcd 10228075803973194743700035502667943 ≠ 1 then
    firstDiv n [233,239,241,251,257,263,269,271,277,281,283,293,307,311]
  else
  if n.gcd 521240962681443999603450025479989737 ≠ 1 then
    firstDiv n [313,317,331,337,347,349,353,359,367,373,379,383,389,397]
  else
  if n.gcd 10287126109569431798751554482218383227 ≠ 1 then
    firstDiv n [401,409,419,421,431,433,439,443,449,457,461,463,467,479]
  else
  if n.gcd 144813332492501998464994127576367138533 ≠ 1 then
    firstDiv n [487,491,499,503,509,521,523,541,547,557,563,569,571,577]
  else
  if n.gcd 1289496910277200324837150304126112030409 ≠ 1 then
    firstDiv n [587,593,599,601,607,613,617,619,631,641,643,647,653,659]
  else
  if n.gcd 8448985040079836310845720403168245861147 ≠ 1 then
    firstDiv n [661,673,677,683,691,701,709,719,727,733,739,743,751,757]
  else
  if n.gcd 52891729284577635925751670752728831313407 ≠ 1 then
    firstDiv n [761,769,773,787,797,809,811,821,823,827,829,839,853,857]
  else
  if n.gcd 251821477723619370857943214691962982574121 ≠ 1 then
    firstDiv n [859,863,877,881,883,887,907,911,919,929,937,941,947,953]
  else
  if n.gcd 1099798590064677469549197885173027379611051 ≠ 1 then
    firstDiv n [967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049]
  else
  if n.gcd 3592687205835162577610426647234473738960007 ≠ 1 then
    firstDiv n [1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151]
  else
  if n.gcd 13309749895480639431028689832061295488332379 ≠ 1 then
    firstDiv n [1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249]
  else
  if n.gcd 39701500863663288496935465277118226244953289 ≠ 1 then
    firstDiv n [1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361]
  else
  if n.gcd 136077516351562367588454332613853588220277197 ≠ 1 then
    firstDiv n [1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459]
  else
  if n.gcd 326400234605087393163341659787802666761905591 ≠ 1 then
    firstDiv n [1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559]
  else
  if n.gcd 759975106770996719668998718127683450744109399 ≠ 1 then
    firstDiv n [1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657]
  else
  if n.gcd 1860212549357554993964169225885508671455125109 ≠ 1 then
    firstDiv n [1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759]
  else
  if n.gcd 4654941893511917033014074215547463939545099241 ≠ 1 then
    firstDiv n [1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877]
  else
  if n.gcd 10788122379848793975375320035882191773160551453 ≠ 1 then
    firstDiv n [1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997]
  else
  if n.gcd 22554626566205030443348553633674292962688612957 ≠ 1 then
    firstDiv n [1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089]
  else
  if n.gcd 2099 ≠ 1 then
    firstDiv n [2099]
  else
  0

-- Recover the full p-power block by taking a gcd with p^23. A failed
-- split yields zero and cannot furnish a step of the certificate.
private def calcSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, n =>
    if n = 1 then 1 else
    if prime n then n+1 else
      let p := pick n
      let a := n.gcd (p^23)
      let b := n/a
      if prime p && decide (a*b = n ∧ a.gcd b = 1) then
        ((a*p-1)/(p-1)) * calcSum fuel b
      else 0

private theorem blockSum {a p : ℕ} (hp : p.Prime) (ha : a ∣ p^23) :
    (a*p-1)/(p-1) = sigma 1 a := by
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
  rw [sigma_one_apply_prime_pow hp, ← pow_succ, ← geom_sum_mul_of_one_le hp.one_le]
  exact Nat.mul_div_cancel _ (by have := hp.two_le; omega : 0 < p-1)

private theorem sum_sound (fuel n : ℕ) (h : calcSum fuel n ≠ 0) :
    calcSum fuel n = sigma 1 n := by
  induction fuel generalizing n with
  | zero => simp [calcSum] at h
  | succ f ih =>
    rw [calcSum] at h ⊢
    split
    · next hn => subst n; simp
    · split
      · next hp =>
          rw [sigma_one_apply, (prime_sound hp).divisors, Finset.sum_pair (prime_sound hp).ne_one.symm]
          exact add_comm _ _
      · next hn hp =>
          simp only [hn, hp, Bool.false_eq_true, if_false] at h
          dsimp only
          split
          · next hc =>
              have hq := hc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
              obtain ⟨hpp,he,hcop⟩ := hq
              rw [if_pos hc] at h
              have htail := right_ne_zero_of_mul h
              rw [ih _ htail, blockSum (prime_sound hpp) (Nat.gcd_dvd_right _ _),
                ← isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime _ _ from hcop), he]
          · next hc => rw [if_neg hc] at h; exact (h rfl).elim

-- The first step can use an increasing value inside the interval. The
-- remaining tails must terminate with an explicit prime check.
private def trail : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, n => prime n || (decide (calcSum 8 n ≠ 0) && trail fuel (calcSum 8 n - 1))

private def cell (n : ℕ) : Bool :=
  prime n ||
    (let y := calcSum 8 n - 1
     decide (n < y) && (decide (y ≤ 100000) || trail 32 y))

private def run : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, n => cell n && run k (n+1)

private def advance (n : ℕ) := sigma 1 n - 1

private def reaches (n : ℕ) := ∃ j : ℕ, (advance^[j] n).Prime

private theorem prepend {n : ℕ} (h : reaches (advance n)) : reaches n := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j+1, by rw [Function.iterate_succ_apply]; exact hj⟩

private theorem tail_sound (fuel n : ℕ) (h : trail fuel n = true) : reaches n := by
  induction fuel generalizing n with
  | zero => simp [trail] at h
  | succ k ih =>
    rw [trail,Bool.or_eq_true] at h
    rcases h with hp | ht
    · exact ⟨0, prime_sound hp⟩
    · rw [Bool.and_eq_true,decide_eq_true_eq] at ht
      apply prepend
      unfold advance
      rw [← sum_sound 8 n ht.1]
      exact ih _ ht.2

private theorem cell_sound (n : ℕ) (h : cell n = true)
    (ih : ∀ y : ℕ, n < y → y ≤ 100000 → reaches y) : reaches n := by
  unfold cell at h
  rw [Bool.or_eq_true] at h
  rcases h with hp|ht
  · exact ⟨0,prime_sound hp⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
    have hn : calcSum 8 n ≠ 0 := by omega
    apply prepend
    unfold advance
    rw [← sum_sound 8 n hn]
    exact ht.2.elim (ih _ ht.1) (tail_sound 32 _)

private theorem run_sound {k a n : ℕ} (h : run k a = true) (l : a ≤ n) (u : n < a+k) :
    cell n = true := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    rw [run,Bool.and_eq_true] at h
    by_cases he : n = a
    · subst n; exact h.1
    · exact ih h.2 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part201 : run 500 201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part701 : run 500 701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part1201 : run 500 1201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part1701 : run 500 1701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part2201 : run 500 2201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part2701 : run 500 2701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part3201 : run 500 3201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part3701 : run 500 3701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part4201 : run 500 4201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part4701 : run 500 4701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part5201 : run 500 5201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part5701 : run 500 5701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part6201 : run 500 6201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part6701 : run 500 6701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part7201 : run 500 7201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part7701 : run 500 7701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part8201 : run 500 8201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part8701 : run 500 8701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part9201 : run 500 9201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part9701 : run 500 9701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part10201 : run 500 10201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part10701 : run 500 10701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part11201 : run 500 11201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part11701 : run 500 11701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part12201 : run 500 12201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part12701 : run 500 12701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part13201 : run 500 13201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part13701 : run 500 13701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part14201 : run 500 14201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part14701 : run 500 14701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part15201 : run 500 15201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part15701 : run 500 15701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part16201 : run 500 16201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part16701 : run 500 16701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part17201 : run 500 17201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part17701 : run 500 17701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part18201 : run 500 18201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part18701 : run 500 18701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part19201 : run 500 19201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part19701 : run 500 19701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part20201 : run 500 20201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part20701 : run 500 20701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part21201 : run 500 21201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part21701 : run 500 21701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part22201 : run 500 22201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part22701 : run 500 22701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part23201 : run 500 23201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part23701 : run 500 23701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part24201 : run 500 24201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part24701 : run 500 24701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part25201 : run 500 25201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part25701 : run 500 25701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part26201 : run 500 26201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part26701 : run 500 26701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part27201 : run 500 27201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part27701 : run 500 27701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part28201 : run 500 28201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part28701 : run 500 28701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part29201 : run 500 29201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part29701 : run 500 29701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part30201 : run 500 30201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part30701 : run 500 30701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part31201 : run 500 31201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part31701 : run 500 31701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part32201 : run 500 32201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part32701 : run 500 32701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part33201 : run 500 33201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part33701 : run 500 33701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part34201 : run 500 34201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part34701 : run 500 34701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part35201 : run 500 35201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part35701 : run 500 35701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part36201 : run 500 36201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part36701 : run 500 36701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part37201 : run 500 37201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part37701 : run 500 37701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part38201 : run 500 38201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part38701 : run 500 38701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part39201 : run 500 39201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part39701 : run 500 39701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part40201 : run 500 40201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part40701 : run 500 40701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part41201 : run 500 41201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part41701 : run 500 41701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part42201 : run 500 42201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part42701 : run 500 42701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part43201 : run 500 43201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part43701 : run 500 43701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part44201 : run 500 44201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part44701 : run 500 44701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part45201 : run 500 45201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part45701 : run 500 45701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part46201 : run 500 46201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part46701 : run 500 46701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part47201 : run 500 47201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part47701 : run 500 47701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part48201 : run 500 48201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part48701 : run 500 48701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part49201 : run 500 49201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part49701 : run 500 49701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part50201 : run 500 50201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part50701 : run 500 50701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part51201 : run 500 51201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part51701 : run 500 51701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part52201 : run 500 52201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part52701 : run 500 52701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part53201 : run 500 53201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part53701 : run 500 53701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part54201 : run 500 54201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part54701 : run 500 54701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part55201 : run 500 55201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part55701 : run 500 55701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part56201 : run 500 56201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part56701 : run 500 56701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part57201 : run 500 57201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part57701 : run 500 57701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part58201 : run 500 58201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part58701 : run 500 58701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part59201 : run 500 59201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part59701 : run 500 59701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part60201 : run 500 60201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part60701 : run 500 60701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part61201 : run 500 61201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part61701 : run 500 61701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part62201 : run 500 62201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part62701 : run 500 62701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part63201 : run 500 63201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part63701 : run 500 63701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part64201 : run 500 64201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part64701 : run 500 64701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part65201 : run 500 65201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part65701 : run 500 65701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part66201 : run 500 66201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part66701 : run 500 66701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part67201 : run 500 67201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part67701 : run 500 67701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part68201 : run 500 68201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part68701 : run 500 68701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part69201 : run 500 69201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part69701 : run 500 69701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part70201 : run 500 70201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part70701 : run 500 70701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part71201 : run 500 71201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part71701 : run 500 71701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part72201 : run 500 72201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part72701 : run 500 72701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part73201 : run 500 73201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part73701 : run 500 73701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part74201 : run 500 74201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part74701 : run 500 74701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part75201 : run 500 75201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part75701 : run 500 75701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part76201 : run 500 76201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part76701 : run 500 76701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part77201 : run 500 77201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part77701 : run 500 77701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part78201 : run 500 78201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part78701 : run 500 78701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part79201 : run 500 79201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part79701 : run 500 79701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part80201 : run 500 80201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part80701 : run 500 80701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part81201 : run 500 81201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part81701 : run 500 81701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part82201 : run 500 82201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part82701 : run 500 82701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part83201 : run 500 83201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part83701 : run 500 83701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part84201 : run 500 84201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part84701 : run 500 84701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part85201 : run 500 85201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part85701 : run 500 85701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part86201 : run 500 86201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part86701 : run 500 86701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part87201 : run 500 87201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part87701 : run 500 87701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part88201 : run 500 88201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part88701 : run 500 88701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part89201 : run 500 89201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part89701 : run 500 89701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part90201 : run 500 90201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part90701 : run 500 90701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part91201 : run 500 91201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part91701 : run 500 91701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part92201 : run 500 92201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part92701 : run 500 92701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part93201 : run 500 93201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part93701 : run 500 93701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part94201 : run 500 94201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part94701 : run 500 94701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part95201 : run 500 95201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part95701 : run 500 95701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part96201 : run 500 96201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part96701 : run 500 96701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part97201 : run 500 97201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part97701 : run 500 97701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part98201 : run 500 98201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part98701 : run 500 98701 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part99201 : run 500 99201 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem part99701 : run 300 99701 = true := by decide +kernel

set_option maxHeartbeats 25000000 in
private theorem checked (n : ℕ) (hl : 200 < n) (hu : n ≤ 100000) : cell n = true := by
  by_cases h0 : n < 50201
  · by_cases h1 : n < 25201
    · by_cases h2 : n < 12701
      · by_cases h3 : n < 6701
        · by_cases h4 : n < 3701
          · by_cases h5 : n < 2201
            · by_cases h6 : n < 1201
              · by_cases h7 : n < 701
                · exact run_sound part201 (by omega) (by omega)
                · exact run_sound part701 (by omega) (by omega)
              · by_cases h8 : n < 1701
                · exact run_sound part1201 (by omega) (by omega)
                · exact run_sound part1701 (by omega) (by omega)
            · by_cases h9 : n < 3201
              · by_cases h10 : n < 2701
                · exact run_sound part2201 (by omega) (by omega)
                · exact run_sound part2701 (by omega) (by omega)
              · exact run_sound part3201 (by omega) (by omega)
          · by_cases h11 : n < 5201
            · by_cases h12 : n < 4701
              · by_cases h13 : n < 4201
                · exact run_sound part3701 (by omega) (by omega)
                · exact run_sound part4201 (by omega) (by omega)
              · exact run_sound part4701 (by omega) (by omega)
            · by_cases h14 : n < 6201
              · by_cases h15 : n < 5701
                · exact run_sound part5201 (by omega) (by omega)
                · exact run_sound part5701 (by omega) (by omega)
              · exact run_sound part6201 (by omega) (by omega)
        · by_cases h16 : n < 9701
          · by_cases h17 : n < 8201
            · by_cases h18 : n < 7701
              · by_cases h19 : n < 7201
                · exact run_sound part6701 (by omega) (by omega)
                · exact run_sound part7201 (by omega) (by omega)
              · exact run_sound part7701 (by omega) (by omega)
            · by_cases h20 : n < 9201
              · by_cases h21 : n < 8701
                · exact run_sound part8201 (by omega) (by omega)
                · exact run_sound part8701 (by omega) (by omega)
              · exact run_sound part9201 (by omega) (by omega)
          · by_cases h22 : n < 11201
            · by_cases h23 : n < 10701
              · by_cases h24 : n < 10201
                · exact run_sound part9701 (by omega) (by omega)
                · exact run_sound part10201 (by omega) (by omega)
              · exact run_sound part10701 (by omega) (by omega)
            · by_cases h25 : n < 12201
              · by_cases h26 : n < 11701
                · exact run_sound part11201 (by omega) (by omega)
                · exact run_sound part11701 (by omega) (by omega)
              · exact run_sound part12201 (by omega) (by omega)
      · by_cases h27 : n < 19201
        · by_cases h28 : n < 16201
          · by_cases h29 : n < 14701
            · by_cases h30 : n < 13701
              · by_cases h31 : n < 13201
                · exact run_sound part12701 (by omega) (by omega)
                · exact run_sound part13201 (by omega) (by omega)
              · by_cases h32 : n < 14201
                · exact run_sound part13701 (by omega) (by omega)
                · exact run_sound part14201 (by omega) (by omega)
            · by_cases h33 : n < 15701
              · by_cases h34 : n < 15201
                · exact run_sound part14701 (by omega) (by omega)
                · exact run_sound part15201 (by omega) (by omega)
              · exact run_sound part15701 (by omega) (by omega)
          · by_cases h35 : n < 17701
            · by_cases h36 : n < 17201
              · by_cases h37 : n < 16701
                · exact run_sound part16201 (by omega) (by omega)
                · exact run_sound part16701 (by omega) (by omega)
              · exact run_sound part17201 (by omega) (by omega)
            · by_cases h38 : n < 18701
              · by_cases h39 : n < 18201
                · exact run_sound part17701 (by omega) (by omega)
                · exact run_sound part18201 (by omega) (by omega)
              · exact run_sound part18701 (by omega) (by omega)
        · by_cases h40 : n < 22201
          · by_cases h41 : n < 20701
            · by_cases h42 : n < 20201
              · by_cases h43 : n < 19701
                · exact run_sound part19201 (by omega) (by omega)
                · exact run_sound part19701 (by omega) (by omega)
              · exact run_sound part20201 (by omega) (by omega)
            · by_cases h44 : n < 21701
              · by_cases h45 : n < 21201
                · exact run_sound part20701 (by omega) (by omega)
                · exact run_sound part21201 (by omega) (by omega)
              · exact run_sound part21701 (by omega) (by omega)
          · by_cases h46 : n < 23701
            · by_cases h47 : n < 23201
              · by_cases h48 : n < 22701
                · exact run_sound part22201 (by omega) (by omega)
                · exact run_sound part22701 (by omega) (by omega)
              · exact run_sound part23201 (by omega) (by omega)
            · by_cases h49 : n < 24701
              · by_cases h50 : n < 24201
                · exact run_sound part23701 (by omega) (by omega)
                · exact run_sound part24201 (by omega) (by omega)
              · exact run_sound part24701 (by omega) (by omega)
    · by_cases h51 : n < 37701
      · by_cases h52 : n < 31701
        · by_cases h53 : n < 28701
          · by_cases h54 : n < 27201
            · by_cases h55 : n < 26201
              · by_cases h56 : n < 25701
                · exact run_sound part25201 (by omega) (by omega)
                · exact run_sound part25701 (by omega) (by omega)
              · by_cases h57 : n < 26701
                · exact run_sound part26201 (by omega) (by omega)
                · exact run_sound part26701 (by omega) (by omega)
            · by_cases h58 : n < 28201
              · by_cases h59 : n < 27701
                · exact run_sound part27201 (by omega) (by omega)
                · exact run_sound part27701 (by omega) (by omega)
              · exact run_sound part28201 (by omega) (by omega)
          · by_cases h60 : n < 30201
            · by_cases h61 : n < 29701
              · by_cases h62 : n < 29201
                · exact run_sound part28701 (by omega) (by omega)
                · exact run_sound part29201 (by omega) (by omega)
              · exact run_sound part29701 (by omega) (by omega)
            · by_cases h63 : n < 31201
              · by_cases h64 : n < 30701
                · exact run_sound part30201 (by omega) (by omega)
                · exact run_sound part30701 (by omega) (by omega)
              · exact run_sound part31201 (by omega) (by omega)
        · by_cases h65 : n < 34701
          · by_cases h66 : n < 33201
            · by_cases h67 : n < 32701
              · by_cases h68 : n < 32201
                · exact run_sound part31701 (by omega) (by omega)
                · exact run_sound part32201 (by omega) (by omega)
              · exact run_sound part32701 (by omega) (by omega)
            · by_cases h69 : n < 34201
              · by_cases h70 : n < 33701
                · exact run_sound part33201 (by omega) (by omega)
                · exact run_sound part33701 (by omega) (by omega)
              · exact run_sound part34201 (by omega) (by omega)
          · by_cases h71 : n < 36201
            · by_cases h72 : n < 35701
              · by_cases h73 : n < 35201
                · exact run_sound part34701 (by omega) (by omega)
                · exact run_sound part35201 (by omega) (by omega)
              · exact run_sound part35701 (by omega) (by omega)
            · by_cases h74 : n < 37201
              · by_cases h75 : n < 36701
                · exact run_sound part36201 (by omega) (by omega)
                · exact run_sound part36701 (by omega) (by omega)
              · exact run_sound part37201 (by omega) (by omega)
      · by_cases h76 : n < 44201
        · by_cases h77 : n < 41201
          · by_cases h78 : n < 39701
            · by_cases h79 : n < 38701
              · by_cases h80 : n < 38201
                · exact run_sound part37701 (by omega) (by omega)
                · exact run_sound part38201 (by omega) (by omega)
              · by_cases h81 : n < 39201
                · exact run_sound part38701 (by omega) (by omega)
                · exact run_sound part39201 (by omega) (by omega)
            · by_cases h82 : n < 40701
              · by_cases h83 : n < 40201
                · exact run_sound part39701 (by omega) (by omega)
                · exact run_sound part40201 (by omega) (by omega)
              · exact run_sound part40701 (by omega) (by omega)
          · by_cases h84 : n < 42701
            · by_cases h85 : n < 42201
              · by_cases h86 : n < 41701
                · exact run_sound part41201 (by omega) (by omega)
                · exact run_sound part41701 (by omega) (by omega)
              · exact run_sound part42201 (by omega) (by omega)
            · by_cases h87 : n < 43701
              · by_cases h88 : n < 43201
                · exact run_sound part42701 (by omega) (by omega)
                · exact run_sound part43201 (by omega) (by omega)
              · exact run_sound part43701 (by omega) (by omega)
        · by_cases h89 : n < 47201
          · by_cases h90 : n < 45701
            · by_cases h91 : n < 45201
              · by_cases h92 : n < 44701
                · exact run_sound part44201 (by omega) (by omega)
                · exact run_sound part44701 (by omega) (by omega)
              · exact run_sound part45201 (by omega) (by omega)
            · by_cases h93 : n < 46701
              · by_cases h94 : n < 46201
                · exact run_sound part45701 (by omega) (by omega)
                · exact run_sound part46201 (by omega) (by omega)
              · exact run_sound part46701 (by omega) (by omega)
          · by_cases h95 : n < 48701
            · by_cases h96 : n < 48201
              · by_cases h97 : n < 47701
                · exact run_sound part47201 (by omega) (by omega)
                · exact run_sound part47701 (by omega) (by omega)
              · exact run_sound part48201 (by omega) (by omega)
            · by_cases h98 : n < 49701
              · by_cases h99 : n < 49201
                · exact run_sound part48701 (by omega) (by omega)
                · exact run_sound part49201 (by omega) (by omega)
              · exact run_sound part49701 (by omega) (by omega)
  · by_cases h100 : n < 75201
    · by_cases h101 : n < 62701
      · by_cases h102 : n < 56701
        · by_cases h103 : n < 53701
          · by_cases h104 : n < 52201
            · by_cases h105 : n < 51201
              · by_cases h106 : n < 50701
                · exact run_sound part50201 (by omega) (by omega)
                · exact run_sound part50701 (by omega) (by omega)
              · by_cases h107 : n < 51701
                · exact run_sound part51201 (by omega) (by omega)
                · exact run_sound part51701 (by omega) (by omega)
            · by_cases h108 : n < 53201
              · by_cases h109 : n < 52701
                · exact run_sound part52201 (by omega) (by omega)
                · exact run_sound part52701 (by omega) (by omega)
              · exact run_sound part53201 (by omega) (by omega)
          · by_cases h110 : n < 55201
            · by_cases h111 : n < 54701
              · by_cases h112 : n < 54201
                · exact run_sound part53701 (by omega) (by omega)
                · exact run_sound part54201 (by omega) (by omega)
              · exact run_sound part54701 (by omega) (by omega)
            · by_cases h113 : n < 56201
              · by_cases h114 : n < 55701
                · exact run_sound part55201 (by omega) (by omega)
                · exact run_sound part55701 (by omega) (by omega)
              · exact run_sound part56201 (by omega) (by omega)
        · by_cases h115 : n < 59701
          · by_cases h116 : n < 58201
            · by_cases h117 : n < 57701
              · by_cases h118 : n < 57201
                · exact run_sound part56701 (by omega) (by omega)
                · exact run_sound part57201 (by omega) (by omega)
              · exact run_sound part57701 (by omega) (by omega)
            · by_cases h119 : n < 59201
              · by_cases h120 : n < 58701
                · exact run_sound part58201 (by omega) (by omega)
                · exact run_sound part58701 (by omega) (by omega)
              · exact run_sound part59201 (by omega) (by omega)
          · by_cases h121 : n < 61201
            · by_cases h122 : n < 60701
              · by_cases h123 : n < 60201
                · exact run_sound part59701 (by omega) (by omega)
                · exact run_sound part60201 (by omega) (by omega)
              · exact run_sound part60701 (by omega) (by omega)
            · by_cases h124 : n < 62201
              · by_cases h125 : n < 61701
                · exact run_sound part61201 (by omega) (by omega)
                · exact run_sound part61701 (by omega) (by omega)
              · exact run_sound part62201 (by omega) (by omega)
      · by_cases h126 : n < 69201
        · by_cases h127 : n < 66201
          · by_cases h128 : n < 64701
            · by_cases h129 : n < 63701
              · by_cases h130 : n < 63201
                · exact run_sound part62701 (by omega) (by omega)
                · exact run_sound part63201 (by omega) (by omega)
              · by_cases h131 : n < 64201
                · exact run_sound part63701 (by omega) (by omega)
                · exact run_sound part64201 (by omega) (by omega)
            · by_cases h132 : n < 65701
              · by_cases h133 : n < 65201
                · exact run_sound part64701 (by omega) (by omega)
                · exact run_sound part65201 (by omega) (by omega)
              · exact run_sound part65701 (by omega) (by omega)
          · by_cases h134 : n < 67701
            · by_cases h135 : n < 67201
              · by_cases h136 : n < 66701
                · exact run_sound part66201 (by omega) (by omega)
                · exact run_sound part66701 (by omega) (by omega)
              · exact run_sound part67201 (by omega) (by omega)
            · by_cases h137 : n < 68701
              · by_cases h138 : n < 68201
                · exact run_sound part67701 (by omega) (by omega)
                · exact run_sound part68201 (by omega) (by omega)
              · exact run_sound part68701 (by omega) (by omega)
        · by_cases h139 : n < 72201
          · by_cases h140 : n < 70701
            · by_cases h141 : n < 70201
              · by_cases h142 : n < 69701
                · exact run_sound part69201 (by omega) (by omega)
                · exact run_sound part69701 (by omega) (by omega)
              · exact run_sound part70201 (by omega) (by omega)
            · by_cases h143 : n < 71701
              · by_cases h144 : n < 71201
                · exact run_sound part70701 (by omega) (by omega)
                · exact run_sound part71201 (by omega) (by omega)
              · exact run_sound part71701 (by omega) (by omega)
          · by_cases h145 : n < 73701
            · by_cases h146 : n < 73201
              · by_cases h147 : n < 72701
                · exact run_sound part72201 (by omega) (by omega)
                · exact run_sound part72701 (by omega) (by omega)
              · exact run_sound part73201 (by omega) (by omega)
            · by_cases h148 : n < 74701
              · by_cases h149 : n < 74201
                · exact run_sound part73701 (by omega) (by omega)
                · exact run_sound part74201 (by omega) (by omega)
              · exact run_sound part74701 (by omega) (by omega)
    · by_cases h150 : n < 87701
      · by_cases h151 : n < 81701
        · by_cases h152 : n < 78701
          · by_cases h153 : n < 77201
            · by_cases h154 : n < 76201
              · by_cases h155 : n < 75701
                · exact run_sound part75201 (by omega) (by omega)
                · exact run_sound part75701 (by omega) (by omega)
              · by_cases h156 : n < 76701
                · exact run_sound part76201 (by omega) (by omega)
                · exact run_sound part76701 (by omega) (by omega)
            · by_cases h157 : n < 78201
              · by_cases h158 : n < 77701
                · exact run_sound part77201 (by omega) (by omega)
                · exact run_sound part77701 (by omega) (by omega)
              · exact run_sound part78201 (by omega) (by omega)
          · by_cases h159 : n < 80201
            · by_cases h160 : n < 79701
              · by_cases h161 : n < 79201
                · exact run_sound part78701 (by omega) (by omega)
                · exact run_sound part79201 (by omega) (by omega)
              · exact run_sound part79701 (by omega) (by omega)
            · by_cases h162 : n < 81201
              · by_cases h163 : n < 80701
                · exact run_sound part80201 (by omega) (by omega)
                · exact run_sound part80701 (by omega) (by omega)
              · exact run_sound part81201 (by omega) (by omega)
        · by_cases h164 : n < 84701
          · by_cases h165 : n < 83201
            · by_cases h166 : n < 82701
              · by_cases h167 : n < 82201
                · exact run_sound part81701 (by omega) (by omega)
                · exact run_sound part82201 (by omega) (by omega)
              · exact run_sound part82701 (by omega) (by omega)
            · by_cases h168 : n < 84201
              · by_cases h169 : n < 83701
                · exact run_sound part83201 (by omega) (by omega)
                · exact run_sound part83701 (by omega) (by omega)
              · exact run_sound part84201 (by omega) (by omega)
          · by_cases h170 : n < 86201
            · by_cases h171 : n < 85701
              · by_cases h172 : n < 85201
                · exact run_sound part84701 (by omega) (by omega)
                · exact run_sound part85201 (by omega) (by omega)
              · exact run_sound part85701 (by omega) (by omega)
            · by_cases h173 : n < 87201
              · by_cases h174 : n < 86701
                · exact run_sound part86201 (by omega) (by omega)
                · exact run_sound part86701 (by omega) (by omega)
              · exact run_sound part87201 (by omega) (by omega)
      · by_cases h175 : n < 94201
        · by_cases h176 : n < 91201
          · by_cases h177 : n < 89701
            · by_cases h178 : n < 88701
              · by_cases h179 : n < 88201
                · exact run_sound part87701 (by omega) (by omega)
                · exact run_sound part88201 (by omega) (by omega)
              · by_cases h180 : n < 89201
                · exact run_sound part88701 (by omega) (by omega)
                · exact run_sound part89201 (by omega) (by omega)
            · by_cases h181 : n < 90701
              · by_cases h182 : n < 90201
                · exact run_sound part89701 (by omega) (by omega)
                · exact run_sound part90201 (by omega) (by omega)
              · exact run_sound part90701 (by omega) (by omega)
          · by_cases h183 : n < 92701
            · by_cases h184 : n < 92201
              · by_cases h185 : n < 91701
                · exact run_sound part91201 (by omega) (by omega)
                · exact run_sound part91701 (by omega) (by omega)
              · exact run_sound part92201 (by omega) (by omega)
            · by_cases h186 : n < 93701
              · by_cases h187 : n < 93201
                · exact run_sound part92701 (by omega) (by omega)
                · exact run_sound part93201 (by omega) (by omega)
              · exact run_sound part93701 (by omega) (by omega)
        · by_cases h188 : n < 97201
          · by_cases h189 : n < 95701
            · by_cases h190 : n < 95201
              · by_cases h191 : n < 94701
                · exact run_sound part94201 (by omega) (by omega)
                · exact run_sound part94701 (by omega) (by omega)
              · exact run_sound part95201 (by omega) (by omega)
            · by_cases h192 : n < 96701
              · by_cases h193 : n < 96201
                · exact run_sound part95701 (by omega) (by omega)
                · exact run_sound part96201 (by omega) (by omega)
              · exact run_sound part96701 (by omega) (by omega)
          · by_cases h194 : n < 98701
            · by_cases h195 : n < 98201
              · by_cases h196 : n < 97701
                · exact run_sound part97201 (by omega) (by omega)
                · exact run_sound part97701 (by omega) (by omega)
              · exact run_sound part98201 (by omega) (by omega)
            · by_cases h197 : n < 99701
              · by_cases h198 : n < 99201
                · exact run_sound part98701 (by omega) (by omega)
                · exact run_sound part99201 (by omega) (by omega)
              · exact run_sound part99701 (by omega) (by omega)

private theorem all_reach (n : ℕ) (hl : 200 < n) (hu : n ≤ 100000) : reaches n := by
  suffices ∀ d k : ℕ, 100000-k = d → 200 < k → k ≤ 100000 → reaches k from
    this (100000-n) n rfl hl hu
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro k eq lk uk
    apply cell_sound k (checked k lk uk)
    intro y hy uy
    exact ih (100000-y) (by omega) y rfl (by omega) uy

theorem result : OMA.R_oeis_a291293_R1.H1 := by
  intro n hl hu
  exact all_reach n hl hu

end OMA.P_oeis_a291293_R1_H1

theorem OMA.solution : OMA.R_oeis_a291293_R1.H1 :=
  OMA.P_oeis_a291293_R1_H1.result
