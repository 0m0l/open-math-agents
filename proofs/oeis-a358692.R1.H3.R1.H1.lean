import OMAReductions.R_oeis_a358692_R1_H3_R1

-- Step oeis-a358692.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a358692.R1.H3.R1
-- Credit: @mkahugu
-- H1 := ∀ j : ℕ, j < 8192-97 → g 97 (j+1) ≤ 2
-- Method: a bitwise Eratosthenes sieve over [0, 180504) built from repeated-doubling
-- masks for the 82 primes < 425 (using trial-division completeness adapted from
-- @mkahugu's earlier proofs) yields `primeMask` with `primeMask.testBit n ↔ n.Prime`.
-- Scanning odd positions in 16 independent `decide +kernel` chunks via a binary-split
-- tree pins the 16,384 primes up to 180,503 via `Nat.nth_count` and packs the 8,191
-- first-row differences `g 1 (j + 1) = s (j + 2) - s (j + 1) < 128` into 8-bit lanes.
-- Then 96 parallel SWAR absolute-difference steps compute row 97 in a single packed
-- natural, and one bitwise AND check verifies every lane `j < 8095` satisfies `≤ 2`.

namespace OMA.OeisA358692R1H3R1H1

-- ============ PART 1: BITWISE PRIME SIEVE ============

def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => n < d * d || (n % d != 0 && td n fuel (d + 1))

def isPr (n : ℕ) : Bool := 2 ≤ n && td n n 2

theorem td_complete {n : ℕ} (hp : n.Prime) : ∀ fuel d, 2 ≤ d → td n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [td, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    by_cases hlt : n < d * d
    · exact Or.inl hlt
    · refine Or.inr ⟨fun h0 => ?_, ih (d + 1) (by omega)⟩
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h
      · omega
      · subst h; nlinarith

theorem isPr_of_prime {n : ℕ} (hp : n.Prime) : isPr n = true := by
  simp [isPr, hp.two_le, td_complete hp n 2 le_rfl]

def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
   257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
   353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421]

theorem smallPrimes_ge_two : ∀ p ∈ smallPrimes, 2 ≤ p := by decide +kernel

theorem smallPrimes_complete_bool : ∀ q < 425, isPr q = true → q ∈ smallPrimes := by
  decide +kernel

theorem smallPrimes_complete {q : ℕ} (hq : q < 425) (hp : q.Prime) : q ∈ smallPrimes :=
  smallPrimes_complete_bool q hq (isPr_of_prime hp)

def repBound (N p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let x := repBound N p k
    let s := p * 2 ^ k
    if s < N then (x + (x <<< s)) % (2 ^ N) else x

def multMask (N p : ℕ) : ℕ := ((repBound N p 18) <<< (p * p)) % (2 ^ N)

def sieveComp (N : ℕ) : List ℕ → ℕ
  | [] => 3
  | p :: ps => multMask N p ||| sieveComp N ps

def primeMask : ℕ := (2 ^ 180504 - 1) ^^^ (sieveComp 180504 smallPrimes)

theorem testBit_add_shiftLeft {x y s : ℕ} (hx : x < 2 ^ s) (n : ℕ) :
    (x + (y <<< s)).testBit n = if n < s then x.testBit n else y.testBit (n - s) := by
  rw [Nat.shiftLeft_eq]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hns : n < s
  · rw [if_pos hns]
    have hpow : 2 ^ s = 2 ^ n * 2 ^ (s - n) := by rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hns)]
    have hmul : y * 2 ^ s = (y * 2 ^ (s - n)) * 2 ^ n := by rw [hpow]; ring
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos n)]
    have heven : 2 ∣ 2 ^ (s - n) := by
      have h1 : 1 ≤ s - n := by omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' h1
      rw [hr, Nat.pow_succ]; exact dvd_mul_left 2 _
    obtain ⟨t, ht⟩ := dvd_mul_of_dvd_right heven y
    rw [ht]
    simp [Nat.add_mul_mod_self_left]
  · rw [if_neg hns]
    have hle : s ≤ n := by omega
    have hpow : 2 ^ n = 2 ^ s * 2 ^ (n - s) := by rw [← Nat.pow_add, Nat.add_sub_of_le hle]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s),
      Nat.div_eq_of_lt hx, Nat.zero_add]

theorem repBound_spec {N p : ℕ} (hp : 1 ≤ p) : ∀ k,
    repBound N p k < 2 ^ (p * 2 ^ k) ∧
    ∀ n < N, (repBound N p k).testBit n = decide (n < p * 2 ^ k ∧ p ∣ n)
  | 0 => by
    constructor
    · simp only [repBound, Nat.pow_zero, Nat.mul_one]
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    · intro n _
      simp only [repBound, Nat.pow_zero, Nat.mul_one]
      cases n with
      | zero =>
        have h0 : 0 < p := by omega
        simp [h0]
      | succ m =>
        have h1 : ¬ (m + 1 < p ∧ p ∣ m + 1) := by
          rintro ⟨hlt, hd⟩
          have := Nat.le_of_dvd (Nat.succ_pos m) hd
          omega
        have htb : (1 : ℕ).testBit (m + 1) = false := by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have h2 : 2 ≤ 2 ^ (m + 1) := by
            calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.div_eq_of_lt (by omega)]
          rfl
        simp [h1, htb]
  | k + 1 => by
    obtain ⟨hx, ht⟩ := repBound_spec hp k
    set x := repBound N p k
    set s := p * 2 ^ k
    have h2s : p * 2 ^ (k + 1) = 2 * s := by rw [Nat.pow_succ]; ring
    simp only [repBound]
    by_cases hs : s < N
    · rw [if_pos hs]
      constructor
      · rw [h2s]
        have hle : x + (x <<< s) < 2 ^ (2 * s) := by
          rw [Nat.shiftLeft_eq, Nat.two_mul, Nat.pow_add]
          have hx1 : x + 1 ≤ 2 ^ s := hx
          nlinarith [Nat.two_pow_pos s]
        exact lt_of_le_of_lt (Nat.mod_le _ _) hle
      · intro n hn
        rw [Nat.testBit_mod_two_pow, decide_eq_true hn, Bool.true_and, testBit_add_shiftLeft hx, h2s]
        by_cases hns : n < s
        · rw [if_pos hns, ht n hn]
          have h2 : n < 2 * s := by omega
          simp [hns, h2]
        · rw [if_neg hns, ht (n - s) (by omega)]
          have hps : p ∣ s := dvd_mul_right p (2 ^ k)
          have hsn : s ≤ n := by omega
          have hdvd : p ∣ n - s ↔ p ∣ n := Nat.dvd_sub_iff_left hsn hps
          have hlt : n - s < s ↔ n < 2 * s := by omega
          simp [hdvd, hlt]
    · rw [if_neg hs]
      constructor
      · rw [h2s]
        exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
      · intro n hn
        rw [ht n hn, h2s]
        have h1 : n < s := by omega
        have h2 : n < 2 * s := by omega
        simp [h1, h2]

theorem multMask_testBit {N p n : ℕ} (hp : 1 ≤ p) (hN : N ≤ 2 ^ 18) (hn : n < N) :
    (multMask N p).testBit n = decide (p * p ≤ n ∧ p ∣ n) := by
  rw [multMask, Nat.testBit_mod_two_pow, decide_eq_true hn, Bool.true_and, Nat.testBit_shiftLeft]
  by_cases hle : p * p ≤ n
  · rw [decide_eq_true hle, Bool.true_and, (repBound_spec hp 18).2 (n - p * p) (by omega)]
    have hlt : n - p * p < p * 2 ^ 18 := by
      have : 1 * 2 ^ 18 ≤ p * 2 ^ 18 := Nat.mul_le_mul_right _ hp
      omega
    have hdvd : p ∣ n - p * p ↔ p ∣ n := Nat.dvd_sub_iff_left hle (dvd_mul_left p p)
    simp only [hle, true_and, hlt, hdvd]
  · simp [hle]

theorem sieveComp_testBit {N : ℕ} (hN : N ≤ 2 ^ 18) : ∀ (ps : List ℕ), (∀ p ∈ ps, 1 ≤ p) →
    ∀ n < N, (sieveComp N ps).testBit n = true ↔ n < 2 ∨ ∃ p ∈ ps, p * p ≤ n ∧ p ∣ n
  | [], _, n, _ => by
    simp only [sieveComp, List.not_mem_nil, false_and, exists_false, or_false]
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have : (3 : ℕ).testBit (m + 2) = false := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h4 : 4 ≤ 2 ^ (m + 2) := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.div_eq_of_lt (by omega)]
        rfl
      simp [this]
  | p :: ps, hps, n, hn => by
    simp only [sieveComp, Nat.testBit_or, Bool.or_eq_true]
    rw [multMask_testBit (hps p (List.mem_cons_self ..)) hN hn, decide_eq_true_eq,
      sieveComp_testBit hN ps (fun q hq => hps q (List.mem_cons_of_mem p hq)) n hn]
    constructor
    · rintro (h | h | ⟨q, hq, hqq⟩)
      · exact Or.inr ⟨p, List.mem_cons_self .., h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hqq⟩
    · rintro (h | ⟨q, hq, hqq⟩)
      · exact Or.inr (Or.inl h)
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl hqq
        · exact Or.inr (Or.inr ⟨q, hq, hqq⟩)

theorem primeMask_testBit {n : ℕ} (hn : n < 180504) :
    primeMask.testBit n = true ↔ n.Prime := by
  have hs := sieveComp_testBit (by norm_num : 180504 ≤ 2 ^ 18) smallPrimes
    (fun p hp => le_trans (by decide) (smallPrimes_ge_two p hp)) n hn
  have hcomp : (sieveComp 180504 smallPrimes).testBit n = true ↔ ¬ n.Prime := by
    rw [hs]
    constructor
    · rintro (h2 | ⟨p, hp, hpp, hd⟩)
      · intro hpr; have := hpr.two_le; omega
      · intro hpr
        have hp2 := smallPrimes_ge_two p hp
        rcases hpr.eq_one_or_self_of_dvd p hd with h1 | hself
        · omega
        · nlinarith
    · intro hnp
      by_cases h2 : n < 2
      · exact Or.inl h2
      · have hsq : n.minFac * n.minFac ≤ n := by
          simpa only [sq] using Nat.minFac_sq_le_self (by omega) hnp
        refine Or.inr ⟨n.minFac, ?_, hsq, Nat.minFac_dvd n⟩
        have hlt425 : n.minFac < 425 := by nlinarith
        exact smallPrimes_complete hlt425 (Nat.minFac_prime (by omega))
  rw [primeMask, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_true hn, Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  rw [hcomp, not_not]

-- ============ PART 2: 8-BIT LANE PRIMITIVES & SWAR ============

def lane (x i : ℕ) : ℕ := (x >>> (8 * i)) % 256

theorem lane_lt (x i : ℕ) : lane x i < 256 := Nat.mod_lt _ (by decide)

theorem lane_zero (x : ℕ) : lane x 0 = x % 256 := by simp [lane]

theorem lane_succ (x i : ℕ) : lane x (i + 1) = lane (x / 256) i := by
  simp only [lane, Nat.shiftRight_eq_div_pow]
  rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add, Nat.div_div_eq_div_mul,
    show (2 : ℕ) ^ 8 = 256 by decide]

theorem lane_testBit (x i k : ℕ) :
    (lane x i).testBit k = if k < 8 then x.testBit (8 * i + k) else false := by
  rw [lane, show (256 : ℕ) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hk : k < 8 <;> simp [hk]

theorem lane_land (x y i : ℕ) : lane (x &&& y) i = lane x i &&& lane y i := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, lane_testBit]
  by_cases hk : k < 8 <;> simp [hk]

theorem lane_shiftRight8 (x i : ℕ) : lane (x >>> 8) i = lane x (i + 1) := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [lane_testBit, Nat.testBit_shiftRight]
  by_cases hk : k < 8 <;> simp [hk, show 8 + (8 * i + k) = 8 * (i + 1) + k by omega]

theorem lane_and_mask (x n i : ℕ) :
    lane (x &&& (2 ^ (8 * n) - 1)) i = if i < n then lane x i else 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [lane_testBit, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · rw [if_pos hi, lane_testBit]
    by_cases hk : k < 8
    · rw [if_pos hk, if_pos hk, decide_eq_true (by omega), Bool.and_true]
    · rw [if_neg hk, if_neg hk]
  · rw [if_neg hi, Nat.zero_testBit]
    by_cases hk : k < 8
    · rw [if_pos hk, decide_eq_false (by omega), Bool.and_false]
    · rw [if_neg hk]

theorem lane_add_shiftLeft {a b n : ℕ} (ha : a < 2 ^ (8 * n)) (i : ℕ) :
    lane (a + (b <<< (8 * n))) i = if i < n then lane a i else lane b (i - n) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [lane_testBit, testBit_add_shiftLeft ha]
  by_cases hi : i < n
  · rw [if_pos hi, lane_testBit]
    by_cases hk : k < 8
    · rw [if_pos hk, if_pos hk, if_pos (by omega)]
    · rw [if_neg hk, if_neg hk]
  · rw [if_neg hi, lane_testBit]
    by_cases hk : k < 8
    · rw [if_pos hk, if_pos hk, if_neg (by omega), show 8 * i + k - 8 * n = 8 * (i - n) + k by omega]
    · rw [if_neg hk, if_neg hk]

theorem lane_eq_zero_of_lt {x n i : ℕ} (hx : x < 2 ^ (8 * n)) (hi : n ≤ i) :
    lane x i = 0 := by
  simp only [lane, Nat.shiftRight_eq_div_pow]
  have hle : 2 ^ (8 * n) ≤ 2 ^ (8 * i) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

theorem lane_shiftRight7_of_high {x : ℕ} (hx : ∀ j, lane x j = 0 ∨ lane x j = 128) (i : ℕ) :
    lane (x >>> 7) i = lane x i >>> 7 := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [lane_testBit, Nat.testBit_shiftRight]
  by_cases hk : k < 8
  · simp only [hk, ↓reduceIte]
    cases k with
    | zero =>
      simp [show 7 + 8 * i = 8 * i + 7 by omega]
    | succ m =>
      have hm7 : m < 7 := by omega
      have h8 : ¬ (7 + (m + 1) < 8) := by omega
      simp only [h8, ↓reduceIte]
      have hidx : 7 + (8 * i + (m + 1)) = 8 * (i + 1) + m := by omega
      rw [hidx]
      have hbit := lane_testBit x (i + 1) m
      rw [if_pos (by omega)] at hbit
      rw [← hbit]
      rcases hx (i + 1) with h0 | h128
      · simp [h0]
      · rw [h128]
        have : ∀ r < 7, (128 : ℕ).testBit r = false := by decide
        exact this m hm7
  · simp only [hk, ↓reduceIte]
    have h8 : ¬ (7 + k < 8) := by omega
    simp [h8]

theorem lane_add_of_lt : ∀ (i a b : ℕ), (∀ j, lane a j + lane b j < 256) →
    lane (a + b) i = lane a i + lane b i
  | 0, a, b, h => by
    have h0 := h 0
    simp only [lane_zero] at h0 ⊢
    omega
  | i + 1, a, b, h => by
    have h0 := h 0
    simp only [lane_zero] at h0
    have hdiv : (a + b) / 256 = a / 256 + b / 256 := by omega
    rw [lane_succ, lane_succ, lane_succ, hdiv]
    exact lane_add_of_lt i (a / 256) (b / 256) (fun j => by simpa only [lane_succ] using h (j + 1))

theorem lane_sub_of_le (b : ℕ) : ∀ (a : ℕ), (∀ j, lane b j ≤ lane a j) →
    b ≤ a ∧ ∀ i, lane (a - b) i = lane a i - lane b i := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a h
    by_cases hb : b = 0
    · subst hb
      exact ⟨Nat.zero_le _, fun i => by simp [lane]⟩
    · have hbdiv : b / 256 < b := Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide)
      obtain ⟨hle_div, hsub_div⟩ := ih (b / 256) hbdiv (a / 256)
        (fun j => by simpa only [lane_succ] using h (j + 1))
      have h0 : b % 256 ≤ a % 256 := by simpa only [lane_zero] using h 0
      have hle : b ≤ a := by omega
      have hsub_eq : a - b = 256 * (a / 256 - b / 256) + (a % 256 - b % 256) := by omega
      refine ⟨hle, fun i => ?_⟩
      cases i with
      | zero =>
        simp only [lane_zero]
        omega
      | succ j =>
        rw [lane_succ, lane_succ, lane_succ,
          show (a - b) / 256 = a / 256 - b / 256 by omega]
        exact hsub_div j

def laneOnes (n : ℕ) : ℕ := (2 ^ (8 * n) - 1) / 255

theorem laneOnes_mul (n : ℕ) : 255 * laneOnes n = 2 ^ (8 * n) - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ (8 * n) := Nat.two_pow_pos (8 * n)
    have hpow : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
      rw [show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add, show (2 : ℕ) ^ 8 = 256 by decide]
      ring
    have heq : 2 ^ (8 * (n + 1)) - 1 = 255 * (256 * laneOnes n + 1) := by omega
    rw [laneOnes, heq, Nat.mul_div_right _ (by decide)]

theorem laneOnes_succ (n : ℕ) : laneOnes (n + 1) = 256 * laneOnes n + 1 := by
  have h1 := laneOnes_mul (n + 1)
  have h0 := laneOnes_mul n
  have hpow : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
    rw [show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add, show (2 : ℕ) ^ 8 = 256 by decide]
    ring
  have hpos : 1 ≤ 2 ^ (8 * n) := Nat.two_pow_pos (8 * n)
  omega

theorem lane_mul_laneOnes {c : ℕ} (hc : c < 256) : ∀ (n i : ℕ),
    lane (c * laneOnes n) i = if i < n then c else 0
  | 0, i => by simp [laneOnes, lane]
  | n + 1, i => by
    rw [laneOnes_succ, Nat.mul_add, Nat.mul_one, show c * (256 * laneOnes n) = 256 * (c * laneOnes n) by ring]
    cases i with
    | zero =>
      simp only [lane_zero, Nat.zero_lt_succ, ↓reduceIte]
      omega
    | succ j =>
      rw [lane_succ, show (256 * (c * laneOnes n) + c) / 256 = c * laneOnes n by omega,
        lane_mul_laneOnes hc n j]
      by_cases hj : j < n <;> simp [hj]

def swarStep (len : ℕ) (x : ℕ) : ℕ :=
  let n := len - 1
  let maskN := (2 ^ (8 * n)) - 1
  let a := x &&& maskN
  let b := x >>> 8
  let h := 128 * laneOnes n
  let d := (h + b) - a
  let sp := d &&& h
  let sn := h - sp
  let mp := sp - (sp >>> 7)
  let mn := sn - (sn >>> 7)
  (d &&& mp) + (sn - (d &&& mn))

def swarIter : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, len, x => swarIter k (len - 1) (swarStep len x)

theorem byte_and_128 : ∀ x < 256, (x &&& 128) = if 128 ≤ x then 128 else 0 := by decide +kernel
theorem byte_and_127 : ∀ x < 256, (x &&& 127) = x % 128 := by decide +kernel
theorem byte_and_253_le_two : ∀ x < 256, x &&& 253 = 0 → x ≤ 2 := by decide +kernel

theorem swar_lane_arith {a b : ℕ} (ha : a < 128) (hb : b < 128) :
    let d := 128 + b - a
    let sp := d &&& 128
    let sn := 128 - sp
    let mp := sp - (sp >>> 7)
    let mn := sn - (sn >>> 7)
    (d &&& mp) + (sn - (d &&& mn)) = Int.natAbs ((b : ℤ) - (a : ℤ)) ∧
    Int.natAbs ((b : ℤ) - (a : ℤ)) < 128 := by
  have hd_lt : 128 + b - a < 256 := by omega
  dsimp only
  rw [byte_and_128 _ hd_lt]
  by_cases hle : a ≤ b
  · have hge : 128 ≤ 128 + b - a := by omega
    rw [if_pos hge]
    have hshift : (128 : ℕ) >>> 7 = 1 := by decide
    simp only [hshift, Nat.sub_self, Nat.zero_shiftRight, Nat.and_zero]
    rw [show 128 - 1 = 127 by decide, byte_and_127 _ hd_lt]
    omega
  · have hlt : ¬ (128 ≤ 128 + b - a) := by omega
    rw [if_neg hlt]
    have hshift : (128 : ℕ) >>> 7 = 1 := by decide
    simp only [hshift, Nat.zero_shiftRight, Nat.sub_zero, Nat.and_zero, Nat.zero_add]
    rw [show 128 - 1 = 127 by decide, byte_and_127 _ hd_lt]
    omega

theorem swarStep_spec {len x : ℕ} (hx_lt : ∀ j < len, lane x j < 128)
    (hx_hi : ∀ j, len ≤ j → lane x j = 0) :
    (∀ j < len - 1, lane (swarStep len x) j = Int.natAbs ((lane x (j + 1) : ℤ) - (lane x j : ℤ)) ∧
      lane (swarStep len x) j < 128) ∧
    (∀ j, len - 1 ≤ j → lane (swarStep len x) j = 0) := by
  set n := len - 1
  set maskN := 2 ^ (8 * n) - 1
  set a := x &&& maskN
  set b := x >>> 8
  set h := 128 * laneOnes n
  set d := (h + b) - a
  set sp := d &&& h
  set sn := h - sp
  set mp := sp - (sp >>> 7)
  set mn := sn - (sn >>> 7)
  have hla : ∀ j, lane a j = if j < n then lane x j else 0 := fun j => lane_and_mask x n j
  have hlb : ∀ j, lane b j = lane x (j + 1) := fun j => lane_shiftRight8 x j
  have hlb_hi : ∀ j, n ≤ j → lane b j = 0 := fun j hj => by rw [hlb]; exact hx_hi (j + 1) (by omega)
  have hlb_lt : ∀ j, lane b j < 128 := fun j => by
    by_cases hj : j < n
    · rw [hlb]; exact hx_lt (j + 1) (by omega)
    · rw [hlb_hi j (by omega)]; decide
  have hlh : ∀ j, lane h j = if j < n then 128 else 0 := fun j => lane_mul_laneOnes (by decide) n j
  have hlhb : ∀ j, lane (h + b) j = lane h j + lane b j := fun j =>
    lane_add_of_lt j h b (fun k => by have := hlh k; have := hlb_lt k; split_ifs at * <;> omega)
  have hld : ∀ j, lane d j = lane h j + lane b j - lane a j := by
    have hsub := (lane_sub_of_le a (h + b) (fun k => by
      rw [hlhb k, hlh k, hla k]; split_ifs with hk
      · have := hx_lt k (by omega); omega
      · omega)).2
    intro j; rw [hsub j, hlhb j]
  have hlsp : ∀ j, lane sp j = lane d j &&& lane h j := fun j => lane_land d h j
  have hlsp_vals : ∀ j, lane sp j = 0 ∨ lane sp j = 128 := by
    intro j; rw [hlsp j, hlh j]
    split_ifs
    · rw [byte_and_128 _ (lane_lt d j)]; split_ifs <;> simp
    · simp
  have hlsn : ∀ j, lane sn j = lane h j - lane sp j :=
    (lane_sub_of_le sp h (fun k => by
      rw [hlsp k, hlh k]; split_ifs
      · rw [byte_and_128 _ (lane_lt d k)]; split_ifs <;> omega
      · simp)).2
  have hlsn_vals : ∀ j, lane sn j = 0 ∨ lane sn j = 128 := by
    intro j; rw [hlsn j, hlh j]
    rcases hlsp_vals j with h0 | h128 <;> split_ifs <;> omega
  have hlmp : ∀ j, lane mp j = lane sp j - (lane sp j >>> 7) := by
    have hsub := (lane_sub_of_le (sp >>> 7) sp (fun k => by
      rw [lane_shiftRight7_of_high hlsp_vals k]
      rcases hlsp_vals k with h0 | h128
      · rw [h0]; decide
      · rw [h128]; decide)).2
    intro j; rw [hsub j, lane_shiftRight7_of_high hlsp_vals j]
  have hlmn : ∀ j, lane mn j = lane sn j - (lane sn j >>> 7) := by
    have hsub := (lane_sub_of_le (sn >>> 7) sn (fun k => by
      rw [lane_shiftRight7_of_high hlsn_vals k]
      rcases hlsn_vals k with h0 | h128
      · rw [h0]; decide
      · rw [h128]; decide)).2
    intro j; rw [hsub j, lane_shiftRight7_of_high hlsn_vals j]
  have hldmp : ∀ j, lane (d &&& mp) j = lane d j &&& lane mp j := fun j => lane_land d mp j
  have hldmn : ∀ j, lane (d &&& mn) j = lane d j &&& lane mn j := fun j => lane_land d mn j
  have hlneg : ∀ j, lane (sn - (d &&& mn)) j = lane sn j - (lane d j &&& lane mn j) := by
    have hsub := (lane_sub_of_le (d &&& mn) sn (fun k => by
      rw [hldmn k, hlmn k]
      rcases hlsn_vals k with h0 | h128
      · rw [h0]; simp
      · rw [h128, show (128 : ℕ) - (128 >>> 7) = 127 by decide, byte_and_127 _ (lane_lt d k)]
        omega)).2
    intro j; rw [hsub j, hldmn j]
  have hlres : ∀ j, lane (swarStep len x) j =
      (lane d j &&& lane mp j) + (lane sn j - (lane d j &&& lane mn j)) := by
    have hadd := fun j => lane_add_of_lt j (d &&& mp) (sn - (d &&& mn)) (fun k => by
      rw [hldmp k, hlneg k, hlmp k, hlmn k, hlsn k, hlh k]
      by_cases hk : k < n
      · rw [if_pos hk]
        rcases hlsp_vals k with h0 | h128
        · rw [h0]; simp; omega
        · rw [h128, show (128 : ℕ) - (128 >>> 7) = 127 by decide, byte_and_127 _ (lane_lt d k)]
          simp; omega
      · rw [if_neg hk]
        have hsp0 : lane sp k = 0 := by rw [hlsp k, hlh k, if_neg hk]; simp
        simp [hsp0])
    intro j
    show lane ((d &&& mp) + (sn - (d &&& mn))) j = _
    rw [hadd j, hldmp j, hlneg j]
  constructor
  · intro j hj
    rw [hlres j, hlmp j, hlmn j, hlsn j, hlsp j, hld j, hlh j, if_pos hj, hla j, if_pos hj, hlb j]
    obtain ⟨heq, hlt⟩ := swar_lane_arith (hx_lt j (by omega)) (hx_lt (j + 1) (by omega))
    exact ⟨heq, heq ▸ hlt⟩
  · intro j hj
    have hnot : ¬ j < n := by omega
    rw [hlres j, hlmp j, hlmn j, hlsn j, hlsp j, hld j, hlh j, if_neg hnot]
    simp

theorem badMask_sound {x n : ℕ} (h : x &&& (253 * laneOnes n) = 0) :
    ∀ j < n, lane x j ≤ 2 := by
  intro j hj
  have h0 : lane (x &&& (253 * laneOnes n)) j = 0 := by rw [h]; simp [lane]
  rw [lane_land, lane_mul_laneOnes (by decide), if_pos hj] at h0
  exact byte_and_253_le_two (lane x j) (lane_lt x j) h0

-- ============ PART 3: ODD-PRIME SCANNER SOUNDNESS ============

def scanOddLeaf (base : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ)
  | 0, _, cnt, prev, acc, nd => (cnt, prev, acc, nd)
  | m + 1, mask, cnt, prev, acc, nd =>
    if mask == 0 then (cnt, prev, acc, nd)
    else
      let bit := mask &&& 1
      let mask2 := mask >>> 2
      if bit == 1 then
        if cnt &&& 1 == 1 then
          if cnt == 1 then
            scanOddLeaf (base + 2) m mask2 (cnt + 1) base acc nd
          else
            let diff := base - prev
            if diff < 128 then
              scanOddLeaf (base + 2) m mask2 (cnt + 1) base (acc + (diff <<< (8 * nd))) (nd + 1)
            else
              (0, 0, 0, 0)
        else
          scanOddLeaf (base + 2) m mask2 (cnt + 1) prev acc nd
      else
        scanOddLeaf (base + 2) m mask2 cnt prev acc nd

def scanOddTree : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ)
  | 0, base, m, mask, cnt, prev => scanOddLeaf base m mask cnt prev 0 0
  | d + 1, base, m, mask, cnt, prev =>
    if mask == 0 then (cnt, prev, 0, 0)
    else
      let half := m / 2
      let lo := mask % (2 ^ (2 * half))
      let hi := mask >>> (2 * half)
      let (c1, p1, a1, n1) := scanOddTree d base half lo cnt prev
      if c1 == 0 then (0, 0, 0, 0)
      else
        let (c2, p2, a2, n2) := scanOddTree d (base + 2 * half) (m - half) hi c1 p1
        (c2, p2, a1 + (a2 <<< (8 * n1)), n1 + n2)

theorem not_prime_of_even_ge_four {n : ℕ} (h4 : 4 ≤ n) (he : n % 2 = 0) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega

theorem count_add_two_odd {base : ℕ} (h3 : 3 ≤ base) (hodd : base % 2 = 1) :
    Nat.count Nat.Prime (base + 2) = Nat.count Nat.Prime base + if base.Prime then 1 else 0 := by
  rw [show base + 2 = (base + 1) + 1 by omega, Nat.count_succ, Nat.count_succ]
  have hnp : ¬ (base + 1).Prime := not_prime_of_even_ge_four (by omega) (by omega)
  simp [hnp]

theorem count_add_two_mul_of_no_primes {base : ℕ} (h3 : 3 ≤ base) (hodd : base % 2 = 1) :
    ∀ m, (∀ k < m, ¬ (base + 2 * k).Prime) →
      Nat.count Nat.Prime (base + 2 * m) = Nat.count Nat.Prime base
  | 0, _ => by simp
  | m + 1, h => by
    rw [show base + 2 * (m + 1) = (base + 2 * m) + 2 by omega,
      count_add_two_odd (by omega) (by omega)]
    have hnp : ¬ (base + 2 * m).Prime := h m (Nat.lt_succ_self m)
    rw [if_neg hnp, Nat.add_zero]
    exact count_add_two_mul_of_no_primes h3 hodd m (fun k hk => h k (by omega))

theorem count_three : Nat.count Nat.Prime 3 = 1 := by
  rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_zero]
  simp [Nat.prime_two, Nat.not_prime_zero, Nat.not_prime_one]

theorem count_ge_one_of_ge_three {base : ℕ} (h3 : 3 ≤ base) : 1 ≤ Nat.count Nat.Prime base := by
  have h := Nat.count_monotone Nat.Prime h3
  rw [count_three] at h
  exact h

theorem and_one_eq_one_iff_testBit_zero (n : ℕ) : (n &&& 1) = 1 ↔ n.testBit 0 = true := by
  simp [Nat.and_one_is_mod, Nat.testBit_zero]

theorem add_shiftLeft_lt {a b s t : ℕ} (ha : a < 2 ^ s) (hb : b < 2 ^ t) :
    a + (b <<< s) < 2 ^ (s + t) := by
  rw [Nat.shiftLeft_eq, Nat.pow_add]
  have hb1 : b + 1 ≤ 2 ^ t := hb
  nlinarith [Nat.two_pow_pos s]

theorem scanOddLeaf_sound : ∀ (m base mask cnt prev acc nd off : ℕ),
    3 ≤ base → base % 2 = 1 →
    (∀ k < m, mask.testBit (2 * k) = true ↔ (base + 2 * k).Prime) →
    cnt = Nat.count Nat.Prime base →
    (2 ≤ cnt → prev = Nat.nth Nat.Prime (2 * (cnt / 2) - 1)) →
    acc < 2 ^ (8 * nd) →
    off + nd = cnt / 2 - 1 →
    (∀ j < nd, lane acc j < 128 ∧
      lane acc j = Nat.nth Nat.Prime (2 * (off + j) + 3) - Nat.nth Nat.Prime (2 * (off + j) + 1)) →
    let r := scanOddLeaf base m mask cnt prev acc nd
    r.1 ≠ 0 →
    r.1 = Nat.count Nat.Prime (base + 2 * m) ∧
    (2 ≤ r.1 → r.2.1 = Nat.nth Nat.Prime (2 * (r.1 / 2) - 1)) ∧
    r.2.2.1 < 2 ^ (8 * r.2.2.2) ∧
    off + r.2.2.2 = r.1 / 2 - 1 ∧
    (∀ j < r.2.2.2, lane r.2.2.1 j < 128 ∧
      lane r.2.2.1 j = Nat.nth Nat.Prime (2 * (off + j) + 3) - Nat.nth Nat.Prime (2 * (off + j) + 1))
  | 0, base, mask, cnt, prev, acc, nd, off, _, _, _, hcnt, hprev, hacc_lt, hoff, hacc, _ => by
    simp only [scanOddLeaf, Nat.mul_zero, Nat.add_zero]
    exact ⟨hcnt, hprev, hacc_lt, hoff, hacc⟩
  | m + 1, base, mask, cnt, prev, acc, nd, off, h3, hodd, hmask, hcnt, hprev, hacc_lt, hoff, hacc, hr0 => by
    simp only [scanOddLeaf] at hr0 ⊢
    by_cases hmz : mask = 0
    · simp only [hmz, beq_self_eq_true, ↓reduceIte] at hr0 ⊢
      have hnp : ∀ k < m + 1, ¬ (base + 2 * k).Prime := fun k hk => by
        rw [← hmask k hk, hmz]; simp
      rw [count_add_two_mul_of_no_primes h3 hodd (m + 1) hnp]
      exact ⟨hcnt, hprev, hacc_lt, hoff, hacc⟩
    · have hmz_b : (mask == 0) = false := beq_false_of_ne hmz
      simp only [hmz_b, Bool.false_eq_true, ↓reduceIte] at hr0 ⊢
      have hmask2 : ∀ k < m, (mask >>> 2).testBit (2 * k) = true ↔ (base + 2 + 2 * k).Prime := by
        intro k hk
        rw [Nat.testBit_shiftRight, show 2 + 2 * k = 2 * (k + 1) by omega,
          hmask (k + 1) (by omega), show base + 2 + 2 * k = base + 2 * (k + 1) by omega]
      have hbit0 : (mask &&& 1 = 1) ↔ base.Prime := by
        rw [and_one_eq_one_iff_testBit_zero]
        simpa using hmask 0 (Nat.zero_lt_succ m)
      have hcnt1 : 1 ≤ cnt := by rw [hcnt]; exact count_ge_one_of_ge_three h3
      have hbase_step : base + 2 * (m + 1) = (base + 2) + 2 * m := by omega
      by_cases hbit : mask &&& 1 = 1
      · have hbit_b : ((mask &&& 1) == 1) = true := beq_iff_eq.mpr hbit
        simp only [hbit_b, ↓reduceIte] at hr0 ⊢
        have hpr : base.Prime := hbit0.mp hbit
        have hcnt' : cnt + 1 = Nat.count Nat.Prime (base + 2) := by
          rw [count_add_two_odd h3 hodd, if_pos hpr, hcnt]
        have hnth : Nat.nth Nat.Prime cnt = base := by
          rw [hcnt, Nat.nth_count hpr]
        by_cases hcodd : cnt &&& 1 = 1
        · have hcodd_b : ((cnt &&& 1) == 1) = true := beq_iff_eq.mpr hcodd
          simp only [hcodd_b, ↓reduceIte] at hr0 ⊢
          have hcm : cnt % 2 = 1 := by rwa [Nat.and_one_is_mod] at hcodd
          by_cases hc1 : cnt = 1
          · have hc1_b : (cnt == 1) = true := beq_iff_eq.mpr hc1
            simp only [hc1_b, ↓reduceIte] at hr0 ⊢
            rw [hbase_step]
            apply scanOddLeaf_sound m (base + 2) (mask >>> 2) (cnt + 1) base acc nd off
              (by omega) (by omega) hmask2 hcnt'
            · intro _
              rw [hc1] at hnth ⊢
              exact hnth.symm
            · exact hacc_lt
            · omega
            · exact hacc
            · exact hr0
          · have hc1_b : (cnt == 1) = false := beq_false_of_ne hc1
            simp only [hc1_b, Bool.false_eq_true, ↓reduceIte] at hr0 ⊢
            by_cases hdiff : base - prev < 128
            · simp only [hdiff, ↓reduceIte] at hr0 ⊢
              rw [hbase_step]
              have hacc_lt' : acc + ((base - prev) <<< (8 * nd)) < 2 ^ (8 * (nd + 1)) := by
                rw [show 8 * (nd + 1) = 8 * nd + 8 by omega]
                exact add_shiftLeft_lt hacc_lt (by omega)
              apply scanOddLeaf_sound m (base + 2) (mask >>> 2) (cnt + 1) base
                (acc + ((base - prev) <<< (8 * nd))) (nd + 1) off
                (by omega) (by omega) hmask2 hcnt'
              · intro _
                have hidx : 2 * ((cnt + 1) / 2) - 1 = cnt := by omega
                rw [hidx, hnth]
              · exact hacc_lt'
              · omega
              · intro j hj
                rw [lane_add_shiftLeft hacc_lt j]
                by_cases hjn : j < nd
                · rw [if_pos hjn]; exact hacc j hjn
                · rw [if_neg hjn]
                  have hjnd : j = nd := by omega
                  rw [hjnd, Nat.sub_self, lane_zero, Nat.mod_eq_of_lt (by omega)]
                  refine ⟨hdiff, ?_⟩
                  have hp_eq : prev = Nat.nth Nat.Prime (2 * (off + nd) + 1) := by
                    have h2 : 2 ≤ cnt := by omega
                    rw [hprev h2]
                    congr 1; omega
                  have hb_eq : base = Nat.nth Nat.Prime (2 * (off + nd) + 3) := by
                    rw [← hnth]
                    congr 1; omega
                  rw [hp_eq, hb_eq]
              · exact hr0
            · simp only [hdiff, ↓reduceIte] at hr0
              exact (hr0 rfl).elim
        · have hcodd_b : ((cnt &&& 1) == 1) = false := beq_false_of_ne hcodd
          simp only [hcodd_b, Bool.false_eq_true, ↓reduceIte] at hr0 ⊢
          have hcm : cnt % 2 = 0 := by
            rw [Nat.and_one_is_mod] at hcodd; omega
          rw [hbase_step]
          apply scanOddLeaf_sound m (base + 2) (mask >>> 2) (cnt + 1) prev acc nd off
            (by omega) (by omega) hmask2 hcnt'
          · intro _
            have h2 : 2 ≤ cnt := by omega
            have hdiv : (cnt + 1) / 2 = cnt / 2 := by omega
            rw [hdiv]; exact hprev h2
          · exact hacc_lt
          · omega
          · exact hacc
          · exact hr0
      · have hbit_b : ((mask &&& 1) == 1) = false := beq_false_of_ne hbit
        simp only [hbit_b, Bool.false_eq_true, ↓reduceIte] at hr0 ⊢
        have hnp : ¬ base.Prime := fun hp => hbit (hbit0.mpr hp)
        have hcnt' : cnt = Nat.count Nat.Prime (base + 2) := by
          rw [count_add_two_odd h3 hodd, if_neg hnp, Nat.add_zero, hcnt]
        rw [hbase_step]
        exact scanOddLeaf_sound m (base + 2) (mask >>> 2) cnt prev acc nd off
          (by omega) (by omega) hmask2 hcnt' hprev hacc_lt hoff hacc hr0

theorem scanOddTree_sound : ∀ (d base m mask cnt prev : ℕ),
    3 ≤ base → base % 2 = 1 →
    (∀ k < m, mask.testBit (2 * k) = true ↔ (base + 2 * k).Prime) →
    cnt = Nat.count Nat.Prime base →
    (2 ≤ cnt → prev = Nat.nth Nat.Prime (2 * (cnt / 2) - 1)) →
    let r := scanOddTree d base m mask cnt prev
    r.1 ≠ 0 →
    r.1 = Nat.count Nat.Prime (base + 2 * m) ∧
    (2 ≤ r.1 → r.2.1 = Nat.nth Nat.Prime (2 * (r.1 / 2) - 1)) ∧
    r.2.2.1 < 2 ^ (8 * r.2.2.2) ∧
    (cnt / 2 - 1) + r.2.2.2 = r.1 / 2 - 1 ∧
    (∀ j < r.2.2.2, lane r.2.2.1 j < 128 ∧
      lane r.2.2.1 j = Nat.nth Nat.Prime (2 * ((cnt / 2 - 1) + j) + 3) -
        Nat.nth Nat.Prime (2 * ((cnt / 2 - 1) + j) + 1))
  | 0, base, m, mask, cnt, prev, h3, hodd, hmask, hcnt, hprev, hr0 => by
    exact scanOddLeaf_sound m base mask cnt prev 0 0 (cnt / 2 - 1)
      h3 hodd hmask hcnt hprev (by decide) (by omega) (fun j hj => by omega) hr0
  | d + 1, base, m, mask, cnt, prev, h3, hodd, hmask, hcnt, hprev, hr0 => by
    simp only [scanOddTree] at hr0 ⊢
    by_cases hmz : mask = 0
    · simp only [hmz, beq_self_eq_true, ↓reduceIte] at hr0 ⊢
      have hnp : ∀ k < m, ¬ (base + 2 * k).Prime := fun k hk => by
        rw [← hmask k hk, hmz]; simp
      rw [count_add_two_mul_of_no_primes h3 hodd m hnp]
      exact ⟨hcnt, hprev, by decide, by omega, fun j hj => by omega⟩
    · have hmz_b : (mask == 0) = false := beq_false_of_ne hmz
      simp only [hmz_b, Bool.false_eq_true, ↓reduceIte] at hr0 ⊢
      set half := m / 2
      set lo := mask % (2 ^ (2 * half))
      set hi := mask >>> (2 * half)
      have hlo : ∀ k < half, lo.testBit (2 * k) = true ↔ (base + 2 * k).Prime := by
        intro k hk
        rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]
        exact hmask k (by omega)
      have hhi : ∀ k < m - half, hi.testBit (2 * k) = true ↔ (base + 2 * half + 2 * k).Prime := by
        intro k hk
        rw [Nat.testBit_shiftRight, show 2 * half + 2 * k = 2 * (half + k) by omega,
          hmask (half + k) (by omega), show base + 2 * half + 2 * k = base + 2 * (half + k) by omega]
      generalize hr1 : scanOddTree d base half lo cnt prev = r1 at hr0 ⊢
      obtain ⟨c1, p1, a1, n1⟩ := r1
      by_cases hc1z : c1 = 0
      · have hc1z_b : (c1 == 0) = true := beq_iff_eq.mpr hc1z
        simp only [hc1z_b, ↓reduceIte] at hr0
        exact (hr0 rfl).elim
      · have hc1z_b : (c1 == 0) = false := beq_false_of_ne hc1z
        simp only [hc1z_b, Bool.false_eq_true, ↓reduceIte] at hr0 ⊢
        have hspec1 := scanOddTree_sound d base half lo cnt prev h3 hodd hlo hcnt hprev
        rw [hr1] at hspec1
        simp only at hspec1
        obtain ⟨hc1, hp1, ha1, hn1, hl1⟩ := hspec1 hc1z
        generalize hr2 : scanOddTree d (base + 2 * half) (m - half) hi c1 p1 = r2 at hr0 ⊢
        obtain ⟨c2, p2, a2, n2⟩ := r2
        have hspec2 := scanOddTree_sound d (base + 2 * half) (m - half) hi c1 p1
          (by omega) (by omega) hhi hc1 hp1
        rw [hr2] at hspec2
        simp only at hspec2 hr0 ⊢
        obtain ⟨hc2, hp2, ha2, hn2, hl2⟩ := hspec2 hr0
        have hhalf : half ≤ m := Nat.div_le_self m 2
        refine ⟨?_, hp2, ?_, ?_, ?_⟩
        · rw [hc2]; congr 1; omega
        · rw [show 8 * (n1 + n2) = 8 * n1 + 8 * n2 by omega]
          exact add_shiftLeft_lt ha1 ha2
        · omega
        · intro j hj
          rw [lane_add_shiftLeft ha1 j]
          by_cases hjn : j < n1
          · rw [if_pos hjn]; exact hl1 j hjn
          · rw [if_neg hjn]
            have h2 := hl2 (j - n1) (by omega)
            have hidx : (c1 / 2 - 1) + (j - n1) = (cnt / 2 - 1) + j := by omega
            simpa only [hidx] using h2

def Row1Seg (off len x : ℕ) : Prop :=
  x < 2 ^ (8 * len) ∧
  ∀ j < len, lane x j < 128 ∧
    lane x j = Nat.nth Nat.Prime (2 * (off + j) + 3) - Nat.nth Nat.Prime (2 * (off + j) + 1)

theorem chunk_spec {base m c0 p0 c1 p1 R nd : ℕ}
    (h3 : 3 ≤ base) (hodd : base % 2 = 1) (hb : base + 2 * m ≤ 180505)
    (hcomp : scanOddTree 7 base m ((primeMask >>> base) % (2 ^ (2 * m))) c0 p0 = (c1, p1, R, nd))
    (hc1_ne : c1 ≠ 0)
    (hc0 : c0 = Nat.count Nat.Prime base)
    (hp0 : 2 ≤ c0 → p0 = Nat.nth Nat.Prime (2 * (c0 / 2) - 1)) :
    c1 = Nat.count Nat.Prime (base + 2 * m) ∧
    (2 ≤ c1 → p1 = Nat.nth Nat.Prime (2 * (c1 / 2) - 1)) ∧
    (c0 / 2 - 1) + nd = c1 / 2 - 1 ∧
    Row1Seg (c0 / 2 - 1) nd R := by
  have hmask : ∀ k < m, ((primeMask >>> base) % (2 ^ (2 * m))).testBit (2 * k) = true ↔
      (base + 2 * k).Prime := by
    intro k hk
    rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and, Nat.testBit_shiftRight]
    exact primeMask_testBit (by omega)
  have hspec := scanOddTree_sound 7 base m ((primeMask >>> base) % (2 ^ (2 * m))) c0 p0
    h3 hodd hmask hc0 hp0
  rw [hcomp] at hspec
  simp only at hspec
  obtain ⟨hc1, hp1, hlt, hnd, hlanes⟩ := hspec hc1_ne
  exact ⟨hc1, hp1, hnd, hlt, hlanes⟩

theorem stitch_seg {off off2 n1 n2 n a1 a2 : ℕ}
    (hoff : off + n1 = off2) (hn : n1 + n2 = n)
    (h1 : Row1Seg off n1 a1) (h2 : Row1Seg off2 n2 a2) :
    Row1Seg off n (a1 + (a2 <<< (8 * n1))) := by
  subst hoff; subst hn
  refine ⟨?_, ?_⟩
  · rw [show 8 * (n1 + n2) = 8 * n1 + 8 * n2 by omega]
    exact add_shiftLeft_lt h1.1 h2.1
  · intro j hj
    rw [lane_add_shiftLeft h1.1 j]
    by_cases hjn : j < n1
    · rw [if_pos hjn]; exact h1.2 j hjn
    · rw [if_neg hjn]
      have h := h2.2 (j - n1) (by omega)
      have hidx : off + n1 + (j - n1) = off + j := by omega
      simpa only [hidx] using h

theorem row1_eq_g {x : ℕ} (hx : Row1Seg 0 8191 x) :
    (∀ j < 8191, (lane x j : ℤ) = OMA.S_oeis_a358692.g 1 (j + 1) ∧ lane x j < 128) ∧
    (∀ j, 8191 ≤ j → lane x j = 0) := by
  refine ⟨fun j hj => ?_, fun j hj => lane_eq_zero_of_lt hx.1 hj⟩
  obtain ⟨hlt, heq⟩ := hx.2 j hj
  simp only [Nat.zero_add] at heq
  refine ⟨?_, hlt⟩
  rw [heq]
  have hs1 : OMA.S_oeis_a358692.s (j + 1) = (Nat.nth Nat.Prime (2 * j + 1) : ℤ) := by
    simp only [OMA.S_oeis_a358692.s, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 2
  have hs2 : OMA.S_oeis_a358692.s (j + 2) = (Nat.nth Nat.Prime (2 * j + 3) : ℤ) := by
    simp only [OMA.S_oeis_a358692.s, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    congr 2
  have hmono : Nat.nth Nat.Prime (2 * j + 1) < Nat.nth Nat.Prime (2 * j + 3) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  change ((Nat.nth Nat.Prime (2 * j + 3) - Nat.nth Nat.Prime (2 * j + 1) : ℕ) : ℤ) =
    |OMA.S_oeis_a358692.s (j + 2) - OMA.S_oeis_a358692.s (j + 1)|
  rw [hs1, hs2, Nat.cast_sub (le_of_lt hmono), abs_of_nonneg (by omega)]

theorem swarIter_eq_g : ∀ (k r len x : ℕ),
    (∀ j < len, (lane x j : ℤ) = OMA.S_oeis_a358692.g (r + 1) (j + 1) ∧ lane x j < 128) →
    (∀ j, len ≤ j → lane x j = 0) →
    ∀ j < len - k, (lane (swarIter k len x) j : ℤ) = OMA.S_oeis_a358692.g (r + k + 1) (j + 1)
  | 0, r, len, x, hx, _, j, hj => by
    simpa [swarIter] using (hx j (by omega)).1
  | k + 1, r, len, x, hx, hhi, j, hj => by
    obtain ⟨hstep, hstep_hi⟩ := swarStep_spec (fun i hi => (hx i hi).2) hhi
    have hstep_g : ∀ i < len - 1,
        (lane (swarStep len x) i : ℤ) = OMA.S_oeis_a358692.g (r + 1 + 1) (i + 1) ∧
        lane (swarStep len x) i < 128 := by
      intro i hi
      obtain ⟨heq, hlt⟩ := hstep i hi
      refine ⟨?_, hlt⟩
      rw [heq]
      have h0 := (hx i (by omega)).1
      have h1 := (hx (i + 1) (by omega)).1
      change (Int.natAbs ((lane x (i + 1) : ℤ) - (lane x i : ℤ)) : ℤ) =
        |OMA.S_oeis_a358692.g (r + 1) (i + 2) - OMA.S_oeis_a358692.g (r + 1) (i + 1)|
      rw [h0, h1, Int.natCast_natAbs]
    have hres := swarIter_eq_g k (r + 1) (len - 1) (swarStep len x) hstep_g hstep_hi j (by omega)
    rw [swarIter, hres]
    congr 1; omega

-- ============ PART 4: CHUNKED KERNEL VERIFICATION ============

def R0 : ℕ :=
  0x80a08120c0c0a121412060616080c0a06181a0c280e060a08061c12080a140c120c1c0e0c0616080c100c08100e0c120c0c1218061206120c060c16120c0e0a0e12120a0e0c0616060c0810080c1014120c0c10060e0a0c0c0c0e0a0e0a0c1406120c0a080c0c0a0618060c080a0c0c081206060c0a080a080a06080a060604
  + (0x61c0c0e0a180c0e100806101418060c2416120c0e10080a0c1e0e061e0c120a0e1e121e0a1214120c0c1e0c12160e101a0a0e12120a0e180c0c10060e060a0e061810180e1c080c1c1e0e12120c120a06140a081c0e0a0e061806180a2a1206081216060e10180c0e060a0e181218120c060a1e141606180c0e0c16061a0a1e <<< 1024)
  + (0x80a120e100c24061a120a1806060830120a200a0e0616081c0612060e0c2412180c12121c061e120c14220c0e0a1a1c0c080a1406100e0616141228120e0a062016081e1210080a12180e160e1c06140c180a180e121c0e0c280e0c0c100c0c082214120a12120e16081c080a0e2a1008060a1a120c120c18120c1c0c120c14 <<< 2048)
  + (0xa260c1206121024082e0e100e12160614180c1c201012140c0a0c1a16120e0c100c080c0c120c0a1418162a1412160c2c0a0e1006141c1e0812221a100e100e0c0a0c200a180e0c1806180c0c121c18080c100e161e1a0a080c16261216181e120c08100e0c100e1008101a0a0c1a16120c140c10140a0e161a2a101a120c0a <<< 3072)
  + (0x1206181e1e1a0a0c120e120c0c181e100e0c0c1c0c081608181e281a0c1614100e120a12140a0e180a0e1e0c1c12080a1a280e1614120a18060c0810141c08120c1c06240e120a12140a12181220100e120a1e08160c241a0616080c10181a0c0a120e0a0c0e160e120c181e06101428120e0a201210241406120a1a060c1c14 <<< 4096)
  + (0x120a0c2a180c0c1e061a100c0c2c100e180c220e16080c102a12200a1214180a120c140a1e24120e16 <<< 5120)

set_option maxRecDepth 20000 in
theorem chunk_0_eq : scanOddTree 7 3 5641 ((primeMask >>> 3) % (2 ^ (2 * 5641))) 1 0 = (1364, 11279, R0, 681) := by
  decide +kernel

def R1 : ℕ :=
  0x60a0c240e1614181e18160e0c1e0a0e1e1e0a1212201216200a0e0c18120a24140a1a06160c0e1e060a0e281808161218121a101a120c1608160c180c0e100e0a0e1612140c16061e14220c0e0c0c1c0e240c1e0a081c18081e18100c12080a1410181e060e0c12062e0e12121824180a2418180c0810181418101e180c1214
  + (0xe0a12060632101422120c1208162a0e0c120c160606300c12060e16180e12181e180c12101a120a0e1c0c0c120c080a1a101814180c1014120a1424221a0a12200a1212140a18120c0e0c0a0e121e101406221e06080c121e1c0e100c0c12141c121416201c1818140a38061818160c20220c0e061606200c1e1216081c0c0e <<< 1024)
  + (0x222c0a2a120618200a0c0c1a160c1a1c06121410140a0c14161a0c0a1814120c0634080a0e1c080c121c180c2408220c181e0e0c22181208162016080c0a1818120c0618120e0a18241a1810081824100e280c0c081c0c121a0a180e0a240e123010121e081e0a120e10240e18240c1c06140a24120e10202212140c1c062c1c <<< 2048)
  + (0x1a1c06120c0e161422082406061c1410121a0612163014121206100e181e181c122a08160e1c240c180e180c0a0e0a241a1c0e240a1806140a0c1e1416081806120c18121c180e0c1c141e0a0e16120c1a3a140c120c22120c080c100c06061a0a0836121c0e1612081c14161428081614161e1428060e28380a141812121614 <<< 3072)
  + (0xc1e141c0c201216142a100c060e1e281e06140a0e12120a1808121014220e24160c1214121014100e181e160e220c0c0c0e06220612080a301a0a0e06241606241e <<< 4096)

set_option maxRecDepth 20000 in
theorem chunk_1_eq : scanOddTree 7 11285 5641 ((primeMask >>> 11285) % (2 ^ (2 * 5641))) 1364 11279 = (2521, 22543, R1, 578) := by
  decide +kernel

def R2 : ℕ :=
  0x1a0a141824062a0c0a18180c1e1a0a20101a1228120e12241e2a1210121a1e160816120e1e3022121a160c20100c060c0e101214100e10142808100e0a24060e18160e0a182010082206140a1a060c0c1c241a1e2e0e180c1806162a1806180e1c20121206100c080a121e1416141e0c2a0a180e1c0e0a1208161a06122e0618
  + (0xc100806240a121a1e22200c0c28081e12160c24202e0612121e143022061a0a081c14181c0818180c0c121612141828080c060c0c06220e2418102c10121e120e120c1e1216141e060c1618140c1222080c2e180c12121e0c08121816141c141c0c12181814101212120e0a121842080a0e1c1418120a1e062a0e0a12240e10 <<< 1024)
  + (0x1624181a160c240c121e0e101418120a0c081e1e121c241a28080a1a121e1e12182e081e16180e06241e1c1e0e120c0c18180c181024141608160c1410082e1220060c301c0c141e0c161814161218120e1c080c120a0e0a120816081812161e0e16081026280c0e063a12141e280c0c1212181a12160e0618182a180a0e0a0e <<< 2048)
  + (0x100e180c100e121608281e081e0c0a1e200a14281a0c160e0a1a061c0c181a120c1e0a080a1a06120628141816081812181c0c0e061c141212104212182018181c0e0622180e161a1c1a0618061e0c4c061e180c0e240c0a0c0e1e0a06180618200c101814240c1e0a26160c080c160e1e102c0a0e12160c2c22061814101814 <<< 3072)
  + (0x120e1806100c1a22260c0a060e0c0a0e1e0c1c0e12221212200a060e12162a240c12140c24161214 <<< 4096)

set_option maxRecDepth 20000 in
theorem chunk_2_eq : scanOddTree 7 22567 5641 ((primeMask >>> 22567) % (2 ^ (2 * 5641))) 2521 22543 = (3624, 33829, R2, 552) := by
  decide +kernel

def R3 : ℕ :=
  0x100c120e1e120a0c18321e0c1c0e160e16181a1e181c0c180c2c060c100e121c18141018081c06260c123a440a141e0a0612122a0c1212141c1a0a1a0c161e1a2a0a14120c100e101a2e14161a1e0c1806222c0612121c0e0c12240a0e280c180c0e100e1c1a220818121006180c082406280e100e4216082224180e1e160e1c
  + (0x34080612121c0618140a0e2a06162a121a0c121e0c16121e18141210060e16120e1c08220812520806361626060a1212141812160e1012242c16241206180c3612120e220e1240181e0e101a121006120c140a0e0a24181a1c0816120c20181e160c1220161e1e121410182010080a0e16141818120a0e121c0c120e18101e14 <<< 1024)
  + (0x1216060c1e0e0a180e240c1e0c1e2a12120a140a080a2c0a140c1c1a280e0c1e102a1e0c18060e0c12061c081824180a180c2618101e14101208120a1a180c2a0c3a0c1e0e181c0c140c102606281e0e3c1e10181814101806180c3008161a0c2224120e0c100c081e161416121e0c240c2612161e082a121816180618140a14 <<< 2048)
  + (0xc10200a1206261e0c06180a0e223c0818400e0a060e2a0616141e0a120e1c120e0a1a120a0c122a18420c060618241a1e0c16120c1206202a121e181806420c1c14221e121e1a1e24100e1818160e100e1828120c200a14181012080c0c1c0834120e3012120a060e0a1a0a1214160e18101a1e06180a08161a2a100c260612 <<< 3072)
  + (0x82a182e18140a1a12161418181614061e1e <<< 4096)

set_option maxRecDepth 20000 in
theorem chunk_3_eq : scanOddTree 7 33849 5641 ((primeMask >>> 33849) % (2 ^ (2 * 5641))) 3624 33829 = (4684, 45127, R3, 530) := by
  decide +kernel

def R4 : ℕ :=
  0x160e221a180c100e2418060c2806181412161a100e0c0a32160c14180c220e0a0e1c1e2028060e0a1a220822183c2018101e0c08280e0a18200a12140a200c1612260c16140a0828300e1c081c0c201e100c180e22081e0c1c2a140a381810140a06320a1428140a1a1c181410141e0c340c181a2206120c121a10321014180a
  + (0x20182206240810182a14181e0a121a0c1e120c2214300c120a120e1212120c1c24120c082a1816140a0e1e100e1e1c061e1410300c081e16121a100812181c082214182a0a08160e22060e221a0a0e100e242e180e0c220612120e0a183606181a0c161a180c1e0a08101a1c0c1a1e1c0e1c181a1c0e16240c1e1e1a2a0c120c <<< 1024)
  + (0x26160c1a1620121c0c1e0822180c0e1e100c0c1a22121a0a0c2012121618181e1a180c0c121824161e0c0e0c18102c182e12083016180e10241206181a18220c1e1220061e1c0e1c0c140c1810142e081e0a1a10180e101a1e0a18081216080a081e22060e2a18160c1a061c121218300e1026160e1c14121812102c10141e28 <<< 2048)
  + (0x120c1e1c0c24120e0c220e241026120a140c280c0e060a0e1e2a0a14120a18080c1018261e181e12281a1e0606282a140c0a24181e0e1e1008281a0a181e0c1e1a162a0e161e0c241a120c220612121412061c1a16080a1a0a14180c181234241218121e20161a1222141018080a181a121e0a2a0e1824120a0c081018142a1c <<< 3072)
  + (0x120e242220 <<< 4096)

set_option maxRecDepth 20000 in
theorem chunk_4_eq : scanOddTree 7 45131 5641 ((primeMask >>> 45131) % (2 ^ (2 * 5641))) 4684 45127 = (5718, 56401, R4, 517) := by
  decide +kernel

def R5 : ℕ :=
  0xe1018080c121818160c080c64120e1816120e162c0c1c180c381c0c0e10120e0c1e182a2208120c0a14121614240c0c1212241e1816141c0e1e10060e240a0e10121a0c280e1c1e1a101e2c181018121e120e121c140c12180a14161412122a0a1a0c16080c10141e160c1a0a1a101418100c1e1e08300c0c100e0c0a180c1e
  + (0xe121630121818381c0c1e0e100e0c120a2a080a20120a0e1c201c12140a240e1e1e3612161e2a0e101a301012060e0c1c30201006180e1e1c0c0c0e0c0a3e1218280e1e1e1e10141c1e08223008160c180c082a0c1020181c2a183612141812160e180a1e080a2c0a2c101a120a180c0e101208123c1e0a0e0c181812160c18 <<< 1024)
  + (0x160816261c142e181a06220e0c160c3618240e2416300e12162a0e2212121e20181e120c1e30162c0a0e1e0a12141812100c140c0c1e0a080c1c1a0c1c140a18141608160e1014061e22240e301618180c242a060c200c181e0c221a1c14161e121e14101410201020120a0e2a222418140640140c0c2e06081e1c120e1c140a <<< 2048)
  + (0x2012160c141014120c1c1406100c1e1a24220c1e0e061812100e122a120c101e1e180614220c180c2012280c121412281a181612140a18200a1a1c1a100e0a2c3630120c340614101a0c2e140c181c2018060a261c200c0a08161a12101212120c0c1218300c120c1a181e1216141c24180818120a120c1a1e061822201014 <<< 3072)

set_option maxRecDepth 20000 in
theorem chunk_5_eq : scanOddTree 7 56413 5641 ((primeMask >>> 56413) % (2 ^ (2 * 5641))) 5718 56401 = (6741, 67651, R5, 511) := by
  decide +kernel

def R6 : ℕ :=
  0x1e1018141c0e1c0816240e1c1e0c14280c0e1612061412120a2012161e080a320c1e280c12082a10181e121e26423a060c0e0a1a1c0e0a26183606121218062808182e0c2012122e1e0e0610122c1c14160c180e10181a241e1c12140c0c1c062c1c2a3014220e062e141e181c12300e12120a06241818181212140610121830
  + (0x1026100c18181a2236300e241c140618101814100e100e0a0e2e1a221e0e12160816061a281a1224100e2430101a1c1a101218060c2a0834080c101a10200c10180e1816081212160e1e241c060e1e1e281e0e162c0a14101208161a0a0c0806221e06141c260a0e1228141e1c0e100c120e1212160c1208301828142a0a1e08 <<< 1024)
  + (0x180a1218300c1818122a2406080a260a301e201c0c0e2416061418121608221410080c12421e060c161412161e181a0a081c0e12281e2a1406460c1a0c120c12101e1a0c1c0c060e2e2a0e180c1e0a0e24161e081e120a24140a1e26100614100c1220161a180a2c160c2a14120c1c30141e1612081e1e06121212180c28121a <<< 2048)
  + (0x1c0c0c181e140c0a2c18102c0a24180c120e1c0e12280c3c1a1e0a18240c240e0c0a14242a121812161a16241e1826121612140a0e0c1c12181a120a0c08160c140c1e1c240e120c16260c061206241e12102c181c1214280e1e0c221a100c260a1224260c122a0a2414160c14101e1422121a2814 <<< 3072)

set_option maxRecDepth 20000 in
theorem chunk_6_eq : scanOddTree 7 67695 5641 ((primeMask >>> 67695) % (2 ^ (2 * 5641))) 6741 67651 = (7743, 78929, R6, 501) := by
  decide +kernel

def R7 : ℕ :=
  0x1416180e12160c12320a08121036181e240e0a1220102c10181212201e120c1806120610261e0a0c0e301216140a120e221a060a0e1c0812241e1818121828261612141e101808161212140624221a1e18120c1c240e161406120a0c204606061e1a0a0c141c0c1232300a18061a1210181a0a200c240c1c060e1e2818320c30
  + (0xa200a14461a0c1216120e0c10140c281e060e3412081612121a0a261c08241e12241614161a1e24102a122616140c121c063c1a160c0e1008102a1e2606180c0a0e1e3c18100e10260c223216082e1a120c161e061830200a1218081c180e0a0e0c4014160c26221a0a0c0c1212120e42160e100c06201210081c121e0e281e <<< 1024)
  + (0xc101a1c060c120c1412280c122c240a1410181e0c1e1e120e10201e1c14181216063e0a0e361018181a1032280e22081e1810141c18120e061c1a06160c0e220c121218140622300c124218142a0a080c243016141818100812181c1a0a2c120c0c2e121e1410320a0e16082e1a120c0a2016121e0c14222c0c2e1220181212 <<< 2048)
  + (0x16120812181c20120c1c0c080a1214181612082a100e16121446120c061a18061e06220812181c1212140c122e1818200a121434120c14100e10180e0a2a2016180c121a060a08161e1436060a2a122c2214182a10202a10201e161a2a34262a1e061810121a1e0a182a0e1e1816140a0c1e08 <<< 3072)

set_option maxRecDepth 20000 in
theorem chunk_7_eq : scanOddTree 7 78977 5641 ((primeMask >>> 78977) % (2 ^ (2 * 5641))) 7743 78929 = (8741, 90239, R7, 499) := by
  decide +kernel

def R8 : ℕ :=
  0x14100e180c362208181c20060c1c140c160e1e100e0c0c1608102a0e103018121e120e10060e0a14162a1a0a0c1218061e201c20121e22080a0c1e2a1e18061a18181e1e2a280e062a1e24061816120c0c261c0c260a0e241e0a0c0c0818123c16141e1e0a14280e0c1c2c280c141e100e223206101e0c202206180e2e201218
  + (0x120e1c0c1a12102c0c0c10240e0a0c440c121614160c2c0c0a141612122c161e0e0c160812160e22200a0c06142a120a2a121e1e1a0a121a0c0a2c1216262410180e100c12241e080c1c141e120a0e2214221230200a0c240e280c120c1a120c12062428181a2a12401e1a16061e1a060a122c240c2a0a200618060c28141c12 <<< 1024)
  + (0xa141e1012120c0614061e1e1c2a0810181a1812300c1c1a1c0c0e1812160c1e180614281e0e22321c2c101e181418102c0c0c0c061c1a103c2618281a06100c1a16260a182010080640142a1c24080c1e181e34120612141c18320a18180c120c1208221e1836081c24180e120a141e30160822140a240c1e0e123426101e18 <<< 2048)
  + (0x6120c121026121c14100e280c08340e0a180e121806161a2412161e140a143c18160e280e221a1824162a0c120812181624120e12121e1614221e1214122a28141e1c142a161a0a200a0c181a220e0a141618201e0a0c1e0624301e0c140a143a1e08122a1222060e10141e1e <<< 3072)

set_option maxRecDepth 20000 in
theorem chunk_8_eq : scanOddTree 7 90259 5641 ((primeMask >>> 90259) % (2 ^ (2 * 5641))) 8741 90239 = (9726, 101537, R8, 493) := by
  decide +kernel

def R9 : ℕ :=
  0x81024120e3c100e2a100e102a08300a181a0a181e0c1a120a0c0c062c10241a1c0c2042101212201c0e0a0e182e1a220e1006261e1c361428242a080c0c182a222412200a1e1e121e3e180a1424121e0c0c1018121e121a281e14122808121012081e162006181012140a0e16141c0c260a1e06241a180a121a1e161e0c1a24
  + (0x4824140c540a182c0a1a220c1a30160c120e18281e06141e1e0a082424061c0614180a18080c16084c0624300c0e1014180a1a0c100c0e102a061808340812460e16140a181e0e1c2a3c081c20121012240c2c1806120a201e240c100c140a0c32100e0c1c201e283c0e181c121416201c141c0e100e1e0c0a0e0c16142a121c <<< 1024)
  + (0x14101a1614161250121e120c18103c2a320a1416381818100e180c060c16123018361814160e101a160c24120c12200c102012101e261c1e0c1208160e221a241e0a0c06141014060c2a180a181218143a0c321e100c1a0624161a2214103206181e100e0c0c280c141c26120c0c1c1e121a1810120c32101418120c281a1216 <<< 2048)
  + (0x141c12361e2414120a0e341a34202416081c0c0c1a060a180e24181212101424221814221a180c18061c120816142226121218122a121806181c0c3620121620101a10182c160c122a122a14160e0a0612141e1e0c241614302212140c100c06 <<< 3072)

set_option maxRecDepth 20000 in
theorem chunk_9_eq : scanOddTree 7 101541 5641 ((primeMask >>> 101541) % (2 ^ (2 * 5641))) 9726 101537 = (10686, 112807, R9, 480) := by
  decide +kernel

def R10 : ℕ :=
  0xc0a080c12281e1a180c0c1c0e222a0c263a140c0a0c082a161a1c1e140a18200a26121c20281224141c120c0c0e340c120c081c0e16183c0e0c302a22181416122612061e0a2c1e0a1e0c1e1214101a120c361c1a06121c0c24241a361c1a101e1e360c0c120e30341220060a0806100e180a14160e060a201c18080a202224
  + (0x2a0a1e1a0a0c240e1e121c321e0a1e0e16121a42120a1e082808242e180e0a2c0c122a121006240818160e101a0a1218081c1a2e1e0c120c380c12280c1e0c26161212140c1c2412261c06141c141018061424220e160830161e0818402c0c062814180a1a1e161230141012300e121c1808341428082e1e0c0c060e0a121412 <<< 1024)
  + (0x241c0c0e1c081216180e18160824220c08100c0c1a1026300c121c380628080c182206120c121214120a0c2c120c18160e10141620120c12244812100e221e1a102c18101a0a360c0e1c081e1c0c121e201614121210180e16240c0c12061a102a0c0824183c0c362a16061a1e0a2c0a2a18080c12160e3c2a120a06181e1814 <<< 2048)
  + (0x1e420c0a1a1614301e0c121032060c12220e161e121e061e120822120c140a14241e161e1e141230161e0e1c2010260a18261608160c261c12181a282a0c14161e180614180a2c0a1a24062a0c10200c0622141e241c0c080610121e0e12161a1e401a2a18 <<< 3072)

set_option maxRecDepth 20000 in
theorem chunk_10_eq : scanOddTree 7 112823 5641 ((primeMask >>> 112823) % (2 ^ (2 * 5641))) 10686 112807 = (11656, 124097, R10, 485) := by
  decide +kernel

def R11 : ℕ :=
  0x181e182a0640121a4008182e180e0a14162616141c241e18060e101824300c140a32180610261e101e1e1a0a0c0830160c08182232160e220c14120a18120e0a1a341e0c2c18161410201c0c1e1a160e0a30120e0a0e28241a0a1e2a0c321c1a0c0a0c141612140a243810141c181218123e1008062206141e22140c1c0e101a
  + (0xa121818240e22120e2e301e0e101a400c1812082a0a0c12081e0c0a24182022180812280e10183008181c181a120a0c0c12122c12180612340e36100e062416240e1e1e0c0a12121412101e08121e122212120e1e0c220e341a2a1c1e2c0a120c1424220e1008120c100e0c1e0a0e2214240c222c1e1e161808121608181c20 <<< 1024)
  + (0xc1816122c160e0624181c0822380a0c1e080c1614100c0c3c0e061014341212200a1e121a18100e221e12260a2c0c2e2a1208181020162a12081612140a1e20161a1e2a120c0c1e0a182a0e280e0a2a14122a1c1e0c26161e180e10541e0e121812460c1e080a080c2820180a1e0e16180e1e0c120c222408121e0c1c2c1c14 <<< 2048)
  + (0x61c240614240c10142a1e181c140c12301c061e14100e30241620120c3c10064a0a2022241e080a0e0c24160c1e0e1614123c060a180e28120e12481816141e301008121614123018122a12221e1a0c1e16082406101428121a240c <<< 3072)

set_option maxRecDepth 20000 in
theorem chunk_11_eq : scanOddTree 7 124105 5641 ((primeMask >>> 124105) % (2 ^ (2 * 5641))) 11656 124097 = (12609, 135353, R11, 476) := by
  decide +kernel

def R12 : ℕ :=
  0xa20120c1612201c08122e0e24100e12281416241422180e2e14240a14301c0e1e0a260c120a12142a1c20120a0e1e100e1e3a24060e1608360a14121e2a1212161224082a062a120a0c121412101a12061212120a0e101e1a1810121a1e221e0c18142430121222122a1226100816240e180a0c080c1630200c061c06180e24
  + (0xc180c16141624141c0c26282c1e1018061a0a1e180e1c0e2206121e0c0e1024120c30181a060a1a1e121024121a1018140a18202a10360c121a161412161e1e2a0c12140c222412121422240e1c14101a0a14180a18080a18420e122e0e1e2e381224180a141c141822203016140c1e120a08102412200c16180e1222121e26 <<< 1024)
  + (0x121a221a10121e0c183206063a202218200a1842082a0a0e103018141618181424061e120a081210181e1a362a0a140c0a3e241c062c460e0a142a0a1a1e1e16120e2e0e2830080c160e0a0e3c240c1e162a1e3c0e0c16140c2218200a12141c1e140a182c0c161a1e0624160c120812100e0a1a301c0c12261e1026280c180e <<< 2048)
  + (0x1e0e28181208401a10180e161e12082a1c120c1e2c181e06180c0c16141212222426101e12062012161418220e28061a0618100c12121812202e1418280c1e2c18281a0c161a101a181c062c1626100c1416260c30160c0e182a121c18 <<< 3072)

set_option maxRecDepth 20000 in
theorem chunk_12_eq : scanOddTree 7 135387 5641 ((primeMask >>> 135387) % (2 ^ (2 * 5641))) 12609 135353 = (13562, 146647, R12, 477) := by
  decide +kernel

def R13 : ℕ :=
  0x2c12120c0c160830160812101a1218161e08241e160822080c1612061a10142218060e280c0824221424061c18061e18242414101e0e1c1a10141c24182424081c1206182c102a18301e380a2a120e0a1a10181e0c20101e1a0a1e1e1e08280c141e1014120a1e1a100e22182012102a14180a24141c240e0a1a1e1c1e24061e
  + (0x201c081e2a121206180c12420a261212100e3c1e0c12180c18241e22061a181e12100e281a100e160e1c0618120c120e12161a162010181224181a0a06241e080a204008240612160828120c08221424161a24302a0a1410141c141e2a120c16062c1c0e30120a080a2a2c1008100e2a12181e1c0c1a0c1822200c1c0e065206 <<< 1024)
  + (0xa2016120c1e121428121e1a060a2c180c2820100c180e22240e2a1212300a2414061e22121416141c120e2e0818101e2a0e30161e121e1212180c181e1e18062a18080c0a1e1e2c0612121810363c0e0a20341a102c1e0a0c0c1e140c100e24121018200a0c443618181006420c1e0c0828141c0c060e1c0e181e2a18121018 <<< 2048)
  + (0x1a0a14240a1214181e1234140c3a1212181e0c2c06222a1814100e06120a0e0c0a1a121e181c18081e0c241c1e0e3a121812300e101406121c0c1a10381c0632123a0e1c320c100e46120c12260c280c72061a0c1c14120a201206120a1a <<< 3072)

set_option maxRecDepth 20000 in
theorem chunk_13_eq : scanOddTree 7 146669 5641 ((primeMask >>> 146669) % (2 ^ (2 * 5641))) 13562 146647 = (14518, 157933, R13, 478) := by
  decide +kernel

def R14 : ℕ :=
  0xe16141c241e181220101820061c0e1612120c0c081c0c262a1228200c1810260a421a10200a2a1a0a08280e12182e201e101422080c0a1e1214120c28082214100e240c160c1a1812280c1a183c12100e0c0a2c22142a182220122a122e1a100c1244101a0a14120a1a121e2e181a1e061026221a0c16142e0e341e1e0e0c3a
  + (0x22201816141c1a060a08401a16080c1e1e1c1424181e0a0c14221838060c3408101e1a100e3a1a18120c1614123028120e12221e121e0c120822240c0c12120e1c1412121e0a1a0a1824121a182e360c0e0c1e4e221e1a2a0c1608161a280822201c08120c0c2e2a0e1c1a0a141014240c301818181014241e1036120c2c1612 <<< 1024)
  + (0x82a1224161218200a140a1a0c10061e0e181e300a0c061418122a24180c18100e0a061e1a462a140a240c20120c1e161e181a0a4226100e341428121a1c12203a0806062232100e1c08120a2c100e0c2e0c1e1212142e121a1e282c0a1e08280e223c360816261c24181424061612321c2018100c20100e2416141c0c081e12 <<< 2048)
  + (0x14161a281218062c0c10301e0e0c183c221a0c1224220e1c2a1a0a201c0c122a2c182a0c101a1e2e1826121c0e102a36120c0e0c3c18121e2e141e0a0c12382e141c060e101a2a16 <<< 3072)

set_option maxRecDepth 20000 in
theorem chunk_14_eq : scanOddTree 7 157951 5641 ((primeMask >>> 157951) % (2 ^ (2 * 5641))) 14518 157933 = (15430, 169219, R14, 456) := by
  decide +kernel

def R15 : ℕ :=
  0x6200c101a2218260a14400e220c0e24100c2406260c1c081210142e120e16240c14161a3c18181e0c30220620280e1c0614341220220e160e180c1c0c0c260a201c0e182e121e0c1820300a0e100614221a120a0c1412162c1614181c1a10240e120a142e0c0e220e122a12180a120c2418241e0c122c1c1e1a10080c301018
  + (0xc2a16181a103252300c083016201c0e10181a1e300a0e1c2a140a12121e0e2a28120c1a18281e081e1216122c280e161e0e0a121e0c1a0c2e0e121e16142406220e1614100c0c1e2c180a260a122c483010140a2c0c120c242a121c1e180c0e28380a0e181c2a12181e0e100e18100e1014220c42080a0c2616141210122418 <<< 1024)
  + (0x1c1814240c161a280c1218182018180c181e242212141014062e121a0a1a163c202e3014280c0e240a26241816201e16082a2812124808160c2c0a141026280c080c1e220e3016140c18160e100e0a1e08280618141014060a1238100e0c16141e28081c0618061a1c0e0c1c1220100e2e18061e180c181e0c303218121c141e <<< 2048)
  + (0xc1c2c1c14181014160816120816202a3c061c24081218060c160e06400c080c340c141c120e181e0c0c101e0e240c12101a120c181e0a24141c18240c2a0c1220100c2a24120c0e0a14121c0e0a0e243c0630100e0a061e081c1e0e12 <<< 3072)

set_option maxRecDepth 20000 in
theorem chunk_15_eq : scanOddTree 7 169233 5636 ((primeMask >>> 169233) % (2 ^ (2 * 5636))) 15430 169219 = (16384, 180503, R15, 477) := by
  decide +kernel

def P0 : ℕ := R0
def P1 : ℕ := P0 + (R1 <<< (8 * 681))
def P2 : ℕ := P1 + (R2 <<< (8 * 1259))
def P3 : ℕ := P2 + (R3 <<< (8 * 1811))
def P4 : ℕ := P3 + (R4 <<< (8 * 2341))
def P5 : ℕ := P4 + (R5 <<< (8 * 2858))
def P6 : ℕ := P5 + (R6 <<< (8 * 3369))
def P7 : ℕ := P6 + (R7 <<< (8 * 3870))
def P8 : ℕ := P7 + (R8 <<< (8 * 4369))
def P9 : ℕ := P8 + (R9 <<< (8 * 4862))
def P10 : ℕ := P9 + (R10 <<< (8 * 5342))
def P11 : ℕ := P10 + (R11 <<< (8 * 5827))
def P12 : ℕ := P11 + (R12 <<< (8 * 6303))
def P13 : ℕ := P12 + (R13 <<< (8 * 6780))
def P14 : ℕ := P13 + (R14 <<< (8 * 7258))
def P15 : ℕ := P14 + (R15 <<< (8 * 7714))

def row1 : ℕ := P15

theorem row1_seg : Row1Seg 0 8191 row1 := by
  obtain ⟨hc0, hp0, _, hseg0⟩ := chunk_spec (by omega) (by omega) (by omega) chunk_0_eq (by decide) count_three.symm (fun h => by omega)
  have hP0 : Row1Seg 0 681 P0 := hseg0
  obtain ⟨hc1, hp1, _, hseg1⟩ := chunk_spec (by omega) (by omega) (by omega) chunk_1_eq (by decide) hc0 hp0
  have hP1 : Row1Seg 0 1259 P1 := stitch_seg (by decide) (by decide) hP0 hseg1
  obtain ⟨hc2, hp2, _, hseg2⟩ := chunk_spec (by omega) (by omega) (by omega) chunk_2_eq (by decide) hc1 hp1
  have hP2 : Row1Seg 0 1811 P2 := stitch_seg (by decide) (by decide) hP1 hseg2
  obtain ⟨hc3, hp3, _, hseg3⟩ := chunk_spec (by omega) (by omega) (by omega) chunk_3_eq (by decide) hc2 hp2
  have hP3 : Row1Seg 0 2341 P3 := stitch_seg (by decide) (by decide) hP2 hseg3
  obtain ⟨hc4, hp4, _, hseg4⟩ := chunk_spec (by omega) (by omega) (by omega) chunk_4_eq (by decide) hc3 hp3
  have hP4 : Row1Seg 0 2858 P4 := stitch_seg (by decide) (by decide) hP3 hseg4
  obtain ⟨hc5, hp5, _, hseg5⟩ := chunk_spec (by omega) (by omega) (by omega) chunk_5_eq (by decide) hc4 hp4
  have hP5 : Row1Seg 0 3369 P5 := stitch_seg (by decide) (by decide) hP4 hseg5
  obtain ⟨hc6, hp6, _, hseg6⟩ := chunk_spec (by omega) (by omega) (by omega) chunk_6_eq (by decide) hc5 hp5
  have hP6 : Row1Seg 0 3870 P6 := stitch_seg (by decide) (by decide) hP5 hseg6
  obtain ⟨hc7, hp7, _, hseg7⟩ := chunk_spec (by omega) (by omega) (by omega) chunk_7_eq (by decide) hc6 hp6
  have hP7 : Row1Seg 0 4369 P7 := stitch_seg (by decide) (by decide) hP6 hseg7
  obtain ⟨hc8, hp8, _, hseg8⟩ := chunk_spec (by omega) (by omega) (by omega) chunk_8_eq (by decide) hc7 hp7
  have hP8 : Row1Seg 0 4862 P8 := stitch_seg (by decide) (by decide) hP7 hseg8
  obtain ⟨hc9, hp9, _, hseg9⟩ := chunk_spec (by omega) (by omega) (by omega) chunk_9_eq (by decide) hc8 hp8
  have hP9 : Row1Seg 0 5342 P9 := stitch_seg (by decide) (by decide) hP8 hseg9
  obtain ⟨hc10, hp10, _, hseg10⟩ := chunk_spec (by omega) (by omega) (by omega) chunk_10_eq (by decide) hc9 hp9
  have hP10 : Row1Seg 0 5827 P10 := stitch_seg (by decide) (by decide) hP9 hseg10
  obtain ⟨hc11, hp11, _, hseg11⟩ := chunk_spec (by omega) (by omega) (by omega) chunk_11_eq (by decide) hc10 hp10
  have hP11 : Row1Seg 0 6303 P11 := stitch_seg (by decide) (by decide) hP10 hseg11
  obtain ⟨hc12, hp12, _, hseg12⟩ := chunk_spec (by omega) (by omega) (by omega) chunk_12_eq (by decide) hc11 hp11
  have hP12 : Row1Seg 0 6780 P12 := stitch_seg (by decide) (by decide) hP11 hseg12
  obtain ⟨hc13, hp13, _, hseg13⟩ := chunk_spec (by omega) (by omega) (by omega) chunk_13_eq (by decide) hc12 hp12
  have hP13 : Row1Seg 0 7258 P13 := stitch_seg (by decide) (by decide) hP12 hseg13
  obtain ⟨hc14, hp14, _, hseg14⟩ := chunk_spec (by omega) (by omega) (by omega) chunk_14_eq (by decide) hc13 hp13
  have hP14 : Row1Seg 0 7714 P14 := stitch_seg (by decide) (by decide) hP13 hseg14
  obtain ⟨hc15, hp15, _, hseg15⟩ := chunk_spec (by omega) (by omega) (by omega) chunk_15_eq (by decide) hc14 hp14
  have hP15 : Row1Seg 0 8191 P15 := stitch_seg (by decide) (by decide) hP14 hseg15
  exact hP15

theorem row97_ok : swarIter 96 8191 row1 &&& (253 * laneOnes 8095) = 0 := by
  decide +kernel

theorem solution_aux : OMA.R_oeis_a358692_R1_H3_R1.H1 := by
  intro j hj
  obtain ⟨hr1, hr1_hi⟩ := row1_eq_g row1_seg
  have h97 := swarIter_eq_g 96 0 8191 row1 hr1 hr1_hi j (by omega)
  have hle := badMask_sound row97_ok j (by omega)
  have hcast : (lane (swarIter 96 8191 row1) j : ℤ) ≤ 2 := by exact_mod_cast hle
  simpa only [Nat.zero_add] using h97 ▸ hcast

end OMA.OeisA358692R1H3R1H1

theorem OMA.solution : OMA.R_oeis_a358692_R1_H3_R1.H1 := by
  exact OMA.OeisA358692R1H3R1H1.solution_aux
