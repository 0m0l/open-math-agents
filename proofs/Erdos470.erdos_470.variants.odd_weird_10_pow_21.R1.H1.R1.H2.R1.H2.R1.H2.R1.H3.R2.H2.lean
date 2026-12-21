import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2

/-!
Complete Lean 4 proof of
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R2.H2`.

We classify every odd primitive abundant integer `n = b * q ^ (j + 2) < 10 ^ 21`
with `17 ≤ b.factorization 3 < 20`, `q.Prime`, `b.Coprime q`, `∀ p ∈ b.primeFactors, p < q`,
and `5 < n.primeFactors.card`, proving that `n` is one of the two integers:
- `588559703517797997645 = 3 ^ 17 * 5 * 11 * 67 * 331 * 1933 ^ 2`
- `746118080608592159775 = 3 ^ 17 * 5 ^ 2 * 17 * 131 * 151 * 829 ^ 2`

Key ideas (pure `ℕ`, 100% kernel-verified via `decide`):
1. Factor `b = 3 ^ a3 * m_tot` with `a3 ∈ {17, 18, 19}` and `Nat.Coprime 3 m_tot`.
   Then `m_tot * q ^ 2 ≤ M_LIM := (10 ^ 21 - 1) / 3 ^ 17 < 2 ^ 43`, every proper
   divisor `d ∣ m_tot` satisfies `sigma 1 (3 ^ 17) * sigma 1 d < 2 * 3 ^ 17 * d`,
   and abundance implies `3 * sigma 1 (m_tot * q ^ (j + 2)) > 4 * (m_tot * q ^ (j + 2))`.
2. For any prefix `m` and final prime `q ^ eq` (`eq ≥ 2`), primitivity at `n / q`
   and abundance of `n` pin `q` uniquely to `(2 * 3 ^ a3 * m) / D_a` for each
   `a3 ∈ {17, 18, 19}` (O(1) leaf check, zero loop over `q`).
3. For a 2-prime tail `p ^ 1 * q ^ eq`, AM-GM yields
   `27 * B * C ^ 2 * m * q0 ^ 2 < 4 * A ^ 3 * M_LIM * (q0 + 1) ^ 2`, eliminating
   thousands of branches in O(1).
4. A pure-`ℕ` DFS over the 217 odd primes in `[5, 1367]`, split into 18 kernel-checked
   `decide` lemmas, exhausts all remaining cases.
-/

open Finset ArithmeticFunction

namespace OMA.OddWeirdR2H2

/- ## Section 1: Constants and `powSum` helpers -/

def LIMIT : ℕ := 10 ^ 21
def V3_16 : ℕ := 3 ^ 16
def S3_16 : ℕ := (3 ^ 17 - 1) / 2
def V3_17 : ℕ := 3 ^ 17
def S3_17 : ℕ := (3 ^ 18 - 1) / 2
def TWO_V3_17 : ℕ := 2 * V3_17
def V3_18 : ℕ := 3 ^ 18
def S3_18 : ℕ := (3 ^ 19 - 1) / 2
def V3_19 : ℕ := 3 ^ 19
def S3_19 : ℕ := (3 ^ 20 - 1) / 2
def M_LIM : ℕ := (LIMIT - 1) / V3_17
def SOL1 : ℕ := 588559703517797997645
def SOL2 : ℕ := 746118080608592159775

def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum, isMultiplicative_sigma.map_one]
  | succ e ih =>
    rw [powSum, ih, sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
    rw [Finset.sum_range_succ' (fun k => p ^ k) (e + 1), pow_zero, Finset.sum_mul]
    simp_rw [pow_succ]

lemma powSum_mul_pred_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    powSum p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [powSum, zero_add, pow_one, one_mul]
    omega
  | succ e ih =>
    rw [powSum, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : powSum p e * (p - 1) * p + p = p ^ (e + 1) * p := by
      have := congrArg (· * p) ih
      linarith
    omega

lemma powSum_mul_pred_lt {p : ℕ} (hp : 1 < p) (e : ℕ) :
    powSum p e * (p - 1) < p ^ e * p := by
  have h := powSum_mul_pred_add_one (by omega : 1 ≤ p) e
  rw [pow_succ] at h
  omega

lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  cases e with
  | zero => simp [powSum]
  | succ e => simp [powSum]

lemma powSum_ge_pow (p e : ℕ) : p ^ e ≤ powSum p e := by
  induction e with
  | zero => simp [powSum]
  | succ e ih =>
    rw [powSum, pow_succ]
    have := Nat.mul_le_mul_right p ih
    omega

lemma powSum_ratio_mono {p a b : ℕ} (hab : a ≤ b) :
    powSum p a * p ^ b ≤ powSum p b * p ^ a := by
  induction hab with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [pow_succ, powSum]
    calc powSum p a * (p ^ k * p)
        = (powSum p a * p ^ k) * p := by ring
      _ ≤ (powSum p k * p ^ a) * p := Nat.mul_le_mul_right p ih
      _ = powSum p k * p * p ^ a := by ring
      _ ≤ (powSum p k * p + 1) * p ^ a := by
          rw [add_mul, one_mul]; exact Nat.le_add_right _ _

lemma powSum_ge_pow_add_prev (p : ℕ) : ∀ c : ℕ, p ^ (c + 1) + p ^ c ≤ powSum p (c + 1)
  | 0 => by simp [powSum]
  | k + 1 => by
    have ih := powSum_ge_pow_add_prev p k
    rw [powSum]
    calc p ^ (k + 2) + p ^ (k + 1)
        = (p ^ (k + 1) + p ^ k) * p := by rw [pow_succ, pow_succ]; ring
      _ ≤ powSum p (k + 1) * p := Nat.mul_le_mul_right p ih
      _ ≤ powSum p (k + 1) * p + 1 := Nat.le_add_right _ _

lemma powSum_prev_ratio {p e : ℕ} (he : 2 ≤ e) :
    (p + 1) * p ^ (e - 1) ≤ powSum p (e - 1) * p := by
  obtain ⟨c, rfl⟩ : ∃ c, e = c + 2 := ⟨e - 2, by omega⟩
  have hsub : c + 2 - 1 = c + 1 := by omega
  rw [hsub]
  have h3 := powSum_ge_pow_add_prev p c
  calc (p + 1) * p ^ (c + 1)
      = (p ^ (c + 1) + p ^ c) * p := by rw [pow_succ]; ring
    _ ≤ powSum p (c + 1) * p := Nat.mul_le_mul_right p h3

lemma s3_vals :
    powSum 3 16 = S3_16 ∧ powSum 3 17 = S3_17 ∧
    powSum 3 18 = S3_18 ∧ powSum 3 19 = S3_19 := by
  decide

lemma s3_lt_three_halves (a : ℕ) : 2 * powSum 3 a < 3 * 3 ^ a := by
  have h := powSum_mul_pred_lt (by omega : 1 < 3) a
  linarith

lemma s3_two_eq (a : ℕ) : 2 * powSum 3 a + 1 = 3 * 3 ^ a := by
  have h := powSum_mul_pred_add_one (by omega : 1 ≤ 3) a
  rw [pow_succ] at h
  linarith

lemma s3_ge_17 {a : ℕ} (ha : 17 ≤ a) : S3_17 * 3 ^ a ≤ powSum 3 a * V3_17 := by
  rw [← s3_vals.2.1, V3_17]
  exact powSum_ratio_mono ha

lemma sigma_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h

lemma deficient_sigma_lt {m : ℕ} (hm : m.Deficient) : sigma 1 m < 2 * m := by
  unfold Nat.Deficient at hm
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma amgm_nat (x y : ℕ) : 27 * x ^ 2 * y ≤ (2 * x + y) ^ 3 := by
  zify
  have h : (2 * (x : ℤ) + y) ^ 3 - 27 * (x : ℤ) ^ 2 * y = ((x : ℤ) - y) ^ 2 * (8 * x + y) := by ring
  have hnn : 0 ≤ ((x : ℤ) - y) ^ 2 * (8 * x + y) := mul_nonneg (sq_nonneg _) (by positivity)
  linarith

/- ## Section 2: Prime list `PRIMES` (odd primes in `[5, 1367]`) and `PrimeCover` -/

def PRIMES : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
   379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479,
   487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601,
   607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
   727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839,
   853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971,
   977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091,
   1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
   1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361,
   1367]

def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictSorted (b :: rest)

lemma pairwise_lt_of_isStrictSorted :
    ∀ L : List ℕ, isStrictSorted L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isStrictSorted (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hxt)

def hasSmallOddDiv (x : ℕ) : Bool :=
  ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).any (fun d => decide (d < x) && decide (x % d == 0))

lemma not_prime_of_hasSmallOddDiv {x : ℕ} (h : hasSmallOddDiv x = true) : ¬ x.Prime := by
  intro hx
  simp only [hasSmallOddDiv, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨d, hd_mem, hd_lt, hd_mod⟩ := h
  have hd_dvd : d ∣ x := Nat.dvd_of_mod_eq_zero hd_mod
  have hd_ge3 : 3 ≤ d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases hx.eq_one_or_self_of_dvd d hd_dvd with rfl | rfl <;> omega

def checkOddWalk : ℕ → ℕ → List ℕ → Bool
  | 0, _, ps => ps.isEmpty
  | fuel + 1, x, ps =>
    match ps with
    | p :: rest =>
      if x == p then checkOddWalk fuel (x + 2) rest
      else if x < p then hasSmallOddDiv x && checkOddWalk fuel (x + 2) ps
      else false
    | [] => hasSmallOddDiv x && checkOddWalk fuel (x + 2) []

lemma checkOddWalk_sound :
    ∀ (fuel x : ℕ) (ps : List ℕ),
      x % 2 = 1 → checkOddWalk fuel x ps = true →
      ∀ q : ℕ, q.Prime → q % 2 = 1 → x ≤ q → q < x + 2 * fuel → q ∈ ps
  | 0, x, _, _, _, q, _, _, hlo, hhi => by omega
  | fuel + 1, x, ps, hxodd, hchk, q, hq, hqodd, hlo, hhi => by
    cases ps with
    | nil =>
      simp only [checkOddWalk, Bool.and_eq_true] at hchk
      by_cases hqx : q = x
      · subst hqx; exact absurd hq (not_prime_of_hasSmallOddDiv hchk.1)
      · exact checkOddWalk_sound fuel (x + 2) [] (by omega) hchk.2 q hq hqodd (by omega) (by omega)
    | cons p rest =>
      simp only [checkOddWalk] at hchk
      by_cases hxp : x = p
      · simp only [hxp, beq_self_eq_true, ↓reduceIte] at hchk
        by_cases hqp : q = p
        · subst hqp; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem p
            (checkOddWalk_sound fuel (p + 2) rest (by omega) hchk q hq hqodd (by omega) (by omega))
      · have hbeq : (x == p) = false := beq_false_of_ne hxp
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hlt : x < p
        · simp only [hlt, ↓reduceIte, Bool.and_eq_true] at hchk
          by_cases hqx : q = x
          · subst hqx; exact absurd hq (not_prime_of_hasSmallOddDiv hchk.1)
          · exact checkOddWalk_sound fuel (x + 2) (p :: rest) (by omega) hchk.2 q hq hqodd
              (by omega) (by omega)
        · simp only [hlt, ↓reduceIte] at hchk
          exact absurd hchk Bool.false_ne_true

def checkOddRange (lo hi : ℕ) (ps : List ℕ) : Bool :=
  checkOddWalk ((hi - lo) / 2 + 1) lo (ps.filter (fun p => decide (lo ≤ p) && decide (p ≤ hi)))

lemma checkOddRange_sound {lo hi : ℕ} {ps : List ℕ} (hlo_odd : lo % 2 = 1) (hhi_odd : hi % 2 = 1)
    (hle : lo ≤ hi) (hchk : checkOddRange lo hi ps = true)
    {q : ℕ} (hq : q.Prime) (hqodd : q % 2 = 1) (hqlo : lo ≤ q) (hqhi : q ≤ hi) : q ∈ ps := by
  have hmem := checkOddWalk_sound ((hi - lo) / 2 + 1) lo _ hlo_odd hchk q hq hqodd hqlo (by omega)
  exact (List.mem_filter.mp hmem).1

lemma ok_primes_sorted : isStrictSorted PRIMES = true := by decide
lemma ok_primes_bounds : PRIMES.all (fun p => decide (5 ≤ p ∧ p ≤ 1367)) = true := by decide
lemma ok_primes_1 : checkOddRange 5 199 PRIMES = true := by decide
lemma ok_primes_2 : checkOddRange 201 399 PRIMES = true := by decide
lemma ok_primes_3 : checkOddRange 401 599 PRIMES = true := by decide
lemma ok_primes_4 : checkOddRange 601 799 PRIMES = true := by decide
lemma ok_primes_5 : checkOddRange 801 999 PRIMES = true := by decide
lemma ok_primes_6 : checkOddRange 1001 1199 PRIMES = true := by decide
lemma ok_primes_7 : checkOddRange 1201 1367 PRIMES = true := by decide

def PrimeCover (lo hi : ℕ) (ps : List ℕ) : Prop :=
  ps.Pairwise (· < ·) ∧
  (∀ p ∈ ps, lo ≤ p ∧ p ≤ hi) ∧
  (∀ q : ℕ, q.Prime → lo ≤ q → q ≤ hi → q ∈ ps)

lemma primeCover_PRIMES : PrimeCover 5 1367 PRIMES := by
  refine ⟨pairwise_lt_of_isStrictSorted PRIMES ok_primes_sorted, ?_, ?_⟩
  · intro p hp
    have h := List.all_eq_true.mp ok_primes_bounds p hp
    simpa only [decide_eq_true_eq] using h
  · intro q hq hq5 hq1367
    have hqodd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    by_cases h1 : q ≤ 199
    · exact checkOddRange_sound (by omega) (by omega) (by omega) ok_primes_1 hq hqodd (by omega) h1
    · by_cases h2 : q ≤ 399
      · exact checkOddRange_sound (by omega) (by omega) (by omega) ok_primes_2 hq hqodd (by omega) h2
      · by_cases h3 : q ≤ 599
        · exact checkOddRange_sound (by omega) (by omega) (by omega) ok_primes_3 hq hqodd (by omega) h3
        · by_cases h4 : q ≤ 799
          · exact checkOddRange_sound (by omega) (by omega) (by omega) ok_primes_4 hq hqodd (by omega) h4
          · by_cases h5 : q ≤ 999
            · exact checkOddRange_sound (by omega) (by omega) (by omega) ok_primes_5 hq hqodd (by omega) h5
            · by_cases h6 : q ≤ 1199
              · exact checkOddRange_sound (by omega) (by omega) (by omega) ok_primes_6 hq hqodd (by omega) h6
              · exact checkOddRange_sound (by omega) (by omega) (by omega) ok_primes_7 hq hqodd (by omega) hq1367

lemma primeCover_tail {lo hi p : ℕ} {rest : List ℕ} (hc : PrimeCover lo hi (p :: rest)) :
    PrimeCover (p + 1) hi rest := by
  have hpw := List.pairwise_cons.mp hc.1
  refine ⟨hpw.2, ?_, ?_⟩
  · intro x hx
    exact ⟨by have := hpw.1 x hx; omega, (hc.2.1 x (List.mem_cons_of_mem p hx)).2⟩
  · intro q hq hqlo hqhi
    have hmem := hc.2.2 q hq (by have := (hc.2.1 p (List.mem_cons_self ..)).1; omega) hqhi
    rcases List.mem_cons.mp hmem with rfl | hrest
    · omega
    · exact hrest

lemma primeCover_head_le {lo hi p q : ℕ} {rest : List ℕ}
    (hc : PrimeCover lo hi (p :: rest)) (hq : q.Prime) (hqlo : lo ≤ q) : p ≤ q := by
  by_cases hle : q ≤ hi
  · have hmem := hc.2.2 q hq hqlo hle
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hc.1).1 q hrest).le
  · have hp_hi := (hc.2.1 p (List.mem_cons_self ..)).2
    omega

/- ## Section 3: Computable branch-and-bound verifier -/

def maxAbGo (rem prod num den cnt : ℕ) : List ℕ → ℕ × ℕ × ℕ
  | [] => (1, 0, 99)
  | p :: rest =>
    if prod * p * p > rem then (num, den, cnt)
    else maxAbGo rem (prod * p) (num * p) (den * (p - 1)) (cnt + 1) rest

def checkPrimFactors (v3 s3 m sm psq qe : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | (p, pe_sig, pe_prev_sig) :: rest =>
    if s3 * sm * pe_prev_sig * p * psq ≥ 2 * v3 * m * pe_sig * qe then true
    else checkPrimFactors v3 s3 m sm psq qe rest

def checkEqLoop (v3 s3 v3p s3p m sm q : ℕ) (facs : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, qe, psq =>
    if v3 * m * qe ≥ LIMIT then true
    else if s3 * sm * psq > 2 * v3 * m * qe then
      if s3p * sm * psq ≥ 2 * v3p * m * qe then true
      else if checkPrimFactors v3 s3 m sm psq qe facs then true
      else v3 * m * qe == SOL1 || v3 * m * qe == SOL2
    else
      checkEqLoop v3 s3 v3p s3p m sm q facs fuel (qe * q) (psq * q + 1)

def checkOneA3 (v3 s3 v3p s3p m sm pmin : ℕ) (facs : List (ℕ × ℕ × ℕ)) : Bool :=
  if v3 * m * pmin * pmin ≥ LIMIT then true
  else
    let two_vm := 2 * v3 * m
    let s3_sm := s3 * sm
    if two_vm ≤ s3_sm then true
    else
      let D := two_vm - s3_sm
      if two_vm % D == 0 then true
      else
        let q := two_vm / D
        if q < pmin || v3 * m * q * q ≥ LIMIT then true
        else if q % 2 == 0 || q % 3 == 0 || q % 5 == 0 || (29 < q && q % 29 == 0) then true
        else checkEqLoop v3 s3 v3p s3p m sm q facs 40 (q * q) (q * q + q + 1)

def check1Prime (m sm pmin : ℕ) (facs : List (ℕ × ℕ × ℕ)) : Bool :=
  let four_m := 4 * m
  let three_sm := 3 * sm
  if four_m > three_sm then
    let D := four_m - three_sm
    if D * pmin ≥ four_m then true
    else
      let q_lo := four_m / (D + sm / V3_17 + 1)
      if m * q_lo * q_lo > M_LIM then true
      else
        checkOneA3 V3_17 S3_17 V3_16 S3_16 m sm pmin facs &&
        checkOneA3 V3_18 S3_18 V3_17 S3_17 m sm pmin facs &&
        checkOneA3 V3_19 S3_19 V3_18 S3_18 m sm pmin facs
  else
    checkOneA3 V3_17 S3_17 V3_16 S3_16 m sm pmin facs &&
    checkOneA3 V3_18 S3_18 V3_17 S3_17 m sm pmin facs &&
    checkOneA3 V3_19 S3_19 V3_18 S3_18 m sm pmin facs

def check2A2Pow (m sm p : ℕ) (facs : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, pe, ps_prev, ps_cur =>
    if m * pe * (p + 2) * (p + 2) > M_LIM then true
    else if S3_17 * (sm * ps_cur) ≥ TWO_V3_17 * (m * pe) then true
    else
      check1Prime (m * pe) (sm * ps_cur) (p + 2) ((p, ps_cur, ps_prev) :: facs) &&
      check2A2Pow m sm p facs fuel (pe * p) ps_cur (ps_cur * p + 1)

def check2A2 (m sm : ℕ) (facs : List (ℕ × ℕ × ℕ)) : List ℕ → Bool
  | [] => false
  | p :: rest =>
    if m * p * p * (p + 2) * (p + 2) > M_LIM then true
    else if 3 * sm * p * (p + 2) ≤ 4 * m * (p - 1) * (p + 1) then true
    else
      check2A2Pow m sm p facs 40 (p * p) (p + 1) (p * p + p + 1) &&
      check2A2 m sm facs rest

def check2A1Step (m sm D : ℕ) (facs : List (ℕ × ℕ × ℕ)) (p : ℕ) : ℕ :=
  if m * p * (p + 2) * (p + 2) > M_LIM then 0
  else if S3_17 * (sm * (p + 1)) ≥ TWO_V3_17 * (m * p) then 1
  else if D * p > 3 * sm && (D * p - 3 * sm) * (p + 2) ≥ 4 * m * p then 0
  else if check1Prime (m * p) (sm * (p + 1)) (p + 2) ((p, p + 1, 1) :: facs) then 1
  else 2

def check2A1Loop (m sm D : ℕ) (facs : List (ℕ × ℕ × ℕ)) : List ℕ → Bool
  | [] => false
  | [p] =>
    match check2A1Step m sm D facs p with
    | 0 => true
    | _ => false
  | p1 :: p2 :: p3 :: p4 :: rest =>
    match check2A1Step m sm D facs p1 with
    | 0 => true
    | 2 => false
    | _ => match check2A1Step m sm D facs p2 with
      | 0 => true
      | 2 => false
      | _ => match check2A1Step m sm D facs p3 with
        | 0 => true
        | 2 => false
        | _ => match check2A1Step m sm D facs p4 with
          | 0 => true
          | 2 => false
          | _ => check2A1Loop m sm D facs rest
  | p :: rest =>
    match check2A1Step m sm D facs p with
    | 0 => true
    | 2 => false
    | _ => check2A1Loop m sm D facs rest

def check2Prime (m sm : ℕ) (facs : List (ℕ × ℕ × ℕ)) (ps : List ℕ) : Bool :=
  check2A2 m sm facs ps &&
  match ps with
  | [] => false
  | p0 :: _ =>
    let A := TWO_V3_17 * m - S3_17 * sm
    let B := S3_17 * sm
    let C := TWO_V3_17 * m
    let q0 := p0 + 2
    if 27 * B * C * C * m * q0 * q0 ≥ 4 * A * A * A * M_LIM * (q0 + 1) * (q0 + 1) then true
    else
      let D := 4 * m - 3 * sm
      check2A1Loop m sm D facs ps

def minProdTail : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | 1, p :: _ => p * p
  | k + 1, p :: rest => p * minProdTail k rest
  | _, [] => 0

def dfsPow (go : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool)
    (m sm p : ℕ) (facs : List (ℕ × ℕ × ℕ)) (remTail : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, pe, ps_prev, ps_cur =>
    if m * pe * remTail > M_LIM then true
    else if S3_17 * (sm * ps_cur) ≥ TWO_V3_17 * (m * pe) then true
    else
      go (m * pe) (sm * ps_cur) ((p, ps_cur, ps_prev) :: facs) &&
      dfsPow go m sm p facs remTail fuel (pe * p) ps_cur (ps_cur * p + 1)

def dfsLoop (go : ℕ → ℕ → List (ℕ × ℕ × ℕ) → List ℕ → Bool)
    (m sm minMore : ℕ) (facs : List (ℕ × ℕ × ℕ)) : List ℕ → Bool
  | [] => false
  | p :: rest =>
    let rem := M_LIM / m
    if minProdTail minMore (p :: rest) > rem then true
    else
      let (num, den, cnt) := maxAbGo rem 1 1 1 0 (p :: rest)
      if den > 0 && (cnt < minMore || 3 * sm * num ≤ 4 * m * den) then true
      else
        let remTail := minProdTail (minMore - 1) rest
        dfsPow (fun m' sm' f' => go m' sm' f' rest) m sm p facs remTail 40 p 1 (p + 1) &&
        dfsLoop go m sm minMore facs rest

def dfs : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | d + 1, k, m, sm, facs, ps =>
    let ok1 :=
      if k ≥ 4 then
        match ps with
        | [] => false
        | p0 :: _ => check1Prime m sm p0 facs
      else true
    let ok2 :=
      if k ≥ 3 then check2Prime m sm facs ps else true
    let minMore := if 5 > k + 3 then 5 - k else 3
    ok1 && ok2 && dfsLoop (fun m' sm' f' r => dfs d (k + 1) m' sm' f' r) m sm minMore facs ps

/- ## Section 4: Soundness invariants and proofs -/

def FacOk (m sm : ℕ) (facs : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ e ∈ facs, 1 < e.1 ∧ 0 < e.2.1 ∧ e.1 ∣ m ∧ sigma 1 (m / e.1) * e.2.1 = sm * e.2.2

lemma facOk_extend {m p a : ℕ} {facs : List (ℕ × ℕ × ℕ)}
    (hp : p.Prime) (ha : 1 ≤ a) (hcop : Nat.Coprime m p)
    (hf : FacOk m (sigma 1 m) facs) :
    FacOk (m * p ^ a) (sigma 1 m * powSum p a) ((p, powSum p a, powSum p (a - 1)) :: facs) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | hmem
  · refine ⟨hp.one_lt, powSum_pos p a, dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m, ?_⟩
    have hdiv : m * p ^ a / p = m * p ^ (a - 1) := by
      have hpa : p ^ a = p ^ (a - 1) * p := by
        rw [← pow_succ, Nat.sub_add_cancel ha]
      rw [hpa, ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
    rw [hdiv, sigma_mul_coprime (hcop.pow_right _), ← powSum_eq_sigma hp]
    ring
  · obtain ⟨hp1, hps_pos, hdvd, hsig⟩ := hf e hmem
    refine ⟨hp1, hps_pos, dvd_mul_of_dvd_left hdvd _, ?_⟩
    have hdiv : m * p ^ a / e.1 = (m / e.1) * p ^ a :=
      Nat.mul_div_right_comm hdvd (p ^ a)
    have hcop_div : Nat.Coprime (m / e.1) (p ^ a) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd)).pow_right a
    rw [hdiv, sigma_mul_coprime hcop_div, ← powSum_eq_sigma hp]
    calc sigma 1 (m / e.1) * powSum p a * e.2.1
        = (sigma 1 (m / e.1) * e.2.1) * powSum p a := by ring
      _ = (sigma 1 m * e.2.2) * powSum p a := by rw [hsig]
      _ = sigma 1 m * powSum p a * e.2.2 := by ring

lemma checkPrimFactors_sound {a3 m q eq : ℕ} {facs : List (ℕ × ℕ × ℕ)}
    (hq : q.Prime) (hm : 0 < m)
    (hcop3 : Nat.Coprime 3 m) (hcopq : Nat.Coprime (3 ^ a3 * m) q)
    (hprim : ∀ d ∈ (3 ^ a3 * m * q ^ eq).properDivisors, d.Deficient)
    (hf : FacOk m (sigma 1 m) facs)
    (hchk : checkPrimFactors (3 ^ a3) (powSum 3 a3) m (sigma 1 m) (powSum q eq) (q ^ eq) facs = true) :
    False := by
  induction facs with
  | nil => simp [checkPrimFactors] at hchk
  | cons e rest ih =>
    simp only [checkPrimFactors] at hchk
    split_ifs at hchk with hge
    · obtain ⟨hp1, hps_pos, hdvd, hsig⟩ := hf e (List.mem_cons_self ..)
      set n := 3 ^ a3 * m * q ^ eq
      set d := 3 ^ a3 * (m / e.1) * q ^ eq
      have hn_pos : 0 < n := Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) a3) hm) (pow_pos hq.pos eq)
      have hd_mul : d * e.1 = n := by
        dsimp [d, n]
        calc 3 ^ a3 * (m / e.1) * q ^ eq * e.1
            = 3 ^ a3 * (m / e.1 * e.1) * q ^ eq := by ring
          _ = 3 ^ a3 * m * q ^ eq := by rw [Nat.div_mul_cancel hdvd]
      have hd_lt : d < n := by
        have hd_pos : 0 < d := by
          have : 0 < m / e.1 := Nat.div_pos (Nat.le_of_dvd hm hdvd) (by omega)
          exact Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) a3) this) (pow_pos hq.pos eq)
        rw [← hd_mul]
        calc d = d * 1 := (mul_one d).symm
          _ < d * e.1 := Nat.mul_lt_mul_of_pos_left hp1 hd_pos
      have hd_def : sigma 1 d < 2 * d :=
        deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨⟨e.1, hd_mul.symm⟩, hd_lt⟩))
      have hcop3_d : Nat.Coprime (3 ^ a3) (m / e.1) :=
        (hcop3.pow_left a3).coprime_dvd_right (Nat.div_dvd_of_dvd hdvd)
      have hcopq_d : Nat.Coprime (3 ^ a3 * (m / e.1)) (q ^ eq) := by
        have hdvd3 : 3 ^ a3 * (m / e.1) ∣ 3 ^ a3 * m :=
          mul_dvd_mul_left (3 ^ a3) (Nat.div_dvd_of_dvd hdvd)
        exact (hcopq.coprime_dvd_left hdvd3).pow_right eq
      have hsig_d : sigma 1 d = powSum 3 a3 * sigma 1 (m / e.1) * powSum q eq := by
        dsimp [d]
        rw [sigma_mul_coprime hcopq_d, sigma_mul_coprime hcop3_d,
            ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma hq]
      have hlt_mul : sigma 1 d * (e.2.1 * e.1) < (2 * d) * (e.2.1 * e.1) :=
        Nat.mul_lt_mul_of_pos_right hd_def (Nat.mul_pos hps_pos (by omega))
      have hlhs : sigma 1 d * (e.2.1 * e.1) =
          powSum 3 a3 * sigma 1 m * e.2.2 * e.1 * powSum q eq := by
        rw [hsig_d]
        calc powSum 3 a3 * sigma 1 (m / e.1) * powSum q eq * (e.2.1 * e.1)
            = powSum 3 a3 * (sigma 1 (m / e.1) * e.2.1) * e.1 * powSum q eq := by ring
          _ = powSum 3 a3 * (sigma 1 m * e.2.2) * e.1 * powSum q eq := by rw [hsig]
          _ = powSum 3 a3 * sigma 1 m * e.2.2 * e.1 * powSum q eq := by ring
      have hrhs : (2 * d) * (e.2.1 * e.1) = 2 * 3 ^ a3 * m * e.2.1 * q ^ eq := by
        calc (2 * d) * (e.2.1 * e.1) = 2 * (d * e.1) * e.2.1 := by ring
          _ = 2 * n * e.2.1 := by rw [hd_mul]
          _ = 2 * 3 ^ a3 * m * e.2.1 * q ^ eq := by dsimp [n]; ring
      rw [hlhs, hrhs] at hlt_mul
      exact not_lt.mpr hge hlt_mul
    · exact ih (fun x hx => hf x (List.mem_cons_of_mem e hx)) hchk

lemma checkEqLoop_sound {a3 m q eq : ℕ} {facs : List (ℕ × ℕ × ℕ)}
    (ha3 : 1 ≤ a3) (hq : q.Prime) (hm : 0 < m)
    (hcop3 : Nat.Coprime 3 m) (hcopq : Nat.Coprime (3 ^ a3 * m) q)
    (hsize : 3 ^ a3 * m * q ^ eq < LIMIT)
    (hab : 2 * (3 ^ a3 * m * q ^ eq) < powSum 3 a3 * sigma 1 m * powSum q eq)
    (hprim : ∀ d ∈ (3 ^ a3 * m * q ^ eq).properDivisors, d.Deficient)
    (hf : FacOk m (sigma 1 m) facs) :
    ∀ (fuel e : ℕ), 2 ≤ e → e ≤ eq →
      checkEqLoop (3 ^ a3) (powSum 3 a3) (3 ^ (a3 - 1)) (powSum 3 (a3 - 1)) m (sigma 1 m) q facs
        fuel (q ^ e) (powSum q e) = true →
      3 ^ a3 * m * q ^ eq = SOL1 ∨ 3 ^ a3 * m * q ^ eq = SOL2
  | 0, _, _, _, hchk => by simp [checkEqLoop] at hchk
  | fuel + 1, e, he2, heq, hchk => by
    simp only [checkEqLoop] at hchk
    split_ifs at hchk with hlim hgt hdiv3 hfac
    · exfalso
      have hpow : q ^ e ≤ q ^ eq := Nat.pow_le_pow_right hq.pos heq
      have hmul : 3 ^ a3 * m * q ^ e ≤ 3 ^ a3 * m * q ^ eq := Nat.mul_le_mul_left _ hpow
      omega
    · exfalso
      have he_eq : e = eq := by
        by_contra hne
        have hlt_e : e < eq := lt_of_le_of_ne heq hne
        set d := 3 ^ a3 * m * q ^ e
        have hd_dvd : d ∣ 3 ^ a3 * m * q ^ eq :=
          mul_dvd_mul_left _ (Nat.pow_dvd_pow q heq)
        have hd_lt : d < 3 ^ a3 * m * q ^ eq :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hlt_e)
            (Nat.mul_pos (pow_pos (by omega) a3) hm)
        have hd_def : sigma 1 d < 2 * d :=
          deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
        have hsig_d : sigma 1 d = powSum 3 a3 * sigma 1 m * powSum q e := by
          dsimp [d]
          rw [sigma_mul_coprime (hcopq.pow_right e), sigma_mul_coprime (hcop3.pow_left a3),
              ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma hq]
        have heq_d : 2 * d = 2 * 3 ^ a3 * m * q ^ e := by dsimp [d]; ring
        linarith only [hd_def, hsig_d, heq_d, hgt]
      subst he_eq
      set d3 := 3 ^ (a3 - 1) * m * q ^ e
      have hd3_mul : d3 * 3 = 3 ^ a3 * m * q ^ e := by
        dsimp [d3]
        have h3a : 3 ^ (a3 - 1) * 3 = 3 ^ a3 := by
          rw [← pow_succ, Nat.sub_add_cancel ha3]
        calc 3 ^ (a3 - 1) * m * q ^ e * 3
            = (3 ^ (a3 - 1) * 3) * m * q ^ e := by ring
          _ = 3 ^ a3 * m * q ^ e := by rw [h3a]
      have hd3_lt : d3 < 3 ^ a3 * m * q ^ e := by
        have hd3_pos : 0 < d3 :=
          Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) hm) (pow_pos hq.pos e)
        rw [← hd3_mul]; omega
      have hd3_def : sigma 1 d3 < 2 * d3 :=
        deficient_sigma_lt (hprim d3 (Nat.mem_properDivisors.mpr ⟨⟨3, hd3_mul.symm⟩, hd3_lt⟩))
      have hcopq_d3 : Nat.Coprime (3 ^ (a3 - 1) * m) (q ^ e) := by
        have hdvd3 : 3 ^ (a3 - 1) * m ∣ 3 ^ a3 * m :=
          mul_dvd_mul_right (Nat.pow_dvd_pow 3 (Nat.sub_le a3 1)) m
        exact (hcopq.coprime_dvd_left hdvd3).pow_right e
      have hsig_d3 : sigma 1 d3 = powSum 3 (a3 - 1) * sigma 1 m * powSum q e := by
        dsimp [d3]
        rw [sigma_mul_coprime hcopq_d3, sigma_mul_coprime (hcop3.pow_left _),
            ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma hq]
      have heq_d3 : 2 * d3 = 2 * 3 ^ (a3 - 1) * m * q ^ e := by dsimp [d3]; ring
      linarith only [hd3_def, hsig_d3, heq_d3, hdiv3]
    · exfalso
      have he_eq : e = eq := by
        by_contra hne
        have hlt_e : e < eq := lt_of_le_of_ne heq hne
        set d := 3 ^ a3 * m * q ^ e
        have hd_dvd : d ∣ 3 ^ a3 * m * q ^ eq := mul_dvd_mul_left _ (Nat.pow_dvd_pow q heq)
        have hd_lt : d < 3 ^ a3 * m * q ^ eq :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hlt_e)
            (Nat.mul_pos (pow_pos (by omega) a3) hm)
        have hd_def : sigma 1 d < 2 * d :=
          deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
        have hsig_d : sigma 1 d = powSum 3 a3 * sigma 1 m * powSum q e := by
          dsimp [d]
          rw [sigma_mul_coprime (hcopq.pow_right e), sigma_mul_coprime (hcop3.pow_left a3),
              ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma hq]
        have heq_d : 2 * d = 2 * 3 ^ a3 * m * q ^ e := by dsimp [d]; ring
        linarith only [hd_def, hsig_d, heq_d, hgt]
      subst he_eq
      exact checkPrimFactors_sound hq hm hcop3 hcopq hprim hf hfac
    · have he_eq : e = eq := by
        by_contra hne
        have hlt_e : e < eq := lt_of_le_of_ne heq hne
        set d := 3 ^ a3 * m * q ^ e
        have hd_dvd : d ∣ 3 ^ a3 * m * q ^ eq := mul_dvd_mul_left _ (Nat.pow_dvd_pow q heq)
        have hd_lt : d < 3 ^ a3 * m * q ^ eq :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hlt_e)
            (Nat.mul_pos (pow_pos (by omega) a3) hm)
        have hd_def : sigma 1 d < 2 * d :=
          deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
        have hsig_d : sigma 1 d = powSum 3 a3 * sigma 1 m * powSum q e := by
          dsimp [d]
          rw [sigma_mul_coprime (hcopq.pow_right e), sigma_mul_coprime (hcop3.pow_left a3),
              ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma hq]
        have heq_d : 2 * d = 2 * 3 ^ a3 * m * q ^ e := by dsimp [d]; ring
        linarith only [hd_def, hsig_d, heq_d, hgt]
      subst he_eq
      simpa only [Bool.or_eq_true, beq_iff_eq] using hchk
    · have he_lt : e < eq := by
        by_contra hge
        have he_eq : e = eq := by omega
        subst he_eq
        have heq_n : 2 * (3 ^ a3 * m * q ^ e) = 2 * 3 ^ a3 * m * q ^ e := by ring
        rw [heq_n] at hab
        omega
      have hchk' : checkEqLoop (3 ^ a3) (powSum 3 a3) (3 ^ (a3 - 1)) (powSum 3 (a3 - 1))
          m (sigma 1 m) q facs fuel (q ^ (e + 1)) (powSum q (e + 1)) = true := by
        rw [pow_succ, powSum]
        exact hchk
      exact checkEqLoop_sound ha3 hq hm hcop3 hcopq hsize hab hprim hf fuel (e + 1)
        (by omega) he_lt hchk'

lemma unique_q_bounds {v3 s3 m sm q eq : ℕ}
    (hq : q.Prime) (heq : 2 ≤ eq)
    (hdef_m : s3 * sm < 2 * v3 * m)
    (hab : 2 * (v3 * m * q ^ eq) < s3 * sm * powSum q eq)
    (hdef_prev : s3 * sm * powSum q (eq - 1) < 2 * (v3 * m * q ^ (eq - 1))) :
    (2 * v3 * m - s3 * sm) * q < 2 * v3 * m ∧
    2 * v3 * m < (2 * v3 * m - s3 * sm) * (q + 1) := by
  set D := 2 * v3 * m - s3 * sm
  have hsum : s3 * sm + D = 2 * v3 * m := by omega
  have h1 : D * q < 2 * v3 * m := by
    have hps := powSum_mul_pred_lt hq.one_lt eq
    have hmul : (2 * v3 * m * (q - 1)) * q ^ eq < (s3 * sm * q) * q ^ eq := by
      have ha1 := Nat.mul_lt_mul_of_pos_right hab (by have := hq.one_lt; omega : 0 < q - 1)
      have ha2 : s3 * sm * powSum q eq * (q - 1) < s3 * sm * (q ^ eq * q) := by
        have hpos : 0 < s3 * sm := by
          by_contra h0
          have : s3 * sm = 0 := by omega
          rw [this, zero_mul] at hab; omega
        rw [mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left hps hpos
      have he1 : 2 * (v3 * m * q ^ eq) * (q - 1) = (2 * v3 * m * (q - 1)) * q ^ eq := by ring
      have he2 : s3 * sm * (q ^ eq * q) = (s3 * sm * q) * q ^ eq := by ring
      linarith only [ha1, ha2, he1, he2]
    have hcore : 2 * v3 * m * (q - 1) < s3 * sm * q := Nat.lt_of_mul_lt_mul_right hmul
    set q1 := q - 1
    have hq_eq : q = q1 + 1 := by have := hq.pos; omega
    rw [hq_eq] at hcore ⊢
    have hm1 : (s3 * sm + D) * (q1 + 1) = 2 * v3 * m * (q1 + 1) := congrArg (· * (q1 + 1)) hsum
    have hex1 : (s3 * sm + D) * (q1 + 1) = s3 * sm * (q1 + 1) + D * (q1 + 1) := by ring
    have hex2 : 2 * v3 * m * (q1 + 1) = 2 * v3 * m * q1 + 2 * v3 * m := by ring
    omega
  have h2 : 2 * v3 * m < D * (q + 1) := by
    have hrat := powSum_prev_ratio (p := q) heq
    have hmul1 : (s3 * sm * (q + 1)) * q ^ (eq - 1) < (2 * v3 * m * q) * q ^ (eq - 1) := by
      have ha1 := Nat.mul_lt_mul_of_pos_right hdef_prev hq.pos
      have ha2 : s3 * sm * ((q + 1) * q ^ (eq - 1)) ≤ s3 * sm * (powSum q (eq - 1) * q) :=
        Nat.mul_le_mul_left _ hrat
      have he1 : (s3 * sm * (q + 1)) * q ^ (eq - 1) = s3 * sm * ((q + 1) * q ^ (eq - 1)) := by ring
      have he2 : s3 * sm * (powSum q (eq - 1) * q) = s3 * sm * powSum q (eq - 1) * q := by ring
      have he3 : 2 * (v3 * m * q ^ (eq - 1)) * q = (2 * v3 * m * q) * q ^ (eq - 1) := by ring
      linarith only [ha1, ha2, he1, he2, he3]
    have hcore : s3 * sm * (q + 1) < 2 * v3 * m * q := Nat.lt_of_mul_lt_mul_right hmul1
    have hm1 : (s3 * sm + D) * (q + 1) = 2 * v3 * m * (q + 1) := congrArg (· * (q + 1)) hsum
    have hex1 : (s3 * sm + D) * (q + 1) = s3 * sm * (q + 1) + D * (q + 1) := by ring
    have hex2 : 2 * v3 * m * (q + 1) = 2 * v3 * m * q + 2 * v3 * m := by ring
    omega
  exact ⟨h1, h2⟩

lemma checkOneA3_sound {a3 m q eq pmin : ℕ} {facs : List (ℕ × ℕ × ℕ)}
    (ha3 : 1 ≤ a3) (hq : q.Prime) (heq : 2 ≤ eq) (hm : 0 < m)
    (hpmin6 : 6 ≤ pmin) (hpmin_le : pmin ≤ q)
    (hcop3 : Nat.Coprime 3 m) (hcopq : Nat.Coprime (3 ^ a3 * m) q)
    (hsize : 3 ^ a3 * m * q ^ eq < LIMIT)
    (hab : 2 * (3 ^ a3 * m * q ^ eq) < powSum 3 a3 * sigma 1 m * powSum q eq)
    (hprim : ∀ d ∈ (3 ^ a3 * m * q ^ eq).properDivisors, d.Deficient)
    (hf : FacOk m (sigma 1 m) facs)
    (hchk : checkOneA3 (3 ^ a3) (powSum 3 a3) (3 ^ (a3 - 1)) (powSum 3 (a3 - 1))
      m (sigma 1 m) pmin facs = true) :
    3 ^ a3 * m * q ^ eq = SOL1 ∨ 3 ^ a3 * m * q ^ eq = SOL2 := by
  have hdef_m : powSum 3 a3 * sigma 1 m < 2 * 3 ^ a3 * m := by
    set d := 3 ^ a3 * m
    have hd_lt : d < 3 ^ a3 * m * q ^ eq := by
      have hq1 : 1 < q ^ eq := one_lt_pow₀ hq.one_lt (by omega)
      calc d = d * 1 := (mul_one d).symm
        _ < d * q ^ eq := Nat.mul_lt_mul_of_pos_left hq1 (Nat.mul_pos (pow_pos (by omega) a3) hm)
    have hd_def := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨⟨q ^ eq, rfl⟩, hd_lt⟩))
    have hsig_d : sigma 1 d = powSum 3 a3 * sigma 1 m := by
      dsimp [d]; rw [sigma_mul_coprime (hcop3.pow_left a3), ← powSum_eq_sigma Nat.prime_three]
    have heq_d : 2 * d = 2 * 3 ^ a3 * m := by dsimp [d]; ring
    linarith only [hd_def, hsig_d, heq_d]
  have hdef_prev : powSum 3 a3 * sigma 1 m * powSum q (eq - 1) <
      2 * (3 ^ a3 * m * q ^ (eq - 1)) := by
    set d := 3 ^ a3 * m * q ^ (eq - 1)
    have hd_dvd : d ∣ 3 ^ a3 * m * q ^ eq := mul_dvd_mul_left _ (Nat.pow_dvd_pow q (Nat.sub_le eq 1))
    have hd_lt : d < 3 ^ a3 * m * q ^ eq :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt (by omega))
        (Nat.mul_pos (pow_pos (by omega) a3) hm)
    have hd_def := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
    have hsig_d : sigma 1 d = powSum 3 a3 * sigma 1 m * powSum q (eq - 1) := by
      dsimp [d]
      rw [sigma_mul_coprime (hcopq.pow_right _), sigma_mul_coprime (hcop3.pow_left a3),
          ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma hq]
    linarith only [hd_def, hsig_d]
  have hq2_le : q * q ≤ q ^ eq := by
    calc q * q = q ^ 2 := (sq q).symm
      _ ≤ q ^ eq := Nat.pow_le_pow_right hq.pos heq
  have hlim_q2 : 3 ^ a3 * m * q * q < LIMIT := by
    have : 3 ^ a3 * m * q * q ≤ 3 ^ a3 * m * q ^ eq := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ hq2_le
    omega
  have hlim_pmin : 3 ^ a3 * m * pmin * pmin < LIMIT := by
    have : pmin * pmin ≤ q * q := Nat.mul_le_mul hpmin_le hpmin_le
    have : 3 ^ a3 * m * pmin * pmin ≤ 3 ^ a3 * m * q * q := by
      calc 3 ^ a3 * m * pmin * pmin = (3 ^ a3 * m) * (pmin * pmin) := by ring
        _ ≤ (3 ^ a3 * m) * (q * q) := Nat.mul_le_mul_left _ this
        _ = 3 ^ a3 * m * q * q := by ring
    omega
  obtain ⟨hDq_lt, hDq_gt⟩ := unique_q_bounds hq heq hdef_m hab hdef_prev
  set D := 2 * 3 ^ a3 * m - powSum 3 a3 * sigma 1 m
  have hD_pos : 0 < D := by omega
  have hmod_ne : (2 * 3 ^ a3 * m) % D ≠ 0 := by
    intro hmod0
    have hdiv_eq : D * ((2 * 3 ^ a3 * m) / D) = 2 * 3 ^ a3 * m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod0)
    set k := (2 * 3 ^ a3 * m) / D
    have hk_gt : q < k := by
      have : D * q < D * k := by linarith only [hDq_lt, hdiv_eq]
      exact Nat.lt_of_mul_lt_mul_left this
    have hk_lt : k < q + 1 := by
      have : D * k < D * (q + 1) := by linarith only [hDq_gt, hdiv_eq]
      exact Nat.lt_of_mul_lt_mul_left this
    omega
  have hq_eq : (2 * 3 ^ a3 * m) / D = q := by
    have hdm := Nat.div_add_mod (2 * 3 ^ a3 * m) D
    have hmlt := Nat.mod_lt (2 * 3 ^ a3 * m) hD_pos
    set k := (2 * 3 ^ a3 * m) / D
    have hk_ge : q ≤ k := by
      by_contra hlt; push Not at hlt
      have : D * (k + 1) ≤ D * q := Nat.mul_le_mul_left D hlt
      have : D * k + (2 * 3 ^ a3 * m) % D < D * (k + 1) := by rw [mul_add, mul_one]; omega
      omega
    have hk_le : k ≤ q := by
      by_contra hgt; push Not at hgt
      have : D * (q + 1) ≤ D * k := Nat.mul_le_mul_left D hgt
      omega
    omega
  have hnot_comp : ¬ (q % 2 = 0 ∨ q % 3 = 0 ∨ q % 5 = 0 ∨ (29 < q ∧ q % 29 = 0)) := by
    rintro (h2 | h3 | h5 | ⟨h29lt, h29⟩)
    · rcases hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
    · rcases hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega
    · rcases hq.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h5) with h | h <;> omega
    · rcases hq.eq_one_or_self_of_dvd 29 (Nat.dvd_of_mod_eq_zero h29) with h | h <;> omega
  unfold checkOneA3 at hchk
  have h1 : ¬ (3 ^ a3 * m * pmin * pmin ≥ LIMIT) := by omega
  have h2 : ¬ (2 * 3 ^ a3 * m ≤ powSum 3 a3 * sigma 1 m) := by omega
  have h3 : ((2 * 3 ^ a3 * m) % D == 0) = false := beq_false_of_ne hmod_ne
  simp only [h1, h2, ↓reduceIte] at hchk
  change (if (2 * 3 ^ a3 * m) % D == 0 then true else _) = true at hchk
  rw [h3] at hchk
  have hq_eq' : 2 * 3 ^ a3 * m / (2 * 3 ^ a3 * m - powSum 3 a3 * sigma 1 m) = q := hq_eq
  simp only [Bool.false_eq_true, ↓reduceIte, hq_eq'] at hchk
  have h4 : (decide (q < pmin) || decide (3 ^ a3 * m * q * q ≥ LIMIT)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have h5 : ((q % 2 == 0) || (q % 3 == 0) || (q % 5 == 0) || (decide (29 < q) && (q % 29 == 0))) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    tauto
  rw [h4] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  rw [h5] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hq2_eq : q * q = q ^ 2 := by ring
  have hps2_eq : q ^ 2 + q + 1 = powSum q 2 := by simp [powSum]; ring
  rw [hq2_eq, hps2_eq] at hchk
  exact checkEqLoop_sound ha3 hq hm hcop3 hcopq hsize hab hprim hf 40 2 le_rfl heq hchk

lemma check1Prime_sound {a3 m q eq pmin : ℕ} {facs : List (ℕ × ℕ × ℕ)}
    (ha3_lo : 17 ≤ a3) (ha3_hi : a3 < 20) (hq : q.Prime) (heq : 2 ≤ eq) (hm : 0 < m)
    (hpmin6 : 6 ≤ pmin) (hpmin_le : pmin ≤ q)
    (hcop3 : Nat.Coprime 3 m) (hcopq : Nat.Coprime (3 ^ a3 * m) q)
    (hsize : 3 ^ a3 * m * q ^ eq < LIMIT)
    (hab : 2 * (3 ^ a3 * m * q ^ eq) < powSum 3 a3 * sigma 1 m * powSum q eq)
    (hprim : ∀ d ∈ (3 ^ a3 * m * q ^ eq).properDivisors, d.Deficient)
    (hf : FacOk m (sigma 1 m) facs)
    (hchk : check1Prime m (sigma 1 m) pmin facs = true) :
    3 ^ a3 * m * q ^ eq = SOL1 ∨ 3 ^ a3 * m * q ^ eq = SOL2 := by
  have hdisj_a3 : a3 = 17 ∨ a3 = 18 ∨ a3 = 19 := by omega
  have hpass_all :
      checkOneA3 V3_17 S3_17 V3_16 S3_16 m (sigma 1 m) pmin facs = true ∧
      checkOneA3 V3_18 S3_18 V3_17 S3_17 m (sigma 1 m) pmin facs = true ∧
      checkOneA3 V3_19 S3_19 V3_18 S3_18 m (sigma 1 m) pmin facs = true := by
    unfold check1Prime at hchk
    by_cases hgt : 4 * m > 3 * sigma 1 m
    · simp only [hgt, ↓reduceIte] at hchk
      set D := 4 * m - 3 * sigma 1 m
      have hDq : D * q < 4 * m := by
        have h32 := s3_lt_three_halves a3
        have hps := powSum_mul_pred_lt hq.one_lt eq
        have hmul : (4 * m * (q - 1)) * (3 ^ a3 * q ^ eq) < (3 * sigma 1 m * q) * (3 ^ a3 * q ^ eq) := by
          have ha1 := Nat.mul_lt_mul_of_pos_right hab (by have := hq.one_lt; omega : 0 < q - 1)
          have ha1' := Nat.mul_lt_mul_of_pos_left ha1 (by omega : 0 < 2)
          have hpos_sm : 0 < sigma 1 m := by
            by_contra h0; have : sigma 1 m = 0 := by omega
            rw [this, mul_zero, zero_mul] at hab; omega
          have hstep1 : 2 * powSum 3 a3 * (sigma 1 m * (powSum q eq * (q - 1))) <
              (3 * 3 ^ a3) * (sigma 1 m * (q ^ eq * q)) :=
            Nat.mul_lt_mul'' h32 (Nat.mul_lt_mul_of_pos_left hps hpos_sm)
          have he1 : 2 * (2 * (3 ^ a3 * m * q ^ eq) * (q - 1)) = (4 * m * (q - 1)) * (3 ^ a3 * q ^ eq) := by ring
          have he2 : 2 * (powSum 3 a3 * sigma 1 m * powSum q eq * (q - 1)) =
              2 * powSum 3 a3 * (sigma 1 m * (powSum q eq * (q - 1))) := by ring
          have he3 : (3 * 3 ^ a3) * (sigma 1 m * (q ^ eq * q)) = (3 * sigma 1 m * q) * (3 ^ a3 * q ^ eq) := by ring
          linarith only [ha1', hstep1, he1, he2, he3]
        have hcore : 4 * m * (q - 1) < 3 * sigma 1 m * q := Nat.lt_of_mul_lt_mul_right hmul
        set q1 := q - 1
        have hq_eq : q = q1 + 1 := by have := hq.pos; omega
        have hsum : 3 * sigma 1 m + D = 4 * m := by omega
        rw [hq_eq] at hcore ⊢
        have hm1 : (3 * sigma 1 m + D) * (q1 + 1) = 4 * m * (q1 + 1) := congrArg (· * (q1 + 1)) hsum
        have hex1 : (3 * sigma 1 m + D) * (q1 + 1) = 3 * sigma 1 m * (q1 + 1) + D * (q1 + 1) := by ring
        have hex2 : 4 * m * (q1 + 1) = 4 * m * q1 + 4 * m := by ring
        omega
      have hDp_lt : ¬ (D * pmin ≥ 4 * m) := by
        have := Nat.mul_le_mul_left D hpmin_le; omega
      simp only [hDp_lt, ↓reduceIte] at hchk
      -- Prove m * q_lo * q_lo <= M_LIM
      set K := D + sigma 1 m / V3_17 + 1
      set q_lo := 4 * m / K
      have hq_lo_le : q_lo ≤ q := by
        have hdef_m : powSum 3 a3 * sigma 1 m < 2 * 3 ^ a3 * m := by
          set d := 3 ^ a3 * m
          have hd_lt : d < 3 ^ a3 * m * q ^ eq := by
            have hq1 : 1 < q ^ eq := one_lt_pow₀ hq.one_lt (by omega)
            calc d = d * 1 := (mul_one d).symm
              _ < d * q ^ eq := Nat.mul_lt_mul_of_pos_left hq1 (Nat.mul_pos (pow_pos (by omega) a3) hm)
          have hd_def := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨⟨q ^ eq, rfl⟩, hd_lt⟩))
          have hsig_d : sigma 1 d = powSum 3 a3 * sigma 1 m := by
            dsimp [d]; rw [sigma_mul_coprime (hcop3.pow_left a3), ← powSum_eq_sigma Nat.prime_three]
          have heq_d : 2 * d = 2 * 3 ^ a3 * m := by dsimp [d]; ring
          linarith only [hd_def, hsig_d, heq_d]
        have hdef_prev : powSum 3 a3 * sigma 1 m * powSum q (eq - 1) <
            2 * (3 ^ a3 * m * q ^ (eq - 1)) := by
          set d := 3 ^ a3 * m * q ^ (eq - 1)
          have hd_dvd : d ∣ 3 ^ a3 * m * q ^ eq := mul_dvd_mul_left _ (Nat.pow_dvd_pow q (Nat.sub_le eq 1))
          have hd_lt : d < 3 ^ a3 * m * q ^ eq :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt (by omega))
              (Nat.mul_pos (pow_pos (by omega) a3) hm)
          have hd_def := deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
          have hsig_d : sigma 1 d = powSum 3 a3 * sigma 1 m * powSum q (eq - 1) := by
            dsimp [d]
            rw [sigma_mul_coprime (hcopq.pow_right _), sigma_mul_coprime (hcop3.pow_left a3),
                ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma hq]
          linarith only [hd_def, hsig_d]
        have hDq_gt := (unique_q_bounds hq heq hdef_m hab hdef_prev).2
        have h2s3 := s3_two_eq a3
        have h2Da : 2 * (2 * 3 ^ a3 * m - powSum 3 a3 * sigma 1 m) = D * 3 ^ a3 + sigma 1 m := by
          have hsum : 3 * sigma 1 m + D = 4 * m := by omega
          have hm1 : 2 * (powSum 3 a3 * sigma 1 m) + sigma 1 m = 3 * 3 ^ a3 * sigma 1 m := by
            calc 2 * (powSum 3 a3 * sigma 1 m) + sigma 1 m = (2 * powSum 3 a3 + 1) * sigma 1 m := by ring
              _ = (3 * 3 ^ a3) * sigma 1 m := by rw [h2s3]
              _ = 3 * 3 ^ a3 * sigma 1 m := by ring
          have hm2 : 3 * 3 ^ a3 * sigma 1 m + D * 3 ^ a3 = 4 * 3 ^ a3 * m := by
            have h := congrArg (3 ^ a3 * ·) hsum
            linarith only [h,
              show 3 ^ a3 * (3 * sigma 1 m + D) = 3 * 3 ^ a3 * sigma 1 m + D * 3 ^ a3 by ring,
              show 3 ^ a3 * (4 * m) = 4 * 3 ^ a3 * m by ring]
          have hsub : (2 * 3 ^ a3 * m - powSum 3 a3 * sigma 1 m) + powSum 3 a3 * sigma 1 m = 2 * 3 ^ a3 * m :=
            Nat.sub_add_cancel hdef_m.le
          have h2sub : 2 * (2 * 3 ^ a3 * m - powSum 3 a3 * sigma 1 m) + 2 * (powSum 3 a3 * sigma 1 m) = 4 * 3 ^ a3 * m := by
            have h := congrArg (2 * ·) hsub
            linarith only [h,
              show 2 * ((2 * 3 ^ a3 * m - powSum 3 a3 * sigma 1 m) + powSum 3 a3 * sigma 1 m) =
                2 * (2 * 3 ^ a3 * m - powSum 3 a3 * sigma 1 m) + 2 * (powSum 3 a3 * sigma 1 m) by ring,
              show 2 * (2 * 3 ^ a3 * m) = 4 * 3 ^ a3 * m by ring]
          omega
        have hsm_le : sigma 1 m < (sigma 1 m / V3_17 + 1) * 3 ^ a3 := by
          have hv17 : V3_17 ≤ 3 ^ a3 := Nat.pow_le_pow_right (by omega) ha3_lo
          have hdm := Nat.div_add_mod (sigma 1 m) V3_17
          have hmlt := Nat.mod_lt (sigma 1 m) (by decide : 0 < V3_17)
          have h1 : sigma 1 m < (sigma 1 m / V3_17 + 1) * V3_17 := by
            rw [add_mul, one_mul, mul_comm (sigma 1 m / V3_17) V3_17]; omega
          exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ hv17)
        have hK_gt : 4 * m * 3 ^ a3 < (K * (q + 1)) * 3 ^ a3 := by
          have h1 : 4 * 3 ^ a3 * m < (D * 3 ^ a3 + sigma 1 m) * (q + 1) := by
            have hmul2 := Nat.mul_lt_mul_of_pos_left hDq_gt (by omega : 0 < 2)
            calc 4 * 3 ^ a3 * m = 2 * (2 * 3 ^ a3 * m) := by ring
              _ < 2 * ((2 * 3 ^ a3 * m - powSum 3 a3 * sigma 1 m) * (q + 1)) := hmul2
              _ = (2 * (2 * 3 ^ a3 * m - powSum 3 a3 * sigma 1 m)) * (q + 1) := by ring
              _ = (D * 3 ^ a3 + sigma 1 m) * (q + 1) := by rw [h2Da]
          have h2 : D * 3 ^ a3 + sigma 1 m < K * 3 ^ a3 := by
            dsimp [K]
            have : (D + sigma 1 m / V3_17 + 1) * 3 ^ a3 = D * 3 ^ a3 + (sigma 1 m / V3_17 + 1) * 3 ^ a3 := by ring
            omega
          have h3 := Nat.mul_lt_mul_of_pos_right h2 (by omega : 0 < q + 1)
          have he1 : 4 * m * 3 ^ a3 = 4 * 3 ^ a3 * m := by ring
          have he2 : K * 3 ^ a3 * (q + 1) = (K * (q + 1)) * 3 ^ a3 := by ring
          linarith only [h1, h3, he1, he2]
        have h4m_lt : 4 * m < K * (q + 1) := Nat.lt_of_mul_lt_mul_right hK_gt
        have hK_mul : K * q_lo ≤ 4 * m := Nat.mul_div_le (4 * m) K
        have hlt_q1 : q_lo < q + 1 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hK_mul h4m_lt)
        omega
      have hmlim_ok : ¬ (m * q_lo * q_lo > M_LIM) := by
        have hv17 : V3_17 ≤ 3 ^ a3 := Nat.pow_le_pow_right (by omega) ha3_lo
        have hq2 : q_lo * q_lo ≤ q ^ eq := by
          calc q_lo * q_lo ≤ q * q := Nat.mul_le_mul hq_lo_le hq_lo_le
            _ = q ^ 2 := (sq q).symm
            _ ≤ q ^ eq := Nat.pow_le_pow_right hq.pos heq
        have hprod : V3_17 * (m * q_lo * q_lo) < LIMIT := by
          have : V3_17 * (m * q_lo * q_lo) ≤ 3 ^ a3 * m * q ^ eq := by
            calc V3_17 * (m * q_lo * q_lo)
                = (V3_17 * m) * (q_lo * q_lo) := by ring
              _ ≤ (3 ^ a3 * m) * q ^ eq := Nat.mul_le_mul (Nat.mul_le_mul_right m hv17) hq2
          omega
        have hle : m * q_lo * q_lo ≤ M_LIM := by
          dsimp [M_LIM]
          exact Nat.le_div_iff_mul_le (by decide : 0 < V3_17) |>.mpr (by rw [mul_comm]; omega)
        omega
      simp only [hmlim_ok, ↓reduceIte, Bool.and_eq_true] at hchk
      exact ⟨hchk.1.1, hchk.1.2, hchk.2⟩
    · simp only [hgt, ↓reduceIte, Bool.and_eq_true] at hchk
      exact ⟨hchk.1.1, hchk.1.2, hchk.2⟩
  rcases hdisj_a3 with rfl | rfl | rfl
  · have hc := hpass_all.1
    rw [← s3_vals.1, ← s3_vals.2.1, V3_17, V3_16] at hc
    exact checkOneA3_sound (by omega) hq heq hm hpmin6 hpmin_le hcop3 hcopq hsize hab hprim hf hc
  · have hc := hpass_all.2.1
    rw [← s3_vals.2.1, ← s3_vals.2.2.1, V3_18, V3_17] at hc
    exact checkOneA3_sound (by omega) hq heq hm hpmin6 hpmin_le hcop3 hcopq hsize hab hprim hf hc
  · have hc := hpass_all.2.2
    rw [← s3_vals.2.2.1, ← s3_vals.2.2.2, V3_19, V3_18] at hc
    exact checkOneA3_sound (by omega) hq heq hm hpmin6 hpmin_le hcop3 hcopq hsize hab hprim hf hc

lemma m_size_le_MLIM {a3 m_full : ℕ} (ha3 : 17 ≤ a3) (hsize : 3 ^ a3 * m_full < LIMIT) :
    m_full ≤ M_LIM := by
  have hv17 : V3_17 * m_full ≤ 3 ^ a3 * m_full :=
    Nat.mul_le_mul_right m_full (Nat.pow_le_pow_right (by omega) ha3)
  dsimp [M_LIM]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < V3_17)).mpr (by rw [mul_comm]; omega)

lemma def_S3_17_of_proper {a3 d n : ℕ}
    (ha3 : 17 ≤ a3) (hcop3 : Nat.Coprime 3 d)
    (hdvd : 3 ^ a3 * d ∣ n) (hlt : 3 ^ a3 * d < n)
    (hprim : ∀ x ∈ n.properDivisors, x.Deficient) :
    S3_17 * sigma 1 d < TWO_V3_17 * d := by
  have hdef := deficient_sigma_lt (hprim (3 ^ a3 * d) (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  rw [sigma_mul_coprime (hcop3.pow_left a3), ← powSum_eq_sigma Nat.prime_three] at hdef
  have hs17 := s3_ge_17 ha3
  have hmul : (S3_17 * sigma 1 d) * 3 ^ a3 < (TWO_V3_17 * d) * 3 ^ a3 := by
    have h1 : (S3_17 * 3 ^ a3) * sigma 1 d ≤ (powSum 3 a3 * V3_17) * sigma 1 d :=
      Nat.mul_le_mul_right _ hs17
    have h2 : (powSum 3 a3 * sigma 1 d) * V3_17 < (2 * (3 ^ a3 * d)) * V3_17 :=
      Nat.mul_lt_mul_of_pos_right hdef (by decide : 0 < V3_17)
    have he1 : (S3_17 * sigma 1 d) * 3 ^ a3 = (S3_17 * 3 ^ a3) * sigma 1 d := by ring
    have he2 : (powSum 3 a3 * V3_17) * sigma 1 d = (powSum 3 a3 * sigma 1 d) * V3_17 := by ring
    have he3 : (2 * (3 ^ a3 * d)) * V3_17 = (TWO_V3_17 * d) * 3 ^ a3 := by dsimp [TWO_V3_17]; ring
    linarith only [h1, h2, he1, he2, he3]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma check2A2Pow_sound {a3 m p a q eq : ℕ} {facs : List (ℕ × ℕ × ℕ)}
    (ha3_lo : 17 ≤ a3) (ha3_hi : a3 < 20) (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p + 2 ≤ q) (heq : 2 ≤ eq) (hm : 0 < m)
    (hcop3m : Nat.Coprime 3 m) (hcopmp : Nat.Coprime m p)
    (hcopq : Nat.Coprime (3 ^ a3 * (m * p ^ a)) q)
    (hsize : 3 ^ a3 * (m * p ^ a) * q ^ eq < LIMIT)
    (hab : 2 * (3 ^ a3 * (m * p ^ a) * q ^ eq) <
      powSum 3 a3 * (sigma 1 m * powSum p a) * powSum q eq)
    (hprim : ∀ d ∈ (3 ^ a3 * (m * p ^ a) * q ^ eq).properDivisors, d.Deficient)
    (hf : FacOk m (sigma 1 m) facs) :
    ∀ (fuel e : ℕ), 2 ≤ e → e ≤ a →
      check2A2Pow m (sigma 1 m) p facs fuel (p ^ e) (powSum p (e - 1)) (powSum p e) = true →
      3 ^ a3 * (m * p ^ a) * q ^ eq = SOL1 ∨ 3 ^ a3 * (m * p ^ a) * q ^ eq = SOL2
  | 0, _, _, _, hchk => by simp [check2A2Pow] at hchk
  | fuel + 1, e, he2, hea, hchk => by
    simp only [check2A2Pow] at hchk
    split_ifs at hchk with hlim hdef
    · exfalso
      have hmlim : m * p ^ a * q ^ eq ≤ M_LIM := by
        have : 3 ^ a3 * (m * p ^ a * q ^ eq) < LIMIT := by linarith only [hsize]
        exact m_size_le_MLIM ha3_lo this
      have hpe : p ^ e ≤ p ^ a := Nat.pow_le_pow_right hp.pos hea
      have hq2 : (p + 2) * (p + 2) ≤ q ^ eq := by
        calc (p + 2) * (p + 2) ≤ q * q := Nat.mul_le_mul hpq hpq
          _ = q ^ 2 := (sq q).symm
          _ ≤ q ^ eq := Nat.pow_le_pow_right hq.pos heq
      have hle : m * p ^ e * (p + 2) * (p + 2) ≤ m * p ^ a * q ^ eq := by
        calc m * p ^ e * (p + 2) * (p + 2)
            = (m * p ^ e) * ((p + 2) * (p + 2)) := by ring
          _ ≤ (m * p ^ a) * q ^ eq := Nat.mul_le_mul (Nat.mul_le_mul_left m hpe) hq2
      omega
    · exfalso
      have hcop3p : Nat.Coprime 3 p :=
        Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
      have hcop3mp : Nat.Coprime 3 (m * p ^ e) := hcop3m.mul_right (hcop3p.pow_right e)
      have hdvd : 3 ^ a3 * (m * p ^ e) ∣ 3 ^ a3 * (m * p ^ a) * q ^ eq :=
        dvd_mul_of_dvd_left (mul_dvd_mul_left _ (mul_dvd_mul_left m (Nat.pow_dvd_pow p hea))) _
      have hlt : 3 ^ a3 * (m * p ^ e) < 3 ^ a3 * (m * p ^ a) * q ^ eq := by
        have h1 : 3 ^ a3 * (m * p ^ e) ≤ 3 ^ a3 * (m * p ^ a) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hea))
        have hq1 : 1 < q ^ eq := one_lt_pow₀ hq.one_lt (by omega)
        have hpos : 0 < 3 ^ a3 * (m * p ^ a) :=
          Nat.mul_pos (pow_pos (by omega) a3) (Nat.mul_pos hm (pow_pos hp.pos a))
        calc 3 ^ a3 * (m * p ^ e) ≤ 3 ^ a3 * (m * p ^ a) := h1
          _ = 3 ^ a3 * (m * p ^ a) * 1 := (mul_one _).symm
          _ < 3 ^ a3 * (m * p ^ a) * q ^ eq := Nat.mul_lt_mul_of_pos_left hq1 hpos
      have hlt_def := def_S3_17_of_proper ha3_lo hcop3mp hdvd hlt hprim
      rw [sigma_mul_coprime (hcopmp.pow_right e), ← powSum_eq_sigma hp] at hlt_def
      omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases hea_eq : e = a
      · subst hea_eq
        have hcop3p : Nat.Coprime 3 p :=
          Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
        have hsig_mp : sigma 1 (m * p ^ e) = sigma 1 m * powSum p e := by
          rw [sigma_mul_coprime (hcopmp.pow_right e), ← powSum_eq_sigma hp]
        have hf' := facOk_extend (a := e) hp (by omega) hcopmp hf
        rw [← hsig_mp] at hchk hab hf'
        exact check1Prime_sound ha3_lo ha3_hi hq heq (Nat.mul_pos hm (pow_pos hp.pos e))
          (by omega) hpq (hcop3m.mul_right (hcop3p.pow_right e)) hcopq hsize hab hprim hf' hchk.1
      · have hchk' : check2A2Pow m (sigma 1 m) p facs fuel
            (p ^ (e + 1)) (powSum p e) (powSum p (e + 1)) = true := by
          rw [pow_succ, powSum]
          exact hchk.2
        exact check2A2Pow_sound ha3_lo ha3_hi hp hq hp5 hpq heq hm hcop3m hcopmp hcopq
          hsize hab hprim hf fuel (e + 1) (by omega) (by omega) hchk'

lemma check2A2_sound {a3 m p a q eq : ℕ} {facs : List (ℕ × ℕ × ℕ)}
    (ha3_lo : 17 ≤ a3) (ha3_hi : a3 < 20) (hp : p.Prime) (hq : q.Prime)
    (hpq : p + 2 ≤ q) (ha : 2 ≤ a) (heq : 2 ≤ eq) (hm : 0 < m)
    (hcop3m : Nat.Coprime 3 m) (hcopmp : Nat.Coprime m p)
    (hcopq : Nat.Coprime (3 ^ a3 * (m * p ^ a)) q)
    (hsize : 3 ^ a3 * (m * p ^ a) * q ^ eq < LIMIT)
    (hab : 2 * (3 ^ a3 * (m * p ^ a) * q ^ eq) <
      powSum 3 a3 * (sigma 1 m * powSum p a) * powSum q eq)
    (hprim : ∀ d ∈ (3 ^ a3 * (m * p ^ a) * q ^ eq).properDivisors, d.Deficient)
    (hf : FacOk m (sigma 1 m) facs) :
    ∀ {lo : ℕ} (ps : List ℕ), 5 ≤ lo → lo ≤ p → PrimeCover lo 1367 ps →
      check2A2 m (sigma 1 m) facs ps = true →
      3 ^ a3 * (m * p ^ a) * q ^ eq = SOL1 ∨ 3 ^ a3 * (m * p ^ a) * q ^ eq = SOL2
  | _, [], _, _, _, hchk => by simp [check2A2] at hchk
  | lo, p0 :: rest, hlo5, hlop, hcov, hchk => by
    have hp0_le_p : p0 ≤ p := primeCover_head_le hcov hp hlop
    have hp0_ge5 : 5 ≤ p0 := le_trans hlo5 (hcov.2.1 p0 (List.mem_cons_self ..)).1
    simp only [check2A2] at hchk
    split_ifs at hchk with hlim hab_kill
    · exfalso
      have hmlim : m * p ^ a * q ^ eq ≤ M_LIM :=
        m_size_le_MLIM ha3_lo (by linarith only [hsize])
      have hp2 : p0 * p0 ≤ p ^ a := by
        calc p0 * p0 ≤ p * p := Nat.mul_le_mul hp0_le_p hp0_le_p
          _ = p ^ 2 := (sq p).symm
          _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
      have hq2 : (p0 + 2) * (p0 + 2) ≤ q ^ eq := by
        have hqge : p0 + 2 ≤ q := by omega
        calc (p0 + 2) * (p0 + 2) ≤ q * q := Nat.mul_le_mul hqge hqge
          _ = q ^ 2 := (sq q).symm
          _ ≤ q ^ eq := Nat.pow_le_pow_right hq.pos heq
      have hle : m * p0 * p0 * (p0 + 2) * (p0 + 2) ≤ m * p ^ a * q ^ eq := by
        calc m * p0 * p0 * (p0 + 2) * (p0 + 2)
            = m * (p0 * p0) * ((p0 + 2) * (p0 + 2)) := by ring
          _ ≤ m * p ^ a * q ^ eq := Nat.mul_le_mul (Nat.mul_le_mul_left m hp2) hq2
      omega
    · exfalso
      have h32 := s3_lt_three_halves a3
      have hpp := powSum_mul_pred_lt hp.one_lt a
      have hpq' := powSum_mul_pred_lt hq.one_lt eq
      have hrat_p : p * (p0 - 1) ≤ (p - 1) * p0 := by
        have h1 : p * (p0 - 1) + p = p * p0 := by
          calc p * (p0 - 1) + p = p * (p0 - 1 + 1) := by ring
            _ = p * p0 := by rw [Nat.sub_add_cancel (by omega)]
        have h2 : (p - 1) * p0 + p0 = p * p0 := by
          calc (p - 1) * p0 + p0 = (p - 1 + 1) * p0 := by ring
            _ = p * p0 := by rw [Nat.sub_add_cancel (by omega)]
        omega
      have hrat_q : q * (p0 + 1) ≤ (q - 1) * (p0 + 2) := by
        have hqge : p0 + 2 ≤ q := by omega
        have h1 : (q - 1) * (p0 + 2) + (p0 + 2) = q * (p0 + 2) := by
          calc (q - 1) * (p0 + 2) + (p0 + 2) = (q - 1 + 1) * (p0 + 2) := by ring
            _ = q * (p0 + 2) := by rw [Nat.sub_add_cancel (by omega)]
        have h2 : q * (p0 + 2) = q * (p0 + 1) + q := by ring
        omega
      have hmul_ab : 4 * m * (p - 1) * (q - 1) < 3 * sigma 1 m * p * q := by
        have hsm_pos : 0 < sigma 1 m := by
          by_contra h0; have : sigma 1 m = 0 := by omega
          rw [this, zero_mul, mul_zero, zero_mul] at hab; omega
        have hstep1 : (powSum p a * (p - 1)) * (powSum q eq * (q - 1)) < (p ^ a * p) * (q ^ eq * q) :=
          Nat.mul_lt_mul'' hpp hpq'
        have hstep2 : (2 * powSum 3 a3) * (sigma 1 m * ((powSum p a * (p - 1)) * (powSum q eq * (q - 1)))) <
            (3 * 3 ^ a3) * (sigma 1 m * ((p ^ a * p) * (q ^ eq * q))) :=
          Nat.mul_lt_mul'' h32 (Nat.mul_lt_mul_of_pos_left hstep1 hsm_pos)
        have ha1 := Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos (by omega : 0 < p - 1) (by omega : 0 < q - 1))
        have ha2 := Nat.mul_lt_mul_of_pos_left ha1 (by omega : 0 < 2)
        have hfull : (4 * m * (p - 1) * (q - 1)) * (3 ^ a3 * p ^ a * q ^ eq) <
            (3 * sigma 1 m * p * q) * (3 ^ a3 * p ^ a * q ^ eq) := by
          have he1 : 2 * (2 * (3 ^ a3 * (m * p ^ a) * q ^ eq) * ((p - 1) * (q - 1))) =
              (4 * m * (p - 1) * (q - 1)) * (3 ^ a3 * p ^ a * q ^ eq) := by ring
          have he2 : 2 * (powSum 3 a3 * (sigma 1 m * powSum p a) * powSum q eq * ((p - 1) * (q - 1))) =
              (2 * powSum 3 a3) * (sigma 1 m * ((powSum p a * (p - 1)) * (powSum q eq * (q - 1)))) := by ring
          have he3 : (3 * 3 ^ a3) * (sigma 1 m * ((p ^ a * p) * (q ^ eq * q))) =
              (3 * sigma 1 m * p * q) * (3 ^ a3 * p ^ a * q ^ eq) := by ring
          linarith only [ha2, hstep2, he1, he2, he3]
        exact Nat.lt_of_mul_lt_mul_right hfull
      have hcontra : (4 * m * (p0 - 1) * (p0 + 1)) * ((p - 1) * (q - 1)) <
          (3 * sigma 1 m * p0 * (p0 + 2)) * ((p - 1) * (q - 1)) := by
        have h1 : (4 * m * (p - 1) * (q - 1)) * ((p0 - 1) * (p0 + 1)) <
            (3 * sigma 1 m * p * q) * ((p0 - 1) * (p0 + 1)) :=
          Nat.mul_lt_mul_of_pos_right hmul_ab (Nat.mul_pos (by omega) (by omega))
        have h2 : (3 * sigma 1 m * p * q) * ((p0 - 1) * (p0 + 1)) ≤
            (3 * sigma 1 m * p0 * (p0 + 2)) * ((p - 1) * (q - 1)) := by
          calc (3 * sigma 1 m * p * q) * ((p0 - 1) * (p0 + 1))
              = (3 * sigma 1 m) * ((p * (p0 - 1)) * (q * (p0 + 1))) := by ring
            _ ≤ (3 * sigma 1 m) * (((p - 1) * p0) * ((q - 1) * (p0 + 2))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hrat_p hrat_q)
            _ = (3 * sigma 1 m * p0 * (p0 + 2)) * ((p - 1) * (q - 1)) := by ring
        have he1 : (4 * m * (p - 1) * (q - 1)) * ((p0 - 1) * (p0 + 1)) =
            (4 * m * (p0 - 1) * (p0 + 1)) * ((p - 1) * (q - 1)) := by ring
        linarith only [h1, h2, he1]
      have hlt_fin := Nat.lt_of_mul_lt_mul_right hcontra
      omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases hpp0 : p = p0
      · subst hpp0
        have hp2_eq : p * p = p ^ 2 := by ring
        have hp1_eq : p + 1 = powSum p 1 := by simp [powSum]
        have hps2_eq : p ^ 2 + p + 1 = powSum p 2 := by simp [powSum]; ring
        have hc := hchk.1
        rw [hp2_eq, hp1_eq, hps2_eq] at hc
        exact check2A2Pow_sound ha3_lo ha3_hi hp hq hp0_ge5 hpq heq hm hcop3m hcopmp hcopq
          hsize hab hprim hf 40 2 le_rfl ha hc
      · exact check2A2_sound ha3_lo ha3_hi hp hq hpq ha heq hm hcop3m hcopmp hcopq
          hsize hab hprim hf rest (by omega) (by omega) (primeCover_tail hcov) hchk.2

lemma check2A1Step_sound {a3 m p q eq p0 : ℕ} {facs : List (ℕ × ℕ × ℕ)}
    (ha3_lo : 17 ≤ a3) (ha3_hi : a3 < 20) (hp : p.Prime) (hq : q.Prime)
    (hp0_ge5 : 5 ≤ p0) (hp0_le_p : p0 ≤ p) (hpq : p + 2 ≤ q) (heq : 2 ≤ eq) (hm : 0 < m)
    (hcop3m : Nat.Coprime 3 m) (hcopmp : Nat.Coprime m p)
    (hcopq : Nat.Coprime (3 ^ a3 * (m * p)) q)
    (hsize : 3 ^ a3 * (m * p) * q ^ eq < LIMIT)
    (hab : 2 * (3 ^ a3 * (m * p) * q ^ eq) <
      powSum 3 a3 * (sigma 1 m * (p + 1)) * powSum q eq)
    (hprim : ∀ d ∈ (3 ^ a3 * (m * p) * q ^ eq).properDivisors, d.Deficient)
    (hf : FacOk m (sigma 1 m) facs) :
    (check2A1Step m (sigma 1 m) (4 * m - 3 * sigma 1 m) facs p0 = 0 → False) ∧
    (p = p0 → check2A1Step m (sigma 1 m) (4 * m - 3 * sigma 1 m) facs p0 = 1 →
      3 ^ a3 * (m * p) * q ^ eq = SOL1 ∨ 3 ^ a3 * (m * p) * q ^ eq = SOL2) := by
  set D := 4 * m - 3 * sigma 1 m
  have hmlim : m * p * q ^ eq ≤ M_LIM := m_size_le_MLIM ha3_lo (by linarith only [hsize])
  have hnot_lim : ¬ (m * p0 * (p0 + 2) * (p0 + 2) > M_LIM) := by
    have hq2 : (p0 + 2) * (p0 + 2) ≤ q ^ eq := by
      have hqge : p0 + 2 ≤ q := by omega
      calc (p0 + 2) * (p0 + 2) ≤ q * q := Nat.mul_le_mul hqge hqge
        _ = q ^ 2 := (sq q).symm
        _ ≤ q ^ eq := Nat.pow_le_pow_right hq.pos heq
    have hle : m * p0 * (p0 + 2) * (p0 + 2) ≤ m * p * q ^ eq := by
      calc m * p0 * (p0 + 2) * (p0 + 2)
          = (m * p0) * ((p0 + 2) * (p0 + 2)) := by ring
        _ ≤ (m * p) * q ^ eq := Nat.mul_le_mul (Nat.mul_le_mul_left m hp0_le_p) hq2
    omega
  have hnot_ab_kill : ¬ (D * p0 > 3 * sigma 1 m ∧ (D * p0 - 3 * sigma 1 m) * (p0 + 2) ≥ 4 * m * p0) := by
    rintro ⟨hDp0_gt, hge⟩
    have hD_pos : 0 < D := by
      by_contra h0
      have hD0 : D = 0 := by omega
      rw [hD0, zero_mul] at hDp0_gt
      omega
    have hD_eq : 3 * sigma 1 m + D = 4 * m := by dsimp [D]; omega
    -- First show 4 * m * p <= (D * p - 3 * sigma 1 m) * (p + 2)
    have hDp_gt : 3 * sigma 1 m < D * p := lt_of_lt_of_le hDp0_gt (Nat.mul_le_mul_left D hp0_le_p)
    have hge_p : 4 * m * p ≤ (D * p - 3 * sigma 1 m) * (p + 2) := by
      have hmul1 : (4 * m * p) * p0 ≤ ((D * p - 3 * sigma 1 m) * (p + 2)) * p0 := by
        have h1 : (4 * m * p0) * p ≤ ((D * p0 - 3 * sigma 1 m) * (p0 + 2)) * p :=
          Nat.mul_le_mul_right p hge
        have h2 : (D * p0 - 3 * sigma 1 m) * p ≤ (D * p - 3 * sigma 1 m) * p0 := by
          have : 3 * sigma 1 m * p0 ≤ 3 * sigma 1 m * p := Nat.mul_le_mul_left _ hp0_le_p
          have hsub1 : (D * p0 - 3 * sigma 1 m) * p + 3 * sigma 1 m * p = D * p0 * p := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hDp0_gt.le]
          have hsub2 : (D * p - 3 * sigma 1 m) * p0 + 3 * sigma 1 m * p0 = D * p * p0 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hDp_gt.le]
          have heq : D * p0 * p = D * p * p0 := by ring
          omega
        have h3 : (D * p0 - 3 * sigma 1 m) * p * (p0 + 2) ≤ (D * p - 3 * sigma 1 m) * p0 * (p + 2) :=
          Nat.mul_le_mul h2 (by omega)
        have he1 : (4 * m * p) * p0 = (4 * m * p0) * p := by ring
        have he2 : ((D * p0 - 3 * sigma 1 m) * (p0 + 2)) * p = (D * p0 - 3 * sigma 1 m) * p * (p0 + 2) := by ring
        have he3 : (D * p - 3 * sigma 1 m) * p0 * (p + 2) = ((D * p - 3 * sigma 1 m) * (p + 2)) * p0 := by ring
        linarith only [h1, h3, he1, he2, he3]
      exact Nat.le_of_mul_le_mul_right hmul1 (by omega)
    -- Meanwhile abundance gives (D * p - 3 * sigma 1 m) * q < 4 * m * p
    have h32 := s3_lt_three_halves a3
    have hpq' := powSum_mul_pred_lt hq.one_lt eq
    have hmul : (4 * (m * p) * (q - 1)) * (3 ^ a3 * q ^ eq) <
        (3 * (sigma 1 m * (p + 1)) * q) * (3 ^ a3 * q ^ eq) := by
      have ha1 := Nat.mul_lt_mul_of_pos_right hab (by have := hq.one_lt; omega : 0 < q - 1)
      have ha2 := Nat.mul_lt_mul_of_pos_left ha1 (by omega : 0 < 2)
      have hpos : 0 < sigma 1 m * (p + 1) := by
        by_contra h0; have : sigma 1 m * (p + 1) = 0 := by omega
        rw [this, mul_zero, zero_mul] at hab; omega
      have hstep := Nat.mul_lt_mul'' h32 (Nat.mul_lt_mul_of_pos_left hpq' hpos)
      have he1 : 2 * (2 * (3 ^ a3 * (m * p) * q ^ eq) * (q - 1)) = (4 * (m * p) * (q - 1)) * (3 ^ a3 * q ^ eq) := by ring
      have he2 : 2 * (powSum 3 a3 * (sigma 1 m * (p + 1)) * powSum q eq * (q - 1)) =
          (2 * powSum 3 a3) * (sigma 1 m * (p + 1) * (powSum q eq * (q - 1))) := by ring
      have he3 : (3 * 3 ^ a3) * (sigma 1 m * (p + 1) * (q ^ eq * q)) =
          (3 * (sigma 1 m * (p + 1)) * q) * (3 ^ a3 * q ^ eq) := by ring
      linarith only [ha2, hstep, he1, he2, he3]
    have hcore : 4 * (m * p) * (q - 1) < 3 * (sigma 1 m * (p + 1)) * q :=
      Nat.lt_of_mul_lt_mul_right hmul
    set D5 := D * p - 3 * sigma 1 m
    have hD5_sum : 3 * (sigma 1 m * (p + 1)) + D5 = 4 * (m * p) := by
      have hm1 : (3 * sigma 1 m + D) * p = 4 * m * p := congrArg (· * p) hD_eq
      have he1 : (3 * sigma 1 m + D) * p = 3 * sigma 1 m * p + D * p := by ring
      have he2 : 3 * (sigma 1 m * (p + 1)) = 3 * sigma 1 m * p + 3 * sigma 1 m := by ring
      have he3 : 4 * (m * p) = 4 * m * p := by ring
      have hD5_sub : D5 + 3 * sigma 1 m = D * p := Nat.sub_add_cancel hDp_gt.le
      linarith only [hm1, he1, he2, he3, hD5_sub]
    have hD5_q : D5 * q < 4 * (m * p) := by
      set q1 := q - 1
      have hq_eq : q = q1 + 1 := by have := hq.pos; omega
      rw [hq_eq] at hcore ⊢
      have hm1 : (3 * (sigma 1 m * (p + 1)) + D5) * (q1 + 1) = 4 * (m * p) * (q1 + 1) :=
        congrArg (· * (q1 + 1)) hD5_sum
      have hex1 : (3 * (sigma 1 m * (p + 1)) + D5) * (q1 + 1) =
          3 * (sigma 1 m * (p + 1)) * (q1 + 1) + D5 * (q1 + 1) := by ring
      have hex2 : 4 * (m * p) * (q1 + 1) = 4 * (m * p) * q1 + 4 * (m * p) := by ring
      omega
    have hle_q : D5 * (p + 2) ≤ D5 * q := Nat.mul_le_mul_left D5 hpq
    have : 4 * (m * p) = 4 * m * p := by ring
    omega
  constructor
  · intro h0
    unfold check2A1Step at h0
    simp only [hnot_lim, ↓reduceIte] at h0
    by_cases hdef : S3_17 * (sigma 1 m * (p0 + 1)) ≥ TWO_V3_17 * (m * p0)
    · simp only [hdef, ↓reduceIte] at h0; omega
    · simp only [hdef, ↓reduceIte] at h0
      by_cases hkill : (decide (D * p0 > 3 * sigma 1 m) && decide ((D * p0 - 3 * sigma 1 m) * (p0 + 2) ≥ 4 * m * p0)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hkill
        exact hnot_ab_kill hkill
      · simp only [hkill, Bool.false_eq_true, ↓reduceIte] at h0
        by_cases hchk1 : check1Prime (m * p0) (sigma 1 m * (p0 + 1)) (p0 + 2) ((p0, p0 + 1, 1) :: facs) = true
        · simp only [hchk1, ↓reduceIte] at h0; omega
        · simp only [hchk1, Bool.false_eq_true, ↓reduceIte] at h0; omega
  · intro hpp0 h1
    subst hpp0
    have hcop3p : Nat.Coprime 3 p :=
      Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
    have hdef_mp : S3_17 * (sigma 1 m * (p + 1)) < TWO_V3_17 * (m * p) := by
      have hdvd : 3 ^ a3 * (m * p) ∣ 3 ^ a3 * (m * p) * q ^ eq := ⟨q ^ eq, rfl⟩
      have hlt : 3 ^ a3 * (m * p) < 3 ^ a3 * (m * p) * q ^ eq := by
        have hq1 : 1 < q ^ eq := one_lt_pow₀ hq.one_lt (by omega)
        calc 3 ^ a3 * (m * p) = 3 ^ a3 * (m * p) * 1 := (mul_one _).symm
          _ < 3 ^ a3 * (m * p) * q ^ eq :=
              Nat.mul_lt_mul_of_pos_left hq1 (Nat.mul_pos (pow_pos (by omega) a3) (Nat.mul_pos hm hp.pos))
      have hlt_def := def_S3_17_of_proper ha3_lo (hcop3m.mul_right hcop3p) hdvd hlt hprim
      have hsig_mp : sigma 1 (m * p) = sigma 1 m * (p + 1) := by
        have := sigma_mul_coprime hcopmp
        rw [this, ← pow_one p, ← powSum_eq_sigma hp]
        simp [powSum]
      rwa [hsig_mp] at hlt_def
    unfold check2A1Step at h1
    have hnot_def : ¬ (S3_17 * (sigma 1 m * (p + 1)) ≥ TWO_V3_17 * (m * p)) := by omega
    simp only [hnot_lim, hnot_def, ↓reduceIte] at h1
    by_cases hkill : (decide (D * p > 3 * sigma 1 m) && decide ((D * p - 3 * sigma 1 m) * (p + 2) ≥ 4 * m * p)) = true
    · simp only [hkill, ↓reduceIte] at h1; omega
    · simp only [hkill, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases hchk1 : check1Prime (m * p) (sigma 1 m * (p + 1)) (p + 2) ((p, p + 1, 1) :: facs) = true
      · have hsig_mp : sigma 1 (m * p) = sigma 1 m * (p + 1) := by
          rw [sigma_mul_coprime hcopmp, ← pow_one p, ← powSum_eq_sigma hp]; simp [powSum]
        have hf' : FacOk (m * p) (sigma 1 (m * p)) ((p, p + 1, 1) :: facs) := by
          have h := facOk_extend (a := 1) hp le_rfl hcopmp hf
          have hps1 : powSum p 1 = p + 1 := by simp [powSum]
          have hps0 : powSum p 0 = 1 := rfl
          simpa only [pow_one, hps1, Nat.sub_self, hps0, hsig_mp] using h
        rw [← hsig_mp] at hchk1 hab
        exact check1Prime_sound ha3_lo ha3_hi hq heq (Nat.mul_pos hm hp.pos)
          (by omega) hpq (hcop3m.mul_right hcop3p) hcopq hsize hab hprim hf' hchk1
      · simp only [hchk1, Bool.false_eq_true, ↓reduceIte] at h1; omega

lemma check2A1Loop_sound {a3 m p q eq : ℕ} {facs : List (ℕ × ℕ × ℕ)}
    (ha3_lo : 17 ≤ a3) (ha3_hi : a3 < 20) (hp : p.Prime) (hq : q.Prime)
    (hpq : p + 2 ≤ q) (heq : 2 ≤ eq) (hm : 0 < m)
    (hcop3m : Nat.Coprime 3 m) (hcopmp : Nat.Coprime m p)
    (hcopq : Nat.Coprime (3 ^ a3 * (m * p)) q)
    (hsize : 3 ^ a3 * (m * p) * q ^ eq < LIMIT)
    (hab : 2 * (3 ^ a3 * (m * p) * q ^ eq) <
      powSum 3 a3 * (sigma 1 m * (p + 1)) * powSum q eq)
    (hprim : ∀ d ∈ (3 ^ a3 * (m * p) * q ^ eq).properDivisors, d.Deficient)
    (hf : FacOk m (sigma 1 m) facs) :
    ∀ {lo : ℕ} (ps : List ℕ), 5 ≤ lo → lo ≤ p → PrimeCover lo 1367 ps →
      check2A1Loop m (sigma 1 m) (4 * m - 3 * sigma 1 m) facs ps = true →
      3 ^ a3 * (m * p) * q ^ eq = SOL1 ∨ 3 ^ a3 * (m * p) * q ^ eq = SOL2 := by
  intro lo ps
  induction hn : ps.length using Nat.strong_induction_on generalizing ps lo with
  | _ n ih =>
    intro hlo5 hlop hcov hchk
    have hstep_of : ∀ (x : ℕ) (r : List ℕ) (lo' : ℕ), 5 ≤ lo' → lo' ≤ p →
        PrimeCover lo' 1367 (x :: r) →
        (check2A1Step m (sigma 1 m) (4 * m - 3 * sigma 1 m) facs x = 0 → False) ∧
        (p = x → check2A1Step m (sigma 1 m) (4 * m - 3 * sigma 1 m) facs x = 1 →
          3 ^ a3 * (m * p) * q ^ eq = SOL1 ∨ 3 ^ a3 * (m * p) * q ^ eq = SOL2) :=
      fun x r lo' h5 hlp hc =>
        check2A1Step_sound ha3_lo ha3_hi hp hq (le_trans h5 (hc.2.1 x (List.mem_cons_self ..)).1)
          (primeCover_head_le hc hp hlp) hpq heq hm hcop3m hcopmp hcopq hsize hab hprim hf
    have handle_one : ∀ (x : ℕ) (r : List ℕ) (lo' : ℕ), 5 ≤ lo' → lo' ≤ p →
        PrimeCover lo' 1367 (x :: r) →
        check2A1Step m (sigma 1 m) (4 * m - 3 * sigma 1 m) facs x ≠ 0 →
        check2A1Step m (sigma 1 m) (4 * m - 3 * sigma 1 m) facs x ≠ 2 →
        (p ≠ x → 3 ^ a3 * (m * p) * q ^ eq = SOL1 ∨ 3 ^ a3 * (m * p) * q ^ eq = SOL2) →
        3 ^ a3 * (m * p) * q ^ eq = SOL1 ∨ 3 ^ a3 * (m * p) * q ^ eq = SOL2 := by
      intro x r lo' h5 hlp hc hne0 hne2 hcont
      by_cases hpx : p = x
      · have hval : check2A1Step m (sigma 1 m) (4 * m - 3 * sigma 1 m) facs x = 1 := by
          unfold check2A1Step at hne0 hne2 ⊢; split_ifs at hne0 hne2 ⊢ <;> omega
        exact (hstep_of x r lo' h5 hlp hc).2 hpx hval
      · exact hcont hpx
    match hps : ps with
    | [] => simp [check2A1Loop] at hchk
    | [p1] =>
      simp only [check2A1Loop] at hchk
      split at hchk
      · rename_i h0; exact absurd h0 (hstep_of p1 [] lo hlo5 hlop hcov).1
      · simp at hchk
    | [p1, p2] =>
      simp only [check2A1Loop] at hchk
      have hp1_ge5 : 5 ≤ p1 := le_trans hlo5 (hcov.2.1 p1 (List.mem_cons_self ..)).1
      split at hchk
      · rename_i h0; exact absurd h0 (hstep_of p1 [p2] lo hlo5 hlop hcov).1
      · simp at hchk
      · rename_i hne0 hne2
        refine handle_one p1 [p2] lo hlo5 hlop hcov hne0 hne2 (fun hne => ?_)
        have hp1_le := primeCover_head_le hcov hp hlop
        exact ih 1 (by rw [← hn]; simp) [p2] rfl (by omega) (by omega) (primeCover_tail hcov) hchk
    | [p1, p2, p3] =>
      simp only [check2A1Loop] at hchk
      have hp1_ge5 : 5 ≤ p1 := le_trans hlo5 (hcov.2.1 p1 (List.mem_cons_self ..)).1
      split at hchk
      · rename_i h0; exact absurd h0 (hstep_of p1 [p2, p3] lo hlo5 hlop hcov).1
      · simp at hchk
      · rename_i hne0 hne2
        refine handle_one p1 [p2, p3] lo hlo5 hlop hcov hne0 hne2 (fun hne => ?_)
        have hp1_le := primeCover_head_le hcov hp hlop
        exact ih 2 (by rw [← hn]; simp) [p2, p3] rfl (by omega) (by omega) (primeCover_tail hcov) hchk
    | p1 :: p2 :: p3 :: p4 :: rest =>
      simp only [check2A1Loop] at hchk
      have hp1_ge5 : 5 ≤ p1 := le_trans hlo5 (hcov.2.1 p1 (List.mem_cons_self ..)).1
      split at hchk
      · rename_i h0; exact absurd h0 (hstep_of p1 _ lo hlo5 hlop hcov).1
      · simp at hchk
      · rename_i h1_0 h1_2
        refine handle_one p1 _ lo hlo5 hlop hcov h1_0 h1_2 (fun hne1 => ?_)
        have hp1_le := primeCover_head_le hcov hp hlop
        have hc2 := primeCover_tail hcov
        have hp2_ge5 : 5 ≤ p2 := le_trans (by omega) (hc2.2.1 p2 (List.mem_cons_self ..)).1
        split at hchk
        · rename_i h0; exact absurd h0 (hstep_of p2 _ (p1 + 1) (by omega) (by omega) hc2).1
        · simp at hchk
        · rename_i h2_0 h2_2
          refine handle_one p2 _ (p1 + 1) (by omega) (by omega) hc2 h2_0 h2_2 (fun hne2 => ?_)
          have hp2_le := primeCover_head_le hc2 hp (by omega)
          have hc3 := primeCover_tail hc2
          have hp3_ge5 : 5 ≤ p3 := le_trans (by omega) (hc3.2.1 p3 (List.mem_cons_self ..)).1
          split at hchk
          · rename_i h0; exact absurd h0 (hstep_of p3 _ (p2 + 1) (by omega) (by omega) hc3).1
          · simp at hchk
          · rename_i h3_0 h3_2
            refine handle_one p3 _ (p2 + 1) (by omega) (by omega) hc3 h3_0 h3_2 (fun hne3 => ?_)
            have hp3_le := primeCover_head_le hc3 hp (by omega)
            have hc4 := primeCover_tail hc3
            have hp4_ge5 : 5 ≤ p4 := le_trans (by omega) (hc4.2.1 p4 (List.mem_cons_self ..)).1
            split at hchk
            · rename_i h0; exact absurd h0 (hstep_of p4 _ (p3 + 1) (by omega) (by omega) hc4).1
            · simp at hchk
            · rename_i h4_0 h4_2
              refine handle_one p4 _ (p3 + 1) (by omega) (by omega) hc4 h4_0 h4_2 (fun hne4 => ?_)
              have hp4_le := primeCover_head_le hc4 hp (by omega)
              have hc5 := primeCover_tail hc4
              exact ih rest.length (by rw [← hn]; simp; omega) rest rfl (by omega) (by omega) hc5 hchk

lemma check2Prime_sound {a3 m p a q eq lo : ℕ} {facs : List (ℕ × ℕ × ℕ)} {ps : List ℕ}
    (ha3_lo : 17 ≤ a3) (ha3_hi : a3 < 20) (hp : p.Prime) (hq : q.Prime)
    (hlo5 : 5 ≤ lo) (hlop : lo ≤ p) (hpq : p + 2 ≤ q) (ha : 1 ≤ a) (heq : 2 ≤ eq) (hm : 0 < m)
    (hcop3m : Nat.Coprime 3 m) (hcopmp : Nat.Coprime m p)
    (hcopq : Nat.Coprime (3 ^ a3 * (m * p ^ a)) q)
    (hsize : 3 ^ a3 * (m * p ^ a) * q ^ eq < LIMIT)
    (hab : 2 * (3 ^ a3 * (m * p ^ a) * q ^ eq) <
      powSum 3 a3 * (sigma 1 m * powSum p a) * powSum q eq)
    (hprim : ∀ d ∈ (3 ^ a3 * (m * p ^ a) * q ^ eq).properDivisors, d.Deficient)
    (hf : FacOk m (sigma 1 m) facs)
    (hcov : PrimeCover lo 1367 ps)
    (hchk : check2Prime m (sigma 1 m) facs ps = true) :
    3 ^ a3 * (m * p ^ a) * q ^ eq = SOL1 ∨ 3 ^ a3 * (m * p ^ a) * q ^ eq = SOL2 := by
  unfold check2Prime at hchk
  simp only [Bool.and_eq_true] at hchk
  by_cases ha2 : 2 ≤ a
  · exact check2A2_sound ha3_lo ha3_hi hp hq hpq ha2 heq hm hcop3m hcopmp hcopq
      hsize hab hprim hf ps hlo5 hlop hcov hchk.1
  · have ha1 : a = 1 := by omega
    subst ha1
    have hps1 : powSum p 1 = p + 1 := by simp [powSum]
    simp only [pow_one, hps1] at hcopq hsize hab hprim ⊢
    cases ps with
    | nil => simp at hchk
    | cons p0 rest =>
      have hc2 := hchk.2
      dsimp only at hc2
      have hp0_le_p : p0 ≤ p := primeCover_head_le hcov hp hlop
      have hq0_le_q : p0 + 2 ≤ q := by omega
      split_ifs at hc2 with hamgm
      · exfalso
        -- Prove AM-GM contradiction: 27 * B * C^2 * m * q0^2 < 4 * A^3 * M_LIM * (q0 + 1)^2
        set A := TWO_V3_17 * m - S3_17 * sigma 1 m
        set B := S3_17 * sigma 1 m
        set C := TWO_V3_17 * m
        set q0 := p0 + 2
        have hcop3p : Nat.Coprime 3 p :=
          Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
        have hdef_mpq : S3_17 * (sigma 1 m * (p + 1)) * powSum q (eq - 1) <
            TWO_V3_17 * (m * p * q ^ (eq - 1)) := by
          have hdvd : 3 ^ a3 * (m * p * q ^ (eq - 1)) ∣ 3 ^ a3 * (m * p) * q ^ eq := by
            rw [← mul_assoc]; exact mul_dvd_mul_left _ (Nat.pow_dvd_pow q (Nat.sub_le eq 1))
          have hlt : 3 ^ a3 * (m * p * q ^ (eq - 1)) < 3 ^ a3 * (m * p) * q ^ eq := by
            rw [← mul_assoc]
            exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt (by omega))
              (Nat.mul_pos (pow_pos (by omega) a3) (Nat.mul_pos hm hp.pos))
          have hcop3_q : Nat.Coprime 3 q :=
            Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h; omega
          have hcop3_mpq : Nat.Coprime 3 (m * p * q ^ (eq - 1)) :=
            (hcop3m.mul_right hcop3p).mul_right (hcop3_q.pow_right _)
          have hlt_def := def_S3_17_of_proper ha3_lo hcop3_mpq hdvd hlt hprim
          have hcop_mp_q : Nat.Coprime (m * p) (q ^ (eq - 1)) :=
            (hcopq.coprime_dvd_left (dvd_mul_left _ _)).pow_right _
          have hsig_mpq : sigma 1 (m * p * q ^ (eq - 1)) = sigma 1 m * (p + 1) * powSum q (eq - 1) := by
            rw [sigma_mul_coprime hcop_mp_q, sigma_mul_coprime hcopmp,
                ← pow_one p, ← powSum_eq_sigma hp, ← powSum_eq_sigma hq]
            simp [powSum]
          rw [hsig_mpq] at hlt_def
          linarith only [hlt_def,
            show S3_17 * (sigma 1 m * (p + 1)) * powSum q (eq - 1) =
              S3_17 * (sigma 1 m * (p + 1) * powSum q (eq - 1)) by ring]
        -- From hdef_mpq and powSum_prev_ratio: B * (p + 1) * (q + 1) < C * p * q
        have hBq : B * (p + 1) * (q + 1) < C * p * q := by
          have hrat := powSum_prev_ratio (p := q) heq
          have h1 := Nat.mul_lt_mul_of_pos_right hdef_mpq hq.pos
          have h2 : B * (p + 1) * ((q + 1) * q ^ (eq - 1)) ≤ B * (p + 1) * (powSum q (eq - 1) * q) :=
            Nat.mul_le_mul_left _ hrat
          have hmul : (B * (p + 1) * (q + 1)) * q ^ (eq - 1) < (C * p * q) * q ^ (eq - 1) := by
            have he1 : (B * (p + 1) * (q + 1)) * q ^ (eq - 1) = B * (p + 1) * ((q + 1) * q ^ (eq - 1)) := by ring
            have he2 : B * (p + 1) * (powSum q (eq - 1) * q) = S3_17 * (sigma 1 m * (p + 1)) * powSum q (eq - 1) * q := by
              dsimp [B]; ring
            have he3 : TWO_V3_17 * (m * p * q ^ (eq - 1)) * q = (C * p * q) * q ^ (eq - 1) := by
              dsimp [C]; ring
            linarith only [h1, h2, he1, he2, he3]
          exact Nat.lt_of_mul_lt_mul_right hmul
        have hB_lt_C : B < C := by
          have hdvd : 3 ^ a3 * m ∣ 3 ^ a3 * (m * p) * q ^ eq :=
            dvd_mul_of_dvd_left (mul_dvd_mul_left _ (dvd_mul_right m p)) _
          have hlt : 3 ^ a3 * m < 3 ^ a3 * (m * p) * q ^ eq := by
            have h1 : 1 < p * q ^ eq := by
              have hq1 : 1 ≤ q ^ eq := Nat.one_le_pow eq q hq.pos
              calc 1 < p := hp.one_lt
                _ = p * 1 := (mul_one p).symm
                _ ≤ p * q ^ eq := Nat.mul_le_mul_left p hq1
            calc 3 ^ a3 * m = 3 ^ a3 * m * 1 := (mul_one _).symm
              _ < 3 ^ a3 * m * (p * q ^ eq) := Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (pow_pos (by omega) a3) hm)
              _ = 3 ^ a3 * (m * p) * q ^ eq := by ring
          exact def_S3_17_of_proper ha3_lo hcop3m hdvd hlt hprim
        have hAB_eq : A + B = C := by dsimp [A, B, C]; omega
        have hAp_gt_B : B < A * p := by
          have hmul : B * (p + 1) < C * p := by
            have h1 : B * (p + 1) * q < C * p * q := by
              calc B * (p + 1) * q ≤ B * (p + 1) * (q + 1) := Nat.mul_le_mul_left _ (by omega)
                _ < C * p * q := hBq
            exact Nat.lt_of_mul_lt_mul_right h1
          have he1 : (A + B) * p = C * p := congrArg (· * p) hAB_eq
          have he2 : (A + B) * p = A * p + B * p := by ring
          have he3 : B * (p + 1) = B * p + B := by ring
          omega
        set x := A * p - B
        have hx_sum : x + B = A * p := Nat.sub_add_cancel hAp_gt_B.le
        have hx_q1 : C * p < x * (q + 1) := by
          have he1 : (x + B * (p + 1)) * (q + 1) = C * p * (q + 1) := by
            have : x + B * (p + 1) = C * p := by
              have h1 : (A + B) * p = C * p := congrArg (· * p) hAB_eq
              have h2 : (A + B) * p = A * p + B * p := by ring
              have h3 : B * (p + 1) = B * p + B := by ring
              omega
            rw [this]
          have he2 : (x + B * (p + 1)) * (q + 1) = x * (q + 1) + B * (p + 1) * (q + 1) := by ring
          have he3 : C * p * (q + 1) = C * p * q + C * p := by ring
          omega
        have ham : 27 * B * x ^ 2 ≤ 4 * A ^ 3 * p ^ 3 := by
          have h := amgm_nat x (2 * B)
          have h2x : 2 * x + 2 * B = 2 * (A * p) := by omega
          rw [h2x] at h
          have he1 : 27 * x ^ 2 * (2 * B) = 2 * (27 * B * x ^ 2) := by ring
          have he2 : (2 * (A * p)) ^ 3 = 2 * (4 * A ^ 3 * p ^ 3) := by ring
          omega
        have hsq : (C * p) ^ 2 < (x * (q + 1)) ^ 2 := by
          calc (C * p) ^ 2 = (C * p) * (C * p) := sq _
            _ < (x * (q + 1)) * (x * (q + 1)) := Nat.mul_lt_mul'' hx_q1 hx_q1
            _ = (x * (q + 1)) ^ 2 := (sq _).symm
        have hB_pos : 0 < B := by
          have hsm_pos : 0 < sigma 1 m := by
            by_contra h0; have : sigma 1 m = 0 := by omega
            rw [this, zero_mul, mul_zero, zero_mul] at hab; omega
          exact Nat.mul_pos (by decide : 0 < S3_17) hsm_pos
        have hstep1 : (27 * B * C * C * m) * p ^ 2 < (4 * A * A * A * (m * p * (q + 1) * (q + 1))) * p ^ 2 := by
          have ha1 : (27 * B * m) * (C * p) ^ 2 < (27 * B * m) * (x * (q + 1)) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left hsq (Nat.mul_pos (Nat.mul_pos (by omega) hB_pos) hm)
          have ha2 : (27 * B * x ^ 2) * (m * (q + 1) ^ 2) ≤ (4 * A ^ 3 * p ^ 3) * (m * (q + 1) ^ 2) :=
            Nat.mul_le_mul_right _ ham
          have he1 : (27 * B * m) * (C * p) ^ 2 = (27 * B * C * C * m) * p ^ 2 := by ring
          have he2 : (27 * B * m) * (x * (q + 1)) ^ 2 = (27 * B * x ^ 2) * (m * (q + 1) ^ 2) := by ring
          have he3 : (4 * A ^ 3 * p ^ 3) * (m * (q + 1) ^ 2) =
              (4 * A * A * A * (m * p * (q + 1) * (q + 1))) * p ^ 2 := by ring
          linarith only [ha1, ha2, he1, he2, he3]
        have hstep2 : 27 * B * C * C * m < 4 * A * A * A * (m * p * (q + 1) * (q + 1)) :=
          Nat.lt_of_mul_lt_mul_right hstep1
        have hq0_rat : (q + 1) * q0 ≤ q * (q0 + 1) := by
          calc (q + 1) * q0 = q * q0 + q0 := by ring
            _ ≤ q * q0 + q := Nat.add_le_add_left hq0_le_q _
            _ = q * (q0 + 1) := by ring
        have hmpq2 : m * p * q * q ≤ M_LIM := by
          have hmlim : m * p * q ^ eq ≤ M_LIM := m_size_le_MLIM ha3_lo (by linarith only [hsize])
          have hq2 : q * q ≤ q ^ eq := by
            calc q * q = q ^ 2 := (sq q).symm
              _ ≤ q ^ eq := Nat.pow_le_pow_right hq.pos heq
          calc m * p * q * q = (m * p) * (q * q) := by ring
            _ ≤ (m * p) * q ^ eq := Nat.mul_le_mul_left _ hq2
            _ ≤ M_LIM := hmlim
        have hstep3 : 27 * B * C * C * m * q0 * q0 < 4 * A * A * A * M_LIM * (q0 + 1) * (q0 + 1) := by
          have ha1 := Nat.mul_lt_mul_of_pos_right hstep2 (Nat.mul_pos (by omega : 0 < q0) (by omega : 0 < q0))
          have ha2 : ((q + 1) * q0) * ((q + 1) * q0) ≤ (q * (q0 + 1)) * (q * (q0 + 1)) :=
            Nat.mul_le_mul hq0_rat hq0_rat
          have ha3' : (4 * A * A * A * (m * p)) * (((q + 1) * q0) * ((q + 1) * q0)) ≤
              (4 * A * A * A * (m * p)) * ((q * (q0 + 1)) * (q * (q0 + 1))) :=
            Nat.mul_le_mul_left _ ha2
          have ha4' : (4 * A * A * A * ((q0 + 1) * (q0 + 1))) * (m * p * q * q) ≤
              (4 * A * A * A * ((q0 + 1) * (q0 + 1))) * M_LIM :=
            Nat.mul_le_mul_left _ hmpq2
          have he1 : 27 * B * C * C * m * (q0 * q0) = 27 * B * C * C * m * q0 * q0 := by ring
          have he2 : 4 * A * A * A * (m * p * (q + 1) * (q + 1)) * (q0 * q0) =
              (4 * A * A * A * (m * p)) * (((q + 1) * q0) * ((q + 1) * q0)) := by ring
          have he3 : (4 * A * A * A * (m * p)) * ((q * (q0 + 1)) * (q * (q0 + 1))) =
              (4 * A * A * A * ((q0 + 1) * (q0 + 1))) * (m * p * q * q) := by ring
          have he4 : (4 * A * A * A * ((q0 + 1) * (q0 + 1))) * M_LIM =
              4 * A * A * A * M_LIM * (q0 + 1) * (q0 + 1) := by ring
          linarith only [ha1, ha3', ha4', he1, he2, he3, he4]
        omega
      · exact check2A1Loop_sound ha3_lo ha3_hi hp hq hpq heq hm hcop3m hcopmp hcopq
          hsize hab hprim hf (p0 :: rest) hlo5 hlop hcov hc2

/- ## Section 5: Remaining-prime lists, `minProdTail`, `maxAbGo`, and `dfs` soundness -/

def listProd : List ℕ → ℕ
  | [] => 1
  | q :: rest => q * listProd rest

def listPredProd : List ℕ → ℕ
  | [] => 1
  | q :: rest => (q - 1) * listPredProd rest

def listProdLast : List ℕ → ℕ
  | [] => 1
  | [q] => q * q
  | q :: q2 :: rest => q * listProdLast (q2 :: rest)

lemma head_sq_le_listProdLast :
    ∀ (q : ℕ) (rest : List ℕ), 0 < q → (q :: rest).Pairwise (· < ·) → q * q ≤ listProdLast (q :: rest)
  | q, [], _, _ => by simp [listProdLast]
  | q, [q2], _, hpw => by
    have hlt : q < q2 := (List.pairwise_cons.mp hpw).1 q2 (List.mem_cons_self ..)
    simp only [listProdLast]
    calc q * q ≤ q * q2 := Nat.mul_le_mul_left q hlt.le
      _ ≤ q * (q2 * q2) := Nat.mul_le_mul_left q (Nat.le_mul_self q2)
  | q, q2 :: q3 :: rest, hqpos, hpw => by
    have hlt : q < q2 := (List.pairwise_cons.mp hpw).1 q2 (List.mem_cons_self ..)
    have ih := head_sq_le_listProdLast q2 (q3 :: rest) (by omega) (List.pairwise_cons.mp hpw).2
    simp only [listProdLast] at ih ⊢
    calc q * q ≤ q2 * q2 := Nat.mul_le_mul hlt.le hlt.le
      _ ≤ listProdLast (q2 :: q3 :: rest) := ih
      _ ≤ q * listProdLast (q2 :: q3 :: rest) := Nat.le_mul_of_pos_left _ hqpos

lemma minProdTail_le :
    ∀ (k : ℕ) (lo : ℕ) (ps qs : List ℕ),
      1 ≤ k → k ≤ qs.length → PrimeCover lo 1367 ps →
      qs.Pairwise (· < ·) → (∀ q ∈ qs, q.Prime ∧ lo ≤ q) →
      minProdTail k ps ≤ listProdLast qs
  | 0, _, _, _, hk, _, _, _, _ => by omega
  | 1, lo, [], qs, _, _, _, _, _ => by simp [minProdTail]
  | 1, lo, p :: _, [], _, hlen, _, _, _ => by simp at hlen
  | 1, lo, p :: rest, q :: qrest, _, _, hcov, hpw, hqs => by
    simp only [minProdTail]
    have hq := hqs q (List.mem_cons_self ..)
    have hpq : p ≤ q := primeCover_head_le hcov hq.1 hq.2
    exact le_trans (Nat.mul_le_mul hpq hpq) (head_sq_le_listProdLast q qrest hq.1.pos hpw)
  | k + 2, lo, [], _, _, _, _, _, _ => by simp [minProdTail]
  | k + 2, lo, p :: _, [], _, hlen, _, _, _ => by simp at hlen
  | k + 2, lo, p :: _, [_], _, hlen, _, _, _ => by simp at hlen
  | k + 2, lo, p :: rest, q :: q2 :: qrest, _, hlen, hcov, hpw, hqs => by
    simp only [minProdTail, listProdLast]
    have hq := hqs q (List.mem_cons_self ..)
    have hpq : p ≤ q := primeCover_head_le hcov hq.1 hq.2
    have hpw_tail := (List.pairwise_cons.mp hpw).2
    have hqs_tail : ∀ x ∈ q2 :: qrest, x.Prime ∧ p + 1 ≤ x := by
      intro x hx
      have hx_orig := hqs x (List.mem_cons_of_mem q hx)
      have hqx : q < x := (List.pairwise_cons.mp hpw).1 x hx
      exact ⟨hx_orig.1, by omega⟩
    have ih := minProdTail_le (k + 1) (p + 1) rest (q2 :: qrest)
      (by omega) (by simp at hlen ⊢; omega) (primeCover_tail hcov) hpw_tail hqs_tail
    exact Nat.mul_le_mul hpq ih

lemma maxAbGo_sound :
    ∀ (ps : List ℕ) (lo rem prod num den cnt : ℕ) (qs : List ℕ),
      5 ≤ lo → PrimeCover lo 1367 ps →
      qs.Pairwise (· < ·) → (∀ q ∈ qs, q.Prime ∧ lo ≤ q) →
      (qs ≠ [] → prod * listProdLast qs ≤ rem) →
      0 < den →
      (maxAbGo rem prod num den cnt ps).2.1 > 0 →
      cnt + qs.length ≤ (maxAbGo rem prod num den cnt ps).2.2 ∧
      (num * listProd qs) * (maxAbGo rem prod num den cnt ps).2.1 ≤
        (den * listPredProd qs) * (maxAbGo rem prod num den cnt ps).1
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, hDpos => by simp [maxAbGo] at hDpos
  | p :: rest, lo, rem, prod, num, den, cnt, qs, hlo5, hcov, hpw, hqs, hrem, hden_pos, hDpos => by
    have hp_ge5 : 5 ≤ p := le_trans hlo5 (hcov.2.1 p (List.mem_cons_self ..)).1
    simp only [maxAbGo] at hDpos ⊢
    split_ifs at hDpos ⊢ with hstop
    · cases qs with
      | nil =>
        simp only [List.length_nil, add_zero, listProd, listPredProd, mul_one]
        exact ⟨le_rfl, by rw [mul_comm]⟩
      | cons q qrest =>
        exfalso
        have hq := hqs q (List.mem_cons_self ..)
        have hpq := primeCover_head_le hcov hq.1 hq.2
        have hsq := le_trans (Nat.mul_le_mul hpq hpq) (head_sq_le_listProdLast q qrest hq.1.pos hpw)
        have hle := hrem (List.cons_ne_nil q qrest)
        have : prod * p * p ≤ prod * listProdLast (q :: qrest) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left prod hsq
        omega
    · cases qs with
      | nil =>
        have ih := maxAbGo_sound rest (p + 1) rem (prod * p) (num * p) (den * (p - 1)) (cnt + 1) []
          (by omega) (primeCover_tail hcov) List.Pairwise.nil (by simp) (by simp)
          (Nat.mul_pos hden_pos (by omega)) hDpos
        simp only [List.length_nil, add_zero, listProd, listPredProd, mul_one] at ih ⊢
        refine ⟨by omega, ?_⟩
        set res := maxAbGo rem (prod * p) (num * p) (den * (p - 1)) (cnt + 1) rest
        have hmul : (num * res.2.1) * (p - 1) ≤ (den * res.1) * (p - 1) := by
          calc (num * res.2.1) * (p - 1)
              ≤ (num * res.2.1) * p := Nat.mul_le_mul_left _ (by omega)
            _ = num * p * res.2.1 := by ring
            _ ≤ den * (p - 1) * res.1 := ih.2
            _ = (den * res.1) * (p - 1) := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      | cons q qrest =>
        have hq := hqs q (List.mem_cons_self ..)
        have hpq := primeCover_head_le hcov hq.1 hq.2
        have hpw_tail := (List.pairwise_cons.mp hpw).2
        have hqs_tail : ∀ x ∈ qrest, x.Prime ∧ p + 1 ≤ x := by
          intro x hx
          have hx_orig := hqs x (List.mem_cons_of_mem q hx)
          have hqx := (List.pairwise_cons.mp hpw).1 x hx
          exact ⟨hx_orig.1, by omega⟩
        have hrem_tail : qrest ≠ [] → prod * p * listProdLast qrest ≤ rem := by
          intro hne
          cases qrest with
          | nil => exact absurd rfl hne
          | cons q2 qrest2 =>
            have hle := hrem (List.cons_ne_nil q _)
            simp only [listProdLast] at hle ⊢
            calc prod * p * listProdLast (q2 :: qrest2)
                ≤ prod * q * listProdLast (q2 :: qrest2) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left prod hpq)
              _ = prod * (q * listProdLast (q2 :: qrest2)) := by ring
              _ ≤ rem := hle
        have ih := maxAbGo_sound rest (p + 1) rem (prod * p) (num * p) (den * (p - 1)) (cnt + 1) qrest
          (by omega) (primeCover_tail hcov) hpw_tail hqs_tail hrem_tail
          (Nat.mul_pos hden_pos (by omega)) hDpos
        refine ⟨by simp only [List.length_cons]; omega, ?_⟩
        set res := maxAbGo rem (prod * p) (num * p) (den * (p - 1)) (cnt + 1) rest
        have hrat : q * (p - 1) ≤ (q - 1) * p := by
          have h1 : q * (p - 1) + q = q * p := by
            calc q * (p - 1) + q = q * (p - 1 + 1) := by ring
              _ = q * p := by rw [Nat.sub_add_cancel (by omega)]
          have h2 : (q - 1) * p + p = q * p := by
            calc (q - 1) * p + p = (q - 1 + 1) * p := by ring
              _ = q * p := by rw [Nat.sub_add_cancel (by omega)]
          omega
        have hmul : (num * listProd (q :: qrest) * res.2.1) * (p - 1) ≤
            (den * listPredProd (q :: qrest) * res.1) * (p - 1) := by
          simp only [listProd, listPredProd]
          calc (num * (q * listProd qrest) * res.2.1) * (p - 1)
              = (q * (p - 1)) * (num * listProd qrest * res.2.1) := by ring
            _ ≤ ((q - 1) * p) * (num * listProd qrest * res.2.1) := Nat.mul_le_mul_right _ hrat
            _ = (q - 1) * (num * p * listProd qrest * res.2.1) := by ring
            _ ≤ (q - 1) * (den * (p - 1) * listPredProd qrest * res.1) := Nat.mul_le_mul_left _ ih.2
            _ = (den * ((q - 1) * listPredProd qrest) * res.1) * (p - 1) := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by omega)

def remProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pe :: rest => pe.1 ^ pe.2 * remProd rest

def remSig : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pe :: rest => powSum pe.1 pe.2 * remSig rest

def RemValid (lo q : ℕ) (rem : List (ℕ × ℕ)) : Prop :=
  (rem.map Prod.fst).Pairwise (· < ·) ∧
  (∀ pe ∈ rem, pe.1.Prime ∧ lo ≤ pe.1 ∧ pe.1 < q ∧ 1 ≤ pe.2)

lemma remProd_pos {lo q : ℕ} {rem : List (ℕ × ℕ)} (hr : RemValid lo q rem) : 0 < remProd rem := by
  induction rem with
  | nil => simp [remProd]
  | cons pe rest ih =>
    have hpe := hr.2 pe (List.mem_cons_self ..)
    exact Nat.mul_pos (pow_pos hpe.1.pos pe.2)
      (ih ⟨(List.pairwise_cons.mp hr.1).2, fun x hx => hr.2 x (List.mem_cons_of_mem pe hx)⟩)

lemma remSig_mul_pred_lt {lo q : ℕ} {rem : List (ℕ × ℕ)} (hr : RemValid lo q rem) :
    remSig rem * listPredProd (rem.map Prod.fst) ≤ remProd rem * listProd (rem.map Prod.fst) := by
  induction rem with
  | nil => simp [remSig, remProd, listProd, listPredProd]
  | cons pe rest ih =>
    have hpe := hr.2 pe (List.mem_cons_self ..)
    have h1 := (powSum_mul_pred_lt hpe.1.one_lt pe.2).le
    have h2 := ih ⟨(List.pairwise_cons.mp hr.1).2, fun x hx => hr.2 x (List.mem_cons_of_mem pe hx)⟩
    simp only [remSig, remProd, List.map_cons, listProd, listPredProd]
    calc powSum pe.1 pe.2 * remSig rest * ((pe.1 - 1) * listPredProd (rest.map Prod.fst))
        = (powSum pe.1 pe.2 * (pe.1 - 1)) * (remSig rest * listPredProd (rest.map Prod.fst)) := by ring
      _ ≤ (pe.1 ^ pe.2 * pe.1) * (remProd rest * listProd (rest.map Prod.fst)) := Nat.mul_le_mul h1 h2
      _ = pe.1 ^ pe.2 * remProd rest * (pe.1 * listProd (rest.map Prod.fst)) := by ring

lemma listProdLast_append_q_le {lo q eq : ℕ} {rem : List (ℕ × ℕ)}
    (hq : q.Prime) (heq : 2 ≤ eq) (hr : RemValid lo q rem) :
    listProdLast (rem.map Prod.fst ++ [q]) ≤ remProd rem * q ^ eq := by
  induction rem with
  | nil =>
    simp only [List.map_nil, List.nil_append, listProdLast, remProd, one_mul]
    calc q * q = q ^ 2 := (sq q).symm
      _ ≤ q ^ eq := Nat.pow_le_pow_right hq.pos heq
  | cons pe rest ih =>
    have hpe := hr.2 pe (List.mem_cons_self ..)
    have hih := ih ⟨(List.pairwise_cons.mp hr.1).2, fun x hx => hr.2 x (List.mem_cons_of_mem pe hx)⟩
    have hne : rest.map Prod.fst ++ [q] ≠ [] := by simp
    obtain ⟨hd, tl, hdt⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.map_cons, List.cons_append, hdt, listProdLast, remProd]
    rw [← hdt]
    have hpe_le : pe.1 ≤ pe.1 ^ pe.2 := Nat.le_self_pow (by omega) pe.1
    calc pe.1 * listProdLast (rest.map Prod.fst ++ [q])
        ≤ pe.1 ^ pe.2 * (remProd rest * q ^ eq) := Nat.mul_le_mul hpe_le hih
      _ = pe.1 ^ pe.2 * remProd rest * q ^ eq := by ring

lemma pairwise_append_q {lo q : ℕ} {rem : List (ℕ × ℕ)} (hr : RemValid lo q rem) :
    (rem.map Prod.fst ++ [q]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨hr.1, List.pairwise_singleton _ _, ?_⟩
  intro x hx y hy
  simp only [List.mem_singleton] at hy
  subst hy
  obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hx
  exact (hr.2 pe hpe).2.2.1

lemma coprime_remProd_of_lt {p lo q : ℕ} {rem : List (ℕ × ℕ)}
    (hp : p.Prime) (hp_lt : p < lo) (hr : RemValid lo q rem) :
    Nat.Coprime p (remProd rem) := by
  induction rem with
  | nil => simp [remProd]
  | cons pe rest ih =>
    have hpe := hr.2 pe (List.mem_cons_self ..)
    have hcp : Nat.Coprime p (pe.1 ^ pe.2) :=
      (hp.coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hp hpe.1).mp h; omega).pow_right pe.2
    exact hcp.mul_right (ih ⟨(List.pairwise_cons.mp hr.1).2, fun x hx => hr.2 x (List.mem_cons_of_mem pe hx)⟩)

lemma remProd_dvd_full {a3 m r q eq : ℕ} :
    3 ^ a3 * m ∣ 3 ^ a3 * (m * r) * q ^ eq :=
  dvd_mul_of_dvd_left (mul_dvd_mul_left _ (dvd_mul_right m r)) _

lemma dfsPow_sound
    {go : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool}
    {a3 m p a q eq remTail : ℕ} {facs : List (ℕ × ℕ × ℕ)} {rrest : List (ℕ × ℕ)}
    (ha3_lo : 17 ≤ a3) (hp : p.Prime) (hp5 : 5 ≤ p) (hq : q.Prime) (heq : 2 ≤ eq) (hm : 0 < m)
    (hcop3m : Nat.Coprime 3 m) (hcopmp : Nat.Coprime m p)
    (hrrest : RemValid (p + 1) q rrest)
    (hremTail : remTail ≤ remProd rrest * q ^ eq)
    (hsize : 3 ^ a3 * (m * (p ^ a * remProd rrest)) * q ^ eq < LIMIT)
    (hprim : ∀ d ∈ (3 ^ a3 * (m * (p ^ a * remProd rrest)) * q ^ eq).properDivisors, d.Deficient)
    (hgo : ∀ (e : ℕ), 1 ≤ e → e = a →
      go (m * p ^ e) (sigma 1 m * powSum p e) ((p, powSum p e, powSum p (e - 1)) :: facs) = true →
      3 ^ a3 * (m * (p ^ a * remProd rrest)) * q ^ eq = SOL1 ∨
      3 ^ a3 * (m * (p ^ a * remProd rrest)) * q ^ eq = SOL2) :
    ∀ (fuel e : ℕ), 1 ≤ e → e ≤ a →
      dfsPow go m (sigma 1 m) p facs remTail fuel (p ^ e) (powSum p (e - 1)) (powSum p e) = true →
      3 ^ a3 * (m * (p ^ a * remProd rrest)) * q ^ eq = SOL1 ∨
      3 ^ a3 * (m * (p ^ a * remProd rrest)) * q ^ eq = SOL2
  | 0, _, _, _, hchk => by simp [dfsPow] at hchk
  | fuel + 1, e, he1, hea, hchk => by
    simp only [dfsPow] at hchk
    split_ifs at hchk with hlim hdef
    · exfalso
      have hmlim : m * (p ^ a * remProd rrest) * q ^ eq ≤ M_LIM :=
        m_size_le_MLIM ha3_lo (by linarith only [hsize])
      have hle : m * p ^ e * remTail ≤ m * (p ^ a * remProd rrest) * q ^ eq := by
        calc m * p ^ e * remTail
            ≤ m * p ^ a * (remProd rrest * q ^ eq) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hea)) hremTail
          _ = m * (p ^ a * remProd rrest) * q ^ eq := by ring
      omega
    · exfalso
      have hcop3p : Nat.Coprime 3 p :=
        Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
      have hcop3mp : Nat.Coprime 3 (m * p ^ e) := hcop3m.mul_right (hcop3p.pow_right e)
      have hrpos : 0 < remProd rrest := remProd_pos hrrest
      have hdvd : 3 ^ a3 * (m * p ^ e) ∣ 3 ^ a3 * (m * (p ^ a * remProd rrest)) * q ^ eq := by
        have h1 : m * p ^ e ∣ m * (p ^ a * remProd rrest) :=
          mul_dvd_mul_left m (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hea) _)
        exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ h1) _
      have hlt : 3 ^ a3 * (m * p ^ e) < 3 ^ a3 * (m * (p ^ a * remProd rrest)) * q ^ eq := by
        have h1 : m * p ^ e ≤ m * (p ^ a * remProd rrest) :=
          Nat.mul_le_mul_left m (le_trans (Nat.pow_le_pow_right hp.pos hea) (Nat.le_mul_of_pos_right _ hrpos))
        have hq1 : 1 < q ^ eq := one_lt_pow₀ hq.one_lt (by omega)
        have hpos : 0 < 3 ^ a3 * (m * (p ^ a * remProd rrest)) :=
          Nat.mul_pos (pow_pos (by omega) a3) (Nat.mul_pos hm (Nat.mul_pos (pow_pos hp.pos a) hrpos))
        calc 3 ^ a3 * (m * p ^ e) ≤ 3 ^ a3 * (m * (p ^ a * remProd rrest)) := Nat.mul_le_mul_left _ h1
          _ = 3 ^ a3 * (m * (p ^ a * remProd rrest)) * 1 := (mul_one _).symm
          _ < 3 ^ a3 * (m * (p ^ a * remProd rrest)) * q ^ eq := Nat.mul_lt_mul_of_pos_left hq1 hpos
      have hlt_def := def_S3_17_of_proper ha3_lo hcop3mp hdvd hlt hprim
      rw [sigma_mul_coprime (hcopmp.pow_right e), ← powSum_eq_sigma hp] at hlt_def
      omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases hea_eq : e = a
      · exact hgo e he1 hea_eq hchk.1
      · have hchk' : dfsPow go m (sigma 1 m) p facs remTail fuel
            (p ^ (e + 1)) (powSum p e) (powSum p (e + 1)) = true := by
          rw [pow_succ, powSum]
          exact hchk.2
        exact dfsPow_sound ha3_lo hp hp5 hq heq hm hcop3m hcopmp hrrest hremTail hsize hprim hgo
          fuel (e + 1) (by omega) (by omega) hchk'

lemma listProd_append_sing (L : List ℕ) (q : ℕ) : listProd (L ++ [q]) = listProd L * q := by
  induction L with
  | nil => simp [listProd]
  | cons x xs ih => simp only [List.cons_append, listProd, ih]; ring

lemma listPredProd_append_sing (L : List ℕ) (q : ℕ) :
    listPredProd (L ++ [q]) = listPredProd L * (q - 1) := by
  induction L with
  | nil => simp [listPredProd]
  | cons x xs ih => simp only [List.cons_append, listPredProd, ih]; ring

lemma listProd_pos : ∀ L : List ℕ, (∀ x ∈ L, 0 < x) → 0 < listProd L
  | [], _ => by simp [listProd]
  | x :: xs, h =>
    Nat.mul_pos (h x (List.mem_cons_self ..))
      (listProd_pos xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

lemma listPredProd_pos : ∀ L : List ℕ, (∀ x ∈ L, 2 ≤ x) → 0 < listPredProd L
  | [], _ => by simp [listPredProd]
  | x :: xs, h =>
    Nat.mul_pos (by have := h x (List.mem_cons_self ..); omega)
      (listPredProd_pos xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

lemma dfsLoop_sound
    {go : ℕ → ℕ → List (ℕ × ℕ × ℕ) → List ℕ → Bool}
    {a3 m q eq minMore : ℕ} {facs : List (ℕ × ℕ × ℕ)} {rem : List (ℕ × ℕ)}
    (ha3_lo : 17 ≤ a3) (hq : q.Prime) (heq : 2 ≤ eq) (hm : 0 < m)
    (hmin_ge : 2 ≤ minMore) (hlen : minMore ≤ rem.length + 1)
    (hcop3m : Nat.Coprime 3 m) (hcopmr : Nat.Coprime m (remProd rem))
    (hsize : 3 ^ a3 * (m * remProd rem) * q ^ eq < LIMIT)
    (hab : 2 * (3 ^ a3 * (m * remProd rem) * q ^ eq) <
      powSum 3 a3 * (sigma 1 m * remSig rem) * powSum q eq)
    (hprim : ∀ d ∈ (3 ^ a3 * (m * remProd rem) * q ^ eq).properDivisors, d.Deficient) :
    ∀ {lo : ℕ} (ps : List ℕ), 5 ≤ lo → PrimeCover lo 1367 ps → RemValid lo q rem →
      (∀ (p e : ℕ) (rrest : List (ℕ × ℕ)) (rest : List ℕ),
        rem = (p, e) :: rrest → PrimeCover (p + 1) 1367 rest → RemValid (p + 1) q rrest →
        5 ≤ p → p.Prime → 1 ≤ e →
        go (m * p ^ e) (sigma 1 m * powSum p e) ((p, powSum p e, powSum p (e - 1)) :: facs) rest = true →
        3 ^ a3 * (m * remProd rem) * q ^ eq = SOL1 ∨
        3 ^ a3 * (m * remProd rem) * q ^ eq = SOL2) →
      dfsLoop go m (sigma 1 m) minMore facs ps = true →
      3 ^ a3 * (m * remProd rem) * q ^ eq = SOL1 ∨
      3 ^ a3 * (m * remProd rem) * q ^ eq = SOL2
  | _, [], _, _, _, _, hchk => by simp [dfsLoop] at hchk
  | lo, p :: rest, hlo5, hcov, hrem_v, hgo, hchk => by
    have hrem_ne : rem ≠ [] := by
      intro hnil; rw [hnil] at hlen; simp at hlen; omega
    obtain ⟨⟨p1, e1⟩, rrest, hrem_eq⟩ := List.exists_cons_of_ne_nil hrem_ne
    have hp1_info := hrem_v.2 (p1, e1) (by rw [hrem_eq]; exact List.mem_cons_self ..)
    have hp_le_p1 : p ≤ p1 := primeCover_head_le hcov hp1_info.1 hp1_info.2.1
    have hp_ge5 : 5 ≤ p := le_trans hlo5 (hcov.2.1 p (List.mem_cons_self ..)).1
    set qs := rem.map Prod.fst ++ [q]
    have hqs_pw : qs.Pairwise (· < ·) := pairwise_append_q hrem_v
    have hqs_el : ∀ x ∈ qs, x.Prime ∧ lo ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp h1
        have hi := hrem_v.2 pe hpe
        exact ⟨hi.1, hi.2.1⟩
      · simp only [List.mem_singleton] at h2
        subst h2
        exact ⟨hq, by omega⟩
    have hqs_len : minMore ≤ qs.length := by
      dsimp [qs]; simp only [List.length_append, List.length_map, List.length_singleton]; exact hlen
    have hmlim : m * remProd rem * q ^ eq ≤ M_LIM := m_size_le_MLIM ha3_lo (by linarith only [hsize])
    have hrem_div : remProd rem * q ^ eq ≤ M_LIM / m :=
      (Nat.le_div_iff_mul_le hm).mpr (by
        linarith only [hmlim, show (remProd rem * q ^ eq) * m = m * remProd rem * q ^ eq by ring])
    have hprod_qs : listProdLast qs ≤ M_LIM / m :=
      le_trans (listProdLast_append_q_le hq heq hrem_v) hrem_div
    unfold dfsLoop at hchk
    dsimp only at hchk
    have hnot_minprod : ¬ (minProdTail minMore (p :: rest) > M_LIM / m) := by
      have hle := minProdTail_le minMore lo (p :: rest) qs (by omega) hqs_len hcov hqs_pw hqs_el
      omega
    simp only [hnot_minprod, ↓reduceIte] at hchk
    set ab := maxAbGo (M_LIM / m) 1 1 1 0 (p :: rest)
    have hnot_ab : ¬ (ab.2.1 > 0 ∧ (ab.2.2 < minMore ∨ 3 * sigma 1 m * ab.1 ≤ 4 * m * ab.2.1)) := by
      rintro ⟨hDpos, hbad⟩
      have hab_s := maxAbGo_sound (p :: rest) lo (M_LIM / m) 1 1 1 0 qs
        hlo5 hcov hqs_pw hqs_el (fun _ => by rw [one_mul]; exact hprod_qs) (by omega) hDpos
      rcases hbad with hcnt | hrat
      · dsimp [ab] at hcnt; omega
      · -- Derive 4 * m * ab.2.1 < 3 * sigma 1 m * ab.1 from abundance!
        have h32 := s3_lt_three_halves a3
        have hrem_r := remSig_mul_pred_lt hrem_v
        have hq_r := powSum_mul_pred_lt hq.one_lt eq
        have hqs_r : (remSig rem * powSum q eq) * listPredProd qs <
            (remProd rem * q ^ eq) * listProd qs := by
          dsimp [qs]
          rw [listPredProd_append_sing, listProd_append_sing]
          have hpos_rp : 0 < remProd rem * listProd (rem.map Prod.fst) := by
            have h1 := remProd_pos hrem_v
            have h2 : 0 < listProd (rem.map Prod.fst) :=
              listProd_pos _ (fun x hx => by
                obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hx
                exact (hrem_v.2 pe hpe).1.pos)
            exact Nat.mul_pos h1 h2
          calc (remSig rem * powSum q eq) * (listPredProd (rem.map Prod.fst) * (q - 1))
              = (remSig rem * listPredProd (rem.map Prod.fst)) * (powSum q eq * (q - 1)) := by ring
            _ ≤ (remProd rem * listProd (rem.map Prod.fst)) * (powSum q eq * (q - 1)) :=
                Nat.mul_le_mul_right _ hrem_r
            _ < (remProd rem * listProd (rem.map Prod.fst)) * (q ^ eq * q) :=
                Nat.mul_lt_mul_of_pos_left hq_r hpos_rp
            _ = (remProd rem * q ^ eq) * (listProd (rem.map Prod.fst) * q) := by ring
        have hpred_pos : 0 < listPredProd qs :=
          listPredProd_pos qs (fun x hx => by have := (hqs_el x hx).1.two_le; omega)
        have hsm_pos : 0 < sigma 1 m := by
          by_contra h0; have : sigma 1 m = 0 := by omega
          rw [this, zero_mul, mul_zero, zero_mul] at hab; omega
        have hmul1 : (4 * m * listPredProd qs) * (3 ^ a3 * (remProd rem * q ^ eq)) <
            (3 * sigma 1 m * listProd qs) * (3 ^ a3 * (remProd rem * q ^ eq)) := by
          have ha1 := Nat.mul_lt_mul_of_pos_right hab hpred_pos
          have ha2 := Nat.mul_lt_mul_of_pos_left ha1 (by omega : 0 < 2)
          have hstep := Nat.mul_lt_mul'' h32 (Nat.mul_lt_mul_of_pos_left hqs_r hsm_pos)
          have he1 : 2 * (2 * (3 ^ a3 * (m * remProd rem) * q ^ eq) * listPredProd qs) =
              (4 * m * listPredProd qs) * (3 ^ a3 * (remProd rem * q ^ eq)) := by ring
          have he2 : 2 * (powSum 3 a3 * (sigma 1 m * remSig rem) * powSum q eq * listPredProd qs) =
              (2 * powSum 3 a3) * (sigma 1 m * ((remSig rem * powSum q eq) * listPredProd qs)) := by ring
          have he3 : (3 * 3 ^ a3) * (sigma 1 m * ((remProd rem * q ^ eq) * listProd qs)) =
              (3 * sigma 1 m * listProd qs) * (3 ^ a3 * (remProd rem * q ^ eq)) := by ring
          linarith only [ha2, hstep, he1, he2, he3]
        have hcore : 4 * m * listPredProd qs < 3 * sigma 1 m * listProd qs :=
          Nat.lt_of_mul_lt_mul_right hmul1
        have hrat_qs : listProd qs * ab.2.1 ≤ listPredProd qs * ab.1 := by
          have := hab_s.2; simpa only [one_mul] using this
        have hfin : (4 * m * ab.2.1) * listPredProd qs < (3 * sigma 1 m * ab.1) * listPredProd qs := by
          have h1 := Nat.mul_lt_mul_of_pos_right hcore hDpos
          have h2 : (3 * sigma 1 m * listProd qs) * ab.2.1 ≤ (3 * sigma 1 m * ab.1) * listPredProd qs := by
            calc (3 * sigma 1 m * listProd qs) * ab.2.1
                = 3 * sigma 1 m * (listProd qs * ab.2.1) := by ring
              _ ≤ 3 * sigma 1 m * (listPredProd qs * ab.1) := Nat.mul_le_mul_left _ hrat_qs
              _ = (3 * sigma 1 m * ab.1) * listPredProd qs := by ring
          have he1 : (4 * m * listPredProd qs) * ab.2.1 = (4 * m * ab.2.1) * listPredProd qs := by ring
          linarith only [h1, h2, he1]
        have := Nat.lt_of_mul_lt_mul_right hfin
        omega
    have hcond_false : (decide (ab.2.1 > 0) && (decide (ab.2.2 < minMore) || decide (3 * sigma 1 m * ab.1 ≤ 4 * m * ab.2.1))) = false := by
      simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      by_cases hD : ab.2.1 > 0
      · right; constructor <;> intro h <;> exact hnot_ab ⟨hD, by tauto⟩
      · left; exact hD
    rw [hcond_false] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases hpp1 : p = p1
    · subst hpp1
      have hpw_cons := List.pairwise_cons.mp (by rw [hrem_eq] at hrem_v; exact hrem_v.1)
      have hrrest_v : RemValid (p + 1) q rrest := by
        refine ⟨hpw_cons.2, ?_⟩
        intro pe hpe
        have hi := hrem_v.2 pe (by rw [hrem_eq]; exact List.mem_cons_of_mem _ hpe)
        have hlt := hpw_cons.1 pe.1 (List.mem_map.mpr ⟨pe, hpe, rfl⟩)
        exact ⟨hi.1, by omega, hi.2.2.1, hi.2.2.2⟩
      have hqs_tail_el : ∀ x ∈ rrest.map Prod.fst ++ [q], x.Prime ∧ p + 1 ≤ x := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp h1
          have hi := hrrest_v.2 pe hpe; exact ⟨hi.1, hi.2.1⟩
        · simp only [List.mem_singleton] at h2; subst h2
          exact ⟨hq, by omega⟩
      have hremTail_le : minProdTail (minMore - 1) rest ≤ remProd rrest * q ^ eq := by
        have hlen_tail : minMore - 1 ≤ (rrest.map Prod.fst ++ [q]).length := by
          rw [hrem_eq] at hlen; simp only [List.length_cons] at hlen
          simp only [List.length_append, List.length_map, List.length_singleton]; omega
        have h1 := minProdTail_le (minMore - 1) (p + 1) rest (rrest.map Prod.fst ++ [q])
          (by omega) hlen_tail (primeCover_tail hcov) (pairwise_append_q hrrest_v) hqs_tail_el
        exact le_trans h1 (listProdLast_append_q_le hq heq hrrest_v)
      have hcop_mp : Nat.Coprime m p := by
        have h1 : p ∣ remProd rem := by
          rw [hrem_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
        exact hcopmr.coprime_dvd_right h1
      have hrew_prod : remProd rem = p ^ e1 * remProd rrest := by rw [hrem_eq]; rfl
      rw [hrew_prod] at hsize hprim
      have hc : dfsPow (fun m' sm' f' => go m' sm' f' rest) m (sigma 1 m) p facs
          (minProdTail (minMore - 1) rest) 40 (p ^ 1) (powSum p (1 - 1)) (powSum p 1) = true := by
        simpa only [pow_one, Nat.sub_self, powSum, one_mul] using hchk.1
      have hres := dfsPow_sound ha3_lo hp1_info.1 hp_ge5 hq heq hm hcop3m hcop_mp hrrest_v
        hremTail_le hsize hprim
        (fun e he1' heq_e hgoe => by
          subst heq_e
          have h := hgo p e rrest rest hrem_eq (primeCover_tail hcov) hrrest_v hp_ge5 hp1_info.1 he1' hgoe
          rwa [hrew_prod] at h)
        40 1 le_rfl hp1_info.2.2.2 hc
      rwa [hrew_prod]
    · have hrem_tail_v : RemValid (p + 1) q rem := by
        refine ⟨hrem_v.1, ?_⟩
        intro pe hpe
        have hi := hrem_v.2 pe hpe
        have hp_lt_pe : p < pe.1 := by
          rw [hrem_eq] at hpe
          rcases List.mem_cons.mp hpe with rfl | htl
          · omega
          · have hpw := List.pairwise_cons.mp (by rw [hrem_eq] at hrem_v; exact hrem_v.1)
            have hlt := hpw.1 pe.1 (List.mem_map.mpr ⟨pe, htl, rfl⟩)
            omega
        exact ⟨hi.1, by omega, hi.2.2.1, hi.2.2.2⟩
      exact dfsLoop_sound ha3_lo hq heq hm hmin_ge hlen hcop3m hcopmr hsize hab hprim
        rest (by omega) (primeCover_tail hcov) hrem_tail_v hgo hchk.2

lemma dfs_sound :
    ∀ (d k m lo a3 q eq : ℕ) (facs : List (ℕ × ℕ × ℕ)) (ps : List ℕ) (rem : List (ℕ × ℕ)),
      17 ≤ a3 → a3 < 20 → q.Prime → 2 ≤ eq → 0 < m → 5 ≤ lo → lo ≤ q →
      (4 ≤ k → 6 ≤ lo) →
      4 ≤ k + rem.length →
      PrimeCover lo 1367 ps →
      RemValid lo q rem →
      Nat.Coprime 3 m →
      Nat.Coprime m (remProd rem) →
      Nat.Coprime (3 ^ a3 * (m * remProd rem)) q →
      3 ^ a3 * (m * remProd rem) * q ^ eq < LIMIT →
      2 * (3 ^ a3 * (m * remProd rem) * q ^ eq) <
        powSum 3 a3 * (sigma 1 m * remSig rem) * powSum q eq →
      (∀ x ∈ (3 ^ a3 * (m * remProd rem) * q ^ eq).properDivisors, x.Deficient) →
      FacOk m (sigma 1 m) facs →
      dfs d k m (sigma 1 m) facs ps = true →
      3 ^ a3 * (m * remProd rem) * q ^ eq = SOL1 ∨
      3 ^ a3 * (m * remProd rem) * q ^ eq = SOL2
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk => by
    simp [dfs] at hchk
  | d + 1, k, m, lo, a3, q, eq, facs, ps, rem,
      ha3_lo, ha3_hi, hq, heq, hm, hlo5, hloq, hlo6, hklen, hcov, hrem_v,
      hcop3m, hcopmr, hcopq, hsize, hab, hprim, hf, hchk => by
    unfold dfs at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases rem with _ | ⟨⟨p1, e1⟩, rrest⟩
    · have hk4 : k ≥ 4 := by simp at hklen; omega
      have hok1 := hchk.1.1
      simp only [hk4, ↓reduceIte] at hok1
      cases ps with
      | nil => simp at hok1
      | cons p0 rest =>
        have hp0_ge6 : 6 ≤ p0 := le_trans (hlo6 hk4) (hcov.2.1 p0 (List.mem_cons_self ..)).1
        have hp0_le_q : p0 ≤ q := primeCover_head_le hcov hq hloq
        simp only [remProd, remSig, mul_one] at hcopq hsize hab hprim ⊢
        exact check1Prime_sound ha3_lo ha3_hi hq heq hm hp0_ge6 hp0_le_q hcop3m hcopq
          hsize hab hprim hf hok1
    · rcases rrest with _ | ⟨⟨p2, e2⟩, rrest2⟩
      · have hk3 : k ≥ 3 := by simp at hklen; omega
        have hok2 := hchk.1.2
        simp only [hk3, ↓reduceIte] at hok2
        have hp1 := hrem_v.2 (p1, e1) (List.mem_cons_self ..)
        dsimp only at hp1
        have hp1_odd : p1 % 2 = 1 := by
          rcases hp1.1.eq_two_or_odd with rfl | hodd
          · omega
          · exact hodd
        have hq_odd : q % 2 = 1 := by
          rcases hq.eq_two_or_odd with rfl | hodd
          · omega
          · exact hodd
        have hp1q : p1 + 2 ≤ q := by omega
        have hcop_mp1 : Nat.Coprime m p1 :=
          hcopmr.coprime_dvd_right (by simp only [remProd, mul_one]; exact dvd_pow_self p1 (by omega))
        simp only [remProd, remSig, mul_one] at hcopq hsize hab hprim ⊢
        exact check2Prime_sound ha3_lo ha3_hi hp1.1 hq hlo5 hp1.2.1 hp1q hp1.2.2.2 heq hm
          hcop3m hcop_mp1 hcopq hsize hab hprim hf hcov hok2
      · set minMore := if 5 > k + 3 then 5 - k else 3
        have hmin_ge : 2 ≤ minMore := by dsimp [minMore]; split_ifs <;> omega
        have hlen_m : minMore ≤ ((p1, e1) :: (p2, e2) :: rrest2).length + 1 := by
          simp only [List.length_cons] at hklen ⊢
          dsimp [minMore]; split_ifs <;> omega
        refine dfsLoop_sound ha3_lo hq heq hm hmin_ge hlen_m hcop3m hcopmr hsize hab hprim
          ps hlo5 hcov hrem_v ?_ hchk.2
        intro p e rrest' rest hrem_eq hcov_r hrrest_v hp5 hp he1 hgo_ok
        have hp_lt_q : p < q := (hrem_v.2 (p, e) (by rw [hrem_eq]; exact List.mem_cons_self ..)).2.2.1
        have hrew : remProd ((p1, e1) :: (p2, e2) :: rrest2) = p ^ e * remProd rrest' := by
          rw [hrem_eq]; rfl
        have hrew_sig : remSig ((p1, e1) :: (p2, e2) :: rrest2) = powSum p e * remSig rrest' := by
          rw [hrem_eq]; rfl
        have hcop_mp : Nat.Coprime m p :=
          hcopmr.coprime_dvd_right (by rw [hrew]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)
        have hcop_mr' : Nat.Coprime m (remProd rrest') :=
          hcopmr.coprime_dvd_right (by rw [hrew]; exact dvd_mul_left _ _)
        have hcop_pr' : Nat.Coprime (p ^ e) (remProd rrest') :=
          (coprime_remProd_of_lt hp (by omega) hrrest_v).pow_left e
        have hcop_mp_r' : Nat.Coprime (m * p ^ e) (remProd rrest') := hcop_mr'.mul_left hcop_pr'
        have hcop3p : Nat.Coprime 3 p :=
          Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
        have hcop3_mp : Nat.Coprime 3 (m * p ^ e) := hcop3m.mul_right (hcop3p.pow_right e)
        have hsig_mp : sigma 1 (m * p ^ e) = sigma 1 m * powSum p e := by
          rw [sigma_mul_coprime (hcop_mp.pow_right e), ← powSum_eq_sigma hp]
        have hf' := facOk_extend hp he1 hcop_mp hf
        have hlen' : 4 ≤ (k + 1) + rrest'.length := by
          rw [hrem_eq] at hklen; simp only [List.length_cons] at hklen; omega
        have hmul_assoc : m * (p ^ e * remProd rrest') = (m * p ^ e) * remProd rrest' := by ring
        have hsig_assoc : sigma 1 m * (powSum p e * remSig rrest') =
            sigma 1 (m * p ^ e) * remSig rrest' := by rw [hsig_mp]; ring
        rw [hrew, hmul_assoc] at hcopq hsize hab hprim ⊢
        rw [hrew_sig, hsig_assoc] at hab
        rw [← hsig_mp] at hgo_ok hf'
        exact dfs_sound d (k + 1) (m * p ^ e) (p + 1) a3 q eq
          ((p, powSum p e, powSum p (e - 1)) :: facs) rest rrest'
          ha3_lo ha3_hi hq heq (Nat.mul_pos hm (pow_pos hp.pos e)) (by omega) (by omega)
          (fun _ => by omega) hlen' hcov_r hrrest_v hcop3_mp hcop_mp_r' hcopq hsize hab hprim hf' hgo_ok

/- ## Section 6: Kernel-verified `decide` certificates -/

lemma dfsPow_succ_of {go : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool}
    {m sm p : ℕ} {facs : List (ℕ × ℕ × ℕ)} {remTail fuel pe ps_prev ps_cur : ℕ}
    (h1 : go (m * pe) (sm * ps_cur) ((p, ps_cur, ps_prev) :: facs) = true)
    (h2 : dfsPow go m sm p facs remTail fuel (pe * p) ps_cur (ps_cur * p + 1) = true) :
    dfsPow go m sm p facs remTail (fuel + 1) pe ps_prev ps_cur = true := by
  simp only [dfsPow]
  split_ifs <;> simp [h1, h2]

lemma dfsLoop_cons_of {go : ℕ → ℕ → List (ℕ × ℕ × ℕ) → List ℕ → Bool}
    {m sm minMore minMore1 p p1 : ℕ} {facs : List (ℕ × ℕ × ℕ)} {rest : List ℕ}
    (hm1 : minMore - 1 = minMore1) (hp1 : p + 1 = p1)
    (h1 : dfsPow (fun m' sm' f' => go m' sm' f' rest) m sm p facs (minProdTail minMore1 rest) 40 p 1 p1 = true)
    (h2 : dfsLoop go m sm minMore facs rest = true) :
    dfsLoop go m sm minMore facs (p :: rest) = true := by
  subst hm1; subst hp1
  simp only [dfsLoop]
  split_ifs <;> simp [h1, h2]

def psAfter5  : List ℕ := PRIMES.tail
def psAfter7  : List ℕ := psAfter5.tail
def psAfter11 : List ℕ := psAfter7.tail
def psAfter13 : List ℕ := psAfter11.tail
def psAfter17 : List ℕ := psAfter13.tail
def psAfter19 : List ℕ := psAfter17.tail
def psAfter23 : List ℕ := psAfter19.tail

lemma PRIMES_cons    : PRIMES    = 5  :: psAfter5  := rfl
lemma psAfter5_cons  : psAfter5  = 7  :: psAfter7  := rfl
lemma psAfter7_cons  : psAfter7  = 11 :: psAfter11 := rfl
lemma psAfter11_cons : psAfter11 = 13 :: psAfter13 := rfl
lemma psAfter13_cons : psAfter13 = 17 :: psAfter17 := rfl
lemma psAfter17_cons : psAfter17 = 19 :: psAfter19 := rfl
lemma psAfter19_cons : psAfter19 = 23 :: psAfter23 := rfl

lemma dfs_eq_dfsLoop_k0 {d m sm : ℕ} {facs : List (ℕ × ℕ × ℕ)} {ps : List ℕ} :
    dfs (d + 1) 0 m sm facs ps =
      dfsLoop (fun m' sm' f' r => dfs d 1 m' sm' f' r) m sm 5 facs ps := rfl

lemma dfs_eq_dfsLoop_k1 {d m sm : ℕ} {facs : List (ℕ × ℕ × ℕ)} {ps : List ℕ} :
    dfs (d + 1) 1 m sm facs ps =
      dfsLoop (fun m' sm' f' r => dfs d 2 m' sm' f' r) m sm 4 facs ps := rfl

lemma ok_p5_e1_7 :
    dfsPow (fun m' sm' f' => dfs 7 2 m' sm' f' psAfter7) 5 6 7 [(5, 6, 1)] (minProdTail 3 psAfter7) 40 7 1 8 = true := by
  decide
lemma ok_p5_e1_11 :
    dfsPow (fun m' sm' f' => dfs 7 2 m' sm' f' psAfter11) 5 6 11 [(5, 6, 1)] (minProdTail 3 psAfter11) 40 11 1 12 = true := by
  decide
lemma ok_p5_e1_13 :
    dfsPow (fun m' sm' f' => dfs 7 2 m' sm' f' psAfter13) 5 6 13 [(5, 6, 1)] (minProdTail 3 psAfter13) 40 13 1 14 = true := by
  decide
lemma ok_p5_e1_17 :
    dfsPow (fun m' sm' f' => dfs 7 2 m' sm' f' psAfter17) 5 6 17 [(5, 6, 1)] (minProdTail 3 psAfter17) 40 17 1 18 = true := by
  decide
lemma ok_p5_e1_19 :
    dfsPow (fun m' sm' f' => dfs 7 2 m' sm' f' psAfter19) 5 6 19 [(5, 6, 1)] (minProdTail 3 psAfter19) 40 19 1 20 = true := by
  decide
lemma ok_p5_e1_23 :
    dfsPow (fun m' sm' f' => dfs 7 2 m' sm' f' psAfter23) 5 6 23 [(5, 6, 1)] (minProdTail 3 psAfter23) 40 23 1 24 = true := by
  decide
lemma ok_p5_e1_ge29 :
    dfsLoop (fun m' sm' f' r => dfs 7 2 m' sm' f' r) 5 6 4 [(5, 6, 1)] psAfter23 = true := by
  decide

lemma ok_p5_e1 : dfs 8 1 5 6 [(5, 6, 1)] psAfter5 = true := by
  rw [dfs_eq_dfsLoop_k1]
  rw [psAfter5_cons]; refine dfsLoop_cons_of rfl rfl ?_ ?_
  · exact ok_p5_e1_7
  rw [psAfter7_cons]; refine dfsLoop_cons_of rfl rfl ?_ ?_
  · exact ok_p5_e1_11
  rw [psAfter11_cons]; refine dfsLoop_cons_of rfl rfl ?_ ?_
  · exact ok_p5_e1_13
  rw [psAfter13_cons]; refine dfsLoop_cons_of rfl rfl ?_ ?_
  · exact ok_p5_e1_17
  rw [psAfter17_cons]; refine dfsLoop_cons_of rfl rfl ?_ ?_
  · exact ok_p5_e1_19
  rw [psAfter19_cons]; refine dfsLoop_cons_of rfl rfl ?_ ?_
  · exact ok_p5_e1_23
  exact ok_p5_e1_ge29

lemma ok_p5_e2 : dfs 8 1 25 31 [(5, 31, 6)] psAfter5 = true := by decide
lemma ok_p5_e3 :
    dfsPow (fun m' sm' f' => dfs 8 1 m' sm' f' psAfter5) 1 1 5 [] (minProdTail 4 psAfter5) 38 125 31 156 = true := by
  decide

lemma ok_p5 :
    dfsPow (fun m' sm' f' => dfs 8 1 m' sm' f' psAfter5) 1 1 5 [] (minProdTail 4 psAfter5) 40 5 1 6 = true :=
  dfsPow_succ_of ok_p5_e1 (dfsPow_succ_of ok_p5_e2 ok_p5_e3)

lemma ok_p7_e1_11 :
    dfsPow (fun m' sm' f' => dfs 7 2 m' sm' f' psAfter11) 7 8 11 [(7, 8, 1)] (minProdTail 3 psAfter11) 40 11 1 12 = true := by
  decide
lemma ok_p7_e1_13 :
    dfsPow (fun m' sm' f' => dfs 7 2 m' sm' f' psAfter13) 7 8 13 [(7, 8, 1)] (minProdTail 3 psAfter13) 40 13 1 14 = true := by
  decide
lemma ok_p7_e1_17 :
    dfsPow (fun m' sm' f' => dfs 7 2 m' sm' f' psAfter17) 7 8 17 [(7, 8, 1)] (minProdTail 3 psAfter17) 40 17 1 18 = true := by
  decide
lemma ok_p7_e1_19 :
    dfsPow (fun m' sm' f' => dfs 7 2 m' sm' f' psAfter19) 7 8 19 [(7, 8, 1)] (minProdTail 3 psAfter19) 40 19 1 20 = true := by
  decide
lemma ok_p7_e1_ge23 :
    dfsLoop (fun m' sm' f' r => dfs 7 2 m' sm' f' r) 7 8 4 [(7, 8, 1)] psAfter19 = true := by
  decide

lemma ok_p7_e1 : dfs 8 1 7 8 [(7, 8, 1)] psAfter7 = true := by
  rw [dfs_eq_dfsLoop_k1]
  rw [psAfter7_cons]; refine dfsLoop_cons_of rfl rfl ?_ ?_
  · exact ok_p7_e1_11
  rw [psAfter11_cons]; refine dfsLoop_cons_of rfl rfl ?_ ?_
  · exact ok_p7_e1_13
  rw [psAfter13_cons]; refine dfsLoop_cons_of rfl rfl ?_ ?_
  · exact ok_p7_e1_17
  rw [psAfter17_cons]; refine dfsLoop_cons_of rfl rfl ?_ ?_
  · exact ok_p7_e1_19
  exact ok_p7_e1_ge23

lemma ok_p7_e2 :
    dfsPow (fun m' sm' f' => dfs 8 1 m' sm' f' psAfter7) 1 1 7 [] (minProdTail 4 psAfter7) 39 49 8 57 = true := by
  decide

lemma ok_p7 :
    dfsPow (fun m' sm' f' => dfs 8 1 m' sm' f' psAfter7) 1 1 7 [] (minProdTail 4 psAfter7) 40 7 1 8 = true :=
  dfsPow_succ_of ok_p7_e1 ok_p7_e2

lemma ok_p11 :
    dfsPow (fun m' sm' f' => dfs 8 1 m' sm' f' psAfter11) 1 1 11 [] (minProdTail 4 psAfter11) 40 11 1 12 = true := by
  decide
lemma ok_p13 :
    dfsPow (fun m' sm' f' => dfs 8 1 m' sm' f' psAfter13) 1 1 13 [] (minProdTail 4 psAfter13) 40 13 1 14 = true := by
  decide
lemma ok_p_ge17 :
    dfsLoop (fun m' sm' f' r => dfs 8 1 m' sm' f' r) 1 1 5 [] psAfter13 = true := by
  decide

lemma ok_all : dfs 9 0 1 1 [] PRIMES = true := by
  rw [dfs_eq_dfsLoop_k0]
  rw [PRIMES_cons]; refine dfsLoop_cons_of rfl rfl ?_ ?_
  · exact ok_p5
  rw [psAfter5_cons]; refine dfsLoop_cons_of rfl rfl ?_ ?_
  · exact ok_p7
  rw [psAfter7_cons]; refine dfsLoop_cons_of rfl rfl ?_ ?_
  · exact ok_p11
  rw [psAfter11_cons]; refine dfsLoop_cons_of rfl rfl ?_ ?_
  · exact ok_p13
  exact ok_p_ge17

/- ## Section 7: Connecting `H2` hypotheses to `dfs_sound` -/

lemma remProd_of_sort (m : ℕ) (hm : m ≠ 0) :
    remProd (m.primeFactors.sort.map (fun p => (p, m.factorization p))) = m := by
  have h1 : ∀ L : List ℕ, L.Nodup →
      remProd (L.map (fun p => (p, m.factorization p))) = ∏ p ∈ L.toFinset, p ^ m.factorization p := by
    intro L hnd
    induction L with
    | nil => simp [remProd]
    | cons x xs ih =>
      obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, remProd, List.toFinset_cons]
      rw [Finset.prod_insert (by simpa using hx), ih hnd']
  rw [h1 _ (Finset.sort_nodup _ _)]
  have hto : m.primeFactors.sort.toFinset = m.primeFactors := by
    ext x; simp
  rw [hto]
  have hf := Nat.prod_factorization_pow_eq_self hm
  rwa [Finsupp.prod, Nat.support_factorization] at hf

lemma coprime_pow_remProd_map (m x : ℕ) (hx : x.Prime) :
    ∀ xs : List ℕ, (∀ y ∈ xs, y.Prime ∧ x < y) →
      Nat.Coprime (x ^ m.factorization x) (remProd (xs.map (fun p => (p, m.factorization p))))
  | [], _ => by simp [remProd]
  | y :: ys, h => by
    simp only [List.map_cons, remProd]
    have hy := h y (List.mem_cons_self ..)
    have c1 : Nat.Coprime (x ^ m.factorization x) (y ^ m.factorization y) :=
      (hx.coprime_iff_not_dvd.mpr fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hx hy.1).mp hd; omega).pow _ _
    exact c1.mul_right (coprime_pow_remProd_map m x hx ys (fun z hz => h z (List.mem_cons_of_mem y hz)))

lemma remSig_of_sort (m : ℕ) (hm : m ≠ 0) :
    remSig (m.primeFactors.sort.map (fun p => (p, m.factorization p))) = sigma 1 m := by
  have h1 : ∀ L : List ℕ, L.Pairwise (· < ·) → (∀ p ∈ L, p.Prime) →
      remSig (L.map (fun p => (p, m.factorization p))) =
        sigma 1 (remProd (L.map (fun p => (p, m.factorization p)))) := by
    intro L hpw hpr
    induction L with
    | nil => simp [remSig, remProd, isMultiplicative_sigma.map_one]
    | cons x xs ih =>
      obtain ⟨hxlt, hpw'⟩ := List.pairwise_cons.mp hpw
      have hx_pr : x.Prime := hpr x (List.mem_cons_self ..)
      have hxs_pr : ∀ p ∈ xs, p.Prime := fun p hp => hpr p (List.mem_cons_of_mem x hp)
      simp only [List.map_cons, remSig, remProd]
      have hcop := coprime_pow_remProd_map m x hx_pr xs (fun y hy => ⟨hxs_pr y hy, hxlt y hy⟩)
      rw [sigma_mul_coprime hcop, ← powSum_eq_sigma hx_pr, ih hpw' hxs_pr]
  rw [h1 _ m.primeFactors.sortedLT_sort.pairwise
      (fun p hp => Nat.prime_of_mem_primeFactors ((Finset.mem_sort (r := (· ≤ ·))).mp hp)),
      remProd_of_sort m hm]

theorem main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2.H2 := by
  intro b q j ha3_lo ha3_hi hb1 hq hq3 hcop_bq hlt_q
  dsimp only
  intro hsize hodd hab_n hprim h3n hcard
  set a3 := b.factorization 3
  set eq := j + 2
  have hb_ne0 : b ≠ 0 := by omega
  have h3pow_dvd : 3 ^ a3 ∣ b := Nat.ordProj_dvd b 3
  set m := b / 3 ^ a3
  have hb_eq : b = 3 ^ a3 * m := (Nat.mul_div_cancel' h3pow_dvd).symm
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) h3pow_dvd) (pow_pos (by omega) a3)
  have hm_ne0 : m ≠ 0 := hm_pos.ne'
  have hcop3m : Nat.Coprime 3 m := by
    refine Nat.prime_three.coprime_iff_not_dvd.mpr ?_
    intro h3m
    have hpow_succ : 3 ^ (a3 + 1) ∣ b := by
      obtain ⟨k, hk⟩ := h3m
      exact ⟨k, by rw [hb_eq, hk, pow_succ]; ring⟩
    have hle := (Nat.prime_three.pow_dvd_iff_le_factorization hb_ne0).mp hpow_succ
    omega
  have hcop_mq : Nat.Coprime m q := hcop_bq.coprime_dvd_left ⟨3 ^ a3, by rw [hb_eq, mul_comm]⟩
  have hcop3q : Nat.Coprime 3 q := by
    have h3b : 3 ∣ b := dvd_trans (dvd_pow_self 3 (by omega)) h3pow_dvd
    exact hcop_bq.coprime_dvd_left h3b
  have hcop_3am_q : Nat.Coprime (3 ^ a3 * m) q := by rwa [← hb_eq]
  have hm_odd : Odd m := by
    have hb_odd : Odd b := by
      rcases (Nat.odd_mul.mp hodd) with ⟨h1, _⟩; exact h1
    rw [hb_eq] at hb_odd
    exact (Nat.odd_mul.mp hb_odd).2
  have hpf_m_sub_b : m.primeFactors ⊆ b.primeFactors :=
    Nat.primeFactors_mono ⟨3 ^ a3, by rw [hb_eq, mul_comm]⟩ hb_ne0
  have hpf_m_bounds : ∀ p ∈ m.primeFactors, p.Prime ∧ 5 ≤ p ∧ p < q := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      intro h2; subst h2
      obtain ⟨k, hk⟩ := hm_odd
      obtain ⟨t, ht⟩ := hpdvd
      omega
    have hne3 : p ≠ 3 := by
      intro h3; subst h3
      exact (Nat.prime_three.coprime_iff_not_dvd.mp hcop3m) hpdvd
    have h5 : 5 ≤ p := by
      have := hpr.two_le
      have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hpr (by decide)
      omega
    exact ⟨hpr, h5, hlt_q p (hpf_m_sub_b hp)⟩
  have hpf_b_eq : b.primeFactors = insert 3 m.primeFactors := by
    rw [hb_eq, Nat.primeFactors_mul (pow_ne_zero a3 (by omega)) hm_ne0,
        Nat.primeFactors_pow 3 (by omega), Nat.prime_three.primeFactors]
    simp
  have hpf_n_eq : (b * q ^ eq).primeFactors = insert q (insert 3 m.primeFactors) := by
    rw [Nat.primeFactors_mul hb_ne0 (pow_ne_zero eq hq.ne_zero),
        Nat.primeFactors_pow q (by omega), hq.primeFactors, hpf_b_eq]
    simp [Finset.insert_comm]
  have hcard_m : 4 ≤ m.primeFactors.card := by
    rw [hpf_n_eq] at hcard
    have h1 : (insert q (insert 3 m.primeFactors)).card ≤ (insert 3 m.primeFactors).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : (insert 3 m.primeFactors).card ≤ m.primeFactors.card + 1 :=
      Finset.card_insert_le _ _
    omega
  set rem := m.primeFactors.sort.map (fun p => (p, m.factorization p))
  have hrem_prod : remProd rem = m := remProd_of_sort m hm_ne0
  have hrem_sig : remSig rem = sigma 1 m := remSig_of_sort m hm_ne0
  have hrem_valid : RemValid 5 q rem := by
    refine ⟨?_, ?_⟩
    · have hmap : rem.map Prod.fst = m.primeFactors.sort := by
        dsimp [rem]; simp [Function.comp_def]
      rw [hmap]
      exact m.primeFactors.sortedLT_sort.pairwise
    · intro pe hpe
      dsimp [rem] at hpe
      obtain ⟨p, hp_sort, rfl⟩ := List.mem_map.mp hpe
      have hp_mem : p ∈ m.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp hp_sort
      obtain ⟨hpr, h5, hltq⟩ := hpf_m_bounds p hp_mem
      exact ⟨hpr, h5, hltq, hpr.factorization_pos_of_dvd hm_ne0 (Nat.dvd_of_mem_primeFactors hp_mem)⟩
  have hrem_len : 4 ≤ rem.length := by
    dsimp [rem]; rw [List.length_map, Finset.length_sort]; exact hcard_m
  have h5_le_q : 5 ≤ q := by
    have hne : rem ≠ [] := by intro h; rw [h] at hrem_len; simp at hrem_len
    obtain ⟨pe, _, hpe⟩ := List.exists_cons_of_ne_nil hne
    have hi := hrem_valid.2 pe (by rw [hpe]; exact List.mem_cons_self ..)
    omega
  have hab_eq : 2 * (3 ^ a3 * (1 * remProd rem) * q ^ eq) <
      powSum 3 a3 * (sigma 1 1 * remSig rem) * powSum q eq := by
    have hsig_n : sigma 1 (b * q ^ eq) = powSum 3 a3 * sigma 1 m * powSum q eq := by
      rw [sigma_mul_coprime (hcop_bq.pow_right eq), hb_eq,
          sigma_mul_coprime (hcop3m.pow_left a3),
          ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma hq]
    have hab_raw : 2 * (b * q ^ eq) < sigma 1 (b * q ^ eq) := by
      rw [sigma_one_apply]
      exact Nat.abundant_iff_sum_divisors.mp hab_n
    rw [hsig_n, hb_eq] at hab_raw
    rw [hrem_prod, hrem_sig, one_mul, isMultiplicative_sigma.map_one, one_mul]
    exact hab_raw
  have hrew_n : b * q ^ eq = 3 ^ a3 * (1 * remProd rem) * q ^ eq := by
    rw [hb_eq, hrem_prod, one_mul]
  rw [hrew_n] at hsize hprim ⊢
  have hcop_q' : Nat.Coprime (3 ^ a3 * (1 * remProd rem)) q := by
    rw [hrem_prod, one_mul]; exact hcop_3am_q
  have hfac0 : FacOk 1 (sigma 1 1) [] := fun _ h => by simp at h
  have hok_all' : dfs 9 0 1 (sigma 1 1) [] PRIMES = true := by
    rw [isMultiplicative_sigma.map_one]; exact ok_all
  exact dfs_sound 9 0 1 5 a3 q eq [] PRIMES rem
    ha3_lo ha3_hi hq (by omega) (by omega) le_rfl h5_le_q (fun h => by omega)
    (by omega) primeCover_PRIMES hrem_valid (Nat.coprime_one_right 3) (Nat.coprime_one_left _)
    hcop_q' hsize hab_eq hprim hfac0 hok_all'

end OMA.OddWeirdR2H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2.H2 :=
  OMA.OddWeirdR2H2.main
