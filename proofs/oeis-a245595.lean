import OMAStatements.S_oeis_a245595

/-!
# Disproof of OEIS A245595 part (ii)

Sun's conjecture asserts that for every `n > 2`, `prime(n)` does not divide the Bell number
`B(2n)`. We exhibit the counterexample `n = 31350`, where `prime(31350) = 367597` and
`367597 ∣ B(62700)`.

* **Primality & index (`Nat.nth Nat.Prime 31349 = 367597`):** We construct the Sieve of Eratosthenes
  bitmask of primes `< 367597` using one geometric-series GMP `Nat` division per prime `q ≤ 607`,
  and count its set bits with a 32-bit-lane SWAR popcount.
* **Divisibility (`367597 ∣ B(62700)`):** From the Bell recurrence
  `B(n + 1) = ∑ k ≤ n, C(n, k) B(k)`, the exponential generating series
  `b(x) = ∑ (B(k) / k!) x^k` in `(ZMod p)[x]` is the unique solution to `b(0) = 1` and
  `b'(x) ≡ e(x) b(x) (mod x^m)` for `m < p`. We verify a packed base-`2^89` certificate for
  `e_k = 1 / k! mod p` (reconstructed from chunk boundary values) and `g_k = B(k) / k! mod p`
  (with `g_62700 = 0`), multiplying `e * g` in one Kronecker `Nat.mul` followed by lane-parallel
  Barrett reduction mod `p`.

All computations are checked purely by the Lean 4 kernel (only
standard axioms).
-/

namespace A245595Disproof

open Finset

private def P : ℕ := 367597
private def M : ℕ := 62700
private def N : ℕ := 62701
private def B : ℕ := 89
private def S : ℕ := 53
private def mu : ℕ := (1 <<< S) / P
private def maskB : ℕ := (1 <<< B) - 1
private def mask19 : ℕ := (1 <<< 19) - 1
private def K : ℕ := 11488

/-! ## Generic base-`2^w` lane helpers -/

private def onesW (w k : ℕ) : ℕ := ((1 <<< (k * w)) - 1) / ((1 <<< w) - 1)

private def limbW (w i X : ℕ) : ℕ := (X >>> (i * w)) &&& ((1 <<< w) - 1)

private lemma limbW_eq (w i X : ℕ) : limbW w i X = (X / 2 ^ (i * w)) % 2 ^ w := by
  simp [limbW, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]

private lemma sum_pow_mul_sub_one (w k : ℕ) :
    (∑ i ∈ range k, 2 ^ (i * w)) * (2 ^ w - 1) = 2 ^ (k * w) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, add_mul, ih, Nat.mul_sub_left_distrib, mul_one,
        show (k + 1) * w = k * w + w by ring, pow_add]
    have h1 : 1 ≤ 2 ^ (k * w) := Nat.one_le_two_pow
    have h2 : 2 ^ (k * w) ≤ 2 ^ (k * w) * 2 ^ w := Nat.le_mul_of_pos_right _ (by positivity)
    omega

private lemma onesW_eq_sum (w k : ℕ) (hw : 0 < w) :
    onesW w k = ∑ i ∈ range k, 2 ^ (i * w) := by
  have hd : 0 < 2 ^ w - 1 := by
    have : 1 < 2 ^ w := Nat.one_lt_pow hw.ne' (by norm_num)
    omega
  unfold onesW
  simp only [Nat.shiftLeft_eq, one_mul]
  rw [← sum_pow_mul_sub_one w k, Nat.mul_div_cancel _ hd]

private lemma onesW_lt (w k : ℕ) (hw : 0 < w) : onesW w k < 2 ^ (k * w) := by
  have hmul : onesW w k * (2 ^ w - 1) = 2 ^ (k * w) - 1 := by
    rw [onesW_eq_sum w k hw]; exact sum_pow_mul_sub_one w k
  have hd : 1 ≤ 2 ^ w - 1 := by
    have : 2 ≤ 2 ^ w :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  calc onesW w k ≤ onesW w k * (2 ^ w - 1) := Nat.le_mul_of_pos_right _ hd
    _ = 2 ^ (k * w) - 1 := hmul
    _ < 2 ^ (k * w) := Nat.sub_lt (by positivity) (by norm_num)

private lemma sum_limbs_lt (w k : ℕ) (a : ℕ → ℕ) (ha : ∀ i < k, a i < 2 ^ w) :
    ∑ i ∈ range k, a i * 2 ^ (i * w) < 2 ^ (k * w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, show (k + 1) * w = k * w + w by ring, pow_add]
    have h1 := ih (fun i hi => ha i (Nat.lt_succ_of_lt hi))
    have h2 : a k + 1 ≤ 2 ^ w := ha k (Nat.lt_succ_self k)
    calc ∑ i ∈ range k, a i * 2 ^ (i * w) + a k * 2 ^ (k * w)
        < 2 ^ (k * w) + a k * 2 ^ (k * w) := by omega
      _ = (a k + 1) * 2 ^ (k * w) := by ring
      _ ≤ 2 ^ w * 2 ^ (k * w) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (k * w) * 2 ^ w := mul_comm _ _

private lemma limbW_of_sum_eq (w k i : ℕ) (a : ℕ → ℕ) (ha : ∀ j < k, a j < 2 ^ w) :
    limbW w i (∑ j ∈ range k, a j * 2 ^ (j * w)) = if i < k then a i else 0 := by
  rw [limbW_eq]
  split_ifs with hi
  · have hsplit :
        ∑ j ∈ range k, a j * 2 ^ (j * w) =
          (∑ j ∈ range i, a j * 2 ^ (j * w)) +
          a i * 2 ^ (i * w) +
          (∑ j ∈ Ico (i + 1) k, a j * 2 ^ (j * w)) := by
      have h1 := sum_range_add_sum_Ico (fun j => a j * 2 ^ (j * w)) (show i ≤ k by omega)
      have h2 : ∑ j ∈ Ico i k, a j * 2 ^ (j * w) =
          a i * 2 ^ (i * w) + ∑ j ∈ Ico (i + 1) k, a j * 2 ^ (j * w) := by
        rw [← Finset.insert_Ico_add_one_left_eq_Ico hi, Finset.sum_insert (by simp)]
      omega
    have hlo : ∑ j ∈ range i, a j * 2 ^ (j * w) < 2 ^ (i * w) :=
      sum_limbs_lt w i a (fun j hj => ha j (lt_trans hj hi))
    have hhi_dvd : 2 ^ (i * w) * 2 ^ w ∣ ∑ j ∈ Ico (i + 1) k, a j * 2 ^ (j * w) := by
      apply dvd_sum; intro j hj
      have hpow : 2 ^ (i * w) * 2 ^ w ∣ 2 ^ (j * w) := by
        rw [← pow_add]
        apply Nat.pow_dvd_pow 2
        calc i * w + w = (i + 1) * w := by ring
          _ ≤ j * w := Nat.mul_le_mul_right w (mem_Ico.mp hj).1
      exact dvd_mul_of_dvd_right hpow (a j)
    rcases hhi_dvd with ⟨Q, hQ⟩
    rw [hsplit, hQ]
    have hrew :
        (∑ j ∈ range i, a j * 2 ^ (j * w)) + a i * 2 ^ (i * w) + 2 ^ (i * w) * 2 ^ w * Q =
          (∑ j ∈ range i, a j * 2 ^ (j * w)) + 2 ^ (i * w) * (a i + 2 ^ w * Q) := by ring
    rw [hrew, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha i hi)]
  · have hlt : ∑ j ∈ range k, a j * 2 ^ (j * w) < 2 ^ (i * w) :=
      lt_of_lt_of_le (sum_limbs_lt w k a ha)
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right w (by omega)))
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

private lemma sum_of_limbsW (w k X : ℕ) (hX : X < 2 ^ (k * w)) :
    X = ∑ i ∈ range k, limbW w i X * 2 ^ (i * w) := by
  induction k generalizing X with
  | zero =>
    simp only [zero_mul, pow_zero] at hX
    simp [Nat.lt_one_iff.mp hX]
  | succ k ih =>
    rw [sum_range_succ]
    have hdiv : X / 2 ^ (k * w) < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
          show w + k * w = (k + 1) * w by ring]
      exact hX
    have hmod : X % 2 ^ (k * w) < 2 ^ (k * w) := Nat.mod_lt _ (by positivity)
    have hrec := ih (X % 2 ^ (k * w)) hmod
    have hlimbs : ∀ i ∈ range k, limbW w i (X % 2 ^ (k * w)) = limbW w i X := by
      intro i hi
      have hik : i < k := mem_range.mp hi
      rw [limbW_eq, limbW_eq]
      have hdvd : 2 ^ (i * w) * 2 ^ w ∣ 2 ^ (k * w) := by
        rw [← pow_add, show i * w + w = (i + 1) * w by ring]
        exact Nat.pow_dvd_pow 2 (Nat.mul_le_mul_right w (by omega))
      rcases hdvd with ⟨q, hq⟩
      have hdecomp : X = X % 2 ^ (k * w) + 2 ^ (i * w) * (2 ^ w * (q * (X / 2 ^ (k * w)))) := by
        have h1 := (Nat.mod_add_div X (2 ^ (k * w))).symm
        calc X = X % 2 ^ (k * w) + 2 ^ (k * w) * (X / 2 ^ (k * w)) := h1
          _ = X % 2 ^ (k * w) + (2 ^ (i * w) * 2 ^ w * q) * (X / 2 ^ (k * w)) := by rw [hq]
          _ = X % 2 ^ (k * w) + 2 ^ (i * w) * (2 ^ w * (q * (X / 2 ^ (k * w)))) := by ring
      conv_rhs => rw [hdecomp]
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    have htop : limbW w k X = X / 2 ^ (k * w) := by
      rw [limbW_eq, Nat.mod_eq_of_lt hdiv]
    calc X = X % 2 ^ (k * w) + 2 ^ (k * w) * (X / 2 ^ (k * w)) := (Nat.mod_add_div X (2 ^ (k * w))).symm
      _ = (∑ i ∈ range k, limbW w i (X % 2 ^ (k * w)) * 2 ^ (i * w)) + limbW w k X * 2 ^ (k * w) := by
          rw [← hrec, htop, mul_comm (2 ^ (k * w))]
      _ = (∑ i ∈ range k, limbW w i X * 2 ^ (i * w)) + limbW w k X * 2 ^ (k * w) := by
          congr 1; exact sum_congr rfl fun i hi => by rw [hlimbs i hi]

private lemma limbW_onesW_mul (w k c i : ℕ) (hw : 0 < w) (hc : c < 2 ^ w) :
    limbW w i (onesW w k * c) = if i < k then c else 0 := by
  rw [onesW_eq_sum w k hw, sum_mul]
  have heq : ∑ j ∈ range k, 2 ^ (j * w) * c = ∑ j ∈ range k, c * 2 ^ (j * w) :=
    sum_congr rfl fun j _ => mul_comm _ _
  rw [heq]
  exact limbW_of_sum_eq w k i (fun _ => c) (fun _ _ => hc)

private lemma testBit_eq_limbW_testBit (w i j X : ℕ) (hj : j < w) :
    X.testBit (i * w + j) = (limbW w i X).testBit j := by
  rw [limbW_eq, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
      Nat.testBit_div_two_pow, add_comm]

private lemma limbW_and (w i X Y : ℕ) :
    limbW w i (X &&& Y) = limbW w i X &&& limbW w i Y := by
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < w
  · rw [Nat.testBit_and, ← testBit_eq_limbW_testBit w i j _ hj,
        ← testBit_eq_limbW_testBit w i j _ hj, ← testBit_eq_limbW_testBit w i j _ hj,
        Nat.testBit_and]
  · simp [limbW_eq, Nat.testBit_mod_two_pow, hj]

private lemma limbW_or (w i X Y : ℕ) :
    limbW w i (X ||| Y) = limbW w i X ||| limbW w i Y := by
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < w
  · rw [Nat.testBit_or, ← testBit_eq_limbW_testBit w i j _ hj,
        ← testBit_eq_limbW_testBit w i j _ hj, ← testBit_eq_limbW_testBit w i j _ hj,
        Nat.testBit_or]
  · simp [limbW_eq, Nat.testBit_mod_two_pow, hj]

private lemma limbW_shiftLeft_add (w t X i : ℕ) :
    limbW w i (X <<< (t * w)) = if i < t then 0 else limbW w (i - t) X := by
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < w
  · rw [← testBit_eq_limbW_testBit w i j _ hj, Nat.testBit_shiftLeft]
    split_ifs with hi
    · have : i * w + j < t * w :=
        calc i * w + j < i * w + w := by omega
          _ = (i + 1) * w := by ring
          _ ≤ t * w := Nat.mul_le_mul_right w (by omega)
      simp [this]
    · have hle : t * w ≤ i * w := Nat.mul_le_mul_right w (by omega)
      have hsub : i * w + j - t * w = (i - t) * w + j := by
        rw [Nat.sub_mul]; omega
      rw [decide_eq_true (show t * w ≤ i * w + j by omega), Bool.true_and, hsub,
          testBit_eq_limbW_testBit w (i - t) j X hj]
  · split_ifs <;> simp [limbW_eq, Nat.testBit_mod_two_pow, hj]

private lemma limbW_lt_pow (w i X : ℕ) : limbW w i X < 2 ^ w := by
  rw [limbW_eq]; exact Nat.mod_lt _ (by positivity)

private lemma limbW_eq_zero_of_lt (w i k X : ℕ) (hX : X < 2 ^ (k * w)) (hi : k ≤ i) :
    limbW w i X = 0 := by
  rw [limbW_eq]
  have hlt : X < 2 ^ (i * w) := lt_of_lt_of_le hX
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right w hi))
  simp [Nat.div_eq_of_lt hlt]

private lemma or_shift_lt_pow (w k1 k2 X Y : ℕ) (hX : X < 2 ^ (k1 * w)) (hY : Y < 2 ^ (k2 * w)) :
    X ||| (Y <<< (k1 * w)) < 2 ^ ((k1 + k2) * w) := by
  have hlt : 2 ^ ((k1 + k2) * w) = 2 ^ (k1 * w) * 2 ^ (k2 * w) := by rw [Nat.add_mul, pow_add]
  have h1 : X < 2 ^ ((k1 + k2) * w) :=
    lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right w (Nat.le_add_right _ _)))
  have h2 : Y <<< (k1 * w) < 2 ^ ((k1 + k2) * w) := by
    rw [hlt, Nat.shiftLeft_eq, mul_comm (2 ^ (k1 * w))]
    exact Nat.mul_lt_mul_of_pos_right hY (Nat.pos_of_ne_zero (by positivity))
  exact Nat.or_lt_two_pow h1 h2

private lemma limbW_or_shift (w t X Y i : ℕ) (hX : X < 2 ^ (t * w)) :
    limbW w i (X ||| (Y <<< (t * w))) = if i < t then limbW w i X else limbW w (i - t) Y := by
  rw [limbW_or, limbW_shiftLeft_add]
  split_ifs with hi
  · simp
  · rw [limbW_eq_zero_of_lt w i t X hX (by omega), Nat.zero_or]

private lemma limbW_mul_pow_mul (w k i c X : ℕ)
    (hX : X < 2 ^ (k * w)) (hc : ∀ j < k, limbW w j X * c < 2 ^ w) :
    limbW w i (X * c) = if i < k then limbW w i X * c else 0 := by
  have hsumX := sum_of_limbsW w k X hX
  conv_lhs => rw [hsumX]
  rw [sum_mul]
  have heq : ∑ j ∈ range k, limbW w j X * 2 ^ (j * w) * c =
      ∑ j ∈ range k, (limbW w j X * c) * 2 ^ (j * w) :=
    sum_congr rfl fun j _ => by ring
  rw [heq]
  exact limbW_of_sum_eq w k i (fun j => limbW w j X * c) hc

private lemma limbW_and_mask (w k X i : ℕ) :
    limbW w i (X &&& ((1 <<< (k * w)) - 1)) = if i < k then limbW w i X else 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < w
  · rw [← testBit_eq_limbW_testBit w i j _ hj, Nat.testBit_and,
        Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    split_ifs with hi
    · have hlt : i * w + j < k * w :=
        calc i * w + j < i * w + w := by omega
          _ = (i + 1) * w := by ring
          _ ≤ k * w := Nat.mul_le_mul_right w (by omega)
      rw [decide_eq_true hlt, Bool.and_true, testBit_eq_limbW_testBit w i j X hj]
    · have hge : ¬ i * w + j < k * w := by
        have : k * w ≤ i * w := Nat.mul_le_mul_right w (by omega)
        omega
      rw [decide_eq_false hge, Bool.and_false, Nat.zero_testBit]
  · split_ifs <;> simp [limbW_eq, Nat.testBit_mod_two_pow, hj]

/-! ## Part 1: `Nat.nth Nat.Prime 31349 = 367597` -/

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607]

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false
  else
    let rec go (d fuel : ℕ) : Bool :=
      match fuel with
      | 0 => true
      | f + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else go (d + 1) f
    go 2 n

private lemma go_sound (n d fuel : ℕ) (hd : 2 ≤ d) (hf : n < d + fuel)
    (h : isPrimeBool.go n d fuel = true) :
    ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    intro k hdk _ hdvd
    have hkn : k ≤ n := Nat.le_of_dvd (by nlinarith) hdvd
    omega
  | succ f ih =>
    unfold isPrimeBool.go at h
    by_cases hgt : d * d > n
    · intro k hdk hksq _
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte] at h
      by_cases hmod : n % d = 0
      · simp [hmod] at h
      · have hmod' : (n % d == 0) = false := by simp [hmod]
        simp only [hmod', Bool.false_eq_true, ↓reduceIte] at h
        intro k hdk hksq hdvd
        rcases eq_or_lt_of_le hdk with rfl | hlt
        · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) (by omega) (by omega) h k hlt hksq hdvd

private lemma go_complete (n d fuel : ℕ) (hp : Nat.Prime n) (hd : 2 ≤ d) :
    isPrimeBool.go n d fuel = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold isPrimeBool.go
    by_cases hgt : d * d > n
    · simp [hgt]
    · simp only [hgt, ↓reduceIte]
      have hndvd : ¬ d ∣ n := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hs
        · omega
        · subst hs; nlinarith
      have hne : n % d ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
      simp [hne]
      exact ih (d + 1) (by omega)

private lemma isPrimeBool_of_prime {n : ℕ} (hp : Nat.Prime n) : isPrimeBool n = true := by
  unfold isPrimeBool
  have h2 : ¬ n < 2 := by have := hp.two_le; omega
  simp only [h2, ↓reduceIte]
  exact go_complete n 2 n hp (by omega)

private lemma prime_of_isPrimeBool (n : ℕ) (h : isPrimeBool n = true) : Nat.Prime n := by
  unfold isPrimeBool at h
  by_cases h2 : n < 2
  · simp [h2] at h
  · simp only [h2, ↓reduceIte] at h
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun k hk2 hkn hdvd => ?_⟩
    by_cases hsq : k * k ≤ n
    · exact go_sound n 2 n (by omega) (by omega) h k hk2 hsq hdvd
    · have hq : n / k * k = n := Nat.div_mul_cancel hdvd
      have hq2 : 2 ≤ n / k := by
        by_contra hlt; push Not at hlt
        have : n / k < 2 := hlt
        interval_cases (n / k) <;> omega
      have hqsq : (n / k) * (n / k) ≤ n := by
        have hlt_k : n / k < k := by nlinarith
        nlinarith
      exact go_sound n 2 n (by omega) (by omega) h (n / k) hq2 hqsq ⟨k, by linarith⟩

private lemma smallPrimes_prime : ∀ q ∈ smallPrimes, Nat.Prime q := by
  have hall : smallPrimes.all isPrimeBool = true := by decide
  intro q hq
  exact prime_of_isPrimeBool q (List.all_eq_true.mp hall q hq)

private def checkRange (lo len : ℕ) : Bool :=
  match len with
  | 0 => true
  | l + 1 => (!isPrimeBool lo || smallPrimes.contains lo) && checkRange (lo + 1) l

private lemma checkRange_sound (lo len : ℕ) (h : checkRange lo len = true) :
    ∀ n, lo ≤ n → n < lo + len → isPrimeBool n = true → n ∈ smallPrimes := by
  induction len generalizing lo with
  | zero => intro n h1 h2; omega
  | succ l ih =>
    unfold checkRange at h
    simp only [Bool.and_eq_true] at h
    intro n h1 h2 hnp
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · have h0 := h.1
      rw [hnp, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at h0
      exact h0
    · exact ih (lo + 1) h.2 n hlt (by omega) hnp

private lemma mem_smallPrimes_of_prime_lt {n : ℕ} (hn : n < 608) (hp : Nat.Prime n) :
    n ∈ smallPrimes := by
  have h1 : checkRange 0 160 = true := by decide
  have h2 : checkRange 160 160 = true := by decide
  have h3 : checkRange 320 160 = true := by decide
  have h4 : checkRange 480 128 = true := by decide
  have hnp := isPrimeBool_of_prime hp
  by_cases c1 : n < 160
  · exact checkRange_sound 0 160 h1 n (by omega) (by omega) hnp
  · by_cases c2 : n < 320
    · exact checkRange_sound 160 160 h2 n (by omega) (by omega) hnp
    · by_cases c3 : n < 480
      · exact checkRange_sound 320 160 h3 n (by omega) (by omega) hnp
      · exact checkRange_sound 480 128 h4 n (by omega) (by omega) hnp

private lemma prime_P : Nat.Prime P := by
  have h1 : ∀ q ∈ smallPrimes, P % q ≠ 0 := by decide
  by_contra hnp
  have hmf : (Nat.minFac P).Prime := Nat.minFac_prime (by decide : P ≠ 1)
  have hsq : Nat.minFac P * Nat.minFac P ≤ P := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by decide : 0 < P) hnp
  have hlt : Nat.minFac P < 608 := by
    by_contra hge; push Not at hge
    have : 608 * 608 ≤ Nat.minFac P * Nat.minFac P := Nat.mul_le_mul hge hge
    norm_num [P] at this hsq
  exact h1 (Nat.minFac P) (mem_smallPrimes_of_prime_lt hlt hmf)
    (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd P))

private def multiplesMask (q lim : ℕ) : ℕ :=
  ((1 <<< (q * (lim / q + 1))) - (1 <<< (2 * q))) / ((1 <<< q) - 1)

private lemma testBit_multiplesMask (q lim k : ℕ) (hq : 2 ≤ q) (hlim : 2 * q ≤ lim) :
    (multiplesMask q lim).testBit k = decide (2 * q ≤ k ∧ k ≤ lim ∧ q ∣ k) := by
  have hcount : 2 ≤ lim / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have heq : multiplesMask q lim = onesW q (lim / q - 1) <<< (2 * q) := by
    unfold multiplesMask onesW
    simp only [Nat.shiftLeft_eq, one_mul]
    have hmul : q * (lim / q + 1) = (lim / q - 1) * q + 2 * q := by
      have : lim / q + 1 = (lim / q - 1) + 2 := by omega
      rw [this]; ring
    rw [hmul, pow_add, ← Nat.sub_one_mul, Nat.mul_div_right_comm]
    have hsum := sum_pow_mul_sub_one q (lim / q - 1)
    exact ⟨∑ i ∈ range (lim / q - 1), 2 ^ (i * q), by rw [← hsum, mul_comm]⟩
  rw [heq, Nat.testBit_shiftLeft]
  by_cases hlt : k < 2 * q
  · rw [decide_eq_false (show ¬ 2 * q ≤ k by omega), Bool.false_and]
    symm; exact decide_eq_false (fun h => by omega)
  · simp only [decide_eq_true (show 2 * q ≤ k by omega), Bool.true_and]
    set j := k - 2 * q
    have hj : 2 * q ≤ k := by omega
    have htb : (onesW q (lim / q - 1)).testBit j = decide (j / q < lim / q - 1 ∧ j % q = 0) := by
      have hdiv_lt : limbW q (j / q) (onesW q (lim / q - 1)) =
          if j / q < lim / q - 1 then 1 else 0 := by
        have := limbW_onesW_mul q (lim / q - 1) 1 (j / q) (by omega)
          (Nat.one_lt_pow (by omega) (by norm_num))
        simpa using this
      have hjeq : j = (j / q) * q + j % q := by rw [mul_comm]; exact (Nat.div_add_mod j q).symm
      rw [hjeq, testBit_eq_limbW_testBit q (j / q) (j % q) _ (Nat.mod_lt j (by omega)), hdiv_lt]
      rw [← hjeq]
      split_ifs with h1
      · cases hm : j % q with
        | zero => simp [h1]
        | succ r =>
          have h1f : (1 : ℕ).testBit (r + 1) = false :=
            Nat.testBit_lt_two_pow (by calc 1 < 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
          rw [h1f]
          have hmod_ne : (r + 1) % q ≠ 0 := by
            have := Nat.mod_lt j (show 0 < q by omega)
            rw [hm] at this
            rw [Nat.mod_eq_of_lt this]; omega
          simp
      · simp [h1]
    rw [htb, decide_eq_decide]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨hj, ?_, ?_⟩
      · have hje := Nat.div_add_mod j q; rw [h2, add_zero] at hje
        have hk_eq : k = (j / q + 2) * q := by
          have : (j / q + 2) * q = q * (j / q) + 2 * q := by ring
          omega
        calc k = (j / q + 2) * q := hk_eq
          _ ≤ (lim / q) * q := Nat.mul_le_mul_right q (by omega)
          _ ≤ lim := Nat.div_mul_le_self lim q
      · have hje := Nat.div_add_mod j q; rw [h2, add_zero] at hje
        exact ⟨j / q + 2, by
          have : q * (j / q + 2) = q * (j / q) + 2 * q := by ring
          omega⟩
    · rintro ⟨_, hkle, ⟨t, ht⟩⟩
      have ht2 : 2 ≤ t := by nlinarith
      have htl : t ≤ lim / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      have hjq : j = q * (t - 2) := by
        have : q * (t - 2) + 2 * q = q * t := by
          calc q * (t - 2) + 2 * q = q * ((t - 2) + 2) := by ring
            _ = q * t := by rw [Nat.sub_add_cancel ht2]
        omega
      rw [hjq, Nat.mul_div_cancel_left _ (by omega), Nat.mul_mod_right]
      exact ⟨by omega, rfl⟩

private def compMaskAux : List ℕ → ℕ
  | [] => 0
  | q :: qs => multiplesMask q 367596 ||| compMaskAux qs

private def compMask : ℕ := compMaskAux smallPrimes

private def primeMask : ℕ :=
  (((1 <<< 367595) - 1) <<< 2) &&& (compMask ^^^ ((1 <<< P) - 1))

private lemma testBit_compMaskAux (qs : List ℕ) (hqs : ∀ q ∈ qs, 2 ≤ q ∧ 2 * q ≤ 367596) (k : ℕ) :
    (compMaskAux qs).testBit k = true ↔ ∃ q ∈ qs, 2 * q ≤ k ∧ k ≤ 367596 ∧ q ∣ k := by
  induction qs with
  | nil => simp [compMaskAux]
  | cons q qs ih =>
    simp only [compMaskAux, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    have hq := hqs q (List.mem_cons_self ..)
    rw [testBit_multiplesMask q 367596 k hq.1 hq.2, decide_eq_true_eq,
        ih (fun r hr => hqs r (List.mem_cons_of_mem _ hr))]
    constructor
    · rintro (h | ⟨r, hr, hr'⟩)
      · exact ⟨q, Or.inl rfl, h⟩
      · exact ⟨r, Or.inr hr, hr'⟩
    · rintro ⟨r, rfl | hr, hr'⟩
      · exact Or.inl hr'
      · exact Or.inr ⟨r, hr, hr'⟩

private lemma testBit_primeMask_iff (k : ℕ) (hk : k < P) :
    primeMask.testBit k = true ↔ Nat.Prime k := by
  unfold primeMask
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft,
      Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
      Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_true hk, Bool.xor_true, Bool.not_eq_true', decide_eq_true_eq,
    Bool.and_eq_true]
  have hqs : ∀ q ∈ smallPrimes, 2 ≤ q ∧ 2 * q ≤ 367596 := by
    intro q hq
    have hp := smallPrimes_prime q hq
    have hle : q ≤ 607 := by
      have hall : smallPrimes.all (fun r => r ≤ 607) = true := by decide
      exact List.all_eq_true.mp hall q hq |> of_decide_eq_true
    exact ⟨hp.two_le, by omega⟩
  have hcomp := testBit_compMaskAux smallPrimes hqs k
  constructor
  · rintro ⟨⟨hk2, _⟩, hnc⟩
    have h2 : 2 ≤ k := by simpa using hk2
    by_contra hnp
    have hmf := Nat.minFac_prime (by omega : k ≠ 1)
    have hsq : Nat.minFac k * Nat.minFac k ≤ k := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < k) hnp
    have hlt608 : Nat.minFac k < 608 := by
      by_contra hge; push Not at hge
      have : 608 * 608 ≤ Nat.minFac k * Nat.minFac k := Nat.mul_le_mul hge hge
      have hP : P = 367597 := rfl
      omega
    have hcm : compMask.testBit k = true :=
      hcomp.mpr ⟨Nat.minFac k, mem_smallPrimes_of_prime_lt hlt608 hmf,
        by nlinarith [hmf.two_le], by norm_num [P] at hk; omega, Nat.minFac_dvd k⟩
    simp only [compMask] at hnc hcm
    rw [hnc] at hcm; exact Bool.noConfusion hcm
  · intro hp
    have h2 : 2 ≤ k := hp.two_le
    refine ⟨⟨by simp; exact h2, by norm_num [P] at hk; omega⟩, ?_⟩
    cases hcm : compMask.testBit k with
    | false => rfl
    | true =>
      rcases hcomp.mp hcm with ⟨q, hq, h2q, _, hdvd⟩
      have hqp := smallPrimes_prime q hq
      rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hs
      · linarith [hqp.two_le]
      · omega

private def swarPopcount (x k : ℕ) : ℕ :=
  let o1 := onesW 2 (k * 16)
  let o2 := onesW 4 (k * 8) * 3
  let o4 := onesW 8 (k * 4) * 15
  let o8 := onesW 16 (k * 2) * 255
  let o16 := onesW 32 k * 65535
  let o32 := onesW 32 k
  let x := x - ((x >>> 1) &&& o1)
  let x := (x &&& o2) + ((x >>> 2) &&& o2)
  let x := (x + (x >>> 4)) &&& o4
  let x := (x + (x >>> 8)) &&& o8
  let x := (x + (x >>> 16)) &&& o16
  ((x * o32) >>> ((k - 1) * 32)) &&& ((1 <<< 32) - 1)

private lemma swar_step2 (x n : ℕ) (hx : x < 2 ^ (n * 2)) :
    let y := x - ((x >>> 1) &&& onesW 2 n)
    y < 2 ^ (n * 2) ∧ ∀ i < n, limbW 2 i y = (x.testBit (2 * i)).toNat + (x.testBit (2 * i + 1)).toNat := by
  set o1 := onesW 2 n
  have hs1 : ∀ i < n, limbW 2 i ((x >>> 1) &&& o1) = (x.testBit (2 * i + 1)).toNat := by
    intro i hi
    rw [limbW_and]
    rw [show o1 = onesW 2 n * 1 by simp [o1]]
    rw [limbW_onesW_mul 2 n 1 i (by norm_num) (by norm_num)]
    simp only [hi, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro j
    cases j with
    | zero =>
      rw [Nat.testBit_and, ← testBit_eq_limbW_testBit 2 i 0 _ (by norm_num),
          Nat.testBit_shiftRight, show 1 + (i * 2 + 0) = 2 * i + 1 by omega]
      cases x.testBit (2 * i + 1) <;> simp
    | succ r =>
      have h1f : (1 : ℕ).testBit (r + 1) = false :=
        Nat.testBit_lt_two_pow (by calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
      have htb_f : ((x.testBit (2 * i + 1)).toNat).testBit (r + 1) = false := by
        cases x.testBit (2 * i + 1) <;>
        exact Nat.testBit_lt_two_pow (by calc _ < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_and, h1f, Bool.and_false, htb_f]
  have hval_i : ∀ i, limbW 2 i x = (x.testBit (2 * i)).toNat + 2 * (x.testBit (2 * i + 1)).toNat := by
    intro i
    have hlt4 : limbW 2 i x < 4 := limbW_lt_pow 2 i x
    have hb0 := testBit_eq_limbW_testBit 2 i 0 x (by norm_num)
    have hb1 := testBit_eq_limbW_testBit 2 i 1 x (by norm_num)
    simp only [show i * 2 + 0 = 2 * i by omega, show i * 2 + 1 = 2 * i + 1 by omega] at hb0 hb1
    rw [hb0, hb1]
    interval_cases limbW 2 i x <;> decide
  have hle_i : ∀ i < n, limbW 2 i ((x >>> 1) &&& o1) ≤ limbW 2 i x := fun i hi => by
    rw [hs1 i hi, hval_i i]; cases x.testBit (2 * i) <;> cases x.testBit (2 * i + 1) <;> simp
  have hsub_lt : ((x >>> 1) &&& o1) < 2 ^ (n * 2) :=
    lt_of_le_of_lt Nat.and_le_right (onesW_lt 2 n (by norm_num))
  have hsum_eq :
      x = (∑ i ∈ range n, (limbW 2 i x - limbW 2 i ((x >>> 1) &&& o1)) * 2 ^ (i * 2)) +
          ((x >>> 1) &&& o1) := by
    have h1 := sum_of_limbsW 2 n x hx
    have h2 := sum_of_limbsW 2 n ((x >>> 1) &&& o1) hsub_lt
    calc x = ∑ i ∈ range n, limbW 2 i x * 2 ^ (i * 2) := h1
      _ = ∑ i ∈ range n, (limbW 2 i x - limbW 2 i ((x >>> 1) &&& o1) +
            limbW 2 i ((x >>> 1) &&& o1)) * 2 ^ (i * 2) :=
          sum_congr rfl fun i hi => by rw [Nat.sub_add_cancel (hle_i i (mem_range.mp hi))]
      _ = (∑ i ∈ range n, (limbW 2 i x - limbW 2 i ((x >>> 1) &&& o1)) * 2 ^ (i * 2)) +
            ∑ i ∈ range n, limbW 2 i ((x >>> 1) &&& o1) * 2 ^ (i * 2) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => add_mul ..
      _ = (∑ i ∈ range n, (limbW 2 i x - limbW 2 i ((x >>> 1) &&& o1)) * 2 ^ (i * 2)) +
            ((x >>> 1) &&& o1) := by rw [← h2]
  have hyeq : x - ((x >>> 1) &&& o1) =
      ∑ i ∈ range n, (limbW 2 i x - limbW 2 i ((x >>> 1) &&& o1)) * 2 ^ (i * 2) := by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le _ _) hx, fun i hi => ?_⟩
  rw [hyeq, limbW_of_sum_eq 2 n i _ (fun j _ => lt_of_le_of_lt (Nat.sub_le _ _) (limbW_lt_pow 2 j x))]
  simp only [hi, ↓reduceIte, hs1 i hi, hval_i i]
  cases x.testBit (2 * i) <;> cases x.testBit (2 * i + 1) <;> norm_num

private lemma swar_pair_sum (w n x : ℕ) (hw : 0 < w)
    (_hx : x < 2 ^ (n * (2 * w))) (hbd : ∀ i < 2 * n, limbW w i x < 2 ^ w) :
    let m := onesW (2 * w) n * (2 ^ w - 1)
    let y := (x &&& m) + ((x >>> w) &&& m)
    y < 2 ^ (n * (2 * w)) ∧
    ∀ i < n, limbW (2 * w) i y = limbW w (2 * i) x + limbW w (2 * i + 1) x := by
  have hm_lt : 2 ^ w - 1 < 2 ^ (2 * w) := by
    have h1 : 2 ^ w < 2 ^ (2 * w) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    omega
  set m := onesW (2 * w) n * (2 ^ w - 1)
  have hlo_eq : ∀ i < n, limbW (2 * w) i (x &&& m) = limbW w (2 * i) x := by
    intro i hi
    rw [limbW_and, limbW_onesW_mul (2 * w) n (2 ^ w - 1) i (by omega) hm_lt]
    simp only [hi, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < w
    · rw [Nat.testBit_and, ← testBit_eq_limbW_testBit (2 * w) i j x (by omega),
          show i * (2 * w) + j = (2 * i) * w + j by ring,
          testBit_eq_limbW_testBit w (2 * i) j x hj,
          Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true]
    · by_cases hj2 : j < 2 * w
      · rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false hj, Bool.and_false]
        simp [limbW_eq, Nat.testBit_mod_two_pow, hj]
      · simp [limbW_eq, Nat.testBit_mod_two_pow, hj, hj2]
  have hhi_eq : ∀ i < n, limbW (2 * w) i ((x >>> w) &&& m) = limbW w (2 * i + 1) x := by
    intro i hi
    rw [limbW_and, limbW_onesW_mul (2 * w) n (2 ^ w - 1) i (by omega) hm_lt]
    simp only [hi, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < w
    · rw [Nat.testBit_and, ← testBit_eq_limbW_testBit (2 * w) i j (x >>> w) (by omega),
          Nat.testBit_shiftRight,
          show w + (i * (2 * w) + j) = (2 * i + 1) * w + j by ring,
          testBit_eq_limbW_testBit w (2 * i + 1) j x hj,
          Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true]
    · by_cases hj2 : j < 2 * w
      · rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false hj, Bool.and_false]
        simp [limbW_eq, Nat.testBit_mod_two_pow, hj]
      · simp [limbW_eq, Nat.testBit_mod_two_pow, hj, hj2]
  have hsum_bd : ∀ i < n, limbW w (2 * i) x + limbW w (2 * i + 1) x < 2 ^ (2 * w) := fun i hi => by
    have h1 := hbd (2 * i) (by omega)
    have h2 := hbd (2 * i + 1) (by omega)
    have hge2 : 2 ≤ 2 ^ w :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    have hpow : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) :=
      calc 2 ^ w + 2 ^ w = 2 * 2 ^ w := by ring
        _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ hge2
        _ = 2 ^ (2 * w) := by rw [← pow_add, show w + w = 2 * w by ring]
    omega
  have hm_bd : m < 2 ^ (n * (2 * w)) := by
    have heq_m : m = ∑ i ∈ range n, (2 ^ w - 1) * 2 ^ (i * (2 * w)) := by
      dsimp only [m]; rw [onesW_eq_sum (2 * w) n (by omega), sum_mul]
      exact sum_congr rfl fun i _ => mul_comm _ _
    rw [heq_m]; exact sum_limbs_lt (2 * w) n _ (fun _ _ => hm_lt)
  have hyeq : (x &&& m) + ((x >>> w) &&& m) =
      ∑ i ∈ range n, (limbW w (2 * i) x + limbW w (2 * i + 1) x) * 2 ^ (i * (2 * w)) := by
    rw [sum_of_limbsW (2 * w) n (x &&& m) (lt_of_le_of_lt Nat.and_le_right hm_bd),
        sum_of_limbsW (2 * w) n ((x >>> w) &&& m) (lt_of_le_of_lt Nat.and_le_right hm_bd),
        ← sum_add_distrib]
    exact sum_congr rfl fun i hi => by
      rw [← add_mul, hlo_eq i (mem_range.mp hi), hhi_eq i (mem_range.mp hi)]
  refine ⟨by rw [hyeq]; exact sum_limbs_lt (2 * w) n _ hsum_bd, fun i hi => ?_⟩
  rw [hyeq, limbW_of_sum_eq (2 * w) n i _ hsum_bd]; simp [hi]

private lemma swar_pair_fold (w n x : ℕ) (hw : 0 < w)
    (hx : x < 2 ^ (n * (2 * w)))
    (hnc : ∀ j < 2 * n, limbW w j x + limbW w (j + 1) x < 2 ^ w) :
    let m := onesW (2 * w) n * (2 ^ w - 1)
    let y := (x + (x >>> w)) &&& m
    y < 2 ^ (n * (2 * w)) ∧
    ∀ i < n, limbW (2 * w) i y = limbW w (2 * i) x + limbW w (2 * i + 1) x := by
  have hm_lt : 2 ^ w - 1 < 2 ^ (2 * w) := by
    have : 2 ^ w < 2 ^ (2 * w) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    omega
  set m := onesW (2 * w) n * (2 ^ w - 1)
  have hx2n : x < 2 ^ (2 * n * w) := by simpa [show 2 * n * w = n * (2 * w) by ring] using hx
  have hs_lt : x >>> w < 2 ^ (2 * n * w) := by
    rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hx2n
  have hsum_w : x + (x >>> w) =
      ∑ j ∈ range (2 * n), (limbW w j x + limbW w (j + 1) x) * 2 ^ (j * w) := by
    calc x + (x >>> w)
        = (∑ j ∈ range (2 * n), limbW w j x * 2 ^ (j * w)) +
            (∑ j ∈ range (2 * n), limbW w j (x >>> w) * 2 ^ (j * w)) := by
          rw [← sum_of_limbsW w (2 * n) x hx2n, ← sum_of_limbsW w (2 * n) (x >>> w) hs_lt]
      _ = ∑ j ∈ range (2 * n), (limbW w j x + limbW w (j + 1) x) * 2 ^ (j * w) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          rw [← add_mul]; congr 2
          rw [limbW_eq, limbW_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
              ← pow_add, show w + j * w = (j + 1) * w by ring]
  have hm_bd : m < 2 ^ (n * (2 * w)) := by
    have heq_m : m = ∑ i ∈ range n, (2 ^ w - 1) * 2 ^ (i * (2 * w)) := by
      dsimp only [m]; rw [onesW_eq_sum (2 * w) n (by omega), sum_mul]
      exact sum_congr rfl fun i _ => mul_comm _ _
    rw [heq_m]; exact sum_limbs_lt (2 * w) n _ (fun _ _ => hm_lt)
  refine ⟨lt_of_le_of_lt Nat.and_le_right hm_bd, fun i hi => ?_⟩
  rw [limbW_and, limbW_onesW_mul (2 * w) n (2 ^ w - 1) i (by omega) hm_lt]
  simp only [hi, ↓reduceIte]
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < w
  · rw [Nat.testBit_and, ← testBit_eq_limbW_testBit (2 * w) i j _ (by omega),
        show i * (2 * w) + j = (2 * i) * w + j by ring,
        testBit_eq_limbW_testBit w (2 * i) j _ hj,
        hsum_w, limbW_of_sum_eq w (2 * n) (2 * i) _ hnc]
    simp [show 2 * i < 2 * n by omega, Nat.testBit_two_pow_sub_one, hj]
  · have hsum_lt_j : limbW w (2 * i) x + limbW w (2 * i + 1) x < 2 ^ j :=
      lt_of_lt_of_le (hnc (2 * i) (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have htb_f : (limbW w (2 * i) x + limbW w (2 * i + 1) x).testBit j = false :=
      Nat.testBit_lt_two_pow hsum_lt_j
    by_cases hj2 : j < 2 * w
    · rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false hj, Bool.and_false, htb_f]
    · rw [htb_f]; simp [limbW_eq, Nat.testBit_mod_two_pow, hj2]

private lemma sum_chunks_eq (x w k : ℕ) :
    ∑ i ∈ range k, ∑ j ∈ range w, (x.testBit (w * i + j)).toNat =
      ((range (k * w)).filter (fun j => x.testBit j)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, show (k + 1) * w = k * w + w by ring, range_add,
        filter_union, card_union_of_disjoint]
    · congr 1
      rw [card_filter, sum_map]
      refine sum_congr rfl fun j _ => ?_
      simp only [addLeftEmbedding_apply, show k * w + j = w * k + j by ring]
      cases x.testBit (w * k + j) <;> simp
    · rw [Finset.disjoint_left]; intro a ha1 ha2
      simp only [mem_filter, mem_range, mem_map, addLeftEmbedding_apply] at ha1 ha2
      rcases ha2.1 with ⟨b, _, rfl⟩; omega

private lemma sum_testBit_double (x w i : ℕ) :
    (∑ j ∈ range w, (x.testBit (w * (2 * i) + j)).toNat) +
    (∑ j ∈ range w, (x.testBit (w * (2 * i + 1) + j)).toNat) =
    ∑ j ∈ range (2 * w), (x.testBit (2 * w * i + j)).toNat := by
  rw [show 2 * w = w + w by ring, sum_range_add]
  congr 1
  · exact sum_congr rfl fun j _ => by congr 2; ring
  · exact sum_congr rfl fun j _ => by congr 2; ring

private lemma swarPopcount_eq (x k : ℕ) (hk_pos : 0 < k) (hx : x < 2 ^ (k * 32)) (hsum_lt : k * 32 < 2 ^ 32) :
    swarPopcount x k = ((range (k * 32)).filter (fun j => x.testBit j)).card := by
  unfold swarPopcount
  set x1 := x - ((x >>> 1) &&& onesW 2 (k * 16))
  have ⟨hx1_lt, hx1⟩ := swar_step2 x (k * 16) (by simpa [show k * 16 * 2 = k * 32 by ring] using hx)
  set x2 := (x1 &&& (onesW 4 (k * 8) * 3)) + ((x1 >>> 2) &&& (onesW 4 (k * 8) * 3))
  have ⟨hx2_lt, hx2⟩ := swar_pair_sum 2 (k * 8) x1 (by norm_num)
    (by simpa [show k * 8 * 4 = k * 16 * 2 by ring] using hx1_lt)
    (fun i hi => by
      rw [hx1 i (by omega)]
      cases x.testBit (2 * i) <;> cases x.testBit (2 * i + 1) <;> norm_num)
  have hx2' : ∀ i < k * 8, limbW 4 i x2 = limbW 2 (2 * i) x1 + limbW 2 (2 * i + 1) x1 := hx2
  have hx2_bd : ∀ i < k * 8, limbW 4 i x2 ≤ 4 := fun i hi => by
    rw [hx2' i hi, hx1 (2 * i) (by omega), hx1 (2 * i + 1) (by omega)]
    cases x.testBit (2 * (2 * i)) <;> cases x.testBit (2 * (2 * i) + 1) <;>
    cases x.testBit (2 * (2 * i + 1)) <;> cases x.testBit (2 * (2 * i + 1) + 1) <;> norm_num
  have hx2_sum : ∀ i < k * 8, limbW 4 i x2 = ∑ j ∈ range 4, (x.testBit (4 * i + j)).toNat := by
    intro i hi
    rw [hx2' i hi, hx1 (2 * i) (by omega), hx1 (2 * i + 1) (by omega)]
    rw [show (4 : ℕ) = 2 + 2 by norm_num, sum_range_add, sum_range_succ, sum_range_succ,
        sum_range_zero, sum_range_succ, sum_range_succ, sum_range_zero]
    simp only [zero_add, show 4 * i + 0 = 2 * (2 * i) by ring,
      show 4 * i + 1 = 2 * (2 * i) + 1 by ring,
      show 4 * i + (2 + 0) = 2 * (2 * i + 1) by ring,
      show 4 * i + (2 + 1) = 2 * (2 * i + 1) + 1 by ring]
  set x3 := (x2 + (x2 >>> 4)) &&& (onesW 8 (k * 4) * 15)
  have ⟨hx3_lt, hx3⟩ := swar_pair_fold 4 (k * 4) x2 (by norm_num)
    (by simpa [show k * 4 * 8 = k * 8 * 4 by ring] using hx2_lt)
    (fun j hj => by
      have h1 := hx2_bd j (by omega)
      have h2 : limbW 4 (j + 1) x2 ≤ 4 := by
        by_cases hlt : j + 1 < k * 8
        · exact hx2_bd (j + 1) hlt
        · rw [limbW_eq_zero_of_lt 4 (j + 1) (k * 8) x2 hx2_lt (by omega)]; norm_num
      omega)
  have hx3' : ∀ i < k * 4, limbW 8 i x3 = limbW 4 (2 * i) x2 + limbW 4 (2 * i + 1) x2 := hx3
  have hx3_bd : ∀ i < k * 4, limbW 8 i x3 ≤ 8 := fun i hi => by
    rw [hx3' i hi]; have := hx2_bd (2 * i) (by omega); have := hx2_bd (2 * i + 1) (by omega); omega
  have hx3_sum : ∀ i < k * 4, limbW 8 i x3 = ∑ j ∈ range 8, (x.testBit (8 * i + j)).toNat := fun i hi => by
    rw [hx3' i hi, hx2_sum (2 * i) (by omega), hx2_sum (2 * i + 1) (by omega)]
    exact sum_testBit_double x 4 i
  set x4 := (x3 + (x3 >>> 8)) &&& (onesW 16 (k * 2) * 255)
  have ⟨hx4_lt, hx4⟩ := swar_pair_fold 8 (k * 2) x3 (by norm_num)
    (by simpa [show k * 2 * 16 = k * 4 * 8 by ring] using hx3_lt)
    (fun j hj => by
      have h1 := hx3_bd j (by omega)
      have h2 : limbW 8 (j + 1) x3 ≤ 8 := by
        by_cases hlt : j + 1 < k * 4
        · exact hx3_bd (j + 1) hlt
        · rw [limbW_eq_zero_of_lt 8 (j + 1) (k * 4) x3 hx3_lt (by omega)]; norm_num
      omega)
  have hx4' : ∀ i < k * 2, limbW 16 i x4 = limbW 8 (2 * i) x3 + limbW 8 (2 * i + 1) x3 := hx4
  have hx4_bd : ∀ i < k * 2, limbW 16 i x4 ≤ 16 := fun i hi => by
    rw [hx4' i hi]; have := hx3_bd (2 * i) (by omega); have := hx3_bd (2 * i + 1) (by omega); omega
  have hx4_sum : ∀ i < k * 2, limbW 16 i x4 = ∑ j ∈ range 16, (x.testBit (16 * i + j)).toNat := fun i hi => by
    rw [hx4' i hi, hx3_sum (2 * i) (by omega), hx3_sum (2 * i + 1) (by omega)]
    exact sum_testBit_double x 8 i
  set x5 := (x4 + (x4 >>> 16)) &&& (onesW 32 k * 65535)
  have ⟨hx5_lt, hx5⟩ := swar_pair_fold 16 k x4 (by norm_num)
    (by simpa [show k * 32 = k * 2 * 16 by ring] using hx4_lt)
    (fun j hj => by
      have h1 := hx4_bd j (by omega)
      have h2 : limbW 16 (j + 1) x4 ≤ 16 := by
        by_cases hlt : j + 1 < k * 2
        · exact hx4_bd (j + 1) hlt
        · rw [limbW_eq_zero_of_lt 16 (j + 1) (k * 2) x4 hx4_lt (by omega)]; norm_num
      omega)
  have hx5' : ∀ i < k, limbW 32 i x5 = limbW 16 (2 * i) x4 + limbW 16 (2 * i + 1) x4 := hx5
  have hx5_bd : ∀ i < k, limbW 32 i x5 ≤ 32 := fun i hi => by
    rw [hx5' i hi]; have := hx4_bd (2 * i) (by omega); have := hx4_bd (2 * i + 1) (by omega); omega
  have hx5_sum : ∀ i < k, limbW 32 i x5 = ∑ j ∈ range 32, (x.testBit (32 * i + j)).toNat := fun i hi => by
    rw [hx5' i hi, hx4_sum (2 * i) (by omega), hx4_sum (2 * i + 1) (by omega)]
    exact sum_testBit_double x 16 i
  have htotal : ∑ i ∈ range k, limbW 32 i x5 =
      ((range (k * 32)).filter (fun j => x.testBit j)).card := by
    rw [sum_congr rfl fun i hi => hx5_sum i (mem_range.mp hi)]
    exact sum_chunks_eq x 32 k
  have hsum_le : ∑ i ∈ range k, limbW 32 i x5 ≤ k * 32 := by
    calc ∑ i ∈ range k, limbW 32 i x5 ≤ ∑ _i ∈ range k, 32 :=
          sum_le_sum fun i hi => hx5_bd i (mem_range.mp hi)
      _ = k * 32 := by simp
  have hprod : limbW 32 (k - 1) (x5 * onesW 32 k) = ∑ i ∈ range k, limbW 32 i x5 := by
    let c (s : ℕ) : ℕ := ∑ i ∈ range k, if i ≤ s ∧ s - i < k then limbW 32 i x5 else 0
    have hmul_eq : x5 * onesW 32 k = ∑ s ∈ range (2 * k - 1), c s * 2 ^ (s * 32) := by
      conv_lhs => rw [sum_of_limbsW 32 k x5 hx5_lt, onesW_eq_sum 32 k (by norm_num)]
      rw [sum_mul_sum]
      have h1 : ∑ i ∈ range k, ∑ j ∈ range k, limbW 32 i x5 * 2 ^ (i * 32) * 2 ^ (j * 32) =
          ∑ i ∈ range k, ∑ s ∈ range (2 * k - 1),
            (if i ≤ s ∧ s - i < k then limbW 32 i x5 else 0) * 2 ^ (s * 32) := by
        refine sum_congr rfl fun i hi => ?_
        have hik : i < k := mem_range.mp hi
        have hstep : ∑ s ∈ range (2 * k - 1),
            (if i ≤ s ∧ s - i < k then limbW 32 i x5 else 0) * 2 ^ (s * 32) =
            ∑ s ∈ (range (2 * k - 1)).filter (fun s => i ≤ s ∧ s - i < k),
              limbW 32 i x5 * 2 ^ (s * 32) := by
          rw [sum_filter]; exact sum_congr rfl fun s _ => by split_ifs <;> simp
        rw [hstep]
        refine sum_bij (fun j _ => i + j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_filter, mem_range] at hj ⊢; omega
        · intro j1 _ j2 _ heq; omega
        · intro s hs; simp only [mem_filter, mem_range] at hs
          exact ⟨s - i, mem_range.mpr hs.2.2, by omega⟩
        · intro j _; rw [mul_assoc, ← pow_add, ← Nat.add_mul]
      rw [h1, sum_comm]
      exact sum_congr rfl fun s _ => (sum_mul _ _ _).symm
    have hcs_lt : ∀ s, c s < 2 ^ 32 := fun s => by
      have : c s ≤ ∑ i ∈ range k, limbW 32 i x5 := sum_le_sum fun i _ => by split_ifs <;> omega
      omega
    have hck : c (k - 1) = ∑ i ∈ range k, limbW 32 i x5 :=
      sum_congr rfl fun i hi => by
        have := mem_range.mp hi
        simp [show i ≤ k - 1 ∧ k - 1 - i < k by omega]
    rw [hmul_eq, limbW_of_sum_eq 32 (2 * k - 1) (k - 1) c (fun s _ => hcs_lt s)]
    simp [show k - 1 < 2 * k - 1 by omega, hck]
  change limbW 32 (k - 1) (x5 * onesW 32 k) = _
  rw [hprod, htotal]

private lemma primeMask_lt : primeMask < 2 ^ (K * 32) := by
  have h1 : (2 ^ 367595 - 1) * 2 ^ 2 < 2 ^ 367595 * 2 ^ 2 :=
    Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos 367595) Nat.one_pos) (by norm_num)
  have h2 : (2 ^ 367595 - 1) * 2 ^ 2 < 2 ^ (K * 32) :=
    calc (2 ^ 367595 - 1) * 2 ^ 2 < 2 ^ 367595 * 2 ^ 2 := h1
      _ = 2 ^ 367597 := by rw [← pow_add]
      _ ≤ 2 ^ (K * 32) := Nat.pow_le_pow_right (by norm_num) (by norm_num [K])
  have hle : primeMask ≤ ((1 <<< 367595) - 1) <<< 2 := by
    unfold primeMask; exact Nat.and_le_left
  calc primeMask ≤ ((1 <<< 367595) - 1) <<< 2 := hle
    _ = (2 ^ 367595 - 1) * 2 ^ 2 := by rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
    _ < 2 ^ (K * 32) := h2

set_option maxRecDepth 2000 in
private theorem swar_primeMask_val : swarPopcount primeMask K = 31349 := rfl

private theorem count_prime_P : Nat.count Nat.Prime P = 31349 := by
  rw [Nat.count_eq_card_filter_range]
  have hfilter : (range P).filter Nat.Prime = (range (K * 32)).filter (fun j => primeMask.testBit j) := by
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hj, hp⟩
      exact ⟨by norm_num [P, K] at hj ⊢; omega, (testBit_primeMask_iff j hj).mpr hp⟩
    · rintro ⟨_, htb⟩
      have hlt : j < P := by
        by_contra hge; push Not at hge
        have : primeMask.testBit j = false := by
          unfold primeMask
          rw [Nat.testBit_and, Nat.testBit_shiftLeft]
          simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one,
            show ¬ j - 2 < 367595 by norm_num [P] at hge; omega]
        simp [this] at htb
      exact ⟨hlt, (testBit_primeMask_iff j hlt).mp htb⟩
  rw [hfilter, ← swarPopcount_eq primeMask K (by norm_num [K]) primeMask_lt (by norm_num [K]), swar_primeMask_val]

private theorem nth_prime_31349 : Nat.nth Nat.Prime 31349 = P := by
  rw [← count_prime_P]
  exact Nat.nth_count prime_P

/-! ## Part 2: Bell number recurrence on `Finpartition` -/

private lemma bell_zero : OMA.S_oeis_a245595.bell 0 = 1 := by
  unfold OMA.S_oeis_a245595.bell
  have huniq : Unique (Finpartition (univ : Finset (Fin 0))) := by
    refine ⟨⟨⊥⟩, fun Q => ?_⟩
    ext S
    simp only [Finpartition.parts_bot, Finset.univ_eq_empty, map_empty, notMem_empty, iff_false]
    intro hS
    exact Q.nonempty_of_mem_parts hS |>.ne_empty
      (Finset.subset_empty.mp (by simp))
  exact Fintype.card_unique

private noncomputable def finpartitionEquivOfCardEq {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} (e : {x // x ∈ s} ≃ {y // y ∈ t}) :
    Finpartition s ≃ Finpartition t := by
  classical
  let mapF (A : Finset α) : Finset β := t.filter (fun y => ∃ hy : y ∈ t, (e.symm ⟨y, hy⟩).val ∈ A)
  let mapG (B : Finset β) : Finset α := s.filter (fun x => ∃ hx : x ∈ s, (e ⟨x, hx⟩).val ∈ B)
  exact {
    toFun := fun Q =>
      { parts := Q.parts.image mapF
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro A hA B hB hAB
          rcases mem_image.mp hA with ⟨SA, hSA, rfl⟩
          rcases mem_image.mp hB with ⟨SB, hSB, rfl⟩
          have hne : SA ≠ SB := fun he => hAB (by rw [he])
          change Disjoint (mapF SA) (mapF SB)
          rw [Finset.disjoint_left]; intro y hyA hyB
          simp only [mapF, mem_filter] at hyA hyB
          rcases hyA with ⟨_, hyt, hA'⟩; rcases hyB with ⟨_, _, hB'⟩
          exact Finset.disjoint_left.mp (Q.disjoint hSA hSB hne) hA' hB'
        sup_parts := by
          ext y
          simp only [Finset.sup_eq_biUnion, id_eq, mem_biUnion, mem_image]
          constructor
          · rintro ⟨_, ⟨_, _, rfl⟩, hy⟩; exact (mem_filter.mp hy).1
          · intro hyt
            let x := e.symm ⟨y, hyt⟩
            exact ⟨mapF (Q.part x.val), ⟨Q.part x.val, Q.part_mem.mpr x.property, rfl⟩,
              mem_filter.mpr ⟨hyt, hyt, Q.mem_part x.property⟩⟩
        bot_notMem := by
          intro hb
          rcases mem_image.mp hb with ⟨S, hS, hSe⟩
          rcases Q.nonempty_of_mem_parts hS with ⟨x, hx⟩
          have hxs : x ∈ s := Q.subset hS hx
          have hmem : (e ⟨x, hxs⟩).val ∈ mapF S := by
            simp only [mapF, mem_filter]
            exact ⟨(e ⟨x, hxs⟩).property, (e ⟨x, hxs⟩).property, by simp [hx]⟩
          rw [show mapF S = ∅ from hSe] at hmem; exact notMem_empty _ hmem }
    invFun := fun R =>
      { parts := R.parts.image mapG
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro A hA B hB hAB
          rcases mem_image.mp hA with ⟨SA, hSA, rfl⟩
          rcases mem_image.mp hB with ⟨SB, hSB, rfl⟩
          have hne : SA ≠ SB := fun he => hAB (by rw [he])
          change Disjoint (mapG SA) (mapG SB)
          rw [Finset.disjoint_left]; intro x hxA hxB
          simp only [mapG, mem_filter] at hxA hxB
          rcases hxA with ⟨_, hxs, hA'⟩; rcases hxB with ⟨_, _, hB'⟩
          exact Finset.disjoint_left.mp (R.disjoint hSA hSB hne) hA' hB'
        sup_parts := by
          ext x
          simp only [Finset.sup_eq_biUnion, id_eq, mem_biUnion, mem_image]
          constructor
          · rintro ⟨_, ⟨_, _, rfl⟩, hx⟩; exact (mem_filter.mp hx).1
          · intro hxs
            let y := e ⟨x, hxs⟩
            exact ⟨mapG (R.part y.val), ⟨R.part y.val, R.part_mem.mpr y.property, rfl⟩,
              mem_filter.mpr ⟨hxs, hxs, R.mem_part y.property⟩⟩
        bot_notMem := by
          intro hb
          rcases mem_image.mp hb with ⟨S, hS, hSe⟩
          rcases R.nonempty_of_mem_parts hS with ⟨y, hy⟩
          have hyt : y ∈ t := R.subset hS hy
          have hmem : (e.symm ⟨y, hyt⟩).val ∈ mapG S := by
            simp only [mapG, mem_filter]
            exact ⟨(e.symm ⟨y, hyt⟩).property, (e.symm ⟨y, hyt⟩).property, by simp [hy]⟩
          rw [show mapG S = ∅ from hSe] at hmem; exact notMem_empty _ hmem }
    left_inv := fun Q => by
      apply Finpartition.ext; ext A; simp only [mem_image]
      constructor
      · rintro ⟨B, ⟨A', hA', rfl⟩, rfl⟩
        have hEq : mapG (mapF A') = A' := by
          ext x; simp only [mapG, mapF, mem_filter]
          constructor
          · rintro ⟨_, hxs, _, _, h⟩; simpa using h
          · intro hx; exact ⟨Q.subset hA' hx, Q.subset hA' hx, (e ⟨x, Q.subset hA' hx⟩).property,
              (e ⟨x, Q.subset hA' hx⟩).property, by simpa using hx⟩
        rwa [hEq]
      · intro hA
        refine ⟨mapF A, ⟨A, hA, rfl⟩, ?_⟩
        ext x; simp only [mapG, mapF, mem_filter]
        constructor
        · rintro ⟨_, hxs, _, _, h⟩; simpa using h
        · intro hx; exact ⟨Q.subset hA hx, Q.subset hA hx, (e ⟨x, Q.subset hA hx⟩).property,
            (e ⟨x, Q.subset hA hx⟩).property, by simpa using hx⟩
    right_inv := fun R => by
      apply Finpartition.ext; ext B; simp only [mem_image]
      constructor
      · rintro ⟨A, ⟨B', hB', rfl⟩, rfl⟩
        have hEq : mapF (mapG B') = B' := by
          ext y; simp only [mapF, mapG, mem_filter]
          constructor
          · rintro ⟨_, hyt, _, _, h⟩; simpa using h
          · intro hy; exact ⟨R.subset hB' hy, R.subset hB' hy, (e.symm ⟨y, R.subset hB' hy⟩).property,
              (e.symm ⟨y, R.subset hB' hy⟩).property, by simpa using hy⟩
        rwa [hEq]
      · intro hB
        refine ⟨mapG B, ⟨B, hB, rfl⟩, ?_⟩
        ext y; simp only [mapF, mapG, mem_filter]
        constructor
        · rintro ⟨_, hyt, _, _, h⟩; simpa using h
        · intro hy; exact ⟨R.subset hB hy, R.subset hB hy, (e.symm ⟨y, R.subset hB hy⟩).property,
            (e.symm ⟨y, R.subset hB hy⟩).property, by simpa using hy⟩ }

private lemma bell_succ (n : ℕ) :
    OMA.S_oeis_a245595.bell (n + 1) =
      ∑ k ∈ range (n + 1), n.choose k * OMA.S_oeis_a245595.bell k := by
  let splitEquiv : Finpartition (univ : Finset (Fin (n + 1))) ≃
      Σ T : Finset (Fin n), Finpartition (T.map Fin.castSuccEmb) :=
    { toFun := fun Q =>
        let T := univ.filter (fun i : Fin n => i.castSucc ∉ Q.part (Fin.last n))
        have hTU : T.map Fin.castSuccEmb = univ \ Q.part (Fin.last n) := by
          ext x
          simp only [mem_map, T, mem_filter, mem_univ, true_and, mem_sdiff]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hx
            have hxl : x ≠ Fin.last n := fun he => hx (he ▸ Q.mem_part (mem_univ _))
            rcases Fin.exists_castSucc_eq.mpr hxl with ⟨i, rfl⟩
            exact ⟨i, hx, rfl⟩
        ⟨T, {
          parts := Q.parts.erase (Q.part (Fin.last n))
          supIndep := Q.supIndep.subset (erase_subset _ _)
          sup_parts := by
            rw [hTU]
            ext x
            simp only [Finset.sup_eq_biUnion, mem_biUnion, mem_erase, mem_sdiff, mem_univ, true_and]
            constructor
            · rintro ⟨S, ⟨hSne, hSm⟩, hxS⟩ hxlast
              exact hSne (Q.eq_of_mem_parts hSm (Q.part_mem.mpr (mem_univ _)) hxS hxlast)
            · intro hnot
              refine ⟨Q.part x, ⟨?_, Q.part_mem.mpr (mem_univ _)⟩, Q.mem_part (mem_univ _)⟩
              intro heq; exact hnot (heq ▸ Q.mem_part (mem_univ _))
          bot_notMem := fun hb => Q.bot_notMem (mem_of_mem_erase hb) }⟩
      invFun := fun ⟨T, R⟩ =>
        let S0 := univ \ T.map Fin.castSuccEmb
        { parts := insert S0 R.parts
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro A hA B hB hAB
            rw [mem_coe, mem_insert] at hA hB
            rcases hA with rfl | hA <;> rcases hB with rfl | hB
            · exact (hAB rfl).elim
            · exact disjoint_sdiff_self_left.mono_right (R.subset hB)
            · exact disjoint_sdiff_self_right.mono_left (R.subset hA)
            · exact R.disjoint hA hB hAB
          sup_parts := by
            rw [sup_insert, id_eq, R.sup_parts, sdiff_sup_cancel (subset_univ _)]
          bot_notMem := by
            simp only [mem_insert, not_or]
            refine ⟨fun hS0 => ?_, R.bot_notMem⟩
            have hl : Fin.last n ∈ S0 := by
              simp only [S0, mem_sdiff, mem_univ, true_and, mem_map, not_exists, not_and]
              intro i _; exact (Fin.castSucc_lt_last i).ne
            rw [← hS0] at hl; exact notMem_empty _ hl }
      left_inv := fun Q => by
        ext S
        have hS0 : univ \ (univ.filter (fun i : Fin n => i.castSucc ∉ Q.part (Fin.last n))).map Fin.castSuccEmb =
            Q.part (Fin.last n) := by
          ext x
          simp only [mem_sdiff, mem_univ, true_and, mem_map, mem_filter, not_exists, not_and]
          by_cases hxl : x = Fin.last n
          · subst hxl; simp only [Q.mem_part (mem_univ _), iff_true]
            intro i _; exact (Fin.castSucc_lt_last i).ne
          · rcases Fin.exists_castSucc_eq.mpr hxl with ⟨i, rfl⟩
            exact ⟨fun h => by_contra fun hni => h i hni rfl,
              fun hi j hnj heq => by cases Fin.castSucc_inj.mp heq; exact hnj hi⟩
        dsimp only
        rw [mem_insert, mem_erase, hS0]
        constructor
        · rintro (rfl | ⟨_, hS⟩)
          · exact Q.part_mem.mpr (mem_univ _)
          · exact hS
        · intro hS
          by_cases h : S = Q.part (Fin.last n)
          · exact Or.inl h
          · exact Or.inr ⟨h, hS⟩
      right_inv := fun ⟨T, R⟩ => by
        set S0 := univ \ T.map Fin.castSuccEmb
        have hl : Fin.last n ∈ S0 := by
          simp only [S0, mem_sdiff, mem_univ, true_and, mem_map, not_exists, not_and]
          intro i _; exact (Fin.castSucc_lt_last i).ne
        have hpart : ∀ (Q : Finpartition (univ : Finset (Fin (n + 1)))),
            Q.parts = insert S0 R.parts → Q.part (Fin.last n) = S0 := fun Q hQ =>
          Q.part_eq_of_mem (hQ ▸ mem_insert_self _ _) hl
        have hTeq : univ.filter (fun i : Fin n => i.castSucc ∉ S0) = T := by
          ext i; simp [S0]
        have hS0_not : S0 ∉ R.parts := fun hm => by
          have hmem := R.subset hm hl
          simp only [mem_map] at hmem
          rcases hmem with ⟨i, _, hi⟩
          exact (Fin.castSucc_lt_last i).ne hi
        have hRe : (insert S0 R.parts).erase S0 = R.parts := erase_insert hS0_not
        let Q : Finpartition (univ : Finset (Fin (n + 1))) :=
          { parts := insert S0 R.parts
            supIndep := by
              rw [Finset.supIndep_iff_pairwiseDisjoint]
              intro A hA B hB hAB
              rw [mem_coe, mem_insert] at hA hB
              rcases hA with rfl | hA <;> rcases hB with rfl | hB
              · exact (hAB rfl).elim
              · exact disjoint_sdiff_self_left.mono_right (R.subset hB)
              · exact disjoint_sdiff_self_right.mono_left (R.subset hA)
              · exact R.disjoint hA hB hAB
            sup_parts := by rw [sup_insert, id_eq, R.sup_parts, sdiff_sup_cancel (subset_univ _)]
            bot_notMem := by
              simp only [mem_insert, not_or]
              refine ⟨fun hS0 => ?_, R.bot_notMem⟩
              have hl' : Fin.last n ∈ S0 := hl
              rw [← hS0] at hl'; exact notMem_empty _ hl' }
        have hQp : Q.part (Fin.last n) = S0 := hpart Q rfl
        have hfst : univ.filter (fun i : Fin n => i.castSucc ∉ Q.part (Fin.last n)) = T := by
          rw [hQp, hTeq]
        have hTmap : (univ.filter (fun i : Fin n => i.castSucc ∉ Q.part (Fin.last n))).map Fin.castSuccEmb =
            T.map Fin.castSuccEmb := congrArg (fun X : Finset (Fin n) => X.map Fin.castSuccEmb) hfst
        refine Sigma.ext hfst ?_
        have hcast_parts : ∀ {s t : Finset (Fin (n + 1))} (hst : s = t) (P : Finpartition s),
            (cast (congrArg Finpartition hst) P).parts = P.parts := fun hst P => by subst hst; rfl
        exact heq_of_cast_eq (e := congrArg Finpartition hTmap)
          (Finpartition.ext (by rw [hcast_parts hTmap]; dsimp only [Q]; rw [hQp, hRe])) }
  have hcard : OMA.S_oeis_a245595.bell (n + 1) =
      ∑ T : Finset (Fin n), OMA.S_oeis_a245595.bell T.card := by
    unfold OMA.S_oeis_a245595.bell
    rw [Fintype.card_congr splitEquiv, Fintype.card_sigma]
    refine sum_congr rfl fun T _ => ?_
    let f : {i // i ∈ T} → {x // x ∈ T.map Fin.castSuccEmb} :=
      fun ⟨i, hi⟩ => ⟨i.castSucc, mem_map.mpr ⟨i, hi, rfl⟩⟩
    have hf : Function.Bijective f :=
      ⟨fun ⟨i1, _⟩ ⟨i2, _⟩ h => Subtype.ext (Fin.castSucc_inj.mp (congrArg Subtype.val h)),
       fun ⟨x, hx⟩ => by rcases mem_map.mp hx with ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩⟩
    let e : {x // x ∈ T.map Fin.castSuccEmb} ≃ {j // j ∈ (univ : Finset (Fin T.card))} :=
      (Equiv.ofBijective f hf).symm.trans
        ((Fintype.equivFinOfCardEq (by simp)).trans
          (Equiv.subtypeUnivEquiv mem_univ).symm)
    exact Fintype.card_congr (finpartitionEquivOfCardEq e)
  rw [hcard]
  have hgroup : ∑ T : Finset (Fin n), OMA.S_oeis_a245595.bell T.card =
      ∑ k ∈ range (n + 1), ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
        OMA.S_oeis_a245595.bell T.card := by
    rw [← sum_biUnion]
    · congr 1
      ext T; simp only [mem_univ, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and, true_iff]
      exact ⟨T.card, Nat.lt_succ_of_le (by simpa using card_le_univ T), rfl⟩
    · intro k1 _ k2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro T h1 h2
      rw [mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hgroup]
  refine sum_congr rfl fun k _ => ?_
  calc ∑ T ∈ (univ : Finset (Fin n)).powersetCard k, OMA.S_oeis_a245595.bell T.card
      = ∑ _T ∈ (univ : Finset (Fin n)).powersetCard k, OMA.S_oeis_a245595.bell k :=
        sum_congr rfl fun T hT => by rw [(mem_powersetCard.mp hT).2]
    _ = ((univ : Finset (Fin n)).powersetCard k).card * OMA.S_oeis_a245595.bell k := by simp
    _ = n.choose k * OMA.S_oeis_a245595.bell k := by simp

/-! ## Part 3: Exponential generating series uniqueness in `ZMod p` -/

private lemma egf_unique {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : m < p)
    (e g : ℕ → ZMod p)
    (he0 : e 0 = 1)
    (he : ∀ n < m, ((n + 1 : ℕ) : ZMod p) * e (n + 1) = e n)
    (hg0 : g 0 = 1)
    (hg : ∀ n < m, ((n + 1 : ℕ) : ZMod p) * g (n + 1) =
        ∑ k ∈ range (n + 1), e (n - k) * g k) :
    ∀ n ≤ m, g n = (OMA.S_oeis_a245595.bell n : ZMod p) * e n := by
  have hfact_e : ∀ n ≤ m, (n.factorial : ZMod p) * e n = 1 := fun n hn => by
    induction n with
    | zero => simp [he0]
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ZMod p), mul_assoc,
          he n (by omega), ih (by omega)]
  have hfact_ne : ∀ n ≤ m, (n.factorial : ZMod p) ≠ 0 := fun n hn => by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := (Fact.out : p.Prime).dvd_factorial.mp hdvd
    omega
  have hchoose_e : ∀ n k, k ≤ n → n ≤ m →
      (n.factorial : ZMod p) * (e (n - k) * e k) = (n.choose k : ZMod p) := fun n k hkn hnm => by
    have hcz : (n.choose k : ZMod p) * (k.factorial : ZMod p) * ((n - k).factorial : ZMod p) =
        (n.factorial : ZMod p) := by
      have := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_factorial_mul_factorial hkn)
      simpa only [Nat.cast_mul] using this
    calc (n.factorial : ZMod p) * (e (n - k) * e k)
        = (n.choose k : ZMod p) * (((n - k).factorial : ZMod p) * e (n - k)) *
            ((k.factorial : ZMod p) * e k) := by rw [← hcz]; ring
      _ = (n.choose k : ZMod p) * 1 * 1 := by
          rw [hfact_e (n - k) (by omega), hfact_e k (by omega)]
      _ = (n.choose k : ZMod p) := by ring
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnm
    cases n with
    | zero => simp [hg0, he0, bell_zero]
    | succ n =>
      have hmul : ((n + 1).factorial : ZMod p) * g (n + 1) =
          ((n + 1).factorial : ZMod p) * ((OMA.S_oeis_a245595.bell (n + 1) : ZMod p) * e (n + 1)) := by
        calc ((n + 1).factorial : ZMod p) * g (n + 1)
            = (n.factorial : ZMod p) * (((n + 1 : ℕ) : ZMod p) * g (n + 1)) := by
                rw [Nat.factorial_succ, Nat.cast_mul]; ring
          _ = (n.factorial : ZMod p) * ∑ k ∈ range (n + 1), e (n - k) * g k := by
                rw [hg n (by omega)]
          _ = ∑ k ∈ range (n + 1), (n.factorial : ZMod p) * (e (n - k) * g k) := mul_sum ..
          _ = ∑ k ∈ range (n + 1), (n.choose k : ZMod p) * (OMA.S_oeis_a245595.bell k : ZMod p) := by
                refine sum_congr rfl fun k hk => ?_
                have hkl : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
                rw [ih k (by omega) (by omega)]
                calc (n.factorial : ZMod p) * (e (n - k) * ((OMA.S_oeis_a245595.bell k : ZMod p) * e k))
                    = ((n.factorial : ZMod p) * (e (n - k) * e k)) * (OMA.S_oeis_a245595.bell k : ZMod p) := by ring
                  _ = (n.choose k : ZMod p) * (OMA.S_oeis_a245595.bell k : ZMod p) := by
                      rw [hchoose_e n k hkl (by omega)]
          _ = (OMA.S_oeis_a245595.bell (n + 1) : ZMod p) := by
                rw [bell_succ n]; push_cast; rfl
          _ = (OMA.S_oeis_a245595.bell (n + 1) : ZMod p) *
                (((n + 1).factorial : ZMod p) * e (n + 1)) := by
                rw [hfact_e (n + 1) hnm, mul_one]
          _ = ((n + 1).factorial : ZMod p) *
                ((OMA.S_oeis_a245595.bell (n + 1) : ZMod p) * e (n + 1)) := by ring
      exact mul_left_cancel₀ (hfact_ne (n + 1) hnm) hmul

/-! ## Part 4: Kronecker product & SIMD Barrett reduction mod `P` -/

private def makeOnes (n : ℕ) : ℕ := onesW B n

private def simdMod (X n : ℕ) : ℕ :=
  let ones := makeOnes n
  let Q := ((X * mu) >>> S) &&& (ones * ((1 <<< 35) - 1))
  let R := X - P * Q
  let F := ((R + ones * ((1 <<< 20) - P)) >>> 20) &&& ones
  R - P * F

private def polyMulMod (A B_ n : ℕ) : ℕ :=
  (simdMod ((A * B_) &&& ((1 <<< (n * B)) - 1)) n) &&& ((1 <<< (n * B)) - 1)

private def allLimbsLt (X n w L : ℕ) : Bool :=
  let ones := makeOnes n
  let hiMask := ones * (((1 <<< B) - 1) - ((1 <<< w) - 1))
  (X < (1 <<< (n * B))) && ((X &&& hiMask) == 0) && (((X + ones * ((1 <<< w) - L)) &&& hiMask) == 0)

private lemma barrett_scalar (x : ℕ) (hx : x < 2 ^ S) :
    let q := (x * mu) >>> S
    let r := x - P * q
    let f := (r + (2 ^ 20 - P)) >>> 20
    let r' := r - P * f
    q < 2 ^ 35 ∧ r < 2 * P ∧ f ≤ 1 ∧ r' = x % P := by
  have hmu_le : P * mu ≤ 2 ^ S := by norm_num [P, mu, S, Nat.shiftLeft_eq]
  have hmu_gt : 2 ^ S < P * (mu + 1) := by norm_num [P, mu, S, Nat.shiftLeft_eq]
  have hq_def : (x * mu) >>> S = (x * mu) / 2 ^ S := Nat.shiftRight_eq_div_pow _ _
  have hf_def : ∀ t, t >>> 20 = t / 2 ^ 20 := fun t => Nat.shiftRight_eq_div_pow _ _
  set q := (x * mu) / 2 ^ S
  have hq_mul_le : P * q ≤ x := by
    have h1 : P * q * 2 ^ S ≤ x * 2 ^ S :=
      calc P * q * 2 ^ S = P * (q * 2 ^ S) := by ring
        _ ≤ P * (x * mu) := Nat.mul_le_mul_left P (Nat.div_mul_le_self _ _)
        _ = x * (P * mu) := by ring
        _ ≤ x * 2 ^ S := Nat.mul_le_mul_left x hmu_le
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  have hq_lt : q < 2 ^ 35 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : mu < 2 ^ 35 := by norm_num [mu, S, P, Nat.shiftLeft_eq]
    calc x * mu < 2 ^ S * 2 ^ 35 := Nat.mul_lt_mul'' hx this
      _ = 2 ^ 35 * 2 ^ S := mul_comm _ _
  have hr_lt : x - P * q < 2 * P := by
    have h1 : x * 2 ^ S ≤ P * (x * mu + x) :=
      calc x * 2 ^ S ≤ x * (P * (mu + 1)) := Nat.mul_le_mul_left x (le_of_lt hmu_gt)
        _ = P * (x * mu + x) := by ring
    have h2 : x * mu < q * 2 ^ S + 2 ^ S := by
      have hd := Nat.div_add_mod (x * mu) (2 ^ S)
      have hm := Nat.mod_lt (x * mu) (show 0 < 2 ^ S by positivity)
      have hd' : x * mu = q * 2 ^ S + x * mu % 2 ^ S := by
        rw [mul_comm (2 ^ S)] at hd; exact hd.symm
      omega
    have h3 : x * 2 ^ S < (P * q + 2 * P) * 2 ^ S := by
      have ha : P * x < P * 2 ^ S := Nat.mul_lt_mul_of_pos_left hx (by norm_num [P])
      have hb : P * (x * mu) < P * (q * 2 ^ S + 2 ^ S) := Nat.mul_lt_mul_of_pos_left h2 (by norm_num [P])
      calc x * 2 ^ S ≤ P * (x * mu + x) := h1
        _ = P * (x * mu) + P * x := by ring
        _ < P * (q * 2 ^ S + 2 ^ S) + P * 2 ^ S := Nat.add_lt_add hb ha
        _ = (P * q + 2 * P) * 2 ^ S := by ring
    have h4 : x < P * q + 2 * P := lt_of_mul_lt_mul_right h3 (Nat.zero_le _)
    omega
  set r := x - P * q
  set f := (r + (2 ^ 20 - P)) / 2 ^ 20
  have h2P : 2 * P < 2 ^ 20 := by norm_num [P]
  have hP_lt : P < 2 ^ 20 := by norm_num [P]
  have hf_val : f = if r < P then 0 else 1 := by
    split_ifs with h
    · exact Nat.div_eq_of_lt (by omega)
    · exact Nat.le_antisymm
        (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by omega)))
        ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega))
  have hf_le : f ≤ 1 := by rw [hf_val]; split_ifs <;> norm_num
  have hr'_eq : r - P * f = x % P := by
    rw [hf_val]; split_ifs with h
    · rw [mul_zero, Nat.sub_zero, show x = r + P * q by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    · rw [mul_one, show x = (r - P) + P * (q + 1) by rw [mul_add, mul_one]; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [hq_def, hf_def]
  exact ⟨hq_lt, hr_lt, hf_le, hr'_eq⟩

private lemma limbW_simdMod (X n i : ℕ) (hi : i < n)
    (hX : X < 2 ^ (n * B)) (hbd : ∀ j < n, limbW B j X < 2 ^ S) :
    limbW B i (simdMod X n) = limbW B i X % P := by
  unfold simdMod makeOnes
  set ones := onesW B n
  have hmu_lt : mu < 2 ^ 35 := by norm_num [mu, S, P, Nat.shiftLeft_eq]
  have hXmu_bd : ∀ j < n, limbW B j X * mu < 2 ^ B := fun j hj =>
    calc limbW B j X * mu < 2 ^ S * 2 ^ 35 := Nat.mul_lt_mul'' (hbd j hj) hmu_lt
      _ = 2 ^ (S + 35) := (pow_add 2 S 35).symm
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by norm_num [S, B])
  have hQ_eq : ((X * mu) >>> S) &&& (ones * ((1 <<< 35) - 1)) =
      ∑ j ∈ range n, ((limbW B j X * mu) >>> S) * 2 ^ (j * B) := by
    have hmask_lt : (1 <<< 35) - 1 < 2 ^ B := by norm_num [B, Nat.shiftLeft_eq]
    have hQ_lt : ((X * mu) >>> S) &&& (ones * ((1 <<< 35) - 1)) < 2 ^ (n * B) := by
      refine lt_of_le_of_lt Nat.and_le_right ?_
      have heq_m : ones * ((1 <<< 35) - 1) = ∑ j ∈ range n, ((1 <<< 35) - 1) * 2 ^ (j * B) := by
        dsimp only [ones]; rw [onesW_eq_sum B n (by norm_num [B]), sum_mul]
        exact sum_congr rfl fun j _ => mul_comm _ _
      rw [heq_m]; exact sum_limbs_lt B n _ (fun _ _ => hmask_lt)
    rw [sum_of_limbsW B n _ hQ_lt]
    refine sum_congr rfl fun j hj => ?_
    have hjn : j < n := mem_range.mp hj
    congr 1
    rw [limbW_and, limbW_onesW_mul B n _ j (by norm_num [B]) hmask_lt]
    simp only [hjn, ↓reduceIte]
    have hxm := limbW_mul_pow_mul B n j mu X hX hXmu_bd
    simp only [hjn, ↓reduceIte] at hxm
    apply Nat.eq_of_testBit_eq; intro t
    by_cases ht : t < 35
    · rw [Nat.testBit_and, ← testBit_eq_limbW_testBit B j t _ (by norm_num [B]; omega),
          Nat.testBit_shiftRight, show S + (j * B + t) = j * B + (S + t) by ring,
          testBit_eq_limbW_testBit B j (S + t) _ (by norm_num [S, B]; omega),
          hxm, ← Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow_sub_one, decide_eq_true ht, Bool.and_true]
    · have htb_f : ((limbW B j X * mu) >>> S).testBit t = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (barrett_scalar _ (hbd j hjn)).1
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      by_cases htB : t < B
      · rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
            decide_eq_false ht, Bool.and_false, htb_f]
      · rw [htb_f]; simp [limbW_eq, Nat.testBit_mod_two_pow, htB]
  set Q := ((X * mu) >>> S) &&& (ones * ((1 <<< 35) - 1))
  have hQ_limb : ∀ j < n, limbW B j Q = (limbW B j X * mu) >>> S := fun j hj => by
    rw [hQ_eq, limbW_of_sum_eq B n j _ (fun t ht =>
      lt_trans (barrett_scalar _ (hbd t ht)).1 (by norm_num [B]))]
    simp [hj]
  have hR_eq : X - P * Q = ∑ j ∈ range n, (limbW B j X - P * limbW B j Q) * 2 ^ (j * B) := by
    have hPQ_eq : P * Q = ∑ j ∈ range n, (P * limbW B j Q) * 2 ^ (j * B) := by
      have hqlt35 : ∀ t < n, ((limbW B t X * mu) >>> S) < 2 ^ B := fun t ht =>
        lt_trans (barrett_scalar _ (hbd t ht)).1 (by norm_num [B])
      have hQlt : Q < 2 ^ (n * B) := by
        rw [hQ_eq]; exact sum_limbs_lt B n _ hqlt35
      conv_lhs => arg 2; rw [sum_of_limbsW B n Q hQlt]
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have hle : ∀ j < n, P * limbW B j Q ≤ limbW B j X := fun j hj => by
      rw [hQ_limb j hj, Nat.shiftRight_eq_div_pow]
      have h1 : P * ((limbW B j X * mu) / 2 ^ S) * 2 ^ S ≤ limbW B j X * 2 ^ S :=
        calc P * ((limbW B j X * mu) / 2 ^ S) * 2 ^ S
            = P * (((limbW B j X * mu) / 2 ^ S) * 2 ^ S) := by ring
          _ ≤ P * (limbW B j X * mu) := Nat.mul_le_mul_left P (Nat.div_mul_le_self _ _)
          _ = limbW B j X * (P * mu) := by ring
          _ ≤ limbW B j X * 2 ^ S := Nat.mul_le_mul_left _ (by norm_num [P, mu, S, Nat.shiftLeft_eq])
      exact Nat.le_of_mul_le_mul_right h1 (by positivity)
    have hX_split : X = (∑ j ∈ range n, (limbW B j X - P * limbW B j Q) * 2 ^ (j * B)) + P * Q :=
      calc X = ∑ j ∈ range n, limbW B j X * 2 ^ (j * B) := sum_of_limbsW B n X hX
        _ = ∑ j ∈ range n, ((limbW B j X - P * limbW B j Q) + P * limbW B j Q) * 2 ^ (j * B) :=
            sum_congr rfl fun j hj => by rw [Nat.sub_add_cancel (hle j (mem_range.mp hj))]
        _ = (∑ j ∈ range n, (limbW B j X - P * limbW B j Q) * 2 ^ (j * B)) +
              ∑ j ∈ range n, (P * limbW B j Q) * 2 ^ (j * B) := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => add_mul ..
        _ = (∑ j ∈ range n, (limbW B j X - P * limbW B j Q) * 2 ^ (j * B)) + P * Q := by rw [← hPQ_eq]
    omega
  set R := X - P * Q
  have hR_limb : ∀ j < n, limbW B j R = limbW B j X - P * limbW B j Q := fun j hj => by
    rw [hR_eq, limbW_of_sum_eq B n j _ (fun t ht =>
      lt_of_le_of_lt (Nat.sub_le _ _) (lt_trans (hbd t ht) (by norm_num [S, B])))]
    simp [hj]
  have hF_eq : ((R + ones * ((1 <<< 20) - P)) >>> 20) &&& ones =
      ∑ j ∈ range n, ((limbW B j R + (2 ^ 20 - P)) >>> 20) * 2 ^ (j * B) := by
    have hsum_R : R + ones * ((1 <<< 20) - P) =
        ∑ j ∈ range n, (limbW B j R + (2 ^ 20 - P)) * 2 ^ (j * B) := by
      have ho : ones * ((1 <<< 20) - P) = ∑ j ∈ range n, (2 ^ 20 - P) * 2 ^ (j * B) := by
        dsimp only [ones]; rw [onesW_eq_sum B n (by norm_num [B]), sum_mul]
        exact sum_congr rfl fun j _ => by simp [Nat.shiftLeft_eq, mul_comm]
      have hR_sum : R = ∑ j ∈ range n, limbW B j R * 2 ^ (j * B) :=
        sum_of_limbsW B n R (lt_of_le_of_lt (Nat.sub_le _ _) hX)
      conv_lhs => arg 1; rw [hR_sum]
      rw [ho, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [add_mul]
    have hRadd_bd : ∀ j < n, limbW B j R + (2 ^ 20 - P) < 2 ^ B := fun j hj => by
      have h2p := (barrett_scalar (limbW B j X) (hbd j hj)).2.1
      rw [hR_limb j hj, hQ_limb j hj]
      have hBP : 2 * P + (2 ^ 20 - P) < 2 ^ B := by norm_num [P, B]
      omega
    have hF_lt : ((R + ones * ((1 <<< 20) - P)) >>> 20) &&& ones < 2 ^ (n * B) :=
      lt_of_le_of_lt Nat.and_le_right (onesW_lt B n (by norm_num [B]))
    rw [sum_of_limbsW B n _ hF_lt]
    refine sum_congr rfl fun j hj => ?_
    have hjn : j < n := mem_range.mp hj
    congr 1
    rw [limbW_and]
    have hone : limbW B j ones = if j < n then 1 else 0 := by
      have := limbW_onesW_mul B n 1 j (by norm_num [B]) (by norm_num [B])
      simpa [ones] using this
    rw [hone]
    simp only [hjn, ↓reduceIte]
    have hfl := (barrett_scalar (limbW B j X) (hbd j hjn)).2.2.1
    rw [← hQ_limb j hjn, ← hR_limb j hjn] at hfl
    apply Nat.eq_of_testBit_eq; intro t
    cases t with
    | zero =>
      rw [Nat.testBit_and, ← testBit_eq_limbW_testBit B j 0 _ (by norm_num [B]),
          Nat.testBit_shiftRight, show 20 + (j * B + 0) = j * B + 20 by ring,
          testBit_eq_limbW_testBit B j 20 _ (by norm_num [B]),
          hsum_R, limbW_of_sum_eq B n j _ hRadd_bd]
      simp only [hjn, ↓reduceIte, show (1 : ℕ).testBit 0 = true by decide,
        Bool.and_true]
      rfl
    | succ r =>
      have h1f : (1 : ℕ).testBit (r + 1) = false :=
        Nat.testBit_lt_two_pow (by calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
      have hff : ((limbW B j R + (2 ^ 20 - P)) >>> 20).testBit (r + 1) = false :=
        Nat.testBit_lt_two_pow (lt_of_le_of_lt hfl (by
          calc 1 < 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [Nat.testBit_and, h1f, Bool.and_false, hff]
  set F := ((R + ones * ((1 <<< 20) - P)) >>> 20) &&& ones
  have hF_limb : ∀ j < n, limbW B j F = (limbW B j R + (2 ^ 20 - P)) >>> 20 := fun j hj => by
    have hfbd : ∀ t < n, ((limbW B t R + (2 ^ 20 - P)) >>> 20) < 2 ^ B := fun t ht => by
      have hf1 := (barrett_scalar (limbW B t X) (hbd t ht)).2.2.1
      rw [← hQ_limb t ht, ← hR_limb t ht] at hf1
      exact lt_of_le_of_lt hf1 (by norm_num [B])
    rw [hF_eq, limbW_of_sum_eq B n j _ hfbd]
    simp [hj]
  have hres_eq : R - P * F = ∑ j ∈ range n, (limbW B j R - P * limbW B j F) * 2 ^ (j * B) := by
    have hPF_eq : P * F = ∑ j ∈ range n, (P * limbW B j F) * 2 ^ (j * B) := by
      have hFlt : F < 2 ^ (n * B) :=
        lt_of_le_of_lt Nat.and_le_right (onesW_lt B n (by norm_num [B]))
      conv_lhs => arg 2; rw [sum_of_limbsW B n F hFlt]
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have hle : ∀ j < n, P * limbW B j F ≤ limbW B j R := fun j hj => by
      have hsc := barrett_scalar (limbW B j X) (hbd j hj)
      rw [hF_limb j hj, hR_limb j hj, hQ_limb j hj]
      have hf := hsc.2.2.1
      have hr2p := hsc.2.1
      set rr := limbW B j X - P * ((limbW B j X * mu) >>> S)
      by_cases hcmp : rr < P
      · have h0 : (rr + (2 ^ 20 - P)) >>> 20 = 0 := by
          rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by norm_num [P] at *; omega)
        change P * ((rr + (2 ^ 20 - P)) >>> 20) ≤ rr
        rw [h0, mul_zero]; exact Nat.zero_le _
      · have h1 : (rr + (2 ^ 20 - P)) >>> 20 = 1 := by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.le_antisymm
            (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by norm_num [P] at *; omega)))
            ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by norm_num [P] at *; omega))
        change P * ((rr + (2 ^ 20 - P)) >>> 20) ≤ rr
        rw [h1, mul_one]; omega
    have hR_split : R = (∑ j ∈ range n, (limbW B j R - P * limbW B j F) * 2 ^ (j * B)) + P * F :=
      calc R = ∑ j ∈ range n, (limbW B j X - P * limbW B j Q) * 2 ^ (j * B) := hR_eq
        _ = ∑ j ∈ range n, limbW B j R * 2 ^ (j * B) :=
            sum_congr rfl fun j hj => by rw [hR_limb j (mem_range.mp hj)]
        _ = ∑ j ∈ range n, ((limbW B j R - P * limbW B j F) + P * limbW B j F) * 2 ^ (j * B) :=
            sum_congr rfl fun j hj => by rw [Nat.sub_add_cancel (hle j (mem_range.mp hj))]
        _ = (∑ j ∈ range n, (limbW B j R - P * limbW B j F) * 2 ^ (j * B)) +
              ∑ j ∈ range n, (P * limbW B j F) * 2 ^ (j * B) := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => add_mul ..
        _ = (∑ j ∈ range n, (limbW B j R - P * limbW B j F) * 2 ^ (j * B)) + P * F := by rw [← hPF_eq]
    omega
  rw [hres_eq, limbW_of_sum_eq B n i _ (fun t ht => by
    have hsc := barrett_scalar (limbW B t X) (hbd t ht)
    exact lt_of_le_of_lt (Nat.sub_le _ _) (by
      rw [hR_limb t ht, hQ_limb t ht]; exact lt_trans hsc.2.1 (by norm_num [P, B])))]
  simp only [hi, ↓reduceIte, hF_limb i hi, hR_limb i hi, hQ_limb i hi]
  exact (barrett_scalar (limbW B i X) (hbd i hi)).2.2.2

private lemma limbW_polyMulMod (A B_ n k : ℕ) (hn : n ≤ N) (hk : k < n)
    (hA : A < 2 ^ (n * B)) (hB : B_ < 2 ^ (n * B))
    (hAb : ∀ i < n, limbW B i A < P) (hBb : ∀ j < n, limbW B j B_ < P) :
    limbW B k (polyMulMod A B_ n) = (∑ j ∈ range (k + 1), limbW B (k - j) A * limbW B j B_) % P := by
  unfold polyMulMod
  rw [limbW_and_mask, if_pos hk]
  let c (s : ℕ) : ℕ := ∑ i ∈ range n, if i ≤ s ∧ s - i < n then limbW B i A * limbW B (s - i) B_ else 0
  have hAB_eq : A * B_ = ∑ s ∈ range (2 * n), c s * 2 ^ (s * B) := by
    calc A * B_ = (∑ i ∈ range n, limbW B i A * 2 ^ (i * B)) *
          (∑ j ∈ range n, limbW B j B_ * 2 ^ (j * B)) := by
            rw [← sum_of_limbsW B n A hA, ← sum_of_limbsW B n B_ hB]
      _ = ∑ i ∈ range n, ∑ j ∈ range n, limbW B i A * 2 ^ (i * B) * (limbW B j B_ * 2 ^ (j * B)) :=
          sum_mul_sum ..
      _ = ∑ i ∈ range n, ∑ s ∈ range (2 * n),
            (if i ≤ s ∧ s - i < n then limbW B i A * limbW B (s - i) B_ else 0) * 2 ^ (s * B) := by
          refine sum_congr rfl fun i hi => ?_
          have hin : i < n := mem_range.mp hi
          have hstep : ∑ s ∈ range (2 * n),
              (if i ≤ s ∧ s - i < n then limbW B i A * limbW B (s - i) B_ else 0) * 2 ^ (s * B) =
              ∑ s ∈ (range (2 * n)).filter (fun s => i ≤ s ∧ s - i < n),
                (limbW B i A * limbW B (s - i) B_) * 2 ^ (s * B) := by
            rw [sum_filter]; exact sum_congr rfl fun s _ => by split_ifs <;> simp
          rw [hstep]
          refine sum_bij (fun j _ => i + j) ?_ ?_ ?_ ?_
          · intro j hj; simp only [mem_filter, mem_range] at hj ⊢; omega
          · intro j1 _ j2 _ heq; omega
          · intro s hs; simp only [mem_filter, mem_range] at hs
            exact ⟨s - i, mem_range.mpr hs.2.2, by omega⟩
          · intro j _; rw [Nat.add_sub_cancel_left, show (i + j) * B = i * B + j * B by ring, pow_add]; ring
      _ = ∑ s ∈ range (2 * n), c s * 2 ^ (s * B) := by
          rw [sum_comm]; exact sum_congr rfl fun s _ => (sum_mul _ _ _).symm
  have hc_lt : ∀ s, c s < 2 ^ S := fun s => by
    have h1 : c s ≤ ∑ _i ∈ range n, (P - 1) * (P - 1) := sum_le_sum fun i hi => by
      split_ifs with h
      · exact Nat.mul_le_mul (Nat.le_pred_of_lt (hAb i (mem_range.mp hi))) (Nat.le_pred_of_lt (hBb (s - i) h.2))
      · exact Nat.zero_le _
    calc c s ≤ n * ((P - 1) * (P - 1)) := by simpa using h1
      _ ≤ N * ((P - 1) * (P - 1)) := Nat.mul_le_mul_right _ hn
      _ < 2 ^ S := by norm_num [N, P, S]
  have hAB_trunc : (A * B_) &&& ((1 <<< (n * B)) - 1) = ∑ s ∈ range n, c s * 2 ^ (s * B) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, hAB_eq]
    rw [(sum_range_add_sum_Ico _ (show n ≤ 2 * n by omega)).symm]
    rcases dvd_sum (fun s hs => dvd_mul_of_dvd_right
      (Nat.pow_dvd_pow 2 (Nat.mul_le_mul_right B (mem_Ico.mp hs).1)) _) with ⟨q, hq⟩
    rw [hq, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (sum_limbs_lt B n c (fun s _ => lt_trans (hc_lt s) (by norm_num [S, B])))]
  have htrunc_lt : (A * B_) &&& ((1 <<< (n * B)) - 1) < 2 ^ (n * B) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
  rw [limbW_simdMod _ n k hk htrunc_lt (fun j hj => by
        rw [hAB_trunc, limbW_of_sum_eq B n j c (fun s _ => lt_trans (hc_lt s) (by norm_num [S, B]))]
        simp [hj]; exact hc_lt j),
      hAB_trunc, limbW_of_sum_eq B n k c (fun s _ => lt_trans (hc_lt s) (by norm_num [S, B]))]
  simp only [hk, ↓reduceIte]
  congr 1
  change ∑ i ∈ range n, (if i ≤ k ∧ k - i < n then limbW B i A * limbW B (k - i) B_ else 0) = _
  rw [← sum_filter]
  refine sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_filter, mem_range] at hi ⊢; omega
  · intro i1 hi1 i2 hi2 heq; simp only [mem_filter, mem_range] at hi1 hi2; omega
  · intro j hj; simp only [mem_range] at hj
    exact ⟨k - j, by simp only [mem_filter, mem_range]; omega, by omega⟩
  · intro i hi; simp only [mem_filter, mem_range] at hi; rw [Nat.sub_sub_self hi.2.1]

private lemma allLimbsLt_sound (X n w L : ℕ) (hw : w < B) (hL : 0 < L) (hLw : L ≤ 2 ^ w)
    (h : allLimbsLt X n w L = true) :
    X < 2 ^ (n * B) ∧ ∀ i < n, limbW B i X < L := by
  unfold allLimbsLt makeOnes at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, one_mul] at h
  rcases h with ⟨⟨hXlt, hhi0⟩, hadd0⟩
  have h1w : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have h1B : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have hltwB : 2 ^ w < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) hw
  have hmask_lt : 2 ^ B - 1 - (2 ^ w - 1) < 2 ^ B := by omega
  have hbit_mask : ∀ j, w ≤ j → j < B → (2 ^ B - 1 - (2 ^ w - 1)).testBit j = true := fun j hjw hjB => by
    rw [show 2 ^ B - 1 - (2 ^ w - 1) = (2 ^ (B - w) - 1) <<< w by
          rw [Nat.shiftLeft_eq, Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel (by omega)]; omega,
        Nat.testBit_shiftLeft]
    simp [Nat.testBit_two_pow_sub_one, show j - w < B - w by omega, hjw]
  have h2w : 2 ^ w + 2 ^ w ≤ 2 ^ B :=
    calc 2 ^ w + 2 ^ w = 2 * 2 ^ w := by ring
      _ ≤ 2 ^ (B - w) * 2 ^ w := Nat.mul_le_mul_right _ (by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (B - w) := Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ B := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hlt_w : ∀ j < n, limbW B j X < 2 ^ w := fun j hj => by
    by_contra hge; push Not at hge
    have hne : limbW B j X ≠ 0 := by omega
    have hlb : w ≤ Nat.log2 (limbW B j X) := (Nat.le_log2 hne).mpr hge
    have hub : Nat.log2 (limbW B j X) < B := (Nat.log2_lt hne).mpr (limbW_lt_pow B j X)
    have h1 : (X &&& (onesW B n * (2 ^ B - 1 - (2 ^ w - 1)))).testBit (j * B + Nat.log2 (limbW B j X)) = false := by
      rw [hhi0]; simp
    rw [Nat.testBit_and, testBit_eq_limbW_testBit B j _ _ hub,
        testBit_eq_limbW_testBit B j _ _ hub,
        limbW_onesW_mul B n _ j (by norm_num [B]) hmask_lt] at h1
    simp only [hj, ↓reduceIte] at h1
    rw [hbit_mask _ hlb hub, Bool.and_true, Nat.testBit_log2 hne] at h1
    exact Bool.noConfusion h1
  refine ⟨hXlt, fun i hi => ?_⟩
  have hadd_limb : limbW B i (X + onesW B n * (2 ^ w - L)) = limbW B i X + (2 ^ w - L) := by
    have hsum : X + onesW B n * (2 ^ w - L) =
        ∑ j ∈ range n, (limbW B j X + (2 ^ w - L)) * 2 ^ (j * B) := by
      calc X + onesW B n * (2 ^ w - L)
          = (∑ j ∈ range n, limbW B j X * 2 ^ (j * B)) +
              (∑ j ∈ range n, 2 ^ (j * B)) * (2 ^ w - L) := by
            rw [← sum_of_limbsW B n X hXlt, ← onesW_eq_sum B n (by norm_num [B])]
        _ = ∑ j ∈ range n, (limbW B j X + (2 ^ w - L)) * 2 ^ (j * B) := by
            rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [hsum, limbW_of_sum_eq B n i _ (fun j hj => by have := hlt_w j hj; omega)]; simp [hi]
  have hadd_lt_w : limbW B i X + (2 ^ w - L) < 2 ^ w := by
    by_contra hge; push Not at hge
    set v := limbW B i X + (2 ^ w - L)
    have hne : v ≠ 0 := by omega
    have hlb : w ≤ Nat.log2 v := (Nat.le_log2 hne).mpr hge
    have hub : Nat.log2 v < B := (Nat.log2_lt hne).mpr (by have := hlt_w i hi; omega)
    have h1 : ((X + onesW B n * (2 ^ w - L)) &&& (onesW B n * (2 ^ B - 1 - (2 ^ w - 1)))).testBit (i * B + Nat.log2 v) = false := by
      rw [hadd0]; simp
    rw [Nat.testBit_and, testBit_eq_limbW_testBit B i _ _ hub,
        testBit_eq_limbW_testBit B i _ _ hub, hadd_limb,
        limbW_onesW_mul B n _ i (by norm_num [B]) hmask_lt] at h1
    simp only [hi, ↓reduceIte] at h1
    rw [hbit_mask _ hlb hub, Bool.and_true, Nat.testBit_log2 hne] at h1
    exact Bool.noConfusion h1
  omega

/-! ## Part 5: Packed certificate for `e_k = 1 / k! mod P` and `g_k = B(k) / k! mod P` -/

private def buildEChunk (d lo invEnd : ℕ) : ℕ × ℕ :=
  match d with
  | 0 =>
    if lo > M then (invEnd, 0)
    else if lo == 0 then (invEnd, invEnd)
    else ((invEnd * lo) % P, invEnd)
  | d + 1 =>
    let h := 1 <<< d
    match buildEChunk d (lo + h) invEnd with
    | (invMid, hi) =>
      match buildEChunk d lo invMid with
      | (invLo, loP) => (invLo, loP ||| (hi <<< (h * B)))

private lemma buildEChunk_spec (d lo invEnd : ℕ) (hinv : invEnd < P) :
    let res := buildEChunk d lo invEnd
    res.1 < P ∧
    res.2 < 2 ^ (2 ^ d * B) ∧
    (∀ j < 2 ^ d, limbW B j res.2 < P) ∧
    (∀ j, j + 1 < 2 ^ d → lo + j + 1 ≤ M →
      ((lo + j + 1) * limbW B (j + 1) res.2) % P = limbW B j res.2) ∧
    (lo = 0 → limbW B 0 res.2 = res.1) ∧
    (0 < lo → lo ≤ M → (lo * limbW B 0 res.2) % P = res.1) ∧
    (lo + 2 ^ d - 1 ≤ M → limbW B (2 ^ d - 1) res.2 = invEnd) := by
  induction d generalizing lo invEnd with
  | zero =>
    unfold buildEChunk
    by_cases hgt : lo > M
    · simp only [hgt, ↓reduceIte]
      refine ⟨hinv, by simp, fun j hj => by
        have : j = 0 := by omega
        subst this; simp [limbW_eq, P],
        fun j hj => by omega, fun h0 => by omega, fun _ hle => by omega, fun hle => by omega⟩
    · simp only [hgt, ↓reduceIte]
      by_cases h0 : lo = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte]
        have hltB : invEnd < 2 ^ B := lt_trans hinv (by norm_num [P, B])
        have h0eq : limbW B 0 invEnd = invEnd := by
          rw [limbW_eq]; simp [Nat.mod_eq_of_lt hltB]
        refine ⟨hinv, by simpa using hltB, fun j hj => by
          have : j = 0 := by omega
          subst this; rwa [h0eq],
          fun j hj => by omega, fun _ => h0eq, fun hpos => by omega, fun _ => by simpa using h0eq⟩
      · have hne : (lo == 0) = false := by simp [h0]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hltB : invEnd < 2 ^ B := lt_trans hinv (by norm_num [P, B])
        have h0eq : limbW B 0 invEnd = invEnd := by
          rw [limbW_eq]; simp [Nat.mod_eq_of_lt hltB]
        refine ⟨Nat.mod_lt _ (by norm_num [P]), by simpa using hltB, fun j hj => by
          have : j = 0 := by omega
          subst this; rwa [h0eq],
          fun j hj => by omega, fun hz => absurd hz h0,
          fun _ _ => by rw [h0eq, mul_comm], fun _ => by simpa using h0eq⟩
  | succ d ih =>
    have hstep_eq : buildEChunk (d + 1) lo invEnd =
        match buildEChunk d (lo + 2 ^ d) invEnd with
        | (invMid, hi) =>
          match buildEChunk d lo invMid with
          | (invLo, loP) => (invLo, loP ||| (hi <<< (2 ^ d * B))) := by
      simp [buildEChunk, Nat.shiftLeft_eq]
    dsimp only
    rw [hstep_eq]
    rcases hhi_eq : buildEChunk d (lo + 2 ^ d) invEnd with ⟨invMid, hi⟩
    rcases hlo_eq : buildEChunk d lo invMid with ⟨invLo, loP⟩
    simp only [hlo_eq]
    have sHi := ih (lo + 2 ^ d) invEnd hinv; rw [hhi_eq] at sHi
    have sLo := ih lo invMid sHi.1; rw [hlo_eq] at sLo
    rcases sHi with ⟨hmid_lt, hhi_bd, hhi_p, hhi_step, _, hhi_left, hhi_right⟩
    rcases sLo with ⟨hlo_lt, hlo_bd, hlo_p, hlo_step, hlo_zero, hlo_left, hlo_right⟩
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have hbd_res : loP ||| (hi <<< (2 ^ d * B)) < 2 ^ (2 ^ (d + 1) * B) := by
      simpa [hpow2] using or_shift_lt_pow B (2 ^ d) (2 ^ d) loP hi hlo_bd hhi_bd
    have hlimb_res : ∀ j, limbW B j (loP ||| (hi <<< (2 ^ d * B))) =
        if j < 2 ^ d then limbW B j loP else limbW B (j - 2 ^ d) hi :=
      fun j => limbW_or_shift B (2 ^ d) loP hi j hlo_bd
    refine ⟨hlo_lt, hbd_res, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj; rw [hlimb_res j]
      split_ifs with hlt
      · exact hlo_p j hlt
      · exact hhi_p (j - 2 ^ d) (by omega)
    · intro j hj hM; rw [hlimb_res j, hlimb_res (j + 1)]
      by_cases hlt1 : j + 1 < 2 ^ d
      · simp [hlt1, show j < 2 ^ d by omega]; exact hlo_step j hlt1 hM
      · by_cases hlt2 : j < 2 ^ d
        · have hj_eq : j = 2 ^ d - 1 := by omega
          have hpos : 0 < 2 ^ d := by positivity
          subst hj_eq
          simp only [show 2 ^ d - 1 + 1 = 2 ^ d by omega, lt_irrefl, ↓reduceIte,
            show 2 ^ d - 1 < 2 ^ d by omega, Nat.sub_self]
          rw [hlo_right (by omega), show lo + (2 ^ d - 1) + 1 = lo + 2 ^ d by omega]
          exact hhi_left (by omega) (by omega)
        · simp only [hlt1, hlt2, ↓reduceIte]
          have := hhi_step (j - 2 ^ d) (by omega) (by omega)
          have hsub : j + 1 - 2 ^ d = j - 2 ^ d + 1 := by omega
          have hadd : lo + 2 ^ d + (j - 2 ^ d) + 1 = lo + j + 1 := by omega
          rw [hsub]; rwa [hadd] at this
    · intro h0; rw [hlimb_res 0, if_pos (by positivity)]; exact hlo_zero h0
    · intro hpos hle; rw [hlimb_res 0, if_pos (by positivity)]; exact hlo_left hpos hle
    · intro hle
      rw [hlimb_res (2 ^ (d + 1) - 1), if_neg (by omega),
          show 2 ^ (d + 1) - 1 - 2 ^ d = 2 ^ d - 1 by omega]
      exact hhi_right (by omega)

private def eBounds : List ℕ :=
  [126530, 162442, 5146, 365434, 340229, 63692, 185718, 266222, 187295, 78036, 27606, 69323, 298259, 214508, 250937, 161649, 122326, 183936, 86443, 322001, 224104, 267909, 353539, 321558, 119892, 45911, 174532, 235752, 360420, 9143, 259323, 309162, 78949, 290467, 231590, 274431, 23908, 92951, 82720, 277842, 20877, 193907, 47387, 50125, 169449, 91371, 211147, 305154, 163146, 266796, 65701, 42062, 69694, 304595, 322585, 95277, 95173, 145561, 337370, 104255, 101735, 287328, 66038, 221321, 20575, 208095, 88222, 32725, 92255, 173028, 346733, 70961, 351526, 199359, 175619, 8824, 362092, 21672, 107, 98944, 212826, 9968, 15328, 338767, 51611, 337395, 115111, 165862, 359335, 154794, 48540, 74197, 350013, 191700, 275757, 78901, 36376, 25211, 161322, 59433, 274340, 224269, 240890, 92588, 40523, 359072, 111551, 284574, 2301, 255845, 68210, 118821, 349785, 303277, 140739, 54060, 354501, 184562, 228056, 118274, 207057, 253283, 81446, 365023, 130986, 81722, 656, 347288, 65547, 295623, 360702, 261324, 313508, 225298, 145807, 237027, 88639, 75395, 240468, 329016, 284623, 258769, 182282, 25913, 352836, 63068, 316027, 188649, 265559, 239269, 84070, 136821, 114657, 70309, 32265, 210387, 154245, 35404, 33368, 241817, 19741, 15383, 343839, 192158, 206401, 246444, 135621, 92353, 256319, 39399, 17570, 220883, 121881, 236808, 50582, 230359, 10804, 80537, 284425, 163697, 314535, 118630, 313682, 138426, 310223, 260695, 162563, 147825, 209794, 1635, 163056, 259368, 42785, 301016, 321966, 342092, 3203, 61147, 46509, 73650, 211705, 364957, 107619, 211820, 69294, 243246, 217580, 135756, 72819, 89269, 31663, 155565, 355159, 133920, 93115, 299493, 228614, 219963, 291091, 186384, 254274, 36714, 84331, 208524, 113177, 269222, 207672, 200833, 90532, 313445, 225320, 31378, 42406, 248132, 275607, 209393, 153510, 314750, 126721, 4586, 273711, 219368, 137651, 250918, 212492]

private def eGo2 (d : ℕ) (bs : List ℕ) (off : ℕ) : Bool × ℕ × ℕ × ℕ × List ℕ :=
  match d with
  | 0 => match bs with
    | [] => (true, 0, 0, 0, [])
    | b :: rest =>
      match buildEChunk 8 off b with
      | (leftVal, chunkP) => (b < P, leftVal, b, chunkP, rest)
  | d + 1 =>
    let sh := (1 <<< d) * 256 * B
    match eGo2 d bs off with
    | (ok0, l0, r0, p0, r1) =>
      match r1 with
      | [] => (ok0, l0, r0, p0, [])
      | _ =>
        match eGo2 d r1 (off + (1 <<< d) * 256) with
        | (ok1, l1, r1v, p1, r2) =>
          (ok0 && ok1 && (r0 == l1), l0, r1v, p0 ||| (p1 <<< sh), r2)

private lemma eGo2_spec (d : ℕ) (bs : List ℕ) (off : ℕ) (hbs : bs ≠ []) :
    match eGo2 d bs off with
    | (ok, lv, rv, E, rest) =>
      ok = true →
      let taken := bs.length - rest.length
      rest.length ≤ bs.length ∧
      1 ≤ taken ∧ taken ≤ 2 ^ d ∧
      (rest ≠ [] → taken = 2 ^ d) ∧
      E < 2 ^ (taken * 256 * B) ∧
      (∀ j < taken * 256, limbW B j E < P) ∧
      (∀ j, j + 1 < taken * 256 → off + j + 1 ≤ M →
        ((off + j + 1) * limbW B (j + 1) E) % P = limbW B j E) ∧
      (off = 0 → limbW B 0 E = lv) ∧
      (0 < off → off ≤ M → (off * limbW B 0 E) % P = lv) ∧
      (off + taken * 256 - 1 ≤ M → limbW B (taken * 256 - 1) E = rv) := by
  induction d generalizing bs off with
  | zero =>
    cases bs with
    | nil => exact (hbs rfl).elim
    | cons b rest =>
      rw [eGo2]
      rcases hchunk : buildEChunk 8 off b with ⟨lv, cp⟩
      have h256 : (2 ^ 8 : ℕ) = 256 := by norm_num
      dsimp only
      intro hok
      have hbP : b < P := of_decide_eq_true hok
      have sC := buildEChunk_spec 8 off b hbP
      rw [hchunk, h256] at sC
      rcases sC with ⟨_, hcp_bd, hcp_p, hcp_step, hcp_z, hcp_l, hcp_r⟩
      have hlen : (b :: rest).length - rest.length = 1 := by simp
      rw [hlen]
      exact ⟨Nat.le_succ _, le_rfl, by norm_num, fun _ => rfl, by simpa using hcp_bd,
        by simpa using hcp_p, by simpa using hcp_step, hcp_z, hcp_l, by simpa using hcp_r⟩
  | succ d ih =>
    have hstep_eq : eGo2 (d + 1) bs off =
        match eGo2 d bs off with
        | (ok0, l0, r0, p0, r1) =>
          match r1 with
          | [] => (ok0, l0, r0, p0, [])
          | _ =>
            match eGo2 d r1 (off + 2 ^ d * 256) with
            | (ok1, l1, r1v, p1, r2) =>
              (ok0 && ok1 && (r0 == l1), l0, r1v, p0 ||| (p1 <<< (2 ^ d * 256 * B)), r2) := by
      rw [eGo2]; simp only [Nat.shiftLeft_eq, one_mul]
    rw [hstep_eq]
    rcases h0 : eGo2 d bs off with ⟨ok0, l0, r0, p0, r1⟩
    have s0 := ih bs off hbs; rw [h0] at s0
    cases r1 with
    | nil =>
      simp only
      intro hok
      have hpow : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rcases s0 hok with ⟨hle, h1, h2, _, hbd, hp, hst, hz, hl, hr⟩
      exact ⟨hle, h1, le_trans h2 hpow, fun hne => (hne rfl).elim, hbd, hp, hst, hz, hl, hr⟩
    | cons b' r1' =>
      rcases h1 : eGo2 d (b' :: r1') (off + 2 ^ d * 256) with ⟨ok1, l1, r1v, p1, r2⟩
      simp only [h1]
      intro hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      rcases hok with ⟨⟨hok0, hok1⟩, hmid⟩
      have s0' := s0 hok0
      have s1 := ih (b' :: r1') (off + 2 ^ d * 256) (List.cons_ne_nil _ _); rw [h1] at s1
      have s1' := s1 hok1
      rcases s0' with ⟨hle0, _, _, ht0_eq, hp0_bd, hp0_p, hp0_step, hp0_z, hp0_l, hp0_r⟩
      rcases s1' with ⟨hle1, ht1_pos, ht1_le, ht1_eq, hp1_bd, hp1_p, hp1_step, _, hp1_l, hp1_r⟩
      have ht0 : bs.length - (b' :: r1').length = 2 ^ d := ht0_eq (List.cons_ne_nil _ _)
      set t1 := (b' :: r1').length - r2.length
      have htaken : bs.length - r2.length = 2 ^ d + t1 := by omega
      have hp0_bd' : p0 < 2 ^ (2 ^ d * 256 * B) := by rwa [ht0] at hp0_bd
      have hbd_tot : p0 ||| (p1 <<< (2 ^ d * 256 * B)) < 2 ^ ((2 ^ d + t1) * 256 * B) := by
        have := or_shift_lt_pow (256 * B) (2 ^ d) t1 p0 p1
          (by simpa [mul_assoc] using hp0_bd') (by simpa [mul_assoc] using hp1_bd)
        simpa [mul_assoc] using this
      have hlimb_tot : ∀ j, limbW B j (p0 ||| (p1 <<< (2 ^ d * 256 * B))) =
          if j < 2 ^ d * 256 then limbW B j p0 else limbW B (j - 2 ^ d * 256) p1 := fun j => by
        rw [show 2 ^ d * 256 * B = (2 ^ d * 256) * B by ring]
        exact limbW_or_shift B (2 ^ d * 256) p0 p1 j (by rwa [show (2 ^ d * 256) * B = 2 ^ d * 256 * B by ring])
      have hsum_le : 2 ^ d + t1 ≤ 2 ^ (d + 1) := by
        rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring]; exact Nat.add_le_add_left ht1_le _
      refine ⟨by omega, by omega, by rwa [htaken],
        fun hne => by rw [htaken, ht1_eq hne]; ring,
        by rwa [htaken], ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj; rw [htaken] at hj; rw [hlimb_tot j]
        split_ifs with hlt
        · exact hp0_p j (by rwa [ht0])
        · exact hp1_p (j - 2 ^ d * 256) (by omega)
      · intro j hj hM; rw [htaken] at hj; rw [hlimb_tot j, hlimb_tot (j + 1)]
        by_cases hlt1 : j + 1 < 2 ^ d * 256
        · simp [hlt1, show j < 2 ^ d * 256 by omega]; exact hp0_step j (by rwa [ht0]) hM
        · by_cases hlt2 : j < 2 ^ d * 256
          · have hjeq : j = 2 ^ d * 256 - 1 := by omega
            have hpos : 0 < 2 ^ d * 256 := by positivity
            subst hjeq
            simp only [show 2 ^ d * 256 - 1 + 1 = 2 ^ d * 256 by omega, lt_irrefl, ↓reduceIte,
              show 2 ^ d * 256 - 1 < 2 ^ d * 256 by omega, Nat.sub_self]
            have hr0_eq := hp0_r (by omega); rw [ht0] at hr0_eq
            rw [hr0_eq, hmid, show off + (2 ^ d * 256 - 1) + 1 = off + 2 ^ d * 256 by omega]
            exact hp1_l (by omega) (by omega)
          · simp only [hlt1, hlt2, ↓reduceIte]
            have := hp1_step (j - 2 ^ d * 256) (by omega) (by omega)
            have hsub : j + 1 - 2 ^ d * 256 = j - 2 ^ d * 256 + 1 := by omega
            have hadd : off + 2 ^ d * 256 + (j - 2 ^ d * 256) + 1 = off + j + 1 := by omega
            rw [hsub]; rwa [hadd] at this
      · intro h0; rw [hlimb_tot 0, if_pos (by positivity)]; exact hp0_z h0
      · intro hpos hle; rw [hlimb_tot 0, if_pos (by positivity)]; exact hp0_l hpos hle
      · intro hle; rw [htaken] at hle ⊢
        have hpos_t1 : 0 < t1 * 256 := Nat.mul_pos ht1_pos (by norm_num)
        have hge_idx : ¬ (2 ^ d + t1) * 256 - 1 < 2 ^ d * 256 := by
          rw [Nat.add_mul]; omega
        have hsub_idx : (2 ^ d + t1) * 256 - 1 - 2 ^ d * 256 = t1 * 256 - 1 := by
          rw [Nat.add_mul]; omega
        rw [hlimb_tot ((2 ^ d + t1) * 256 - 1), if_neg hge_idx, hsub_idx]
        exact hp1_r (by rw [Nat.add_mul] at hle; omega)

private def chunkGDG (d x off : ℕ) : ℕ × ℕ :=
  match d with
  | 0 =>
    let v := x &&& mask19
    (v, (off * v) % P)
  | d + 1 =>
    let s19 := (1 <<< d) * 19
    let s89 := (1 <<< d) * B
    match chunkGDG d (x &&& ((1 <<< s19) - 1)) off with
    | (g0, dg0) =>
      match chunkGDG d (x >>> s19) (off + (1 <<< d)) with
      | (g1, dg1) => (g0 ||| (g1 <<< s89), dg0 ||| (dg1 <<< s89))

private lemma chunkGDG_spec (d x off : ℕ) :
    let res := chunkGDG d x off
    res.1 < 2 ^ (2 ^ d * B) ∧ res.2 < 2 ^ (2 ^ d * B) ∧
    ∀ j < 2 ^ d, limbW B j res.2 = ((off + j) * limbW B j res.1) % P := by
  induction d generalizing x off with
  | zero =>
    unfold chunkGDG
    have hv : x &&& mask19 < 2 ^ B :=
      lt_of_le_of_lt Nat.and_le_right (by norm_num [mask19, B, Nat.shiftLeft_eq])
    have hd : (off * (x &&& mask19)) % P < 2 ^ B :=
      lt_trans (Nat.mod_lt _ (by norm_num [P])) (by norm_num [P, B])
    refine ⟨by simpa using hv, by simpa using hd, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst this; simp [limbW_eq, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hd]
  | succ d ih =>
    have hstep_eq : chunkGDG (d + 1) x off =
        match chunkGDG d (x &&& ((1 <<< (2 ^ d * 19)) - 1)) off with
        | (g0, dg0) =>
          match chunkGDG d (x >>> (2 ^ d * 19)) (off + 2 ^ d) with
          | (g1, dg1) => (g0 ||| (g1 <<< (2 ^ d * B)), dg0 ||| (dg1 <<< (2 ^ d * B))) := by
      simp [chunkGDG, Nat.shiftLeft_eq]
    dsimp only; rw [hstep_eq]
    rcases h0 : chunkGDG d (x &&& ((1 <<< (2 ^ d * 19)) - 1)) off with ⟨g0, dg0⟩
    rcases h1 : chunkGDG d (x >>> (2 ^ d * 19)) (off + 2 ^ d) with ⟨g1, dg1⟩
    simp only
    have s0 := ih (x &&& ((1 <<< (2 ^ d * 19)) - 1)) off; rw [h0] at s0
    have s1 := ih (x >>> (2 ^ d * 19)) (off + 2 ^ d); rw [h1] at s1
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have hg_bd : g0 ||| (g1 <<< (2 ^ d * B)) < 2 ^ (2 ^ (d + 1) * B) := by
      simpa [hpow2] using or_shift_lt_pow B (2 ^ d) (2 ^ d) g0 g1 s0.1 s1.1
    have hdg_bd : dg0 ||| (dg1 <<< (2 ^ d * B)) < 2 ^ (2 ^ (d + 1) * B) := by
      simpa [hpow2] using or_shift_lt_pow B (2 ^ d) (2 ^ d) dg0 dg1 s0.2.1 s1.2.1
    refine ⟨hg_bd, hdg_bd, fun j hj => ?_⟩
    rw [limbW_or_shift B (2 ^ d) g0 g1 j s0.1, limbW_or_shift B (2 ^ d) dg0 dg1 j s0.2.1]
    split_ifs with hlt
    · exact s0.2.2 j hlt
    · have := s1.2.2 (j - 2 ^ d) (by omega)
      rwa [show off + 2 ^ d + (j - 2 ^ d) = off + j by omega] at this

private def gChunks : List ℕ := [
  0x75a4d3ee74b7a9caa884805af8bd5bd46cef4f3781a3898a5eb5cb84a9231eef1c1ac4d2f907ad9f4c88da14a7338c67d4a10e8ca934c462bc57956a71c5ab0bcbd413b4e32358d44e0c1bd806e5a26429268da9c2b584ec06c0ecb1736e7a86b9c439cc38dc89c6e1b02721c0c1d618d67244cd4763ad03beb0a356153224440cf295776987646a74ca795bc0df89345f089b829360afe90b1ce81e1cc458b623d699d05f2c8cce24c3d0665d22ee2534b3bff773e19c9516635c912a6a1978d5e09885cf941f56a3680e58dcb4bd79c4b0fd45944e6c19219d1add71103ba41fd4976571f7a63bc24c533d30f3295aa85de2722ceafca99814548a5454d00de7780c8e8ca3c310fee28bc5504dd429b3958101fd1ec9bb286b2c332aacf344fe001beea0e1762a051f91502e4d092261bf20cc394c9855b38576cd2249c967cc4dff6349a345d0a2f78c20c6392c25934d8faab36f72014e22a0fdb614095615484bb35698aaef897f0202573282a6104dc68f78bbe840a3b4fd986e602e303435debee56a3d168131ddf74307b5536dad19ce4ecd1f7204024694cc8d70b84fad7486259e5ec2b69cac366312fa94ce3a7d17354565aec47568ae380a135bc2e45e075c037b53509f6a1d1ce2892e48c14330cb0360844480c308c1229ddd697745bef237f3209d9c90d876eb55c2617e70c31eaeb3c5150ac4d601cfbbf80325b7e912a02a49bf43e0d06288b6a80b4bc2d019abcd950c730b82537701dead1c611e3b7fa577c6a77e60d098c7d415edcc5c996527845f1e2239c4bfa4e0d4ad366b1c8e6db3aa59ed2221a25c63c54507414e8701dea600004000080001,
  0x156ff2c770c33a3a844970c32a505f84ca147868686219f2c346c0df261c2497de4b60fd4dd875c8a7a7ae6c7cd358741d2ed853df64c01df8025363297cf27cd3cec93fe506a15e42d9e04c38664540d555761faa02a46a3d0b45e3bbdb15165a2f510dba345522f247f4bbfc8662b1cd5e51d408871eba8abd2568189b11d9a87238acbe2a650ec6ee1f4d59a5e4524566401b568cc8eba5bf4ea98c51729be916d0d2af56cb89c3ccf499657168e4e77bd930529b541ff3da1851f86454880e471e924c3cda240d6a26d702fa2300093735278f9a5944849ed4450ce3d79e44694d1977220b6b0081b056278012694f5f07886d0a9b17a8a24f0d9ffd446749256504abe787dc8a3b15fb61971848f6568553a64d2ca11e6a7bac6fa411622cf9ded9b6d8375a64e7ac4729b12a26157cae0caebc252893407e5ca04919f6fc6bb739100bbc981e2844bb263350fe9b85cf102758b258d1d4607ffc550222d08471fbec7b7552a40c844252c265348e12704fb762c4652da5656eafc8463a1d89d51ef201acc93c7114b910b3f02f9e8a44080d2cb95512595439c81fc66c8654134388a6fd19ac36f8f592d95966cd267547d06ca1eec2088abd43bc22931ce5a28c2433a19743377276c112a4c95bd1332ea1fb8280605946ab05a22ac059c14cdb567d434f64666d710fef231732fca949754a04b4691d582da261e8aa3e1295e67bb13d709f81e22f6adec32061ea417d137f13c1354e3b4a3140cfa8f92640afb04c9a42b24f5652311ed241d7f2d8542ee7fe6c77aab1f96e810ab8ad2f31680e142d9aa84d8042640477e20f289e514c42f4d21e7205105e2af42b,
  0x5f7dd087d64f6cbed672ba6431d151dd9220cb3d51ae543ca7ee8186f2c71202910617f2a840604e001441a5ed20e8b20fcc656e8b19bb61fc65d5eaf1b42eac4db4e207f852ec540a00a25c56e9665f410fabbc2ada4e6945d511bbf2cd1d0aa10c3625baf5b1515804d09bc3ab7969c2351a73b5de00281fa63f18b5dcec9521b69473fb9297cbc600199f047b89460272ade025fd9993268c6b2f864ef2b4dcfae6807047cb5bc14e96491b691e045bb49c86b92398c76d001901757307f84b25e04094d6aa9565a6d456c5c1049aa24f81cf7209ab06086163953ce296ec5e0b3c9ca2bb34b1ee33f49ddab742ae2ad4cbdfb8a95f56eda50e2a55489570b96b1d5b63c0eac4e92758c0a9eb2510c7830e965c3cc189a37a5d27d85c8b40b8d4a79899de48897814a64771f4df2f508ac240ea9931a670263beaa2fad2583027ef68ac55a4e67efdadc4c94526cda55dd48c23e1893d94fa713fb01044c09cfd1a9fca868b55724212c49d84e2cb474f126c44809086d3d16739af1d31d7fe43ad27b0da51b29b0dc2aeb010515c67c47144cad09c836aaca0a378e39243d6e9976ca8175645fc3ca17552da15bc2603d1179171248dfe2d94e3cb5b07c83760621d59e8883e29d255a49a6b87a392856450f87c1abbd31b5180b751ffd95001c2579a846a876d1b303144cd4c9e6b276d55a919097958591fc445a7a27db5261d235eb9a59b598e48c19136cf8810b2a4d4033bc75d725c160576a011c8c97e2a28c97fe0aa63e11dada0ca31ad3393f81fcf8a797c648d7047e090ad48564703b68f94ccbb4108053b42a02f8d13b464edd433d6e3c6d3768b66f18b92,
  0x38d2f0e3e61b4fb68912db4816f2aa7a3bd1e228836746102563bd29d4c2a921ad5739f1e7ee8bf600824552f8b73211c33f1a3c29f8fc7b1e355f63a0996ce23a1fc4c56890971b9fa4b1691ff72378d68dc6bc69183666a678401773188b515faf681e82ab2357812bc132f8d9a6c4f3f34d2e328fd0576bd05589225b34de959c7c15897692cf80842cecca65e29584c774caf6bc988b5de2acc980a2602125d7357959ed65fb8aa78f8d070e8d71471854c94198381eab462f3c6f7567368027e42f362264c5a3ce26c9de57a3f8cf69d0a486c5b6cdbc6369400708ea80525220cc6b1646b53e6a02a93644e1ccbdba93dad4a53285b3910db2359fb2ab49fc2a1d5d8dbb8c013468bae2c551d109bcb57aae2c2aeb4211bafeca8867842adcf9c3490592299ca2eed525a3212ba6e7cb79b8070c1fc560afb25d1b670348fd3422ec02e024813fcc286329df2963dbdd10fe26809f215129dd4db106660127192266b66cfc329b750e00d5b26fa02063341b0d521664dcbacf34d6d4cf74ccaf37e3f393fb362cacb9d541511c2eb4690c6f16be3ba27edce197c63be961d242650244e29da8060df2dd9b0afc065689cc012f9b75513c8cff94cd43cdeadc14e25e2b445c013c035c90f33089bd1641bca981c16b0144633cc52b91cd2ff5127d841900d096186e924437100a91482239612f6dc6f2484a4ea564433b0e415d3289f053bf46b23a9bf913e51f71ab79b844ede0b9de91c02c2e2a43a907a78582cac20961d415b28892c887813a99bf389de343a14b82a55a646394d3350db4a8fb5c74651a8911afaf1841299c081dcfbabde8fd965224484c70d384,
  0x3e9c490f8ac90e38c65033a164a4aac604634a0a8f2d7c208cf31378103f4e12e6096d0d2e7a2397c50045b53a0d07c75f4ef4046050109d611120652cc6a5348744a78bdd031e09433201af3c3a4f95b8b92708c1c4a9cf06d160d574a019617131df909cb2ab03978774e518050facf1c199080bed4a6f7c2b7e71180ee4edc5f622787d74f8f5fab8a084aa88a2e9152eeb8fbd2a2293344a92324c93b08b106957667057d567f90ee55032efd34cb172bbff46412d5c465fb5bd33906a430f3c2dfb95cbe2e15df34bae06745850689ca58c45a06f9799af65552703c01ade8cd8ab699ba205740a0e532a26ec48926c8433d38e9656db0c31dda0b68ba8b9c2eac738a9e83bbb723e534b2738541397fbb6597a3df59dd1fa223f3a1d6b24c49f99857d9474e06fc744b699b991094f680874dfcc9b4bf6e4ae36f098b439723c83594321a1b692499d08379b2156e9bfcc314a87712fb4b10b3e0edbb733424ec80becf052f38c0708257dec3c0a2190fe546360d3ab0a27743d43c11da128b0120d844fb02bc159649c2f4c906ba1884d361d90f394f50f4dfae64bebb3077977e3d790f2c8d30a9a37ef1c9e5d485d945f501d86d2e152ad9360514d267a47c494daf5922d23a3df80cbab8c39f2c6f0bba413f40a92674c6968c31e0927588b1495f121a9e082351de6abb7edeb804f36c329e5cf1e33c406d0c1aaf896f94f878c8c04b43153c3b93d832a0f19ac936aeeec8ea177b607f2754bd6614fdee9ac560d235ad01d0d5f1fc0449019c8937b937c816c323b398ed24dd24f1a3636423203782138a47a0e4329e5124eb0bb4c9d399f915b076acc7b9b3d,
  0x6e80f1dd9d1c83a858d958d35b61893b40b2df6e6747f16a23f545ace2217ae10180be7376ea0dc003381a1cc0824ea963ec8277e2b34a12622e4735f11d82530653c257ae9174108f048f2c63dd49c568f4f84f3d062116e1406457951eb487f5a8cb32bd4dd83c17b420fd0c5333e26b8b7165e17f6e27330ec6066e2c018052311564ea74fa11d45041ecc6b37a707446619e45b3a60c33bec36d02a14e2de781a2dcb86a2a439b6ea5460476052a8db1858b87d01e7fdc08225349c454b3f3c64274a5af00d7c3e010c05192246c9677ed420ab8fd9d313474b03c3a3b95bdc9fe215ebc722d4a3ac72c568597a2369ba45d822d543b106712f43aaaa5c908d02865a98f0f8aa9258d38d2da68e5989fd228850a36139afbbb5a9a2a87f3bda80706975706ac9c78fba613a36c356c41ed7a2453bfab98ca763e0e9ed6754afb17445645d494dbf6184678fcaef1f614c4c1d49e122804ef189e318eae03b37ec06204a901737d9a0cc55d60fe489fcff4bd121d3a1b01335d899d064aea0982110b111ae643416dcef37577293af5608771a5a03a8236220125f5135308604caca234093a246ed577974a732aaea30f9228787bd963a9f48ee51a3f59be854115df69c3b9e59c1371cb693c7f11f1d5b03efbf444c222b90a1e504bbeb1f8de57ca05feba7e48dbb91c71978202e9ecb85df431120632370f0955fff58df698cdc4f19aad692ab5080e94f9800843c25b168e7ad57e206d84bd62b42d691453d23c7c8da37f41e5e8e62e0620a178943ad1821fa9f1805d6de60de52e3d20c34c28740474a0289c79a91c40f5494e5c4ca504a9e666040c361da3bc6277,
  0x4b9f4943e66c918b8196294c1e7fccde4463253c8606749e75bd9d00f5cd654d19caa2b31f85ad46320751b04812e369760021581f22dd6a8da1f2b32e84ace288233b2d70e52bcd98bcde32841a162cd94672b8c5983c885504580e2af6b8608f93c604a7a2b7d7c318a917e4d89cbc672b5b350d991ce5ca46ace9a130edfb07e0c9b2d7883ff0cb78c6c985189389d62d9662a01a9a92afc370814a9a5f0a9040f60525e3e7e42b8412107c86a47023e9407180f962f08d05e82c7b6b8657045700d82e9449974daa9ae11e8cc4e7b9ad6b235466b17bc06a9326b517b8d537c1a2f766da82c68cf8cdcf9931799e9190d94114c1a88040e9270c039344aed6cc8108db969f2c427d06199231ea546ed873d150d02642cd11837ad8a60bcf8ce472579d7624652b125ade2e8b50fe565a4f3f3c65f240c8342d7a317e4d9f421f7f7c098ee8cc7a7c584f355488f39626d118cec44bb0caa205c52c46c33924e2e6eda8ddd8ae8331fb41a3599cc4070688bae10a9d2a17cbbaf7a1e800ec8e9e0d047af981788fd5417d2b984c01604167bd020fc39362ae22a4f79ab13c4f9e4f57c59178b0b0c99a46db3c19951d9bc523df367a229ad8fea6a9f246563b2aa79fc5a57efd4d0b2be50e3baecb6c81fec90415a8dcec975c562102c9cc1fc39dc42a36182c7a494069b7c25235a5f935c74bd950189b2866cbac024a1847a3dc760bc5bc24bbf091237ab32983b28c7b388e9f7236b00c1f3a1ff0b474d9c141344066ac160e2f9c748a3d1c4a9294f2c3a84eac2c58db4b88f5903c0d52161c178ad0bfa2a48f405338050907ebbcaadd3b00500b98eba79086022a23,
  0xc39837ba639ddbc7f03f90ab258988fec22b4182535afbd163218527336b863d3e59afb46dd0376072a7675b69055c311603372a3fe3a31a23bae89073455ff52cf133573645ad03530c5c31331ad3bf8507d3169942e527fa5a2a2bc5a048e6be1a7f446ddcf08a0faac3f236014e8fb5071e1f42749a3fa0edc58956418989411a26aab92784fe7e42033158c98496f04a5007fa565a40c03d131e1987f9b8c1233a124770f02da7ef43f1beeac365f13160096f6c067d19575accae8af48855760f2e28e4ff6831610800bfd9c190e9b1153c0f204e23d2fb222a41c019e685925e53b824b41385dd4826aeab776c16a883e8af5e96b704a4c280e02325379f0a805c8c9b375023d6ad8acc5f91c3958d97679fa674c83bea9aa527697cadb5181da9ce0248f7d332e63db587ca3457f43b716be1d1803420086ee5128263345f166cd4a4ec61c9205a9026e3d3863c19228fdf07ea3e9cfb5adee03e1a251741980c3a8530e239c52801bf0cfa8a6bf826452ac43533e04623161fa66b08c0fe9aa76aade4ca921c9e215018d8398a7c431401d128205bb5b31f25d75c800fab2a9ea76989bf19b42b769642b9a9a97b16651786f90a75c738d4c6e669ba04cc59b7d38c46f2459b19dfc92d5b3bd9267a2a66409799bf8040dfaae9314c81caf0b30d58490a3ddc250a88fa37c41380553b5ab0c94fc9cc981ec229c34ef2f712b2e00783a9b9f26144004b0a60a752be765d6e4b7cc1c6a2b4a626818caea570b71c664a06314d18e332a2a46aad9a415338ac3bc5f5c373d136dc5b295d92912daa435cf1d7fc2031b4f356fea928223d450b820ce38ed16a9d593c4,
  0x2e7a72ef40a48c512b4fd8f1cfe4b4c5331ff6ad0ab8d8c0ddec856b383c746ff10815178cc8de20a411d3a98b5ae590e71205090cdda5cf27f09000748311224efc36596546f2a1f190c3e14bcb3f0047a4953ebe025baed38d881b3a5d2284b74eeda40da1d11ab2b76ea0edf83e18e897a9286914e2a8a34ee85714b1d7fe254b97959000b4bb8498046adad71d76c59306a395bd60f75fb84ffba1e0d45256184861b9ba41f5b35a7313fc50030749409ccd6e0350d208d86e39ec8601d05b4cab4ee0b06bae76054cdd281db682036a0b339fdb183a0dbb9c3e436ead21c7565d18e7c319ec024d30b981b19111c1c49956107d96c8d3658f10103c211b1d820045d4f849078a96b3eae563ce45bcb29fa2340cb5445443a4c8ba4e36c047251e14439d48c433ce10bd9bd23c8a599322456b19322800468825a736c3e34c463aaf08fa1b40bb797e0a226b5662c42de2a01e68820a7c3fa47dd06bea2c66d058f9a65b874183e7d6bc05a643d8368b2f22e90712616835c178f04aaba317eb8120027d016b90ad865a8023173f1538dc9a2a2084723cc7b031180e182a94f1b700408d9c563226e61696a5dbdda444912ab5991e0ad74fc8758e198cd4f629e1a38da0f3363c97250312d140e82c5e96f2996e2cb0bc68e73ee89213da33a224d64682615c95a008bc8a181dd8265a0b73bafed8030fd230c256f72fd0f40b2b4bf50d1ced65b2540724d21da2700106cb0baa7653dd0e2c6769663d0ab97870f6914ef1c7b41981a343d26e246aea4dddac15a90a21753e0407b5e28b642b13449fe83ba82a10565aea14f018c7c06f4a9bfaaa8e4e5aaa09524d484,
  0x8ce98f073c22f69679e63ba6a91a53cb1c03936dfceb7796a6dd91a7e0427b1f3c1649529e067e5f293cbdf041d18749ef6c62784ac0c434fb9bab499932a7d2ce1569a770a1b1475da9f8f37680b2b958e49da5e147b48900554f8ca9f0a6b191685e747b5225e99590a95628225e958799b04f465eb631e3af31376598bf702823e3283d9e3c0588a69ed2c4c6829494e0225d558a40e781490a73d4d061a300f29b631bf191e8a1e4dd2c01d19d7956471729f89f3c4cdb600c794b117106e0316d47384befc0ed7af4ce6804e033dbb37042d7e56932047db8b682299f21ff41a39d8e47322374673aafd3d0a34d6411a84ffbd94b4f3a2c94060486af4202155d1bf0cfb3347bb28ec268b085f131bbaae0f87c208ba1341324154d38ab4b814b7683d8ea7cb41de2502fb243ef07b88cb63435d4bf4b076818ece2a7a4fac13d4f9725d4cd515dd50610d546958f6abdf0b7f5b270cb06a257b0d48bfae2609852543f445fa78ae4b1c7a8cd40c0f9c1588541da87b7891b8988edcefec8a9e72a4419feb4bc8f542bd31803004bc291dcaf1bc1a3f3b8a92e505aad427fe95dae674379976c4477358314332d2767aa68b688b80696b825a11d065044f6257d53a65a4240a6bbcc5fb4d30db35f69f012994767dcd54961b3492a1435b976aa0363d688edaad270fafca21587d5a64c2f9e861a54b2aca1bf4e99e052cc3915f040b401390f64167a1f422705c295716c485b95ae88897a48b493beeab306e480da42173dc68ea2596f3658bbb762101bad69f16bf0ce50459338002a892e24f8d4bcd07422b64cf9a037f6cc29c1590113cffa5ad09f43d4dde50480,
  0x44db9246e55014a04160531363c942a79159d83ff9755ef5f62dc059105264285058abc34cde32a24cccb81ea69f6d75643abeb7147ba9b4f78676a0b07119e309775650c6898babfa259336a8dc6cc9d26f3998fc7ae30c5b99d53ff37eea4f3fa00690832c31502853be49e28b6621d7fc363b853f6831253a80f90032c53355d9b34384485de22f8504b8803103ec953e291f631085b92c8ecce5d002c51bc834720f1496834d0192ab748b40a66084ecd64ae2599aca8d27f4ebdf4a982bec5e71d8f202fa80e92d5c1f0963e289658ad3b53c4d27eb5066d4cb0c98c8600f281a199be11048f406b34bfdb6cd46920f68bbbd546fb1ac07e5ace460d52c361d04735cd240c20f2996140b6f3083d3a5f707c8d27f5a48c3fad37623932c85598847a7ce02a60d2a34a6aa28409423f826c2de172b5172843944cced8d0ee42fed1528488474ce142e229439b94c73e3e89112a7a65654916858ad97d6289014b8379b414ce76757cf0b949ea2103eb934b01b2c090ee4a4562c877e2c73e9b8822fbc98f7c10676d5994932fe09dff315f1b99f33c9069d6361319f70b1a12594d4abb59413b1b85f36a7a951af2a8ef3cbee8fdbc6fb41bc5481b9a610aa4ede1df8281144387a806fa886108a97e31ffaa526a014eaa3644f1eca17b8b3edc3b4c99c00c336917ab13a7f08da483ce10f3d30b8d6081305445e0a0c069b82bd6347cd55dcd88c781deee0c5d0a360b491396ae0264a33b30358e2080e34d1ca0ab0e873a6504944d61ac3ba1f24558e46ca6be72a868467200185bdf2d11cfd63ad6672da61fa349b699f9fe3dab0bc640a88042324491b9a56aa4614,
  0x805a85648a17b3aa39149c5a4a44c4a6d2f0e02ceeb52dde2abe80aff695e697481dfaeca84604a261dc74858ea7d78988561420291889d0b335b1c818b9e7c29060e7911eda5a01640c2a7744f48dcba1cc6cb61e71f38c3240d7681b9bde0c2651d7722c6e45e7d9b1294779ccb40946d1013aafeb1123ac386c50594a1d22800504012a809bef27e144448199b0b95ab3295e0571f9bd348e45dd6d4dacca9a03a2fb3245e37c4be16b4cce48298633c334ba3111926d7e532ebc197d7057ce4901385b503d91ece8ee69e85afd801f41ec103adc5b0b049987d86c22b8dcb3cbcb060c4e2d05d0c41d880193ca429cd7e4e538cae2054975868e6419478393314e52bddc1efade4e2bf4c318d6b9f5078ee6584e2a16145501def0145b6aba8a995b1c6e93632f5c39c83c8cd6f58e3ba6f6b82df18d5d49be720f4643a9f4fea403ef30bfc655ca07730b26e30811a4552d855e857d32d8d53fff3fb7794f3b3fa56aaae9395c6707152fbe820144fef65072f8df83c5535d923dadf1af94170e0f0de5717ef1ddd2f1b29e85812193ec35efaec98872e51ec86493b7a142778bc889348d2c544136f550ea3f8a9e0839259073820a7e020aba86e2244f7b5390252249db228cd371c518e6f2a1c56535e0628959acec19381d01454dcec2158032b50acb3c6c9d5d008a954a11e48f1e4b50bb4f486a3c78058312cb7ad206b24086d17a77b6bf879eacd17302a5027e7375e24d39515640bc41f2cc2a24b6571e349e304127698805765859799411dd5c2e04f78449f63849d5efce823e4e59278fdea19fc0dff2e90e2653b29c3026c2536b689b283937de992597d4,
  0x9bf570c97a03c42d0cd244f2c9c8219beab73348b8efea557821d7ffa5f6567281e5122a2f10464a12a84286ce48cad33264311facb700f22790caa8e476c2d38122aa6c98bd819b79e9cc3e00cc50135c0869527eb6d6107488a8c44ba49b7d7c0b6ce42f8daf23749b9ef51a22c704ab2e095c1336cec77632ce97a04cf0b02b517bd447579d81d51d4faecfb794fb7f64405e61fc1c986bcac148f0d18fca38da3f050ac24eb26b12444901c17b8ab907d567d775281aab03c195027a343710ea16a75137d8b17a06b7a3a6ae4b8c5f0c9c697029a3aec74dd3b7d356638e7e254a2c6d6260ace9e7b9a18a57227c7169803dbd24743661b5ae151790117a5589a8846c9bc4bbd96845282105d9d9710e22131840326892ed201964906c73ca92bff55840812f00900515a4aac8594e22d3e4e209162cbd82b3d42bf89f0453488754f5e31d3e5e195636785958a75e475ea8fe2f1ba5734b94f3fd803fe792a2c3b6a07df5643f8c92d2148eb3572902c234bce7f3c17b3ade8e66b70ff5ad2600566e6793763c6582eb4b7edc5b8f69625a44639e0c4452852d3c507b54e1bda08811af91e1bd55fb4236fc24481e894c9fde82e0c9b4f83e334289782b46d1ac9829b8939296bc843f01e9dca609e25002ce118c319b8bfc072e4e2174d139a76ff51438082b6194f009dfafa463fd117d7cbf78e1abb75f45949e120fa167cb0060dce8e5912b4990f4472389c965351e7e4cc23f9c186223e763b038e32dc98f4b5bbb1d5daa5c55cfd183b077dfea8893043f1bf8629e7322de3e26a7a1eb89caeb1fd086af4ab19b2398702adcf33a11c9c3aab22f155b267d078b,
  0x4d41aecd508a37165c63f1e55d814cb42d81537e9f4bf152496da6c2745bae3d0e86faa4122e3842f66615168eafb567512d33a4a47942a83354bb4e3fd59a0a896411aa6059e6598e44a32a1bc4298fd4b9c6029cb2e730139a923f1c733d3f608a4e367ec5c1a81b061640a201ab7c008e66af365144f26f31d3d0c8cadcfc0b18cbcc7674f3124f2a8d73a960b5fb1760949699d371f9671b44f7ee3eac0481d8b20429f3dba1a9bc2938be8fe2051e56956899d5b0e3f09bba7af6984033a696514f64c2a4066a7e8c5bccf652fdc87a34a6c7ae080cd99949a8263584223b61fc496c818e7e606ba834f3d94f169f1399c5d3bf4e004243adbe2eab1fb1458daa0226d9511d6d3a4d6487dbfa803ea58cd8da8e06de84e189b7d8460ca48ef1fbbf3ee0b0a7cb545a6b2c39f4112195062b891dc8d11760420ce4d668e05957163308343f394566961cd87bec411c40f539d3395c8032a3248d1c410d8b0f96e19e216958dfab7a3ac5f7c819b823bf38dcc64bd1d5757461e16ce7818ffc7ee8b498916e97651107177223ba9a8403e9cc13e9bef1c8b51137649374ad45db3514c8924669db1f43f6d22e93701ef75d57753f264c994dbd173618265e8cf328d50f13b30405cd424c9920fac77bc5505c06a08064727ba5639f20970d4e10a3ecc63ca62a058eb10bb839125b93828a51ac164aca8a9ed00c662822f6077d4991334a736bb8b5928d1c79e49c03b15cac6e7b94a552740e276d92ebd8e92fea13f9cfc7301341cbcac9f90b08510b0504d8959a1b64ee854b9231bc2814247b42fa3c9850c0b6baca2a55a64522a5e50891f4d2dc4535095ba6d99230,
  0x68ea8826b225230f5db1d1aa6116246be00bdcaef2f238624cea0484e55d126150ea7a7a3c5413ba05fc90f31f07dc456c8ab8309b57399dc2567fc50674142a9652d4650d0dbd0b2f3bd94b6601467f2cf42695e2ab11f4398e119db0f5c6714551efca2e70ae208002bc326da7fd54f14426564ee3022d492a98e50b5cd3f06cb934b25f1377ad66ae5f7312be467a0e037462cf842ee1042fa5a6d0d6ac829029a9a887e4da364bac0f111f633d1c895d05f15597535bdf4279ecf8b9825686fc443ff1be5f0a6f34b34145e1dcc58a66e9ccefa695950a56493265656547779c6cae132f543dc9d7993cf513d7aafe7082e5c2c5d62346ebd3b03fc2c64c816e0ad299d32131e83e0b2cb2450d644d10a444a50e820251bbbb20eb9a7fe884dd85a91558d8bb7e5495eaa1fd147a73c9d379bc9e99ab8800c16761e419cf09cb985520ef62ac1ef4d5c9c28ecc4fc620a93985e01225eea710b70ed7eef06a9a0ff58eae8d12bc8590c7276a51ecd0f9f9b51a0a2c5ffb9c2c87336e2acef4f4d6b76cbaa4522ceb26ce2a894e7857640df53aed338bf4d1b4e23fe8f023c100408495545d7ac8800b68ae42a6d9290c3235840d2dcac22e3c75958ad251e70c6dcdf430e14c00a61194ce496650006101b494dac1d1b1955b77645031352bd80f2d52f692a0e7c4593b47b18ee86a861190540909a0469ebc99e8980444636e2022ca8c5ea52048f8d02b62141837b4e77a926349dd8573d5107ed6db683c04d5889bb99739c2536a3eca804efe80bb0cd427c42ee965ef1ff7e0e060f587d79336a154900365709c64131ed4b5d1fa26d4431e76e3827a550bcc79c3a7,
  0x25d8c778042b2b289ce546826b93537411cb9a8dec600bf12c58a77d95620d0253ac5be2cc8c1dde88dc556c6c98c742af6c42c35f8d216780564a225991d945a7c3a7db90475920e545849fad4b61cb9ce49490f7181f4e1d5dd2ef7906639760151b95597e9052e17908e52e434f994ff89fe32534ddb9a295d52a58e95da94564d264fe9f45d3ef0e0cd9a21c54306427182b66398536ad4a55d88dc07122905884942a688e007bd65c7af150abda3c2acd43c349414f59803574b75cb172c2b9487666ad38b8c08b1cb117a849f24aa51ee037a50a9bb885892e83618f9992c17a2201d04a9a185b16c04b35c734106447cd78543209bb4d5b8ab907d4d1114dc2fffcabc0221a301e8490bd6c618111a1b680a2ad48407683abd354c9d00259c865bc5632cb78c49b29ad2243cbb2e9336a5da7ed228124c204cddf0197c31d2db1f765109485a9cac05a1333325c5ad20a93302f7514efdd2ce4b08617a8f09896d6570a7f349a60e4f844b54e3515557c072af0a5c25852204ee065b3f2aa5b3da977225c245856cf4c8b1e250a466b7a67838e76e1e72c1562e31bf322a8716fd5a1202ffc0788c130ce0dbf1d0d3271b026baa299d99f69b10b16b038b5aa51837b102f48924a16b0264045145400061aed24f3d4a62f5e782cee4d05cd8228f4f4d02e76035b15560d4f580d8c9ab53dc6ec87c816bdeaca2a03bcfe7b69d150b653918531689476990a500fbb31f306ddf1aa20e482d736c6b3454ea924c16ae9290ad6059efd3b04c608376e21158ad6c0253fdb9740adf2f2378e31d42ac6b26845e052a50152413dca551107e9b21d40265211d9e6a9656d48,
  0x61d9aca2ceac6c1f574544f1038e8fcc9c22d96dc92682cc24ac44995678c478da83676bbb174d348f5df60246b3f82062ec9170d608e35afb421a0e582156e9964f80f0905115a18fa1e2528fad9233067fd2573b045bf4dc3382e570bc541a8acdebc955b04094655a3e9972d2892131aa8ba903f5a52de3b0026aa8d9472285d973277625f224f6622ba02ed0e54b7c667eda20e09f948f2d31c8b605be00ede23d3a64e1c2d2439c8e27a4eeb3b039e4a85a070aaa84298731dd1298208bf609303c16d8b5a2758b2e24d3f10ad9a47a3405b75a22200b38d77d6445eb4514cb38da3889f0aa0a7931d891722834f34c1011f2e4efa68a4ef6e5c3f2a5e2d0025d1d9516caa582aba60f00f20d1dcba988e045207ea01c0d850f96023bb411a8f0aabb24940baa76d8996a391d5c5419654e315f582e2c1ac3dee93f83384985a62a35d234091c2ed305a006473886061754df46104914287404a90ae608bf9a66a40540fcf52a652f091704cb1d4929d2a888dcee6125688c607f5fc76648c8851b93fa5f8c89300fecbb41941d72eb2f325751001351ae635199ce62bab6bb4e5e330fc299f706f462d266bf2191d4a851633cdf633e1dbe754fa604e95c2fddc7a782441b2656659e1d726890856884408d4189d90344727d73c2e80ac03326063ac64eb67c2ab79487a97c4b29e96e297c37c9f8150ee7684d3bbd398c90f366c5b8b2382054588d18c2a198dc191d68411d41256dd9ca0ade2921ee690664be5bcb332f5d6c287063335202563a161da625296c8d4f6811b3faadfc5d85efe7506a4fd052b183c6370feb05bf92c9638531b41fe075e4eb5edb8e43,
  0x88c887ca3c562fac240946d2e2476b3ec3f0ec0c9686c61974e335c815100b56faa0cc3986254ccd509274cb42b2231505086c3e9d38aad9ac438c6ea449573a955656c88ab4bea777b41d5681320ce15945c73bf927e54498ffd9750a67f46a988bfb6e82f426af375a260871e831a0d46f93762b6b3e9e8836fea785663c8d1af8a1add7adddcbc7b188acaa3de08bc93285438e0985cd2f5da34a0834fc3f9eb1132158d818c205499069f54532ac46d09fe94257cee1b74e91f51718498a556395b772b294d7c6073e3d5f77cb876597608ba544d089403ceb2fa632da81968d8e222ffc014ca94f7201a2b47de43bf5a1d465142814ffce704d308e40c549b75a13284febe87d9d11674098515f369a5d48233a756e537e3a3b301c7a74170d591d04af6433245c55c07ee335285fca469d50123ad27417f40a77fd0473e1515b8836c0c7b5035ad8b6a49571647be9f064cc115c002a6ac9fa7946447a3ac503db50eaf3ce308048f62540b03399d19147f81d93825f93977e0f3827fef1400e8114d0ff9309ce9b291baddb7092209b811e23a186e34d7b3973538ffbd3b9288f23be6a56e4b809c771941e90e301345e3229352edece9298198be6e56d05455758f21006389f228bae905fb7cc650d80ed50861ac0df0dab4251fdf4deb0cdac565bab0a76c270483eca74d86ed045dc6b8d72c270c8faff9f93cbd7a6b1f6f06b82523641f5387f4a99f682bf5914444b67a385ddc15499b6379daacd32df4e48a4d89416691558154d2f6338145d29865ea4657f229a36c0e20692f72f7756e13a728f2708994658075bc66235fc0e524931a81253adc154cd86cf,
  0x4dd848282b8293b6be9aef2af29cb60dd69ee46da9005c08d2fa9dca1ce7d3cee5a3261aa87780a6a3f859066afb61a747cd25ecb787a6f688afa8197109bfbc446f2dfe8d5c10430a48b53084e00f958e69ec14a184dfa7a3ce2b49336918253e6e9c5cde68850e46c16f9582c8133e98e6523074b0a636ec1adc01be82cb01b132aa09f70bfd0a5ed35c28260a0303342212742753c6e7e1043e3c4c262496163991e2fba413d38fc16a20d26c1a810990f2bd1d66f549a15e06a426e5ebf231dd02d3bcff6284604d0b35034ad27d08d6528b76c94521f56e36736d5d51e8ad900fc36f832e7253c6515a758ebded7a814f67c654a6a13845010ffeac1866452aa7cb62ad88299c3473a254289838683d3a1af9c6dd78e1d6d85e809c96e71ddd422a5c5b335ee8dc4192c2ba6fa672caef28a835a1a5dc7167f5ab08cacbbb0454c6e135cb559d594fac55914ac82622ac89222637f8ee9d5d6ab43629b04bee247ab48fa0fb292192798b596bcaceee2c26f5f4a4e17cbe5caa120102db527160efd86b0d8a7a55d5f3b88856283824c7cb69d3e287421c63e80dc6acd72748d034ce82cab6f49bd6651fe3592e50ac19685b1166d67050dc033f22193789b429f8dec6ce14c876cb41a6a19b8309323bcc9bb8778e048aea9fd0334542a795173d012423d04e756f3c9f706612b62c837e8cfe1273809437ad36bd4880f122801179cc23bb3f0f9c3ee3a8a4f2a9bb54477bccdfc6e2b9c43aab42932754610f93466df2f9581aa21a6bbc6ce022c455c069cffea780da5aee68b1177732bacb1222d09dadd358c41dc76a08f9ef1b5cbc42590831c0efc12b7241055,
  0x196320e74ab81c3db4f355b4fe332b947450e1a18be841a05473b0be47c522626ae65d3166211ed5497958afcf09fa67dc46c5369ae2687c26938da2fcc5d7933ecc54467c461ecec74a472945984548c8837386cc338bb26c884d4489ea970d4d40dfae69d5c436058dfcc1ba67d6033d8f1d1a472e4648151e3fa939ef5b165cef8bf7f51df6c53bad1824a636906a6ef1b641e90a167554cf42cd88886a8208c26c710e29567f5a147069b8aa25b59ae2d03349613252cb849628c8b5a2afd467949093d435f0feb4786c4fe9c1d9653878b55011b7d786fd578ae538cb5c5ac0f899642675cf343fef484c60284d377a5733e03e7c59570f170d7038912a40e8983e46941ad8addc7fb9a59fe54ec81f1273d59ab8394a09e292379923abca92a5bea1732aadeeb03ca9c73a5be253f2054199dd38b40d895c94dfd64b8b0cba251df66686a17e633dd720f9ae2662a92993bd024ba74e27c1889aac6b6067be54ddd5b95d0ab50a54acac1951e046569ac7487c639d93ec6da2018f73d07d86a7ab195035bc81f54d3fe2bcb30ec9b52559c77800f6b20ea0e7b5c380f31f845666d35734be810227a25278f21ca1f1e86f0d29152e58c5abf40f24d72ae0b0956cc24c7e61aadd71babacbb5991607b2200d3f16a56459574c87736d0eb2efa169309624bb148423e0a0d89536758918c4eacb7294f134eef5cdb6a1b3c0aa3066f45e7efc0812e72f0482f4dfb2b2932645bab2ff40c1f6b1f73a84c52b8de8caf48b4e21588cbb2411885835790454bd7cd4a05808c71d4543d8b2c2a1540be08a1c95769b978ab73f588473fadd59123e59f608651b864d5a4b6b39,
  0xa742a9bcb15eda82f6734ba8023244b55d28962a9554b5fd40a709b0f5faf27f36cfa951f7aa41fc0133a0ea778ea5a189a86c5481bab1b992699ee2e746a2971191d7c15454cc50a88c9ef5037f097b40c50b411819b0cc80f6d7c233887057076b91a05e094d5bd2a348490f920d0350b2198b0ebd857c6a49c198dfd27fa82212aa8738932e1136ce78a23a005941dcf657ec92485df7958e6a6b4d1a172675b36db05c950a38e0f5110ff09544bd3316a3bb923ddedc076384834262972db489a5ee7709c78091065b535c55aa99ea04252da5ea1f004d49f10983292615f560e8fa9bd28c61554adb3438a8ba7658fbacd24ac2d650a9525be537029b1cf4d12e44ba256570a0d49ebe62dae682023f15362d614b4dd5ecaa8b7618594e99e14a1fd367cabd447668c6e9338c94a1c900a91dd040b0834a3f04df8453bc6c9177938ac39bfe6f5b1b5ce265c696880114b937c67ea2e7b26198631287c3f406c19fc6afaab2f6ae4eb4d82c6b101bd95168d51b1f95365837ad96dd403396717840e5450d801e6110e57c1f3e12d815adca4b15299a7ae8dd643c6494091aad84a287aa99dcabac7235b4f4f89967cded711c78028407962b9a3599630c1cb89de353e32c7a58570e74c0a6f5bd37c141d50a6782cc8b6293a55a4f7b68916699b2b890f84015903de0b5a920013128ae2c8185a2857d120018d91e4007721427abdc28dba9b57171575a42999181cae6fd70d4a92398087e3158aa608032c6a7b18c1e8f0277f5555c30c7a086130678ed5900c01458b36e6c4592f95ea3302181b61548f2d8bf4c76ae139eefe39e41a52cb1e60c1c79660c54126091,
  0x2741d2c10cba23a9207912e729398693720484819986a85cb0483502c7223aae1601dbbac6613aaaa93e2108862cf635624b59c1cf59b13bbb0aa84183664f5ea22246c05d600c1dcd600d6c28f6ea724e0c51ce93f6f4f61b2261f523223172f890cd1e8f148d5cf4b1d047db941a8392b45a8815a7588c2fab3122a100b33f896d4ab3a705c423dee215b837e85a7d7b5e52c18c81574f64bbad1225c830d6635781faf43456690c7aef1febd29894257a8782b292da53f19e2e2d85a4a6bbe5ae96a132d4c09143ea0a6e0ca670bfd60251895baa45e3cabdb6a487562c025be34ff1103ca8b1e2749a0d1fc0d4073da91a68718f216ce76129408bf60a8e09baae611addf850444d82e6e851c58436035095ccf4654b57988d94739a9166f4514abe3302aa2592844e1de528bf903954269c6c2289258cb071be5d7743980b15ea9b990c31e890e8c960971f5a9a0489484201be93334b20f809085319b5bc8afb96c493dbd95d6430a1e9991ffb2579359a9680b4e4e89b6d92301ec4d2763b11b4fd7446f4353bab0b0c737c48a571e2e9c9add57019601656049e5ae00f3c73796f9bf547bf2a6dd590e4924065b71b2568a77da68a120b1d3e76731b9350edd6c7a99845475b8b4228a76d4bc0d02970c12708c84300d49edb52ed664a84aa76f3cc3d4a0198da6d673616376a07ad438e4e7ec91ce29a160d08f1ddd154ff0a3eecfa7c078d5404af61fc6b975418a53781a6f059a850a422619cad12e11a81d46d870136317dcd7d44c47e45e6ea303fd25c9881393f26e0c2367be5d08d476c4ae000024862a632819bc53490cad0cf8929dd46cb161a83092bfb,
  0x54f6c78ae87631c473a43a4553d6133458c93b3abf2760497198c33cc0cc6d51d24ff7db3a8c2c22a044d4b52bc2c6b6ca2761ed50c0382cdba862d3f5c960a7c376999500b818e22805608d2336a54aa47d81c8caa98480f1ef0a1959e83490eda657142334151763f047431c9cc2ccd777922f44fe3a88f03501483e809cb66af180b9ef2802ee73f8767a1f4ce7f38a3c9606c7637ced0098d04a5a4e6638f0b6d63f04dea1bb1871aa1c71b21224d8c1219541d9a4c7b38326b3a90e5aa6f1fac49d87af22a58ed846bc67b0c5706042b2f5c7484ee680374745e31b1e18854d01f19de4aee9d4d4c1bf94f47b2a129d2882a8443935b8722e65223e57d8c4fa92fb6e4e5333f329288c11b9deb9115187b4b7a748120ad6330e7d21ace32eec82b22e7f589182b6a457f7b3fca90bd0c849ee4a3599cf5342d09e3f8642a13a6a9cc74df9729e35bbab632d6947a707ca73095b172fa55ce41e25a461c8a3863166c6ff714ba295270d6fbcc940ca8f728428eb46e5571b6b0d996f0193069a338764650be2760b6c3880d5bbac63341eb54138d7a7c6a5112ac52ab304c6b18beaf4ed5d5a4cade44534594fae654f88188e7815b0f07ec451c19fb91f930614ac2e9c7fa77242017268001ec640852047226294b4918b9e5ed2a9ba54295a4c28689398d9e6dacb7001700600a7e460509b01a5daa02aebe027887b41ca1411a06e2caadb0e86baca6f22fad2e55099a16c148f4e927f3223fd87d4511dc28d2afd507150d8b5afec70cfca3847914760252c017ab9e856c08191c1af7959449863b705f959b1eaa2987136261dec1860852917d572ba359484d82b80,
  0x30ad3418982cba936270eb7e6a175e3bfa8a5d1cfcee42e5389dc7c868b5154fa913eb6bbcb05860eed078de97a3c3eace024c82652d8487fd8c1a4a75ea16afcb53cadc53283096911315c298eeab7cc956af0b49f8feee980a5a0c335791023c32d6c1af9ed6cf3ad05d65dc9e1cf4b61e38e2a6d63ac044329e2a35092b0a0563bca6471599f01bf69ec413cbc2827362596bb7e8f450380ac78ca1cd0d56955467cf280f0f6c996a084e9c28ffc9b7d4368a8a24120d85db64d07f140527c30f7226314257904f36c2881900b4f72aa90bce69c28e521c5d4558e43c9d1d7e99286e9ed845fca4c0ecce747a502c2d2458f5bd34d91c1f4de4add560393214612f1d77c096d4177aa88935fda15ba8abc3506a6e6fe189c473a10985402469c2a1d853a5109fd0f3c15827bbf754579f28add03d5a518805a5eaeae91b0161294e7a09ec40fa0a9c3e43b4b8fa0f05c064124a10798e9390cd115c1a788a8aac1cf4e19ddabc45220174183cb05d212e065094d95ca9f513a694982feb0391daf5ca5b627cab4cf6c6f703f8729677ea466a048d14a964dcd63125263859b05f802dcf64593bb9a8e0f1180a894ea7c912baac2869b2a5d5d8781ec143292c1fa2e64889a1009026aa7cb1e411bcf474107918091f880c54997d3040ee2c727db471609202ba0d641a3ad2ed07b5c55034fb9a1cc366972e554ae00c396ceaa85d6e861e349f09f80728191de59e928437af270154122cb1969b4017c4ace13ec19bfcdabf8318cf33f81bc74fb796b1581b0796053379df1add443005aa3d3425d0c28888914f3dd3ffff418b6e7c9d840dbda914cd8a40ad0c7784552f,
  0x72b0065e6e6686baf75971b220a1019871316b2f96f435b2b50539dbf625e7047581ecac00778498c6ed92bd34bc98d8d1623b8f4541ed0e7273c0ebb0d1ad6f4ea2936c24117568ea3bf8c8882b315d0632898c2f67cf7b3a6407b134f5efb178e5d07042e5423ccae417081ed64fd447d53ec1a61f0dd6c5b8b95ac02431e6d9d6711fb6a9b06358f8bbe485dbd4451d132dc1efebc3db60cd0423c96f5f8d9ef4b366397e81a8b48f4eaacb80978209a3b14d7235833f524f6fa38c084e92401140805f02e366c2aa96138efe247fd679d484245aa8cb0c9ce731900fd50a225d93212819c7bfbdf13ac27633758c031081e01a90ee10fc914b19f7d48edea98f1e1441988a2c4666a311c4bcaa23f1d05c1b25f853ac85c7654c2a6b29ab46e42739810014114eb16dd093f3ec0e128ff499889042561708a4c4f229c9b8b3b72d5186aa8cd0b4354f6061040348cfa1865951779ac0ec092d5fce0314459ce23f216898749cb92ba272dcb5faec9951d59917192e4873cbf10892bb5268a84ce5cb3ac2ee18f81865c095940a61d4237559a1e4a8f669ce6ae9a689665c5fdd38dd6f3c01c81b3c0cf50522274487a5e119e79e3787170cf27f27b132e779218a14b71032b4a9a7aa6446438295c3959f587d3808e6189f21337fb45f1c9ab1ca16561a96d560c58b88daa834304dfe0db6c6368997e2ead69ec939da09e79864ca77dea521525573651e553d5fe63a5e305abc6415c69b0d4a36f9362e25f76604018ded1e6b0940b66d4c1f0188932402821df32d55048cb0eff6e80b4ecdee86c51242ade2ab817748a0ddcfdb2c7e113d9bc0b561159f122b644562,
  0x4503605692cb024310412978af60a0b7991c03992ee3a3b1f4b4aba36264a4559a89c00808e7661ea9dbe4d2bd37770b118a130dead8834b2204acc992f82223a05744bb9cfddb13341c745984fdf11c39987e8444a7cd890823c7faa054e1ae33a5061a1859473c6594202c3c54ad28f23f86e7f1183484ba40648898c6d8c56b2b4c22af448c94e08a12920c1cea27ac4cf71a269a30443a81766c36bdddc3d77826ee9fce2785b9271dad60c4d0f5bfe302c710f9eadc63d943b14abc899dc248ea90ef506a714bf6c2e5590290e36b0c866f8b7d7fbdd3968306e032d916bc32eb0c9607e4fb0610fe00273084902e0ba071cd0e438ac5a6e6f5db1c38c71b1702729a02275ccc132c4be40cfdd9f89541d114dcb2daa4aa551c8877846f0f286ffe812ec677e75e391e595d17244e0f6ba5b22e5aa12af5fea941dc5a4aa0494a207715b9355a9a3b07c12f0f0e7915ba10a6fa3057ca13bcef618d5651c061609491d1540e3e0d4f6adb3c75b61bc6215a50cf1829da01755166dcee4046c81d8aa7a669bafbaf66e07b9d8a6b648ca38218d59702ca26f417432c0c4bad9b9f787584c2c1b3ca3310fd8e628a9c5cb5413781cf2c8748d2ecabd4a4dea4da0e4b0ea9851ea05b4e19381b9da802b972c518b1a08319f680a4d58eb3a95f9a4357c90cbcef70a354e3b6e41ddfe295e4b589588d7416ca0c504ace9b3a30212947cee5eb05a4e829bd02212b40e4c034bf2f95cdc9ad3cf044227a5deb4d988dbbf8c56b8d9a25f384f5d6d2ca99a1b54c0a000a0550bd9e6a661624abe14799b534813bde6822d2dec721636810c8e1728434936ebe4ae05785d9c566,
  0x8b0d7411d656bd1578e87f48c62ea1dde2e4de685eca7676442b335144509edb06e4d99851320d6481e63a02c003e2a988ba55b859efc27d4d3745b087cea4d22b61f2184a6e042c51b3c18253328a8dd84553ad41436b461977565498efe48ec410e020ea4156a10af0ec1502c9e0eb338297dea768fce1e29b079ace84d96f0a7f629baa41c089865444c515fac18aef21a9e6a39d7c183cec8a433ddd85387d67b951088c55ee4170e1a249c186d4cb46afddb3402c72b112fa2034b876bad2ee9254260269e571125a3c127244296d0cca4f6916bef19563173a14a32a9007f8f9418cbe264ab9a71abbfab5f23654fd983ee1f5508bd6842be934ac92c8a1de455a2fc52db282194100135ce1bbe441f93710b2a7f7c9af58197a8ef26cf9063d8fa7918afc850a8c43fbf9d5c58b7d6d3c3d10899ed32609363cefec1819489e17d48410d4d29e1668f1751046e5a702a01efc551255a8bc83432eadd2f7263a6ccbceaac566730b160f360bc04fc1d5d78561fc188c6077c3125e6c8c421ab3c5f1674310dfd94bb9c29a2472d114b8c66272334f392d561d7d08b46a445e60090ffe55487a1eebe7a77c87405629c474e346fd142c599cb24127773d36c91a9615d3fa1aa203e5b0c6aef51d4a57bd794813e4b90201d89ca8c6ed8936292530e5fcc8ff378c58e2efb7aa748750acc7ea1113675f88c42b4ce75cb05f1a6e9150659ca8507f140122c83e8681492b9f8e2a480fdd264507a6c12f6ad3ce92e7a1e16a2d478cb71c5b6bc741427e8b59ad41756d239da2d1166ab137613e9e37bb9d03e58a9103e9ea0e2424cf414a8a14d08845925f90cce80a1331,
  0xabd0e07252990942c8717bdf024de00f020363483f611c39b6ea1d33f3d85a91f0625b80d051077662e426a27e49d2e35252bb7999825b30cb72a3e75ec54fab0bba531c1d25f994f01aa31b75724aecd1181984c2945a72b940102474d1056062e72230ff172a01202c0e2fc2c206e0d1df0f6b5502ad0c27524e439c32f5f85949faaaf48291c567d0c7d9100c17beff3b3de1a533ef333e188d52d062f63480e340e0b3e7a43980e3f4a999053fb12f39d45207f5e556e4d6f3a06a861fffe85670b0344a823235c8869bd6b8c01fb5520740ba821f5b969ac01bb4d5ef5fdd71281521bdaad19e6766434c86a260a2ed2a5eb9aeb430a1c0dd11e2b4589229abc0fae6a29b90a0ea6eb054c95dcda41737a8feb4cdb490df5995216278243b220f93369dc0f2f80e570ac03ae2de0b37cb69109672987e951cd49c2de646e09c4c4c9ae3e35219ec0aa57a031b559ad27ec0c454923ef1aeda4bb2c4b027245f549d6324a044919d20234aec007f9640d0ed63521eeb2fb014f63f8300ef81239c32b23a6ecb4b76147aa4be70154e564e712de3208a6a6208d7f04e99a2d84a0329eec8683368523a0a9a5d45f2910150a63c41959230f97d5599c1c490d88ffb54dffd30db61d1ccfd38fdbdc24a2379aa79376a392b3ba36a4e0c4d96843bcb77439ae2ad45d3775170fd2220f4b5a91adac4fbd04f232e06d74c89eb65adbe75a5da79cdcd8cd2265cccb7e381950cf40f7e34b730a2e0560fc65d6e85b3ec57c17174611909ad485960276387ea8298e218fca3cd72714cb524096fd6192fc286865fa24778a98f0480c68b03142e468373a75448f37e2ca2439049,
  0x6627345bccb599a77ec7fd0e62f0622e998f978e5c0c41f839c100ca2126ec57f41da16b6710534389206641f057056702ec375247b08b9b7577d2f55b654490bacee8941c88c15cf3e4cf3b07c46c460e24753b69d5d978aea5219663ddd23b34910909189715e9a8ecfc83f625ae40f7aa121843557d9a7a2ba3104d78a946c9ffe592e3a909674a429921ba3e63d990518de2e882313612ce0cac58dd3ab7f727d0287f1d6c02d1a6d24346a9b0e88d27873cb58c88cc04e0603a958a316d0b6326832c54d9d918bc18b0816ca8c32873079096ede0b3bb5915feec20e40229a0cbcf1d9808b1c00633a2dae0bb345085aab1a401970dd0f0de81dbb60092a485ab01718c3510cacbae7b46e20d60381f19380eba69b6ca3cd108221f15eab81a2a4c8d4a398254dad85065a49e5cb2f7688a35c9049025ca14ae16b89488c3f79d84fce83f1a7ccf947f914126d94e622c6076fe062986c3de40b23bd8a6191ecb162cd2385460902147a861fa084059b5ae388fa6eafbacaeaf57e38756fe493302d2e5cbb749d186a90d73eb6b5087110cc13ec96152388d21e1503c40dd58002b27f00139129f782069884348686a747b2240acb1cb8060902bd1680544ee9b253ad57c36149fea7d2a6f52c497f07dea088fab3902b81f47d8c7c71a1149d3d444c22b35edd9c602b0657431c12de15ffd0cf8ba6af8dd14d2b543ba720231200618c03f276169ccd3253a05d1542fb28369893f3a9bee9436075b8507292c7550ddf7250a9621004072d7ba0753ca49af29fa5ace632ca6c18cf4522e9e34e7bad06941a69da3ccd98d65c585bd638a94b85a2cf08d844953fc1d7a,
  0x9c2700d394a06c375c23561f590de78881c9ce2f51b08ec41daa3243912210d33ac99e5a00891ad39642e06a5a92fc3362daf0de989a08a4766c36e8778615dfaf7fb70f2922479fff1a5ba61520ad62e810022384c17c7b3625dfab42a8a154d666b889e43154b2268f8f145ec11ac014e31b5c0330c8e4b7398fba395c5ca9c6c0589ce445c7334c649741a9f9415f594bdce2028456c90b806c64ca892b34f893073c1c57e056b4b2a5a1ca40d8e902848c001700f8c6dbcda32d6a52a7c62a250802e79d7348ce32044b2ba80c208360c82bfd999610c3290519d0efe9620a758ee7659c4d5f48dd3eb14c0272ac4f3fd8ad99473c0f78c441aa7f4c123418fe2e7eba659a6c33b9af4f49d40886940ace72b0904511cba628229a72c372047dec9633797b23a548d9640f132de76a7c93bdf9144d56a2aa07c21e4ba68c9975dd1cfab0e851af363c83e9315114cc20c5ac23b57deda56f061d06a8af4910953d66454d539c42b0bfc837d8ecb4aac0343f70c1921ff134c37120aecbccf94188314565a0d073c5e78a5543d714e13094e21038ab757a2fe4d4cd99bab12dca877aa853ea2990cae812274c0ca71414b2ec1c3083696f19797305e029ece05e0f91eddb33b503ccf6250805d0b160903bdc541965529d5ce35ae7683161d043003430b14b422cd54a2be4e97cd2e91580175d34a6200342800c52043c18a583f54f73607c49121b46af6a88b59b5bc2642966164db490603d05ded6ca2265f4a1c484da6403e3327d2628a63812f0fcb4c73ae90f7400ea344bb45d505af7d141c969bcc32b60b5dd490477f88871c914d38bd767fd73150baa124ae06d,
  0x7fcf47b850d7d907b2e15d1ae2f88f9923f8d0139e252df4cf23309b5aa5d3105bcfc52c2f5f3fe655810528941210b22db93939462bb341858ea6e48fc8cfe295a9e77a74fa99ccd9fb75720f05d0f97974412b91fa12ec8663989f8b17fa5fe0707cb90871cb6fb652e53cf02b46dcc7335e82d1f676c18f38b4c750ee595512cb63e97c0a468ee4ccfafd3de2d31f669b41ce85f2fe9d2358d0b1804161c0788ac1d2e36449c3d05d7c7e6911464e568b064f01ce64afe95792837c2b587a26c79689374337e43db49336586f2283c54908861ac4a85c01cff273a734350a0334de187778a640426c731cd3631ab6a6d644551532a06ec4c34fa124a52a826a7986105e57f322016e48118b26dca439346e58b49e48f91c86057509974a672d84097e19283196f8a15f0e67f963be3fffa170815db4c77b036a44706a816e001ea90db8ea6ba5e81a54432611208d0a87c60ce01b054909f53631bbc578c483974c5792bfc02a972af6048c9e54368f99fae9d93572e82e81c82b0388610d96cb7b27d9c909bc8379e0e771dc29010071531400f9c02c8b18dc4198255070abae6da0cb5a459f684d91e7e9eefbf68f09dbb576646ab63919f4c20ad07821272114ccb4c349992eeee05e7e2d5798cec4070a9544c1da9d619a6cb2a5afe43a73826c10c52e8dbba168d89141460e2652d817fa834ef2be3f3ecd45a760d9a371234b66ec9368185fdb0a35132d60ce11e510b0680d8385d07d4f700acb4cfcace4a3fd08aa4fc6e096da53ce0e3204f0fa653521365a602b42f8ee1dc6a4849544121870b2805a5641b73105a9f2c44032869c87e6f71c077227eac087cf,
  0xacb9ed850a204fc631c007e8d25d9a09f8ebc506668fa781ae67302983ddc2108d473de3109c0ba9ec9e9c02a4bb4b48e164de7fdea25355941d946aefc2be5726f8ba6c867d200a976cda40780ec16569c34d1ccab2a3da319cd8ebdc1bb397096fc59620e4cf4ec878034ae7432db9b9482b6189991aa564343677ae276589c8b18b2c4ca146d47ad8ea681ddc6202fb34976807937db0299294acb9a9db3c18b10e0e7a3e547c7074225b5a710191f4e40f0140b8aa85a4055fea1e997ee9a08e9897822e623a78fb439a18802297e90fb4b5a04df04b25023409c6e345d74789ede60d006874ac9b48d37a695586df30dfb93130288a8ef580684d6f9f1a33485ac1ca91876a9e1347f82b19c068f6cd118255131a3b987bc0797796cb926a08db3a0539e5127e80e855cd481ea45a880ee9390329c81f777106b1bda03841bfad11ab00a73e775882da322d2a9a57423749cef079210a36a8f51298aa9abe9c91525999847420a590b1090eac1104ae03ac1b2e3beb5a80be320f380fcb785726c534b0f0735757590ae423e21ae18b75b6722dbe6ca8d3049815daec3983307323129828bb3b4867f7b49f1277cb5fd528c53cd1aee42e5f3257a23048191f7ea33838bbe187bae6e21886f5a302e76c52ee15db795bba2b18a706c7dc705810f345b5e8156664159491e66283720b8e1200ae7ca0183e3c4ac505f872ea9cc210992962f214098528b01455aa731a259172c8c07c166080193750e7a344ce059d157b6b50d00c1308b71d88e82230fe52a817c0ecf690785467cef4ed78a84b01c5eb3f9d51443af98692d10edf6d3ca88923e52f6f3d5817c79ae9c6,
  0x52cceb0d38a306ce4bea3db1052b420b51b12b6ed093ff895f0b92df12d217281cd15c7b18e8042b4dc0d9046685d3d71e005694936808cc1e3fbbb39e6505d5d49b84ec353aac67c28a9060332da1e2382707102504f5ee06872123539142414aa804015f9d90bc612f746dcd90bd9be3c5085c8d17f60143abad717338b8c3809cc3789141f9061441d39ec31fd39f814ae353010496af09cf44c60071d1c615a0c650168bd1d49a23e24d482a260e1018126f04999e9e3245028cb4a871d2446a087409912a011c825eb74bf7b5513f4d1632d75995d00e9f3653086b7546813c79faad62a0745992c4198918d55511ee9a209b6bbe6caf362540b943460fe597323147d50199bc8d34b1e037762aa43bf9b8fbd73f4fe909d38cad1acf63daa6c93e34ba821656ed239e914d3f6b8e6434e0198400893228d7926160a3c3d1d0367421e1758cbb48ab1804e41c660e05b9350af61d9f68e62d06c08c26944882a6f6a340a8f12e9e90e5833658eab48742114a818ae022f134998dfca940b954e9d01112c7ed2520dd3b19d3a42fcf876d16336f8532276db156c38c0142b294366fc5c8915cfc318b3904ae2d691c1eba19925113e87d7807813688b56614e7d528ab4c45d199534daf185e6d14bcd92888cd589fcccc83b860f38d364150c493c96a330a67919bc75c391a370ba86e8a268fb45541965eb076d29e619c57252fb648d5f387a9b456e37f46fde10fd5256b2eff148695dadcc712f783c27602839b73b00e2ff644dc2644d500e579f56072375dd2b55b97a37dc7fed9ef36c111b130c016636658a2d347363f656f5423ae055205eb1166bea935ab5da8,
  0xa6248e2959493d197cc89940748aead54097d45b6487451ca00c2bc1045dbb33150bc59208604e9061adc86b01c5f6a1d90c2bb222a8c9ec99a84975cd5ca7fd34d04a79cf5591a363894d876dad48317199672092e4bd4624bad894295c9f7d4494096197e882fc3438a73f6fd01d84aff786ea67c65d170557ee498f868f2347102b11ff163063e40d7891933b3752eb5b5cdf2d2cddd3a32f4d57229392266aa5ed0314be061fe57ce16e3787b6b261abb5a630445629184ad15bef0e079f698139846d50857b2bbee38c0b5892ec196a4a6a12c05749ac3de7ca8c44d2a44e5aad70589d35d4458415bc4914299890ee038d5815b8783ec518e9ac350cf8c09ac22299233de18d0596a0b34c64f86e2f4553c4b56080e93a405802ae0504ac4aa80d091904660a40a0d0a2344d4d24f5eb0b827e859458043eda64964a2dc855e3229ac5cfbd488101dea7869629aa882f4cd3efb22defda651cb9c9c54337eaa5c340d358621d0fd931efb507c0508fd4eeff00a624e71a8bc561bb34e11c0d5118bfb77eb0cd7bac25e2e1aa7149d3e038cd6a4e0134a572ab82abec3a09ef7da26b08f4421ab0fa14c9c499269664387c1e52ec747bd66da49c16742904a06f2a34fb8b2b43d9cb5cd8df78ab8f3ae3c6bad7230a954068131d6e43f0d806c280406acf195b684c82b0853b95eefd8a0cad83e12aa48b235c1828e175130e7bc3d3fea96e86b60937455b47e2d19556fe86efd5cbd213c74523e4a8c6a7c02715223359510bcd51180be2b560b99ee8147720c1a83bae8bf5a86dc9ba4da6b2306c112d005c9519efce5882a3da9660f5387c94eb685dcbdfef1cf54b,
  0x1b0f4c0971c693d18d6676e6046ed33eebd7c23c53659ed57396118094ea5ef54d2c8aac46090c7ec078e63381ae2d889c60bf38a2a8922ee42513cd2c9a75d5bbf7b4c8e944bda24d893a8e4c55a332c03965affdd4f0390eef98bf3aa91331ddc9083287e73bc13b1a733f44d854144c478a4424b0c5c66191f8b959e6a2d8d7d1a0e98023e989e1d5810e4da1ca26835465c2e11af2ce6574c4d499dd7ac44316d76a00e56743d955411370517f1e6713d46ce3a9b325fb5830ecba8828aeedd9e4430d4cd1b7cbe8092c50666b16a54f730d67e6832f18c1e841787c39ebef286ce27c24ca70051d69b8ee2a8fd8634567e3acf4b71794ee6a32a7171e56db0058761f5c9aa902957880cc9bc831f4b60856bca46070d52d34f9ff4ef53523793e29d9279329727a248c072436d902f7cb71bd9ed2ca0a2995286bf89a9d10153604fded74a56dd10ae455ff4ebf05c8e668897793b36f7fb1d1c9d4962781d7119566cc686cd75a2e621eacc788d0ef35374e0c86d9380c80405333a5690555fec11e797d23443be9080285039a58085ab8aaac3a22b1f6a213b099d38cd1e18f7323ec557c229a510b36b91c8912a842cf639b95e6861e51b9336692eb1550bac20073daf2436d60bfa043dcc341d1d27b46e1e9ab74782c0dddc278455511c3b45650669524637533b76382b0b3282497ac887106ca3b02de4f0c4556c4040050ad81770840d3d527594337e0adf91c8038b6d03d2e87401099f54ee323e9a2481d0ae2946d61b139519e4d5f51862e74c70f6f9abf141d4e29a972669a99ece4f2e47a1266cf5586ce282c03600c19f1b1777af49c7b5c9cea4978e1,
  0x94f47554b9fdda8139477658201dd71838fdd44d4d22a9aa5dcd4b81a4bf54e0979042e972384d9ce73be8d5cd4a5ce9f208ed5b62b62a9a8016c873fcf400163c8660949e9153630f11c1f6a531359a4e58b4c7f132f80273f8d8957204eb4c4f050631e5d1913343bd5e1f59e8ebcd4f9a8846e1b6f88dd93dc4f7375832261366bd5e07b102d593601e1da7e77410951472d684e4a14a55b5d1081cbca81f93e71b684389ce5409e34451e18e5d9a2b2038dbd4a45c4627aad419e8f97a62d37ae0fbc0009b6499ae502897485840cb655d6a56b2566d173765c34cfed08ffbeace04450a2f078ec00fc518f57f86f33426295a8d2357ce84e0ea59d1ca0ba8ee452256666f332ad30183751cec7b2cc2eaf8989cc176a458e48f148a0eee09d83e023a82940aff4d90a74f817d2e68ec2ff382165ed43488c7fe31a1a9488c92a03a6de6e1e00a2a37f18ac12e20675083c828bc9fc9e0e91a369f90f741bd9c86245bfe39ebb355472210de72772ba135902f15a0e3b00c00eb7cb04a57e959e998f690d0871c2d23d288fd852013ecd86141bfb15001b6e15f5d87e069cde402ac309ee81dec0c4254388a6551e1488a07f505d86d7e4207dc0f0ea07c5eece3653794d1a80bbc53108664f0c53ce3f6f47ae0d286124cec7e8bb571e0add52cf010531c39b72a999509087425a0acc4ec5e219f0b0ba86b0ad277638384a6cec34ac04aa706b6e7c478aa774ab8b4fb944d3c7606d65b33ceabd0b1b4707f0dd072bec327e809b204439d9b98851b5c103fd44284753177d2ccb7b593738c5864ac0ecffe6c29b0d21a6ad8a92e6c469903a53a576af4c1011c853bd4,
  0x44d891d5e54cb99c9765467c9ea017ffd53e4d3001063e25b798257ee1852efef393a4e974e51e5f716ad865459cdb4b28a87a01d519b2d12c7f25f5b23930dd8dc0bac3f639cda53ebc22772f3c06f2c5faf1079bb3e92c622489b3159ac68c794a49dc2695c957579eff4de44568dc24d9835ff5c76c4319a5f8caf65317ac571bbc00f44cb955dd8da698c7ab72a590826d183de9f2bc9986041eb5483544fb0540ff410be6c31c35934c3d106f7e0d1a4213424a990392d27fdd32038226e00b76336c99594812282cd16aeb9912581553e59405d10c02f24b182c30604906fb0d9859fc703b5e3d73ceb4e5b57a4f5793d46c2cbb2201276b38d2ceb610f4fc345be7d9175437372d1c500118c36c299fe20d80392f853261a3007fb14e67f04f3b2fadf4e0027bbd0126fab6e4829892844da04026e6600edc788389922178342b086340714ea7d889e73da1278b129a6a31191d2fefd4ca1b0c8a6cd646fc78594cdbec2141223aeaa0699b1801be422dfeaa675617c22d743a9ccc32b93bcd2408751c8229f6262a1af20837ba409d49bbe1c84943786533dc986443507405511519502e343a15a3efe6cb96d6b34d0196916e52dda85039b5807807b4259659d7780762471f91477847938cda517cf84403da60d848fc52b7b4e08d63a8ce6cf87b4a9d09e93d537427a1ca487d8a9723144488a9271c121d6d51be2d3cf9717206253b38303a185b3cd2c9a2e9705d108b84a22cf699b4a1d2e948d593268314e1cc9ce57100fdd05c8f24d4dfde02736c262c8cc0aa89c83509322cad4924da96a016d45d0c74fb9445641c01956f035904285c89541b7c02be25,
  0x3ba88f808a45ef04dc8098aafdd353b3ed781916801466361d60bf7788b934c6e305e3736b156b5687b34c28495112168e181c121dc850f6b492010c8778ac37c03a92b4ff5653eabfcd7ecf3e3ce9df9e99b1931c4a79f241941be5b93ae0023c8934725d4045a74ac2273d286711d91903637ac979a9f7ebac97b9cc82bfc4cd8710cff14ebb0065d95546c1b4e0c1fc7a0e60f40814cd79114271065f69c0969a437451a493640ae031461102b65cb5c62341d928b87c3e82704bc62232fb225d381c373c134229d7544c29d8d91a9baa5806e865b069d23db37ae7336d9a880d4c77006b0f37dea1c2aa70e383a2b4564374a53bad3c0c8160b8ffaf85c717c29526c11c63db422d1ef802361615f439d3d44e92520b8d3ce989b3576c74cde8e40231e548619a10544c3c508c21a7023561f1a78a815c114e3b459d0b0dcae4e6862f8fc4fe93b8042a99422ec31fac67ab53e133f2a09e6dd4f40966575e700903d817bd848b0dc0c3280e6b24d5c7b0d654ea754280bb6cfeb248c2e02d5c721317302455144f8f3ef347f8069926b0d5162ba768e66fd343bd5b484805a751921112ee9141b20ef2960134c0a5c91b52f5a457667c81f15782df10842225374101a45ed522f9515a51316dcb9ea2505365d281459051ec7b8f4449302f2915e5e4b1b7328b932539154f3f51ea973a3f259619339c40aff3ea27f3ec1f64021523956ebd8053455bead8608bf9b98c705f43245a145bbe524ba3112a2e925a6322b4c39254503e684f54a1e001bf9887c3c2fb30cd3820e6a6c13ce4bf9c03d26f3636325729c884d25e39b0d75d7c9b5354c346914ca3915ec30196,
  0x2d38ca3504f576bb84e844f8561b51eedbf0cf166f52983413e4021241fd501d1c15d57007b52b1d3211582cd00ae6030de0774159c75483829959753e444f89c5893927f8be0ae25838fd7d0610036e8e3608a664d2fff49e8d056daaf4f23651eaa402408982871731e86c5da7b8b5430396d98b76d605422896f24b2f561328fdb374a491889559e2342550015079caf7d116ca9ca432a9e247634d3ff5c1e006b85891dea2b8ebfd807b4d61a9a0a77abd1fea6918587e040db4e8bf71806c2a25b2f9be0aa1350b544c00dd98bc4a1844ea51f50c7eb3fe730deb08b6ec98956bfa8dc451efec9486b907e5bd72ff7daa328c99010b6983a2de85e5af0283c7ff150a4af8446ecf2aad11231275b71234a0b306bd1f83aa927fa46a7740d4b502de02c400e15ae3ee98eeeab0381cb0b63ca46f8d9c71f54a30b4158de98d0f1d870b887a8a2f61d4c5184294c345445cfa8dabad5d8b53a096059018d8aa25189b40b2b549803a0b23f9f5c59648d9898bbb5b7c481b915d068c262abb79a422cdab3906020cb644623d13aa88b2c634c4a0dcd7b141504b3d2ad7c7c23c6b867223bbe0beb401cd249098b5e7daaadc24e2ae83905ce145ae149989df9e72479e2e1a105f7ca34074960745a0815168c55dc021fe3b17c47e3f8980c8d2e351962906a560c42b664934ca297667c841c8ec014342a14264f09c9f0548b1604a2d07c186862b1325b62f20c2aa02d31a297f0fca5a22340a9aab3344fd1f4e4320c506384aeb4b2a91ac6580f7d0abcc8c9822329546686f66e5771622d3bc72c9da4b15d34da038860f3b19ce878559f0a7527240883d93e5ce63ec10,
  0x912f934dd02c7d1cb5134ab2eca0aaf72b798a233a27a5554d1e0e62b642ce3507e0308cc8a715b0efb524e8a9336949863f33b3a3d6080ee830a34870e55d06c0d2db1cf61e7b121e7048ab7e4060561dcdb2c6504987c663129e36d338870355c80432abd7c2cd896d76a6f397a2981a111544912fdcd63b2ab1738f9f0e1b54191b50fd180bb319c02e6b8c30821878f25a028b41c98d05213275092a0bb50795649918efda68fadfc884c411ea163298d47fe95cb4b1be8844e07af3822724161a494d359b137d128fe0d2341c236a29a1703339ba534b5f23df66203e22fb7ac027ad868bb11c6cd911b82039d31722d713281e26508cf1cc44bcc61f718a5a4a7fb7c093453f2579282e7dcc80d58752076e44dcea50133d6b1ca90745e29dac020a94e1f838576a0c4e299bdcb04a958b4da1039edab3bc38bee4147948919717b643e45a982b3a38cac1e8ce026264d201ff7680e3022e839e4a43e6d3f2cc3440efc5337650868190353944d4e374ed9a95d4870f32f035906f8e1524b0e8d8d716811206bba55aeb595a707c48630552f154ec74afe518a9d71a656cf196ff0c62c4644e331c58beea52438cd0da92a6864201ec11a861ca9ec080eb126ec239fc8b097f4d201cf824f8ab1f4a09e115afa08a3c312d036007c03d0ad7126d516f6048169c820d9325b0e466306cd1d024cec3e3c4ee06a004657d414bc38e0d80852e109f4283d06bbdd33a930a6f8e3916699139ea1bc784d1dcec0296a9a9e5d8a8ce64c8346faec2d3e8a90a7b9a4ad6c09a059a6064f1cc169794a963650a3eab5f1b1c944a1aa973cdada4982b143940e0c22f62cb4c4be0,
  0x396060e3e6434d386d39afdc63331b79abcf2e5817a9bafca4c899f564bdac0cee03e10876c41a03c2ec94dd164a13638e10ec29a3875a7b180de415d35cfcd6478e4655ecda84230cb9dc186ad4256504da5b3c1ab9f9d608dfacbd59cfca4e59e3c7ceac31d09072e36b4cf387786c64687bcde257d839680e9a7b356b306b0c33122f6c0b554f19509f79a7e368e33c9f589e83c38e442692d5d1567257d4c669ea2f05241f43389095442f92b5540b5e4dbd68120a88e7d65c9d8b750ae935bd15cd271ac5da4e061ce14bbe92da106a79a0e8c128fd17e9b401a818d2a5c0d0faee19dbc6b7a87eb3965c9265646517e9fb188a6e90a435b0a09a3d47f0f202ca058b8d75fc6be3a428e0d6c4e79b98c4e25d5ee26ba13754f9c08764d5a31df6c7c5af469a330673e61ed43e593b75b64b38e7bf902704b4fa8abe9293451fc5693acf136e08655367aafeb15e2592b5f2d2d38fc329bff5376241695657fd5783aac310ec865bf4e3a250fd24315f0b0e5637f8ce8808ff181e94962f11e7d450a48afe14a855a04322e50449022bd3f1fe50c80492a2b85a99d49f008fc7ae05a6e40df480d02610bfa25f6a43fa3bd60f34260b172a1aa79fdd56ff001e759bfd1baaef97e70d50e49c2f5082d0ed54dde12c0f6a7da27b8d0cf18087704fc431c09e9f004c78b4bf9889302dfcc90df3949e1a43863061a1acecd953030c25354e4c651af726b7cadecbdb2521722c5f6b52b0fc1e92c97feb06570eaf693750b1749c0fa863f1739b289b64a3c701f5248931db5110227390cd550db824911ccecdcd41fcd1d8db77ed8d3c2886088272a8cbf6632b19cf451cc2,
  0x8553e21c14a5ddceff46a5c40a8120f6533f549f9c2c2fb0cd38c70b31c1aa1e5f64138989ce4221f2cd5c7b720d47232a4522618e57228fe277762bb8a203b009ce53025e88a896d5211e9ab09aae89b8affc255e84c939358f91f57a18939e3bd033a99857042a4114f8032916ffad8bbe230f21937ca40a1e6e81335551ec1b31f4a1689a8513abbaa490417092bf7352a19f17b8c11a1849a5c66c7ce1aba480920d2d7e97b5aae43c04514efa00c7064249a42014e5760a127a7d84acc66f50e22e999819f2d20a35315979bbc2f5740f6cd9681b108b7625de8235aa92eddaca59a9d0a26911b438845526b72483e7cd640842c24fbd496b9c546c8c3cd435de2b209c67a4e2934aaa8fd17e7bf4d7c544a074f6a52142e4d2d69e31745a75058d926219ddbb1f1d20c71c1f1c13ad83659e7755c0a8d36b60c57a1acb9b17af7728d572a69b939cf8e561a615cd137872f781445b8ca8dd4465ca1a7561844ca6d3bcc2c990a8d87332ee2426bb3dc74042d72c244ebb8f5a7ed64e2fb070398f5a868f371b619f9198f5bb60c0ab4871cf03347a139e7ca48106e338e09a6c5eaa1e52940a514dd8001e53efd798da80e79d6088bff259253307f6bb0ef1afe7adacf693afa730b580128fb112207536ddd59cc56d718d0a01e7d0bd7711adc505b5a4037e4f012b50e4adfb0e87ad7c8a3173f28810e698699a942b0b768ae1cdb606138690d5e62d0f211b3b611ee65b719548e16964293fb054582a4f6c7d01423290a0cd1e51d090aa5b886fbb084da4ea0a75f75894501fa4d21db1cd2461324d6d53b6285693504a20e928547551f9304817022967252849e7,
  0x12117317e033c586feba128efaf1a2a57cfdb9285fb0c6b8408859477b300ad5170bf762f618914baa536c0895aa0d7a4b810f79dd96bd97c138c06818ee2416a69e56ae2c5aead3ea54b33b7f0e01633235c990f6f49cac9c76eab78553cc4e2e86b510f6a3554aa68f7c9b8367a440a0976fe944cd155e1735337593650638586df85e3b3eede307cc99bb1b833a906c33d0990c51d7e63bede11aae63c6370e163042e4b984f8ba4f511b3c05e27eb24c44f3789814615ee9978a99fe7f14f0366cfea996502a1f0a3a170c315236752465d330d41e11ca4496c30a0b1eda03485cc715272d5b2142e185cd438444368991b171ebd50fa671798da7f65518208b1639ccaa3901733896dde121a0ddbc8ddd2604fc02a59621f95108430e670fd66f311a99d45a08807a957573082654464d39347780cf4cf3517f4194171891d865997de0e0b4688b4cf2514504e3afabc7000f235be66b76a42b9a9ac3e2d92c1d0c66d2847fb3070009487d0cb01dc0891768252219c4ca4e432fdd098ea060313ac95530070f89067eb8ea0ea1992e13d61aab2026277fe8ac5e97b3cb9a302030ad94a5e0be1e91c82d6c19595470d3f18a71ed6ffc2c778192062277a6f1726c704aab57861ee61caaaaebb68b3a8dd164691ab8849a4ca115a68f848f9a9ca8324a181ceb8d8bf949bd1155b257c56628024a427cf456e225048d5b6f8535f333020ef38425b79340a1a943636b040052d5a47d5c7a9e1421a44ad13b541f3b254465ab7c101a54760c8a6c2283b32289076d0c0d1a1dcbcfd9fa8d5e0f3aa76ff25a879d64f31e9b3835075c5e612aa9c952cf28119862a0e0a780,
  0xae69e6e33e11a329f206e6542a1cc0f5601ed23ab695a73e275a2067b891487d729208dd4299351192f3d251d1877e73a6aeaec8536d81a9e64f3027036683b4aaa767e6facc125e9fc8ca89a4634e9641d15f02e87852b4b908ccbe290e4873493141f17238bc0cb3b1ec0907a6e390025f4df954e7c9bb12d150a928189c1cea5be52fad56b84a991955503c9292a56e05ce9e705a6f37a0b95347add0832bde61b95466a84436a3bc83175127146e63461ca303797aa215c517ad55f9157b8455ed144a3a136747c661569695ed379204438dc5c1f9fc3343d8633a1fec452a58d400050055b5a404ed5315737ea90cad01db2b332f848b629c96464f886f85a1aa30b7e33d458df24b81f2a9b51ac33ee6b3f9fca45497e7c44f31827f84c6c0d6801215157c74a266d0c79c4d2d1e51ac7440f5fa4566da34212e8dd7b1f47cda1c4e834b81303186d2a97f9ce0f7d2325c6dc796d92d0ec83358c97a72feab1d5b8b754095131018a16591c99bd3dff2f5b4d741c047cc092f412440d6a287f708d7570dc0e619673ff92080169545b85a1470ad8955877e9fd3cc3434aa0e96d2079b98d8e08a8f3aa620a592ac0829978ab2ae6f0b617f51d8d768b028a81a5403db9c450860b647548a911493e5f52c357b4403bd4db9ac5d2a3c8d59343090a917dae5e5a8529b8fc5700925bb20a2d49f9d81a020a11c2b0cad0ddf1e56e1def442b9b3b35afcac8ef80a28e1cc418a07c65f3c63be3c60666416d1995a960847b7508bb3cb55c160c525d4084606805cfc128bed4418b368ea46bb1723b3fb8265f0ac2a89982d93cce6b30083c93eac224718e93e5ec79a4bb2,
  0xeb6b33099d8d64dc6f718f64c4c233844520e1f4aa3f2d9e0a716203a0acd4c1b1bca99a74f3fa86b0b30d114ac57659dc746cba85ef345b879d5adf21846ea871137990ca43fc4ea3cdcfa7900a26d4840ebb37c5a34ea483861b281230d1d84aea844342eb46f47bfe93dfec5e803fc02460fcde01e180e2343132332235b8719940e95a72a0038fc1d59503f10f742755be2f30142237f936c8d7c0c7fc3a886c23f1ce8475528105782fe14d9f932a4117fdab026dafdd7915cd86733b7e250e86a314c427344c61b5e093279f9489657c7bb190757a0503a274cd1e393b380245c1e8dc82c40c2f533921876653b342996ca0d4291915548d5c6a444f7e87cf04a1624f16271a1647a286052b94c0867706b5436d36a0fca657d29d23421c419ce47a022fd5eb8ca0ad59ccb5e4719e514b12b58b9c7228f7f53d9e8bbb9cab403cb645d0c0a262fc696aa6148bad20870214228e2e1adea9118c5baf7ff627fbba937898709b1d6a4e0b8abf7586a869ff46a7b8f5b9b9a7dae07f0a3c8288bc79825714f65b881a844355d44202220c8c0df903865629c7b9643be92ea678ada5516c0ed41c0ff567a0a28ec50ed42c7dfa5370d326239903864e01e94278cdfebe0946459b472466533109db73927bb40b217a77589aa434026d839ae4c83d12465ac7603de8573f96139d8402a0c49a84a88289f7857621570d4c0a99e5b043b52a5d630feb84c7a6e0d486b02305e46feb0ed10360aa565a1371512064419fada7a27266af814b573c175e097f81ed60912b82a1094e38e525998b900661147f0041a01e0e467fd81bc67c7fc4e2024f6f55036a2e90332ed704f,
  0x41ab6107563f4b087ed49282adcaa8f6b28ce819ffab9e6de7b61883834c35276c17294999fb83076c614ce6e5487d16616009a95fc244d5a41ac3a04f2eb4bcb729e2386a55ced3e29c4257917df4ce755ba09bcb62342b2c781a0ca005190754821e1404135713c2e48507c1a4eed1d135664d541ea18f27d415d29f3068bfc31d12158d7a7eef2a28d44820bbab143e319203f8da35096d0f88cba27cd085bd65816b6184549af01fcda1fe509a2c1e3c2887b8830449b49405387ed5028541186401660f92e17df60282aba929748465c02b0a8690c5316bc9e7bca7e341de5aa1a34ac914600620af1693760decdfac4f89cd8fc50f7d0f5fc02000d7c372e25e305b0f299c76c97dfa2c63bd601fa9d331b9dcb6cd4e5653eaa97a3fa45511f52cc224d28dc0a1c6ce2ce38b4586479600e41da70270c5e4ab1c5fcb69b0eae5adac035532aa6c28c5791df6cc03941131943c42886320b173d50da5a6faaaad6b591cd03bad2e10106566956680cae3c55ea96d479d2b21bc564832a27cb788983e732ece00d286d5a408b19f01b38b72a0ea98b779f82f457c841eabe6287f4cd5294e64fd52b866f8a2d8425e32badc956aff4ca098467884476a78da61c4dd8b1382302f37e134792b3d50d6a82dd0b2531d0e08b9231dfda072f6208e3bd079a7f2585d26c232074b4c61694e3d94e7184df5acfd531613d67417b637e88d6fbce1dc15b40450a0364b85c9c82dab59d2631c78055bbc4b7a04c34a3893e0bca52a9b5f0b376d955f39d8844e0cb89060ae1ba8949f14e07b50e3228c6fc99fb077f08c7abc8d42552a1368e4f5679619b83edd616023ecc0eeb1,
  0x60a84089bd151a1a7ed4bd0f06631d3252fed2555d62030d8cd7c50702f64d25d426c4d50a7bb1770b9af50cc4caeb34b3d89ff5c320f4d5d82f9164c7b9e213018973293ca913a156ab1c989fdae5d67aca55c1ce54c94844b412ed9d74b5345b837ed8ed9bc1ee05a8e611aedfc053ffae98e1464d8973d5c76db0faee207a427cbac53e3a036f1484daf94302c34b587435491580769145e6556a65cf4f4184f587915fd047a91bdd815903cd8460d186a461cb065a18786c3a451e79adae8940acdbe6582248f092987d49860aee1b589953ca64c107aada19c1a0f9281dd8055cce7f6ad2a2526acd930619830b0129a8e0785ffc5ad09538e55496c6ac618fb84560671cbbb1776e850ddde847c8a6f7062ea0e30fd39814b8db9ac1efd1e522fe5532b152274c12409d8b5dec1e893010d6b004af2813111144901d045959e14606118311c7001b59c8405651d3551bf2d0a23490cfec8a79b088e357c3b4feaedaed952876b27fd431bdd7d6b60907d2e166438ec572447f3d45d4769239858c3fe0d43664f60ad0ba0e0b2e65627499962e33b4c5f38e8cf4219f0156b286fed0c7d6278797ef10b1375683579781b7e651ef51ed8dda0da44299b14c06bddd2db8a6b9108a0fd999495e8353677b5f14d6a359339f8c4969b1727d617138083517d472e21fc009928c90f6afb6597fa39ca0491ec29efa5d9389f96b99510e91a5e2e9d1bf73a925260248c2714838914d4dc215bf17b719a5c8a8a1b50cf72b213a048da47ed52c442561c45ac499bae0cd3263dd8be5a629329012b617a0ab8d39b99a9d04a55026587248f1ea198348369f9033c49833906c8b,
  0x8e5c6c49028b339cffbb23135e9b5e00f369c9828e8313ed3db522a314243a4d09615e4bb76a7331c16ce8e1173a39d2427103290c1b41d420387766f6288cf50a9e085930b9419a15c514336dbe42f60eb7309c4454dc346d5ce550ccf6e88f2dd6601e3d54954a76abd63524037fd3b1a965e34cb59c437a27f6eac59514d4e6032539a54a3f8eb3ac0d3726666454eede3fcf2ef570c9055905e82c099c081454c7935097849b884a6d743b50d6a6292b10724689262dd40e707d20c5269acdd1b476b9b63ad3a8f25eef9c331ab09d2abbecfd4d8b3e562893e1caa053c5eee896021067c9cfe177d63d4b54eec686c692ec005ba2150b72925daabd9d3ef9002e1412cb21e17afa8b5c8be6cc556108f4a729f48e73ce6a130c382722ee9884d8e3511ec0129a6c0b040b04f60f28366642caa016007277736683799974ad80cc7cb2c3c2f8ed004e04f6846251414f2f7c5c1c4a502fae24efe606e3f25778bb0a29945c76848cfecf2771a9df22cac13ee150ece45d3323613f5782a5748ca55087c08bf4c034de71d94e498377366ee59c2f5256903c1c6c0b4c1454e1b92832625b805d11c129770e2e5f498c050821f6a9e189aae9d3c4d008e3cc44d0e29d02e0d40424cfe08cf445580f7e401678f634dc0cf9261b0b440c2afdd1450a0ad46bae79c615ead3e26926bea365418319169ef36d5b41b88dcca486c65bd3826ead3bdfa65396887544081d9b648bc1ab9f0ad45876cd1878b2a29a27151af4d07a07a7b5546179ae2a9ed8d0bdbc7c5fd6652a4f0695d032dbe4f35f554a759f96939b805d8a3bb952ece98b3cd2f281c0f3c6ac80b71680daf639,
  0x95ed0dfc099ff413cb1115f8011deaa30b691c2652c22774c5e218bac25b9c8503dede69d83320a352d08508e8884ad56cb55a50833da9dc4aacc15516a029294b2191f06cbb0ac00234cb210628ecaeb190d9346ef939921d444f99831147a45de749b2806dbe26b6b6e53671e0e46be5875c8a8b2df1944bb9ddb1bf601a2a06e8f3d48706d3ebe05e35562a5a10cc5080c3a5b9014c0e2df88cebd856f687b8e6b28abca166d6ed5e306851ec5a852f3488231432e13f6c599d502d97619c4e42b573619548fa90fb2d38993a745d80aa636775983908ccf4b7e99a67108e3cb2ef914cc52bbf19aaf82997f3b3c27ad729978bf37a330c87032a57b33df166f5bcd6d9dc9a0a79e12dc4b09f1e0a5e2cd1d3997a43cd1d96897e93a3b9acfcddcf61b0e6468624da5a5d8cfaf16067e046c33dd70c280e373748d14893017384bb3a42c96094155dc79e59e543262241c67d331c690823f340838f501da9bfdca7beec1d3947339d305036355f398b4161ce989227caeb12788d39ff66ad1561ad2d6a9025d4a537217220298a3d4fea5c266cf10219a9eebc70c65f0682c8ca89c00ded8da1be37300abb9d2c78c897524ada20b5c51f84988c894bea0f41200f6cd2d8e02f5abd037e3e12790110c406028b258aecc2a54f1682964fe927b62bc1b65dd06b994e5f20eef52846517efa0ca2354274b45308ae85d359bb5d5e8e47a7e086d8029641556228a88f439d8573688a94ad9decbfb91930e20cef144c87083093224b832b7ca69a0c201468384f5756bac89e2ea2e46c5a15142292e5b3cd06178b6a3f24d7988152c39c2d9df41538f5ec8ca05be70ecd40e2,
  0x940d470fb108cfbb1aa21bacc139800b72a6b3ab7ca3240d43f7c2ad98b06a697547dcf978658e574cf6828e3b45f5f23dc49726e828f90eca44d063ed5aa331297cfa0bf52ab0cd1229f834b1478b45fccf794c9aa5367e78b6528a0bd1f26585f09d7002ae40d560aef68d549666894a743f5532ede6218c105bf75d66d61c0057f8fcee8ba06a03f96432466df25cce1005a0e52404d02029cfc0b241bcd3d6317e60c9dfc135f3c3ab1c5083904224bb8ee2a083e05047a8d5f14d310b05c64f34796c05e208acd2dac9962af15bba23a110e7a9e629865d3a7622f89bdb47a2eee83b7ca74eaac75fc09d13ce1553eb448f5227647308ee28f8b0d855dae9d70c6f700983713f2a0be773763ab601852f63f3334997ce1a1b049a3df274c7817207c0d83137d6d647d2b955677ca00ac6528271bead0d9a993516a4d3b2e3094d9cb58d53b4a05e87b33357c0b352170ca98ff388c062e63d47d7b8447a09a701e34d779484847b198fcc85dea3272069f5e5208fc6503b1a992608d46b040c3bb64f089d2cffdb03646c98302e7f039ee9c0f59e08f271f20237ccc193c719361d60b39201d545c85764308563240b908cb9451193063182722a029b2c1b3b8d6820294d743a7469c745fe61021411ae40a3b86a853c394253f5f049d8ec0e548fe3771e99ba803b138f470d5774ff66c96c06897adb74a657426d03182f07f2f346627296577202501e9dc7cf5f22b231a2fdcedea2524e2b9deaf21824b5034749820c9d67e36ff4176dcff8b586b8921e4fef72ca3cb31b87b9329217ce4576ba688abd8ca379ce1eaf64a0b979c8e6d48423bf0a84ae19aea055a8,
  0x4a39ab4f153ea1b8edf5be32a312a5d2f901097437a284323b233184211ef3427c89efc3f1e948baa35c109cfb4e3b453498ba25e3b5448c7654dda14b1e09e786eba4bc18b000dd20fc0d7c17c246bae92083a339f55cec2ce48e7dac1e729cbe0fcb2076d42af5801820aa02a3b2b38fe14507c38ec889b158d3f954650d24193e290df317c4cc1aaa0070d88564266eb140d351d43f6597241574e66220c497aa986d2e8990904408dd674c2867067e76ba20f97eca2539143faaab3690b56bd3494c1a3d66c1c1f661532651d22c4d3c7e23116cc786cbbb9771024d534f250423b43f4c07bbd2c7e11b1baad3ab5783064eb3fb932f890b7f2e3898b933095fe127480d5168cb0127d00080ee17f908af43ce8928255adde4adf023decd2d726cb53df520a1c2e1f0c4e4820e8d3ee32e69da0dddc14e488aa703d1e4b7c999ff09746888716af5c24bd5ac550061d7179215051e13635590705503c5b7a366ef239dfd7ca076ad4a156b22ae298c2fb33c2c5cd800b3838a54a5c62081e46f58471d587bb92163dfaa0013ed1f088210b98c5253f7fafee837d09ec2b24542496cc7460a11d84ecb39538a5d4b459edbb11eaf012ef719a86120d7f265413df7496b23033cb119126c78dba0240b32de7c556c1276fc1f88adbb4873f12094d259e8c648076f4ae40190f1243d640b6a43d0c3061951a95305ac43d4ef0d891e001ee8feb09436f268965a04ddc3d4cc896fb930257ab295259209c348ae850fcfcb93950a0ec0ba56054738e935598c7a9484b0b138dc951bb225513ebe240de189e051e38102b4ccc822c88b0530f9a6a236d26c9d196b5af34b5e44,
  0x4c284bfac6a7e1324af37442b17ae0137c4ba5a4c44646bd1b72d2e8449d32989fa6b2019c710418a74f523affd72bb548d13592df49a10d3e3c6e6f46bd3185239c90d530ca041676dd11e52329832eb92c65a4ba40b4bae818447e1acb6a745985d7b2a4e2a7d175f83552d6a2ca123a90122ab1f15ac9488089474f92c893172dd9cb636b9f85da1d42d9b58db10edc152fa5e1a12eaa9fe9e0065212a552a5c15da807c65fe9bcc09cadaeed0c52717d2d62651d353cc9d61d1d5e1b7f3460bb76007790f2c727a951791d7379f3efb210f066de96331d09b9ef7ab72c06fa7befe959e843f7a95631304e001f9c4871dd66895c8005508148e87f1a0936078f94518217c5488030afac6d4269ee92b584f8a92a09d798f5943eb2abb36c61f69ab9c2abf86ab22435e3565cb581b0b8652ce970433739842e9a95ed843e42a5bb77430a63064e113dbd4558c4771948113afae1610b6a6115d877a4faf336c4af8d9f08ccd3a834762cbee5a790053efafd873c3b625eb94c582b8551308df20443da914ea264d664d8545ed615e2a27381fb3d2f71e67ee62a05d95032cf810104c1d301d36f2ac4b5ce20bbe605bea17d711751334db925f73bf7e2811f617ac9c50ae31042b3135ebc3589d68a83e62f4ff94f6c897fa10ecb12c6653055477cc81dc6666c4c736b31299ce6d219a51fa4b1f8c57f08674e52e47b41e3a9bceec09ec9b1852586f022871a9f87ccaad305c9647d2d2ad1cb2a98e05667eca5aa8b07ce4f6d53f4b62d1f4ecc1283704c9446844c1c1c468be1cef196cead53e788af088551d8cbe43e36b5b172a1e8153a4bb4f86c25881ada09090c,
  0x4da5d3a6fa9c9389be441e226730dd8e74c8bc6031743364ab8d0ba1733ba687d5d13ff078e02c17b0c505ca4a0ad3e5da20812294d7ba20674eef91fbbce849935897bb221f4e4575d066b3225566a5d26f7d0805326f60b83b060b7d86b55328831c7856c80192c6a17cc95f1c9054459c04b8721c513c02a43946ae7ae8cf54281d0d353bfcb1ed9e2449221523d400027d5801d227080318067ad41da78060b0e62b254edf78aa0fa29c0ae5f5b5661db2e5f217880da3da69852b702ca24f67643ac9c1f7b9bff6064c8cc08bbf4c9e9c921218dc24082cc43ca6519ed1f6b52a01ae946786b9c11dc3bf607aa4f1d1cf067490c39289ef01244bce81e10a9052ba8fc7509090b00149465dca71ab384fa6c0373d0adf4a3811fc2834eaf6b87ba2859579e2ec9041e37a5ba5c80aa20f927d7bb5c0e7f8478ac5a04092c8087eb1442eebe288e687dc654d98a1220a0cbc486749128d1cbd3fd11fad2558cb4d166b2fe06c0d48ee28691e1c21866059537e2f658330f89c8727c1d12869e5f989567712e077084dc53bd2c636c6851392affa84d6b1a53f0bcb698593d1d64cd58598c9f153c938a5aae072daddca1804af673cc7b3c0dbbe0d7063a17cc5d01620f0f0b94e8c4b5b5552b7cbce646ce13fcf853b7484be458827ae41f64f21f32751d2b2efec70d48a3c8236339c5dbb081c3da071f4ce30cf8be5790731b208dfb15ef11f54a4bb0306431f4929cb411b6e13cb64d83fc7f89245374005cbb528639499486761315a55cc19848dea7a489b137cbd7e33a9b1e9620c77116e27e042286c54eeb4620e768cd27dedf629caf3f560d0475560b3a93a11,
  0x67124e129a271e86c95881a525dfddf4e8e87e5e75c0163e6768295860c6252066158ae98cfe79ac4eaf4d3cfd59bcc1286b3fc19c2ca93ea22f5f3009b53c1d9b5ae701c6e6a2ca0379dc904e9e062ca9d45caf6096ab3807c4509d4978a0839b4295146b6d398a66f93e6e07e804a2cdb84072a97d569b63cfe8676d1138fee923455bc37857058b8936c5022615e71813d56c84f2d3fd8b79b0daacdc7faf8495ef0aaccac51ab176b626d78ab568471b9d06739e0563bd46ab4997e3250b333fa590fc9dc813f099340fce63bb7a32827e6345505d5bb330a7626efcdfda45a17138a193077b2932e0ca9fa998b27e98e4e995156199e0b35aedb5fc4e3e1196f2847295b604d4f852f2e3eb9a286a8b1a62eecb03ba266262d2a616d5c278ce009a5488b506335c824c848c8c2853b7e237458e1f0c8ee279071a7b5a8c2cf412439e6419d25c11c3ea4900736585c259a31221a47e5575320041ad8ed8f1c43d3b20a2d490572ba782e6244cb40f72130cf0c744ec5f9bff18b0fab2f14dc9791dec0acc9d41ce896629c7975adc6a0915c4ee5638497f667d61c0eb9d368067d9307fc4dab5bd53b397420a3b5ad98bf0f1b0952e777e94be21b252e286fa3aa435386b8223d62359f2a1fc371b8974c55e9ce2acd478ad546f9232c9c078a2c6b487b115e2004a0863683c87b395cd7c919a24305a2b17500bada31bdf939386a9e02f94b251f8ca8cb1ae1bc863f9e71047d51a71fd8638d6a12e0cb20540569b50344913491cb8e59d428053b470ad3fa9e6fc63d40e9d010fe462ca91fe938a1a5c2fcabe0231e064a370653403f4c8ba2ad8040b6e91b9427316,
  0x13356f1354b5a23ff753185aa76fc7d04d2f521dc248cfc919eb348b190f121eb5232894611f6c96d114b16ad13cd996b34cf2e5cd940cf1699e8268061cf29b52bb7179b07853669f208891a021e5114e8c0d815d0297f151e3647cd521d605773049461769ab2584c73e5a29d4645b12faab002496097a41ad850840e83f5153add47a6e4ad9b0545d7dd513eef5f99a5d0d247603842c74c00d9a0c318ebe5c9648c29b8b1d7a69b6713c960bd228f9d059a9359be242e1e607dce58da71300dc5588adbe62b0ba2236c05b70635aa789d68441ce423436d858d79cd11121107954d26302263209329856a7665b125c76951b7c643f90564113b909e38ace7163f6515d873e7a87bc1338d47c7de9a2bcb426ee60a0a20a91493e10127ead0f7ce6329ee7350944bea2a699a90b09454187b9edc16a9448e52ca7245a1a60a145614621b64350acf5262896a63c99be44ef88dc6a54799418c86ea099c88aa9149876df6c613d955a5c33d9e823e45624f30d9526b7caebfd1cd09b03edaeed5ab40204b0da222c521a867d744fabb106a3545a17944c00bbe08ac540b75cc467aeed05c27e075d472d81dfeae31cd5db0418ea3145565639a18fa85b065348d186d069087eef7ff62cd1b6a409a5add921accd1ce0653299f12b9db02f2112c82533b9f07c2d204ee7447a55a1c58670f06597cf920746da367e405ec1f9575f79ce7c3160d14f9d8118d469e9d18ee970dd367bd26424e823ae9fa96fac4389c38fd293e524b2eae25df98cc7e830afe4b73be2fe2a16391ccbd644fa13dd9b63c1f454be89d1fb204bbe6a77cad9ea212919e022817ee0166680a4567c,
  0x4b3f10276e91c9401f25fb602db9e034006c3446138994f954e23f7d176dd25823615e152a04ab26cf931ce284b758303824deac535c44a120099f448325e771bdf3787f3421ffa2141a6d855a17141da8a23acdc5689670424168cedae9aa27674bb01e046c96efe59ffcc81a1d7fdd295544746cf7a96a509a66a5a791572bd2f5b9dad692270a15f0a84342ad87b32f5dab0504a8836290480f198898e81c67fa6ae502cc86ba40fec3577f44bc0109c4812ec7187d4cf416de21a657b072d3d3c90a88303171c6b20fc3019423dd5363528a4480a1c08eaca0aa915ac10792332b332d63b2d16a3383942c80b29b4da81182a1306601e26f4f8143a9a5d3c4b3b444b69bfcea0fea3e592f740e36c3a5b7a40ff964795dd0f2077323a7c0f76c4758ab01d79d06423d9c2429bb166aebd0eff29ea2512365654c5639156ffb196e5001c3ebbd3b5d8c496a52287610619679c3916439c34515046d317fa4367eba6c07b859d2039b2824e4881b9ea1d1909b190eee0379f2d3968f6d2c01e1745a495b2073349eeee183752968924fcaf7d819d695dc2904324ecee00fa338979b36cdb984b3ef899d6a70dacabee7808a9e603f44248c70ac9da978c406cc05175a29e4ed6558f4e2deb1f3a34f36a385b00ebf5bdc457de2048ca63df26420443e14ed28d759119280e48e92d9ac8445d70dc7c799da3e271e848351280d7b472d91e067c901e200b04eeadfea7c0477c49f6ec2c066673e9ec6ca5b612da2e985b16d8268788a7a956256342450b14eea53934948837f559a6e85a8bbef45dea067df471ae117a52f9e959f0edee0d4cdb0718a15a8b8e589d5e94f9b,
  0x45a00676f0afe8d21105938b1c608a84812b3b70a028b09d6a2c9a8834c7eb495053958bd2ea97858a6471917002ce1032feed0042295223348818c24ef0495b9cfd616350930694cffd725f260d0bfd888543433f69be5249ac9624e54786b305672a9034d75482b17068ee77d369448fe591b455970d1ae6049871167a28038c678178791643350c1a1c249980727602d32fda83f45fcf4d8700b68130bd4b2c89754efebe84735d395a0dad432992a40a10ffda36ed175b8d8be2a5a516d4ce6102514ec5960750feb117970ffb5ed2a30720651e3c0ab8c054bc38afd4055971fe0ea2cfc6cb5499f88ed9480af946768082e24a953df2b3ef9045d51fb5c22035027f80fd556838168b9656a18dda53cefa74b349da29634a0e8001a76a348654f1818060f1c1132e5b0c7d031d7da4e523a982ea539d44cefef4e849e520b724afdee4fd40942e184f32e22b332d40e2cd02c18779d21dd237b49a25e209006d01164a322cf950ed43de2d2b9382e4e254891e4e1e4d0c992d8c1a4674c454842c4a36603738ab84daca4cb9a94ed4422a10d0874295ab327e33a8afd44457a547110159fdd7bc5d4510c726f885f4fcd7809a069005824d89bc97f6f1a23819dc8a4809ed1c23e54599486e53b4b3cafc2989cda4ebf14203ecf4a5adf8509af07963b8351950456073fda0e965e0aa7a193a056a58690eb95d9b9a0e44b0c5732c157a6c2343e655a14da7080710a3ed56f132b6d106d3aab2084520b450da67425e3e6ed0927f98af45a04935c5b09baed4565cf7e5041eb3041e456b98eb40d5851d49cf9c3c70ec9fadb551ec5fd4910427fcda8fcb59b57b988e,
  0x9e521631dce0463da9c436c8291f947fc4aaf1b2efee8bac4bd4b9827a2e3b2eb0c140033e588a29097bd1bcb81a02265299594ba795abc50c135a4dd95944965302c0bb0ac0d49acb602f806c0b8269d961c036dc59da8318440f6f7a85bc5b86e93ffa3fe1b31136f656eb4b40e00adea3447db10330c47e46f0201e753183ca6ce160338798064ebdafde3622a075ad31b84b0132acb4685b488d14f992ccde865646ee87502b5aa0563177698ce10266bf2ff442d219c16a484b7b5b8163c17a91106981045029ff63339ccad81f1f6f9cb5281225bd878e31fb60a9e28d1ffa8f09905ac2d4fe2584239cf93dbac718e59b6575fb620a64539915f953ab168c5c88d192abf936002b3f610011bbdd34a6e2058b07348e7aeaade49d4351b1f22892d244da4cdca6546746c8d58e8e93e7011c347b3ef541ad7413be08af92e6e0a91302bc6560ee04520a6ffc791d41581cc8162227c54c2c2af536449575a4662569fa30c705799a8d90684f6a978ab533e2bb6a65fe4812e24b378713bea6e2420a18475c45566a0049887f2587f3490534ba016b487ac1482d4ae0e0c8888921647bc475d31398a513e5249221ca50fc192a13e900924a340196fa4dd6c06c2c62345001524f21a5b4817798c7a41c3e53b24d32b02b405989acd9ce1c168795c293e44ca199b90bf2864617f2cfbe350b0eef9478b142a199e48d468b3213c7f08579d08ebfa3f2c0925a110ac41da117428a4a6c760b0f0026daf132420c2ef4b11299ccec82181973980a03136ef5b0627414d7d5a56c49884162d257670252429729ca82097152b0ec73871ab998866212441e1565c442b34197,
  0x365302ae8dcb71ab5e213af940f86aca9301744a82d384cec88005b508628a0bf5c543f90471567125c4d836485970c0686a072165f4a9fd336b5d64f7e2b770d1822a5b2a114c5926c8e03e499163fdd696df52a9412af406f3477f730c166f532acf7cbfc4d617b5090150bd9410b2668ba139ac7b6532a9471873b664bf9ccfe2d4675f82cdc1870df3d00d1b0a61c163c8aa09416f1604df41dc96bec6a71db1cb2f269154024bb3625e6fb642707d20917d562a186c64a11a49f4c27ed2b17b669dc80704d27242eb060129503ed90c6ea02c301931cba181319cc34159a239efb7426b738c65c3364af6491f865e12d076087d8d9ef324ecf1a5bed749b3ce162da34445225762a30948ab8669711a8fa93a10506b2838f20e5947f049c2354f07ace7d58198ca4c1fc8e4b8557c40c7aeda82ae05f8f84fb85ecd56dc53f6023243a7de69472e2f9796b6cb368367e81b796ca05343868d6e5cca6733c4d877085081ed556212c6ecbec624ed26d775a4d09d9044d27295cd36a3e00a28baa9a0f2d297da3ca00e1a20714b469780ab06b85e0fc4f9b3411874a5120b00f866210f9749aac50ea092afe8c3504937e2f97ea86083027d19a13581b8059a69ee4a16da312e49b946581407c74657a65b3ec2822a280292993ee625ae883dab981e87d8d6fc6d1b8a5c0d3760f6a3b799d7b8535c800fa8c33490bfe92efe8bc2012710a45696fcf05ada889059b93a697e722a800d4ce887b396554e4f3378dd695919556face785fd484ec692c5f739659095e22d280d1270062b0cfe91a6617a33390e34a21108fc8a37f1346c1030bd059b532ad00012950c004559,
  0x1d45d2a9de77c91ad016ec74a8db21a33478944dee058318e3df957955e04ed0a24c1dc488f808abab88ae74f106ec210084bf9780a7bc4eed202c067215c39c48a1da694ec865d2f07988ba130fc676142a6cb360a063ecc961606a5ced263b22c3b544b6718b4c959ce61c31ab6d33a6605c67c52b46a27b943d2a741e6f981ad698e424319c10974828330a209496e07cb78bdd98af3f827b81b555026a842c02eb0953af2692d4683a4f1e2ddbe9a319bcf65abbb4d4d6caf1b86e0a5adb4b68c99e5a32e0f09872a3cc0bfa34081aa323ef6dd1995b01ebeb03ed60ae037dbd8dc72a5d4755c91cdc8eb07676880ae74b5509a0b22b2d2c7305514304dcc0918b5f954f623173e341f5c81ef1d37913a951d34aea1302cee89bacb3052223ee782952e333824b5f3b45e031c8a0951fd2e7a67f850af726d49b466fe4ad6cc3d3081bca770920ced13067d5863bb3860100ef59083255fd0df92abe1ac9a53f5b49976bc0570e68d021b9e13906855ac1af1c43194ddae9d0bb16925626ca34833db576a23cd3b242e30c4fc02a9521e33cb4fb15456a80e2e9839d722a2e6f9db12e75ac8863854731c41d35dde9aab3a0800b7ee0c9b1cabd353902b6ad5573975968e3753dea84664c078c1a3563ee1e93fc9bdb4926087571932266bb75b4e337781a320e609b536f1466df4ff3b13759473141c03889d2abaeb577951eb4511832004936107230a736a907ea23dd89a58640d7d0064cd976750a34c5f04bf4d8f3079c5b0e7aa94878329b110481173feacf55323238830a845a8cc5cad8226614b26250db1095d13798428aaa68278f0a77907cbf66679d10a4cd,
  0xa9fac1e521b34ea54ba8b99931d21327091d0341a70f2ed5dcb496c9c85e30641ae5a0944e146882cc98ec74b547097481313525d7e181ae14258d8e426cd627315cda48e964156b5bca3e53a22d873545f34eadfdc98d7202d8a67808fe887917e024bdd505326ee9591c734ea06e9a3a193669ac9e1216f707eda8bf650bd602df913352ae88f62d7d18e11a7378969108f527273ae1460ab894752d1daf526ea49410b41857d89446c73e98c630cd904e8eae29be1966a6623ff853c38ca1af88b194cb3c39d9002d2f9894aa85022180c6530805e19088b1d42bde6cbe5f7e61f14a56c715a6b984cb9ee2a8754a79405f0ec4b7b49a4f558e4871032d98a2fb32abcc0627ed6a851579ca521d9311d963cb3346632ed1ecca8589017cf45ce293e9afd5b696228c3bd5974bf5304d658f2d70632616fcd783e656dfe7d8ecb5e7ae7e8cdb62643f3d1ff3033af25128adc86db557e50e3f9daa3b56dd5485714e596b5cc9270866c4aa94cdcda41b55e0ffcd1db4a807449e5302a013d214b2c4b0ab11c0aca35c242dc2388dacf5b0c4e10333a0453708873241a26eb879df22bb6f65d21ffabd5149795043b0ab7c7d418085082af32a8dc7386f4655eac10dc8c35942e3841dcbcb88a0ec403e57e9ca4a3a5efbb1faa4116224439585879c202ae5d346cfcef2a460e01f988ea7584cbf33c049cf064b8a26e4fb0a1b13fc488bc2827d2ed395e84d30d415b22a793b4338adf5b480db80d88588ee23ad8f42f305b7820e9575f5c1379539173cb8ba4d59c19be16d04f5adcffea4274c05d78ae750fd0a93d8e264134dd124657ce4171a9af96497cde0c00aca32,
  0x4e9664ade09e0f490f9ac577235e13f7fd030e8aeb8b9eec45261a9153129e140b2bd198ce426ef20a97b2b5c24f3cd5c82aad3e08c80b155332f28b59c14966d190977eeac332651411a1f40f93d1bdfaa9242b3771b03d1c009175a5353290c6ef4524b8b32e1a260d1e38709f43012feb379f52adb5ca71d6cee066648860443dd25dd3407bb6383843b896610201501873cfa39d99d98f4c2f3f40d0e29d873ab3a4a0930fee010f3daa5974bd25a986a6ed40f64058e5a21ce5661018b30d4471e977cdd01a75860989c6b811a9382e192daa4d7ebe87d3c67b724959c11b840c5d799ae8f5a654362ec460ef22b2ff1a44a9e94961dfc97d94f106ba09b94de2d472e3a961e7d11698880526c964045a84ac268e10119f544e9766806e1965846aa86b036e804eee926db033a56c3548198d5ca4823f8261403919a21283d6492b7288a630bdc3b7755a51a0935a1a3c18046577ac95578244a2af7af8bfd05e6a99361c48b92c9ee911f4f594af8b96579a9caad70e601efca115c95571ac9e98da88dec761761d2d2283f0829232fd0c00823f6f02d6968010c4144bd80b8e3e2189044ced3264d60b6ccfcc5654abb26c2ccf4d3e7ca90025f790eccc28324f267d12bf10a321777c7e3b4252c5fc55516f226884c6170cb313ae0a88f9035f87b484657003f082292a2ce7cca3a071e59116a64ed0ac65a3b2631536a8c4157c716bd11e58d04f94338f43a05101817b0fe13650e77bac79581f8237e4a94dc8f46e7d1343aad54f6a548fea882eeb7f58ca9435eb664172da9966d79cfce9dec2b7ab4128b0de08405446ff229ba90a1231e17ac3c09a07ca6ff9,
  0x256e95d7758e6a0267282fdd32622957cafc749e4c65cfd299399f597316ec5dae5119d0841c087651c658ebab259eb864ac5ce9d70de14c1eae02b555920ed629ef871106e7181c685b7c3682d1d4078297d80de987b23a0d0c6bc67b7bb1531008f39d1342479e7a4e1b368a884dc01d31032fd1dbb461520651248ed09b4e485904157411488693046989373a8a5a8d4db018a654f6011923e9720d60d7bfa0703893083503082459e0191c284584809d243ec9c556c5f2c9ad932424294627e116cc6a28adc326551f9e5fcb3b13b5a96165c5e5b565d37e7999a0688881aeb2b7457ded68f622078804417130dc074bc12961b3299d6e2755c001102a342060beaeac857fc31a0404c6e0c32a746a1e4432d25a93684adb295578516dc75d956098cdf2790cd0d10c04a70a909a5a0110bba99b530211665f0635e5cc0dc54db885dd0e8445ea0ed185e3399847dbc5406390c12b69043cce6c89486c17a862f9608d546566c844a54c31e62cfcb300f1735739c794667a06159c7447aee5d63c1d80e7c055622dd0c8aca9be46b402461438710afd869a69623f0306f9e25b0e287144243140490780703d0d9819c2cb10aa266e89b488e73585c71569d8a4f58143e927b675942a27b5f703207338ae9f179ba0a9ca5d431e848bb01e97cd8cc790faaf571f9231397f386468b256840b313be1e3f66e5555226c61db37aa15d5edc288eb06d043996e444a12b80a886f824c15a7a9189708267452783ca4df2db9020e96f3b4a8d5db9ac99a869fc95f81103d73a45521c400ef4943264f0346170ee18780ffb0eac49732546219f343a6c736988d59f32617e8041a,
  0x99454d655cc954257e6a9d8c0ce310d2395237b165a9d57e6b624d4c4770251d60c4a6c8fd951b842eaf256c56279247cf08d78dc54f500b305709b4138931511cc19ac4d813d9076fc480fe969a3482e6756ba3ba048e8453a5286179bfbba7a16b2c20da5492edd4239902b30225b120e226ce1269a572e2057c2229c311a5980c530ef198643358ba1a0792e5d05d75612d40b9188bc9701d217a507f15cc1243cb66b2ac9090b41ef6954ab16c9a736fbf2f07333737abd99da07d51acb04fe63c93a10f4e6a3a0931305ed034c71d0379ae5e357b21c8bb038302e57eebc8903e227ba8653ba6af863e54c3c982fc4f4248cb9c6812ff95aa4298349984f0c98f5312204eebbecd4369b669018932855c4a3d14f62f1d061823b970470adb60c5bfb1d3a0ba9e476e49fb00fd0773e4427d7dd30d528c562e3ac3de10cd6d59ba68f9af0996ae2f0133c16586fabc03ea043fa4209306720e4f562d5b707bdce7c35c5511df7c8473e34db248f1b3775a17aae4ec46c75b4f3da3bf23108135c93c5aa3f08629055a55e8e9daab640a9849dcdeb2ad9759f136d260f63534b016874e2f3903298cde5423b092431353e478e6956fe679494aff15905b16e64c1240cf08fbd09a96607b6297a592d440c5784dec80decb2ba088ee10cb767399239b96204f62566b48c11971a5ec51885128e9b1fc01343402ce01573d659a8e68cea4a60879bbc76a5f910cdb05365b4dfc774e8bd8de6f0649f7424d2b0ecba783f5392c0c85120eca7e16c3ab32becc5fdd22cd6ced099b451547c955700b2ec511fa5785c08b9d1d0d6b5dcb5abc800206632961d8a7196376fc48cd,
  0x4b53aa520e4e794237d6a5e12b81ec2a2bcd16186bcd52a53e3bc920329e14e3b4e21b4d53af009184eb5a443dbd6e900018ad0910340b93144c0cf1e206725f856e44041a2cc216827d149e09ddf544c271bcc9f6d738701fb80cf4a9a37f292cd62848ae159a0774ae50e3761a6a5c4fd1aa24a755a12a3f536fb85269195a28b3e265585996841caa96a8c3d7a0a4c8b34d0ae650f2494049819f649217ce816a598e4af396ab3d9b478e1e929619a581ad7ec6950805c220bf057bc8b16753f6199ffba147a44446fe5020abd00cc45fbf4398908b480885d827f2bc6093d212a9c8928c33c12a9dee1171551e26e27d13b819b7f54e1c007da047a60b0a14fb9a1ac8214b61858807eeaf77822240abd1169be10e17898b6043952effd18e804f5dc14a71b4bb069082e854277247d1e177ec80ac432d83e08e2536601c51e280af3c0a0ee87e6b4ee3719bcd4ecf9b0c2bb9256e9fc5fd5ea95a002ba0d43f474b8188fc189f3ea78966526c11872957b0084fc180570c137d1a9be2588601f00170433dc24edb19bc2313a12fb06bbbcdf8b5803ba96140f5668440bae096391613b7c0e779419f18f958110a81852d4ddb769cc407a4998f984d03436c9a2c85174a2a1a57680cf51ec7e7bcb896cec210f10c80fb6892977d299c78406345a782e72a6271c270cc0cb0149d83d63e4cb50a01b06ccb66ef149df581566d62ab18e95164d78da717267a91a7952a20d8ac538b45c66dcccc4e74497d0c449de721fe630d7f934259dea68e6f7a08cc3eee1a41822d2243f19329a0af0456851859294b4821d944f73a9ded84b2f57dea00dfa16477492aa0c918b6c0,
  0x25de92d898f76c2eb709661552a021d52d746b831bd36b90cbf24be7a220deca2b43b2145dcf43244a5cfd5e9d08c8aa618a18f7eca3faf59410e223f452215b3cf3ea2928c5fb9a1aa81c169970c8e384cf1e9f9032da0c4a2d1be5892d4e0b57850e60d8cb45f113ec02490045036b62db2eaaa14765f3ae28f83658a5223d1c338d11b65669e38ade751dbd02d671cc55a72a51a562ea21fca80b418e4e2d583801b2df2de74efd3f5987ce47f8fc247ec8fab552e54c6de41720eece2da140359e26b09668b04cdab3df407d7a52f16f243105361581a2f469726297cf98b02d793a1c88c558890fd731afa29272db919678d2412d74cb0ff43a60edd6abc9996124d45932e4965888c5694f6de13d8fa2a514d724ab0c267d8c0f777710b44c87eda09767cb9ea47c121029432d18056ce76ca1832efe9a44e41b3d8c93d8b5f45d550f482c39d5a8d2517dbc2861667ec349fc3008aa496131074bcafafee284cac49ff20d17b0fa6840e0c7b9ae8c79a9c53d1aa4e49228ee5d87ecc858dc080bc9f0a8a84ecda9a68c856eaa05610dcd11c134f94097e33b50ab9c6a737631b13047e89542487c70e448dc4adeff781d0d8ded09b40cd2ed9adb24547c8f2aa755409b139f7084bc6cc625d7f00629385df66a414049171849e241c1200b142a8afc3365fa615732ee195937a13ce9acd345a1366ca82da02a4320fcf79f578ae048db02a217b4aed0f2a3c6e9f859d72555c505b68232bae8c79e05298f55e990404da823e5b4e4a96fd7274326af02e42bf82162528fc0301a165800af345a6f1d0a9487ac8431e5a1c52342564ff6b30db3466b1d246423946fc0,
  0x9a5c0c0a0e3c69b99526ea53364e11c7cef943f02ebc2541c93a96da0d54234f5aca79543fe11ab0712b8a32d4761406510f9d0d7871ad281688963eaecbe7a3b10603feb282586e202062a5ed204007abf5a19ef149ce692cf9e9e184d9bab5ec0061eaf14171a88714acffd1744b0e3962d81f1ed5a3a9494b357b064dc69da5969cbbe7a33f07e2aa2cecf3c99bcdc7a5b094d90beb845714ae415796dae407a0a211f24a38dd8765184d08bd54dc1488ea2d016f12647582ae38418286525878437d5c75870244c06b9d664f108850d43490ac0e2bad57d584a94fc8dc274e45a83119b6e172a90ea83f03b0240a499515639fbf1a3b24f38e085b2bf3a335e6a471305ca005312127770fda22f80d42f245a00b71be771db310a4e13f493946b222370c1c34ceae1a1082b88a981df2c44b4369a4ef5998c750856e3d0bc70d895b808cd55f9fbabbf70dc829e47825a199bb5a6e4a88ce9c1a24ec111d009378f2b44546aa73ef534c14608e158038066bd55de2a0bd1ab66a27747746d0f23240502162a3390151e3a8cd40d39c465409e3258fe656fb92b7d59f40ca2d6217895577a166102d0d1582aad43e2a06b93504b920c05c1f26c2c23971d3abefcdde483530422c90c045559ab95151915a4f8604fdc28c49955132e21790f4aa50dd3369087149d848c3d12856b82e200da4452fd65c0c664ac6a283b4d129102ccebe148cb461f81c094755a091fb96d112028893f2208a6ac3a89698a82d79a12731e890ddc263d1255bf280e570e0cd5cb231181a97a1b6a478e54b0d91e190011aea10300e8a197b61187ac402e9ed896025563393244a0f5cc7607,
  0x471079a0c06f34790373730d5fa9a68a4da627b86115b49dbef9f44f69e7762495d0694d241894305b526a6bc163fd5e3281796a95c880e1c01f96e43260ff12d6185324859b6a28742ba408c7554424ca96d9952403ca6c77e199c402c225703d3101a3aecd86293a31cd1b2913faa4f690ce2752ab8c606b59cc417fec4e10c93cd691a50ba13a914b8639371a0c45e99071f0c1d30555831f3b398635ea6f6e39a067812a697ab3d84832d0bf895ce3a1fb3d402c843a294f4148aed2c2462ef392c461cd9627f632301c80373c3b6a3b126f0d042324c0afacfcc01b11c863b21a70f8b32f00e67988ff1e93ec288f59a5743120322c415f585cde589a66743595b4c89a368f296898192315e4ae1186f43c57124be99e6590a9fa41c6738325c5e4e4437f58eb734106f13c6b58ecc31a9053c6f4f03339c9abe3355353b734d2d5d0e7ad20882ce1d847bbf6099274e9d3d54620d359d998900c15022ee34bfbfda9f5d40c5b29513ea65e7db8e28f49cdcf3e3d22334e4c06b59ee7f80d4629f9c8a57c67d0403faf55b67a3bdcfb37666e588e9d0f61cdffa2551cbd355610c75d501e5371ee9a01a6668081f0a7d1571663ca27542b7251fd575d9095141923ebd457c9c49b57f39c3559ecfd1d099526c4464a2fc2900438b3ac258c60ca709b20d10bee8457c11eba5edcbdc3968e3acc5189fe746ecde7c5356586c1febb429d1e6b4a6236ad0570d96d898c26b1e5166b7d89f552d61e30de07509c786e9962c25a45054a081ff9190b878200918c8a3c4e9b1af2f242991f89b563264d07e1b7366044c53b30b03c3d2e1653c1aea434c0c4dc0109e205268,
  0x8f628134441ca9443c4af29ca380998d3a0ed3889f6d22e9418f3b3c961f3e7a54848272bea6830f8d696ac8c139a2d1ee394a608681510502650a6b90f9ae1544a7681a6695980735cc46fe39906cc024f18a21e1e6c68d1d199cc8495d8a8955c0991aaa3b1c93342aa21f6100494b8c0994640e0df54f38ba3ca6ee44ae122a962150b402cd4fb20c5b5c28a4a0462acf92c4cd4c230a35e2cc5388978d188595c2e872fea92cfadb750e9ea85da2220e3550e9c39f0c4c61cfab8fc7963dee2649977722b4f4a010c34ee338232a9a4507c5e2a2612c382509a1a74174062fe257e7460882f8607dbf004bc0c7eae0f3941fc0281801f687abc5c5111b971a8082a17d03443060833f5bf18fe149bf09d530015b57360ae0d87db32b88c6dcfc37fc516777674b465186e5d302032767255be5f829c6258b3688c21cd2b5a547209930e422d2751e02d8f9c738d4978176491cafab92f0a64df367ccedc6952ec1b65a784395738b586e64a8424da0c4b12d9027ae15f74c82b661f52cfb30e78b07c08a5ead5cfb86d0488481170a43807972f1951592ddb9249e15e0786fe49b24956ca1cdd5204d04e762b6676b98810ff66dace191b4d055560206f0f88a0bc8e112447a0d2bc93d94b0a10f31d711af3868d83f319994747155871c0d9029ea74e902b4732822826e096e6610c5e5d8b5440102bd12ab855c1db4aaf36b682859c2286f81c96afa90bc4908ae2aa91b547cca3af9a8dd8c27b25043460f4e1423a6fe96b885141d226c8f33404c8b4d97516981837c6f73efd6c2211544c2d9af1b18cfc7c98c631619cae22fd9d169b5bc71b48cb14a4373845b62,
  0xc8043d97059ad8a53c5c94115844c310b6c457c7de4e7c08ef38a0c643978c01ba0908a02f302098dc6e5d6001f941a5e84b1fe9bb0cd4c6678b386f88e5840c73f1733a550b5e1ed0bda1206e32f2c526d5e4bcb559a60b6936b8b72f8b457b44c8c6e296ba569095ec13ee9ce41c95668867322df498c3c3510807d270420cf92fc0cd37d4fc8216da06304a94a0b33648d84a94183d59863680ef08e07344fc1f83b641c88c9c3d15a90a34796a8c5db1d9e870c875451de6e4312a69dbb82a4d5a57716bc572ec521351a1c6aea4a4a048eabb24d3cccee6703bab17f1fb7d2c39409f5434fa524090fd226819ede0a8c01545d978bdb08af696175b3217357156395d42bed3d6d276b703c46bf7e45ac05de322301846c6397ac5dd661c36e35a908baa45e09563c9eae1b5a0d18b041345a7f25a4f51127b8bc43668868b75a1f056f1cb8be7ea183f0bd5c4e2ea77053af4c56ff53a342735e314e77c88677fb419474061c9d65a9c269f62eb985158f4465fb5c3d327a404d946724d0f891966921420ce3fd963ad308116092565eb05441400371b4ac866795b6f37d5f4da6441e19b45627599440423d8806363360cd1b2ce41f41e41033774a86f10174c053421e8911d4222a106b342d35f5178c771bc6b99d3b6f5673a85d368ac6b4e7f748fc919e9748a1c7ec940ac69fad3e5a8d70521508b96f87a083a30e067ccf001688cc8c83765e713abe09586b83c9470d628365968bc9d1d765a2f4fb4af70187851608240b15d2fa86bbf69a10122e459d081d9134c913841548889910e6a0c361b193414833485c77422cdc7c65081cf4202b4a4bdb14b8069b,
  0x1791d3e1e0b41c3155962b6a014723fe1d3b4b7be975b2857a579461842f367e8b5491a908d3573545b8c12aaebf9e6127be026853252063db383c2bc236577cbca114e67861ea27aa5144c10d7fa576d5aea1a11472c1b81e9556847c33ce6c6200d31c7493a3e5b997345e41c15f54622854850b0ee1fa26b8eba9f5db62212987f39930104705ed8959a71eac67f86f2711ab8e54fabe5cbbf0ed61f386cffa4827bcbc1c47d44b52427044e4794c38b6418d98654608b5c9688afaf538cba739ac4ecfa0ca9656e29de6c2f06d58e154fc8ce52e48c204e018834c5d59197e3bac1e24ff212c91aeb0d062fac5846cc315ae3c56c511761630621742a976136f8a0f5a4bf4eaa13ea9b3e151edac56b9f5676d455fed0e1a8a9b7d66d7c2c5247ba32ec4412838c932809b852a107022ce990a0aa08bce07453c02cb974b9816a47d43cd92d8bbe14263b8d712713899bc6467446fdd0eea241cfd3c0b979cce801fa88bfd967306b26f4128bc6446a5021748e51ce427c99e4032dbe86124c5b4aa8fe126b84ad1101d38fb61194ec37bfc0a723d56b0a68d385dd8ec2c0c244738f03bea3011239a95e1289ba08541a39e0b9985461bde18e8ca18fab7ccb2df296e74776a4f64edb651ffc7d49d52c3b6a4af860f1aa3f432d1117ff57e30abeec2e6014b1bac21198ebc23948914e0e0c6a2dc02ccda08d26193958ce572df71c64a3ff69fa2f4b5b23e75117015721e3fe626b779cb04b69d1af624f940e343dbcf3490bda25c454e134102e982a235d99feffac06f873fa4de228368bbd688f7f42d3f4a8f1125495870ecc60daa6386e30012648a72635e649c95,
  0x5188c8c280c7574438d51b5a0073236a203f9835d4934e80aa05b23b75c43f038fdf6e8a40081b304fb66d1164405052b1f477b29e8da1a2623693cbb9f167d21db0377140cba056f3551d2369d38af685ed40d6d301cbf0a0a801aca9653e1b2bc69118c019d80a91524c35658a4c0c33f22c92104b0c753346a64aeb2947beca2c30679ab240873a094a1926c327ee0b2afc426ad59b2700210a75a63abfb0a670363ad66981eaab06c01a9e81ba29090b2a8397b4768805428ad0104b81d9afde59670d06c2aa864f51eb255e51d26a0b7d6c2604409c9079e3870a46519617dd6fdc86ee079d15d08b22b41918064c9447745328db617d20ae2cf7109259396aeea96380cb01527c2a76ebccae7710a56196ccacf3b2676a9a53721f21af9202a9a7497f5a4e3e3cb580a503b6c8a2a24e1cf6842b8d1373153d20a3a528044cc10ec50a3075aa8dc912fa9d06ce1e5d58e2257041adaf7c66c74f97ae16b2be34d7c4d4d2a09ca9d7148dd91821cc45053e52570c887ad02d5680c21545f4df190742b9187ea3c99d389374e21375424a1449984a49166ac287346aceb3d57259468316550496320336d81a519b16aa7941f5932d9433c9b9e654caf9914e93b1e274caa5cfa091838c3553d0d1094a3f78e6366cceabad457f91a32774b40a35bbc7925b00dad8d2d53319473f3027eeb02625636b0feefa274b1d1950f6a002b37e4519da1547993a820d6ea8022284f284ff53bfe47fb220aa6579daaa83a64b5ce33b3d245500daa4a9321a7490ba565cab9f19de41abfb6cc444eab5ad5358b5a758fa8e45dd3ee19e9ad0b538629b25479125d51c96a2c0cc9db0,
  0x291855976284e4cc4bb0ae9f601e14c0d38a3d8946844f3246ba009c2a0e2ae3225ffa858ac89e1732db0d1670006ce85cbad8ea9864e2057602e48804911e8fd0f5a963b7631ed59bea167c982bac6cd8b66c95ace030c04dbfc4e532b6f384308e0926acad073e588b8f6616e03189a9ff014b240ad005f39b8e26c576ea83290ab9cc3a781cc5daa625de4752c1f6bcb36e936e2124817b2450fb39bfa92b0b7a26e65b9aa763ebf5c24e93684184f82e12f8ea31e6bd8e96fd3a8539a8d3ad6285794dab0c09b06e6c6e4d77f280d56070e49185be6fb49404347b29532938504e9e1eb4ab14221110cfa780c24cc56acc67043968168974103d0edbd17f225dcc1e174c8a5bcbdb782554108d8d8cc209914b3ac3275790b3e0ad9a79c085c4d6db996f46ea947df464dcb95be02851e9adf56665a0c4629d50e8004e8ed4f5695b77b2a2cce737ae8d51899cd2b882dad016393708455b3511b48a61c8990d5dca678951b6207f2344ee7831dfab0bd5c48ea69385dfa4dc9e9cca8f30c8f1f6a9bb099c2e38ed200132a0772c72eb7969f5689e141401f0e836c33e79b4b6449a49cb857c534887451f37260f993f1d7eae5d328b4125015b86f7b376da93c9ecd50d4cafa3a10c4c11954f55d199494a98abe5bda217cb02c20b856d5b8ba97c17c6d80295e74280a2f38bae4cfdf45de6bbfb94f8cf274ba2ebf508481121e295a82ba31469d5334151dcd5a3b05f2737446c58942fc820b700de5457292718393bf422ac95b782246418605373442997d822ed778c25cf21f5053ea44254a02020346a1a76157bf72cd9eccf822b2f4ab3571c88530743c7a950f1,
  0xb3ad5a4f53ad2287d49c54b0516a2d792e4d0a61b49aa098d224d35b6821211d7d2f36a6b7e220127973c3d0d579408ebb07cd1e7170d46f0a3c7a110d07ab1c8a9d6dfb4906b5ec75d0cd47240ada03668a6bfe00359c67f82eae3a36f6e93eeb1ce6c075b9270c0ce0e93819bd242cef555976170c1e269261339ccb942bdec99ecbe9ab246f06c81e9448fe1738f96fe3f95ab21cda73f106b5e15d534a6a0f5cb3f569855841395ef3bd2e9c2014142994326bdd038cce4428d21cb88b1b574369b0342c5534788890825fb0321d721b4e474f922c33a3030e32a01aa9dc4c56a14290e2833308d831f99f9df202c6a2cdd730a7a64dfc87f343473c63848e9fd2c965d05e268c773718576a1a9fa05468476eeeb3c508ee2c272282cecc50814c43d4804fe3602e95633d849ef33617544082e5fc25f34be80be4fce6d4404be1eb0a5618ce068485a6061fe137247c46a950caea40390aac393b100f2b5c3033e1515a2be8b4f4cef4e960f608824e44ea2ab0d13c0e032fe468e07a8087bbfa56937d7454858a7511b0c962ba182201c6ec1c56ae298bd1dee03150b238190704573c93a8dd966b63a72b960559e0a0f4a60bdf0b53dfff046f065fd764d432142a0f4b4650642b09ea25453d25530b841ee6c48130a032d6fed9deac20b443715f5d62bb899fd6a85091792e272ad4b3e38c1c143f09b2e8b835be39c5852d646b5b9f4993b212992b3cb804e931d114831b3aae68c92335b9af75321a322568c2534129f92e71d09afc60de92ae8f2e39cf10d76e16f8bc6e401efd643ae39a4534fed4119e45593275f511021affeb2c62a3714ae9665567b7222,
  0x41807ad19307494530ac0df27a19424cb45ad810a3313107881c359eb10993380d3805b8f136901a2d9443c2ed692ca23d808359deaf3c617a09d307fbac0802063440f44af81c9fab5325d6eb9859289d2eeaadfa9819cc78ba9f3652b1e4638a396f59880004ff94052a173862df2aefd153c8a8cd13be32b6bda3f6871e2a3f8c039ea21432bec7a39f60b3034829518d004512b75f21791ab4968620019ca8361ef22e465dd0ae2a4064b880020514d403983001a670355d8ea82938747e4a7808d224ff0864fe49772e474707e4d18a26e68dca02e06024351b4fd6045c6d29216922cc4f12e8237be03c014c8a90799ae8a8861077af4f2c10ea938bf63603f5a96ea7c315cca4e54e9444ca8fb009d595c1022ad17f30d8fc353c50e446a4eedd18f4661f8a41d60f72a6993910b65677289a90bf650d9f0b26a4358fcc68e3e62a31164d4bb864824a682c86124fc78bfdc2744eae6bc10aec00089e29895852b5510c925305225f491d9fc08be21184c344a83ba6b0be18c9f42007003a93159c4cf8682051e0dbacadb4aba6b51c82e80a04eb579deee97a379b996cf1164af7a98881b4e3651a494bfa7d3755542cc9dc30cc43989abc3455795f07577db350a781a7c6087dd8acb24038e64517b0af1178865846357246072e9f0b72ac7b0e8606698821ed16d765f2b52f5fa8aa84e8b495b62b6f2e6a9a2410937dc8de09559c3167489701a76b78c3bf8f36d2ad8a57661424398b8ca1bca393f299a71c07d2c3aad0f0d3f68d125434e4233436ab79198272abe75a64e101001c7a21efb530b880db167d3029434f445f945c7e823f284b3a82bc58bd707,
  0x4b9075f555ea27890a110fac71e8c4d0c87a922b29e9c37a7d204dc428ed410de2c3360d2c1486ead4467e5c6750a4c49db4ce39d1633cfa2921d7d27904a681b69ec383b54052550d8336cb7e6d8adf0c167957ffaab4ee54830f165ba20d24ffcf57826d73374d154784937d24422967b15d8ae276a5dd9d486f823ba0f75356067b89dc072a8f016cf49ab68c23b37d60a7d3d1a1a33c57a801f876067f0b76e8f43e16315d47c23a1916f428c7912dab588381ad16a91bda1d8cd08e5591c8595c471607cfb4991ecc788a5a23dbe61365af9630c6721c70a4a7b6d3c0e64925795141ad92c79e0889c2709548dc7a9210d7116a96319cea6ad6176c0bab587ffcc5f814ecf493d3af468de94d2a314e2a99227564ae833de3672437b0424639831e546bb4433b227b670068343088c02e5e78efed4934f5ac443938da67c08b38af3b244e253a7f2d6b1197cf49bf8e8e3bef1e007a0da1e294ebbc45badffcf246e1409349f48927b0660cc0598fbb9639b28c766cde7d649eb351f3a9167f4e2a574943ad485dc5e7a3925f511361dfd27cf6d5f58a09eef7591958f426ae75b72891d197ea4584d10254759c5815e975a6975180b8026f60ce9ca7b0f66100aacd91781e4e1bb00798071b4cc6d3d424a2b96a56b48b903969c713308515834c82e67f20d4a44ecc7e060d61d1afe556e4483ba5d592f55a671ec01b3529db65914ea85e27ada6679e5e4ea7592afa3804308a34ad64ca468d7b339aacb0c14fca9497488cefd01072d1a9d340b71eddf869c5a9c4a721fb71f10c859410b389098a4bb1d67b70eb0f944630d49294bb90eea64afd32daeac4d12426,
  0x1997d3e3b6cd842ef468c9a4b5970f4555332d93f34dfcc29251c2719155075438600ff8346c5848e4d724b45c50701413b6664e69a6f99c431f624b741a8a324f822915aacc084a0d41be2b0f9ba882656b91214216fc8a6425eb839d060d888be74615aa9ac3e872a48a852697a952610f7562ad9aa444eca0071537ad56f108db3a232f3667cb6929e513c6ee51033422458a94dceac300f929ea9d4e6c3343a7b15b4e52853af45af4453882a621fc2f10ac283aea3b2350573cf068312de79ea1f6ac880a415e6c0fb8da5452d86f8a8f868be28e65aac84ab01c119f9b231a57ab654d69f37ea67711df040f008c518295b4e4556167062a347cd9949962f84d1ad0c68cfa4e2c78692628c41a42d706c89906e02eaafa4bc60a273024acdce8b4d4d412c77a24bdab9165145362802df0740bb2b2b729f15824a901439401b72b5a9205b07e183081f00a0d2fb5dda27d7135adbf2ac31c07e127ae9186c1462a0e062a11ee110ca87c84416ec56fb976eef1d180c994c7071d1a8bfdf807fd423d28ece164010fb052204b1a7e02c600cd103f7ef65402f1a96750f3a7cb21529550eaa9cd8069f33de68ed5597e3a9d4c5e31c6e02d4e9d26de6aefbaa714c0145817cc57e6a6567e97624e9060a04965a657c19c395ba655241a0616871d19e12ff0fd578929990a7f26c080a0786fa6020e677eec548b0f769c7c82213764c7b11e4e40970064335045ea1d74ca3394dbc2bd0822a04eb60437ce53965787e3da093c72845de6a2b23bb049c1cc4b0d5fb24308c61e832fb5a1692309cc608c68bb0c6c182c00604d0d030530ce739639b8ba805c4fe2c8cbe6b5,
  0x1e07e3e716135326ac38ae634915410873c5475e66b10e4eac1403b3ea36c6ee539f926b9b6673a20ddcae1d68bfc1ca0d5714982a0800b81cad5a251288e229b207f682bd1639690c88de5d09bdf175605fc29edd99e23f38dc036ed4e8767d3931041aadfda9cf230b62ce3c9aba94a5c6a83e9179ed80a3229a268a682c35546514c05c9ed9d4e06620d2c6990a489b51de8afec3e5af2b6ef525d05a562a025138645c396308d281fd2ca18fcc093f9c03b55710a82b9c81428567aa90ba2f9ded95ad17bd01feb017c654200b5f09a2a6e04d60438fcff5b7bf964234c63bc07c08a6fd55b3d9b179b20738210913cf8a36aad2480e26206ab035d504ac179cc8d73baa517a967446792882e60e914d79801c708035568aeb3d1d9008b4e10c7e2002e7b168b8f85f859c0242d79dd860bc2e9f50179f5ae62b34ece4a879885c9508e9241d1f7ca498363c553a935609848c475c48e04fbe9d294f9eb99f16ceb1855a8c689a43f1e3318d725e02d42500febef3deeea176d133c213582e6b5cadbdb034fc4110de5afc3f816c90ec9d31138d02224a21f856250cb4731bd82a1fef8a084802cb2f66bf19462c6b4b74c8381163e2e86862a8c88d861fe96623ce59204c1e970c7315e08a05b1e7e69c9c5793cdc28040366d6b93f632a38292532615dd45c2140c528c4e7e15c450f8307dd461a9526e7cf881fce9d63c41ffae2c6a271200d236dbc049171fd72ab82b7b76c4d5785764409c284606aaec5f04723f5f006604f65a521851dc65ff8a3eaa10a08a00563553d613d8d908050665ae4f0fbddd656202ad198aa27370a135aee497b98eb9ba9a1a422f35,
  0x3d8a66db684f5fa467251e7e2726e7d394e5f61130a013d19994b2c373d6e296264ffc60faa8404d32968c0c8994bb015a4e2ef04ced902ad87fe5cb9ba0c54486e022e113280a0d090c835eb3654257fca772a172f62eea02822a3703405d2dbfb3d949ccda1b6ad9529a7ce9019600ab77560e0b1c1c74998e1711d0d635e09513893fda957e4efaa84a420e4b71984ebd1906578c3eac2b9be859c2a4a9c9e8c9990b5f5555d24a73c3aca7b02575151fc53d8221451b515278cbc9177d8a273af1fbcf1e7703f3d8316e19567307dd644a342829a865ba1463908d016805d9b2c5a5322432e5942e320d5315ccbc8c78cee82b8c5e600d90326e11ac9b57d97b862a4784f000bd0f605ba548e679ab9525b60db4328984321366f9073e740079e4b909f035a8b816ca69d62017a5b1f593b8f9e6854df9ba77466a3882b010b5a00b85cf39dc27ba9b9cc6e0dc22c40abe0d864a0bdb906b5cf796aa6c329e5030a820cc3d51b16792464b24f39dc1bc788e8008a09a71a9a3b88609e463e2b6558d46b53a4ec8f555610baeb443b6c4c6fac3ffd2e512d4647e3651eded0df215e3b3fb90b87a8716779743492c23e3bb289a22564159c8effb976da07a0e4413ccda43e2e52c6f8d6559ed24137823cc205a4b0b3841c48f2efa55234e5641237e6a69af2b05647ea4e5b824f3ab8bd21513b63437516830154955fc08230412f38146c2571a26821ca26ecc9cafe12c1f9ec16a5514e285271f5027735b7b085870df5f88028f7aa52f208a9a04b56c063cd947481041270b154f552bae205de7eed00940dfa4b0daa82bde86e5ce2827ca2c90e766ac4a4876450286,
  0xa0ec44a862940b8f3c19912eb00542a86a457596d903af8091df2794620c82452897c27cc428585b74f0ad086ec6ca6143160b7cca338cf91417290f44f110518dd754b4720b94c6d5da215daf8d6ee6ba8232aee1a7025f367aa113aafdea0e2972284261e3d72070ee4a5d2c9b956d80e397ba090bf8b6110de3d1cec153371b0aad2ec9032fe3e0ba664bb7a2f1cdb0bdf92ab6fb118d9d282fb584b5083485d9645068266289e07e511249e2c2215dc5841811618737014d7233e0e3217e62dc71f5b3a97f3317d132159411f319710c73200c29ccfcc489a99d744ec569347c565bac305185a2a9e49cf7634e775af9918bc2f1ca5d9deeb53027550f89f07010b9dbec58abf6732ea0212e9a633b8e1fd3db6e6ab20c51dcb2050342a915b5e0fc5447932176f3378e49a0d69ead5c731ca874dfbcf574968665890eb1c20238ad0da4dccd269e9d09964f25370edeca409b62aaf64aaea92f39d5c7664320a6f4ccde20505559efeafd715bb830f3736b5341e6a22d6d3de101faa29d2609982abb55fb011501d2a871c8032f724201491d65b38043aeef5097e3971261371195e3f8daba3793355279a0d4534b4323f7fcae14a688c236eac4dc892af8400f5e93b3f71b39530b99ec1e4236406afff4721925be426fc2adbdf63d403f9843f09450652c601fd6758d1f00534c8491a23fd44964d924296de8442c1e594e70080528e8eba56177635d3826233f60fe5b887c60b6e1de580684c2042a367fa6d15a172387c664be56a6aa4d86964627310b6369dbdf506a75d154068ac3c31e60b37e7d126c2772d22641beac94f41a04ba96b448693e88e96cf2d89f,
  0xf2a9f382032213eb2b31f05665a5f2095ba69a6715b8decaaf403a9504614df1df9ea08a1e98e55442acceb4a7c9f602da958ceaa2ac3ea80148e46b42805a8ebc39759ed59c4879644d9c35d972896d82053946d9d05073b8288a516a8f9684c034d2af9853b5280fe2eb601b29a0e5c9378c529bbc0b33aa282540a6163d1a002d04bd682ea3ebcc23a6d5dc40031e926c63f2722fce913bafd24e034f853bd6d42aa43609241b81f82e89f4891020e786e3b0e6b407070e497bc40930fde784b6c49f3fa684cdf3297515d06cd798a4d16771c031f79a68902eb8b252dd97095606995671a81ccec3c5fe28e078a180037cc4c4680228c40eb4226e20bdf07ed2c9406c74c5873f8f3da27170ea1a191f42d6680ec31b1b42a33a07801506b1f80941b572ada48021a60a14530914184a5a69557d4ed230ee4b3155d89afa3e3958bba93ce23472b7e60360aa3d2a48d189e8c5413715115dddd62f6f9a24174eb120976d553e786bd3e62120a720cfc0dc710b4edeb0d56fe675f3c1fdee9635ca655334df5ce7497c3bf068088880c3999699401485c9a52be3e5f9635fa070bfaf88c8cd6dc34a499bc430a3505508333735d015fdc09fb084e2405c31596f25880c1df466c363b7281f734518d6f9dc0c150d5ff531a02ec4a6d12cb0df11118ad3f333178c6f40251423d71466208ed1a41d26745023d703bca036c5ac7287dc04d20ba18d79416d559c2c37aaa67e3a48c330c9f772b859d887db61a31d426cda0aab3d2135612efb042072e85ea3b5ea66198abe1e702501c032ded3c7b0216d461e22b8d0c4eda2b3f153562c10bef53605c8f5d755f26345bf,
  0x6921cc9c64e113306923164d2d60c9a30c598a1f6266f31621e78d9f0a2122e4f955e2a5373d7e92762099938896dd90f300ff30ce3bb4c5a0449d82753c0e65ca0aa5dcb8a984df01cd191a6f1be51ec550e9a7d8e6b4e0cdc6ab0062961e9c898e5c0a1612c9fc13beb90121ca209cd59d90e4e1821dea98902c99d158572c24307cd5660a0635b19d8b6420d7276804961dce4d0b87f3390a43a7763ecfc7781483e2a84b67d5f3984a8f3be7b0fc7a359fa4356d047fe89f0f1ac257978594adc9cf2ad957d0f9507bdd193a59ee1c8774481de5c5e8054b7a6b6107bd996a0a11fa2c8f132589548711e7c74266d7d01b6fd3f2f7584794861d02250d19b17394a5ee6116650fdc4bc0d25e3a037f426811964e460c99600b28f405901411994b958c10444ca85fc30f89dc02d5215a250685814e209b8ad3335391e6f28a0ee502b8b37439f7d61dadd633df11b8d7ce3d7b3501ec0068a0e01e3daff2c52c35c9cb8f8a69ecad5e6ad1fa2e7aa50f021a0af240d08d6155bf785f6da30ddc374a7dd8aa5c533d412e1323d195f6f113951ef88aa0bb1d1c9a55a666043027968695aa50f8cd23fac330ce1ccd8532b12cc256b630c0a1162fad17e16f3cfd16a05d54f0b596406400b06e33c6cb970fc7523c1283a349fe0f40a82df5389744f7f524ec330810bff054ac3984c765e21d6251fc96fc0666ad8e10d9bce26525139fe237399e2804a4190059078edd74cd079731b31e71bd81b1a807786fb8a95ec45b8e5fec2d6ab13abb22d7b6dd393ee889200c580b647112080005ff0fac22ffeac25adb9bb874a0af3a6d57f67bdc230d1233711855069eaaa687,
  0x4d70c08cb96884216b46062812e9230e905f6557c4a3fc5d850d0a029906326ec0d60b19e61aa134c6a2615d424674e94ee331134ca233e5897eb2e8cc169723b44bd49deaec3786a33c8fa481fc73e33d386459acd165a4ae19e3df08974a8dad15b385354616227b2957307da87404a3de137a95c8380fbec9acf4018cff3393c380cd7f276a91440d9e0e0b1029c4188bb5019dc3f27cb34c49a068c78f1a39f81302dc3d172334bf4f772070670dacee0ef7a03baf30b5829fc4bec78eb5aba98e44b80fac07aaf7552823eb6427762a76b276b804aead23f8a1b46ba68a11716b8165ac0825629b1a8c4266335ebd38033093dcab84af12cf462e0ca7b212d98805039f079cfd06976730b0aa7d633bd4e4de30ca8ae254a8b19d9a9f8ecfdd6f5dae033a666a83e68919a458eca6328aa634ba562e04f103daae46921f84a8b5a511ef21821acf102e95e508135046cc6425eb608054771e6b888ee8645f100a2c0bff30c82d4182ae3fe168eeab6e99379417874c5b531bcd8400c5157e0175aa4d4afec929a1612a19bf1949f9c92322c421272a050f4858050d17a9e7e0246368b4b82b162725209aa9008a5365316061715c28b81c39b8b84f25cca0dab06808c059b44efb8b3305f742adaa454469097c13b0739109832cb0978a2b8e0f472a9fd12cf65a6c415a37070ae87a61572d12894317c816dddc7b91f0f9572de57f808890c34a63a79b4639874f293619621745ac721d07b9b182f188127d98b45132c470eed2cd19b0b63484354189637f556ec421c41208815601d002d7098a42f48be8587dbb292325fd087d5195cd427979a1203c612292a14456,
  0x4f8074db7d5afd379886537cfc456024b1d41d573a60be319aaa87770705facea7ea53c0060d83dab5c8ee27a5b3c6d589233c360a8abbe6e9a139513269f928a593e06920db2ce1a16a4720045d0ab05da3c3b50cda02bf0d5393de6b6de6927844c9c6878a066034c79a8ebbcab41c720d09f744b2bea6c4907b5845ca81e3e4d93999cb81a7b37cd8cdcf31bfa8b6de2f56a4471b97f80d30edbd464252591ef5fffaa2f75a6d23d1557fe7e5496459f7af6745a0b68b46511cc1d9664b740d92fcdab5276e8afa6e72631dcfd0344d59720635c59d66318e31c27ce40856eadc6efd93e56a9b8129050a41e699a914e6d4710c48aa630aa3722c1295b12fc0ab811525907e223df603acb4003acb35acce08c9ae12b558e5f5730daf26c08f28349da20bf814df38dce7c3f4e74c958d95f77136c9d974b2cef0a90693f14278615854a279948993a4cf882f86afc9aa7b6d25c9115d72928e7a1a1c73f34e2b3b0a2bb3c433f15d8cf1bfceca544eef2237e4b476c1b4eada3190542c76348cbc00a6a1b83ed671535843fe913757eb58c9c6fc4a84a62e9119261233aa9be65159b652ecffc2d057b3ff0812445a0b82efac6e33d2a5d1b1332694b7a54ecd2c6289ed503e52280578801745a98bd7cdf739421d308c618b1c43a981c59a1aafd5c3ec4b41c701521426c2150f62c208384589d6fa9fdeb3ada93c584d2e6c36d654ac2f43d87753ed8acff9d0ce505f460b4f0019fdf38446154a428a18a7c5f228b6b59920ee56209198463d1893ca369686d1f0c359928b91fa5c823a9e509a3aa29ec290b48d427d3a3e6b7eb59e5a37c1399c9151dbe23ca55cc9,
  0x9708266950837246b3030b6cbc97297a74eab78455659b04b81e1098f459e0d72842ecc31263591e35572d61a4090326a288beb641ad8ce215628f287fd02a6eb9905616bc2990d43e71b9a836148b4c04e61cab58ea840efe7dc18d0a7ffe069e607cc9af72c77a5453d559934fb06bd53a7361ed08aa1acf81ef73ffead3e7077f0315d835d050bd0d13db142266cee2756fcdfe18f1061c8d625681963b8045d68b68221aa8ef5b216173741514923c57891bb2cb4ebc4e41a4f23628938da34a1a9cb812a977833c6e1cab79430a23aef12ae0b8ced1c7c7f50af841c6283649cba83565d3645c8b8d10a8b6701d34cc048169328575ec06e9e832680108a6877f482a982a7b8e2b2bb3250214171f8d41b987f33ea0ce1184354d8e25930b591fb3cf5dc270af09e42424aadf2d7afac1008dce5b5334a15bbc8ac28522b1d71a2c85f207242b64b69f512a2e6080e8de68e27e29f1150f85214783d3375808b451e7abd2dc4b1ffa32be3ea3a10ef619e618791e08a3b8836f98c2034312884d3ba1f4b634a2dfd4a36880951fbcd152526b16bb5ce3aa835064eb15b1f4cb0c667624104ce330777ac9f52dbbe6ada434e69bf8a90a46451897d5d02d8d527ba37732160e06f28be9c05086ad8958a1100b44caf473ebef48fd2629cda3aaaa3541a0e2f76c0302c3d952a8a44cdda60538ace6437ba236c5e472105e00123a2fd3fe4dd420e491e7543e7edb1c8256c19289a5cc8ca0d0a862b33c2d0644d7bd2230336f5b49b06d0e28c99ad295aa3e72e222c810d597051416b215659f5354f2a4408cc6046524a8a060a623a49cb8027fc1847f6602934f8d12f5,
  0xa4c5f60cd9f420396b2b07145634c3a5dac0812d2461768258de1cdd45e94871ba559270c69c01df50ec4959ef852d4af92825d3437eebb9b7605ac783cc8295d9a2984040ab4390ca5a8bfe7cc1f2c4c83e5ba19b7948e559df0630c8386c4a1bc1c8b82fb90a5c47151e16411777f33e8083ecf44f56bc05579fd328a06de61cf313f4d7452d94b74c0336ba75da17b66db89a93a3144119cae4096a1cda4a476989740e72810b1261806f50535a0893b0a1714689c317b30f45822fc7a3edd609b62a0c09332a6d9ec0884ffb30a9949aedb16b86625fcd28d53d4306268dc7f450b7a86a0806793e3b0ee6f1b13d45625cef61a9c32065b4832287f0b1fe879c4c40f7121e20896aae86138205756cd83c1acb3f2a6c0fd4a5309b34fff1b1ea72ec133a591f8aad3956749d2724673de4752c969221e2a0291e7c0a693bec7cb152e5d11682173135f1515650106e221dca5a4d86b3463fad7a382530660b0afe7ddacc68bb201cfe1342486e7d49108134a663131d7e9297ee3122eb76d4018e443aa27a191880282873ba62638da690114d9a38faeb31f106411b5f099576140c84f30691dfab0db04d8e12a463fe1bb8733c2fc29e58e13c9e16f9a6c70e02ca884311158ce30c10f68014b06e4a7c870ac55859dd73d4afbe669479eea1ca4c48f19f1b44ca277a93a99c8ee71aba1a13049ce88d54696e41bba1c6e355e9aee5497f8480043051428083d35848fc242da1561b29f464297a992184d855e00393249dab0508a45e3c658aa8a1bc38be0f96e1e11b499fe56f4140063b336d07b54936cf8b62581c985c2fd406896ec4b6eda2296666e6cc3733701b,
  0x7f4394a54e2fc5ab1258a3e1022e5ada7ac6dc95c72d173017dda617226e524cb36cc4a04c517893443ddd62fe80adb61a493bfc9e97ea0d1d0c6bb1e4c80e104548c7905ea5fb801260bb63adf0c84376a657bc5703ec4688306b2fa106664b280c18be816d06a947b8ca89fde6578487f14e25c584d6b833c81662e8951a0d8d7110742b67f7d4d45ac6cfb543193d3491bed6a5a21fe92ab0e95f1c95822d7b566f6f42c211dcd38e6869025100151ba68bc305641abd765f1c79aca6281a01a07a6e66136db0538c7d08eac54431d5007466e60281623d8d84c0aaccbf9c372416349c41e89e49fc092996e2450acea25cd0a29588a0986ed7f5b6be8e5427946c97ffa4245901da43c940bf367918bc92d26bd6a3a98bda817858266f90a0727c45188d297788077c23f6c1a3c68d90eac348bd0da415f158a744eed52f3bd38369ecf589b044a4937245fa49446ba467dc50fa085d43d351cfd90615e458272ad1d112cc2469402acdae4d409c468ea2f9ab3882d8bd98e9fc3d1368cd882ee0185978863d4fbaab6983eb846816c008f125e79a4c9b3163569692b654f7967e17257b3d564d08f203154c8e9916c7915b0514558caa44bad6a7b70a48be7431a2fc582763165ae68736c9fecfd2a044f0370cddb1893f831060cda92cf0b7be40d364dc64d6a1e5c1c7fa5670a85c3c876a1ee62a37667e54ccf36aac442c285317b488233aba538bda43902cd3654dd23d7960435155b120099931651c482866e8b57e33d9aa0334f7b52b6072d900395f2c214c61c62ed011a1c84d3a891c22fff612e408eea078bf2f3513cd0836153d5f1a42bc268291eca9ef5e,
  0x951f716c8eb15034bc17dc62b0c29c6a08e07b3b0192f68089bba780d9813a3339a7e35933f1885fe9633244e52f5cea83cf135aa2b699d30e384cc31bc829f683f55057515d8b247c4228b53de6cb8ab0686f8fd86a6e40584e63e5ba8e6a5ce3342481847342eea21e50aa722573919f724f5e61cc5a0588b28f3ae08e3b6a099c7cbea83937abf842c0ce355efa3ce8018b03e6511c883b014d9670472223f37153466edad6ae62e7344e296e8980fbb59564391a66412164f0fa7437641461eabeb1a2cb26c208a9204bcaa5fae34e9594ac9d8e308682fb9b21d36469613d3acdda47361586bdb1dea821317f493cdfd49b1361d71bdac62ee43b30a345306962f30d0a4674f5dd2277afe70aa7d5485d90a1930c2f46cbcc8fef28d267da6976131a2572b8ec0e552b430bd3a84ce635b3fa0b6c3dbd587280f1c754e149e2924df0460fa6b207bb6cf61beb34a9a37101a4f49e47eed6e227138579f295fb3684c72ed5459f551b697b82b6402f7f723c8a037c955fd869c48fda6cb8e1597803f66a062245afce14a1622b8ab6a32162aab98b131139cd5ced616f400f9348918fbefc0f25bfbc88471111cc424721848b3b10cfab7e5eebcc1b45f0c93a42219335575f4112a061087d3b4847d9eff6bc5b0cc3fd6c78ab140d386c16cab05142a9d64acca91f6cea578e5ca9c3992e0535c4b84ff0ddaf1bb233c8fc9117c4a580a671581224e40efa3609f7b810718deca1170e03ee937875d32487c110aa5b097077c4078a8d7f6c19530177021f1f195e21ba939d2f5387060ac5ce2aa516506ae686a7bb63a39b2007c42a690197da904760c25a8bea2b1780,
  0x8304e4c9d4af19b99849b5cc9bea06a22c31dba6bfd3ebb9d620417fb5c12354768140005a8206e30fe8642621267db557249704479e2144816c5c07f2f1cb404a8c213cfab424482960504a22a34375d5a3ea0a4c083862f797e8f3f50dca1548850469a2c386c6e520a9199928db1039b78af932c555764a390832300a9b8f67a8aad1b183f6366f884914cef9956ff2f948e9c2a2286aab84d43e9c015888e15403943e5ec1a684a912081dee9d3212c92434983a66920cd768e1d2264e41e56e0d28188f8d56065f5dac0e93136a753dbe15250c174401abd4b35d3f20d72bc2e5df17b3a3a7f1586b4aa4c67b881ec6680b8c414791b1c25ec5db08221452063d27c96152b3979803ce508f045fb4ac99d529f83d3fa25a49e004aaf6cdde04901cc5709498f894bec0c02bbb9e5f952a3f481c5b4cf8c3e750e54ea1642134d18974aaf0364c641325b0d93ab00e8d0115984c7001cabfc4230c87681851cccc9886c3b03092532c7374966006c99487c6800478281ab9f25c46df2fe1d17732d24553c93230225e14606dc84d0605c919c6f230a254acf8d80548ee99e4486473738bd441c9532494d2144ac7867a31c97a982ecd5f6c0942aaffc44c56f436ab23bab2185ad9159fb0758ac4e623f7d02ab949b8c90c964396c3e884a49ab771820c2ea121c60b7014b8ad06a00094f3834059b948a694ff251b655fbd454455af31818ca05095a2f0a00059ffe2ceb737f04459c0e10026f4647c0f640fd6e7da7fa07e54e78a1aa4a53989a35bbe9c0d9b35b2bcc834e76a4ec00fd3d967e5124e1988dd80c94e6453d28164cdf7fd0e78eb11aea02351ad835541,
  0xa0f56be198c8889dd498fba832eb04d33a28ed4fd22f444587f8acb726a63e635096300156050f6126fef0ccf0a8a5c3f7232f554812bbe4998d23d1df3856bfd96dd918f40c7dd3ec0a84e9975547fd356503d0d0964766a3c90c3779f5bb3dca4b247c26bd9df0eaf5defe686475d47b054fca165feebe360a1abaa0912980ec8114effe595bb1ef6e42fd0513d0c266d7bd183a3492928661e70b9118ba520077e71a24d58fa691560a0f1e272a3a0a0d3456b786d62db893d350ee6990b420ecd1f5f4c17772bd4d040e1295091b6c75c810830231aa8363794188effbcc7c64aac595d1f3793d2647c12837b8aebbc28b54b4cb933ec1001348d4d548bb057d1f0ad7d4a7fcca9e1f4ae646792f1e14dcfaf9da3c4016e26c3c3b146502aa0577e8b970d1e66aed2402b934eff87a2d0066241b4b1aff20dd50cc6021b654f93405754e3858a2450b3265155e6df399bdeb3a5a71c5f386e5709010d24731f865162067234322a7236de8316448afe77146303bf0289464072937f42b1f846c31cf5bc0138ea3156103eaf91d18801415317f9b9f2b5777009a4f6853f9e6ae46982877e923ebacdc52aeea92ad6868217850a9aee9bb314bd83565794ab13656d7cf9d18743be5f34eb2412911b0e09b80b5e34d8ca911117f6ba59e0defc98580994b963a8b615824452c449829b07e46f3a688195a44a9935a51cc5d5e3b9d0071757f2f0896031157256d4f5f0407519cd562bcd99a00a0dba711265a821df038c08a4435912725831c957b70a356d264d5028c4e2d06cd1558e1cbe9c861c94a187a77643ee43254b03d459a303d23d77aa9d11761494f9cc1041e,
  0x34b0d139a156e7ab3a1461e0f9bf65dc31cf2739338320999a048fc6868d52aad9d5c5c51aac75ea8516858e403e540b0d1826e3d08251e97b1f8c674ee128c1246ea626c2465e434b4a519953ba0a988289eb3de7a14dfb22016915d3f32f28db88d61802f104e268ac906227d9b55884b75567b65a288e129718128d2c82140d0ffd99e45d34b386819773942ce32932dc4c8657b4bb16570fe30568fa89b9bb9117d62f028f12eb71e380d4e526188d1121d9f4406503bb01a39c370744df42f1a6ba5752ef0978aefc08485c7297884d91899db8247e989ae818fee4d0a3b9db3c3c92422553da7bc83aa4845c26c583404d14d93a57e421faf97531062f66640cb1c981b1080ca91755adb28da3ff8b70f82eb2202a8fb422465a3a522ddf5a0975ad67c7608b62181c6fba184d522fe6d27914134805da6008991e24c1b9e12b52ffcb5d39ae68c7121b016a618620da68a1042f1bb2310500c1bde5f3f4a2138049d0239dc1465bc7c5753c9db8e13a14a86063675e78ade592b3300219b051218e579790830c6b7f6bf70f195887f4b51d76cbcd2a77881aed26be7a9a6ca061860ca81485054508e67abe68ec79e461bb4869e99dd1c042a1c36b0c4e8c25188a48c269366d48b5a6b66a3e31b9764809a60e0afc19f54479e655657e7ca6de35d7402350e6cbe431b94ea564da11b6d936efb0436c072f810d89b8b677c82f8e1aa4841a5b23379486ac256c0d15f5206520465945d34644603d8932d0187edc39ef75d8ca60791e123b26105f24dfa5a4b2ccbed6afb5d51a82a4dc8bb0116c25383e41dcf80eb4826804216a60d9880078bbdf472b469a1340bd,
  0x2ff251fdbc0ec290c703f57f52ba019ada67920c6bd322d662b8afa1eaf10713b65b4f6a843f724f110c08222f127f0abb5a279c0ebc800fe9006380d8d1cf6702f41633944e7c67daa11a741a56c5491e30ecb7a537ffacfd9b0a1f899c16017761e7d59bb416b4c8173f5c6e1009e995241f5f6c3f944d478b5d39e155471f512a61112f8eb7b4badc9e4451f17b07daf8b55cb048e6ed7c392ea9acb83c9efac10db05efe01771bbbcc9c9ca70f5cdee181a55450b33650e14a1ceeb20209749065124f938ff5d37a9df9cf21325a1b38c5661f9900293b1b5a321b38d06150844de039e247f636acebb058d897e945fa015febcdbc7c66a2c8b5aef9031bf4f2fee83ce34648917e073d6ba2d99dd6d2ca2211b24fc665767b86b41ac930db1663db494c78a72a3b5fa2a893c8a085e904c8885e4c111b88ddb55f4f5958832bc5819685e185f0bd2d09a2d5fd29a4293d5b4263736882264a6641b6df60c8aa447b63c8fa69c43e7990ab92710d2546419ce2005c13b53965db42d304dd49f893a7a3f93a730ad295a5c1f0ee91158d9f11af809a3d607396014706f1b8a36c986d0d3a344dd644c8f4b752460067564558b4124d632c5027c41dd4c0efd2eedac6e06a12e37ef5c054328170aacec56ad53cff80c89a3bb39610a967e67918cc3675d8be057a25269c915b6e79872b7e7fa00c686aabe8e1adc6698bb7f61d74075028c3f130da29badce97b17df2c9494ad4d4d416aa7a2a4d612a924d0a80b64191d5f54712a4dc23593c126d94062b46449e4e0328852cda3189a08a028bb77147477c8e29af919878e38557f4e489dbd0321e148ba8fa08d43d70a,
  0xc630d920057da8bee696dbe83b057be2c58cc181e502ad42a2b18ee58b9b0112a1fdd3c15b284028f8f6412fc4376537b06209a66effcff652773a0401874b4092177dad125e321b4c8d0ba4596edb3ae03b528fd29b168ffe3630ee25b7b010b555f2d5f9328481ac1cebe2241bc1c71085a6c00cb82870ac4b3c824906baa41afab4d3261f3b1668531364abb1377ecc1d8e8da7213927205882f586249bcddf3d99a427d4040aaf183361664fd241803352273729313d5de14d44325a8bba89fd54396588d29ac2a3b240d51952ab7b291442a7dc4cb32c97542ae76f92032a35efda59b2374599a8ab6577160d917ae67a001f2fb2e5986bf1aa14cd69b2279852f9e52dc02a5730fb5a22d7d910181dddaa1ba118006273381921b73a9dcf43547ca53b37f7463e256c1acc38e63af001c226ed7b34d78bb84f5b1971e4340212320c9e25ca1fbb714e4c088e193dece33d08f3654a3cf62c70c961e117984ae88eb79ec7174910015c90a1ae50de6f162bf37589ac45408f999621182ac6b7ea9c755577f44dede6bb599cc929ef4dd56b6f5992b838ebd1d8bdc7684e53e59adcff87267325764627cee6e780f46a068eeb1972d467560993767f82322bc5810d30d2ab9042345d318abeb3f852a34dc2e82997b2b1839917aae49a59f4f004d69eb2537155a9a1406488138b4b0583fbe2ba628d326d9f5d48a19fbdb563b2108a9bd51ab456535ba38625ed2cd3e7272697153ede94d8d032010724bf34f8f4884f683750aa408b99f3d3e87d8dd2cb50a7d33eea517bbd0eebc533cbd3982e8d0180baa8504cb0a148048d1f8cc4c973d26c9b0f95dc3854c0fe4,
  0x7d8364ab6e6a82c9d154ec643f6b1a733580f876b2e5e18decb38dbfe902e06e19978a31a5c520bcf5a2357f3e07d2902364ff1117f6a53cfc384c48842837cc8602e160f0b30ee83db353e48c6e4f4104f5b9851bf435a225c4146791d47f8dbe41c488a7b2b18814e3f0ab6c131218ede937cd2010dd60103e5494e5b6b5af53575b50b3621e320e6ec8f74e40f875d615da52e589f0937e3363ee6d18071312e50cfa37dde856caa92a496b4bcb8492c59bb25a2dcf0e5a2aee04d7052611e8835aab9729766616ee8abea24fdc32b282bdb1125181abbd3003ab4e056de631480df12dbda7404555c030857874ad417a8497d3e46c7532eaa8deb9be136a203d2ed1d140a4a3572b5e09a5cdf2588f0686c64370c35fe29159d74345a18881760a510ba47930ea319b079163951e06a90c96623de001db35bb78faa7a09a34907878be921d529a41c268236e647b2560f9d139b322a82235aa13d114cca101a2fd55803e5bf0826b557575ea042eabd213c00e10c9628ed405ab6f85736736bfd8bf8516403c9337d76244a1602e5103b06e3b6e4d66c0f43e5a89caa50901c485a6c452cc934ba4f9b833f32db8c57ae3eeff320ecfcd2634edc15caa36d6669a985cacb23fb2841551098e1e04a549f4493a5924f9da18d69d8c2564ca93d2d920c8c8c68aabab55930641502dad44142f90a6e101d5c0c0d69de1398a835f6fd365c1be8498b187ba570e41aa26410817a7c38a010e025551adc1ef6f11cd0c232b3dd41ce9c6fd668d5d110dd93b160a1c06f9f3c31775a823adea10a5842be084373d66cb7ca4557fa1662a1399a31fa33f960aa1238a1c2da9760d,
  0x7eb0874af491a939f8744a603b22058be83a52921260f9ed3c602980ca4412d12a0dbadb9a410a1bef68b49900ab57c46fa134a9d6bdd89cb8227f47ebf03923b3712766511da382ce3a6d85211dc2a3d558a99914539f625635aaf4e1fba43e1df2100df08f24595018368243883021997d3737f0fecc4ec48265f9d1b8bf2e8ef26a67273c0987fde57164b10490e55c7a21880fd95b4a07208dbe5861ce83f3177d98eaefcd37d944176190c24a88c24ed5f201b6a2d10b4961e944249a7124ebd5689cc03737543c1070070ca90c97a48c01779deeb729eaf34906c8c09e6dab9a4c64e1658701b0a226fffa91f28ef8a76753b1075d5326c938836c3b7b266edf3b78116853e7978ba0828c1e428e080f52d91ee5a3dabbf3ba618af32ca4b8153d9268c195db4e8558c8386f9f3568f1282cd2660bea957c18230bdbbe6a54892eba0867089b1796d83036f75125a17478331a76b0c6793d22f71d9bd066a861761706b0aac15dd48c0c50c4941d01fb15540c858e16a384fd9b63c7e33d887113cd1aeeb963dc203a69d00b85d2c1a3a6b7fba08c86404ea09496efdc4ca73b8535c8c0647613c141f4640219507c0c049d8d9aa6c23de3074a22a0b1c0ba7ae1dfe8b8e546631337125c83cbfac6308ac4584cc609904454958cd3e907250ff7178ec63c398cab82b3e149620ab156481040d4ca37aada1b55626d535039e250c0612c028d37f514f72772a84da8537e78a0b56cb0725137fb34932eb1619515a8e1abadba0ffc2e025454c57b1e592c8d2bd0a3b05f20fc0056eac4a31df100401163a8e1aa44e3511f4ee1d9dcd27fc62db8580ea7cbc356dc4263,
  0xb0354e58117db02ee2e95f9203ec619ff56470ac4cf06b2e10f60edd67d37b6646e4d32039457d71a95b544a97a67406662124d9df10b8da5553410ab31a2dcabc2ee335c00fe02c1b30b3df4c8d43b0ce0614508228080ef6e1c88f7896ce089f6d632489528a5c66afe941a223fb301caa04ca2cc148f4edaaa261eb5336d814b219ae77b36d61bbf91e9c546d6ae4a4b47822cfba6e4d56a5ed9409c4c334a65373c29078ca72118d0985a11107d0dad33992e9a88423f0d149540acb5c584fca5a0114061eca96aae23508b1b8b5f44926213d0e479d58f1105b2a39bec22d79b58937364584243b5e4fa7f02fff3687c63f6d8f6b4a062c0a7e99e6d84b841e1021af89c19ada7459b06ef2424c4f52cf680dd4ee2b5f6caa435f8481e869b03b4b8b4d1120d31676d6f030b1406e02af3a65b0a7a531b22772d607a947a572389e0e8b304a266d2308a7e926624f00449a4bfaa5660fb77aaede08d736b87d495c0cda1504bd36dca67e9c29030d6748e56eb949e38903d100507bb2d961222cc4d852dff49d0d8e0cd9084c2b856e9bb507ecd104a912de8b846978fc0bcb63bb82ccfcd0d10cdbc7cc7cdd47d0e315988d78d6cdaab42a33aade53eef72ce6cd0771eb245fe4c0b80a221b87ee12f07295c869e5825aa26de9a8bb4173315357d9d44004b528c94407e6a1a3c955de0c642f41b3ae02ff39c2e7110c448557cd176df3153d5371a702aa3c03963d05662507134216a5cb0283e6bcd14c5a977d78cd640f99a8a6fda8040b2d88143b4f4a0300e1e8993c3e8d80813681bc523a240b600306ebfd08344b33b53dd18dce9430896f3d6185c26fe4f50c,
  0xbc44769f6be16268449006137988dfd5472c5566ea718194dec1a5e269dee18e55066a4f15f894b93b93c58508e026682d62cd8a19021101946aae01295b838c97b17b708ab27415d1515f8323a2c8aa9444f450ab7b0f50b16d7c8757122469312a6a9848db9eb3a5ad1436496ed1242048476058ffa22fba40355b33a52f31a107a1edb027730baa8cfb4bb19759d98790bce34319eba6564c8df4166b0b79100820e664d22e96a67db99b6d0b15cc8120fbf274c6aee64590afa8a739ec0b0ee624302096c878d1d170f87146cfef272e4a068490390bdca47d56e06dea0a0a21cc9b16e9519e56628bea1c05e40648ca798ab69ee602d75a75e5fd24b52355c7689539e08a5122c5dc46ed1b45ef008ae50f71b638d891cfae2faa12cab751a5c7e19fde097633dff653ff236936042a45f4c8d7a8b8097ac6cd19a217e9a6f3e6093e0b6a0fe5a4d3211fbe8ebac2483c0cedf1bd564c8f1d41c9f3978aea24e1fd54debefdc1bde744eb8f4080fbbd05ecf5b582bdba8a2cf081a480e545a3ecbc0aa779d061f99c592f6582d558e9e88923e0e6303f69cdf2ee9df858b989f876e23388718a0bbd321d0eab5c8b912a14026df729214dadb4dece05eeaaa5881418bedb27b3122bbe50b7081a7e59f84b765cb3e5ac3e822524c2716313f20f3b9d3dd223289e161783c6f58764d288396b404914f30188d4bb232293ca2cc8317101511309d91759c756fd648f35fbe3831f04aad6d75147b83acdb4efe93e84d510134b0ab449ab438c4e892f984876b8ea0b511ba1ff832fce28963a076a945781ba241b923697003f4ae3e11ef6cbe73b340632b671f1cc5974b,
  0x6231738af63fae279943d1030f780530508cf899be4719347fb390ab56e65113bb8489b171c15a71acb5e46f5723f7568c54bf7b6163a9803f9597e7421c7802cc012520e1665e40ac75457468c06ed5547cf02e0f244089062f5237c064ad133110849e3d429ef281b122531466dbbc5b596f4b232d1634974502386d3d01354eca5149bf99fa357e405e1ca2f226817d3f566070fbfc28a01355aa90f027871ed67cd08392128c396c3c4870ea1402530a0ea08115c102e5115112593fa02b811a3e71308c6c75652f0fbd0b2609550b0da6236c74153ead44ba5d10a310d0f8f97c08473d10ec7678c285dd06d9d04a4fd7f0e4cb7e8d38b5bd1c5a369781a93588c9478b9394601977a62b8e90986704ae84e3040d08eb17e206c430672a490416f80aff25797613c31251dd6ba7826228f9f5f20fa83e82667f4655aa87c0d1c11f394e01009d9913983af08266c680278ba7e13352c31a52678641a342696137e14138c0f6b283f0220b9172bc158a8a5bbd08fb23aa59991594290760b2416580f8aaa3055d9e413f8944900ad9f1ce1e13509ce311ea72cdc14775717c1016336ef148354fa036c5ccaf253b6c0ba4ec1f8f740eec3a225bc3358004033ad88340d90ef04d936c86d63012182ae7e4bc9fc1d984f407a61b12688c2e6c0a28ba4273d60ae8c907a56e4d8f2fa5fc3603e7373081430a46498d8b13370538028231e9e9bc08bee4a348a4390a192d9504aab72d35969cb0125463441cc40c038f683d865cd8c513e58f77963324e1b748144ae078724952e10f23920f9006f252e8572d81e6b9bcd95d1a9b6c61310f618a410387a620134cc5d14b6e,
  0x4e4ccc20c68f66221d66db9c577bc2a9999c65ad21a559d494e629cf85d1205ae616455d90d0153be31ee68f01bf98b1e8340c7aeb8da818992447826fe180c31865d4a6a88390886df86fed2b8cd220a8f21f095b2447cab1d74eaa02f899830e83bbea52ac551fd6e1213b15249bd9f28f58a78fda890efb2764559d30161c058f5c00948bb9a0f3c4cdda28747ae96cf4a3862c58c3012e8ed40592575281e6e5bae73b76e3e81362ffaab3037ba63a362928a41fef57849c3d54889c76c2b37578926c316247e8dc48f210af9969eb771420180e14031ded16537adae8a23805232a11a548ea8d506ec1d64274343a63a3e42bcc8434e808c14aae1e14c693bdac611314774102ef6cba710820119e1d16f112300e7f0da234b78899e8d31f8d8c82b3c21493376686523184a2255fdc520e15bf815739d8ba9c339185655cafc61f77ad20421c8f07f967e8b153d183acf234553f6a0395ec10e1bb58660b34d2fec3787c3a391e8e61644a141d43fb16b928beb208350d420803b8e496a0360e1408e866baacf51a37244d81435094e7b0bb7491b649d8f4734c87e7998e6a3b516da6f8479fa53d278904485796757b3fe5370ee6104122e1068f68d42e2e56a955241028149cf525402ae7ce85a5f9dc62a564a48d7658513c92bd14d077ba417234fef3145153e336c48d2b2e27842ab1ce3391ad01527ecd2af0af09398b253865800906bdc8cd9e1ad196e7ca797f0b69c85d7cf2210ab5e2cecf24b556af43486aabc443c8a1376358c8422019554c45d5b982b64a786d8684dddb2d8e97479cb86402449335be58fb8d982d5414a3a31415155874510af08dd1,
  0x89b00c6860a7afbcd86556bb44be0a37c2b4b5843aead08a01c995049457925c739c297af605a66fcb0f7cd171049117df0ec69dc16a13364e056daa0da243c841a6377200a68425810149370741815714cdc2c454c2563f5532cbcd1a690c85026e0d0a24e23dd67addc6ce6f0bd9646f7770c62c460663be1be1381af330b7166d11228587d6d25a3e10034c25a469e6930b47a664a6b727682c957d3e22ae3ff75be8108bdabc2b587c28f750836a2d2027f9445f170db00cec51d60b6800ea8ab8498e02a8f8346898396c78f2f62a9d9daf872cdb1ab4a3e3c02eb9848d9d5159165667315dac88024f57f0263f330297fed3e9274c0d002d1c5233bb22339bdc9641db41d3bb206a1e103de026ac95a910ba88e241422fad25b8069fa02c19f0b195b1b0968e2016a32af097e429ebd430e8e79825a5aa65e6b1f49c86899a18427fca638c055d92cbc158db28e48efa08fdb3266c0513a213d22ab7e90e80156f980d4a3fa25420333e2955f5a295648f488ef8c6c5bc538c05994b3cf2c75ba566924b7e408f2c9ed28501a42de08b4cbd353cbf1677b08d68dee93b45e60646402ad5294b2fc392e73a77f3d5fd345f61b109c04fc236e99c8f56d12eae3b0e7af4edda980c14f5766ff7b4452b20832a4aea3f8b399465612f11285b84a152a266412f1e53c32436aa33a3003bf454be543ff87f5d5e6e61903c38324871760d3da6d522913540634ad0c023e3278a82f7f3771c899cc1a83461d5361592dbe337619fe3c1b8b4a097d11b5a2e26eeda866f9b0c70773a01ae7a4e533f3b426cb93f6ce56543e96969040ce4d150d64ab4768eca302adf78519751,
  0x3ddc851bb9c1b99448b4679cc75ad98ac45b8d10a0076381bd1598a3149b1a627f04e3e01fb6665627fa5d0485a3a3e839b0bf0e2119f4190d868b73e1d6326f99285a3c824965ac880568a55af707e579bba4ad1160829542555b6b3a445b1fe82f154eb7d683ac9708809e79d773e15f525c4766643d9cf03292238f2eb825c527c0ba14a954a52d2aa83d468d8892612cab140d3b94665e0bb48b556ab7935fc897fd549980e36c5597289751d6d0263d2e7c8678d86d2f9201b4557f6711e7b8fa248c88bf452b4e143d02270386fb0a1e25054554b1c9e5997b101472596c52e3c811f793ed7d0fa9b7ec23bb1d21e916d9abdd6068cd413e14938b495687593aa8b8eb5ee4f22147e7f3bcfa0938306e6020d8afc745a582cbe7a422ca63981cc1898624be1e03c92560a376b8212260eaddb28c185367ffa2308b89421d81d44268afd29d992bbcb1f85ce066b6c5c191093b247075b2929ffe9c85620af641745bd28478a13e88416ef6bf731b6509ac7478bbec55f896d783b7d56cfa16f02e4ca73ec81d5e8db79172c81295f46c45de5841d0856d9a121e181a20b2cbaae388d98501f92475994c4ec0ea07ac411a9a37f2906e8003f633c352660467fb823d930be572bee8c2e2766159b241ad3501c209cc7012c454bca5ec29197dabaf1b32665d55e020e53c279485af0f4df42d1f38f231f0294be69b150a27a5c14d8f42165b510e7803d2c70f835e9493b1a7ea10dba05e5388b10af42ebb6fac5cebf07f841f06edf62cd050af84976e9ff5555af38612a68c70d47cf177aa5b374412dd5045f2f117e33cab323665d91c821f36b8d807b492ce2d0c2e,
  0x5129475965f3ec547d9b34d00612c552fd851e76c132de891937cd63d9094ea6c442fd68242b1ecb42ca6611639a2e61bfef5baee02462e43c2dfd4f3c70e13ba28ed26aca0f8265f7ab02aea509e12572b9c4c01d7603dc9dc7dcfba2e3e3b2e44f708a3057834a2864643a9f941b0ce911187a31f2c66f3f85f9089db94e9922b3289ecc39b8b40bd96d965058e89c58ebe5141688928539184b3aa549aa151a58b1a0cbd1eb566c55af243d6779358d7c1ee5b024ef00f98d705b6ab569c98e3228cabe4e9e599d8d47184372e50d3d8d124765ee2585b9c582e936150a133763ed39b1312251c0779e196b09c15847d055e441fb8b7cc2ac35f4085e9e52576eae1c010650c9d1228b80c8ec298830925f58d856b2f1836c78b79b40e5cefec4523c043c6723426ae0c9d0435f9a94f1ee46c08129167a049b42f098ac7e9a6d479741b20b9c7d2a085c50d544fdf7cdc829d79d729cac48c54c1cca51d06e7ad5164136eb0ddb5c38a1ac9d59323ed2740f7a12cf814ab18bf51f688f7b0dc43db03589f8d12da04bad3506788abe262831688b95c5ca7f245f1f9c1919526a5ffbf4be7c31fd09e37adf5561770ed1603b7f84d12e2da567c90788330ad8189804520c1d8b0e1573ce0dca31cb51d98e5c5df02c3df9532faa890e67dc7187a9d503d8a0ffdadb78a178ef20478ca35ddea24f83b3282af0cddaafcae7271e8e73ef9840c793e1d1bafa512e670a71e3ac5bc04fcc94428d44743378a2f4b85db08d61b243fef33b88dc4fa3e0222dccacfb5d63ed591b403aaca6ac10401141f35995127c02d30b1efd73d796546a9a8827ecb49aae8b6ec4f7c265fd,
  0x971e6e4d2d571c21ef5a9965159a42e55a5e7a6db72257a68b551c9b85177965ea53b1d19319929a457faac07451f094baf1243c512f60660d8c286fc498558f89f45626f944cbea5018d58957a3282d107d2e8e3a39769212b9a92499c5cda26eabde85284899350086f325d45879698ccb684de59538af068f22c1fad47e0fc73bab36251d412f3e2457f24e5dc742a2362f130bc0c01a0b365033e5e457224914e88d397b925fa1b69b2745a61f743275a886fa861af5ed1f702564ff13bf29924e3dd69ed49aa7089d4a52b9d071a5a9d16d02c1cf13bc5c331bea6a281688f114252d2331d9607ee3cf31e265e42a6de89dd831d850e06034da739ab7d05a9cbe11189430c43d33659246e744a870d7e8f1723ef5aaa21c8922d26bd4efda34997ed70f738442e9870eba7bd92725448f659e6fe0cec62af0c3375bd2016008086d32a3741ccc0906c6738fbd12b8d65478883d5f8faae3f5f7c79716c265b2193406f2837c19a237453f10bc43d0b2035e365a04078ac4290b5e1feb6165b1aac20d310070b1e1dbb251fe7780e6484bc5561f9cf9e62b149005a0e4d1cf0b3d2355cd98ee26355e2abcfec0600f993823ae2ebfe6533aaf0ca8d80a6b22c8c3d2c7d4b1493942d2686db070a921d0c7dacd1c5178dbd0e634d2929a01047d08147a6570315b8b50ca65ea9df9ceb199dc0ab98462236e3d098f5b547d010fafc9cd7d1bf3b2b8b369b23aed53442d81bd184121598ebcdaab92f7d1927b74cc7cc0241c1aa94f12ace5a885f077a96e91c34cc99d7d86745b3318f681d82db6b465ea65650a42b3a66a8b0c40aa3d382a3477957746f6df434a702547,
  0xc1cee31ee7c9e27c42739c12efe4749249f513584a38d0e1bf7c40ed195c11f2a2594a2c5a59034b083792f18af5022fc6c945f152c7036b9a03ef4fab1b76657c0e45cea15a9641e8971d6773ce3abf5a5535805143644be1d8f164a627f40dcc9e21cfd81573ed77503644865b9ccbef8830bef86b4a451846ec7001761038d83c04c8b424be1b53ebe59d920519c0b285110da48028800a7a291e8f369d75735b5205312d8e6c142cf49dfaf9ed132d54396236d00408560dfb5765e5e23857548ea98b9e6a063195f9c110634fbb927001414e1dd1c365a0784951302d2b7c31bb36fc32542ec58d69de7c700850bd3064ef4084da0978158bd92904db31aebc8963edb6ff8b8663a276bc4e468ef2a48e6b3ef2c1581d7380fd16102829ecc8de094833a79d459bd6817a49d396e076327c283c2b708201b027eae57347414a85e1d68cad597da2202326ea2206c602e89a67c2eec44b1257263b44655a85ad99c113cc279af4317e47a42ba4348f008af1c9b75cbc73c955868d9d2f375f8a1c0b4a2dfe103f055519a136a51013251a1ac6fd8baf674c35f5c95bd056de504956cf070f62b99c779323eae49c83579dc3d4ca1c00dc428a1c2ff30b036bb5e4dd5483e00000024a33c918c1d60fa714b4ca1056ae0b90130b84a067c89b0c3688410f4192ae0ff2d4beb27c207a7b1c9d0b1f3e0058c2f360e25d94b1336f3a3b769509e4b51f480b91686daec71def379ec44b1982979569d828c00c6d595229a9cefa05e478b4ebd501e921282cea732c5ddb055635d6a892bcc4e4c27b087b7f0cd0a51cb124d6226900dba16b9052b3f48b146b42694679d7788,
  0x43e2914c1c9c0ed475a2092e0513ec0f433a0172b1e61e84938d25550a47d517fca25fb460d5b17bd00f8e2cfa48f4242ebe9e0324c550cbc916ec28b8dc7a80baa8481f8f3a79aae7db47a1b15b619bc9e90cb35cbafdcd41d68dde7c8ba246e51104f8121e229a8997a6f7abdc6d6a0b9f3d8e86e7c84a9aa0ba8a8dc6726b0f453c606974ccac404e167e94c934ea8214e5a00eb35c737a68816af4272d0c1368efcf5461ec90047ee4573d6e7c7880731cd5853ccb43e0d449021d669a90ab558c8f14485a96dcc294d1a3dee9a99197f4006c743b0ba32490f4c001994cddc29c8c226061829d02b8c44440304c0a62a6454d496b3d4265b621ab2405d730991282c61dad61c8d21126eafca8819f22a645fb00fb75667ab44e9ab3237537de69152e5ea98a64e1f691a99516931f4cc6533ebfface0ac171f345fe1eab820cb74a9a00313440c3b99a947b9e19ac4b946970df79cfb2985c224ab18379c48a4bc099e51d2ae6645294ba3150ffd754459e20b7301afc1afb30303bc3a46d070083b468d62f3705a6f10855b2530fa74116b215a56247ca321fbd4301bcec9724d22da4d1e0f0540a19e23c42b2a50e8ca2cf4ab07175e49bdaa6f5569a62494a5e6c0c2c689b47a48a3a51de2a0bb65b825468e0f9ba679424ead4e9c68552106f9b2aa1240767411c2bec63a50088e62b3680f468000b1f3e81b7fafbd362335088b27e23be8caaabfb3796d52d6120da7bc56fea0e85ce08310ab39aa140c7d329ccd271792a37d862a93ab0b1a84033b2c2d958385c53b2e7405c1fab822fd5443a750195e0ec7760a009a663b4394a2e84b35aeb0a4546c8c86c37,
  0x7ab1ebb29c1f314762468f5e1d0a2c3a98737a3dbeaacbfec5fc80001acb96f8f0a905e50bd9a42b2eb6f6ae302167b61cec50f24fe4ca4ef8a1c49495b60b87d684a3dcfd2e21851df0fa8a11c0218984d83dbb24b37e9b48b4a0b6bce0bd5b4ed0ab3009d0a773aaed0a8c1d98be0321107905823c56967c38aad045a34a854893237f247589877b5017898aadd5b18a528b80e964c68b676ba25002c4949af9da57655f441b0f803a28af5ca0fae5b81a8b7843ea7f38ad9c06620ed25155d139ee82a14ce0c71c6cd5b0e3db6a5d216a6da8fab820c62f7d0997cce4f5c557b42c5190d1829b05447d3e77e37da527ed17163007b86ec1f49cb85304595998745533c3816612cfb35f05139674100919c90a6b3b131202ca0134c0ab0f52ef9c45fe86f506c1495481e82f58649e62d60520810e5fb69e83d202837ee534849eac10cdc5c344918a384405cb36eff8e22e028a3c1181158e759c7a94c0117508989f07131aa772055394fc708c9153be1880284a118313fc7e6632ee08fc38e4f5052771fd3038008572d15ec210307255ed3953131deb016a36dec7cd8cc97c6abe54990490ceb25ff3156f34cd966e187a93955d87ddd4c3eca35a229b669761c4e0bd524e1c6100d8bacdf38e4db5859a3c3222e000958a055c629c9c5d3c0bdaf56524277f214a03dd79470228ffb91c98d240670d6aaa884e7aab72a040d60308402a3b2d5f628678a3cf6b0121e4633c8d01fbd8ddada340c2c0d2be44aa47acc55046f133ebed16e34bade107f4369cdfefa953dd98db02ac7660d8d414127e72e6ff8b64bb68371643ef0ade2dafc18980b590a8f49972c3093b,
  0x696241344429b13768717c7289d55cd0da95ba6a1be48f0459c69a26f99ddc1a5e570b082e258dd3e3795a7b05014cd4da59660bd2d2225fe29095906f0611aab4cfd24c542f1b1c25c88724738b81c8d057013671e1f95a6e920415b0dd06591e601df928b6b57d58b431156c2a5f438d67014c6400c92c04110a78c612bb1e5a498c8b878370e6535a243fba4ae0a1767d85e12e58ff3715550ab04c2588a8d462eb2940acd2131157c62ca994f196888c280e549f568da7450efc2be5935a27bc1a98f1353d900df278205ede84176e5033e1ccaeb5b5562a3a1e04cdd5248d1450467dffc321253e9c395836ffe882ab10206a39f62ef57099208f4223dd8247e4920802aa707ff23552cd9ec9b4c5316eb016520cfeebc5091a9d669a95d56442459da4e6b96c9f7f556fbb65549b1e262949fa61c0f8f340ec66568521bb2aa888e4116e0904a00f99a1f52cdbb56234f321dc7008af3be6c8c5d84ae4d62f5953e59291a440323aa542f8c225b93d9a106c5e1b64f6ec883c2a41a0ee8d73d89b0be183be71266898c868296123627e2a0d438635130ecb234d49163109867b4992a5e8e6de98f85a66f50e94c81f0a568b62e4c0dfa1bdc84bf768db229adde4fa5cc6eb6d130210e840ae82968511956498517c9ad431ac5b93141dda4a90a78a5f6ea23cc4797bf7cc1cd36263f9b70a1ba0d9e37aed5ec5c81bee175547a2899c8e3bc771e648f6da2488d6ec3b1d7b8eac546590ba4a6b43041c6463a47244f1b11e06c5c4a63b60b3c46114a8308ed2e870709032deebf34963dc98b5b1495245d3e1cb68865eb3348f972d9fa79d44a7fec108e79fb720fea8,
  0x207144aa0ca39dd89a41a24f53580f490295273d84c43e85b300390b2845b954eb81f2f829b05e2d442dc9af7ec13b4b22b47ceb6b3978c9de4f474a09c9eada2940111d0e6774156e62ddf3250224e779a93dbafad445fea190d21c3a88b07049f0201cede936e888474e23d408ba0c42ff7bdd300f2177b7a07f902ed95b118b21abe5c73d11a0917a5ede09b093c62f1e37de38c1d9bf04ec660652a4460b56d4fc7cf3481803b2b6a298b948f52abd21895af4528e499d6b110814701a7d0a0590f39b29b352c1ff18ae106c7a402c412e323e11dbf8c7ca72860226ed4b7b086e2922bd0e9a75c3c3414e5381c06379a76674bfda8162cb0d5c19d4b15df348ed0cc547ea54df1d0b62adb4fd51a8b60f04d0eb1c0925c248041e60fe35c36082c08198b9c2cd0da9c97362e49d45171435ce05678eea150970dc15621ca3bf3967d68db84d971e2e23c5961e3f4e9063793f5c251da655e1ea3c91d3e12e283722429852559512055446482f8a52bff48ec12829c041155e415d7a4b73429cd6937f83030b2b564985c15b948c9645c390e15e95c448743eec6590047aec590dea02077d79ff236e20f50e34fd810ac2755669d614cfe4216b209151378b2a17de441a5cce2cc7d5c45573240113a08a1a1dfa1a7703a5852c17cb50210706cdd017cd3c69a1d13dd1aa6f7508e0d0e5bd0b447d1a9cfa7a08e8751a680f53e7cd50ece393d0adb314da16e81742817499319c059dc66dd5aed962f06201f4018e056ff300caef7ea9f54557fb37ed1aa63f0406c24bde067ee421be1670b0f1b946729f415149e0af9b0f5bb051256dcca97fa3e7d65b001636781b35,
  0x85460bcedc0d4a51275a6a2d66bc0ddf3a0fa5ae3343428e573d90eea6b8a640ac9efc43b42a40e52b8765009c2b77b96c2e2cc913d33855638d04f598cde9813954280aa27b3891ee84a5524fc7636085cd6a003ae3994f5129c9a2499070176e45a1e53d224b0a2b199b645ce41e31a9e5a5318480c09a2e4ab1e701de1fa2a879bb030a28f9e4682c00c62b10f805f6b19485de0b3f2861cef65ec9e18a388eb868243e2aa574904f6d093f6ffa24e14bc80c49812c3439d41d401f80808065a81dd72f29e8807713004952313309310f63cd3eb1edb303b1f6759926afa52bfd406c0c86859cb29b3dcde59aa588d68e1c6663b1c7497be2e025812a1af1f851d2b03ec17d9123d04307017b4574b1030bc3a4c55cc9db4e1aa1fc3602e4294c4daf30e120a60805dde00551cd715b0aa7f8c26fd9a674305ad44ab6585391a6282a8593b2385bb225eca75cf8b7462b6141c4b9337024543882e6144fd2ea630a95661ee23abaafaf05cee0fd14a4ec31d1ce9fa8e3ae64ab9e1e102e87c93d369177e2455465b99a20da51842e81b46e21a60a585bd45b3493de1324d2ccfd14e98928b0a61fa67975d6b08550262d61d118234f4082bda79a9004f92e333c4fa8a2c171db25d82a9b4263d319e681167cd3185407aa20b85f7c26f629eac50c61237046902690c49883fc83f6abcc65a79634848a53dc76dd47ac83b98151bbc94aa0d2e02dfd06670a11b8051ef295564f31127c0cad5c13b7b7247e69548c1852d01a0c338375f55b992a1691f1d8ce350376c422d95e49475a8df96a0156d558903f99a378fa10fc19a87331da1d3cae68886dde9279125784d2b5,
  0x2b7e847555f7535168d31db8b70e47404c2eb580d7aeb386a9e59bca15d82e13f5273fe8fd5bb00e82089c3035351b11e79284574c760850139de10baa91d98f35bd8080f4439407ac80fe0e6ccbaaa529a5778afbd456c26309a93bc4a4aa49b6eeb950bf718d4a75e9b64623020e54aadd1ff3ee788c34643314803752cd98dee00c094c876900bc341045b69c31517ca264266fb42f30546f73504815a9366bf9afd9492f871a3503a832b30f5ff031d618b9a21834cb9d1376f1fe5861a10a09bd2211cf14d8c8ee1474e14e0d2a196fe36d269daec8af84e0507874fb13ae58a08542286cfc8052b59dce81a500d722cc14a3b4ac42f78353218b3fc18ae1ca6e5af55b2344c9e15f54313f5932dc861bf55a2a459a14f980d0d423d9608499b1b6cdeb008cba42da4a30493804373caf789535593403621faec5db9df5ea7ad8391b345fb595400980bae890f576d0edf4001d187e28750e93b5c07e1150f5282464a66b7d8d38514d0882470d1a3ff4f2955500126994859f93cd2771c8f277084398f3ba5dd9df3ec3c51b636a63e4de013ea9078768829132d7b0c0b11a990c85f575957a9390097c3ede976bddc191d6b20269ccae981294f7064626558928394b68ea8f2e33ad6dfde5b5b60656d4df5a167852202969f1011e5d8a05330a8207d35a38d6664015b458a4f0e95e010da30a3745d821a29d7950f9ae4713612b0ca18e1295c590a5285c242f6cb47d5d634ae0947bad43daf73340e81a5b51d51cc63524d5e4f4d5070c1a4a8cecbb6c2b7b911216a96a6fe0f27b18402ff707cc078c02984d5f51410925293dbb7f85cac25caf035d5b73b88c13,
  0xa1f6554210b820805ed256310c54c53d61e47e9222b1aa3a64353a1ef499ecfda78df6296b896d2a713bd541b89cfdfb161602d48cba6950868ef8b439e2021e218ee689caa81fdab79210f79425a38f80a2a80d5d651134b469150fd14455af0f43e3004bc4276a99e04073f35fcef2539815ba083ca6ba712651c8a16c3714d0718aff250e0f86d53cb270bcf302d526a4061c8a12bbd831ec07443e186438d14b01e360940eaab32352a4c71342624a059e6ac408d6dfc4c6a60881875fb2aedde9c609949b81520b30934ba1d31e2a0781d0e788044511d2a094d87820ca6e90779c4c832ff106019d16f9443b347b9c8bf1aa55f54c6090362c6de521af02b24906910afa39a84c14d029fc56711b3089e16fd01ca6d43d7bd0101995b3e4a40e21925e38b6080c0f87fa2159aaadd08c117dbdb19e0cd666088aea8f33e41ad28cc40cd6fea4a0cb4a3a103c7457691a38760f011f455a1aa1eba5088858802468421d29848e0f6a8569f8bb73d909030480e38e58fb48d4384b3361b0927869ceab07588cb3a61791b87f1c2a25744221b232547923eb43034a201eda04b1435aa31df0d5a340e66404fb5085686ba8945e1c99ad995de29cbc6e965ec078188cf8598eebaaa545e22eadeda8328a8992c61748f1a0d44a42970919628beca2c8749e525aebe17858dd207e9355927a24e4ac0ad889a2cea785bc0842fdafbea0d18d594dbd51444c1c6377d1a1e9dd5d6362c07ada21ed3fd355f0ee75cb9a36cc97b62c6927c99c0c9e2f4658807c4a24e6ba8d5d76a9aec12f90acea8857b54f90dafcd6423a105e11ca63ccbe6a032df594cb9cf6be5351a1c8ef,
  0x6fd4846bedc8474ff23213e611704ad7aa6a805465cd82dddfa2d764017d1d01049288788b07ac99123f7a71d0cbd6c959a6fb600595f01bcf3888f08dc6a631c69238f754a96a20d10d590aad1fadbcac4fe98b81f65880b79ac25c586f1f06bde06c4a7a1920829121fea756d7241a1e258c8d6f8cf205e4b10883577a06130326e3a3107f95201f58e53cd135c5b88e40a75651c02a461f7193ff821b09331fa7ff294f8ba7894965928a74ee42b84f67be46b3641a5c4ec1318be44ab0568a95ddbd5797b76a9fd72a5f9f8e8522df92b8d555f1131f951dea6cd10eeac9fd633b3a4027b2c22a66fd9459d334a2df0b19e559c7cf051ab4c1968ff2b89a38ca5a88ed0f14ab153a5418601e05119656efaa861565760b07d01e1ea9b7814768661e0cdc80ea94a3f15d0964982e29d7d20991132fd03679040825ac2490c8ff1f7daca32d51419c588388a4c4211207216ca48632abd2ff1cfcc456d6d62054cee2e0b84c3ff6b007e43b623d628142f89f2639d1d8756213ab75b329c03abdf74a24f514002e24e723c8038f513fce2fd665afd31234bbac8ba81b3d037540971e28e498dc49aabecadcb096f54d2cf45ac9688272802ca2d61c43d977ba8f7fc0c1226af687a3851f785ef13e0d05c620339e1b0b7aa7453559343254569cd241260d832265483e9015219588f0405c69de2cd2a687828c0a298da523d17634acf9c647a09c99435aec7a8624502c84dd155a8611395e7ea0789159ecde8cd4d7786e24a53f210ec8f553059b210ebcad0089726a41fc7f69cc705433062974a360c8d4d2ac44b367bd3fccee9618a8f931e1e54080ceed0d53b1a1e1,
  0xa834ea7012a941b3d1b4f4f26871292a8c8233a7f7e66cc58bba01251ad5bc6135590d114fd5afae2913151fb918d09539225e1bd480b94a3e6853c3e35c942eb21509a60004d9665a04ed9626dc0664cd3e4542bc24cb44863a6ad8992596571d08fa58503ea558c01ee04881a2557d3d1333691036f612b6ba07f3ab3297f6c0ecbaa2d45ccf6f23d1c222c16a64435d50a89b803323679ac447bcfe66284e0a45566d1c4845453569eca4567635e4fecd51d8334de2b503c6902b7e4a1e7ee3609c5c9ab35bf7ab6f45e48603288e01adce3273704c7ed71257263c89a91cbad9f58098a7c8ad2ac21fab5409ff5ad009ca6b93ec57a8bd95006c43784354aa52dc22e321cbe049216df584ab292c81210b397bfc2770d398aabbfb1bfcca7a7e59cfabf96a2fe074b4444275604c611bb3deca5bdab46e5111632bb78769148fa5a8c5cefb206c2244b6354546815ea2ffca3031326a4cf755685756ab44052aba551a5dcc801b932acd7d5e23e3d5bb8b21f8b7d9e6fa2849636a4f1501559435981603c1361f2c0c9283dede346090b10d49383833258246d46c49df09b95b5ccb93a75c2f4ec423c125c0bf51276858446e53652785a1a14ea005d20a22b363dc24502536af9d4667fa37ac4b00174f8ca5112131312297440aed0aee82e996ed2723125422dd6c889f6367b6c257f1e816a8d1d66c04eabca7d9dd07014543ea9449768ec15052afae407056a92c2244b36370f2aebd50456f96e3bc0dde46f9e56b59a51bc8de31a1038e9d184e769e9c29a31a8ff73ad2b0088470d23ae924a5e04e888ab50828ed650f6130985cca368e48c02a3dc7deb1c075b0,
  0xb975037282022d17e0f9ba6c27427a2d6be48b3d734950db3e4abec5110e1cbf1c0cf1e1d342e62bd006380f4627f5f5504b2a61e8195ba50d00b178f83a3bc2e9a21d893552c206d02bff8fad6a7d54b7edce4f28074742de881c61d80e645c82eff23c1e940b72b398a712dc0c84ab9d8b4c70c1de3263d23b7246830f3a81267bfa5c32bdb2ee25410236a571e40d41415398db009c3708abfb22ba86470416f5067eb49a68aae6fc9adeb5c6b8e3b5277140ea7a883d418af382ec1c7f0d84f83e23ad53257ad05ef9e257f9db1d96df2bec45e9c00595ca1d78628ddbd9044a8d5d1792d8e085f48046f6c3de18d6660650e3d4994aac4408b2ab0e31e3994d1483c42bea309da115054dca7e34900414c1391648850f5d082cb2bc7269f01a32afb042c5980299a0b8fc4a425267e44982a6d2456486a62743d4988fabf8f88319e41cbeb2f4143d11e14aa76acb99842fd6289303f15e1f12d1be62311cf012200d04800d1436907d25e67a8bd6c7313702dbc1459849ac6b5e1012606bd29f5247f4ef6152df261452a7a8c2e226fe863ec61e17e3a0e6d693cc7d48ec99a4c5350d7ee1306332860a7c1ee318a91ee79adea63d5069f3571ba4f26843f95f1b133be37e7e32b5f48a1a142354065f154a5e698325bb8ed213363d8b4abcb259b062379612fd7d3d7d46ff93459879db8761659748995e89f2288e999420007b648c30b452f8a216282d885b0b20bf3ef6f5f105f543216290874ef1aa9c97c3dafa0e5b6f74e1fa82cf5cb33adaefc3e60648dfd4272eee31b4513a8f793ad5ec2ca6ea3dfa8d0fb0ba6b5fd06bdfd559c08640a1f7183919ceee,
  0x77f5095631d4c32b621943d35ee49a12833d0c2aafce53369b1f5264b7490e302252130cab3e21c08cb86cccde911e252286d49f93336820e1ac2b07825cabecd0c971a76e9a1587773d7cf4499fa6316dd74f4fad19adf273dec824f2243b3a3c9519656513102654a73905e6a83d038d442897553690162ab7b1e417ff5b8466d4f417fc4f5eec2efc4dd2d3a8726b82ca23cd87152a353acbeaff280b6a456b568d1544bf016f1acbc88bd4d5218d70803ea8d79def564385eef133cd5154920d4853f22ebf072cd13b0b006c6095be463b849d60ec8cc3109793f03278db5c015b307f0525a26cf17b4f77060cce8df5e5aff03e2f383f4f8c51860825055a2a9ae83ccee4f9aa762bfa10dcb13a1dd68f878246df8d612ad8272064ea462eb09b1a3fd02ae7e0b4f21611f8f5b853c790fd685a8dcc5bd3feeae0e0daca88aaee282220f0702cd7132cb2b814cb631d404440cb4bb34731788fc9d3f48a585c109185b5d48c985eebcacaf516f9449531916734e7a22f255a515f3a5151318731090257ef36cf22d3eefbf2dd5a91083b2907500029aa54dccbeb5b154d2c8b69c770960a549ad185d8f2c4aa954321686d2b87d7209b21ca52369a26e8e86943cc9c7462138d2f6fce4db9a5d50e265bd95fd8812b9ad1e652f12f5d58cd1588cf8add8313e7015772e1d165a121c22d57bc378679447d1945e833ba20e5a936d60172b97ca9fa5342dd43ce4804d51cf4a44a0e1b8cec8f9154a9caceba4e5431f981cc014fe7703907638bfc44df444fa840c76a01af7f82556c0c4a971bb43709b004bb47b8f331f49f44b1f55631ddb08696eb1ad9ee4f8d63b731,
  0xdbfc260b98b0905d7d54a854046004a0b53a374313526787df7c8de779c38a107c996b0e64d0dd334aa861e59c47157e2604ecbd48ad3931d6bf12285e898384d9907150c26f501566bb916957784dc3eb2343a18570ed0d828e29784f7a00f4fe189416f341511ea6ad352074ec7ba79aa36b5e7aef4e27020aca4fb163ebf4bfdc4889e547a4c7829bb9f4d88324602eb2dabe1fac895465d2bce18a49fa9ed19ef80fa8a8b3d9d27f517f8c037a2388a338910ce06588761ee71bc932c1542d78920ced57ac92fa6e855947e1b53160a3102024dbc802c9c3636d537cf57ce2ad077701c051016c50796c6f3a146c5e549aaf9e67e3eca1346e1f0e88faff119086c8182b78b5d63adda623acd42910a9242432e76b102757cc6614b5b0a12111f292a83b3cd76701de494e42312aa2f6243947bb7a398f21e6c883ec5787ce3d389f4ab86751838900ce5e422bdfb9ca22873a7530bae21e05ea32c68b11034faf8e50bfb7eb24210d306ceb3af1f8e91b69b22371d409d6b9caddc41f66eae9223a925dc4b1c7a912df9e3742abc6b9e2a08c39d4ba825444a910f76c44cee42a6c0b08dfcfd2ef8d4207675fd9cfe1a3e73ad6ae6fc742369885cf35f0c5720ab3463cd5a0e1ce7ad1a9fc8c6b1d41123220adc1c8925b627c64dc54db7c031e315f79f00b5e3a2a471a36fc42f141e4b01ba5bd6e15c6a1318114aedfc2667aa8630862308aa44faf002a8c28c2a0a0107f54ec09855ca53d81ae98943ea990a2b2dfa9e63ebeb0223250c00b4f03d393aea4b756ec80fe44b345d6315a86d76b08965dc4478601ff6638a47479439b0477ea35be49de121cf1bed6b,
  0x94213802e512b1c9e58f4a4bc1cc582d9bdc41afb838fae28cd34cd1864bcce37cf069d1ad65407c850f56a5abcab33a7a55cb768a75012d9376144c40c3b52a718a077be7baf53452962ec2420677c51410f0f31a97502d720c4edb03c20b1e7892669aeabb70d52b016cea9cf8fc30b8d529b928c2a900fa6c4539a3aa337c932cab6131420d20196bac28ebdb5369298a903f3ebe26e3b11e7803d4e061ecf7486e45dc6877d430a5e4e0614c85871f70e7227dea6c71aac8f0b46604aa881978cda8c0a7102fb2e1e2bdac3726f9c58488b97844b241b6cbadbb05a415f03f4b5bb8be3aac0460bd5a29ad94549137b28b2f07fac4b0b2af7a47a08854cdb0ef34b2192f061d1877360c1b1329b7d872bf50eb23c0125f6b09e121aac8060d5d54a84c8015f093b4765ba4144612767ea08c645b93f2de52dea4bb4913a41964c2b0a08d88dc1d4994c5ae2a45f33049680d1f96dc91461683a16d0e5a574c75bd95ffc0b18278ef4c028a4581745bd5a60de7380603e886c19359334c4fc405e26ef60ce2e1e0c5625ac39c7b1d8e53759dcc7d05d504c7a75654693e3d34753448b7cc1b8aa8c1ed65de2f55cd3b525701f481c712844b2650633249a8a089229f9f590fa56a981538aafc622d4c005f8f36b486bc4902e3023cd78898127207ed559cd41cd09307205675c482192d508504f8af0d2674e9bdd3cbbc118272d4d2e5d586c360cb0428491f1e0ee8bd9af76adb464fcc25ad7b88021812fd3e8a8541b243d274c8385c3004815a17cb857bb01874c18cf6ab692d2045d590b44924e6aaaff9677b0cf4a97bae9b2f88f514e0fd88cb24b4a8dfe0d6852,
  0x6f7ac984e26530d2ed1b20228652a46fbc10bf605f4693f0ece0b555c2f320ab95dd1402705905d8af25f9c7ea9386a7be8801c5022fe32bf84215ac7f69802e16b2c924c15dee951378a3924af68abf0ea0b69af77065e423d4080f326add7bd4d57b36c7c41591b8f472932ee4af4c543b12137298e14ffd8eb7495e4d423e965ff3e7ca9e0bea0ea2c2d8275fe31ebeafc86a442a2e6f8b508987058f943dc501ec04a5be08fa4941b98e9ed132ade7bb3abdc6c9320ab6028ca17d0eae6e8ddbdda385a0e90681ec1da2485ae15456838141a19d1fd0837589bc8d1d5aa528ad4e96ae3c28396c48ff1c2893742ab1e6e0a1453e6070836966945f01bf9fd209e3205215bf23e2ad08532c87e8b32e8d8177ab400428812e0883907c48c211e25acc176ec54620e479a0149983e995b3cb34bd45608d14a44ccd2ae6c99a9077a749cdf0527c9cd7d306111fca67eb494bd4189876200930652a40c723465c22cafc1e48faa81358e4d2d971f3a1c49b0590ca473f470bc4347c015f3520dea1a62deb52ecb74155259db1c5bc348d2d5d087b9bd48454b2794f891147a844352b81365fc1e34101ea4adf70bdaedeb2b3407981b963f8010c98d1a13a716ed1e71b995addb40c2c644068ecd1090b3776530502c87f88b489a17043adfe2ead45e219b1da552be38a3222035e6b3203d0b9cf89e560cd7ea22106ca7d9270772de7e31a1c7e1576e1c6b63b31931b181f297ddda435f238633121a1eae6c21ea630c8b0b847bb5263a0100e9962d6c0ae4fa05548b16ea312437651759392bdcc44de2f2dfb8dfff32170a1fa88dccdcc31d7aa3ae9d74c20e4d0a141b6,
  0x412b228560f6ed4bfb96cfbe4dd912f3b421756b46d587e5e0533c8e306296dd5d29d5933bc766bd9321703bc89da5468ab6b92659b5c813a739c0400a9d06c5849a18f4da8dc0997402db6967f0aa1aad5f9c03e5038420dfa99dcdc2d2dd47d26f3c04ec1b28a765a6602fcf96b1f218f063d0e33b60ba1eaa343600f90300220cfa6ad0abf1e770892f1c2b716061c927286087c4d57f95b804bdb0aeeea841d021d29449e86ac557297c3f09bba64f093421f9886af8d0a95700cc4f0aa854bc31e058580fb801e92c5bd260754028650c60c2c9249809b29896930348c1725bd33fad374a4c160fc6482215257c69d06113a2e212a98548d38929d93b5446dc2b126e9f5fc8cabd775720684e055557579347c355c924792bb7e80b9154c9892ca9af2e8232f09742ac4d730463913f959058b3839924e9dda33a0326fd302ab531144ddb0477692001d361f0caeac70faca2057f244ffbcdfd720db08584ec1dee607cf4d2fc87bf0871392a80076041ff62f47dd0782c294e5987a1835ead53d86bd12e273245e7e84387b8025aca0c3142fab28c005c6b364563bd4c398b6b3447cca10a471afbf60a1a79a255777344f107a8e0f0fa0b2f557fc3f0a206d08b31104d3169f36204a21cabd0f6a8f7475bfe135ea493ed379985b0d8dd7923839b03f0ba4fd773d582ad2746f47a9d361eaaf34b175a0f8ee3860d9411af1ec10539c4ea1e5f71b42b0065c9aad90678982553f8ed6838c967d6535ab9ddebb0ea44b4952002caba49499e7973bb1a163702e0b21e2545cd1414680decc8882686f318dde8e9b0d076578e152fedc27a0b1ca04fd8f90848fe4877de,
  0x4db38aa7d1e377c4fad1b822462f5928d104682bd52108c05c440b9425a4e66b3d8bce2b4ae666b4a57eb95f56501b43b0b0769109da6a65772f466e2c0ddcd4256f08b9a8d21024665aee093265277cd83e6e11a688fdd80881cb2e2053869576c1e77c52019e4811cf24133e6ba08c37713d67c259895f262ec9216fe4f68c8f22a4afbd01c40adb80170b2f4c44e9c6a46c99f3f2dad0a2a8f55206aed90ca7d14fe6310348628d76b9b2ba0da22d5ac4a4552a0612917e28500916985012ab33b19ae8d38cb6597a2641905a8cdb156e0769bca8e1f215c6932fde0fc204c7da0a435de314fef0bc4aaa34c2dc5c53088efa915153ad1164b81074078bafa1c6f4a99e20862bded1203d2ba051b3abcffe7185748f25de8a9c5dd688cf282d44aa301e646a4d340832db41300527652014beb17d66a027e46c72da6d920fd49e83654e022aadef9a498b60bb3c9adec81d63a01f847e6536126925b24f016da80510c97e1d8df2a55bc2c62e59fe3d2e49aaef334ce7a71c24e516336c0e3e9c3b17285b1c36bd1889993c44d25bc0b25c0e740daf8014f01e3400c1fa4c777b373104f3ecd4f48bdf59494a00201e6543bcd39d94b636a1bd301d3ed23c5f2c9603bde9ff46633f2200cdb3cc0d39a90f98fb7b245edc9ad352662f972e6a0905fd58e31a3b714cfa11521c68aa2d9f05ab6436c088ae9ce9e4953b40dba0279d2ad6de0e040acb60f4db3ee76b201b4a62348184fddd0acac0f903e96c15f8418080eed883ef4c47129147859db7878045e261989375af728e41fabd35f617cd50fe8e9891c262a9e7c38a406c7549c4305574b97a9927680e44b46e2d,
  0x692281df9522714638414fd31f33251f74063f90d4ef7eb03457ac71717c34214eab47d2e0f1a34014b3956fa12e6b575fce65659bb34a2176012909fa99332a8500d6b93f43bc4d8264981f78d922b19e0fe21301e915312cc1c7a61536f4323cd58aedc4f84d8456ad7c36b9099c55546e215c229258e453bab308173c1da34c17554edf75bb6a4121544517c3798d52ac9bcf9dc4e6b87e9d764bcd6ec31436997345635100562376457721461dc87487263ff3cf261de11527b9c1031972304e7e1d5f0fe303521301a22a18539c9f15158dd384198db06f59b0e95f725e33fa7ed436f48087ae99f6d8db650ea6dd612b66b100d67c0e4615fe3af6221074af5f226c22f0994fb3029fa9a6e090d687503a01ce5f4fa69c597f18a817b33ad1234a86e175d00a41f5e42fd41b8b9f84e47ae0861d84f028b18abe58d60599319e9531300bd85377ca2cc1afca49a1d8561d8bc85586e67d50766d945e1a719c9cc789ddd3d71b34081068186c062530a88fc56506da751b9d207b47f551f129ad56239522e8341ea80b22d339218ea2a238e4722047da12150a929fb501e2f55bfea5bb22927d1290b42710c6302b456904096630a2f238d491480c1ae4e31d705dfed9ce9e669e2d5db406fb51e0e91ef684bd842d0b7885b0bbf04b3c385250ec3a2282f93ec07fbc136f49bc2c07b9e9f3b55e6420851c5b9661116dfe917e36404eba04251bb8a2a13e9952262d14d1a1006936ad085da868a7bc287f65ea5df264ce2a2f28abea02cb4ec4d728189d6f1930dc114696090298989a85c8da26860930f602fe4cef8701eec3c97698ff053b8add251b29a213f0aba9,
  0x9a9759315d488b96ef4bc8e0c208a1809c19d0b1ca78e3e4b0113e051885f115464aa3871693c406759540846ce1916035e2fe752b21c296046ded02b9481d942c6a35f6a784f1cb9b38d59182b85fca4725b089ca0fe0ea5a3c0e984425019036973f1f96e175824278f2575cade3cc92f445162ab91cfa0b1ffa08c4a06ac4d94fd61e655342d5fe9b331b9b667b086386b57c1641d234d42cb903d1f0707bf8636be22fb909fa43a2149b324528d3eb6a158375f8efb77ce0cb0b6c11b9f8040b0d3ba2176051cfae47913b521868f5dbc2f90c01b1e0ea950ce3c4da2cc3cf43a1e6a83095d2a27cc2d3f009979153845cd84aac94726259a65d1062238d62cc2b7d2c69900ba5256bc458464a2b22b40e935a6c36167c0994a1169ab8b81cdd5610b6bc8cb6f5541101ad25b993c61cc55e1827d210cc7432e3f27186eec6b353347ab32447bb9bddfd7c7fa1c4f27cadd5153051f85af011b68bd80e02e3e3ada0f4f184ba54fd30660ea848cb73c43a68c3d2d53f96a3fe83e8ab09c0ca359af7594e2d2db002b0cbbc0557bf9f52e9403499316e940c2e0b9d5858531b1877eb0207a1c0b363a49a458f7ef0fdff29e340f2e66f0e8080fbabfc6a29e77212a01717b770c4371eb886d3e3836b8a36ac78c61c73c0b05a3f78b4b4e6ba60f4cc7a672cb84cbaf4150be44c51081ba6f08b93fcaa9f9052e88a70a80f0576d48c581af273e194a2d10a682e280b0fb816761648cbe6bfd1e53947bea077289ec63950ba7fea06758593f9a96e97436ec6a428c4d5ac464bf23aa29dc4a382431ad2f2a821b989a9a16619791b818af09c2fba791b8e366a4e05512d8,
  0x2e1c6bb72cf263255d80abbac0504ddcf3724548aae526b1458631b494f72c425e9fca1988662b7e03cf70bafd0730592ca86a7a9585cd174d96e535b05554a180b796fc9ced6a15c38221b9839ed07b2d772a01e1c28156af6468af4b3828419beeac023c05903f152c6819a8666283918d386d6b0718acfd5910f1775c4871c69918212684b30e73311381a59188fdcefdea427ef08a9a1879134ddc8e2381b943f1de3e8449a01aad473872541405f2e7d4ca06f0986f5444abf808e491d7e728942240a0d0f58f3349dd20e9f002de5fcfe42124ffe09a510af132f14c282b8108a56750b2a88893099dc92384d239d9a59c6cc2eb29eaf27150f997c652a141d754fed4ea68e8e738a4acdd89a1999482672ca8633790587d12e969b98520154e688835205bab1dde6b2ae4f3e2aa4d10372c79024d71979da1398493cf7c1016b1768dd2dc62729dfb49759511c48494940bd8a2bc354cb9d132a72b35a65a0fe5ce754a0d38928e93faf8c6ce9e9e14b5ae20df62f7140b2bac9908496670eac87d11276a4741ccd691c1341398c7038cc2a6c32c52896642d1d612440ad9a6b247a4e8245c2f7ba587f50722da89e8c85b483112c62475c3b3e1352dcc8f9cd2341cd8f75d7d49703198fb81e29640990c5756411a0586a350b4f932c1c682a8795860db232c9d61f90c7f772e08842a78135f748e4ab957e1c96cb9894302409ab95083cfab8a479162d5d2d3a0107b69f60def31b409b07e932d3c6203e4df228e79306986862de710a425f03bb8d3010764d97d4908edeefdb25376c0d236465c46cd0b025079ce5d800dc850c5c48b99c5c50b59121f4d2283e5,
  0x7deea51add4331ebb2aad8f44d6e83938e9897b7d348f3410961c70a1288ec78e06d22106c074ce12279c39bb83a0e132767852cbbc43586099a2ef028a49c32e690114ace02ee34fc543be7904e211766d22ada14b31c7543c943e5251ca6ad553a330ebf8b1bfa217e9327f56ad519963a09a4f2988cc0ecfe4636d6f583ee7267d53b376a5289865c2b4425d907cbac4e305dacb9538516c8744cd7db90fd948256474f9c3cc6bbef9a14f9376b6ae243fadc24ee31fb0e69a4b99510248cabb58ab98b372a71e6666e5a449122f561cd5f0472de285bc51d14a6ac6d694cf08d74e38d3f06f91ab599756aa4ca72c2ed4b93044bf43e830b77dfe1f4a4c82282cb2666348e480f4990a405c327b4055e8c3b88456dbcfdae94eba48d74488788c911d5eea8cf90297dddc9887477acdcf0f41be62cdb5f1247ce24f6ac10c5e564e78e23f242e924b6245d43a7c7f5176a36d1a04b422b822569ca0b81a2e02a2d208d6715d32ae322773d9168e2157e11fcc6ce91aacc1cd9e71a6e63061b49a3b73da5bd45bf803c5cc84726f8406a030d95e854c40a1e4b76792f369cc15899b20ff422d5ea3ce4a96f84458c188b416128353258bd87c80b2bbb4173d407f44961aa18fa4743140681f5152cd797a1cfc4baa3e5349b01d7ee21a06094f1ae4c720a752e8e43edd332356f9a7ab2910403f4e04825a3d0bab177bf1e8935415edd4898fcfdec2353332dfcfcc14c1c33e93a16e48770ab5f6d64242317314be42f50a49c88a9d04b2c3a0cc370614a8a108186af1fe079e6d1070e9c8c3dd6a32d482239ec9da0ecb6334d00a35d345b36852a79804ed8f5d619df3,
  0xac8d6ebbe4bb8cbb582495defe64d0a3184e1f77e7a438c82fbcc5f155fe5e32021c8310e123837794cf8499b545a10504b2733fd1f5790b0a578145a4fa63061fe5551c7d3800a02e10b955861e6f5e8a898c232187cc373f2f88b58411802f37ab42e80fa3cef094d44733df16aba2d668a75c65667223ec3425f5ffc73fa0d2900d04644b10631b456a6ab6ba80d52cc35342583d0aba36edf056e9c8482a0bc5a7a31df40908d559a37b7dccb5263b90a5f5703ef4e68aa3d1599e703bebe7cdb4d85b857f86a232fd2c530e5b8d5a80b023f876b0e38522e8e0ae92c44c386174ce2e978fe55a73acd2e18017371a33db95e260c68e82a2ae70b6f53ccf84ad2ec6155adc8a42b628b1f0b138dd80aeac23566aa215a2d3b0e4b4470832adcdc5ded417d361eb155d4f5238f9044fe321662a694e37bbf47028938e5d350bb0c27780d053dda1f834f2223deab6c74f23cb17eda3cc415d316675cae1a2138823501b039cd46e6dc925b871dbd43ec561f68d11e08fdda4bebfb2c348b841bb742291b6b0ee8160a179acac1476e2c4fcec2d8ebd9989d15c98ecebcf2a335084ee55f489ddec4e1564529532fadcf41061980358cb37a1fbb397b1457edcfef08a979ced202b07a5838079d042a8c7a2b3378283ead3f12a7f4411eab2116e43aba34d210b81dbe8cc722da7f80c3f5293b7d66797d1a360b3ac7849c4493c321555980edabef302afa96488d10bb27edf91bc65b2b92c098891e9326602d8e631e8839034aacab6b0d8174b82eb2e2268418b5164148e34d52efafd59090acf67dd28e734d68eab2f153b63d4ca09cab5249ca8e62565dc6ac8c93fca,
  0x664a0dc27043da4fdc004ff2dfccd911d3e2f029dc8b67ce40179417eae38229dcaa5d5be6bba30f736360601149fcc7610c953ca6d1d002de91f5a62886a1e83c234a7f640c3e8cbead045a5509d5b019fc0fa582c9df427163510d2abcbd56692cbfb0b724576164f81b16844b7671260ea3dc056fd49f3c22b7b8ae473c132c7f7ca6d6b1db826058f282a0878af920e02d05cbb0f9ec4ccc4c7b326475390db700feb73369e6b9b58f14043335449879b410c8406a3dd4eb1e30cc6f8a19a5111ddd195856aaea6ccac9d2d359fbfc9fa39175e0fdb103a86aef609a1d912b4c7aef1f55233dc5660ed84930691d656c448855860907e0958a9187f13e5bc30d82658a9cd4cb6c4b5ad155320cd4b1d1eaa6730952dc62cdb0881616e155642522fbce9294a71aac5a630d2d6c56093715af01fbaf1055da44312b501fc189844a3cb40475f050333928a4cf523453a871845f2e01d60531d089bda94315fecc3b5a0fd75a29b5516463697a59131124c6eee15ff0eaf155556a0115d0cc945873b14ef91740c24351cd92b20b6b9850dbac475997ca7151cc45600463821311816d02e9e2864d0c0eb818002346927503a243162f637d44f442b3149368c32a912abd352d801a6b63782a403bd67688429e033ae2784ca7cb3bd24418209078c48ce58bf2f5fba9519a19000597d0eb3c7799324a18aeb88383c106e9e1568989a16c240bac14492520a1395052d39afb8300fb492dc204fab638b3821eb0ec1d06d1a7a33e45b57988e307161f2ad8f07ce45b4a1bcd830f2f35abb65fbfb6aa96d467439b6b2d521f2e335647156cede89e06b2ca932727d17cfce8bc,
  0x19d8eac69c20c63a6c74e76163c6864a7205da7549a00c086431bac90806ae8627a9c3056d4aace84f5ffa730d391d26c5eecf9526830d00625a570e6a15f6ec8f7c58b21e42efcfb1cd4c7871b0347461f332ae57b024e75cebe99813fb1754d691003c01f6d5bb8a1ad2f8ca65ddc8a19058dfcc8b3d3aa929c6923a5c236192192317091aebe98b1ead41c53662e1dc5a221365f957f26053321e2dd36aa6bc73603c396e69374d0cdf8dc46a2bdccce3a455728afe622153f41a78810b4608c3b9db51c8e8737310a63b4fd17cb1fd2578ae38550bba8982c05af521b6d377d9313d3738b63e5472ca572c2a9e4c4934d42f5b4375791523c6ba7ef149a628a23665df40463a521a7d7023127c488f08ea4a84204f6f62788a2df7849da5670206349104a61ff28afc64de8d8fb030d6cb89a27003162c4b0600a425d87f9c54a11a754d6b89445db1af19b3f56113db2b72439560a2766c9c0843854b474da0b73fe45780497e9b952fa78c20d20af4f52e948af71b17cab4a27c9d83f58214fea85fa396e2b1f9646848714c4e57a1d7c022c79925b52980b291dd6d384513049d2d5a78cc28b1a324c694a3c8c01e4bedf167fca4379d4256cfa654093a1628e50d4565e28ced2a731de0423277112bf29ccc50732967090ff5e9ce8447e34ba197750eafe95029854b6b0ee2a7a55910a7196184ed5cd713559c98182e4dc8ac41a427c48bea56554a450e2946fb2750617b51026cda160cbb2439e273c64f9fe05e2330312fedda71aa4efcc761221c00580cd0fb213af44cb3d81f3093e4548f4d1e965ce9ecc1d7846f53656479a90ce0b556ea39d3202ab17e15,
  0x3cf5e821ca46fc202831df04ad338e1e4246d738a5b1b7d95fa225dfe35f9551b5e478da977c802a8daabda5734c1948d2f61a9509659d0d2c410d73eae6a6d6486f694aef06ebe63194f05f0038f2b2b81c739edd327164c3f583e9126f9c57a1ed91d0624b2e94f96504363506d25075682d949539cec25a0462e7ff291a591ea17b9b0a8f88f55aee1aa13d6c23e15326e3c2c15250f128950cb5d17694b4c91642a2bf8f948d8209ff412201da0dbff58374c9bf2562b45485137865123f4878be7ab652690a1ed33f9fe220cc003644acd4393580c42698948324ec1b13ea30021499056f512483362c8cf5d9e45b50c6bed80c90a231eb1551dd7533e3593d2a89119bfda817110e7392ce2a273f976ec5bad23ed38d8c5d79431472653da041f1bd6e879f4e8fe6e87a3b579e9f9d5340a08812230fe685c6dd1f11df34a3fd5b078b2489f967d659270e460f841a89449219747d2eb702c90d0ced769fd54e1c8827aaee8106206d2065dcdc2f09c2711a08a56b018833a921bf32630d68ac1243484ad51a0fdba2bb3d38812ced60e8eab88e87474f0430898ddd327ee067b7ec302e9498052b181689601049cee9887960ff8fad38a7212d8eb7964c02a8eb723a1a841a5d0258692c5912cff5ec6d646198e713d209afd0e1619d51c5cbc3f9c4e35c632424240cc25c2fcc9d2c328837fb877e84895358043d102e2445b5b9cd265a0e3d753f5ab527cb3a7bcac78fa78a0a947ed21b7020bebe077f022d4b2f3fa133ef61926aa590cb4520f3433589f1948ee495fcec8c788bbdb32d176be45d16e7890379b9944541b28112b731f1943efb0ec15a47fa0e76,
  0x5b53f60020a2d056340aaccabc978419d84682a001123316bbff4aff9605209dc797db09da487a798d9a7a8c8c87bea3fbd6c8c79878c0b3422d60e3ab1591b84aabe4abf6d5fb538ce3761a04c8d4d8de026124ab37273408ee10d24cf3f43f0b87aa3a88bd8a8bf3e8c8fd80147d3cc965a68b0f9d35f8faa368310bcd5243cef204afee8ab2537f38ae9f0f4c932524eb48cfff6be2c70c49cfb8fe1e7e0946d2e5ed465f02bb60ed65a66f4a80b4f8e18075852db6b32611819b9e8c6691e8dc58866081d3413e9ef42e5d157463637964826314dd611b03124d02a2ea89bf8b877e1650d27a020d99054ea9d07327d1d471c034a17498c89df8a4fb2206ba74c67101e2ca6d48922ae4ac5b2897d9a5d4d09bac6a478a92c4d0dc8f30133fa04898b52eaaa8b9055a44895d5e65197c09860a9cc8c341b1bd6b581ec6cce0ade45e962928a0b1d2afe0754e22373708ae84a150034fca885c3f3499c4121ab60616d1aeb9ef07842a51a71d89c4cf4c61e3b1473260bde310c02070203275209b9efb5574fcc9f815cd3c78c98f874caa36be15854324342c1ea28e2292e9f6375148f4d5be6395770a7d644dc659b10be9df5abbe2500d95e2c29fb47ed1382e2953b07dea7399c949452c1b4a00a8c56e4495a4ba804fb4aa39b2256cbb19524a718f845a5ecea0a97e8f16ccf497255ea10691b3ae391875a7ec02c7f799f55320252cdb0a34e6d77c360450a415308642a38dcaf20042179846c6f6e9e6e7d3232323025ab371e160e62c7f4a2a2a19775658c19dbf1d5b323e49ea173fb7160eca9a771dc442a5e62ab2729a196ffe3d5d72a8d4a83cc2cc016ca9,
  0x1598ca99c44a96198653962a298c6c4468229f978786b70c33aa415c18d17824b5d67429dc6e33f1ae1e6ab13fa5416913deae420b4fc3aa69501423870a6d88a79700628b55af962ba53de4800fa1ef5d1b2d570df74314740e1aecca8e3d476081682eaaa1cb32892fea9663905964de9666dc755fd5701a1ca0740576d1cbc32e4ac3a24f2d8aa2f4e455269529299d5e3d896d738d996c97849b3ca88e8120475ab0b26007231b86d23b7407e52e76595156bae50e6565e405c9aa5f6a5587e7c93a3642fda272d04ef3403ba38f0025ebe35b857256b952b6c6ac1fce10ff18633c31776ac36e10dd8c1a26ec0ad4b2d40ca869eb80d572e3880e3201e9d2d658ba2b625ba42ab1298ad1654202f309c7dab650a1f3e181e8cc0529b7e87435835bb1c392f74ab04c6930c559ac7bf62858cec88056f518787d4771d879fd0981af1648131d1dc5ac814a446d3b95e1503113e301c0e4e81e10e6a035609decd4804da220fa38805608adf4bf0ab48d4258820e2a056909bb3c0299e7f3c680030ad1f09130299d903e92aaa56cbf8941646b06a94dc960f69bb364c41d4f2d74c310d4cc0089057d68c8da0538d0011ce9279cbf66db41d6911e9dd90d44d3f59926b9c0b58f03cde0fa26ca840048bcf8bc17c7f3238d0c623865483e42ca8a3248b372baf242b7ec6f58269e7211be3d1728c8c9f3a4079dd45222c453a279f46578948711abe5fb1615036c15939a123eaca7ca16a67d811da6f2b07a5a0a6582a6d7b00d131942cd8c81fc0885d4ab2f8f1f91d5bd6e8c4c6271f27eb4030a203a9321447a1462519f9e4ba9a5d23904f9e894c95ff95c89613679,
  0x6849a517c542823cd156a468e3fea63d1a3b44ac6b75d4acdffe14e0e3f7804de353e7e26ea4097eca8929b1ad0b60b349949ad49032e0e3ae242a6afa700b3741ed420aaa1ad862ed7c8c7972118bd605cebbd73c15758af9b5c1740c668b197ba737b1dbd23be7ca71a52f7fecbb8043c12757479d6ddd5ebffba31f4159baa481d0b284acd441c11c9cb9d60f96e9a50f1a59ce2b4d457604c10c30a316266f7148db61f0d72ba29c548fe685e89abf008e77e8c3a6341bd273bb12b71574009c944d6fd11eca4666e51f221d3aaf9f8ad901fb606bccb4d72ae430acd4d74ba98c520f2ab39c5aa0b6d8cda04f6aabaec7c6486af854ec635baa7308ae0636732e3dea53a6420a2a65364032149dfacb8637543e19bb5751f522a1792330d49c71878a2227e914479158403862854fa5478500cc70490087f76c4aab01c0435ab93e2cc9727807793e6e02e89a8bfad6d100d1cc5bb1c3c6852cca4ab0277054a9da8eb54025dd90faab756648d1b897e3e09cfdba22ebb985f533b770b264662c287584be94597d863c44d68c37d38d7e952c25983439a7c03900d0906cc029b3132dab26b954107b6255d85f7c5e2ac39cce3c3a1047ccce571d3730f7fac584ca30a9ff641083ec46624848c49f12045673c392b56302d89d77a53caea2725131a96df8f5e8e836b9b60e69cc704f902d0a2ab3e8f02092d4a443b1fcbe8744c8df3df11e2566b9b690c0250899cb572c1b19a6af9060b89e666868309ed615d4bb00dd30d8c8cac1070ccb52d5f6faa0ebc3ed3b9f7d3efc0925797807d6fdf3fe88836750de4174bd8308c7977d7efb4cf03ab096536f598fc93668,
  0x53e525147895f9cf11417e1877f06c69c36bd7686e53bddda90082d814f37251e6a7e271872219d92fabe82b4841ec37a15d4444aa32a01d451c5ce676c519809f959431dc176c6ba759afb9324ff1e9b4644bb0b9c2102cc5ad018b12488b8f082159558cf0aa772aba1241d71e4ef1b7644239a9c281de5000f867ffbb66406859ab2d0e62302476ae090032fca6c572b39f9cc66077324564625aae1826b1e3739326ce27558a759654534409cee5fd832bf485676110108810f3d9ada141a4c861d0ebbc770987785840e3e7fd332959d6c55231817aa05f245bce0c5fd09e541bd29de4d44d9529092985b9453cf0050aa7e164820d69c18f5dfbef09a19784b42aa393883cbdeba0ad4e202eb0b6c8e1fa6810cada240932c7fc20b50ca4adbf5d41c198ac686ce49481db8764aa02454cfd92602e1276bc38e2c646836454cb16a44d59a90b812fbff0210e31b20429507c6a1bdb45c789ac8d164c95f86a17870b3c64c097005031749c6644c43321eff83db9427a13240a48a9e7fc410521c95163c56277f8c17282a83d898001dec8baa8404cc602f08958a252848c522cd10d2f4a38e6519cd9a13b57d1aa9b92bab1190243ea8cb9e686b114cd947d7a95c8d9bf5a4d0c42d5b85f4013140a7988247ae80df2510380f54020681ccd5271947f363be54e882b1c0e0a34aabc9e1076457673127ed1d296fc4cd02433044550f4933d02eac4f9ef604449704c6d519ccf60b4349b4394f3a1ae06735de6b4931d163839b063c42f5c2cd833e1a4e9f103d463b4912c43609a855973c2767797545286401861400569e067cde1fd222345d322db0bca9ee03a0a34,
  0x2f983277326afc174289066c8168c411cd34d797f8e213508fb69ca25039d10dee00853c0d6d86c8140cd94a16b96f2059e0bcf9258d49527108dea84dcdb877a48bc90ff700f90a577b05834e400f0351046bac30e12de620b7d1f7c96a5c5d7fb17b1c88fc1538e8f40c45596b2ce9ecd3828c80bb1dcae2c344a04516b16e953bcbc8624954f15c1836b32a6601a43c53e0699af860979b99c77e05c83a2b27d998896117933984cf6e3dc2406fce221d04c616cfd35e1183aa03fa4120a5e0efa458131efcd9fee6b84517d020068152e3a1225c0aff00f7fa07a28ea3d45384155d2e0fa2dec5884fafdfa671e017d1d3d29227940e890e1d1d7e4705d4738f9078361d1f63c51224df93be8188613198572fa610424461d8256d44279190718d92d5f2da722110db4573d147a626bd2b447533da138208cd3729b347197855d69f087577fe448d5217135b046b5c9cd3f98b497d24ccca51f7d9a426f7f2f0b9230d8dc51715025c01b09e7f14ce994429b217cd55d96be220517bb271cd74d586365233db4da35f983323ff1eb14eb1099e428501186b8a69af11961a9d9b260d103766c85d4500e89e503d14e5a850e6d3127f6f11f8418d9f8700a59d32248055838a043bde24f7ed206c0ce8d9e7ba67d1e6b3702408435082668c39a6b86f64b71ae1930c957009580a3f20e4f64a441a1950974b25969f7f20a071882324d6a41f3ad0b563726847d1de238ba07e40eed5a014aada845ac5174271135210f39f9d31d0a0ebfd2e51927db966c64ae51377850fd2a5cca3fe766c40aff001b97202f3d832a4053922b0856a4d7d1f19ba4533bd50069aba4353de,
  0x956d6c2d7e513a865a59c4c68cf7e91a3cf4a263d75024b215efd8f627213f553b402a52a4ee41222684c1ed43bd06e34b2ae9035a27bc3859abfb5281a608c02456e46e261e69299183c65d20be4948f1b34645300444782d2b49a64d4ff865fc745069791909e07b262f23c4a8a5e272a65d27062f0178b2af7565c55f249dddae9a26a4809151817888532fab627682f2d9844f511e982e07e2005e5f97ca9f635d9030e3c45b138db5b22e0f9679b377b56ab7b3c8f28e08e9439b32203ad5d8a2b650ca91925ea71e0ba17fb2f5a58623076cbc32299046b47938ee920b27bd6d2c84756043e845cf436597785e1e4e1ec689fe7b665604352850ac034cd5f5102971265a4065cf7fad52704dc6521a502ac78f2f0399999c335fafa092828c4b34914710b80e6ee88002a58e918df335f841632aa758412ccaa2ebcce09c6c94025288ff24cd101128d4ea5924c52b73c40122089df4adac41f11d9040f57a5575cf0260a9c290d5eb6f2dac0c38d1d962f6528bec5433ca1f7350361b54f0503255a410d6853e45adf447775013ec40e58eb43c69f770585ce0a942a3c9d17d12719cbe1eb74157b6c4d2a5c2e5e3e952776569af840cd8da30ae53f5087c6b5f17080550b2fe52bf5909c6315897809a31319e76054e1534958e0af2b849172587d4ee831399d478904b2e10ae5852309bafce52ff1e34f41ed1331810922c12fb8de9a8ce2eb877465b271299bab51c3402c28828ea5943daca21645a878b53f9af2374b5a65759d948d2af95ba15582b04bcdca7ff244af00f5cfe444e4ca079045add9497d9dda12e81f4968117f9385c259303578397254c8a57,
  0x33642deb311f6fd868f05523548b585bfa34eeabab8162f55e95c59d3656409e522cb39b1e4299f408e01d74881d6cea6c6ecfa61ac1c9c74e9b92c2611476b987cb0a72b129639200dd59788d49c3c9c1c8661d777afe4751e5c14dfa4a7433cd64403436ff083ae554368f16c95a0ace5830822f27f6931f561f90594ea2e2e2c38cccde05fc16438204683a9a3aad14e8d74916a8f282208d3211dccaa63ea233012ac35916ebd21a9c27ef478506242996e7232fa2a3ad2c6f51ddfa775e617910efa83e6f34533c11d844c223c27e3a37a6ae8d43becfc1a71eda6a2f0508720f8ca2c4a15d9d3d0e1441340bea7b47481a3c1759388d2ebeede9d9177de5716c2c12088c508bd69c41b093d83df8aaa180d46edfde23e698cd7a6b2dee661d04bc984c2400029dec685f4a995380c6cd8946743115f2006917624422e40935af7a7bd536b226ebd06c84351b3c408b48d9b50f543510adce2dbdc8984afc36907e8b2002ac7329e881f6be9a382c3310dc6a999e8424e45282a747260dd083894925c94bac5a315dab187add9fb5034334c100a24fba622a92fd2579e1590a0c1c526ddcd03915ac28dbea45be1718fc1301250315574442de504362024c7e094897e3357cb2fc455afd2603590ee423193122633b8d56279e5ac8136dbf1a3779e99de42a5518003466f450f0acc30e1c2527b07afffc875da0532a95801ff40dac36ccbc0222553bc94042895b328d569715e54776062a3ddc016e1c60d7237344ee7768f2e19d567472aa360422454df5a5a6434b5052e2a141fa4e80bdf6b144ee0d495cdc10a7c3a6a2f516758cc54d4508d56f1dea8a7e187897,
  0x2cf54e886d65a307b9da3e64be0d134b593724296f0afc78e00d8507fb25f318208cc4295e99a0176281cd14adb71e22d25090ee4ef7b11d1f72e2d01878f71c4b78777f72ae2a9b0b2185927d37693388d24b94c14914573c07d6f2f9a0740e6305622421111255441eeb555f8e6804f2fb9faa49f7589b4e27f573b812e9d3994a83e1173db01258bd5fa01c921339f14d01e26c7a0a274a676c09eeac2e8a3b234b7486e4a2c4c110857b70035ff60c212d37806e395e23c94514c5ba2645100d98fa579f83d6cd569c044316388113234b4f89484a2fd169f0ddf903d80c816c63f5708149a9d589f758fca94801663de51bb8c482956b6e58705aff0b2898c9b25b27d4019b9cab7803b304ad13f834fb72b9e1435be7d1445e8d0b294195a5e00fd95ef7f1b715a3d60f944e889a69c99420aac9c494b80a70f41ec14a92e76c8dffe513d92927868e512d2c161bc7a2182eda0cdd2cc88cbc16cda8f60510949ce9045c3b6f6ddf6ba7d1dfb02cb8a22cb6d358200f9a779cb1c0107fb0022a4f67d117cb11dbd0c8faa43f9f06c040e8fd1e1b9aeb271c3947017e4a906f1f4400ac4668893998169f74132744e07b940bae1d2c1ec881f5be0b678ed12429613e74569308a3c845318fec4b05616fbaaa2c523383b4a4786350b0a13d06b9f0a8bbf4c0631274c992ab0552c7841cc96f56e9801e931d921dc43af4bd9f4d621e39df860e7bf54a14e289e3eb18c8902540f63095f16e0f009617d556c860ad62e0268381ed30e90e7c8529504fd03d8151b585925d93d27365be37fca3da67937ea5b1891dd2b68f665c9048d10073274269ec56c4e19fe6442513,
  0x10270f6dda231e35c8a83e1b355b102ba0dc2f8f64539ff272da00bc040fa6526524e209ae5b0948f2553a9b84beefa9b478308e4f5bf957681fb7b326ee3144cddb366a64ab7503c382dc90038f739c82a93c4402b974a29751e6982d430aa71155b28e729c1e245192f49bbe58e7c999275f82160951d1f2c884b027c25c8f4ad54b19449406a5dab199c73ad0965058980f11073a76434e3a0fe7bc89a20c95785144bfdc5a7a3b7f7f95496e53005a779ecaa3f05b06c7d7ed22120378f249f16a9b989579a6e332ca9382056a5cbb0d0d90e6f5c18f3fc422166eaabd58b2496bd97a1ba661fdd08989b862e34b2feb04ebe0e7dc3afdab1e01042a8f78b29872ee9d918763ac6d2abc4c045100830cd0e13a374b55a603882f925958159749f33f4c05936b4e5f4f6a934917668383d068e917fd46b3895da32b871e0f732d0e5f1ab1b6d1eef904ce376ec675a52b5c1b3d125da0e263beb588075794397a42206271c81b09a7db00cf9d93b1ad0580a5700f0ce0e5321519a1736941c89aa9ba3bea9e031d27ecd005434e59e78f88f2a2bdaa974885cf559c61d583e6f4098993b55e7da2cfdd342fa8ba78e2e4c82cd06e758a0885889b0f25d802faf780a53a081f884c5cecaec0de06bdda378bded7ba5cd5484be94cfa32662d1cf6d69607bc88f4fb9b3f392647457f4bfce46fccd002ea736b4c70de255a43f69f92e7e1c975371cbc855404ea3483367477d53427c10f6922bc13b5ea3f383b5a998ec292d9a7aea6a8003abba612e651682fdedcc8c2aebf77ab9124d0d4b20214475c201efc1dec6c186d3af5f32e35ac6c814d5798282b9694690d14dd,
  0x4d8a0a61d423fa54d227e1fcb56e4417681d355e1e52243aac49903c26d48c41da23f5b9a2cc7de2ebf40699f4b5d5195dde146b8e3c2391cb035888b2ec4b642ed8f0d1fb5bee5ce9921bf62dd8a6cebd71a00ad5145be4d4e0db73ea01b7a1f3e54b944096a747c0edb49d5f44bd03c593a83fa4bb917f0d0e522098ecb5bce5d8e9235a8f593024fa9968c9d5c010ecadf9122eec3444b31893ba4c5dff869fc4320af666a4d061b2c9673f72450d00fc86af1542894714ea89c9b1ab55d1c2c179327c01cb22478018f3564a93f34437ff88f7193774c74e4240ac20915dbd2b9fcc89eff43f09e195417923be84d2cf9c690b813ca88a0ff0f58e0d3bfb51cc2138a90f7cc0085f2a5f510892643d86bc8b25113de3169f6cde09a81cabc86084e21b6b59f8b28d83130c5874c506138fd170f5495497620e86daefcfe8aa113d7ea326f3a4c5e60ad41905d262ee6942e91ad451478e6370608f4d1fc16b01440957f65b503d0520cb15053572a6e116ac0eed935b3723ee8755aa0e427a9856d6dc68d02a40dfd91f23e6587e5b6232d8bdb356c042a742d8b7e87d73cc5567652e28b8a6baabdb79ab15464c849cc186ca3e812b438c7d7f9bcfd142a05351aa0d2cde638b6a20c8c8945dbb8b1991a70a35a1a2f4b0644eebce951c2d28324847af0eb49ad53a30cbe95e74edee666b68a4617048ee35868da6f1255d79203649aa6f680cfa154c504ad040fcb447d195964a26b8e5d05762f2495efb6c57ae8d0bb63577a342c8b55d9478258c1a5a49d380c0d5333517cc4556b2cb2f71670b027e5280f2b51aac9c1b402f9c21ced7fdd93e8f5d7e011d13caf0,
  0x51c58756d5663c34822af9026b2ddb04703ad1b0222144eea68b41d1d7cf20c8910cdf81e7077705c3b9f17d96bf60da29e1455d00e17b5c9c257ce6f48c77225570c8c372392bd43eb589d531e9521d2605239c2ff07a7aca5854c45b927cb119e6cb94e0893a91aa682b5edfe30d99f6ee6b6645fa59b381a211556eea446dac2583f53899412270f98a20bf6114e2b06255598b09f4ae9005130935b4570c0c94162447fa12ab5b3c363263ece0b891e197e36ac648e95d874ba10a73a1e60e941e6d0285ba24d598617008bc057da105c1ed71d05472570f5b0ec4e1695458b03f261cd8cb3a36012bd864c0c23a28221b64ab24485d3602a4e0f158c8ea94412b1f049206fafefd14656871f48f4126aab86dd148d9db261b105c4c0bb45ac047c2c22106b2b4c9bd6066ca47a41cbe018d18627c398ba6256c355da9fb053125589388c9fdf1241a5c23a6f881ff6917bcef18870c8e6fc0d6c08d09999920c28b9a0c7c5b6d3ad46ee7500e2db6cce708020276cea8c2cc51a23052ac94eec02c648740a3007e8da874ff928d886083f11e9e4bc8754ceb3af441437d3fa21801a1328a3f93d6edf0b66c4780903330e5ac38f1704ff82c9000c805581f4abae0cf99311776e1e4a2886d7d410d096b469f509c0ba0e9289cecacbc78ece0b635d22dd08d53d19b79a94a929e0241913ef3cb6895363c9e6ad26f74a8994f16a0695e32d954dd43ffdcc42d21c3f017253e1cce6ef1b7f0b18bcae41ac1fb440e9d83b83589d04b7442621ffc5299b73b3904d2f2859b2fe54674ad44421630906de12416dc1f013897a22e0cd4eacabe0ca2570b246836ded1701349,
  0x14d8880740830b4461cb2aad62af88d51a85097b73a952a1bbc3c3f4548406065d0f86fa39097ae7b126280430a26da7f08457400b3950fba85d25045399a384005b498f6e951b28736bf6149c5d0ede0dd2373245c9fcf46032cdd733ede6939ff5641085c1b145d260500044261f42a63e45c8cdbe2ab1372a0840eb0a3899d74ea8d8e00964ca5926c177d73d23b792915515a4749a3d214fc958adaa55291ee7dd710f7f2b8b78dbaa0806f243ccc7ef24bc9ab7d48c36877e8278a88c4747d32dd58d181318d8851e3da4aba24b5d33f24d2ae8ed3dc806f29e386795a20f21f8906d5db2281823d0bac0c699093ca9c8871249073aaac760d431dcac68598d4f2d93aa5914bfa22d949250f683628da145213cb0f8d7bdbc6da16c5402da821a0d5897130c3cdcc6d0befb9565a1f3b175be4effc4df476162751f813481575b19498e666cb22e0d6c81b015088d1620ecc81586c1f339cd804b5068f067e08c4f8413dc8c1e8cf14081b876fe14573b188e8dad8042e5921b0b052e6f78da0db9d19316f2c070daf0fc8150616d1141dd9cc811735148fee6de916b6a870f6f9b2d26082cf01bcb06295d0ed2242add07db3b97747722202cd78fc1aa4d15076330f91f776dc0b443181c01a84c87dc12952245476b52c63ec594663e11bb0499d82dc6776861bbf4fc85347ccab3108b6fc6f29a86aaa1c0e3a3b3b6a8260e50a8ac51cb8eaff10e3354504f6358271f12efc29a053dc4b77dd6a5ea372a61cc3a03f0146064b21500dbc079b4f120414f45f72d2e42727fad14912b49922a274c0945f3818169f08d5bc284ff58ec40cc9514f302e3edd9a5736cdd,
  0x8893873329d7725886627c762791151103bcd8ad9bd61628831538e30837752aff585aa2a91e71e1558bb5e2e55289e7bfe9211aa8fd298a3614f0d35c25f6fbcadc21688c88a487b78a25570fd2ed8086115146d3c15fae3920d55940eb0134fad41de54699935597c99566b72658e831d4107eabac61a7b01f2101dcf1289bda3aa5904375b4123b76009383d950b54af9b000aa4d245e7d7a280221cdf94dc3f0b742ba4a09a5b21d0c41c6965888b6aa81d524e5720dd5d986fab0f63087ec2c148c58a4f3d561887d15d1397555c05b68c990ce47a514bdb79ed0380dd1027a0c065845d35dc1aee0aacc15e8cc984f1d20ac1ea093c0cedfe12e48ab5faaee4d49fc2c1e622933827ca03d0d82d2d2d6b36916ef29ce74ebbd1b8e4f665b720614b226f2934243b34ce79938873901b2e8e491e1affa9b1fe3620b10ff451220860ca495e0a1dc083e65c6d856c9046d6b7c7a915b815496c105ce488455fad00651a3eb81881d02e16d36087e2d7fe7eda485d984b5ecc93d734cf5bc94f78dd00613cfdee922808eaa56896d4d35a2c1a73b4cd016a47256df231eeade5ca68d75770d641e22d2d2a044f920402f98e55a99d1c0b7068bfe51fe46e5a50d5e9624f271684280257889b1729bb101c3f4721c4e1349cd97439ad085c01399385ad9cce40b86156983b4c16446cd0679315e30027952125733c5d4516b123010cffbc9373605a666d5f0456656da64597407d02ba3cd8ee88dbe983b1f5e9f09821a2aa780e0f0708da1c4d913f2169c1242697c15932b67ee2bc194d18c2328f1265cce4b514170b09fa59b4846ea2cae039df2c76d0dc814ec7ba4a4,
  0x75c4d606863a5e0348d1a4fae1071a0a289d088b2ed16c8229acaa8209dc9e22cce63c587ddb4b1a481854c9c8867496b47d37df83d160cff21b1671773c14ce8e6c24b0eadbc2db556d89c401860a31d16bd53c3b172cc528f2de74d8305d5b6db497a511d894c6faaf0286818d89dd5bb28e4be033d060894b3c01d37ac14fd49b6cc755241082012219b5ac7b52325c3e6f6a603c2455968e907e6145a8c026d0dc72cfde56ea63c52d268b34fece22433196c78bdcc22c1b06337c7c6d6e2ce56dfeeb9b1e02eee508aa077789a0dd2a0650215462a52be3016601417b4115794c156999c018cc0b22a91bf98048c3f4a0252c962d21352d5875f52a48e937edf2f016c8e3f364b10eba2c88c0d279276ce88492adfbe5dbe392ef1684f2150599d7898e522a1b2dc455fd9cf0195869b5863811d7b3b1da6b335349c9aec9515a9924a8682df0e54962e905e64680d01681a52f35ae862ebabc53c0dee88e88297faaeb0b6e8a75ea0d6545fde64a91e5128d19cd2adb79be174a96e15c913bd0b82003421547d98b4ee508130f906cf326c7054b62d8f7ba4d4d145e056e2ca94f60628d7b6b3922f29b931d525b06d8178129f23434bc8f3e8ce7559d8e3475521e237f4d125225d5a53ce987702768eabf3b97d7e523ce56a16d5f85a7e014eef0703e27bfdd810c90e86df8249f5d1f7bcaa9e6336424890a961c02149a1ab11ae0fe6631c448f8aa355c550c2c02d51ca489dfbd0e3ca43cc23a74b75f6bd32989a59ab5af83c62314983312e44ec2aaa7bec3d4e0160b22eca0934b0c1b3618b356938d00005610217f05fe35e04b88772161e41306569d529924,
  0x696da504c49c0011d6f0d1229d2336fb8b3654aec77cce61ba48f024919270420fa3ed1c5d4d0f0a09be9e51840e4097e10a2febea5847916969a3c6c02fb102b5c81aef20be0acadcdb746dce881ce813804ee659cd82dcdf05c2fb6fef9bdb60b58227ea05846714f2fb85670bfbecc59dad82ca40c50947958350f023ec8a3b614107348e873b01ef40d93099b8602dd1d9af5a16b9a2e705e09e7fb4b4d53730f0d1811b9a8c079d6628454fb04f01556c05887ce3444ec5a4c1e343868e2088442547d7571b04834a2883109d1b62730d5bb276f98419a7afc66fa78d3d60f292ac282566b0d390ad77629a795b69ec66e51531b1dcd14a2df9f185f90792495346274fb1a174804e127061433ad50b77a0ae954e5a09034c39727420eca91267b406c16256259050abd86a8f384112e132946116fdb9775155769ecb82dcef9ed894194cc286d1e8217598100302c97b8478285324c90cd3e3116a6596566cc8aa3f032a136a630537cd99b1b0e22375ee7b6d2658f3b54171a0e3fce2c8b63054ca75a2ff458bfedb98b383a3edcfe1c3364946ba173ec73000ca8cdfa839fb8b0e9d8d51b9fbf19bc5572e5d63acb40fa0cd7020357e472e35e689dc1c3c654bbbd2175ab7ea9309e2e7c1a769b6ec3a31e55673dc893cd92bb12898aa37ea71cae478382cde6996612bf8c8d41cd9b83658a1fa3815d69ed979e56764702a12999550c564548af6e1ba9e349d8bde56b92366590fbf53a75339ea8dace119ccbc8b5a792af575ca84be7057b4d5225fa3d9237810124b6621e1bbc3257d253f0d3acf2b31157109923d55c67c94030076c0d74aa74bcb18e3a191,
  0x4de34b03b0f0c086d10749b4a69b6a4163b003b0d4abaab948ea3898917c7d2be90d4b60845a5192d5f32aa426010a8753f44293c3068d89e1913e254bd8d77927c788a00430d6a99b14c5bc5d6500218eb2f0a65fb3b4c7044aa31c6c162a6808236a40db55073913619c97e09b07447f648b79225df9b3861a3bf8e6ae71c1a95b3571863a37881e14f935b2e5e2ef2848f540d7703f4d05d0a8f0c4df8a0ca8135d3a2100952cec7d1518216808141590bc40b06c4a9516618498fdc74cc88942b59ce6ceb0b14688cd68e4702286bf73c10f08d614d13420e22548e87c06ca4c117b8a33643614796f55042123705e28d69f51c55b68dd84a9f06625030918a00e22e588b78877d69b9ff40c50bb81a4ded23746e017df73fb8afd7cd884bd15b5398a90467940d30c18c411ceb886d3299b0ac1a732160af48a76832131c268ce511cf63d2c946a3bd202c4d82e8c6599b359c18be54e8ed94e4e2ca265c7e6402fdb88a11c018fa83383a14e8da4ef658faa84fe87af79ba70217b624ee89455a7f7ea19ff0724de54cd0f722ab1a893f96b1aad79e041f03e4d5d814978547b0c8307807d473b55ea7ac6ce60a37cca96618c4ed1f912551f144414c1cabe14d87faa09217d2cf0fa955fddd39d96ec70e41665d0e0b34160b4246bc163a01b23e5c35a2f878090c208671573cb0b61c4d4c457e42e049feac4b020999f3c09b3c67d22ab8f35e704db39a690b07020c188b380c559219944459a4ab50a64d4573942248b38cf4081e11ab9f1162dcd5e5ba397eb439d977f293ea2cb789e7f0028e93d6822fef82a29067ac0e1884a01ca6849d16c746b0bcdc8c1c8,
  0x85f76fd4a137f0265f89c65e31628afb436a7674d682c47cec0eac319af9621c3bc09a4d2f0d4d7ae029a5d9e7cab932c97a4cd1cb0209e1ac8204326b094ad8b0aa09ab3ec559103aa4ec7392b04a879226b41152d2596cd9434bb28174d22742e036087c98b873968edca8bd5a5e04e5f8241dcffef61fb552f39b12db66d755585414934fd36342c6496e2805743c364fafccedd114cf985162d89c0cfe8cff014d1ca40cc6aa1a258d9fde011bd86cc292092a074156a39108cbb43db18cd64d3411f3b305e5e452de3421760490652ceab4c41ebcdabdaea38fcf00ac8aa9f836286ef58e8f49fd3ba7d091e34677431fb1a8f9527714ca8780159bbd75d087029de19fc54af0525af0032f1056fb9dcf6885c0ab8fc1f1f1dcac3e282a72ba4f2d47c6372ff957054f275417543607c4bea2adf62ebee04d0c69e40bfe117e0360ec0e68e9ce788e5fa2b7aa545565dbca49e2755c13754ec45eb10321870e78a0693f72091b9d1bee9450a92318fdf4e6a2c8d14599b2130e9c854d6731df1c4bcd617b43332eca1cf444678ea775aca4815e35d9c2853d2c95cb4ffd6aba17c22b49aaccaf83539ab5a227c9e5bec99ed3453dc7ff6e8dca986049a522b928aa6944910e4d958b417294b945abf75a86bf7fc366828215899c4066e9e6b3281690bd501aaa0cdf5b43f763504a0179de65c72a962faa75b264eb12cf8b814d610e6deb75b88963a3333d95819f49a564a7e688a05eb8a82e5824d6874180c3a9f8d7cc6a81747391a4a9426df4ba30b8e7e7f1f881f26c1262c6be788d1b0a12f0905ba5469ebcafba4bdac64fea5990cf93f93b1e99b28a65b8a248,
  0x71403423042874c2b355aeca3b2b8de402523b4474a5623a52e0cda7e1e87a4ed2a99668378f4535731cf59a11cafc4683925d1aa8aaa1edf5882d7362489e2729772373ce1c91c72502e0e6adbb27dca011b0c2b9b762ef25500146dc1a1a892aa8e43581c006fd60f4761258d734b1cd9984daea73fe4bf73ebf86d90e7c6d51c2b96241b256e61892984195da05613c6d4b034108703e961faa4b0eb8f02704bb2b2d018312de9ba2a290ea69e4f0af6438d78ae8410ef84d18712e16169412f746653b479e78ec840f3a4ad1fd4984073da4a041640a3d925acd3932d351b3e22d00a8a3d31c622e47859c449ed8891d96c4e9e610882054d20d9aa38e86b095fc6fdb44716221da33200fcffccae228d7b261030011a6fea14f7c7b4350e26c592c981e60ffbaf9c2c7f66ca3692ceff5dcb512f0598db12c7a59a40b4b1ba8e34e4f44c026809ab467053d5e4f95918e750ec92f11c1e6f58c711f7ab0a702c2fe8174241f9e6de4956f9cf3e4d371423ab46ada45a19494f21b71491dae439e1bcbe39574200c1ec9500a4f68be6c3ca1abbd48e1705e3088274210da3edc2b8c7122419f2598588b00d86ffb8169a3013e2c848b181001c997fb36d5ef024b45e119ca471275c2d52c7af95147704f5e3c465cbcbcc4f46391aafa1139284237a5fa84209206fb68cc646ffa6e8de54212431c901436114b497fa19b7f7d802386ba0cba5799f935b2eb25c8523c2d450c5b161e8176579b4bf8535ee8f782b1942f2090cac4779c5bac89833384fcce4b8f7a7821558a8db1dbd88fd78f6baa66a91d48c222b51b4d2a6c55ab3e786e99d06605b5362add144a96a6,
  0x4bfba4c35e3b52d3e8d63ef00ace19d12c78bb16ba60647c7f7aa4ba23951ed31e47e9283b324d16e3c3569c11af9239e0a00746a560705bc180dd0fe614bfbf8ca2d8f8d8267aa9cf4987b433996c7b119434a2ae44066ebdead45d6c063aa36035a9da474e99ff748d3474949261882b8c37bdf175e8738d86d92a501a3c05a2983c73fe10d214e051063209c064d2d854a76c6ae95c711aa024a3d9b302d382eb225d58f156378bfecc19aed3b8b55f2d4a49c6d3d85877226624ea170f116bfde43e481b05334f687c32e167a05f60595d20c9ba1d44a20b76dc313c0241bb13571203b7c8805c416e41d441ea170b5f4b38aaa1dd30bad4d2f0acd907f6243e3254f2202424b58fb18f4cec6889678ab79492c86d0dca0731f00e2d7e8370b5387792558328f808379a91049dc34eec6041d0ba703d997859aebf9bc8acb11077959705ec587f5720f3695e4e0d895deb4b63f726a5c33129adac5986d3801516d4a588d405c04cfcac84a914f10e1f418a46a0d428c499ac5244802fc6948d83297003dbc821981ec833adb526c373e2a5a8093c2ac6eaa861455918b4ef07a93fd1f686a317282c0758bade26df592a84acae8965fc163e008d6c13b220c7ab4466021fcc1ed770664037fad24375079d5e85227bf3ceec03c98eb49522f009d8787e801c214ba66b62d60fa60ab79930edbbd2ea57c6a0501e35127d213c650169885148cde1f6fc109093ab0e352ba19daa757f3a69bad92e56c6115c41216d84d081104b27b9921f2ba39a11a331450300f2fad79eb1908e24f6c6e03795ba3940deacdba0d4f6c34466d33ecacb25249f91068884c7e41cb4a5f7,
  0xa567c005b53d3ed3e7bac65a04cb28b351cb4510380bbf1491ba307e3afac227ed201b958f14319a06b2e1e972263e73d6ae0a9155c21b59edadaccf4abd6941b7eef113ec91e0e825e243a202c52a51e1272a94642a1c9e948b4a6da94d8a060c514f2892e419d25345c3394629e4b57ad333a71342fd7b52813faa5aa54e405f74e511cc8dff271035029b8e7ab8954a86142ae4540e3154a8cdd2f859688d85c0bc02a2831d4a70f62624e1112c3623941573c6281e6d4dc435e8bb43073e441cb9bb6ed924f84a5674892130abc9dd53e21360661cb63cb8169524c1199ad559454b14cfd1de4a026ad09750456d5be1c5a62a541f98c48e28be5e090ef511346cb313d7a5cc62c1002b74c7503bf151e4a8843820bb218778690ea3aa50d775c5d79c722a0150df230605193e3b88f38902b64c243ce92790a6958da3e8c4e08c4c480bc7fe3ba9c256c5f338d592800121c93bafbeaa6e3916721adcd43fa30fcb190938faf3408aa6e37d4cd80e3c981646a3564fbceb07d13464b3d290669f109388532718a2df23b3781ea0c46331246dfccd8989522531cd1ea79b020908eae7b16d24938ee42960d73edc63ea48f5f85401ef8d8512b583168771452c19a75b7874664fdbc32f1c0b598d22544ffc0fa7e50cb94589944320cc3e2f360e54da57770a75e245988ebe8530a8938de21ec6e99977f838485f4dc3db2737bf48861c131ea72a891e4b07559aced54993343a4619a0c5cfa9a2a8a6223e0c812b183ed969f2e160d48fd35039a9a6c8ac3f09e92538d10af5529c1d5ed7420397154d424fe7327a3ca18fbb22441c166ca537b791a5364ec0bf33ab3d,
  0x70e7c12ad27d7c525d931c3a64555e12220b322529b477dc621353f0a1ef6ce78c9cb0c207f614ee47e0eea5b591a15127bc3f05091218373019ae1100edf75508eb15d546dce829819b4dfd7b9ba5f0723982d4ecd8b3175d60eaad1ac82b32ff4f35a4e0585603b3047618f1212fed5d059fad443649e6dc4594ba543e1daa1909a06ff766c1d4ada8501825fa95305727892c4bdc21223cb1c221fde3c59dbf884aa61cb55ad3b10e0393a505ea6ab544d360a6b96962749b6a4a9fd995d812ef6cbbf41d2f1a51a4dbbf1b6ab18db8339f757330ea6a3aab49da36f31b5102dd30c2af842236d4a858155a1753bf573808c0f46e628e5589606d8cb8ac2a3348c1381e111983101557c091b91a1f833131d7faf4c9689d6c6ce6cd79362f0d60237fd9a1712bce88a186547c63ff01b48224eda7e32021d3d500f7629198208db698b529dd61a666820751285cadab8da80d2b38174f9243fe6d2e4b4d38170d616511961333789b25715186092185dbc8a5b10fa0a73d81dfb869c3e08f99961ebcf63930524e665478524bde9b06521d383c04c45d3339a4986d4bb44cf9794d79c3ee41af0e94d4b5c9db42495c23c985902f7542e7bd76478b13c288a2c54d5087ea00ae0410a223ae292e58dfb3852a9b1968aa51698239e312c418085c446162b894e94c2c15d0087c26fa561df08efba421101a7b4db40f3304285083cf498d219e568ea2ca2d36e86ea4bdf84f0b1269904d8a6808c8abe3d2c021d11740ca319865bccbecb8de4eca54a969f022f9c3fd00a3d1b37a058e28b987b9a0c4e598ee96daa1f865d01fd554c079773200259290774f8ec9e3a284b0,
  0x8f4cc93524a99551be9a485af6626c73d87a4f11ff439d2e15ed2921853258994f29af0538fe40376dd6cc7422991d80c40aa1fde03e744b3d1cef644ed07b8caf8693c94512f38fc1330eb28cecd13568c92647f8e9885423d0da296cf73e05fff04ac240b65121c7f698fb5c8f6983350564ca044b4d4fb0abac7ab5207fe721af1bf0633140e589ec8f01b82fe922c9494d27fd22a8ad6a6749148c6bd816f03075665f74e1d283b28514595128f1572ec491355108e3c01200ec6be486c3349e617aa9a2be54489ca0dc248c59dbd6a8e8c86b9a9247cd132a95345c4ee47b212927992ba5a43c82429960a40bb6c76269ebdc2ef44c21307c744cab201320bb04462b149728ea515c64c4ac9e43db4b0ea44d4e61b8111d4c9a803c2687a069fd3b8208a83ab3605aec93481c8959e50da2e65044580171b9b2cb7a950b8093f3084220b92838ed3a64b111486804e180eab21660c0a7d6098f7d1241bad3c4bc1812c4cb663d71a06aa2edecdf2ba0f3fa7a286babade523e42a89ee8326af2a98c264730aca88c2286100c72e7326ee64c443952264c1c32940dc9922b5da47222005f628dc255161495054ad1b1474108f225223556abb3ba2b7082c60e3d2e45dd2d6901bf02f478dddbcc88b05afa763f31e6cc3e32e5f41eb33f6316d942ec2ff1ec94f2a9e788e8b90fbaa45bd35b0d7a0fb0d7a2784d598cbbd325aef4e98d52cb00bb7da4b300d0aec06bc39866f90c4f6c627c6bf70623d8f242a985a1986415abbf15d829565535f0311cc43769a5d93934f1b76606102733713e6438c2056645751f2e6167aab1266984de9197d4305e644ffea80f52aba,
  0x4f2c6aa85e64f95263581404e3ad1bdc1084abae55abaf1603083fb227bbc95a11e3fe9ab2b22661629ff92417a3cc025c514a81822d914c139856109d75342da7b258778871b049f2abad688ff106682ac33ac05ab8d558217209c6357a2a3267940c1800343a1ef13bfe74ca21bed933be668562c6ba020f3a440a51c2b1b483d1c46a3f5b74432d4c65cf26f2126b2eabd4c61c553d826e0a47c3f1a6c0030f638528e39f5b6e0b95edb3596f577cf688436407604adf32cdd9c8ffcb40e67293b892a658113a03106fe399a07b3156996bc888fdfadb35c7c3f93668e5e816e57b7d577af3dc658963d99d28426b511ca6c17d6811390712c109c3fc02f10139bc53345c0c5a880f7cbbd228d5b813841f5756dc2f339c327aafa936aded2212735ac80cb5e30b3f7b08979022522cb685e165e77506773018b40f1140d2ed61df79f0688d7c3ca9d30b489c00c52d84c58d07e558af901bce88bf83394599f666f7e20cec4bc88b9634c295e1165223c3316a4620183aa8246a7484ec50e524a02118c76c1b5036422b9ae44d08772e041e3dcc36d9013a1e52a485f05bd101455b2fbe046dd1b58d66e99ad3e15c467b5f196bf743d070eeb0c6804595ad4cd8084325532062fb496d553d3d3f67594508c8d00b0db9e0a92760462de0335637cd30e5e3094f587439a5d76975498028353d4cdf14e02a610c08094242a34eb26e16106065995d64b3470dddca744af79079bd25c88c173a2823a2a14b47f4e15df179409c34aed691bdf139754ae49d1513a7f41454636020caa59ca744c4d6800d74d33020087227fe6a2192d984bd610661d078a30c989ee1fd186d,
  0x5e193b3c1911a8e8bb7b5660a561f1bb5197d4e30e7ac5e815680f6d3dbb32de18b3ba8b6f3549ea6c2bc231a1f8188f8de03db8c626493ae518e68c03564cbad61785636ffc79fbee85f1252d066ce6450e7823fd99dfae76e4ec540a76931784d6ec1c48b92e0078e02435e451109805b6942ab76b676da38fb7623bc8616d6a55c4a0837a92ca2880d4d918bb9ac9eb7b010b3cbd08f3ccf89b7f5472c9b69d663e115484cc5506854965a235271f1892a8bf77cfb58d20844f5450418ad1491ac2da1083bc734e2831fdb54b4fc68328f08dfc9eb691a578244a20f5b115660f5779acdd172acfe0f2bd4d4fc30f561d8d79ada1ba00eedebe5cf0c4e5ee4dcdc4b8fe76273c1c323fc121c26436a25a049b4364fb3d282404db666d9a534592f12a316f927d4db655e1d6a10f93663d460154655250d186ccc5dac914ba4c8410c01a4279c9f0b47f4a29498e0872a6259c3c8b1ce8848b4808d1938d2f1f808954d6618e35693065644dab3c413ad15b7c23ebce8a4cb9d6f4e016ca06aa8558c3c33c7610e5fca61637d3644b9e5ea884f9ed41b32435abc38158b8b1b830d0fc0aea90a228d1af801f2498d4dfad8ebb77ca76d04625aa494a3e891a74518419159891a89c986c519be12aa26239e161f9ba08be844e7a37eab3ed0f9b1b369c8054348f051d76cf0c9a592731058f228c3b6b90434f28e991f6270b19f42c0d02d09452f9407feb94b1015ea6147038f6034129060a0d82933f4268d714930547e5205f9c9ca7a9266817f825a80e0a41c5dbb3bad3a178023343790400f541e4ed1601f20e9816d701470bdd2abd693738ae972ea2bc3800a0287,
  0xb6a36004c9c0c18ed981d3c47528bfcb557cc2afad377f5d29389d5863c5f049e602b9c31d558363610dc36535077b2e6e3351e8a6ac3d0262a3db50cf01e39916e63a696e719ca458982911bc16235ea3a73a9f3e07ea6c90a905fb32b2d3be8e5c6ee1371428de4a298c8d7228bf179111104527f4533fcd01cc240a723e7c3913888490356f448102f7b399f968cd11a7828bc31b7938473c30df84846d15462bfee91e45286d00464a1814c8b849877d92290df46acc9c30be4ec8667f8609a6497fa02945766e4818de86108e1423913cbfbf09157b21cc89b8124af526bb52c4622c9d1d684c342cf369a24ecf088acb3727c1176e028a90c3431b60e06541a13c1e751e998ab97cbd1b3685b0aa0ae72151eb74701acf83d079aa303220a02f5801752944271cfd7b804c0fc0311512dc19e0b80dc18fe94b4d9481789bc44b24cf08214496b0622ca6b0e0e4e82f1e9501489d26f3d7c1f375341a6d7d41959150bc4eaa1104593222a70de8c525aeb113328e7025b95aa9e467438705d3c404201b476b8a75c1c5b17687f8c4e7f6d17734e10d5fbb562fb5be54916d1420448fc29b0e4139a4ae10f3bfbd17a482dce12d1f0e896c8cec87db971be48bbdf6bf84a6e73d8633cd270f607b7e94ede314fccae2118afa1220b836e3d60b0f001e3209defc90ba3246d6188cdcf2226fe4b89e45f1954fe639f0c03cb4e76160a96179f2f9a5480dafa7d8264d1954986f6b1075e10b9cfc1e24e84098d0aa2baa27e1703c3489db3ea3ce243a07ce1f89e9ee068445a76b440d26f25bfb8c33240e50ac9558588be81408b0c4a6724b9af4aa51f3d2e0612dcc075,
  0x9e92c56628e8f3403f119ef9529d844e6d09f70189a3bbe636c749ad33b126d8ced2b86569df94fec20c59b04c266ff015b10c67ac89bc6f889ac50941065e742ead22f74d16b4a7a2e3045f8813090b56c8ff2067723a6cb7bf8f3d2c495705c00444fdd0560130a4600ed9bfc9707501f5362b352e90840623b0d5b4260faf92a90b790550d7155b4cf76158607349c227c41a3dcb9d615274aa22fd6d600ce59521ceeecfcac629e4675d1f303c8103e483ed6435841bc9001dc189827355ee54aebb880352cb330b0b6501ba8cb7d774210eaddd2207977879ae667acc42866489c44c5b1241f0012eb750d8f94698bd166bd271717636221c9198ee2a6167d1908e7aa5d67907a6a35f83596ccd1c2998647e1ad6e9523642bea4a26224fb863a4619fca09dfb274c0c5809bf078fcfac71b82a209395f9c03298219773551834ac4f6394c4c2d42582c6c0344a2555c384234c58ef906e211c1c329f08f3fa51f11a782ce74c7f8f110d11df93984949f2873f4f56f0453a17a31b3536714af22f122112d2da96a1d24b380487ba35ce6210c7a8294283fa10a1508a44981e36b4c937c0eb20cb401776dd29ea5d8060038990025026c8e022869d97e73b25d796d57c62dc0ac0244e4a92010dda77971f647bd75908e83a3b3cb444da6b6415b3c0a04553488bf6c47a052b04e01746514bd3b99a0eb926004a2a133982a21d5207c5742f9f8105806b558b83df8acaf61b064a30364c661b8217343cd65b19bc6469161b3a6a25c67be6c260c8e39a79de5814193ac65a16430cf594ef2a8fa776d21df0d634b310b8a98e03ed0c5ffbb500e9871eb0c19a4e2cc929,
  0xdb18f6eb2079b59306afa3878d4dee500f127734e75b36071238170f0d6096501c158da4aee6c9f84b68925c33ccb69e3dad05f829ca99d693122094f2841baa61359f8086fe8c293a947149d55d49e995049c799b9de614cb44cd5a88ecb6e3743e3092db1c3e6c11815292cd92daaf90da6644276888a092dfeb6d738563194440857b41ac16c8565774f1527a5e9024732920fbb102e525a55a1b0afdfb36d34205aad7dddfe08214463a3c159dc3ed8ad8231514cf5f9aae2d3445900e840c3b44b2b069c33d4be343ecfef7329c07ea151279017123b5984087153fc454b20bbcca6cdeb2a4ec419b82ea437aa4fbf8484e534d115fa46617a25f3c39990b12205780c8a0c45b91be9d003ea1f7b0f4f36ff0e98296589f1eab6a90c40467a8b4ab8c3139892a6ca23bcabdef11e1872006d00d3818fd61f94dafcccfa4ce5e2428dc4ab165a529da652f20681b7ac2b136eac77c8eb1e3e67b64ede5adfa4b6620e158abd1a41cc10f36c6d048822620a30d2cecdb503279497d2c824f6c58054aee454b4656c5dd1a543f86dd56ae65da827aa222202c0627aa6abc99f2772c548338162d19d144a9ac6cec280cef16da67c2c68faa4e43457a518373ac3a618106b0e738e77a6289aabd60478701752903c67abdb4c87a51bd24b4a0f6489730b0c970ea6162becd5e6093503f5f863d5d0293b26e2cc9b95b15060736b18833ce51deeaf9cc9b0264d0d422acd1bdc57ce1556e9143fce4388810959d8cf666359f63fb744af6975d6b7a98501b4273565c92a4834463e02d24671cb546e51c0d47482e95bd95b194a1585d7e5ebc927a403bb741c9accf4d53bc6,
  0xc270b5ae1a116c715f43950db16e5700a03784e7eb0a9483b62b5b4805e5b4859d9892463411bd3336f38e3410085742d8060345064493ec63c1e711a520cebaed22380e0f1488e5a6589c8791becb251d7b58f4db2b8129b1268eb137b00865de20d76be0f0e2281f6f33482ccfa9d3255948bc5242df950261626c70147e6d8487b1773474702c8350147459b297f5637214df709c9236e7009c85d7ee153c917a7046ae4ac643b6c6c1269d12452aaded3ac43febec0c68fd228e0449a4a666d5c8537333cd7cb26fe691bc35367b911ed541a0de62cbef0c9112d52ab12434d7f5442c06f15f1de4a2f83650120cc43c9b6a2c2d55b8541ebd299c3becf861360108a24fd350e3a7bb84ef259007c880bf8c62300e389f7316cada4658499bda44e4cbd50a7711616d3b16b58bd2f712325e8286082f66513f4ced39dae4b0c7d55b80696edf3afb0df4171672c875af88d3e159b2ed248386d30850a09b3cd1b6fa60e528b309ebf015acac32831d5f744e8027813f20b0fb1a94e6700d0ba028d6c82a5d55cd29ab93ccbab86a34d2e3c7bfeab3aa2436111a0e376e0311c34a6f4f2184891229594564d4f2b806dc8a65585f6128b366549956137db1ac0ecc38d395a114ee348d92027d8147bfb3068c143471a9249329fe6266149bb3c25c0b835b94df8e2c088e70968312d134a00ebd7b3d09415357c81f93284a4af49e074f5323e9defa9cb786cb845ed507a35812105fad9edc8b306e548e41642810b2aa938a4dc73d3acd611ac2f44ab3a60fc4c9d95665c4ca4953210f8ec25a709e5f2f254930b5d7e6a8c1ed02dd91e97b09ed257cf55fcdc0620578f,
  0xa76677658da9093164469da50e6d0eed32d0214caa38f655e281474a03f2f39010b8ad10b2f273562681e2f42113fd359f2d600473073bc9d4bdf55b9e0fffb4092c038b946b0ecdc9d3850381ae1d2710613be2451f5560dd75e4c6327f3237362355037e29710a3657a919309d7fa39ce1537c33b48c978cbdab21e6066da029e4afc2d102c25a80666c98a57f8779ee239491214a3cd31658b9a3ce3172dae11e7f84b2bd873ec78f097dd90e0e42120339b398ff60581a79c325d7ba9c642d5740f7937e7e5ffb402f39e6441ce6c20a68d17c87e12d461e83a7acfc64440751dfb70392e308ecd452b6e188d3a1bb66696822130176775df264f8a047741fda8073ad5347549126cfbe74f0e7c4112d1893eca5846c61290718c52ff66ce2507408008615d6c8edd2525e06dc4078c44e4b26043c70185dfcd16a6c7056ac70d235da1299c6f8448b802a5cb629ed8dbe964b73678ada611c6201598b04ed4f90193b3a25d81a3a7c1f25485d816c8c6b8a43c25d270155e30723d2e143cc22e44c65aa9d7137ba0af5b87736d9fe626fecc7f094da27dbac14ce09ff47fa48254e17a7dfa069ba526d5beda42d72f04790a2e9126c14d61e65523988ce14fdf21e7e4889d6e14e33704beb531cb783d70f0d067acd966ee27e3d639de3d7042cf630ec85806e19ec85cdd8bea723fdc97ecb8de09ef6b426d4e3bf069ce8a0fb1478e4c5051d781ce2142d9a417548f959a472c51a85f214b59a27d73183c022b9455bc33d7e2ae1a1b354c68c1821842f36508cb7b2d3f8352eaba47de490175763c56a41c3a33654155792291343f57b33de0baece49802e25ae227,
  0xb9f327648f9b8205f938c0c2f7c8ea78b2f446022ce55f687cdb1c95acadf620a862b6161ca440508e1e5498945c0c5493e26a39edc6cd504a67060aae472022ca9c0df4e83a15fe91c52c065c5526a5939b8938581d7a2cf9e02ac005a3b1c92e604ea6d63232e28404711a3e889021cbe21d06544d8cd3841886a556089531c6f1a19d9358066e14e53c33675d3174afb5f051d853f6d4cb86715f2ab5b9ca7b0f9472b7812c12294bf53de8013cc457c326af5e4bce8e0d1453b62c2497ef48f86280ec8b50415246dbae507119a159a3f4fa824aacb9cbe466c96098dc3fe11908b4e3032ecd922d53b876b1f7102a6150399e69079e06f26e690d58afc77f4da7a2e8d4b8363cc3054d0807c7072ae8197d5b01c95c9d6dce192541af1b90dc4a3b58f665bcaf3b2968a822eec5fcb243b703c7ec75440740634a0654de56c560058c0fbc654f32f79331c7064b71b868ba06412fcd56fc6767124473576a0bdcbc08e143f9f7e9f32a3a4bd32221cf980f2f52b21ddf8987e2c96930085cc5a31c5776dcf46b65e67dce69a925c8b2668cf295240a0331e62e6e7033222b90c33f364554cf00a0444e29af7b319d7904d760cb562bb361f2f56d7c836ac2e30c6801861c00ee0d53ce0ec9e0e85e1c01ed535201b9d37118921d55d0162babb9859f7c83c608299ba28c5aa0d21e5d05b81a338eabbf29ac8409072aa5d1ff7c14659aafe551b0a3da35dc264cb8c4b211572b486917c3521cf3910d26ff324847b64a835dfa7f20dd204d2f84ae73e4452c9882c315d806de772bd6663c2663aad7068bfcc0734beb645d62b506532489200c8d2bafe185f915d812d,
  0x91ce100fee7ade54e1892bfe800c044bcc6df199e8724c6a37751c1424ca04fd9fc0fe3ac2f35a1f93a5b51ec2a276927284d4cf84a01061b475d563d3653810b9c20897627d6689869a97c516eea31c26358a2a92f133b53efc9ffe40bd42650eeea7e92f41a33f72d9daa0a86cb0bbcc1b82d8c508edc257d54834115c35d3ce473b076657736112d2ba1b4190a23c7b1af75efe4301f1604e256f2e64d225efaa1648845d9c1bcd07279df4a73c417371b50481c0ce0cd3c17fe2aed8013ee25f95799ca2f575c89d06a44ff9e12fa607ed14223983c8cb0f47ad986abc569db882b0696a0b7534898bcaac561acce309cac328e4aa3d6252bfa957f605b2b47d2a6fedcf780d831d411bcef18e5a7ead202567d6f7fe8806f0ce3c99d22f7092b3093feda24abd30baaacc72e7933b265351b5daa0d33522ca0089b8815d2005c93b65495a1d72b0ae13f291048ec3aac67d17b133e287ae62c683076679178133d518bfc8888c0187f315f21e1286a3a69d0e914fe498e18d08370969ae74ab7c2daef6664e6a630cad61238942ad70be7c2914080ca6a8ed514fc6a255448c30d5cff9f567c0d7fa7a1c8cfb5264dcdbcd3b8768311e55db944bf95301f4cd68005eba8800ade9d5c0642a6354a693a79731d998d5d04618090f00cb054465a6a1c140e53ae8a5e35092e001d30a688cb44b5270702562c9e3817452906070b56cddc2170146a97945ab56d6ddf138aba46e5d12c96a70913cfab8468f16635abce287ae553948a5da9908122454c3ac19eb84ebe9941306640f23f40d02378d7a16874753e552454a92309bae81c58a3b537a57fbe017574c52605953,
  0xb1ed893bbce1a0c4568232aae4e1ea4953bca21d2c0b22cc893b4cf7223c2428fc4a3d61266a21af00955dde0f825ba5b8b93204c17873a786a98c8a827167ff01a343c422401fe36dacd9a73972e2e05476b4d72e1019c66fe88c6a537db148ad0a6ff9664d99d1905416b358e26fb2ec1ea0d4eb07023e3d3ef1387c6cacb468f972b75ea5cf31e1a209bea7bfd0ab90932eded39a4dbe989a55b98e541c1db76564e01637692d73b78d889ed65905a1f9ab3cbb0628e67b4099d4114e4a3b84fc1a3d94476f47f6024cbdd78b91dc0e04b211c8c63c67a76a2b3698b741a301a244475c33a8b28dd1dfc8d459ef42752458606029cfaced4e7bd614f193c2698d249e904c1e10843767ed8aadfa1510a9e0298f7e7c64a08290da882d784bc2684ede0cfac1ec181d8f5e914496f11a4b42855d8609ce36a4d090995f44bcb3c6d2524911b8c91272990c645fb282d5c56634a31491bd12ba4870ffcb1118faa08b7185bd2215e32991715b9ce189b2e44265929b2583aec97f379f58d3fcd6517cb746b458e556e711df5bf1a33dfa0ce16a1e5109a771f8772beee2759d1ec003a286f6215881b6447510b8a9508deedb677937950dedb25e6ca3a6f668ec052cd6c3a2a6665450ac0670ad2a509ba69a6d356f0341caae6bafe2d2eefcf5a62ef08441c12d9b53dd417647575d4fd47e1eaa00b43b333f333164612c7afb52bae225126391b6c3311310db01430b830c7a004be8f0923502c6ca64a088980a046768b4e45b14849fc1f175af33480360e66bc14a181fa3aa6c2f1ba466b393aba6d44f498121be40f087196fae0e7a7f5eb8d9fa4d6e2b4bca4f1332c2,
  0xad64a567a6341c3a3798e2e15f386a8b088e5c5a1f2c636c225d53337834e42d7c60fe9028e4a183b373dcc4eb1e25834f89632386e17576b50352653ea5df2ecbb7ca6becbdb8d45b39be21185dcc0539ca42128f6ab8af5008e21a4b0a6a1643e1a872c104abcb581da93249d0627d5e2d032a7406a193c28acbc85cb9377164c978451a0d03235644a98c9dbddaabe964e554537bcabb8a554ed5f9cc3ea89861cdf4429e05d088109702b3a0b888b57fbd7297a09a8b741e85a1f8a031706ddc39c4772d9f9a0f8ae1f024bbeb038d0a60a1e80d98b45370b57ac0d12fdebeeb34c42d2024cbc11e918eb27a642c42382769b0630e6c4a008c360de7064438b57abc61211d955d485570a5b265151f1033304e3e4156e918d07c317b300d444e583756087306866353ab05fa7c8f494e156b5c52e0c19507b3f08ea80efac3bd02ac32150471c4ff56cf609e64821203ac3adc176153b2e432c4a809def305ed16d25f63c944f79b0cd57b2458fbd57f641d46aac043ccea40c95a742484043085972224f8ee195642b8aa14148a9c8e90f409183a91547418268b844d5459a208cec86fd220c1c0996a00ed65682a9c2190d3a792e89294bd5f40eaa46e1ec40840514c46c29dc673264cf50956b4a3e5d4df97e098b8763a63f0ac0eccf5ed86f1894ad00c59c0f388e1d76efab277caae7b4bd7b696e08afe87aae3cee658c380162ea1f00d9c300e4a7cd618abf2e2b87b2f2799656a7023f8f261be95228d5c4919e0572524ee49130f8d296ac7344ff20304abcdff6f93ad3d76c2cdc891402c4c14ec9c38256c517c9107d65c76a022115635287767ea5b0064f4,
  0xa7dbe8c77c88100483329ae669e90dd838bb16161caf948084d68dfac73896a8866077d248cc92c8eb669a8e0f549fe5e7ca3b330eed6369c87c5994deac05ef8b38474ff6d0a4ec476a7a711332a15ab9ef131c7e152820cfef235104855596d73481c06df63efd14745e000be7a892d01c2a844e8df5da0500f492902c040258aa5d9a1a4cf469ed24cd13d24bcae3da516786cde3190499e6edfc18b856428e04336a47f5551690ce44868ac718e8008c31f0d72a395d228d19530ed63d7340f0a2626e801215cf8416f2cc432a9ae67e7b08e22270d85075ca6944035cea0939829647bb0bd4c41bb72c026444c357f7cf349819ed1455d63a91d9c1d16421345a61719efee0eec42e3ba468f674e1c33b76ccfc04132c1204ba985c684968a83a4450f2e6c54a0a3e033f53ba77073ce8c08e27c54755369c08f02cdb07d9fc1e83dee3f7d97183a17ea5e40eb6fd6754554b5b8a62a6fbd54e544b0dc57e76b914048fd1bb245ed50fd9222136161ae0eaf8c6e28fde7ca8b7747d878e212f1e529f781b4f18a7a487d96ac80dd5035c59923aba7ad05cb253275b20faac1d3eea26c90931003752533cd802c1596ce2ee7f17a6a07f35a5ea3f94c41a5425bd10eb615d2930cbcdec9cab19c94bcb13ed43e34b5614dbdf52ff964038ea4ea06b345e74b37d516b2021037cce24b6f8aaceb54629c86d08855656f0cc90809c5164c0cde52443b544ad63f3d29bf4440263dc205adca1e832ca34c5874c3aa57940ec94158613fb4d9f6a2afbc71690d99f06714bc879acf20bd10d44095936d115d73ce194f99bee9a73c0e4449593108482e441c02a721b23b2f5f0,
  0xb34bb6526d4459556285224f33e38414bb0b0714044b7501898983b17b169ad3f200138c2c1c2cc1e115f8e14a8fe837c1895dd0d87db47587178a840c7550468006d3241038730fb240c6ed2e8bc67c9ddbd1126bb6052cc3214d33e82bc4825d6859ac201f1898e90f90e5efa97b0a653e1050142dc1e1f425e9558fb8c4026330797ff002f66cd445ff87bce9814d534f55de1b504fc061ab73021186d14d31d8c48a4b35e37651ae45aa3f6201f0764fa1f8904988425f144da3a3e540ff420ee8522bb9a6f2f4183870276024b035187e4b3d528f1c9ecf9857a8ac8aa8d2e478c1ab26e0da3cee1f852cc69bbb126841cbdbea56a128758ece4564334982da7ac22c27d69c20820c0ec7562677f4d1a5593b1b6085e6f989710219f09072dcd467beb6d56722723062a8f9813d8140cbd3d0de47ba1385aabc17445ffeb0e43536ae219796207b50e6a374f4530987b749668791c61016d0952504f2c069c09286d14f42b6eb58fbe317dd372d15f33495a6acbf9a9c1cc027a32e2af96df7abb3ba736172e4e307d261a17ea520718d98e7b3c4118338fb1ade07f0c2bccc7de6e1aeb0e491b32f12b14a75d09166f2a9f23df385ec40d8488b0c62582cd2ce83958347bb0aac114624119001b15057b00bcecccb84c885aa78c898798d7da0fad867be2a9e0d1d243bfb22a7226d592529adf0f4d8d8cbd78090bb656e4b732e7c9d7dd02f45f675473bf855dff053e96ffb161dc4286e93210519849318d6eaf4610244932ed91401158252770fbc2d7466e5690e8687135515407076c74662fa771a0ecd363a0bca354cc19a24560143a4a13d3e7491ca3cd30a8b,
  0x3a7f64a125cc2287f5e192f958701141a219a686f3714a4582efa8f9c38fe8571214885b0aa60b5065be9156d9d52426c3de6c7f1c7bfa042d1770ec31c0e7ccbe31868276a33fecd95abc8b85bbeee11cd35f29e311665891a40936ab41714503406754808e8417c6cf7344510e6188c1807785d1c6596602b2d5f91fdc2c5ccf180c045153664a3df8b6dc350336f8e47a4e961a7c6e1c6490cb5a811a600c49d917e4f8fedd0c340f847f36500151471f1c78c3e163422d6a06a021378bca02da6a53668a0e05a068d3345b2e22accf9fcc68a0ae6133ca3c634cd31b4f5c76f4f3da1ba961a23e4e20c572943634d6fd520d24f945090067d56dedb6d4aa65baa43cd0c4c504f51184a0910f04c6023d0d7766c0aa2fe4470ae59537ebac56feb190b152c9714e704cca6f5cf1b9061bcb136880c3b7d6d70c8e7a594c8bf82dfbb1956586dec6d7b063b00dc140e95edb7c4cec9e1a74c91a699c414796fbc23ea3dbd312751d2ca732c33c3e66a5b2e09cde335edc97f8109d0b2fa4bb5e83d2541241b3b608578ffde05722345c5013adaa30b23b0af71056d0e5b5ec95dd88362d945944ca4a1c78b4e8722da4172434d06f48b40440c0b48e55c019667c7c18884a286053be75e7a2cb6410db2adf20b3e306e39d36a38e40d125643b5dcaaf86e784a18256e11d6fa35d68265e3a39388b7f40f712d0fe63a5f473347afa64f342786a1fcf18094c17b29830053cf4a907c941290235bff696caf69cd1ea490c401f1127b39f3e9695838a39bc76dd5d1059e4dc0a2e5aec7dcac9112015a8a9e4cae794dac8f283ab1489b5a886b1bd7075c326b816198ee94f24,
  0x6a1f03150dfd0d954e26fddb52db876011b067400f337f5a49d29562d851be5aa6d063dc978e2a9852af862b8d90eb5645fd2b61c4771458a91dffeea64d636a3940a69e3670f5ea6d837ec64785a335a1528136378a533342a56a577179b5a6c32865682c55d44c254a0016ab4990b0f486ae5a0dfa153a44af0a1ac8ca3a6158b8422bf825932aac665dca1e96a5280ab9b05b4ff0230b057451f5da5afacf2468de062de7485aac34233685eb797ab03cd89d9a9eca02c6e14f28823389d1f1fc2e26c7b3422164492c12e6a2e32b70b1c4a6b0e6542f53266a3912bf63da821b71f689b8956295473acf2e308908e7bf6c6240935f836a2516f1a14e060f6030ec8d728dd05ca0c9a2de407ad100a347f77483ca67e0c4302954e73395aea70e2f77869fba78bd04665f1e9a79a1189c4dbc621cd010c043ad0847450b739d871130a6aafe988ed781b524916f06b0cc6dcc1ba7388763ed2244deaf16d92df0b0efc55324665968742c11a6a28f9a9bc4f9850b3bacd672fdc2aead928da86457564e282d9825e153531802c40bd6c0104cac4b8e4f5449654a38ca8088bd5c776e6d7ca08d38af89d081aa64621e85731c2477b6b5191dfed9a179e82a8e88d7d60053baa7aae2945f6c93acc34dc7c9063d3608d29aa2701296ab282a434303dad12c03000c8f8b8b0f01099414865252aec3dd49f8fb64fa4b6148585c0826894ef9727d0946e1b8e43898dd4cc9a8c00e36e5433656143ab43923fcd40dd8950ab56197ea9208e9d7a9166f89771671479189e87b763d31650d555a8152bc867e7d379f69f6fa3e508ee3c92d88de354b39b4e8ec9e6eab6c20d3d4,
  0x241b8fbfbe5eddab74ca185d13fd8d564c7a78701d4475c6c7f8b195d4c3bf23318e48b139269e83c2301aac634b64a8743a00a998fef9f9bd588d7576de4568926d3a6da47dee48baed7b8f27f48ce2ad8dbd20efb14fe125b00c9eb9e3e257a1b3ff314929a37b58543f03dda56b284ce929a680f89987dcd8200967aa29be945c457ab4770425fae8dc0d1b0e9a9173424a903943bab764e38b4af8587ad7253a8191341920cd5ba9122b7ef09e6e73cccb6d0a97aa69c15adb13afdb3588114d7968531e00db1296a6149d031a25022152058ad4265b842194aea81959a8d76ce6017cac4d91086a632d253919f67ee4c75ad1a3ba854fb144c66548d6cdb62224738e9725fd977e0dd64e5c90fbe741fbe740b31e7ea562924aa525c256088e67033a35697252617c4fc94ad4b860c7a2fefea675b4be14de8a86515cacda26fa43c442450ca7dbac3424a5a31e1297176219e739e4ad4de99d531434d5f4c73ded8e11f43e6037f5c1714a5cbcd0e057d36a285a9a36f893945ad82cd2d8bbe0053a862e42d0aedc8124774f80478905354727976fe6f2bf0fe142e1835def589ccaf6b2bf653093a939f4983b9ddd7b16ee73a360b7217650cb9dd25c4ce68b699ab1c6dc82dcd0bd0891289d0d805d28ba3d051bbb6c2c56088e1d759633a04bf61476b8f6cc10635d31121ee2f31827a786332645b0b1f9215f733f3c811813a8b9acc8c55cc970a0f097c8baf46b5063cf0c1a991e7b3d0bd33eb4bd7796681561b76a60ce2c10c639c39f12adde1eb0a3ee09525e4bd4832958765725d4c398a6e99c273bed5961320fb269ca5dab8368a6c0da4839a21af808d9,
  0x30c3c5bfc2c8630c9da783d20d9453163043e49d0da530e9f0ca01cda0fef15c659b8bb4d73b8122228b407e404354115c4ec7002ba738537367c0c9fa6e7265ae88f6a0846b406c2a013ce902e550d6264835a872830a364c0d9b01739e12030294e03cb07e9bef988e233052a0b2a3db509ebb60fbc1398e0a73557e8ee4284e715a766f2a9025ae54c19c22ef061ac852cf4c54e587475435615935b8004aced62d82f22dd4f0d1a1293b9a86f454bf090d82b9d34513f9e042a99ee12ae135311636e94d0e1256ca841144d9f43faf86df74ebbd460d2c2942681912a4ca36517e9584b8051d15538513a60a096a65ca559f813a454020b3510a1f0301e4a3c07acca4ecc4334ecea6df838524101dce70678364bdaec4a37b4aa5b204644f0194343231641d7e9228c94170c3ae5539278766a36f0c2499009ed26d12fa2b4301825143f328d03211a341181cb6faecddba5225968f86279a74323234047be0b9515df7b0c21a4e5d2d78ad98718fb061c7ded416d95f2ab24a7af730150a75fb1eba84770c5d944c80211fcd5fe7442b36021b05a500fadc4fb7d21749d8378a8b33bf709fbb21d8774d0edc95cef452cf5f135dd1610d74d5ad56a36ee73cb4d41cb1492878ad0e49d230c8882937e74a4247427952acb8050b8d59117570a2f2eab88294a1483ed87006852f365a9c67d3c8b9621da27b97141d641ff39ec694ebc2c6651b1278ea9ed9a7d8ef6409d9937ab609250e0b3d06e6c065351464312ce805a5a66545489a4e232cc2c01109bcab95e444c022ad2e05a9a80f95fa272598a4fc4f1fe3566e9ef9235904e455154b6a6a523558e7e184e11a,
  0x27787857cda3e4f5675367249a4cdf9747344148fd5dd09de360e09173cfcf9055c86b56413503de06638b00346a5b053e258dd660008bfac9c430d8bdc7956569df5271272d3659d92a5aca040e44faa69dc3feb10f200957b95939aea90370447827de160b743c5a00d0323596bc31ee46d6960a3ee0619934ad5b8f879e20af4d123bd9d94724dc86ae0564ef1a349288cd2aa75141362b2caab7dc4693842c0a6b628dc1a400362be840a9573eca9a116061acf54e587da5851aeb89f4bd2f0aa5bd10407663b00cb931df31573a24a01b5843202abb3ec07be9d19a503a0c19e7ba526302cc6cdee50b70053bc22fd241a1296e346c4c789da3f8400fc98f1deb0719c1aacf2b002030bb695574306fa0aa17f1be505952b2c2483c9348342b52ba2894007d751ba275a9c1c6a1c3bacdfc9b6a1c0ec28cf0eed4441c4e44ac7a6c630d19cd00487762876dd380c4f89ab5fa66d6f4247f26a3155742826febf781f622a472c192b13337c8fe2b3fba42d1cff44570240509c5e43c7a35816dd83f8524dce8e019752b854671ab903dedc2d7bd52640ad2ceed3567cd9f63244552348a987960924c0c000bbba509ce31aa02c6683975a005507fac5dcd2fa119468381c1d437367904eaad6373ce48d370c5e242f0bbe87aa1112a7845ebccd333657614753d08cdd86232c6c4a49a5bb2a9a30197246d3f7935f0a74d46cd5c10e96695423b3c29fe0c58a0132c32e735aa7aa2bd85b3803f15a55c12864628483dfcd60730fd04a941f964aa02992c36ddae8953ceb0be7a04cd509cb018cd68c224058c5217c223133ac6a736c16ec803806d7aed6db230ce45c73,
  0x2aa572c575c8a9239322db32df5b49d7fd3ec566c78eeff42475cddff945148693d82d651eee7f62f1b810deadd36df6a6ee2110ccdf84229481472c5e30baf08628361ebea76bd545417918b12301618d9b561c580035d4d7a55530c08316a8a050ff88914402be72e504e133ca591a4c905560559f3d8d1e0dfe01946f0e3a0d3bad1dfaae2ce921405c7ea2cb4237555eb46b701851e4026e02817071ad9c57c61982e305a6fa23d63313762e7039d579400188c77a677d1ad6c579f0a2bd701bb1d9b7c4d5619df141836a70a27c01564fa0ac8cfec120ed88519ea08bdb5201543b7a5247059d9cdb03e4491e66b5b6c8d348c09060020f176dc3a853bc10df0c9eabe3c4187a839053163af5e0839df9c1fc92b04ecd63dc1227aefe7610347e264c2e46d5aa932412c1d2a1196e712ed7b44973a7a7f9c182314a184d0c6ef3a661a6a46de8e837ca708af08d4b4fdac0f48253b560b056653fc50e37125244ca637718a57fab494b434485a54c50450c8ece051658f314988aa9b64ca9ce70228417f6e621ecd3262a390a168d8104360eec59b60a01d2b67800702a2cc6a0c0e069c6671937acf2abdafa1e5acf6b38938d0d0533468316ae0ae8520eabd3d567b0732395e35433f478250e5ba5cfca294ce7fcfc86a7149e878b163ad8aa9970f1595b2baae6ca2fcb63e007c94d0700a88d76e24c7f534821639af64581d619c4a74c0bdf0a9056b72d4be248b9862abb560000639a18b1647abab00bec1960f89984f881d5eaae46516a4a837c58efd3341d034264504f85a9eb5d1c48449a7ed6a32200f18b71525fe7311980f04b0939451f5e5da96b2ca68e,
  0x726f73492979baa1ff9268bc5e291b01a0176f7aa2ee109643ad412dc21b28e3e5014982a20867a032b701a962cf6aa0fb3853a0d4cac2721d0b804b325c3d6210f53987f89262106f601bb2987033d9056fbb9e98c3d668f0435006ad2bf93e6e2ca6513a52d69699791f09d7d2ace8698e9263a41a2523bdaa2a69775d3235cb15f9fad38c35c41e921539d503c905a90d55683bd9d9d97c0d93843d5a6a9acd1a3cd65b1e06c73d32e58cb51343e2774ec53827a5294d5d5c66ec63798d10ef1f987aae32aa52bcce619daa584126be7b1c53b310e3de52bf2948c52dff679eb9c9a8837d499a04cec391b995b7c47201428df475e13851e5a106b9151624d5fc8636c79ad4d316601f590f08264be39346d07148ab2503929215daa92a0ffbec0d921652f5cfa41577599e80738325cb35735e35348e3276b7ad27ad84e71bcaa230f3cdc84dc9d908d9758e285de1943a0549ab3e0ac688a4dae982af90e51052cb67b553b82f4c1830184244ccaac3c8b362a1ff544a03a67458bfa81cb972f7c9d0589d304bb0900d7b6bbb8e8d5653cd6c3889299807d8db3c2cd68bcd3a00a942ae3498704218555696e51e5dedf096f623e6054f21c8f159afd4019c79b15505302f81173c903f283dd8b9984987f015c6ac92d4aff865e34484f4866ba3055602bce09190011a55f55998934fd49d5a42786039843b38882f33bb985ca7ce57b810d2236d443b584df3a1ac10ddd3567b8029cc5afdaf021047562a4989a9bb32671ebfb1d198c7f89acdc5b2e7352d46938ceff506ca711ce261af198e67ac123ce293a8ece13e441ce840f68a1f0e2f988aa2d6df459234da9b,
  0x27d7f5412961933ad5d794acc4361b12fa9c5c5f7e4ad920cb488f9a1a831a170feb83933eff11d0551759e64d97ba66a3a8919e103daa305a9d2b136850c866ccdeab0de2b2d7675e3037b3393f95817a2d0e1ba5169ba49e06832634287564d40e1029050bd99849d71c59daac36890541112e03b445228953120622467418846d8301f63221b5af997abdab2918bb525cb195f3751db46834b4d408214dc160e895c2cfcc1d94abad477315039d28f73d409ce6cec6b2d5e34574757f6fb365578565b81f6784258e0ee55a0ac11adf714060995445e8404b36423d47bec74c31170c2370654be0a0ea281766d98ca5fa114329521839bbcbbbb427530821b5c4f46060945c8027c6acd555476db81942e0c0c1389180467b25208a4118877d4a26b5ca2d47e102af95655405265c65e1b1e12897939676fa74ab45f0d561ba852b2270625490255349b744591cf0cda00d0232653823756ded8fb6148a579f34f69819d57156f66797a43fd01fe637d4e7c152b7b3a0c56885b461132e238e82f5d8e72937b15b4f5d703d547d31754b0829b6bc54f9045c2ebcdee39d8c2a083b86918c6e898db7067aa2b72aef978d550aa34f7214bcfc34b11a4f92dfc8faea46a3197f08aae734db20bfbdd5649874de6eb7e790ac5e6a9eafca7321fab6388ef6b90459dcd4188a6c770b5ac8c5d5130a8a47713e94e21da4322b406aaf35b166201a8ac8cc52b9c2741b5cd214fad7b29c0dd92a38df0ee845c3f22c6d16756531087938e7c3f91ed33c4b90484f2142da352c111134700cbab0ec95cc4870c42ecc9468d2b4a2e68240a0e1082287592efa48122a57d6fa0a7104,
  0x944c366ec47da44be0f2d8cc740a8a1f68eedf894492c2d86814535aa7d124ade2c051d30f861d084bde7eb0fa881b390f236214eb43951b2a4bb86bde51f8e443e5e5d440a06105e378ccc8a39ce375b9e386d4d74a402875f4825a59df12a102d64f14371c2d7e7b28c6c61860a0ad55ed1ab0932401681ecd2d4574cce366d551e4fced557f3448fc4ddd882de1ddd8878e8b31b4d7ec0cf6a6041a310bcb53b01348287d85237581ce9d58b4d731f8c6d79d35c882ce1420c2a56e561a4107ece4a3314252109014ec3eeb980302c118da017085db678a060182d53729a21e231007710e6651719c0ac8cf412686d2cecb331bf972ab6e31999cf921392d24277b09bee8270bae21737c35139839bc02a066f4fb2c380a3612e2ce4157550c011cb19272461972c5be158a74230d954891487a50f6296710959279fea2bee44df05e85357ec5775d28d86363f6b3569a3b79d8778f7a6ed18a4db3ce78f4eb4a9f4fe2394b7c7b8d95c3ac999981c9101ab92ed80465c19811fb035413bdc56a53cbe9853c0166c15398f878592c9d4b5289fffa935815a415526154d944b91a867315e064d0711c342158b4fb23a2865a3a960afcd3c4717b5b9fc917a090dec4c72948c5c626866f06884d4a12459a62c5120dd92b8d6897815a522c6111d23df728eac7262651a1ead3654c388edaa9cb40c320b2f3ba87bb239d0be504470af443916236c2737410aa0a4007875c3eeb935d3062a863b1c6833146d6c45e89adac24827de7ad1b86774a9281520bd00ab986dc2524fd40e351be787e3b0d3e57cb5d60b8428f00d47b09eecca06e520e99edb1db8ee985403a38cdac,
  0x718d067c7263ad9059396050867421d70a80c16fac20337963efd7341359813e87c86e0c736a3940e9a1e558e5888651ecaeaae29bc49542e2aeb323b6dc5ef356c7937a8f107e80af0a8df182eaafec85ad963646d63674bf63137c417aa3467eb0b6f06239592e6a0cc8a93f688b5589a498887508e9cbf19c39e745c560decfc74303245f584fe869da6939211270df3cb253e769ad6f389d035fb165c9544248c1d0a0c6df9e8b536b6efa8d52a2a87a80c9588cb4214ad99f5342b46fbd09ecdc5af933e5a1f81efdfe55fbdc9aaf7b3a2b26ecf3a59724c2f5992f7d58105a82240d37f447a26a0ec5ecd3521cac7d90ce8033f68146c1f3953da1279e020f12a7b08b9d11bedd09a4b17fba97a3abac24535cc8462c59a29fd1a10691f1da6b3fce72b729824eac6257058be666c2a067a07f101420827e590a43511f7d2d4db0c86e59687a64074e738bbe0a1998af7340718fc6835165f0f4b6ac2094374bd6a2bc2ab1f4ade862c0ad1163ca5e995258b306c10cb85bf5abb7e8892e7c5d375866a5884da28691c9e33c98b3e168cc2ea53399c199ab37c6ea3979f9de54a5e755f5a793827e7710ef09991e0923f5ab220c157aec81f70eb21942a352af918dbad08f25abee953d2bc61ff397c6b2546ce7ea5a3bdd3cd594820e8855322b76a3c223c3cae5c41c405fc326a970577bbaa387e70f5a5cc26838e5df3c97301b883cf22748b536b41a384a516531123840255f78a8b9c40bd4e3f2670a0476d9550202c96a2645ab60c58c02e72078fa8fdb24e889413e4de26620d92074ca60f89622c6f79c2bc92e230a6fda00c8cbc6e6f61ae0466c6a4cc67f,
  0x3c47a080494431bfe956e99e49768b4e15869a873d4b13f98b333dfcd57b94592491b7bc00228f9945a18e5291212fb2675817fb8cc414b3a72e775627fe03be9437b0c97c32741b06d099838339a4853460618603e19ae61cbbc5bff0dde0534e2603d2340a10e472aa710f6c0fb2b9562e15719620f21ef246acb9bf802cd38f7dd56353280ab0a1147c968e58f23e6a830fe0ecf0cf36985cc5ee30767e18ac61cc007f6d8281f318510d148e0884a7f70cfe845caca5f0276fc4c09d8aa626681e3d559a1cb78846b34a8544722c3e943373b5397cc0338ab306c961bd2ae7d99247914cc7a968c47dbd37ba4b98c503542a45911d5e9007b6004e39b5264ab904f51b00468bee207d1fc47a6219f207e3668c713172e1561cc2512388509599fec8b49f39b05ac02322cbf08328400eeb05ddd6d84569b3259952b2c012b3220b702acdba9130e2a11942b17c1a051c75f1b562a244528b744a2c8a6fc3001b3c6398d44570b149759327bc0aef465b79c80a3270df10d53c15acfa32d312274cad2451edfab8f3e580b553dd4858c13519275e53fd309c7ca680182f20e536a4379168ad2ae9b7b1515d242d1305f2a5637541106568c9a76a9db437ca630e86e247d9479a75570481382b98c80c934e080ffe54fbf499687d45ed513aa143550059dd0c7c8189fdda27d9555b330234768e9b1731d72f55f74ff9d3c3dc9181405f420fd1488617c7b241f84f221a58d73c3a0625d91e93230e585a407dcad56eda10f248a04716988985b75108fbdae3edd9d1d3bbcc085f203229eb2bb7aed763be1100e3cb9c99d9519607a279862c0a7836478c17079fd5f23c04,
  0xa8c809170a7527007caaf60100e749f4b9193e705326881ab27434256a513b546065e9db21d439b469c458c83a9cf14b21925c8ba4540b8b8570860955664fbdca8d589df10e018229b155506fdfeea4c26355b6bc58eff4307a85e36307622dc6ab429c933c06a655fb56cdd201c272319515ae4708b8585988683860ac0503a65b798d613db3474648aacb8b5a3b0132c1b2838cf9f8ef7dd1a77f727dcfd6ecb44344feb59f4c4448ea40fd561f6902663e1ce6f7be1ada9db724fba3343f0734c9533e8faaf845764179004b605fb2632512318d51c282eb89f3dca7e5208e0ab9189b962b3a9df89e34310802cee6d404ee7a33eba83ce3150a258fa3afe540f46a650307f011fb01c0ab1b22a50528b295e33e1f2ba2510109063307a7b7dab99b3d3be01a13662d270fccdafd6dec4be84810711e35c037b87d539b77d3d53e7161117f2159523411147d1482e844463294a477ca08346171f7b9dea8a0106f44c592a24e1347bf048b916a315957762c7a06c8d1b4ad7d4b66b3950f5ac237a96e6133fc0b9d93cf01f45d056556409a7d4d5807193ad0224418fa5560bc24b7a1827a02322420f1d9066a9d8fca5d91117b82012720cbe445fb67e024718e0b7afc80374e3bb640a85fabac7a807e0ef6e6d57eec9b4d5e598ec40a18080126429ab6cdadd27100ebcc1f2487c50180a3ad2b7b2ce3175dc77692b8fe994ee2f5781a6e14a5559d7d4f852064c038ae6efdcc83a9d22ab70f40071d4d9868a42912b58b93a8467667c0a9e1f1ad793ece1a54551c2a87e84f0bcc3361855d0a104526e5127e916898791fadfc4c5df443229ad60008ed10a5dc709e,
  0xb0f222ab7e37b7505c07d0da14c412f019f9c766e1c727559477c5b83a63e4865c0ec30093d24a8751090275323688819261427212f0cc33b35be6efb7bd1c3a9dd7b0ff0efb4b9a92fb42d965ae9472658359a78175792c5aaf6667752ffd4a6b11e631fe5f500a37a1c0fae723d6e2ee249eb5b2a2e9a953b763f8e4b2552a9351e127a815e204360564d3cfab29729c414aa0d2e300919f8cb236043f7c975c07d502356d82a088bfaa13ec01a82c32a5cab93057e333fdc54344baaa21f889e2fd7309323d56435869f885074c9bdb38600ae6461e1f1444756ae67e0561800370da8974eab7d99054d92616ce352fc657eb7265da68f94692b9884ecdb6d568ccc7234482940fe57427848b66c10c096100497af2d668371458b139e5cb2981d72d1c476562c622a65e4f78c0a9a92df14e0cce0315d6b5b1feed581f933abb6d4ae7435450ee3b411b56ec76edf0264890e0768e5bcbb6a2a80bacc601efc8c0af8633614dbda813458d9018d1c190613f1eaf9c5f5e4334ff96f655f3e56333291fc52538b687ca7174271a58a027d7f583551af317b9ea6a8812c9cd40b113510df180bc8832e187e0c843be91609cfe2ab1a4d571b0352d471b67d676a28060471325772ab9c2ba1e420fbd3757c4415ee0ceda0c47530196adf6a20f2d11af5483693489545f08814caef99121627a12182b9946743c5fa9e5416ceb9e9151dbf9839d359e6807b25c354f54a2759d9a35a782c8aa512b2eb4264b36b14d32c348e0ad5db2fc520a179eb269bdd6a09f1d8b2335b4916a8d1182653e0248371e53008f4673524ebd5d366f8aaab388241d1869e6fe1781b7b34b7d,
  0x278280596ce77987d3f927ae52578884dc02c48178aedb9d847d440efa4beb57bbabb5c4ab3522b3472f881dc03f1d031eb81fd1cb961c593c4c33edb91dab4f19366738dcd1055fac8c6ea237fb559cf18831a36c53e93544988c713d04ff1b86479af0eeaa19be90b34c293f95565cfc0da0f7ab30f4ac2f5246364e80e269c96eaa25a24d4fc79c7c979e8d7093fe5223c28ca90b8d381a136fe93aa227969c95aa2e40ff90833a30b4375ca2c564a64c868dc3788eec795bb709cec663a12142a514b709ad2adb526e31ab61c08d247e1ce810211717309445c723394ac82699d3f21de320e2701204498b765464a2b60195d97eb014d41480728b0fc7c7438c2889c4aa5d91eebb99e9e1aae4ca8a19df0637e112285244382d907b96547a08e1999bab9a3c92276451277d805313dbc9a826c5e6ab7cb153f4fba1da1e99f7be861c4fcb58c42d5687121958605c549221a884321a428f062f554068023cca44c9a45b12a641908d52a5e92351455a38ad7a70fd8737b50c2a3319eed67aaf5f9bc473618cb721e756114afa05760e61e5937a1cba24208cb48289ef13811148fd8ec86c5a4e892bb41cd83999c200432882a65e44f2e5194a07880561def0fcd6699b02032ecde9523191252f37e77120b394a6abbc6d8b7440ad8828bc6eaf428827de48cba0dbfafc989f87c6ace90c673136315e65010d2c183d78922362e23e0e0bc1076e33a55145096101c4baaa1ab6523881988410c51030f1004842e5fce5075cb7e4f63813b0a8f0d3ae635af5984ffae6b90190f182b1e88b08404038b6a1348c997cce288bf9ed8f1ce6b5466619d68ee953ecbc050863,
  0x4c8894cbcebe90926c31c598ca0e889ef1b62200def0cf924694902b13bc2a57e415a318cce169f01051007effbb3132ac215f989a76aa1ad67b4dc941aeb4d9832f2ad2d308da96ccc1ab987f14ee76d242ff9243a4ee085554252e104d4984d093d18d21403cfc175ade3bbe5483383b5a332ac0559cd21d4cdf72d00811eb07a722a4a1a04a63387935b1850a672b445ba3cfcbf27ab45388261ad59812a883b888589cd24fc0b43a7b98ab4f35769c1b09580228d91e819d268b07ed4ed22447510accc98513eeba4e5889163b412987f1d56d5c6e74af06f12cb4d9a611d7b140116357cae7dd0a2c4989557f7eb9ef2364b53c38ac2b6f5b8c8073c628622de6675750584824d30d1ccbbb405cad4fb249d5ce1935a6319ae26b5775eb45494a005284a837c699ad058fe45d3076c00fcded9866cc30b4b5db45cd1f9914160392b00736ac27ddbf03d1c69c51111be3b03ddc8270eb10ee149c049f6843353fe8589591bcff4b8a8408402e2ac115d241e298fa8974013f8835e452edf455541b2067105a04a98fa8703b604b6e4993783aa152cc2926ccb97a8c42784d5e13d0f317385187814137294738094a364237de7d4233f7f94afc94c58704c4939d1158c54fa14472405c86be44b3fc0a5ccade2f98d562e5f6565c5075fd07bb988bd736c00d742698b9aca93a686527a29a55a99a91db2c1fee26e088fb919813f664ec0ba602672a0ab6ae52100232ff19aeed812198851c0ba70a0ba13802013d1953823b2225767e601518cc948d2b3dc01f24fa83267840c13d0492e7274184a96696e003cf8b3f876d1fe9841c02b22d88257bfa2992918733994b,
  0x78f9c052515d7057a3e866f9503c6084a1c4af4aacafdf95ff35a616a619fb3838aa2069692e183ca7c08121d9273f08bf3cac64e48e2b50c351a8e44f28a37222e144772d3f8ba847d1da9b80bb4c4a4106db42c52a4738598207736d8e9f2cffe51b5d55e9d3401994688145cd0b6398432308d303f1e650ca8d7208b4ae5cc9ba49e5b840fe48e7c4cd7a553c94d004315dd4287a799b0f265416fd6ea14efec72a567eacdc1ceabcb192ed22e2646a1e887843d1f86b90ea91b295b38ee7c1dd554d3b3b6c83905e9cedea59bd7a9882487166b689eeabb5c413566dbec7dacd0cce4023e8197c4d5439b5030dfc05c4450412ed31792a4f881e9b4b86f695f43cc8239d4260b109832ee5f9195856cde7e5ed0f46eae797dc809002eee557d46159261604ddb90c4b08de545e6b5cb206579c3f6cb47b3941e2537786079833246420509899a2bc36772244325c90e65ec8b7c0451145c4d8cdd406e8109cad46320642ec9bd5389776066417c4a12950d5952f919a76c008b66c0e429c7145b0075bd3696eb6375c4becb77106c0b181745113b0bf706fcf2102eb8242400da160d3b30a5da3b088a515d53f8a8c9198844509fd20de8163bbbab2f9095a2a20901f11ca0d0b7a6884619be6b1d18130fa97918f746c86bfa67f336ecda8f45020e64fed537f19b7f95afe4bcb8961b0a1c09ae277bdc0746369149cfe3057e1d3e680c382b408b802c0484b55b6bc6c5d8082b38be1d51512c8982f1614bb1542e50b5c6141e750b54bc50860ca99e002addbb9b9a915552dea2709f6d4098181d37effc5646a55650e8bcc163278e8d8d561f764f81f8b05306a2eb6,
  0x77298d38f8de0f3d3122745e6f34e2b6640c6750c0cd1d566e72035f350bec4120a099335f800d5ff2d075a688b2420740a6cdb0471509a17ea86a202714180cbc4b938bdad0940f76bd1161428b69c22dfd7995d5e5176eb6a788e84b82be0aa5551445b395a85b26fbf024d7e1a5e352620db40a8b3d78b9c14e2a5d7eaf7224669b234f259c7591e2c3b0824e82d8aaaa73826ddc9c5f53a1233a78aba7a0e788fcbb4bb3cbbd70fcb75731474cfca16194d1b8ebce33348e73e8bed85f3c8f20c9b8d49b002899c010116308752d0fa9d4613465f36b88c4787c65140c4ae1832959139da3af61cd54538e73731c4058c09fe9f5143dbd044945df1401d987a3aa2081cc0ec57c974ede6df7bdcac11e212792c2359064c99002bb4008a799780e70c6b3c236b212298e3bf1422158ea2f132ddb7f164157f0c2e13447de24e3024c3f4c8960691e297e55bcc605011cac13e78e9cb4e352b81acd9cbee008da3c1304ac3a6ff5974a516e88c83fbf17f058d71fc681acb91041725e3222823116a1e9430cdf2970cf299b7bbf7a7955b9b144b3d8814b1782f788578fa244283c8334518887e59e4bd7c2db3de7635263968da56b2df4f9f2259965d7e44ce1509fd7acc6317755732f11ce594fc885451d00b6e4ebf8f9d6522b2c7c9c00c9b3a9430962ea9e54622d2de205770269a910efc2bcf3577e6fdc168c1934731697121d3cae783bdf6289d10a0c137d80b73f2bf2b30f71b4dcaedd807fa6042edb2a6bebe812192aeb19e39d548f01f1da1088e02f22f40260a7414f2413f5068a651a46803f17039560d348a78d894c4c10af83e0e3385b97900c005085,
  0x8086c2c76c1ddbc14c38edbc584d0ddec2f05939598c6fd2c77e239220b0886f488b68242cf64f5be145f4d6c02f4a77588355d7c2598d7ff7612ea70530684e370ed5b83c4f90a5011c24d899e4c24e18a59e4a8625125a016a1eb45336ca394f15c9017cd02db659f61810e8a4c1bb3f91730e2e1aa8264eb81e4295593bf84cd6a19789aa3b0d9fe2a5aea2ad1365f8b19c1d79a8715501328ac38937785223184e8af84ba234d58d104568c805b5dee81f8bc3469297bbc7de83307fb1c7c566895ece07e6d7f9eeaa8d8c2ccc7c72965aaa5311e31ba301b677070944186be23748923de7db62afaeab1bb18a5f23a0926b41170b6b7811b058e3c00e8cdaa9e75e5ee23a5cb34dab91acf1382e2516a6e84e7aff27d62d14950a1c528e0a5d5566a1a4316d60d23e1ea2dcbf6911e4c3ff154bdad129f81e454ba50128b16ac76dbc62bf8c829bc451bb1054929115907839c50aba956d45be17582972f97517656439e46a078744a6a649591a0788967954f85b47b651a3905f4c6690b991793a9f2527da607b2498d45a879eb0cba40abc3fbcd8a656f7219bdf0012b0bf264f09049e0ef3399ae242bf5d11997d123c2e21f6944ae0002c9c5e7637026b3e8216280f2d0557c71474254a030a49b8b4819893d9a988d59b30f47929264b07e9a8ac824c87e1b271c69615e0141e905ebfd0a908cede3ef8474b2819b37e5e60d98e64a4560af84c308ca34514f4acbb7cabe839e68fa64824314f9af4e388341bcf56111ee6778dcd9fade5a5d4e6cabfc0c053ef6b3463ad481413a3c6334191bc0e3aa26ef3fac202c39408b45c608c046202b45effcf361c4aac,
  0x6c9175fbccda578bc40a53b8c9cea82173d49ea4ca2bcc4e7a7e412e62525f62a4ebc8bb4d99a1264016d86132209586218e28e7826201aca614079295120dc1415e4142a25f25ea3b34224d49b20305e20c13aba6058f5156b4a0f8e9e9e2a65c4b0be9c33daa762228b12e0a11cf6360ed7f17ce68f8d19311cd72d2ba08398432815372746ca97906359a24bb00f40531458a31cc298aa123ceb1ac41dad5eec27222022e2cae09dfd48848cafea034fe8d35378aec66a3923ea4ea9d640fe3f8da4c0b4c0737e8e950c1482172f2f37b49287495887248e559a0763614ac94c3d8d4a5ee09717834be19494351b96420583bdc52cd1d544fb841e00cd5a03a54c8b751a7a39b35511c548d0ec969d70fecf3a0453f7d943cd978b1a15c2d3f0589fea1a372b4ab21d14cffd552154426a5a4087060b63eda303539b95029557538016ec7751cbbbbb51398a898c95a0b727cf9ab427def5456699b4e62c81610295f891d4268884f10151082c9c98560f5959cfe2628cfbc7fe8b1b3323670d706b424b3a7f2fc2da3a59b1f9aaeb9117fa05a38155326ffbcc39fc1670384de3f1c14e7c16496572490f6f27baee15484dc9c4fcfee417a941cca73172b24a0ffaa5ad9018808fb430158329d44eb381c02b01d0eefd09be44294a188a05a46140ceb1d7a43d6db4418e942a5048f047602819c1370fac4525757508d29c7246b302039d1551f38419bab16c596a3819eaa20b0c2d3fa21a5c96e97a1a6ac02658bf9635a51bc207ba49209d730694f28454dc6e44a75ba428f86d7d9a2c69b3df1710ef619c9aa3c59246b0dd6384ec4a71a10688210fd18e98ce97c71,
  0xbc5e41af07f423a41315550f4b6d82ff958c175ddaf5cc6c7913fcec533c48c8adf9b99ecd46e282027397cad5132a4508294992172050fbe912f849b08979dd1c654372a4bdecada521fb745f6ea17ace5161221c37c28bec244aaf806513abbad48606422419dc940bb47a0a893b9422a3406f2adac344bc5f543b63425891a8f38c67783f7015529940c377040624e59ff4ae72d0d8c62239395aea372c438c448ee935f832e13a6bf5b9da4cb98a0b0227ae703b8b0bc0aa0422900aa37e68d44bca8c6b677d76a5e9bd281a2183f5e6b87ffb51e3a0af4e846149616191d28c525a3a383785876e0b888a3a86ac2b41189d487ba40ba684b98cee8a75f750db2088f85dde39c646c8de5429294dbcf20e630913ef1436899fb0587074c531cbd7d1820410642d0db27a7a9fc862407a6e85c809604f357e4032b0bc8c363f4ad90e5ab29d00b4c95cb905bf51ac04000dbfabd6212f60d56385acddfe74a972751ddb8f4fde82b64eb2f5e4d599043295caa2a39852a9d27d14ba2abd31c00a00e9ac4ed890b760f2ec465f4999f20861146fa406e77d4d7254611cb243f3b057ed3bba983a49e9393cde7043cd38b30f6fbaed0694de974a1b7515361474e868e5c7c163e688c85f305770f35c458d9812ab3c50e626a4d586f019644754932a731a29a3cc20cf7d979eb85d1106c4a7e3e1a8f6a08091a178a87dd7d33404fef5a6e025cd539e5753aadeae0298c412c8737c3927d1c99c5be4235c087e74b8c02933d72c421fa4216bb2d13b28992bc9d164de9f251ab9f642478bace9c27c6b2e6ec9d131e595aca842f81ca6c6bd23c688551fae30656fab086da,
  0x22c5227e2d9143ae5682683854a8d8604128d9606ae9c6eebb749f198b1390b43d02f8e4493b7d6ab5c980829dc2ea9ab676d9f8003e0821162fa2083810bf9994a6338e34708843eb78c2035145653348bed7110185a1b8f90c081a4133832408e3a41913389d8f09822a2faeaae469d4744cb7ed3898f994001319a69cd5bbc11b6cc5bb00aeeb8c40f26d8d671341d4815e47cb2913b1a62f73f2ee5386cc5b06607c6635ebf8a97b6f8b648331b8ea8c5311a76d83654655971bb8c642764525a9469892548563862d0262f0aa14e1a7c3903ce090bd535ac6d4e90aabcbed0c3f82a9b50939322c79422381e43a9522573db989b7946c6c68a143bfd32130c4ad4a460c6a3b6c793d00caffbc813f2284e7448455586650a9e6060873607a6ab2c888440854905aa7d0417b41d97f7db307b0a3b7509fd5ee4d3c651b36b33cfc119a62ca5290a2b01344d5660b79a1509ada2a8e4228a9541c1e07a79aaf2c5d7ae02ea2e52695100ca229cdbdd1318324d6e31ea2c8abc0b902afa2a4c5a8f91a0897c7a007548f2e9a8214a4b9efc291dd74b5c731b4ba141e03f690ed8b6aa00e9b5e2be68036826e246c3ae2f17bc9185618c65a864a0f56cd076fa4e944893cac43d74b4c1442a053a08c1b46462e2d0998a591add562ef71e5d9e12a9021c1ddfd40fd9eb44186d09181153258d25f380409629a78984f99e1dcb6aa35945d400b2494e89a28649b611e41383a18000eb4dc914e9b2c2ba86848666621d1828e3f40d4d58c2e4ebf4a8018a9ea39db8e1d3d5072a5d4e026adf8c1841639246d570487ecec6c1c3ccdd48a34dbf0c1b0b002a4f3a6a0c94b814e,
  0x76276a31c1c08ca9b886a0eaf9e654e5d49c8f99b2ce269ec7e23dbc946b1eb04dca631b1c3b7a476196f076e1b3cff0bac758fb21cbc9cc4597788f6c01228f180653757a0901259648d6a57e0f75c6192976b9d1900a3564a0e468441bb934a15277b4590e2f7811177a2128c95b69ba24115401d52111a78c1b786cb6e51623d2209e8328c62c3170cf32c6dc777989583b41d829ac4091d4d510360ec305291051dacab888634ccc393c5064f209856a0bf76912c906672643f0ac887a3252afa4fc85b2d59941689d2f24cf09c8c228093401560634d72a0795eaee50ec196b3169609db4cf5a345984eefab86a7336daa4f22a24a02dcdcd6527b1263f0625812d098ed3e9fed19fc90199f0474e473f73a92ad1f04e017a677004fc11589651eb458a58380af2cac05f61337ba5916b0db9f8eb1dfc410222f63c093f713a6d3619137c49665ad396e117089a53c3d272fade3c9626c8420a05d0ed110ce212fb4ca432191aa2f64b1828445636f0a175d02d3d113700c3871f2e4e06ecec6ba5433634d40d6425fd985bf08fd1257f70e33c8f7ba55a862ce048860527d03fcd3475f0c2d50526795c5eae09d54975538772b3d00be47dd9a6f2f9d24c8b61051f4c6199651333019e3a67880545d9b7218e900ed0e6cd796b6228b9c8eb988a83721046690ad870f05b7b027038f01dc64fa02067ea9915db4a899e69463f0bc07dcbae2304c37beec0b9cb2340babd72a4c5c7b6940dc22e12cdb74d52daa69516d96a76d0c7cdd2662ebd55cfab04f90dae5239231df7d2c5d8ba6d1188e1b46403239de0c0f81e1a43e78fb4753b1d5e351dc3364d9d12289ac4,
  0x1ec1a3f6e145bdd96065ed68ab405407787f3a0d4a295a7c5bb7b03722f322c3af8439827b7166281408690c563e0fd664b54e18851861d37008026b65965dcb3d6651b52668a650a149473a3676e531d27b4fd3a7a9e5c130ea8c7c0bfc8081f3807ba8ae04d3a9a4f4cc0d36872042b77c1d6747fdccaa8e4349a298615e1ae7148af24b84c48c5d2c9e398cfd7adf51186adefb741569773101faa58baec1a14710a2c4718dbe99fffc1f5b4f039e1acfbd87f515eec4e764a182e204a41d843feeb2180db267c3b8971f668accea96768cb0be11cac989554944c2adce5dcb50f3f61cd9a7995e2efe500218ac4137f6e20f9a4c08472290c9863bdb068a118dfc982188fcd509280463610611f9912f2a39876ab275c6c65bc88590ceb21fd46c0f2a50e22e9365ad5d15045025a6796a8bbcc1a655cc1863fcc58828670c2ae72dc5333fe83ba5834c58ad42e7d8546d53f12f09bcd044a2626209e1c8843b62e08bf67c13b541464c9b02b1569dcdf1124ae3add90540fd044d1f6ddbb9a8f2aff4802790e30b54674ce6665d1169c89a82e74877029c823736d734337b53abd66919d63f7eb3287ae7884a048a29705d5c02727047c9aefdd0aeb186926c14d90f61d97daf3f6db954d176c3a068c5f865b1066e239ed118c8f0d530b9beb2e444bac8f7eae5dd3d00937562081879c3511f8b8a3122c1a5d0ab33433e6486251c55670896f4d4e28070189a431a33e79e0ed5b06c09418776a67412e838e21c8928f826fc45b62c216fc4f290bc6668dc5b62487f2f60e8d65c0d9f80858c6116e8bb55266b8842c490ed85fb642685311ed3765edcd2291aa4deb0,
  0x9ea5ac5530203a807d2857761ecba25df50cd96aa9337d60d934815e3a45f6f9f2d0969598868557030ee566503ff3b5ebad30e75a8472ba94688e45591e0917c6d5849da220316c42184aee313d425dd9406495d2e01aa481a214dbcad67c0c32849fb118914cfe058dd8da4590ad33c4032939652541274fc99208817431265911f81f4d821beaebc0eae93fa64ab290779d109bb044296cece155f890543d2d82d8694657c330bd0f96b1c582f7dc348f49edb6b87e7d09296052389c5f5aa27cf5bbfd36fda6bd42e1671bb28d749848a265b5dc78fc9b9e36463a4d8fd3ed18c8779cb48e1419bf091842aa34fb07aa55e55d892f4a9fac284884df28a0780b029dea538cecc8ff7b2dc5f5f676c204aee4803655e66a69696e0b188406fff6c3cb307ea1b73e6943d5040cb07f7be1cbcb6e30dfd96f942e107529a2dfe4415b3de1eb91a11629aa34634ee4c282e27a9836c27b778d887d9c123db7a0ce34575054e32a085768567425149fac0d91a9ac4499e56525052da287114a741590f5a65a8070df5f9157db50184450b6ac37c9f01212b659c5fa26852adfd896d15d4b4d1c32aa66064380469c5881e82649910272ede263e073d927a833318b1ea954273ca7093308c342e43b0e273859735edd7ad263aa888c13a5c4e95182e211f5d2d39ee0c4a23ef021132be655fc5d4949524c26817e268ee3679a4ec14ed66166284b423e4118a3e28760254fa44b2632accd131409ecb73331289efa24da43b1faca75fd2c88100d4aa7072847fcc2bacf6789099f778160019d7bb73e65faa7828ecd4f56dc3c04261b700056a5748a7e50012a21862143cac553,
  0x4410823ca64c5c27e062d6275073874c5afb950b2eab42be2984a9b9657998f9ac54599ade619295a0b8ed6458958f538b3aa3ec41668b14ae8484ae488910e0d338333b152e7324514d6302472f2a0e7828cd336419c8675ae9a8d2ec71d60f57259c90953d210c144ef032e56845db7ba647b2232b41d212932618d59359969f723b2087812587a25d116f3a0f88a02d3524e8e48bd62a9512d2573ab0a22df393d2a9213b8486fb381d8b7d85a998802fa94557f5bac4ef9875e8bf6a022b54c5747038255413974a324a10394d421b3ee5e98b12a09f9abe5609633ba04306d10cb986e2b0223a58e9a8f017e62e971f8f1ba400a5aeff43e4d631a83d3232437eb709267631ac9614202f5e758660afe9d4c518b87389b95a38d531f6e0075e642e2ce708ecb511f98ef8bb1fcaa695ca38280d05cc8d514e1143385ac054dba108c9d2a63907aba622c8b59e76a2eab4cd4f6daff3161f66cb3fca71b3c958619a92fcb3b96a571e87d831d24e90cf4302cf1c86800251644d07b110eb64ce231e0b2a0d7a45ddd2635886b86a50202ae549e42ddcf6104874d9a22524d1349db633be4628cd3cecc3a14854281ed3f07ee99f1e54ba381405d2f4e20892a3795eada3f90f5436739f816c18d6372344bc9ddfcc9ce086b52ca8e75876b2b1456a66dad553f9cff9cc80bdad3aa9a42689683a19c2d9723ff084eea80b8e0027020ae65c60b81f72a20a16fb64a22ccb166ebc6249248c8912d4270e74af712bc022a11986f98bf4d05cc72aaff4d2ca965341a531517d2ec14c50c44858a32dd287921af3e9438230b63daa0a613982b93cffe35b189a2129fac0f739,
  0x87521187a9fe803bde9820a6270fa1f92005da157c2cd681b1a30ee263cb145a25a3848d6ce69b75849918eeb2c4db38ee1e18028955bcba392825f317b8a4c025e5e4183b54cac9da0d8edf06a90f16ecadd492f77a8e082c0ccd231057f0611546232d1498237f700764deaa62cf441c3e61a1721da5f9ab59bd7a08424b875353a268030844150df894e125f98713a6511c445548b5535e4be7417440b8cc82e89946511d5e867c89f362788cba0218829b385232de363e8917008e40712fc8b3bd371e96603395c301291cfe7b62576ce5495312001e0ca92ad8809cffcd5eb201c8052d05595dcdf8afd9103b461e395bab39a84c8628cbea55251a35f43550453ee80eef095ac8346614f258202ac5c29ad81c50e2eb97bcb1524c2988d6115749c8bc054754b8b7d283cb42b58163edb94dabefd55f88e656f1ae1017babc464642165a4aa9b589bcca108c2672c543ccf7bf25b02466711d8a00f325d31a085de272b4cde16b15f046808a074d5fa405f002a996917440b350d6746a0646c2133a16397653f687f7691ff9aeaf6e34102bc99a5b646cb827848ca86b5dc4633028dce1e32b3b92da75d4949f6af4b886548949d247dc8f04b842842d252dcc152694657ea55f32911255263f68285d0c9ea825eacb5f1268d6d369017c555438b63930238958e2e4c5804d60c445355de13e07f60d68c680cc97d4b0707a15c6c1511e0fc1fa45983ee101df4161f3129d2755da3604e6002480a3f04b04ab98710b76357be5cd94224fd137654668350246f7f862d261c6040facb8deaf2a08f24a28ffc11de81407285d40ee8161a5a505c42a2672382655e1ce83,
  0x9b1648643dd0ea12554260e8df4cc5b8d0a35e3ee2474030a8de350ff22fa4d92c526a3b841a43e50b3352bbc198fdd1c2415d2a48c78184869de0764bc0d6fa0a5180316c13e794f8fc8d3108e62ed431ef7d4f8eaa45682a266628f1a1704f4db4e90d1b0f392a023842b15b47361d742b0326a3f5002e42ca44113fc7126b968a684ec37e4bc1002caaa32b7ef1daba5247ebfb4888beafa1320e71e4549e4dab07b308ee089ee20a58868fcd09b54b7124855453af632e5e707544577909a21504499ebc82e6d2960d75d123b1259e5ff4cbce50b478288b16996ed94e09faab532f4ef3415c9d6c78b1a8e40a9ec9eb228e72b8e7b36c344436adc91951586d976506e335c4eeda1ef0666e7e6cbfaad23a16340bcddf608a6bbb5f8b6cb6f955491c7384e91345dc42e371baf48870ea1889a1c38577333b291ae3e32b5b7f7136dd62f47ca3fda910ba253f6589ea1fe08d9f5358f44ff5beb6bea8e352d4f1f910f77b580a284d0b8670a646aab16034e2942de7655385f89610536bc54742b198fa56c25cf0c2f94b0e207865e77a653d48bf65e479403407ded67ab2d4308af6074ab7431b8e6173eedddc6c0c533aedacd7cb986da46bb6acd822d509140f9de8b5b689fb873e34f12ad968aa0ec70ee917aa2836b715f01504c51431d7d7d78f4c2f14d7b840eb544062819619344f3eda6b30be2efa58353553e025cd2664511ab1aca33290a4b6e256f502f78e58dec7087dc3be117475d7b6af43c5401a701fa6d46d98b66d893e448731e8cb889c70734c8fad77605dbe271dd0a93112a52ee994562c1155345569fca8a161c32b529c644460e48a12ef35,
  0x9391129a2a826f42c50156550a10a82f42ac5535f749eff12c44b53ff94cf4b574cbf0c2b92c6b36f3daceac71b5310932d2d8b302a7c17fad76d8f39df165fdc0aa679848ecfa904ce28b925419a9dac2ccbd14b6e268f42a8fce83a5677297bc7256398a670b4f16d66aab1b024a3d38d20459e8671dd321af6a32288d287756fe523c0e040ad1f272b1b8d29c56a4fa497da276629e8e2bc72d1d94e81905d02665a2d42c5eba882ef25404acaa0209b61c74062b9f366523bcd489700cce657e105e9cb162a98092fc82ab51681f2d1ec05001403659a485e2ab95504244ff00ed0983c0417554e9b8cc5c28b78cc07d4744e1a5f3a27a28edf888b8bff1e7ffbd0bb00b54cd752d53bc06d6c47b574487831ec23df15f7a3d8a631cb6c7df11058984cc0680f73ca6d766cc774d75e122d5f1797a1bfac05ccad4e69dcea003478b15021f756829a7f2d369baad49e812537e9877ad8b9c7d24ad58618159347077a7dec5859a6b210512897009ac1196dd973d3612ccd254189a6ad1bbce10dea286eb1a752c6cc3a51a4eea21d748050232504a9e71adaecf2d053f2428134447af4f6470cdb20a99c7cd23cc0a113974fa1558293250a157d3309371db39a5e7a40cd7343c7d4682ca9b0e9c651a10205999d61699759fa5fe31dcbcb9db4f9fa21402f8694e7d1b64610b0da2dfbe3b92b50b6333ae1b8110d2d3604a9c5162aa09149dd553a6f0dae1129ef9d996ce4bcbf2fa9551df10510091443b30695c181210058e4db43cd5e028dc075d3492d5814bd9dc679a0554883e3e0f933b0ae70a0dbbe991626f30a08c4af5fec5508514061b4434fd1eaf628b9a,
  0x2841cb05e0f4261f83d0a6bcd0a49120e4fc894293ebe99656902730a0c1b6ccf841e32050ad023d70adeeb175b268a6dad71b7e0841022e1507e5b1e700cccc4f9788270354f1047aeba1c30bb421b4e0408e3da137cfe48db807beeb3a1d6b5a60ccac2b11b1fa213b9b1f34c27da035d043a4738f54977690018505bb57dd5e22446b217c1f24001d392ca4cc50e4e55d97463a528c8d3fa5abc749458f4e7ce17cde3d1389b741c3c67da20bea8c5d361ec9f7c5e0dc54ec5c8cf88852696762e844ec3f70b79efe22e0e23e9ac43112a93620b064e780124b04e859fb54c1da99272851ebda185411b537c7fb495e68d0d4b596c91fb30cd2c5e33b136e7805a85103c9be7534af1454d33ad96feb2ec4b6b7a2e34924bf9d24ad8fd3a4b15160a12dd759e2a0b23cca6291b15d74826ee349a9beb3ea6344406aa409cfe36821acfcd312d51e9dad29b3b278c9cf4e00dd2db6700a2e20e115eb1a37009e6643a5a40665839fa006c8ba26bf978fecc15d5d093b93abe397787bfd146794128dbd94a195c6e59c5c833d2cda051a11dd923baeb017f6264cee2a685cb82f41ab6d0e5bbe7f64134e087c24ddb440ea9d377a7e6aea2f95badd01a8e386e45c9d2945b03e8a7a014f5e0ce817881830c312234e07e3fadc050ee6e924cc6490c3a9671702c7dd64c7c33b766fecd62f1a0243315393552c6126dc921870b5b070419a79b16203e31838ca9eb4402f3a5d875c7bf4b91e8c47993904a5e60c861cbdf17ff59def90540e0b399d037aed292554a20aca020ea96ace170d725eb834b40df70452c94af35e6e6be84121569710a6c21564ea3f41e4bedc3518,
  0xa4a7aa93cd80b1d85ae435e9142a83b78848378d3acb3f825244a88416a88c3c2ed704b45893242f4317e487313bab603fd8a6034c904448558b7baf4321a8d625e9971aacbbbbdd35c9406f8f17e439d1fa7eb3a955cc2a2ea6ac443bc9844d5584176600b2c664040a2aac886a7155710b339530ebf01b0936df44fbf6dccf4286d2e8c89ec74c157487681988e7c390924460300be82e5b830ad7b44b28391074eb04b7651d82450acd53f82cc7f29fb54b3d37651aa257d3f38cfc7e1aa26960467d50a9022a78f473229117b27bee0bbe14693d797d1826173b293f4d610b3ab82a22bf521c743221542c23d3f495ea9479f128c2b2f7f24a683730a811c9de7560c79699bbc99218d7eb411cb26f2e8414a0473a50c4eff893792f1cb40646241ec0bdf3c9940c075626a24e15b2d461219152a90c21b6159f380264e2e997215ae9d221b9bcbc1609f2b102e4ad1dd81a07b71980f10ec9138532aa31f1d61bcd2967c1c89405c493bab9bbf2abce68f039414c875188589d85a36ba69272a83ea059090a3a6b6275fc47b46f066f20260ca691cfe25ebcf9e1c737221a12a5b353f160406fd3b73a16bf07d3ec2b69568387e1673d1d43322e58c80730e5592559123d027fa44c30b104979257543cdcd75bd79c20fbee3cc254d6c1eb89a00109f4c6681dd04dc335e1ab1593e432187b060f304a08d38d2ab42506bd3d10c058014f52d512a0f62caa10854c49e67f14a7d3515e90e8ae8a08bbf2dd86682b34ff79b1ae4781c603558455258c5e4438101b1a60b715bec82f552dd7b1da36ade34b7ae7c36836782b57e1377c38e985d1b3e9c6b6444c9e4a5be8,
  0x808b69d3a9f94da3be631c3f5ff612ac81d2c78f3064ffda1dee300af1743eea179a04099476ac48c43830ce6c196d12639c10d9d2900c9f2a1c4083fad588182ef4767d2505c42591fca69040b744adf45611b59f5619421f6cdaa674b431ab1d264e25ad6f3aa2e4b1cb1a9d8ffbe8784d5109a07d023e90896ab177414822dae11570731a60d5cdfc9265bfff97972afbd114506802eb340434c5bab61a399761b670dfee6ac568c22c3e0eafb7c508661050a3397e83a2ea51a0087f92e4411439e4da2c36f517b4aff75d0f525aad508da3ebe403564f613148446b10cc2ac592a15aca0714f169c01427a9e2824aff4f9211d766a9114d4be26f74a204c3b4beb521438141d21e0570c4e040a78fcf8a05bdcd642e8961d2831a1045625d89cffdadd4300ffe58799b721c5326916646bf7cd9b7b5213aa4770bb759ed55981c64403596ee6d33573b36f9f4f4150c53685ae75095032754b3d71b75692d76ad27a92b796c936ac0e98e9ca867bce6195c88ef88ea3870b4efa023ee225562dd1438b24e06b72998f770effc29eecc0c147fa0414751e7547ddd1678c9dedd0c5a6557789c4fcd434289f6a00dcd0c1c04c68c00934ac2a47e8158902252128a5a44c038df3fd3857ce819fd3f9e109d822565d9383416f8192230140245b6231f60ac8a41f7511bd8caff8a00e42e5e668f456585a6400efbc477c0349b4519001b6251d8327c45c7ae9a4885ef0a95fc45e0e942a80e94c44225dc8ad2f9863db8cbfc0be307b47e5ca12c3373c17e39c69ab04b3c5e3a4b90a6841c750cd25491688d0e0e75a487a043516e9aec82b332707a8c444f93e276a5824b,
  0x1050842e6a4d4c59b34ad3641b43097e70220a1a46a171463d04525ad11a0e82071d5cf228e8591160e799434703d9ca71b8ee5fcd0d2333ce34fb04372d2cda98e4a1164ad3bfaa9c88de221c15147549709b1349383880684364aab91dd58c644081967fd6af8de30b5002fe951a818c308d9c83605154c42888a6b08b51724b76db41b73ffb0895a4010d11c2b2264eb46edb51639f5da526d4ff59ec3b0e6785e0fe1d765d32dc17ef955b135e78d39d57cd659032dde054613445f64ea1e4655c2ee29a2e3995d9410fa3b58541a5287de63cb552ad88ee46f9fcf9091ab48c13c13ced44937df07ea01a19f072f551085102513d006e83678116838656d46bec9d035b79523e7b43a24b93961d54a0b535c63a19fc45639c66d929ba0181e4def50914a6cfb8285667baaa03aa20523523110e1dabf546de1af8eed68b6049399187b40e8208a30a5523ded494825fd0829beaa4a70102fd265235a4b477bd53451ed158a70c17141040bc8af7ac13308face74c688c620a9f20aaeb6639226a368c943c4a80ff207f29dea95dbd2c5915cbab02ac34fa1520a650f46849be7efccc26963295b8044053775922e43f257ce198564eb894e2aa2d9e905b5317ef9109e82dcb38860269395b50c55e224dcaa8c017c3832784afb042ffc18aef05d2856d2278c24e9cf92eec2b7c43de89415c30d309edfb371d648c8447ac220c55b9e611fba051ca3ca6aa179493a558aa9052d20640e1c30a3b51fb64a2d403fa82b632355acc1d34fed712e381e19a2e022cda5be32012a825b074ade257e8677a5c5538e99e8aeef257db6b482cd58c540b62d32cdab41645a37bcf,
  0x154e602f719b70025a52f482a91f44b9a1716a18dc93ca3cf4f53fbc61b9e6ecaf5e4261d40620a1652a7123e5a641c2a6b136018de838803916e4b5f83848f720dd92590d429d65a443cea0a0564624626c7e1cf3a1ccaaad6ae5e5ea3b51085351717e43bd94558186ccf2f784416ad5dd180fad9196c53a9b4680bce66cd29007fc08e446c32efd10ac22b0f98718e20c078262bb92375ad2c93445f533319c6812b93d13cd2a1194c6677241b225bda5b058b3626e98f1ddc5db574296a849e7e0662e3ae06018d6810450449cb71662261643fcec4d92e52069a32e52c0154938835336d2c82e4be4978ad265d029bf58526a3a5497a2ce45c82da8c058182baa1db9a428392af61d424d2e692fce2c2346c25c8077464aa8a4127920d15f129b5205e2d59b22a4e3115bb52a754cc741a72853228fa2d381885f77c76b92799b6c1445a6160ed2867411e9bf06f1483538ce2f05cbab66362d412fc0b2e8cf2be15455a4ff225323161d06088cc6d9c29d5c0fda2ac8299b83226e55630aae6c84af1311b6ff4280a42b404f2fa0a18dec8f2b4852b9e8e90a4bc2cfc124a09bd8844ffd3a50c95b206ce13e8cc99104d635639083451dcfc4aa23ea5324713102840931580ba60d86bc04efc6c1b031e9217c0f9179f85a26a074ff3881d39852c02165318adfbfe88b980a2d73b7c203dab2b976f6d8060445e77050f496c77577e04f91936077ba212cd8880738df807770ab3ca440af3000517bfe73792470932c1845e2e4b6945d5d0455aad4a2edb8819d5588a191d28024dce9fccd3593b3a65fd653705071392b384ecd0e2b4625a437641cf453e5c123571b,
  0xa0cb66788dbb7aa8bc43be164e431f5de47e3a473eae372aa2c85115a1317aac62e8aa314d6c37aa4f76fec72caf3458976f21d7c7cdc819898283157114231d239a22e4981cf20533c8272d435e314b81ac60379d6671b2e87e24533ab72613ad2d67129b69bfcbd29e4040061eff80262d012db336ea5031b6dd86ddf3085c0115e80d10921dc8795e7c38aa716a9cfc531263f55d6f806540515a8c160b9ff918d1b1553a17de045f9a37cc35d232ab2618de090dd619b2abd57d3a3609604ff01586702241354120c7f52574cd6d18907386a738f17fbcb116171a6dc15b5b1c4ae27fe06b439e09f63e9d653bf0476a8ffb50b8813511d15651f530bbbbc65d7c06c4a81330f07a26352846d82d8bb866b0df0edb5ecbedc15ab950cf2b830271279d751994e937320c2d3d0401706ef1cb71cede3391f6879ac6c726f44c09fb0d1209178ce429cf33719310306b1d81582dcd1d8a719e99756fae74f309212af18e5c51c66f103a4c6b6145bc163bcb08695adf02af1b4af44963a2804e9b4554a487e38d60a06a369a9acf137f221c056bc28510ea84d25322607e9c37ceab39d087b1d873d74ff243546dd4511c7d4cc282ca5412dd10f73d886976f15a2b567b0d70c53678b23ae684eb554b5709f721a5d8e8e20d412a4d7165515d3720cc20ecf297b403a7c951779bc50f4a2a9993b83870cd0651432c51bc14bb38e98eb9ee0a992a9926eaba8bfb1b7542a5d6120a8a3da16d39a0ee382cb33ddc4193e4a8b811d1a3c47638ee4b6180ba5cae4217c77809cc7f9720deb4772e975552a592539ed17ee98d341b86362d4e39d882d7d58202d03ec6cb41532e,
  0x566ae93317dca8b8649feab1a09c5e0387e95b337e769a29b858dc84210e141bdd8428192ef153bccc3e96ed6b76b2a5bb56599d093f4b364a95929c3c6ca4553c9e1f8d47a73220af93b970d85cc37209d8438dc7324a470f4293db1a6492128306b181b721ac8d26cc13d8a6789a0072b377f2b86069c9128828060b9602410cebc2a21ab37e975baa53f2807b5de2e3baf91a364382e30ffc9845470d857f664d192806d8110c093362dd6452f05f2f823627a88b2beb25009fd50f40244d08b850c3ac77209b74adf48d174320bc6387e527049d77b023a82d8aae89124df911410343d32d275c06d132e6543f6c09408314347ef0f8b925e240c589f93e056c64eb52c07a8fb906996d18e8e07c68cd7709f320152d5e092de1055e58e7d0a14201559352de4e9a7d20c1a173b68ba80e2781af39d52b7e27d558f8b79985a4d1b0c8b828567e1a165620b3ebf24e62bb959311720ed6da9f6a682d7aaacc902679444038ada32cfe80c6e36ce1716836f3b0e97a2ae1545a0865364dfd921a8872fc285bcc11a4717004978122def5fb1ff289aadb0fa9b2d7d86a8a0d58f7c81e391cc3a34d7b460636c1dd1cac6f34a5a0f73407a002e862ab6279a46db6586268bc2f8a79770f9be6b492647d742907509168a384f30a9cb6ca77df1bb9f8da3c398ee8d6032b9261e9d2aae75794f1288d6257c6cd1dee8d4342ecd879bb5385a63a7b670839cb1453f1ad2955a7178ccf309329ebf8b34673446341fe021e2587939970ba6127aa0ce10f4575260ec8b468bbe711592f59e5e510d9f2b530a7aa5eb8c5e80f29793bb62216db0e1b0abe1d0aa9b699f7c311d9e,
  0x777663c00d2e8bb09e9211ca85ae5ea13b36b0646a048b40405799b441cb1e8bc4d05b4ae08d255690874a04d7a65555bf235b3b17bfc8ea3aa8c04ee48aa01cd4a8731b02a87cebf4fa47d6788622a5014c9d4e9013273ea754577d3d68d51d1c718b54d61dbf97e0502c48dde99b2a5078a6c9759dbdb544367349a4d45e249529108a04b21d8577500fcd9a0757f67a919521dbcadf35587eb3bb21ce4450ee44264c9918487774ecb11388adb7c9081ba7243a5a9349988ea5209d2cb22a8838392245d11cb938f6814fd75dd0caa64334e369ae685f96ded249be4cfb9e92d359c26fa6875cfe37438d9bf89134508617d7c0a58dadddb4429582d34cc9d6cda549f34ed521a08f03a3caea6a63353ed25869a284cd85805039426864cfb5e02af39a432993dd339ba4751a2aaf65f0424e35d3ee32b8d5b3e4c03d1a06893cee11c4263d3e21383c1a64ad0e8a11cb84fa70e97d844fbdd2a0e0cf698687f6d14f053b5acef0866a8dfbe9b4c6d17b9866547acd4e05043f36b04d03c2a4f73f94f4b63708eaf4c50390becfb267296e89bc1ea9a07acd9e3cafa1eb7c17b297bcf0739ce98dab12011b671ee6a3da7a93172ed970af9c262e1b94d977e47307201b08dcd60288f489b12b3221a932fa772e22db27187c01103cf3097cbec9c6155775e6521f9ffed4afa08233f583ca93838ced48ae26991460f8d87f067a1ca854cdcf86b3ee41404f2dc6ab18724317628dc5b1e8110032c6246e022e37175e098b812678366b745dbe398aa67528b438ccee24c307a28cc4a2a21bcdc6be96fdeecb88d41b22e45d44592934c2617c83304b2d006c9aa481c3cedb,
  0x93a1aa868a7044293204c84a17ce12976357ad707a6f8258c3e21ddcc3c39e8d84cae710a7ef4517b2a241a7922c9381a0e05c3e89060363342f3e0c54cdfc7fab25392066b9e6cf33555507adb8e2968cfa468b32f293fd01a6879e1b870e582862076abdc43436d295f646c18499d8893b7fb561f781f8fcc2e7aacfa4f096a94d8167185d26a2a224139f44c2657a06bff415a1816e440485e7d26880081a9646d7e4364beca9dd04c939d423a80e3c0cba90705284e49d4a1c128a20aee746fa1a46358b8506b122aa6490c29bba7ea52f952aedbf9150d6e4e0f534f58fc74b49c40bf4f240967d87be1777b98d455690fb29a3da95e2c70564ea9e36b33047a6f85320a2596935a62bc98d510bfab331640e58aa95d5f84bdd0a322a6abb6c935e1a1d67bc3ec5da875e8d793f609430d1e026af23f74374a417d68ca36cc4659e00e90d6c19af15a4b60074dea621c7a3ea34784f0b9d3cd6f3475dbacc4a2825c5d6a3330501f38bc05ea1d992ae82d8db38518aa900714a23cf82d6383bd6514d77473e42f26ac29c959a6effc5c9ce034823dd50775eb633d6d8daf017aa622834f2ac000ae8ea326c866d54a3aadbc3318173455187ef0bdae014480924114b38ac4db083864f65b9a4c2bb7a1ecea2315c5cc188e836c20f6a08e9a086cd2b16a34c82287068f42737e4e5d748c8580e5df6ac77637a516d99cbd73dcac8615466c053f7e781dcca95d75f428400140c8d56124b978cb75843146a7ac861d15b1a0e3d070761192db26396c92a7118661bf49dfc3c5322a74c4172b57cf6779a56e55463e410c038a0468f766f740d4c41c85efdd45a25380136,
  0x90bbcbcd514bcb4572b0f820d90de4486c053f0f49955fe11dc5988f880fa962ebc1e65312324b3a0791bca4e9cf5c83c13425caa97e81eecca9872974951b3ac82b650128ad48ec876d30b2aa0485a1b24dbca33ff2b356ead855f31bfca293100c2e78fe3ec237e954c32b91a9308149e440812ee3f57d852ca1a740d124f462ec5b558f306aa3814ceb59890f55ea4105d268e58d63c99276556aa1c7d8d23347ba732dc81920ba912359672c77502a87b92b78c769650c54dc83d0507604c37442996f8991f3212039e75deb39281058cc94f5010e3aaa4ca92716c0268d76d18b1168d7f44ab8a8284d0f7ac05e4d9ae93281f7c7657e27b6414152a81449be0353d76a4f6a2e2e51b84e86b8493299040429346cf1288a8965ea7941884ec85f81a35d407f6874779e1e54c5b140ff4106b9235a8c6c19453edb6e695860d5e943e2cc93d422284b9e8988a09ce4a05331b20c5bb0049d08d69f5697f1035c7817672924ae180fd814ad229d0597e5499cf8b3a7d35af29ba55f91a27a90d7df385ae7fc8cd4ac26ca33b672451d73a670a0260b47492a5960bce58951592d68e0639ff1caa64582531ffc7030043c12a11a7d07f1b449972e145b88ee68a944dcb7148cbc49b4514a42698e3f1e06f8734b98d10fc3c3925c63d4ac18426aa494701f0554785c695243814e53a0205e3dcf07db89a28930e765131ad2a243e6e6a536a1e633eaa2f5aa2f2a666b9451cc0f188fbffab091492d9a830f0c1a4cf41d92ba61c7b64ef47c4e2e7e102ea8226d6709f4f5ea5b7ea3a22d131c99cbd47df6019dc8c83074f881c221b518943898b637ee1e544086905cf1b4,
  0x2a510f24158daa1c6c35099844559627b4514f0c6a043b159e3bc5c20a40db2e1c8fba14efc1795fd42d7433ef9482d3e86afbf4658723c7301545678059a2c49301b8d99ae3a94cb9032cb885516d6ed57cef5559a7604accdf826f12f3d419d2ab0588b6ee0b789725de500c42ebfd17d4229204e0bd3fb81d03f607e862188441d989298c95645ea8ba16b469019a0b2e21d8c4b8860fabca6e87e18f52ac5aa8901c04c25a4d6c81bf1d47499470aaa3be5e6acc123bf0e636f942239d338167262af5af2cc5226316b3a5ca031e198d0f02fb71aedd9b36e827a148c49ecfc266d88b0666b97db23a1092130e0c103504acd92830101652195a63c3d734967b4464eda881686eda09996cd6e142453138c3332ee010dfa75180b16bf8a369a499c7093c307250221ee7f290427654ac6a402c7a8ab93816f314ec0dd68555619655f8cbab182a905289426ddc385789ee9534be87ad8df8d69cedaaada3f02611102021c30610506baa8c3d20e44ca912acecc26b49f524b95d3124c0415c28799ea9430a22a285e847d206937c81af19f962a78653f1a4174d51d6806154528c0aa4a662a69f07a7c1940c969083305a2ff34bc60a45311f290c040270248827e9331d6c91a60ab153e9063e09674a43c7175923696239798e7ca8548d3659c1957a13735004e4b209486b44e207653c81de9463daf506b91ddf61cb60526c9fb048d4486b1ed81adcc63cf3c97e6476a58562adc43489b2ba9b65cf61298826da3aca969f636fc57aa7b90247ba83a6acd0c346d859ff1fdf4dbd3a12ead358e499e6152365e0ca18c1a827ab1e3e2aff47a2d46f646913558f255752,
  0xeccd844c2ce0a2abc56cca9a5edc25446791961ea4a374e4f3a69f53d94f19c3ab2db8c3810a2e2dc06ab841224fd4e0705eaa96a1ac9d943a0da9458a1dfbcb802718f85d9d811dfa510b8ba82db3f032133b4642a3287ed89d36ec41c8a3942e8266295597381af60965649b49dce0351904eee524c33cb5f59680a15b00ec4bcc1b673283835e7283d14b4dea935cea9f84e0287dddb1db2663894aa3a66a896874b6ac5bdf2ad10283c82beba1117caa21d33912cf24423ef0e1b74d3a1345364d99b8a9c3e3fd19d9c3159398d88ae3504d6e6d293ef019c5f420d02aa31d168f00cc8ccb714e9a46dd00dedd5424500483666a235d540565719fb20572656461ba44afeb11c2595fcf9c759ee9a15a191507037be8cfaa16908a1606ccc003e6433fa59846bd3407bc527c8d4f48c36175a4b7a65ef53b2522a96015856e0f700a6f90014895d12687ff4460911698b3a4f122dd0863050c8ba875eb2972fed4146ac1b701798a209dc65c16ae916674b4d5e141c412b1f54932b047ec1e7f86a31ae6360ad2483a4a280330995641c8124e3b12a866daba4315fe6ae422582b26d1fdbf4ab47ea3d6febdb3093cfbc9b42837f09751df1e325e65ba4a5a22e8880a13ba3ab61198989708002928656e6bcd006a1d90d19ffbd182e47caa30a255e7353d598b1e18e61c9cb6d192d9222bb268fa416e5852986433359b0dc436590e987c187cb2b7464ba9d37192637260e7b0a1589f95b29331471f5bc492efc1a8f003bf82b234af302318ba122a9475e5cd9a831b2bb083a404614d944bd2d3433b9d0ccc1d88247736b5d9c66181d4af587d431ed0158cb14a8b,
  0x6abefa68c11a6987f7a1a77144551df1cb60ca74e551e49c4720ab126abb3382960d4b9463c587c94c692b67b9340b13862c64a2ac21a0f0e66dcf523b862ea04b1e2fc80a817673639e6fe2cfa0d09ba35d728d558c01f3bd181afab81c70f49f590d9823e82d7e1deed2d52a44e3a7426268fd02f1833cf4e52a984c31fc308404a2f9333a66ded56902f025f19d690a2f30c74c4b46922914e024e96cc134167ddd2b48454ab64823c69d84929ee2b8d507c77a028ce958d5b44ff1575006e1fa5af8b301719f15356c08502ab9d745fd9d2d210ec7c3a540af7b492e1a85b09afa4777482c7b80a49830f147f048dbbe916b08ca7292832db6c7e3ec731414b551ea1da6c34eb99151d289774284a2172072740833b094d5c32434d0526b1e630352f7d41cb4d207acafae31150574c6985e0c6ac2066722ce2bb0ac9fe3cde9b55ff1488f28e689b3cc0958cba13c446c2e18a55c82c89524a68acf6874aae52084dcafc4eab1b40955c2d88fbc01808a8ccd176e7c54ad7fb67e8e8acc140f9242107309145b0425f41f8da86de82e9bcfb7943e3569e6f59b0e059c4392bb36d53ba447a0081dab15030b152d0c86425877895023a9e085b4d7d97814f2ae5cf8500c5e925aa1120fd61b00b2740caad2396e33aabbae372c6871bfc8bf2cdf8b27f5130999c36cce1d11f1be9c758c1d8c9dab3c452af329b6e78127e65ab6f72f85cc9b78c7641224c769c1d5bdd8f4389725f286201155eda704c1968270dfa612924ce750109e11e432c90829c569dc3f94af1fdb197ec2a7287c737b781f9590c0741592d232b4135a67dad4e2c39793724bc9458264c98e295,
  0x191140e3b425a2d61804daec571e95d0e0e804989daf55354fa44ce6c9764ed6b25893a49003ad5d3165a571e74c541626544810d0eb6d695664bf51c1340bded8faa938af547e1db43c1be42068aef52c52f716ce09be9f3ab353a16cab114d14754874c518567499d0c525565b81a9585399c1c7d449e8fa0a98a6fc7e988d098f7027358c0b728fba6bba1969c0774cdf6203f95a483f79b2a1e14da45a3ebed58f020cc447211269270ea4a5fc02078f9acaf338934f7a46e391fe0043f520483cf52c181f4adf4135a0c489fa8aeba1da2149e402e2b70c08309a32e1a7814cacc08f06c4f9bc06b955cb218290078b512fbaf4c06f03403f65588bc00cd62e8f3735c5408c6360a647d1b7f44d76d61521d66cfebf1d6d4b7e9b24af2031291ae49f16915cc86fe59d0524394f746cf2ecb1cb659102c70e7f207b0e3402d8b501f9826d844b2a8258fad9cd17c8c42a58a81fab45132c11a133140de2736e7a3f50568119eba57f35a1be1af62da1897be27fce0e7f9c6a5062f726b1a61a49cc383a8b3496ea9f88c34ee627f40a583c02e4916a98311166804ac72a7da2408ca9b89ca9c0ab50532dc29f7c93087d7221712c6c7f997848c2d8833a66384b16ba941f614300e153c0469c8e76d0a58ab90c164adb1ecb6450e010802fb322db23d54e9d8a07aea44fb60955c7f4f1885d30dada518c895c299a227b603c2e0de6a09ebc881496db9709c1d327c8f413027d8a1f7e0e23b64d14b9784bdba7135d46de39830bc5c5787dd7d55af8049f5aab5dda0ecf0e738bba245ca8238d2294b11524677ed3ceb675dd30bdfc6fc958f96003652080ac3bcd1bc8,
  0x1a99857db485242bfbb8a0eb4afdce43acf8007f04e28088934f2644b779bb37441da844334d24f4811414133d8129d2e484b3add2b61bb3683fa866df09a4d92ce5e9411ecb27a28378e4677d227506644a71cf16d2f4cb5be42308dc9a715f709237921c800d6a06bf6e32229a4be5050baa3ea80a025c62880b3047e44f7d18d28cbabd6360473aeaac54976daaee04283e95c862c15e4d00667a95bacece2d76d12500d2d0f852d3be4e4743bc86afb2bb33a9f946e1a1cd1a05959b9d21262d9c6facc240017468307e55377c85ec4b2c6c832848e41c314984b933e968306369aa46c38e4a6d17c14ac328d50698ff605f6b94885ca9c6d5016d31b0f7987fb65613aba74b24797ef774fe80166a4a74b4a708e4e5aae09d116c8263828a38afaec78930d016db946b24844ea6234955178e9af8594d53c8ec76974a9b42dea95c7014b83d6262b5d6b842c8d3562c9423ef953b5443a5b5df998994a2f19e9541e02cf5174d11cacb5f0ea940d582a8e1da3249553b289639012cb0570d9e46a6b70073766a3ba1e9d2ee15aa11941d6aa7375935a792ee521fd2f16c7a876b2bd609ee2585caf2ca33594707d718f25cc185f08b630067f78d98b42a10ad229ebf4322c538646b25ca629a1536d5afe01836016072f7316314b08b4898ae1209a61ca61b49057748034b1b692171546bbcd31eb83ca43f00d293b369e98be9216185000b2fdc7245ae1cda0c3c94f4c3932c613ed18a131ba993deda079dc9db49a71f02b5c4d7f47bc6aec505163f38e2267cac5dcb35d155e53066474a3341c6bc70c8806fa24a7d6d2f727b059928bae422baba6cbd12b495898a,
  0x584720c62cab82d44489a53c108a220b753efa91fe10919c1b57060fa641f35e38c1d1c06829693d8c6d9ab83f0085c9c3e8471e18c02a421b950e7455b832ca0289d0d3ca9d125c45c152353258058f82c3710ab1a81824f8d85a349251a8875c07eded868796241ac7154e35c167fa0a8411cb85d9f1c3e7038213a2e6f5378de0a22b8c4aa64cd60ac124cfae2191c44d12514b24d933586f0889829d598531a393870c22629b5b7f60006d008ea0a84eb90db565684115981e10661f894f096a85e4d3d3af42c7cafd54540bb2bf6e367a52f91852fea6efd2d85708766067e138998f18e47b90b37202e38746123e6b6c6881d3c3b1d0d4b3bec2608f44d5eae6302ac99ba3307e63b5cf9cb1ced7b563072dfe4265e397783c8e5bee044e35e47c42c933196334d02b768a0203789fe4798acd46801613c7ff509b2a241d49771643ae28b0cc35afa7b6bf7ad43c9d3dc041fc653bd13ab4de6fcb3795890f15c3461a72e335821b0a2455fa143d334128a158aee1a71386999241f2cfd01b93ad14276bc4787dd3eac26cdaa34fc1ebb2a86abb25d8f09a5f67277f7a548e3471e8a9c81b20515b05a9366999a9873aa0960fc1a4aaeddb364c2372d0881c835a03b9299c69f9aec61a1f67a12db358c6302348f5b26d95700cf364ec29059e0784f693236d264bb0f362a25fcdc9967da0ce8914a9bf1db0c8740c58c0acaaa99ca5af970773fa797c2d82189b74c2c99dd48bca690bd1453535a0a35baca33893901f3dd2b37360916f1ab4e573c4ad5d89d9dcb5378a0ad1690901dd9a50775a4ca210c5e4300e5e7176295ff8e2608e0415a0b068e0a0358cd467,
  0x38062588f1ea28b0cef23a1cba7e08882926cd6300c134a46761af50245eac3adc0da36cfbc3a941227a1e1d1c589514ba835fac067af122a37febe16dc15466c878ca7546fee406266c8a133bf921c73d3704cdfe381df0c2980ae0db688e3feaafe59df4a0ba23251c6d18e994bc5122e03e39cfbd9a5fc4994409b8215a2040a05284601d9f47287543732d0c1291942744dc5ec5878daef9a5da20b1d1a01da63e90cf6cacc4148fb346c2ee4689a0a03a0363cd70ad7a182ff432cb52e3894a3a2828b8f3364c52e89e2bcb5a8b6a82ca62f7e4cd9c18501954449b25490f88b5044a0c5575121cff1f7515d72f506a0c39e50edb08990c6c6da28329e723f83813824f7d8bdafd2addca20154d8796a90143f668cda9b02d540aa6fa08d1a89d824c43065ff0253f8c18c3ab5eac8de1f38a9f19d658670aee743961108577e1aaf7e0d18e31b20fb4f04e29520745be7ca4872dc066e1d84d098b2fc428168c01604df0c27fa6ec4112268ffd93e4412ff101225bc7f4bf8d204cd3e2294350ae0250d03f1e77db3f829f9286d8502c022b40d6fe563b9694d724520afbca00ea02daa2b04f562478fbb6b53aea935cd19c0048abcd34cffd0c28166d3603826c2068762a842e32f25ea95a29148a5c09101f06e6ea50b11e388478fd88e3bb0718a36626f2097f022e8f22fdc74ead35712ccf89a60ad1bf983eda2740807b0a24e075ad4b8539a638e996099b2ba8272fc973f075546b441a2217a41b3c643643d45a2f1c8033682a7d3a2742c80c28f3462f9372b516cd361a0e08b3b71e341ef49e978b60acb0762674551a1930bf3ec11999d01cc729a71d82da,
  0xc9a34bc54eaef4ef3590fcb07e9cb5c24dc84936b08968528e9184776004a5b1853f0f15549868ae16cdcbb8dc01849ea70d4e69fc30279f1af71e66a04852f94490a7ff2b8259e2f293e80810404cf408949132254ba46797dc76268017c150a8b63e95c293b7a579c40f10102c1db49e279d76e24c9b52f2e6342a9fa4c2d6284c88687a006817029a2074ae496845ee01f84af1100e54785d3114c63301aa7f6ea6ccf86dd4a3d775787a79593a26294c51da0b06c7b960e19b26e0e1cdcb633866893c21190504b4f6ddaf24b164f6fbf27b48da3050182e267cf44d2dabe51b2a66929f016dc4cc4a856d6b6c04c49aac4808d632af1a108aa11f79ac0140b887e3dd5917059b727384c1e2908c4107db45d965aa699b752743a1885b4cd5e2d6200d99b0590a61f835a6a318a67a4eb06bca5440e0a412f1503d6e844f2cdd55d514b5e2938ca0bd3e4a080ecf51f0fdce63a0ceccbfeed7cdacbce93858c5f46a0650be5d4452cef2271522fcfa72ab0734d1ba2da0d559770cba8696ac1482d2ff7f8c255af2108b17dc09916734a868b7a28f3295f462f7a0e33ea2a2982e7cf4d65d0be8fe1c0d48f3143616baae358a8b2040b90bf79adb5d425975fcd5c238a5ab1677ca79424f5228de5012dc4c716aacecad622158653bf9411fb92e0870b3e40cb9fcfb54d17014950d601bf3981c07833cc6ed0473f499c3e7f240185acaca4ab8cd1b054f317df8df224062a9aed5b059cadb0b604e33c19978f2a4bb4688ad632523d576e9ecba57bda5222eb315000c41a5469e1fc6bc84f87257faea4191299c856d46f57d081f527369a10946f38665f54adc53ca4,
  0x180306a0d2bb8f2735659f11482502872a56da21f3e7b9e042cea69dfaf95f1900d745cb456b94a988f185ebbac9c58070935841e198f46df82114ab96687237268012788cb2b25a45f8b44b42e88d16191583c2e351ac013166a3e1a50cab052a14b14cc5d62054913a0ee3da2240857b6e7b360c0b692db8b773907e066bb2a72d150bf80afc0c48ecd4ecc7d9a3208765379344e1a6de84b106d95e9d504eb755214a3364546a72efa418b2ebf0dd0fa40f1f55714eb244cbadc346934295814a582b19296b81174b17f8e416ea339656ef253de1bb4513dfc7b8843e4fc7b085866b970d25eb101557ab3bf744490da7c25762b8fa51024c25a0b7d1d671e39a46059d4401721f163b4e4f8b0e7b6eaeb3a7883f270edb7af34b6262056276e9fbee4a31b0b39a047c4666641e038fd00073357fd01cd668560a7f0cc693eb461e33c849c544dd01510478940e96144e52540f6c8cac0624a8ad01834994448682af947121981b99df80cd2d759e434ed33adf2aab186b41ddfa5729d28d3834f1cc6de92631488f4f4e7475fc32c052413dfc5d0abc84fff65631c5cd7c1fddaf3f519d6aa640cd627ac70ee5c3dd24e3458eab878446bdc031d2be738da2af0aaa2851c3ada2ad745e788a45159cc6bf6d455f878bfb2a6286d7e0db74a0b90d0a0593ecea56d3e10383be85b7e16b2e2b7c15cb1207acf464c7bce5776f08e0927ba613c00df45abeb914f988e458c3064c00a761a4c92559a431d24092ea982c8b72bd6f75253345314d3e4e23d5a42707675a72ddbeb059a7f1ccca0ebfc0c7e6e8847ad364f3e01516b96af12213d394e4e0d998150c269b61be65,
  0xb140720ca25f01cce11a6a0e243849053d41139784626430ff6ccf6f7a635a7d369e4c8c4e63351b29d1003edbd7acc6eea09d721d6013ae689e516315ec54e2882345366f22a342c22a08d075ba8b85e9811d86ac25242e5754c52145199265c54cd9bd2f3d89e565a31d2c00a535d05c892c9ee582f9b12e40b9a1083ec065c6430a876e73a04597a28c0ac79f755a000d7b04f3f4931b81ce95d8fccdd02da74affc54aad049bc824dbac8f256134c83da8ef71831afbff0c0de4d3d0a3734a9fca21401208a1f42ee08518b2716f93729c5607e2264531cb338c3959a8447a4c43618871314d366180ace795c8669a1891d7c0270c3ffc83cae6704fd7c8033cd910c99551989fe499d5810e7ead12284456f14f012d4ae5b4ab0b97d16b088cae6184a624eeb75933292374d8ae14d1e7ed462ff39ce1ba126a67e7663535305f5d5b216d2abe32acd6875112820e430312d47384b4c6b5264c7eb7a0838ef87bd98949fa19b65f6e6dea2dda2331a3d4a904d860d5011ac9b587c767ea80a791ac3559848e3b2e48bea0841a5c94b593e4e5cd05d15797ef298a58e5f30b4d8ad7093cf6701ca08946ca08c10053fdc0cd038390336744ee6c44b3a323e303dbe8240cd5b889fb534bb5ce90168687f25d29ae9f72c3079f3ccb23b06575be2ce03a87ef10be06dda54d65608b005b9910798ced373c288c0fc1d881f67e5db70c3cfc8c3fb7c9ca3a4847c3417fe349186724076d84397f8a229704c71eee9ca684b08984a930efb685dec9d4940f368bdbe7d73354a43dc96af664b647309f0a6412bc7c5a3de85d4b5c9b4eb9b911c6b74d42379cdd6e0e4003d078,
  0x1bac80c300d13158797765fb00348bc013ad481a8b6533a941fa1db993fd5d61f9a9abf135964eba15632e21602c3c351de43b0ae5550b7de53c5fcef9f5aef832b7d3f2084958459be08fba7f38146aaaa92183e1f71232523942ad00254c788b1374bab21d1c60c126bcfd385de581659047da81bc904f81b0b434b65cd305e3b2bb2372a88b0a3de114b450962149a941d7a8bd7c090ca5bd8e765918123c4ad5973ce18660a142f1b7364542be04a9939e6cc6355b1496d85eb29ad67ad1cd54a621708a1cd2e5133f8a461d2ce8590c264fb83270cc20c2f3e157296a9eb3451fee989e5640e67d8c2e4769a6aabad7dfa8a800e0adea6ef4c5c9a0330228d20f14ecc23e7833c04dfc057f68f789126957066c82ea93e923cc63764eb02c4e88d538336405b4a4750a056291069c18708b09fc5e313778db5a9c7219dedaabfd0d7b68d9c201e524506045eee4d41ab951df02aa852708c9bf7509cb6a99207f7d69ca93b7c57a0ab332ac218841cbc1ac466b659e7aeb1a0138daad5a0869364d9a69be66ea494b5de0c05c5908ad90d80e6bc7961676150fa744c168838babe32122b238cd1a57540be41d4508acc261220b06606d5680f81873a4b622aa2082e27479de911588f72c0d18b25e640a1a91366ae82bfd2ab15f401a02b99f2c50e58c152dcc1d96e0798d9a900b6032941d194147571efe634bbec22dcf0542cd5ec9f7f539d8f6eeb65c5399e1aca2987fc08a554d4450b5ac44ebbcfdf4a54e920be5b036c4da7d4360582d54d37496e6e8e481c0b3573e443386165fcbe3701d02d42c81348967b548f755ce7c889b804898ada615b3d669abf1b9,
  0x4f1ac4666ccc152505c8b10805fac81d11041b0a2dd40b359535c22501336868c0a79739518c8dda876ad201234d64b089ce2e571a32b203f206f9868a363bf233c5138e70b4d0586d7864240af64097ae226699797625b44b17ce089119f085550d3ec025433001a067ea233e877100aad65ba283fa781925a66f07ac62682d14fc424fe14490118c0401ff2f73943b3d01be8066856aa76cde54654520efbcfc647282f80502d2dbb75a3fdcd21c4632221e9ce6fbbc780f97d654bcb72378526a70b76798e0f3ace8e5e247460a3fec69a5ec6c9e180fb3cf76cd8c58ef484c3248c598d38721001474439d846414d912884d7969f661b2c38321f6fe962d7b0d9ada9f9135f1c56c6bd8613ebab29728deb90723239a0e20d3b1189422cd41ca86c2cd446461056280874cd0838e509955436d21f2cf4d386810da1f4df7fccc5c3646244acdf9fe82b6064ae84fe55e602b05201ab7b61028c2e0c4c8598dca8b45d551b8dbf02a030ae0661a2a11d149a1a0acaddec3b565254002ec0b359fd9256e6834762d118c7fd213e723e18297bc238144901944971a8c8f0c412ecf824a4546295ead838ca9db794c958e51051b6a18d748b56c60fb29a2e055b8c08adb6569f17e3c02e892661e572183f1b3222f798a0009dc410a6dd3eb31db24a2cd98055e1f5b4d39e134ea8d98b4c6d5249d334bb78cd08c95e6d6115caaa5f690f5690039949438b62712752ac1cd890e6141a17b9a0292c732e28f5949ac463aa0c0ba4adf14bffc08264bb059570077b81eb83aff1d135ec320183218ab39d2f120fe11937bc3761d029fefd330963084c1178d3cc84959cdb3cf6a,
  0x57610bcee0c772b58fb9bcaf2db322abbd3d029800691b1a48c35096e0d08488ced36043b7e62a05ead9dab14c9d17126f7e8ef09a4af323983b0b8b6ce5e1f38920d14b20fb8ccf7f2bcb7d38a502f24d76602ea2065b9498c5c04cf8ac0720172c12567db79cce11cedeac695c4cf2be089f2168aee45fea1677444279526f06086097fd3ce36daf60a772a2fbe9b0741afd257a0d15ec791f8d6c7ccfefc318e90d16f8e01f1541dcd0120ee61030809fbfca725a680f7dd54ca352a089428905c885689f15c2e38efa084622aad5a17f0ad535f90fba1c92f096e8cb9f94cac17ae5a21d2cf0791b854bb8270ad5460f21d8d10fdc790f502df52fd0148bd4b03e568bc38a84cb78541c545030d6679befc57f0f2414a00a2cb34697bfadda34a2d4ccc2fa250a2f1851d50077c00f70711ab4723ab14de4c8c2cf1ae9cf51dc2b0f0e46289db21d4fbcf16a691e8b03e5f010d65597ac44e13e35af4dd58f6e9a2740c5bd79f2236b53d5908e081cb70380864128c94be86219266fa9983db90daa54d0152329a1de3ea4731207a591693117b4a8768a4477552fd59ded1b329d018b3558aca949e89a7572796360418a21c9a1c15444e5a3660389d199e614fe5389319fd09046315c393e81c4dc33344cdb8e024d637952321315b5695514583f96726c06b9c0ca3cc5729188b514d8bc0114bed0989604175bf72c6ebf9e96b298cc471b91e9817d28ed1e1259627bde7201d61dcd5d6b93f19953d6a10059c4a2295b6d5a81c07cfb830d6630b87b150d0ab2f4ea4b6d1d06a80c2875d6d4549b574d7e231a952d6672e70d08e0df8342e174a09761c1c513d20e23,
  0xcdf4ecde8e3341f6ba15845386997eaa54a68765f0d6b0c86b83a67eb0f843c9a1552b553e7814a01d4b9e683c734a3be832bcb8a1a04bcca0d74b63304cdc730d033c020041c214be30565269a6086ba882a4e9014dbf27ca1568e7b70c932d7f1468c54143753c20d0e998e01427d1b69514749f624d5e98536d914f749e9e2a191e3a2403e276b2cfeaa186714a796473ba7b13d84e319bba31ea13cd4a26410f30610cb5b84c555c88665e94aa1edd2ae291a4ff934efd7ff50e71b396490fad90225c6f83501d8879ecdf4e2d3c72fc4676146770896ff370f4ef84fe0785aaf7a97b0e771702ec2b50c774dce3725954ca11e0a0059d26320f3422c4b46fb48a0df0f8272f62c31664cee1d7ae394c6e3f4176039d4b8296a0d9a53b06be48edfc605a3749eed102aba813e0a652ec019d082163ab8b6d53ea8d41ae621530ea9caae52d072075601e7f94e1710d21bb3a3f1a6976755a06e6d574d685c84673021e550630b56fb6f1f851268415308c38ebd010cf0e08d9372e16bc681d565b239c0e8baf405199c7089a33191cb3a90f733129f67d7b29c82ccdaac6b88766acd44799247bdf3d3f60ad8f1858084f3916ff0a83aae345cb72552c1400b8fe0a6e3cc512e24e8cd9829282a1caacdeb5d6b9f1be4003179e23516f64ca00ddb052f5296d3642dea882f2497642e4ea2a913dcda3355074fd4abec48409e57c9888aae8bd44eea2f4491270e18d37004a841a683f22c383ceb28406493fdd9724161b6930d8a0792293cd4cb0aeac88fb7096e4cec4a9e11086a884d95cf35806744a1dd063a89e1252876820a495787bc1cd394f6e267abfc83a18f,
  0x754023e3bd0ad54fda7495de62bea39df8015fa51b405f4a01b4b388391ec94063516d11245950d644a45db6993298904ce75bfbcbbbb275008be5c6cc796c64a3235ac2409f0e5660db63176478e389e9ff1a553e788d920dafa1188c1f7d099af267a9ad2594f1e67a28ec8f02cd5353147adbaf6be98eb72dd985af64aae8da4b40197e523f0a4b0cbd7926f95800c12fec235f18c2224a86d5378883588d10143d2e8e191f7e7c73a188f5534f1406cbd32a2b24f70b85dadb09ebacb20da740f0819aabc53b252c49eee5dec34a70b314a96d446e950fed910bde66ec82f6d0054f3783849fd4610ea07174ad5427af59a201c42a6e6f6d70ea2a738815ca025ce968e736d08f8137fb61616c41c04231939296474faba3a8ce387cee6b380001462b84ca039d5157509bc84ba958d135fb8e3d51259701918470d414ef50124e17e2091b10c4e21653e914dadf70c024f81cda5a2f55824cc6b3545557a44e236f94918524d0312c55e75d6a9db51f64a64546bcda5210881406fd0091b9536129d0c6b3352f4282c93332de98deaff231f6fbb7dae7d4eac8992239a19709061142b8b9edee55f4242dfd31681bd7944920550de9180c179c3b6b07152f21ec6b39b2949926bd4a1adec53101ce852f44b9f6830389891776cbc26c0254348647252221204d43a259b6d0371385757e0efd15e6eaa8551dad4bf7f592695b5883de4daa26056f65a48910c4e0564a5de10f4f31146616350e9058aae14970670de26f9c3403158f044a74439a301212480c849a90d77435bd4de6f2c7ae8d6995a0e05cab95cff4b6b78dc505764c1c8210fcb80f32cdf12ae4d206e9,
  0x41c2d610bc8231b8738b33fa08ac176ff9eb7a917da0ed99247fadf855dc6c3eda0bfaf90e6ab014a7a9085d33ca54f6964d1ff25f1909e6ad1123ec54d81c942d12468a7d2e89683e6481592354ede11cceff1c6645c8fc6ec5ac41f2f12665ff002e692958d52026ef22a8194f928af7882b45606d16a07656cb90ec7445d252921105c43fba446f8ea29c258571b8889a2469376505548df531326083c417d796c54c4ea225b78d398c6b52c0403a09129826891b444d679e42d47f2b8a01210f691c1452d2c5ee50b50a19fb8a52aa590f6292e947ee349d36878c36188c9481305464cd646e88c0bb2dfb5039e21d8becad61ae0a1d2164a59aa015999d98a75470a30c0b4b853d026821beada0673444e3bbd45968a6c269de4c0d0b13ac182f9dd7afc7cb3a627f55e57baefa0c11566bbebb1b933eb15c822e36167fbc5bd4332f44ad304f230a89c4cfe26b5a892b931117b0916d3794febd348fd637bca7249b06cc200b8968abcb4154780476d94bde195c8fe98837d187e0e0fb68a2fc3f8d343cea04ce4b156993cba68a346ca67cd63068e56c9902679f15eab4a89c5eef218850e551d474c32c425d8afb12867106e40953aea6432f57448c3b0e6658633ac958262506866ebed93ade21100c3f7b5c7a680ef36e3d294cba0c66be6a68ac2048ac6022e8647b2c78061ff93d889a1c742ffacedcc688029a8f0b4d54af0080cf4e5191e4bafda516e165326549e0a022b9bd71530f409b3ae745e2223b6c2d7ee290897ca19129e907a09f05a5e321fbdfff53d5efdd3c13993580a5972f43835f9db9e0a12728003138f12b8d20087dc86e780a775b6b4c,
  0x6f8059f6d12c4a6cf777af64883074b2402c9927d67148dee212f0d6a4570fbb4190bad1a71a12faab6a2798f25a75995faf80b1a3382d9f1779a6524bc14c1b72909283d0e9398c91352c88548937510abec4841624a4a0566deefbc120e9c8f53622cba66488312da32b53d192c64561e3eacf53a48203db11a772d8436738579130f005a13d047d9bba1a49ad73f4f40775cd1d52f6c6c858def106834ca93b88b215e43cb55018091224fc612181bac95f7eb170afeb2933bcb7c310edd544cd4ac8c53a662612e664d8d12d0ec446d8b8ac03a79ea57c3f2d19446fec959410fe495dc45e6107515d233d3a928b68ac4c611cb9a0114422c6dad8923d6da541efdd32b048309b332d9307788b17285565aecba7581cbf6e213922d8f5358e8515e339b10ef58a0ce15f260f64d264f93e115db9f3cb8b1497d2a464ddfc144831c7e80e59ecace06bbe976966dd448ecf8f85c540a0bd6f13c754649c19d050dd5668a8c96ac05636e1374c65029bb31369cbd5a2386ebab9aa422c6bdd10ec3b24492f9c83e07ca4f587b0bab021434cd31fc07f545e278cf989f5fa8f9d70296084f005fd54b2de0eb5053ac9796623e7d9a736a7af1e89e1b03c0aa0ec3f74d779ae3b70988a9ec45d1920bd0f8ac40f4f2d8ec91c75b27416f1342b9194d0737ecd0e19054c00ce3dd5e0854dcb29f69b317b5a7a218ae5107f81e4c20294100d061af3f88a01af53bc62c43a0770f107d024a196aa6abbe71ff8d418e27a2410ebe8b54351e70a4761b9e582b88dfad62d5f874b6598843940e0e0ccccb070a79312e86abdaa51d96a2f195e8e0cb184322a5cc243a07e9f4bd23,
  0x371684090c197b82a386f6bb5ce91dc8789367a50272cff0d2eb518035cfa85622690d697df77df5cdae9180ed3890f6ab1e9ce2cbce02279d63568482015013598c787dd016c516a40ca8dd6d41853ab623feafc7f72a82105603fea02c6d697a4ed56c12b4a7286a1e974b8a518d0bcc3826b20b945c5664363bd6bbf8fc312bda71a580564012caa0a218b521fabcdc5f9e4058eb331d94e17494e1560ed0a1948c353ecb97c719c4f270b0a47ffc46f23b1bc549e68406054529cc69654f629fc129033c84517c6e52aaa2788123a53bc4a7e9c8fc9846ee291b644167abb28d05914b6cc759955bd80084c90326e8ee87c77d21c988246412ed47cc52cfb10e3e5dcbe80bf9552120762ae495dd0ccdf14ab93c10fac86d0a8be89e7272e831a3b6a98da30c48c191e44ed1b9636a1aa36e06bc9d13f904a24876cb152753ca171e46f56aa44eb3c9a5a73466c492e10c8a424f1d8a8941390c98929955bc5710eedfe001bbbb26416fef61f4caa120c55b6d2edc57eed3aaa03ac92d66dccf65b17986c41c3f7e0699754f79909fc46d18f7e1b6be019e19260300485b65db19e953a5fa2b2e530526c5c08a32a849a2a62523f1abaf855887a8ad46eecab2de18b1e4af2e109005a1007551cab9e79437234d5047352e16828eaa4c9eb88ab144399f86ee154fdb0474ea44a875861df04b4fe049848a694a83076983b83b47841aa43989493d06e47ce3c1ea160af16c37fac6c855a2e8577c5302c153c25c7a9174aca0ac065be9ddf99c1656135200b71f5894a7aa3ebfa19e4d857c8f80e4f7806da1c0aa29bf7837e30f74da51715208b4f2b94368e72b81918e,
  0x5d82c5bf29ff0403c5883dd88a0441ddd01fa01482932bf9dfbf08a568e571428168204504c8489a0e6514aab38e041115f018dc40791420c5156f88d03de2ba21e670ffdee2ee63c0d1e83c260e2b8f24bd09146ce4a4f4b396967eb2d97465c0c9cea2b72aa66d02e152f30a42b0e4c41e821b6ef190ca70b3038b051d54ee172a29989eb3496230859bcf14e0c91e48945b4c578b29eb43498e468c2e735641b6c75e6369a37cf124f56cc3d55402b6d20cf840a304010e21412b7314239414c75cfd75d25216b93122084f00f4f82d4a2c130d8050f59c5c42b4ec016c805b9531ac808942d611f7e19775b9b707334a0297719f4d0341ecac38a13334d496ac7a5df3cb347b64398d4fd491e514534751b87d70575bc23fc820c34c5da6b4c5002d3219e0fb787c28cce46896593feee82ecdf772a721e34dc4c5b8c3096288598c7256494dd91b2ee3710048b8a489c4b503f7134fb41502668f80282549ca60e4d6d7e350c34c1f6050dddce1b513d2f18e09e11621b587325b4e6f923a08f65710f9200e6c5c591c5acbde446673d6c1cbdba23b126c0542ebc87d5b22786414711e083368290174d79e93d8dcfb5295d56f5c898cc8f44e1580f68d640b5d8d7b29b31823a1ed98964000b0a882d98aeb97ca775c7d916a4ab1439a26d98e541a944c599ce8d41acdb768ceb0d19da48840b560d43b116884ef48e2f97485e4d64de48b11fd18eb33487b9debf3df7d0e846670f5d9c887d1121dbe970bc8f381d25d30e946514cc910545b70d87aab0e9d7e8cda199dc5676819023034664086e8f00e8ecd6152c1682fe8e1f55ac496d890db4a12565e2804cc74,
  0x8919ccb2da6fd93ebcb0f6df49971d806d338c691055c6f41b75a50eb50812cd6561d91560bb58b8d1c2c5d6d3c714b1f4068fb7e124a39eb294642218e0cb6a2e50f1cd3f06f99c20f5299b45fd13152163ebab41c1ea74c0b44ce29ac26c9ce23207418c4b97b7a8a289309363fe10c8fd2d3f90e7e6a6134547312a96ff34a13cecd37404bde65bb6a846d47b3742cada13822fab5de25fa48ff402b2428f62456e2756dadd9ec3ce5f3727e39635be861796e17442f79e8a81da4c297670f6681d70c380eb2848fa3ae02994e823a50f2d087e14d1b0952686ab3a41b0c3b605950432ed3382b16156522f603c0ec659612dec72d640f32ae45c09ce397797ebdf04171440c38ab2683b6d8ff6af86849c11b6ab23e58b3393c9cc9f5cebb75d9629513aea31613863ab7612d3d8154a8f1b5dacaca41d45a286ec7529998a486e8c7905793c987524ab69f6fe29d0a016033600a1ace05e2287b99b449773f059d3d10ecd8d91ad99c1352c4f1c186e392af80dd14511c522dc1119692a2d720b8081f18a18cd2fd570f843cd39c34114a80a6a91ad663f10c10283432cbcefa08a0f386e94aec5339adb1ce85ce43e803144ae2aa212bcb0a828b1b5992c476c00be5ad87d968a6da5357d9e1cb7b77e7b476b20396a22093f114542aca3f9b2ee8267a938129a83cd75c14b09d557661ad54120e660ae401ce164ba7e773ede56299e5b92152d59dac69d0790accc2650a29723e2cd50ac8d6e3676c8abae9991f8e95b0790cbeb345aee1f0eb002c76642a6d3a949596c406341ec6ae98941a73e260daec21b9ced9b0e0c8d8d69665837f499732e618722067c4422,
  0x3f49a2dcbe2a3dac5060866cbb59dfef1d7443840c72dc6d31090743f6ccca5a3c0bc651953c98500336981de2c35e27cc7aae60ddba4d19632036139d402e668c5e03b89f039f487b84ce21354855de72554f4e5205afe31f8e506f50c5794f28e32bf9d2ddc9afa1ff9a68c68505788ee84b816d63122425140da8793e8cae5cfdcba5ea7926f02ce537d44f3ac0d692e2c71c5de1218ba024d6261dc21015e0f6d3e2ba96093b82034f62e5892bb466deca9b5542ee3fde0ea432d39aa4318337617366518ba16672eb4ddf8722420f85730c5e0839a9cf71e54c8c81dacb4342782d077a63041421359aa7e026ee789c69307b9d661b55eb385e18be49a64b2d222a9b40ede14a368e24230230888520a6117fe8acacd08b23778934ee66a7f4abc63169f7204a38e3ea64da7dfa76ed50baa930cc3268c70bcf44b0cdc800a71a34b77649801509d003c4b4d6a5ddaba4ec10e146ca426229a4e03bf3e33987570e4daa75759f9309cf1874908218904390ef33dcc6577804450338a1ef2102f7b5a5e3ffd248cfcda17136a128f4117bb56e870dc023afc4024192108106b7630626472dbfe7acf30765e8cc656a782b5d03a7fc325820e9b503b2d080090bfca1b8a1c429996fed41368292ba79a7c3fe2eae08aac9bf899c10e7bb2d91ef4339405766152a8fc3205a60436bb4b92880621b1f41e51156352857f90a105dc6ce09bc655cd8f87a83ad0166c3edf44c787cc3af7a4e5a9e4836c9baef23a704c4e9fd953ab22eae991eb81ad393629d363c04fe635c984d42cd7de6c156d2dc92cfe498c6595491040c7e6df1c87dd55a46b4718e82cb54681193f2ab,
  0x81fcecb75467a1d942916a0490a107360d4dba1d7a6360ac3aed2bd837b23c629a6926eaf73821aaca428142b8864002f65c1f2e4cdc41dbcc86ef75b97a150bc2aab77af06ef2aa2f0985e33015517d562c5287f4d61106bd6c5c56046f396e01011d515b33c908961ba062fac83acc83b500ace48c1d01a82e3e2880fe4f864925016fbe352ecc854dbc14011a678a1c68edc7d3135e1b13d58f3795dd7c0a7114897c7b9ba6704ac9f436e0cc3a5c4791030d19815f6606d759426097253565e05a9b57c17ad994c6eaf30c348abbdf79eaf4a4e057d206fa32a978b02866af0317f90d80729cfaaffa451137c17e6a279d777a2438709635f5085576437239f554f1ddab6ad923422a78ac6f190f72d76c649910aa9807a489418565accffc7686534354c8b1892076200b5d97ce25754f1520a74496bd813c85565c6b1ab861cc16580d1b6e8a60a2ff5371d6958416aab426b7635b2a0fdc616f568c958fba45716b1a6986f1582a40f3f16f53d24a671086fa49a37e0a35ea05d3a45ab806d34d89a475845f340ce4abb9c49b8d6188c082d62ea1759b02f0f31d3aa52eb7136f35a701c45f0d95f824c0a35ee110536b8a1c2428884cf683184f805d84143d1f1ae12c7f12f1e2bf2273494e1411a8f935de0d5771c64c29ee3622c269a84e7de4178cdc4195614188df7e68ad0304750ba210e9f667532a8d89f934df3e6cc63046b600b0faf3283136b705ef9854057e7f2eb9b043f1aa8fe351b81aed910b0b30da006471854a3b494d63e25f96967da26b18ae7e70b764a6ceba05d2f7f703d237e5a90842a4ce8dd1d4afe1c22c562ae31a1864a0e1b1c0553f,
  0x3777cba37e43012df9080aeef17624083d98a264735658ddcb94166334211aa275c78961d272985834ebca7a78d2755989cf050454ca4d799614afa7c55a4ab54c83d18e08d762887dcaafe37095b386f434bbb7dc45cff2d9dbd1c8a54496064e207c9457aeaa95228c547ab8d4bb3163a49ec36cd618d94e1e1ad444dc04e189c1f13c04b160535f74f41892b5c808fa1b8ac7d43d86079128b4f32a245fb00d01effc52229d8f08f1c07b19af22d0d5e1ad5431cd3c7fd06c01c0720893094915726ff928d4a7f14117de976cb4bb8e84b984a865ce9c0c59304708ecfe4dddaa959bb29dd616798911428b0242d31fb85e4572ad1e08192789765c4eb11fa742e321d15a36c4a4d46408e94f398c1fc840e66178309ac614c95d5669d591a7c67ae94082f67c9c5317c530290a929ee9c2489973b5af7096b85d1b242b373b2266242135fb888e860879a7f2ee52f0ac69683e246cbb44d62a2f6745e82803e74f27916a79fd4282bc676d4e093234b467e25a37342728c0b3846712e2f9a69c73a7a059e1730348e4617d0dd7811862712914643dab23f42afa071be67ba3be977565eb5108e1493151485a860d235a5c52cf3cf791107a9164a266e1bab74c6bcf718d74f40d78744a712e022b68a2ed74ef1e03cb00ce6cabeb22feadb1c83ab657630632c4c81f0d8176268fec2b9e231609b9c9fc8309761d0fbc72f25e916eb8eaa0a4133521a358a8d153dbf526c7336e20be32c6b71c3398fe133695a2b55a549b23f827fd752d4c2a644488e343dda77b05992d63c775e33287ec25f99405528ca9d9107bc50420b910890e6cbd3547dad2dc990557339c5f56,
  0x2bfe2eeac51448be83a003607b0c548e128e8513c4721a524d52507f92f9d6b400210c50696a8b957315e6b428b0e81a732467fe44f3e43c9c7d0081370830b5bce9f094850e3a004074f9966ce740a6f25cf2ba6a82a78d66abcfeed29fe563e7c7db10ffef97df62209a21695ab34a83ea4350323ac937751449ead97b28859e4f7481b334cbe7fff20d6a88b5a67522aa01c31e0b0623802c62da8cf0f54a424423bb07f5a804b9196a546aed8ae4b65fbcb68326ab10780b551b0eca3cbfa764fc7c7ed92336b4371e02db1af10b012946846db526a33c3038f1fa836d19921d2158a5e7892a72b01287e4105d1b563f5c3095325f028242b7ea6be51aecb567d04181d6bf58ec0011132f670c963f96e773b9686e42c2e930dad5803844b7f247d8c32e488ff8025289cbb25d0b564b16255a2a2fc68fab1caa0e28800cc13ea6046df65c605cbe139a52c24a0eb917d1a5757aa80566c0c21ba5003656ad8263b04bdbead2293af08668298ab4cb439b0a6b2529194222fec48365670372257d49c4e7346c2ddfc1b9794233a19aa6955904e4877f45ef3e672f666dd206916d5dea7d6a6f6690d3e3bdf69dd9ac47f4c8b86f6aeff10296c58e5d48684d22c8d1ea13ce8e372702c1e5db0cb320014be68853211af378f5663de9036c276cbb940655a74b1cabb5c29aa625e2e13d010a2957e53382c0242f9e07835b5a8c68c67b4d877c27c0b7721cbc5745968a11a010e2b4a1811fce54ec09c3b71dbec91e346d032ea1336bfc8f7cd343f8e2f33c06a7cd00152f16e12ce0ee3ebb3d6b355be90079981479636cb109144d794676b566d0455a0fe6d57ad571ae,
  0x9c2081df8e917f31d8a60b962ac28fbfba1ce21b246cebf50114541c3a2e6424ec2644b130859d14a56822512a1104a2be583fb8acc788896a6a248be291ac37a217d5634e17e0c96d12068e312290e805b3da2bc3c3e20a4f6a441edbe4d201c8d64be59fd69376db1c4e87a8a227ec6ed08b250f3b8885443d00b234562aa7094bd91fe74742204e5c2cbc9789b2fea75ae568a49a347b77a9675535e2cab5228217ce7c2a17558d01b5552a1587f2697d1742a73d94db5a63e4e4029b2c3c2c7f9e763d9547400dbef268834d30aafa945e80035e2c9333ed51ef9e7da899bfec43fd2c4be6055a94f8a410a316d50cc1893ca4f12512c4a672d5f504b1588070d61cb801a398515236912d299e93da4568856ad4c5535aeb6aabec057cf38c75c6ec445ac299a0b2d78fac38a86821b7c47118b187aac27a109656c42277abbd6076d0e40b513641812658d6712c5411ce9d05cd54a25331a69f809575678549347eebc35b5b09aa3208ff7cb8fccf835999dc20baaa2ca44384432a86d7712b7b2a5c64dc6f3b14220240262f4a50ed34d9e458aa24f7054cb39ea101f83827a1228077e58caeac8730ab331e228b57d10a67633381dcb51616ce44b2aa45424153194318f50e3a120100114c2ce4f7d04cd9536744691ebe012a456a79f1683ad089086f03c3e0cdf9fa917cdf878e75acbf8b2b58be5ad72fa08060b631a837698804cd1715b88091380ba593ea18366999c6a96430fcfe1a69d7d880fdddac246bea70a552e54f1ac43e50aba98fd67ac9d4f624f48550626ee46e7e2e2819a64ac26c71d8d6931a7e775652e0d219741d83faa8d21659840cd3c4e9,
  0x3e46eb6179c375554f67b48a77b1ebe63500269bfae3447e208f0d3d407e927f2d68ff4ad22b9b3fc44b944d119fed18dfeeab6918c281758112a2d3d3ba482ea0db41cf2c2cb9834ba17c0a09de503235037fbb33b3ba64005b0a87f3a3fd2aedf44b5e756538a9059fa3633022a92a66e24cec283d31f4a02ac5c632325dd4e648ed735b9a2f84ef5c62a9bc4d2accc41e8705abf50f945aea876835b827c92f9130d2ca1e8d1e69794b11d4a6a81092ae278e0589af303fdb74a4da234df92c31e648bc376479378f2f9d8fc7749257688f4321fd23ed0dff0190292c88ea04019f546ed7c456f114e63cf1e8377ee10984b8b407d6512801b9de60138e90640b9f10c0cc6d0285349a152b9e69308d84f628dbf54ac254575c585165e606d6b46a58bb6b5015a440468de7998de686410e3006ccdd547677cc3065fc0c7658a2c7a47e7612bc4cedc1ee795c505c330c4d4270bd1a55a1f0401968a576271be259720c6193d3d9169bb60480a2fd053808aadd043b5d05eb9d34a3f14ffdd4f23d184c93fb349b1fcf954acc30035ed2a770a1c7bc43c27c5536a0692f7cab7d5c283575da942c0ce0412fbc92de1db31b5f59896809b5da61912400c13354d17f81215cc76f22532cc499be2d3b1bc261743a9125330ad77c4df12302b14532ab510086e43df996291a67f27beace91e4ecee455a2505742c18a00ec99a2876f700ba3988432a5dfac6cc004f836a494bed53464bb2e1d7c1be236a1e4e64f3eca96aaff8a76011a9f1b31f9b81b20db658fbe24d838d1037380d91dd2e753a11f49978596000b7a1a41e679b8608f48a50075b45b0f75b176cdd72ed95,
  0x119794197e7027913f727f0200b953a0e53cb1b19c6ee4693b04a6efe412eb29f48440fab96c26624d760d4a72bbb7d485d356266c48f8938c61892c48557d50a24ad5c81ac2e6d07b04f5cb8ae9e715e6a4e858e36913bcfc946b9d72e8b07320699825cb95a35aa8997f4d3d97120a0f1167ccee7a941decae1123c2223d89053c4b2e55a4b5c4e3625a280dd8c35b3812c659c1bce8b8083e4f0ea5526186ca98349ec4190a0eda435896ec5542ae7cb01a6a4af7727f7b89db6b722655e8b12e5dd814a0c38a10fcece047481a79a7a186479448dbe623e9722b66a94c01a29a6e7e1ee2a1a5e2151613698afd609b028d499d0c606c018ec8f12bbbb4ee49dff70049a82709e7071c39e4e7a096d3d48971d750de880f160c2715a99c12aed0e8cf21eb5842de5346d2786c12dd132852631cb8da96f84051cc00960f0dd88910b0dd212594be72d5b5516159341a51a0381a6f77e12f8b32ac279a89c19072207cdb19a80f844fa8d2468950c182595814987e00a64b903e4f97336364587e4fb08a6afe0d01ca820bdcfe63259a8cf3c10423a9201a26e26da02bb0c103e0a5caa2c862541b0e3b56ab65121627fcdc6cb6aa176d708c46a01e0e124f9a44fa5121e50d286c408911f5d3c480c697030f3d6ae16be404d87648c368a57ce5ae4af422b76617c194fcf2399f81540fa2c78e19257a5d92cf4713654a98e202f4cbe04138d3234c30f88a7030d44dab35d3621a06ac697052cc3d026f12401c64c631703d2e8983be4aac5ca0d9836160669a6ab945449b515004fa987d1c58b93b30bf1fa0d0aad9fe366301738c12bcb4984d9005feb1458ff71993df,
  0x34852a0b08ae5f9b20984b5ab3f3a49dd00a168dbc67700a5171d8ba52a12638a367a29b4acf3dac32039cdd3e9e1bd94356774460d5e527685b4ed47c81c1f4bf03e9ebbe405913f7e204a22b19229b0c106d827ff99a1c0ae1e11861eaa2a12129584825aac4ae672c560507aa5800cd3ea1666395ed15d61a4745d95f517ed613b44fe3633fa9e8cc56058acdf3db7952c4df6dad6b8d73b4c4f56940f8035db8a67643654b55e8e9631216a71ac51be33f58e38ebe0492de81e448148693d2813c9f4d15a6b6280812e8e1e6a2959b81b1522496cad02675b9842b56d01d2862c5ba2a37e963de37b3abb5482fd0a48cc3256c0d581867216734c6088853d5c7051787e5bdfba33615abcefab683f0a691c78774009c5c4a6b85727230929a301edbccc8e217bcb9561c19814fb672b8f308e16ec555925324a2419b5d3a35145d697087269d8287bd32f0f3ead264d3644498f8340dadcd505d7e42407501564ff85a2830a5e18aea96382c093c2ca727561690e3c2a5a1f67b27166f3c0c6836451a8216de38f2249d2c430e08210a95712d36893b89acf033ee4c2cdab74c4f8a904bf0240197ccaa4b5ab5408a4c3b8e7e7058a55a1833802052368d06240dc332b9f32c772a052fc12f11184383b579609a68edb5681158ba33d579e39d17be80ad2b2161d66d21b12455dcae9c4562274a9ed8e51a7431a7b12aeec30eeb40d690f2d3ae707183f6edaddc2c7d20d724a771f208ae48caa4a0226efa085b009c3f742d3a05160e2811984ca461d69a53da76b00d0b854282d5ae77552766e4003542c6df9d9923bb407af288d451913be380fcbc489fdfe21a6acc,
  0x549d04c3f069ef299142cb8f39c5237839c55b4c0c0ab4cce89608de281b7358ec550edafca26197951cf427cf92f0f1e258fa58d2253854db7124308c71cc6b1cccb7fc5427fc8e5f89f5e948e2d2f83d000b4159618fb4789a99c8ad3853a203565e9a3604cd18806290344fe3d7f8b2e91e45ce81edc69f12c5c3a5908296948ac48d0b44948927c93c6b98df67527cf5c284e918bc469cfa6062ae0c3155fff9188e16795e45ac9c9cabf6ccf4369c50c8d0d4841b28bc823392bfff6a9fc19b3aaa368b8c6676025052c0dcea7a8863d7e31274a162baed3984962896276582c2ca4daccac73db4b203011a4406f24a1abb3000cb39d426720560053f4942a02b14b3808eda9c23365883a158714a373fb45fcad8d01dd21aa04f57b6efd209735641ff530688b1a8995838dbb34a5bc1b5e2722dc76728bfac420de7db4d98bea71461a19d73efad71467f0f3673cc9d0acdb9af300d2038875537be57237511b08b609a434b27d9eb0674218b53d604afa8d21c5e787ab137257ef2c35053d12f018aba948637938a8a99b285a02d4e12855fa2c7d37996f31a8f80b04a614c7409e3fe11d157eee48028945a5548690d6d0cdb8f616809529d11931110af331e0b5c6ec26745d45014865db78135721f55f9c74631972c2aceb30e01ac6043710a95200787a18da45e31304de3b255738c853ae77c8041c4c07930a58b7048a81a7c5ab82f8896d43d19b3c55098d24d69734dbf60974e1b88d1f4d945c5485b3ca3a0af5f33379283ffd5bf6494a6c554521d68bd874e24a2350a12aa531649ec6912b3ce6b7bcece9c732f2a0a223046d8e73df95005a96faad9ab,
  0x456ce3da882816d0b0556d4d6108e7e3bbe435434b81b334303c13f5ba488e8588c480d85fdb6f40693cf57dd11148c38347525ca2d60382dd31b3565fc6b06a809114e0b04a27d26ad0b37a168e064c50c67bcd5c1a4fb750260f39b3f9f2abca87cdb1e33554bc8822b050350faaa1493080f7a093e22377929939a4d8c5fce9672595d38ae9497a52c2ccbe93cae200847a963b189c0384f1c9e58c7e0596298b0c06287685da1c81e807fa466f3d5a384a3201b4c24dd4552739a80c118435fc4a000cd65fe696a0bb8d5d5c043fdf5ef9c45ff267edc8ad74c87b002380c2b2122874076eb8ae5b281dfd053114aced90a838fe5f0cb42d2c9414d72fcc26fc3e2bac4037cbe5fa7e3bc45691e81f8231e5995237da997a1b0e836b78cc38f8cc760d72e7fb209317d0181ac1b715da23c00dafb5c0e4b6f2cf342c9a1f08956a6a9b2a1b0c7a79d0bf45082a6db86bbf9c221955c5c9f14e40873dfd608385586b618a722b2048fa00bac117494cb399b0db22d8957128e90b5c0a492b4e45290bd4e0dc370dfc1ad71c5f2a80906913a9154f284bf312c8db1d8ae4ed91f10a400c766e705e2b35c66c0a3b075a1f22b2ea584d824f9e1a0e2f1aa6a5206be5902f6a9b767509ec1ce0befbd57a8668bd10a00b9ae835c31b0271092d6edfd2ee93076ca9860fbb110c857d70e69ce05098013036ea98766f2662924c1e9f7227732dbb52ccc278370a219d58e14ba19a69e52364500798c07d086a449280d61de8a7a21f90ccec6e21ee4e06d98a10c8a1851b1b60156cba21dcb190f516e1959f207df718ef11c40c3ac0078d12ad841de89978b6c60167fd8203fb,
  0x29f701a9e0f64ac5762687cc1671621a7a01073f074cf62953bdd0145b11f2b438db5e155f0b712dace188979823e057942b3bc2d0802d521823310fd1303cab1579bb2ca6338b25304853922682f58bb0c2678e88ba4d0e511161ccc8cf48899060de45563bd01882ad62544a8670c1e686571bab8d00d5eb0e0f9299607663a1dac8db436db3e2b585e2fcb36829080eb60627c1ec17614b2c838f72056081bdd1aa2d2c6303583b8d6296b3c0e8244171ae826981f41f884acd2067b299eeccdca09a949edc24162a89ade80491fa1a5b98f107ccfdf584e6310608275f8393ed07a00d1c441c26042557b2393e2a22b65299651a1192e4696b60e5cc87153106953fca0d1dc48410393dc5db3d8019c8fd02fc0140175665956a7618ec0ac70146d9c9fc63f178448d57a7e94bf96d1d72bf31824c240ef717aa792547c282a2fdb0b5ecdf69ae28946b17e8e460e0572e0c7bb96198c142d14a569fefa2a9003c64c027582b0b086f076fc238e0ad18c7c22e0b1641a5a2a3650f552b5e5a8d92af4921d484a02e4898816e6141faf52951c4973554c3b0592b3ee373ca05a30c43059919da99986ea5fc12978f682a211e182875119848311faf17e1cbccc80090d694c68f1e68424328eaec2c92f3f3850920a98f8d8ace473967daee807336f0e623e8e45f1f38f18f0611bc6388ad9e46307c460ce2677f6461737f701a5a926854ebee0eb639deda141158df554b851bac6048ccee0aac61715524b209225c197bae1d3a89334294ae164c114de8f263a4ec3a80bc6826eaefedcaabc9ae40926ceb3f818f00bd854f9acf25f0db6848317a59bf42b7658c742b42,
  0xa3334524ac7e91006cd74ece148aa68c424c462dc7715c05529b2bae976768ac97a93f8af2ec27beac73b1746591701415ad4ab1a3d93300b983e6117a22039b04945546b062381c96085d194fceabd13dd44c1705561fc729305d0fc975564cd1c96e3e2e2823d7a22a8ec5abd06069298239ab8e21615b99bfa88140a0cf7c2a042b24f84d7aa623ccee3411efea18f2203bd7591896a220808afe8103cf45c3c1ec4acc2beb33d3d0a1657eafc86685d110935a1f66e6579bdeca9e8710ce69adbcddb040a124aacafadc846a531f32a0056c3679fcf9420f2017066998d48baaa24e051635718c0eeaac0c10affe77928ac65bf2ea3500a00f4cdeb011d748595b3bac8f25226e064d304387164b1810f11365d6a9851969ca3db670da24d8889d0c2b8e0160c608374de173067c0637756dc10706d277e8eb60ba892a5a5013357f88ada18c470d87dcb4ae704f024b151a7c7531c6b419ce7b8191324ae82d5d7c026f9b0bc3a4caa7126922c80baf921ae8e7d98605dbd9db46adeb1d156c76b32314cfbeecf389d3fcf227a3d0421ed21523911da444a6f4aedaf4047183abc8a15b6e54aeb926bb36dcacfc4d586cf68f51a7d555d91e21bed0926114c138dfbd211ba0a8f7cc6e509c4ea212c328be6d86c3c4f2ac596fe8745e11de25a95a30842eea9f06d5bb2ca0a9f8d4144588f023ff590c1c23902252c4d5de5029527441f31d2c26f55002f67a60f75972f011ce35ce326f2f1679d347ced7eae3d829b83e6003ac43f081f50a78f13064a1f7d149d242785a58b0b12c541c097122978aab700f9031a8c1514ac2670937568711a34c931cd42369c305e5,
  0x92536eccc01ba6467623121f5ae8c0350ad3133b49517946cd549bab11ebe8deea8d8c801eaf7187a9a8c2462582a5ba6a3501e68e2a5b020770ab751c715f0d1f248456486cac862ceae6943a7981ec2a608dcd8c98aea8deee1067ac52ba808155be6a5e04310dc56e440de8a045c2fae884332dfda635198a2632a0d11f09827d021acc63f7e241edd773b2592aa120403864569becc9accf6dca7ac55dc39dfa9fc86793205c9a181b5a1dd2507ec7823304667cb4ef10eb05d06fbb2301e378aa6f50bdc918d43b60b717c738e5be869ee26ee20fbf84b280806a189089bc70d7fa3de4e4c7829493502dd81f20917442159a276f40caa237fe360a018559045c30e6453534a8245a6f04ba7096dd997331bb893788e82e5037d79f6833b6ecd57f2747e5ee8b653b00db236ba86864d617d481f69b0ae6d032477d15d89a444c725c45f082157732566035a62430243ed8644602e9b5cdcd413c994e1778382c9fea76e28f7b263a0fe65d2586a73c1a2214906dcdd02c6a53916394e05a6df7a0568405da298cc3e833cb680fab6848387f1025f043a210cddd8cd6138e677031f01756ad98b1db370a3239855f7a7203d329b2e6211ea26da1f8fa585028d305281a889a40e0726e2e5f903def40d20005e7071a79aef262223001f282402100e7947ec9e804149bfdd8994f8248e5d25249f6486a90c9932bbe21c3249650d0476e04073173476d5b58f666293c264d7fe9c5f115b7a027dc26bf0202ddd757fc5ed9271d4e65f267795320878e1e28678795444b7a96396a54b980eea26a343c443440a79595640d22de88bd0c12d224023488a041e45266e88309,
  0x2d022ee1cacd430d749675a639701007a2286888b6a4720ec9edc230e6d2b07bce9a3be1b2650f75c8af55df0e12fbf857907aaf8a6301183a2bb7c2c8f99dd3cff4567acede18463d18bde0aef46f1fea12fb98efc086151c130e13bc055172f2a439708d9c2e57e79eee49924b494bb8c858e16ddead28d5a4d343b164dbd7a867c052432363ad7c0d727d31b5475799637e2625f451ca68dc92d8cd29371c5030e3ed4f070f5c6142242b374013d919dcb8d0e80cda932060e32503641e4fcec1244f0932324a232af33bc0ea4b854c28f4b58445ebeea727c68a1c565306b3db8a8357df25e876719759b1c97a09500f032d80965e6872a793f819f8ab06b4c630e8b197d46a37e884cea0173c607fd11d11cfd126fd0960658c577e8432df240b0f4fae17ce26286a83e0a41eaf5a9caf5a389749bcd0757a267cc98ef5d3fb58720bb34f5813030894115c72a1922b145166768d7decff52a3b2d5b38506a50390c7ec3090e66458955df264aeb4f1a16368af9c9bca1c13c16d04104f6c40e35293e00402ef8dd961f256e84164f1305866372318f8fad2e328cdb1b406b65c9122a5bec3da34cf195f847b524aceb45cc515bd2cdefdc7c40549596ce2afd48d37cc792606ccc14c2e4ffa046695455c87a2405c49b18577292bb3f21ac3a58475d8d61c538beba18016125ac30e6d917db3be387da23a7fcd3899fa9e71f2f3483e41c1b497384b1a66e08fe6019709a10f537d840184a0979349403223a8e4dc6316431c2854fc375a4ff2143dc8cd775fa0cc62098cb6c274e47816c300b823e364dcd252790e6db2856cb9a91e3e54ee5601014d6b923cc3c6d0,
  0xac8f6c19a9b77ec596a1c8a5160ea913601632a2dbe57a25418bbca6b118581eaa51bc59941497dac12c4eca9f0b8a112b529fac1ce7fb23ce49a00cff1caf7e42d7a02e8a99b59d45126e9c7ec728de79e518083fc9253065ed69f9e40b4f69122c7b6dc71fbcce30f8145863c6d592b465437185bec296fba5e2c2cf035e2ad5faa52cfe2807cf87d01e89252239028c0c82082704356009312e713494a71380698026e580419a4c7dc600e9275edeccfa29f7c7f942b0ff2bc7647e8f826661e7b1e643b083e59754c45104619048626c364273be0d5657c4c1b95ca343925403274272400b3b0ebc5dd950a01794efb9122591564952d9427dd57bcdaee916ea700d0bcfc2b197d46df8c474267964b679487764cd4056157c4471874530ddd98c68ae02cabab6f5474fca0af946048e91bf520f4ea7e3d3ccea24d95cb980e5bb3a3af04ba50c3f96e161348c986316772ab6119b53e36984ae6e5285aac649084f9c741328815a71497b2e595007c7c2cc7a3c8381961b642d3d51cd0ba4ea0b999a573004c248e4caa99cc97f53a3409c21ec1b6575e60734934bbdfafa6b6fabcfcc05ce35105f0b1bc8962a0264f05d3f980ca4fbc17a66062e677c035488daaad2cfda5b96e835b5c177b2e34af24c3ed8562ed3f2a70433817b552290af84401ee0955e0b4009a5e11924e43946408cd2f9fa63a11e46aaf4332e1412a845e8869ca2001078e3e7141f4c9fbbe2be8c13358a3eb7a9a78223ac98186c205dfbe059a68cebcd6407c8b1e8c9c764afd158f294fca0a847f02d020a5f464b05e774697804108aff82383f688d365b76123b84507f38049a3579c6b8,
  0x64ae51600a70390b7d403f703b7a4bb5b49eca19566ce0f51532b4ce697ab6f539220faa27a0344a74990152e21a580a391a2bb58e3f8424441bc108ede46144b88ad1076e4bb4e730ead56c6e8cd37faeaa9f81c3cac9634b355aa9435cf8acb251576dd4293d49695c569e5969743b143332d02c858a5739869aa1da173655c79b5b2092869506af300eeb4c725aa1b921bad512514f465803a85d481cd82aa639390a04f71a771d32631affccf981d41e8f0cc11c1669a2883e0b1fa83a28b5f7553d50bfee61835279b90d09dc68c9a3b02fd0d64aae217d28d6ed3662c8c54bcead72b2afe0c406efa64f35b6f8dd5dc39ef9a53977ecaf08a0b00623ec1a492714f45f176cf7604302621fdd409b3063740c7a76fee91bc2e9a76411eb5395d49f2f5ce82fba48f64ab5a4d01161684fb6ea3162ce6f456172c06208bf5bdbd65a14477d204dcc0a20c9ab10d91d59735b3366934032898a91cec11522cd863d78466c92750649d312c4a024e6cfc02937a49d22d8486a62607acb26160524d9044b2b34349d5eaca9c97f1e1f1610a462a97d0759e64cc03b8ba14b0c6487787180de6654fa0f0c55dfb4994d5feb2956724236a7119e446ba5f7da9824a95a924aa3c8341e3167f72d4692991d19133641a86c976367850d40e03aa23559d11f27e533100497bec38e81628fd4c82e857a3fc257bc04b3f8889da87e013082a7afc803910b509258772943d8ba01668794d2f3021631ff96849952e111b8cc868167ea81e76c5a656a3e092f42c474a00b2a8df3bdc94000a582b0f45cbb4d490bbc446982bb72a2c4b18ac3245da9218dc23a11ed142d5ec8717f28,
  0x5ec72d26899f36932332185aff4ac5093a3e3e61122b2bc5ee41386c649ab3184f133d558ef547d8eed401c3c69aa8e863329103eb357b848454200653c5621ca376c1345ef7e9e8ab2bef43958a0eb3882a6f51628424d4052d4a25da31de374493962136af029f63fd420ca42903e3a8af48fe83ed0dca78516fd8026282b38ba68c8a3ea901700de97854a6edb8fece08814f901906f8959cd134f5edf5b59a6257887c9fce185a8b9fa9612908a422b430e9c75ad6e737565f0d7f5eac4575bee138becf4c32aa50cf9b5fb263e8bc8394e25d546e864ffd450c0a857ed76d121cea604fd02cd67c4613e2934e26aa0691a6cbc77c98a12f10b94c474fc4a4471d0ed82aa9bc2f7a7ccc2a582622f4a06e58890ed58bd93a4c501573194eeaaea9f5b4d5402d3c1690e04bea4b3d2e81a1fc8814b89267e39f6b3b22d4709481f968ae6f4f71dfd3851d803a2c61ace9e783d37c5d9c08cc00f5849d5b82caa70574a4e45523ab2edf712eea85df2970f04f554ed354718d4bb05e37d0251a11c0333f48667a0c36acb2c402dd202eab0e3c48cda221b2e6155add27dc81c50755f648c316aea4d0982620f269ca8f558b57686616b4f44477b79362ba2ee735352294e9694e957fcb5dca7bfabe07ba02ae26fc6b986d02ea52bdcbbb8907eebb9d89bd3aede08136854f89b35882a86c0e8b439a998ea0c96babab79278015614f57f93879453b284d3ea77353ad48a2038ed0675eaa76521bcbe80368e2fb2ba2b85a52a1e40e4b5220e7356b2968831c9d8fd4e530bea85e28ab2c23ef093a50fb1c1ae0c836d57b8444628c38cc9f852867512bc937d221a75afa84,
  0x3ce9c2308221c448be36f9b43307982eabe0490afd8a9a243abf47b0a053c4a07a893b522a876526b0b6f9d653967bb26d630abfd64998f1ba65c86c1d4e2d66c2f1a64b82ffe099fd5983a238e735a18ecabd04b7ca6ebcb153ab2aac0627b1320e682ca29d17486931de85e21d1c80794a4b04d5cf36b9450e23b737fcb2dee984b5522f44cbb3c859d5cb590fd998c083e01c9b72cb4a8a3824a1342fc1a157a42d0eb97f0208e33de450a7305065eefc414a67190ab2178c96b8804300bea270b199c21f7a474d1f2d4e8cc308c73e870923001e00209cbf5a7fcc07e5ce8c20d1d72a6a4e843a0cb5ac139030dc41e6c569aa767b125a69176e5382c41e32d7f224518dcad158a290d5d0ac700ac4d3a7d5ca8255ada5155ba4dd8459665c0605ad012f640192858c43090385516472a04db0e0b1cabeb3512263ba4793aa0abb822b10aa0c4c4403d329995a73b49531e3d33c589c6d107035b9a17215e7a2feb69a7452c2169779750b9616b6b7d1948ce24a0f171fdd94781151a85be64f4c56dca0f0af1d540397f2060a579ae4b51e1aa0acb913f7982eae6bcfab4165658e9140be2b20592d2048be7ee390f9cb7b9f83c59539d0fe3b39a20308c4733a648b094f5e08a80860e04db280d5d76262641fc301544b1a18bbd21fb22bab0f8f60ce2b3c10688f8997757598e4f479e15103de3178508082d6d862e81c6b7ad03b12c04307a0686a7eae79df44bcf5093c7bef2de4c9ebc171672910c23ec394d8cc820afb60aaa610c857ea3812a13ebdcd3ac053043e9250d96001563f2181bc2b17001f3f0353ca6232c4b01cd776a50dc621f90f4257a6a8a41b,
  0x3b24ed0adbb863dc065f92502750b98232f0622af61352503691d165529c3530c443dd2cb00b323f27a8905461dc2f1714e4e3dd868b1c2671a32d4ca5e4a79c182a0edc43ca0612b6c45219baa235299f114bde5a04786caa3c10b315ad98332489b41212c937a9421c2e7508cd0bd26ee8797ed2848d6c00c34f4d5d89e1fd8c1e3ec0334350fd6795dfac9522706c2e18ca5dc6040933f1c2e64396c52825c2077ab415d541ca256fc338d562a21b073145d33d3861ac349220505c3a53aa540f08d89bf41ca1c04ea07c39bb89311985128f009e9aab1557652bd40c4c52f0b665f9e52a3c4b8ac4da82da68f69314f61022b98c59043e13c38384bc27fba677e44a35a41a9f1318fdb6d86123da741cac2f8167cdf63034309235df70aff254743ba25b655a86abd6bb7044d046bb36a434c2dd13de6f0b5fc1ccd60407bc7d98616a81eeda0538868d130f953e4a7c14340156c42f646f495a649ad35c7e4d3bb6947017c90597f9504088b90295979f7a6b3ebcae32500ae288fe70bf9faa00bd8812f8f2b41c356e480092b6093bde90c3807cf5a77e93215c9770397254c1e891b441174d6a5b39ec005e8e5a0332b9281b21527243cd8480c00f67022ce2763e2f4172023a8b2b878be82d8c3d9292348439c8a7e70678f6db6f031fcc79091977878bc2139ad30be2b8194a47570241a29d76d30ddaf5acdf546dd5905a4a5f997e4811cd35636b140c09470f1163f8cc64a65cdd4255d7508561b33cf2883cacc39fbae34749bb4b13986f19e5a93c8e1bae987af67d2afa64c072bfec365670d115f16d94f0d219fad02a1da9030bee5d7cf27adc5aba10c54,
  0x2d5314a7b291a4071062e962565494777b96b520ef22e6ece60a3f14e0a14256815139b0fb5a8611953cf6357ad399a3b0d0f4ec4af482b4d62ddcf2ee755792558df11c055fbd167eea37cba9f55053145514804c49ef27163dab196a67817be612b01e6e591fb5317b98b5a26b6c64be18b1ea8ef920c05f131158dc0e2ebb4a9c53100f766c95ccf816342421f688973323964e43dbbd3426a67f52775bb22ae9a16e968c4a9efa44a261fad31232b258318c61bb6ca4b78f75e8d6772a04af6cfc1b94c43b384aec4d6eded68a60dea019d19762a57eb80c9699968078e0f69d208e18c6e01f288e0f466a57bf084d9693750d54d14a6eeee2c8c2c609781385b812ecebc69005058c7cb523ad5a1c3d7d834b82aeab9a9d1d8dcb3f9515eea0112c258586ff0f0ec5dd9289d3e462f92ccb9ea2370ab1e1aaa317e5036924b2f30ed1e2db8cb4251be475e93eea7b2ae17ba6f56d9847375e8ea7b69f5991ce6187df00491b6e28b3e009c90eaccb20c201830d24216d89e0b472f54439f23a178ed8e0a97eea0ec30d71a9996dbfc80b6a04e90ac004cdd006995aae08672d17ad03f84ca7380af8a0b09b3f49df028b87f32b82154965851cc6602702c54e43d1e032d2ac559d0235599359a76f694c6765b683465b2df33b877302ac5e1c9a84c237dd421a6aef943bc66a9a304a79b05a2e08c76dfcc07f21e1741cbe742bd39e295066805958bf1ac9312bce284aafa73b40b4a1dc3dd3af2172befb8bca56c8be4181b569f99c68a1d62ab6263ecad3005a13ce3fb144d32295fd6638b4d08b40bdca8116d5413a9780297ad87b38d3f019fceedef21f6e3cf85b,
  0x713e956b99af50a3b7625fcce09a6c8e10a5ea30d58110a91274052908a4cecced859e458b4534806cf0495b3c9fc33774c0b7da9b053550694e84c5d63508508cddb6fb6949bcc692f1c1fb0a43a3fd6063c2d246d3db6eaaca8c14a86f9f8af4844c7181dfd623a4d5ae1e0bab055a185e0afa54d7b1f2c855761542be005e67b87b1217a7670387d8e1d25996d485ec410426f0a3c37e35790698c06bc2ca2290202751555f2cc0be3d2caac4be8d627f0aaf2a4876da1b048f7c3e1273b1753590d185575531efa13d1d1da4b8e44a68a4a303c195e5ae35fb183e47734f78058add37bd10befea87ccbc555fe536207ca65156924706b92ecde69372161d7e4061f30a11d64c2464c98d548d0223859599130f424156aeb824f044fdee44c782eaf8e0c958a73394a8b28c3020d7b1e93e658ba108e92660d7d3e72d733920f06b1115085a814f3c5fb09ab84c36f81559ad61aa72b62dccac6a6343c97de0ef8ebcc254957d0702c24abd5e8134de1f2308a65769dd76aaa4900146acfb64c878f2e77972f045588e99ce4053456f56db5ae019ce5daef72716a4db2bc078d49aa268c59ab9cd301c35fdf39839e5219da0461642c1eb68e6a23f7b4c3e8d7519d02e25b2bac38641fb2a37c2baf80b58155019134b231e730179336d2b7313dae22f93f05c9de11cc7e4d48cc6c972c9329ab27a4796296ad1142648f7951bbd16c0ec3653263c92c2a99e815bd480d947213a0a3429f93b99578d226bf34a253948b4f77574ef27c8f03a1a0b222d6147420318378d52eae13212a503a053c56dde929ebcf973841ae19224788583cea2eb420770f5cfa65b3b3ea8d,
  0x2acc0509e2c9d71eae465a151113dcf9103e3ea74f8fe21cf077c5c2f077512a1fc75a0a84766c6d8ce74dca4ecf874561af3fd9aba8313e563ff14ec85d882002dfba790cc6aa687f7a8a887e33878975436e19e2e1ffd1531d9d53f3b31e3804eee106ac4210ee83aa62400698ca51e1580344842de17f1314c3e7234f003e830821f960a1b5b453411f5db34f593f8b3b745d6088f35d2a680dcb0038a3c361db0cae60479aa4986650586141acb5a0a1b78950e3ce593069226385b88b8c4311c1a2651fc5a84e2058b6ea44ebedf04582a84290d2da347fda56384daeeae044ca293bb5e5e9dcf99ea87ae755240db0d663887365819fe655120d40beeeb54074d10d9027f82e0c4fac8669dcfc6f0066b097ce5dc38a029a751da80e30a9c84e904ba8113c1ca2d7ead04b6ea73f8f2a8651be97d1ccb168683de49c91b4db4d4e702c48262c99116ab069302d6985b2e9dfa50573093da1a510464a85fd5d2e0d933e4327377fa7e7197581d216819636e2993d1c2159f10e13fea1d926843d55c966a760ef23536f122d37aab4d52db671b5c2a13310a4d047ab5f9ccf6cb0ca2578243fc1170d1472cadb644df5ca81344ccfeb6488a755c0854abaae6a39437f6427572e61e05fc293f92f3d312b0c59eb4336d804a998cab447a4b43c0e8a31cdaae19b62f9e9181d416162d5c4b46d0e2fa16f0147e6da3c33bd20a5cdebe1a804d91fe0c25e7e29cc02aeda46a97c55f30eca93548e7ea40cab24a1a9d8e8e9a77563111435a6b0d7b4550508be61957cf02ba55e9635291656e49e15581254f9c043fdc903653d32f08344f68ed6b75acb1a0b5c93ef12c38f,
  0xa2b317face5128de2530f152384a592b859e12da3805d0abed187f7b5be424baa4e973b5cd87e36b394d4d032a79623d04964ec5d3bb408eaabcb841d72ad2ab2fbba6f9342a1c805ebd4594e90f04a4c03b83b1634a716a55ee3cd918acf176ecc3c2ecc5c19ec7815611d28d272105c9f458541a0a9f795220754e3dd5a5f504ae3610f2f2246129453a4c6c5f1f3e109c59bda345bf8861bb102ec131b1206d712a457cca26b04c1a0579fcddf51eb1bd82f7a0ca08cd2e182034edb399093d440b5ec8f2b13ad74555dc29f435e0c5543ad028493ee215705626d30a047c2bae7a04209237c027b54aea902f29f054625b7d47790a4bf62c8329d631eaad9490ed6efc63fb0fd1210e8d23bb4e2aaa00e3464589cd65406728f0fab28ca0eb690cd3730100c042d2a41c9a98859a6ef957c01bb1d565dd48b16d13fddb881c0d5a9d2147e08c0f640e317bc863ed18b92dc0486453cf45254ec21aa491ad8f4fa5e44bba2ab93a5b1c3e79ac8714183521d8922650308524c4b08b863b7da947a8115d251ba1a084f179b99d079cfe341913dc50633a45f22432c8d85fa8c9c15d211ec716b9c1211caa4d64b1fd0ca119e4a1877b31f0236bd9c1f271d1669caecc0dd230f10ce4720da14e7513c52b6945b865e0221ddfe5347effe068d58d2fcb270f13e8f10ed50cc4d89bc2cedc597d3549097eb8c4555676edbe077205b6824cc8a5b4ea9c62a4b38fc8736cb8cb5b128b59954eaf4028a77d7c224094b54b3ef0a8db73516451de6bd7707ca682a9a00fc149a0f6cf3b4cd24bdd5adef08861efae520014c825c3b16cba094fc90165611923914254921b8a7c5,
  0x58d9c03b0aab7336eb54dcbe6b71e0d04532d60470e94545a78328168260e74cada5d129835156b3e88c58fb9bb4c63370fc44ff4f2698922937748adc2dedf695499af85296e7caf7e07e146ba6607d4a16dca850295b2e9572a7930d0c2ba3a2203744ad1196d095b82803b65f5f095a4faaa4e261c49f0016ce78a256dd3f837eb3a606545f85add8e4109a21d9eda618a15da87b48073563269e7a850c838a88d3a534cad343cbd29364fd2cae3216092489c4f48639e804b7c2ad5aa3a6a05f8e0a1f3c28a3d95a26d1e6d6e435b95afb32143a3dd7c07f682a6c253313fb3a3a3c4fbaf3b534d6d152a1b3239add2c895c516a26151ecfe3e5f9ce8a057063b60c30811afacbd99eb66ab20a54ce11fdd792135927926cf353aaab04150cb26b29b225b0b9100aed95aad4ab0483a70a896e4db72a97f398ca93d04ee6c5847360f586f9f98964b236c41ace7b01885e9aa47e42dae3d6fd12b11561d4910b605c8e290971ae5b289379a6610c0f21a2d790aec50ec4a1e4a29655283525b21d39c9573d2312e85748906b426c46a9eb89d0d94bc287a42c135bcffc32479d763886ab5e9e114ed7907159322c1bf55016f010f4764ececbde1854e6cc00d610a34680886c213165540cc3b33d1fca9a84848ca00968f80869a72f31216a9ad8fde8d07f448e98e438e792046dd221d6447d4fe53819bca755e7800a57750d9592c3fd56ea571cc3a4a499b106313a0a0337f2958199e261d37f012fe2bc3ed0bdf9635318fdeeba807ee73d648
]

private def gdgGo (d : ℕ) (cs : List ℕ) (off : ℕ) : ℕ × ℕ × List ℕ :=
  match d with
  | 0 => match cs with
    | [] => (0, 0, [])
    | c :: rest =>
      match chunkGDG 8 c off with
      | (gP, dgP) => (gP, dgP, rest)
  | d + 1 =>
    let sh := (1 <<< d) * 256 * B
    match gdgGo d cs off with
    | (g0, dg0, r1) =>
      match r1 with
      | [] => (g0, dg0, [])
      | _ =>
        match gdgGo d r1 (off + (1 <<< d) * 256) with
        | (g1, dg1, r2) => (g0 ||| (g1 <<< sh), dg0 ||| (dg1 <<< sh), r2)

private lemma gdgGo_spec (d : ℕ) (cs : List ℕ) (off : ℕ) (hcs : cs ≠ []) :
    match gdgGo d cs off with
    | (G, DG, rest) =>
      let taken := cs.length - rest.length
      rest.length ≤ cs.length ∧ 1 ≤ taken ∧ taken ≤ 2 ^ d ∧
      (rest ≠ [] → taken = 2 ^ d) ∧
      G < 2 ^ (taken * 256 * B) ∧ DG < 2 ^ (taken * 256 * B) ∧
      ∀ j < taken * 256, limbW B j DG = ((off + j) * limbW B j G) % P := by
  induction d generalizing cs off with
  | zero =>
    cases cs with
    | nil => exact (hcs rfl).elim
    | cons c rest =>
      rw [gdgGo]
      rcases hc : chunkGDG 8 c off with ⟨gP, dgP⟩
      have h256 : (2 ^ 8 : ℕ) = 256 := by norm_num
      simp only
      have sC := chunkGDG_spec 8 c off
      rw [hc, h256] at sC
      have hlen : (c :: rest).length - rest.length = 1 := by simp
      rw [hlen]
      exact ⟨Nat.le_succ _, le_rfl, by norm_num, fun _ => rfl, by simpa using sC.1,
        by simpa using sC.2.1, by simpa using sC.2.2⟩
  | succ d ih =>
    have hstep_eq : gdgGo (d + 1) cs off =
        match gdgGo d cs off with
        | (g0, dg0, r1) =>
          match r1 with
          | [] => (g0, dg0, [])
          | _ =>
            match gdgGo d r1 (off + 2 ^ d * 256) with
            | (g1, dg1, r2) =>
              (g0 ||| (g1 <<< (2 ^ d * 256 * B)), dg0 ||| (dg1 <<< (2 ^ d * 256 * B)), r2) := by
      rw [gdgGo]; simp only [Nat.shiftLeft_eq, one_mul]
    rw [hstep_eq]
    rcases h0 : gdgGo d cs off with ⟨g0, dg0, r1⟩
    have s0 := ih cs off hcs; rw [h0] at s0
    cases r1 with
    | nil =>
      simp only
      have hpow : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rcases s0 with ⟨hle, h1, h2, _, hg, hdg, hs⟩
      exact ⟨hle, h1, le_trans h2 hpow, fun hne => (hne rfl).elim, hg, hdg, hs⟩
    | cons c' r1' =>
      rcases h1 : gdgGo d (c' :: r1') (off + 2 ^ d * 256) with ⟨g1, dg1, r2⟩
      simp only [h1]
      have s1 := ih (c' :: r1') (off + 2 ^ d * 256) (List.cons_ne_nil _ _); rw [h1] at s1
      rcases s0 with ⟨hle0, _, _, ht0_eq, hg0_bd, hdg0_bd, hs0⟩
      rcases s1 with ⟨hle1, ht1_pos, ht1_le, ht1_eq, hg1_bd, hdg1_bd, hs1⟩
      have ht0 : cs.length - (c' :: r1').length = 2 ^ d := ht0_eq (List.cons_ne_nil _ _)
      set t1 := (c' :: r1').length - r2.length
      have hlen_t1 : t1 = (c' :: r1').length - r2.length := rfl
      have htaken : cs.length - r2.length = 2 ^ d + t1 := by omega
      have hg0_bd' : g0 < 2 ^ (2 ^ d * 256 * B) := by rwa [ht0] at hg0_bd
      have hdg0_bd' : dg0 < 2 ^ (2 ^ d * 256 * B) := by rwa [ht0] at hdg0_bd
      have hg_bd : g0 ||| (g1 <<< (2 ^ d * 256 * B)) < 2 ^ ((2 ^ d + t1) * 256 * B) := by
        simpa [mul_assoc] using or_shift_lt_pow (256 * B) (2 ^ d) t1 g0 g1
          (by simpa [mul_assoc] using hg0_bd') (by simpa [mul_assoc] using hg1_bd)
      have hdg_bd : dg0 ||| (dg1 <<< (2 ^ d * 256 * B)) < 2 ^ ((2 ^ d + t1) * 256 * B) := by
        simpa [mul_assoc] using or_shift_lt_pow (256 * B) (2 ^ d) t1 dg0 dg1
          (by simpa [mul_assoc] using hdg0_bd') (by simpa [mul_assoc] using hdg1_bd)
      have hsum_le : 2 ^ d + t1 ≤ 2 ^ (d + 1) := by
        rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring]; exact Nat.add_le_add_left ht1_le _
      refine ⟨by omega, by omega, by rwa [htaken],
        fun hne => by rw [htaken, ht1_eq hne]; ring,
        by rwa [htaken], by rwa [htaken], fun j hj => ?_⟩
      rw [htaken] at hj
      have hlg : limbW B j (g0 ||| (g1 <<< (2 ^ d * 256 * B))) =
          if j < 2 ^ d * 256 then limbW B j g0 else limbW B (j - 2 ^ d * 256) g1 := by
        rw [show 2 ^ d * 256 * B = (2 ^ d * 256) * B by ring]
        exact limbW_or_shift B (2 ^ d * 256) g0 g1 j (by rwa [show (2 ^ d * 256) * B = 2 ^ d * 256 * B by ring])
      have hldg : limbW B j (dg0 ||| (dg1 <<< (2 ^ d * 256 * B))) =
          if j < 2 ^ d * 256 then limbW B j dg0 else limbW B (j - 2 ^ d * 256) dg1 := by
        rw [show 2 ^ d * 256 * B = (2 ^ d * 256) * B by ring]
        exact limbW_or_shift B (2 ^ d * 256) dg0 dg1 j (by rwa [show (2 ^ d * 256) * B = 2 ^ d * 256 * B by ring])
      rw [hlg, hldg]
      split_ifs with hlt
      · exact hs0 j (by rwa [ht0])
      · have := hs1 (j - 2 ^ d * 256) (by omega)
        rwa [show off + 2 ^ d * 256 + (j - 2 ^ d * 256) = off + j by omega] at this

private def checkAllFor (bs cs : List ℕ) : Bool :=
  match eGo2 8 bs 0 with
  | (eOk, e0, _, E, eRest) =>
  match gdgGo 8 cs 0 with
  | (G, DG, gRest) =>
    eOk && (e0 == 1) && eRest.isEmpty && gRest.isEmpty &&
    (G &&& maskB == 1) &&
    (((G >>> (M * B)) &&& maskB) == 0) &&
    allLimbsLt G N 19 P &&
    (((DG >>> B) &&& ((1 <<< (M * B)) - 1)) == polyMulMod E G M)

private theorem bell_dvd_of_checkAll (bs cs : List ℕ)
    (hElen : bs.length = 245) (hGlen : cs.length = 245)
    (hcert : checkAllFor bs cs = true) :
    P ∣ OMA.S_oeis_a245595.bell (2 * 31350) := by
  have : Fact P.Prime := ⟨prime_P⟩
  unfold checkAllFor at hcert
  have sE := eGo2_spec 8 bs 0 (by intro h; rw [h] at hElen; cases hElen)
  have sG := gdgGo_spec 8 cs 0 (by intro h; rw [h] at hGlen; cases hGlen)
  generalize eGo2 8 bs 0 = resE at hcert sE
  generalize gdgGo 8 cs 0 = resG at hcert sG
  rcases resE with ⟨eOk, e0, rv, E, eRest⟩
  rcases resG with ⟨G, DG, gRest⟩
  dsimp only at hcert sE sG
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨heOk, he0⟩, heRest⟩, hgRest⟩, hG0⟩, hGM⟩, hGlt⟩, hDE⟩
  rcases sE heOk with ⟨_, _, _, _, hEbd, hEp, hEstep, hE0, _, _⟩
  rw [heRest] at hEbd hEp hEstep
  simp only [List.length_nil, Nat.sub_zero, hElen] at hEbd hEp hEstep
  rcases sG with ⟨_, _, _, _, hGbd, _, hGder⟩
  rw [hgRest] at hGbd hGder
  simp only [List.length_nil, Nat.sub_zero, hGlen] at hGbd hGder
  have ⟨_, hGp⟩ := allLimbsLt_sound G N 19 P (by norm_num [B]) (by norm_num [P]) (by norm_num [P]) hGlt
  have hEM : E &&& ((1 <<< (M * B)) - 1) < 2 ^ (M * B) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
  have hGM_lt : G &&& ((1 <<< (M * B)) - 1) < 2 ^ (M * B) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
  let eFn (n : ℕ) : ZMod P := (limbW B n E : ZMod P)
  let gFn (n : ℕ) : ZMod P := (limbW B n G : ZMod P)
  have he0_z : eFn 0 = 1 := by
    change (limbW B 0 E : ZMod P) = 1; rw [hE0 rfl, he0]; simp
  have hg0_z : gFn 0 = 1 := by
    change (limbW B 0 G : ZMod P) = 1
    have : limbW B 0 G = 1 := by simp only [limbW, zero_mul, Nat.shiftRight_zero]; exact hG0
    rw [this]; simp
  have he_rec : ∀ n < M, ((n + 1 : ℕ) : ZMod P) * eFn (n + 1) = eFn n := fun n hn => by
    have hst := hEstep n (by norm_num [M] at hn ⊢; omega) (by omega)
    have hcast : (((n + 1) * limbW B (n + 1) E % P : ℕ) : ZMod P) = (limbW B n E : ZMod P) :=
      congrArg Nat.cast (by simpa using hst)
    rwa [ZMod.natCast_mod, Nat.cast_mul] at hcast
  have hg_rec : ∀ n < M, ((n + 1 : ℕ) : ZMod P) * gFn (n + 1) =
      ∑ k ∈ range (n + 1), eFn (n - k) * gFn k := fun n hn => by
    have hlimb_lhs : limbW B n ((DG >>> B) &&& ((1 <<< (M * B)) - 1)) =
        ((n + 1) * limbW B (n + 1) G) % P := by
      rw [limbW_and_mask, if_pos hn, limbW_eq, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← pow_add, show B + n * B = (n + 1) * B by ring, ← limbW_eq]
      have := hGder (n + 1) (by norm_num [M] at hn ⊢; omega)
      simpa using this
    have hmul_eq : limbW B n (polyMulMod E G M) =
        (∑ k ∈ range (n + 1), limbW B (n - k) E * limbW B k G) % P := by
      have htruncE : ∀ i < M, limbW B i (E &&& ((1 <<< (M * B)) - 1)) = limbW B i E :=
        fun i hi => by rw [limbW_and_mask, if_pos hi]
      have htruncG : ∀ j < M, limbW B j (G &&& ((1 <<< (M * B)) - 1)) = limbW B j G :=
        fun j hj => by rw [limbW_and_mask, if_pos hj]
      have hmul_same : polyMulMod E G M =
          polyMulMod (E &&& ((1 <<< (M * B)) - 1)) (G &&& ((1 <<< (M * B)) - 1)) M := by
        unfold polyMulMod; congr 2
        rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
            Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
            Nat.and_two_pow_sub_one_eq_mod]
        exact (Nat.mul_mod E G (2 ^ (M * B))).trans (by rw [Nat.mul_mod])
      rw [hmul_same, limbW_polyMulMod _ _ M n (by norm_num [M, N]) hn hEM hGM_lt
            (fun i hi => by rw [htruncE i hi]; exact hEp i (by norm_num [M] at hi ⊢; omega))
            (fun j hj => by rw [htruncG j hj]; exact hGp j (by norm_num [M, N] at hj ⊢; omega))]
      congr 1; exact sum_congr rfl fun k hk => by
        have := mem_range.mp hk
        rw [htruncE (n - k) (by omega), htruncG k (by omega)]
    have heq_n : ((n + 1) * limbW B (n + 1) G) % P =
        (∑ k ∈ range (n + 1), limbW B (n - k) E * limbW B k G) % P := by
      rw [← hlimb_lhs, hDE, hmul_eq]
    have hcast : ((((n + 1) * limbW B (n + 1) G) % P : ℕ) : ZMod P) =
        (((∑ k ∈ range (n + 1), limbW B (n - k) E * limbW B k G) % P : ℕ) : ZMod P) :=
      congrArg Nat.cast heq_n
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sum] at hcast
    exact hcast
  have hegf := egf_unique (by norm_num [M, P] : M < P) eFn gFn he0_z he_rec hg0_z hg_rec M le_rfl
  have hgM_z : gFn M = 0 := by
    change (limbW B M G : ZMod P) = 0
    have : limbW B M G = 0 := by simpa [limbW, maskB] using hGM
    rw [this]; simp
  have heM_ne : eFn M ≠ 0 := by
    have hfact_e : ∀ n ≤ M, (n.factorial : ZMod P) * eFn n = 1 := fun n hn => by
      induction n with
      | zero => simp [he0_z]
      | succ n ih =>
        rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ZMod P), mul_assoc,
            he_rec n (by omega), ih (by omega)]
    intro h0; have := hfact_e M le_rfl; rw [h0, mul_zero] at this; exact zero_ne_one this
  have hbell_z : (OMA.S_oeis_a245595.bell M : ZMod P) = 0 := by
    rw [hgM_z] at hegf
    exact (mul_eq_zero.mp hegf.symm).resolve_right heM_ne
  rw [show 2 * 31350 = M by norm_num [M]]
  exact (ZMod.natCast_eq_zero_iff _ P).mp hbell_z

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok : checkAllFor eBounds gChunks = true := rfl

set_option maxRecDepth 2000 in
private theorem eBounds_len : eBounds.length = 245 := rfl
set_option maxRecDepth 2000 in
private theorem gChunks_len : gChunks.length = 245 := rfl

private theorem bell_dvd_P : P ∣ OMA.S_oeis_a245595.bell (2 * 31350) :=
  bell_dvd_of_checkAll eBounds gChunks eBounds_len gChunks_len cert_ok

end A245595Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a245595.main) := by
  intro hmain
  exact hmain 31350 (by omega) (by
    rw [A245595Disproof.nth_prime_31349]
    exact A245595Disproof.bell_dvd_P)
