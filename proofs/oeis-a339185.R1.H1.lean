import OMAReductions.R_oeis_a339185_R1

namespace OMAH1

def pow2Steps : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, n, base, acc =>
    if n == 0 then acc else
      pow2Steps k (n / 2) (base * base) (if n % 2 == 1 then acc * base else acc)

def pow2 (n : Nat) : Nat := pow2Steps 25 n 2 1

lemma pow2Steps_eq (k n base acc : Nat) (hn : n < 2 ^ k) :
    pow2Steps k n base acc = acc * base ^ n := by
  induction k generalizing n base acc with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp [pow2Steps]
  | succ m ih =>
    unfold pow2Steps
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [hn0, beq_iff_eq, ↓reduceIte]
      have hm : n / 2 < 2 ^ m := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        simpa [Nat.pow_succ] using hn
      rw [ih (n / 2) (base * base) _ hm]
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte, Nat.mul_assoc]
        congr 1
        rw [← Nat.pow_two, ← Nat.pow_mul]
        calc base * base ^ (2 * (n / 2)) = base ^ 1 * base ^ (2 * (n / 2)) := by rw [Nat.pow_one]
          _ = base ^ (1 + 2 * (n / 2)) := (Nat.pow_add _ _ _).symm
          _ = base ^ n := by congr 1; omega
      · simp only [hodd, ↓reduceIte]
        congr 1
        rw [← Nat.pow_two, ← Nat.pow_mul]
        exact congrArg (base ^ ·) (by omega)

lemma pow2_eq (n : Nat) (hn : n < 2 ^ 25) : pow2 n = 2 ^ n := by
  unfold pow2
  rw [pow2Steps_eq 25 n 2 1 hn, Nat.one_mul]

def N_bound : Nat := 1049400
def W : Nat := 1049408

def smallPrimesList : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031]

def tinyPrimes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

set_option maxRecDepth 4096 in
lemma smallPrimes_ge_two : ∀ p ∈ smallPrimesList, 2 ≤ p := by decide

lemma foldl_lor_testBit (l : List Nat) (f : Nat → Nat) (init k : Nat) :
    (l.foldl (fun acc p => acc ||| f p) init).testBit k =
      (init.testBit k || l.any (fun p => (f p).testBit k)) := by
  induction l generalizing init with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_lor, Bool.or_assoc]

lemma testBit_three_iff (k : Nat) : (3 : Nat).testBit k = true ↔ k < 2 := by
  rcases lt_or_ge k 2 with hk | hk
  · interval_cases k <;> decide
  · have hlt : (3 : Nat) < 2 ^ k := by
      calc (3 : Nat) < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    simp [Nat.testBit_lt_two_pow hlt, show ¬ (k < 2) by omega]

lemma testBit_one_shiftLeft (p k : Nat) : (1 <<< p).testBit k = decide (p = k) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

lemma geom_sum_mul (B K : Nat) :
    (∑ j ∈ Finset.range K, 2 ^ (j * B)) * (2 ^ B - 1) = 2 ^ (K * B) - 1 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, ih]
    have hk : 1 ≤ 2 ^ (k * B) := Nat.one_le_pow _ _ (by norm_num)
    have hmul : 2 ^ (k * B) * (2 ^ B - 1) = 2 ^ ((k + 1) * B) - 2 ^ (k * B) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add, Nat.add_mul, Nat.one_mul]
    have hle : 2 ^ (k * B) ≤ 2 ^ ((k + 1) * B) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right B (Nat.le_succ k))
    have h1_succ : 1 ≤ 2 ^ ((k + 1) * B) := le_trans hk hle
    rw [hmul]
    zify [hk, hle, h1_succ]
    ring

lemma geom_div (B K : Nat) (hB : 1 ≤ B) :
    (2 ^ (K * B) - 1) / (2 ^ B - 1) = ∑ j ∈ Finset.range K, 2 ^ (j * B) := by
  have hpos : 0 < 2 ^ B - 1 := by
    have : 2 ≤ 2 ^ B := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
    omega
  rw [← geom_sum_mul B K, Nat.mul_div_cancel _ hpos]

lemma geom_sum_lt (B K : Nat) (hB : 1 ≤ B) :
    ∑ j ∈ Finset.range K, 2 ^ (j * B) < 2 ^ (K * B) := by
  have hpos : 1 ≤ 2 ^ B - 1 := by
    have : 2 ≤ 2 ^ B := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
    omega
  have hmul := geom_sum_mul B K
  have hlt : 2 ^ (K * B) - 1 < 2 ^ (K * B) := Nat.sub_lt (Nat.one_le_pow _ _ (by norm_num)) Nat.one_pos
  nlinarith

lemma testBit_add_two_pow_of_lt (A E k : Nat) (hA : A < 2 ^ E) :
    (A + 2 ^ E).testBit k = (A.testBit k || decide (k = E)) := by
  rcases lt_trichotomy k E with hk | rfl | hk
  · have hdiv : 2 ^ k ∣ 2 ^ E := Nat.pow_dvd_pow 2 (Nat.le_of_lt hk)
    obtain ⟨q, hq⟩ := hdiv
    have hq_even : 2 ∣ q := by
      have h2 : 2 ^ (k + 1) ∣ 2 ^ E := Nat.pow_dvd_pow 2 hk
      rw [Nat.pow_succ, hq] at h2
      exact (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos k)).mp h2
    obtain ⟨r, rfl⟩ := hq_even
    simp [Nat.testBit_eq_decide_div_mod_eq, hq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
      Nat.add_mul_mod_self_left, Nat.ne_of_lt hk]
  · simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hA, Nat.add_div_right _ (Nat.two_pow_pos k)]
  · have hA_lt : A < 2 ^ k := lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt hk))
    have h1 : (A + 2 ^ E).testBit k = false := Nat.testBit_lt_two_pow (by
      have : 2 ^ (E + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      rw [Nat.pow_succ] at this; omega)
    have h2 : A.testBit k = false := Nat.testBit_lt_two_pow hA_lt
    simp [h1, h2, Nat.ne_of_gt hk]

lemma geom_sum_testBit (B K k : Nat) (hB : 1 ≤ B) :
    (∑ j ∈ Finset.range K, 2 ^ (j * B)).testBit k = true ↔ ∃ j < K, k = j * B := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, testBit_add_two_pow_of_lt _ _ _ (geom_sum_lt B m hB)]
    simp only [Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | rfl
      · exact Or.inl ⟨j, h, rfl⟩
      · exact Or.inr rfl

def geomMults (p n : Nat) : Nat :=
  (pow2 (((n + p - 1) / p) * p) - pow2 (2 * p)) / (pow2 p - 1)

lemma geomMults_testBit (p n k : Nat) (hp : 2 ≤ p) (hn : 2 * p ≤ n)
    (hp_ub : p < 2000) (hn_ub : n < 2000000) :
    (geomMults p n).testBit k = true ↔ ∃ j, 2 ≤ j ∧ j < (n + p - 1) / p ∧ k = j * p := by
  let m := (n + p - 1) / p
  have hm : 2 ≤ m := by
    dsimp only [m]
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have hm_eq : m * p = 2 * p + (m - 2) * p := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hm]
  have hsub : 2 ^ (m * p) - 2 ^ (2 * p) = 2 ^ (2 * p) * (2 ^ ((m - 2) * p) - 1) := by
    rw [hm_eq, Nat.pow_add, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hpos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmp_lt : m * p < 2 ^ 25 := by
    have h1 : m * p ≤ n + p - 1 := Nat.div_mul_le_self (n + p - 1) p
    omega
  have h2p_lt : 2 * p < 2 ^ 25 := by omega
  have hp_lt : p < 2 ^ 25 := by omega
  have hdiv : geomMults p n = 2 ^ (2 * p) * ∑ j ∈ Finset.range (m - 2), 2 ^ (j * p) := by
    unfold geomMults
    change (pow2 (m * p) - pow2 (2 * p)) / (pow2 p - 1) = _
    rw [pow2_eq (m * p) hmp_lt, pow2_eq (2 * p) h2p_lt, pow2_eq p hp_lt]
    rw [hsub, ← geom_sum_mul p (m - 2), ← Nat.mul_assoc, Nat.mul_div_cancel _ hpos]
  rw [hdiv, Nat.mul_comm (2 ^ (2 * p)), ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true, decide_eq_true_eq, geom_sum_testBit p (m - 2) _ (by omega)]
  constructor
  · rintro ⟨hk, j, hj, hkeq⟩
    refine ⟨j + 2, by omega, by omega, ?_⟩
    rw [Nat.add_mul]
    omega
  · rintro ⟨j, hj2, hjm, rfl⟩
    refine ⟨Nat.mul_le_mul_right p hj2, j - 2, by omega, ?_⟩
    rw [Nat.sub_mul]

def smallMaskFromList : Nat :=
  smallPrimesList.foldl (fun acc p => acc ||| (1 <<< p)) 0

def tinyCompMask : Nat :=
  tinyPrimes.foldl (fun acc p => acc ||| geomMults p 1032) 3

def smallMaskFromSieve : Nat :=
  (pow2 1032 - 1) ^^^ (tinyCompMask &&& (pow2 1032 - 1))

set_option maxRecDepth 4096 in
lemma smallMask_eq : smallMaskFromList = smallMaskFromSieve := by rfl

lemma prime_lt_1032_mem (q : Nat) (hq : Nat.Prime q) (hlt : q < 1032) : q ∈ smallPrimesList := by
  have hsieve : smallMaskFromSieve.testBit q = true := by
    unfold smallMaskFromSieve
    rw [pow2_eq 1032 (by norm_num)]
    rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hlt]
    simp only [Bool.and_true, Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true]
    unfold tinyCompMask
    rw [foldl_lor_testBit, Bool.or_eq_true, testBit_three_iff, List.any_eq_true]
    push Not
    refine ⟨hq.two_le, ?_⟩
    intro p hp_mem
    have hp2 : 2 ≤ p := by
      have : ∀ x ∈ tinyPrimes, 2 ≤ x := by decide
      exact this p hp_mem
    have hp_lt32 : p < 32 := by
      have : ∀ x ∈ tinyPrimes, x < 32 := by decide
      exact this p hp_mem
    have hp_le : 2 * p ≤ 1032 := by omega
    by_contra htrue
    have hnot_false : (geomMults p 1032).testBit q = true := by
      cases h : (geomMults p 1032).testBit q <;> simp_all
    obtain ⟨j, hj2, _, rfl⟩ := (geomMults_testBit p 1032 q hp2 hp_le (by omega) (by norm_num)).mp hnot_false
    rcases hq.eq_one_or_self_of_dvd p ⟨j, (Nat.mul_comm p j).symm⟩ with rfl | hself
    · omega
    · nlinarith
  rw [← smallMask_eq] at hsieve
  unfold smallMaskFromList at hsieve
  rw [foldl_lor_testBit] at hsieve
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, testBit_one_shiftLeft,
    decide_eq_true_eq] at hsieve
  obtain ⟨p, hp_mem, rfl⟩ := hsieve
  exact hp_mem

def compMask : Nat :=
  smallPrimesList.foldl (fun acc p => acc ||| geomMults p N_bound) 3

def primeMask : Nat :=
  (pow2 N_bound - 1) ^^^ (compMask &&& (pow2 N_bound - 1))

set_option maxRecDepth 4096 in
lemma primeMask_testBit_iff (k : Nat) (hk : k < N_bound) :
    primeMask.testBit k = true ↔ Nat.Prime k := by
  have hpm : primeMask.testBit k = !compMask.testBit k := by
    unfold primeMask
    rw [pow2_eq N_bound (by unfold N_bound; norm_num)]
    rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hk]
    simp
  have hcm : compMask.testBit k = true ↔
      k < 2 ∨ ∃ p ∈ smallPrimesList, (geomMults p N_bound).testBit k = true := by
    unfold compMask
    rw [foldl_lor_testBit, Bool.or_eq_true, testBit_three_iff, List.any_eq_true]
  rw [hpm, Bool.not_eq_true', ← Bool.not_eq_true, hcm]
  push Not
  constructor
  · rintro ⟨hk2, hno⟩
    by_contra hnp
    have hq_p : Nat.Prime k.minFac := Nat.minFac_prime (by omega)
    have hq_dvd : k.minFac ∣ k := Nat.minFac_dvd k
    have hq_sq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
    have hq_lt : k.minFac < 1032 := by
      have : k.minFac ^ 2 < 1032 ^ 2 := lt_of_le_of_lt hq_sq (by unfold N_bound at hk; omega)
      nlinarith
    have hq_mem : k.minFac ∈ smallPrimesList := prime_lt_1032_mem k.minFac hq_p hq_lt
    have hq_ge2 : 2 ≤ k.minFac := hq_p.two_le
    have hk_le : 2 * k.minFac ≤ k := by nlinarith
    have hgm := (geomMults_testBit k.minFac N_bound k hq_ge2 (by unfold N_bound; omega) (by omega) (by unfold N_bound; norm_num)).mpr ?_
    · exact absurd hgm (hno k.minFac hq_mem)
    · refine ⟨k / k.minFac, ?_, ?_, (Nat.div_mul_cancel hq_dvd).symm⟩
      · rw [Nat.le_div_iff_mul_le (by omega)]; exact hk_le
      · rw [Nat.div_lt_iff_lt_mul (by omega)]
        have hdiv : N_bound ≤ ((N_bound + k.minFac - 1) / k.minFac) * k.minFac := by
          have := Nat.lt_div_mul_add (by omega : 0 < k.minFac) (a := N_bound + k.minFac - 1)
          omega
        omega
  · intro hkp
    refine ⟨hkp.two_le, ?_⟩
    intro p hp_mem
    have hp2 : 2 ≤ p := smallPrimes_ge_two p hp_mem
    by_contra htrue
    have hnot_false : (geomMults p N_bound).testBit k = true := by
      cases h : (geomMults p N_bound).testBit k <;> simp_all
    have hp_lt : p < 1032 := by
      by_contra hge
      have : ∀ x ∈ smallPrimesList, x < 1032 := by decide
      exact hge (this p hp_mem)
    have hp_le : 2 * p ≤ N_bound := by unfold N_bound; omega
    obtain ⟨j, hj2, _, rfl⟩ := (geomMults_testBit p N_bound k hp2 hp_le (by omega) (by unfold N_bound; norm_num)).mp hnot_false
    rcases hkp.eq_one_or_self_of_dvd p ⟨j, (Nat.mul_comm p j).symm⟩ with rfl | hself
    · omega
    · nlinarith

lemma testBit_add_mul_two_pow (A M B k : Nat) (hA : A < 2 ^ B) :
    (A + 2 ^ B * M).testBit k = if k < B then A.testBit k else M.testBit (k - B) := by
  split_ifs with hk
  · have hdiv : 2 ^ k ∣ 2 ^ B := Nat.pow_dvd_pow 2 (Nat.le_of_lt hk)
    obtain ⟨q, hq⟩ := hdiv
    have hq_even : 2 ∣ q := by
      have h2 : 2 ^ (k + 1) ∣ 2 ^ B := Nat.pow_dvd_pow 2 hk
      rw [Nat.pow_succ, hq] at h2
      exact (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos k)).mp h2
    obtain ⟨r, rfl⟩ := hq_even
    simp [Nat.testBit_eq_decide_div_mod_eq, hq, Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mul_mod_self_left]
  · have hle : B ≤ k := Nat.le_of_not_lt hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_sub_cancel_left]
    simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_add]
    rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos B), Nat.div_eq_of_lt hA, Nat.zero_add]

lemma land_split (x A M B : Nat) (hA : A < 2 ^ B) :
    x &&& (A + 2 ^ B * M) = ((x % 2 ^ B) &&& A) + 2 ^ B * ((x / 2 ^ B) &&& M) := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h1 : (x % 2 ^ B) &&& A < 2 ^ B := by
    have : (x % 2 ^ B) &&& A ≤ A := Nat.and_le_right
    omega
  rw [Nat.testBit_and, testBit_add_mul_two_pow _ _ _ _ hA, testBit_add_mul_two_pow _ _ _ _ h1]
  split_ifs with hk
  · rw [Nat.testBit_and, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]
  · rw [Nat.testBit_and, Nat.testBit_div_two_pow, Nat.sub_add_cancel (Nat.le_of_not_lt hk)]

lemma mod_two_mul_div (b x : Nat) :
    (x / 2 ^ b) % 2 ^ b = (x % 2 ^ (2 * b)) / 2 ^ b := by
  have hx : x = x % 2 ^ (2 * b) + 2 ^ (2 * b) * (x / 2 ^ (2 * b)) :=
    (Nat.mod_add_div x (2 ^ (2 * b))).symm
  have hpow : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [← Nat.pow_add, Nat.two_mul]
  have hlt : x % 2 ^ (2 * b) / 2 ^ b < 2 ^ b :=
    Nat.div_lt_of_lt_mul (by rw [← hpow]; exact Nat.mod_lt x (Nat.two_pow_pos (2 * b)))
  conv_lhs => rw [hx, hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b),
    Nat.add_mul_mod_self_left, ← hpow]
  exact Nat.mod_eq_of_lt hlt

def blockSum (w m x : Nat) : Nat :=
  ∑ j ∈ Finset.range m, (x / 2 ^ (j * w)) % 2 ^ w

lemma blockSum_succ (w m x : Nat) :
    blockSum w (m + 1) x = x % 2 ^ w + blockSum w m (x / 2 ^ w) := by
  unfold blockSum
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_mul, Nat.pow_zero, Nat.div_one, Nat.add_comm (x % 2 ^ w)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm (2 ^ (j * w)) (2 ^ w), ← Nat.div_div_eq_div_mul]

lemma blockSum_two_mul_succ (b K x : Nat) :
    blockSum b (2 * (K + 1)) x =
      ((x % 2 ^ (2 * b)) % 2 ^ b + (x % 2 ^ (2 * b)) / 2 ^ b) + blockSum b (2 * K) (x / 2 ^ (2 * b)) := by
  have h2K : 2 * (K + 1) = (2 * K + 1) + 1 := by omega
  rw [h2K, blockSum_succ, blockSum_succ]
  have hdvd : 2 ^ b ∣ 2 ^ (2 * b) := Nat.pow_dvd_pow 2 (by omega)
  have h1 : x % 2 ^ b = (x % 2 ^ (2 * b)) % 2 ^ b := (Nat.mod_mod_of_dvd x hdvd).symm
  have h2 : (x / 2 ^ b) % 2 ^ b = (x % 2 ^ (2 * b)) / 2 ^ b := mod_two_mul_div b x
  have h3 : (x / 2 ^ b) / 2 ^ b = x / 2 ^ (2 * b) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.two_mul]
  rw [h1, h2, h3, Nat.add_assoc]

def swarMask (b K : Nat) : Nat :=
  (pow2 b - 1) * ((pow2 (K * (2 * b)) - 1) / (pow2 (2 * b) - 1))

def swarStep (b K x : Nat) : Nat :=
  (x &&& swarMask b K) + ((x >>> b) &&& swarMask b K)

lemma swarMask_succ (b K : Nat) (hb : 1 ≤ b) (hKb : (K + 1) * (2 * b) < 2 ^ 25) :
    swarMask b (K + 1) = (2 ^ b - 1) + 2 ^ (2 * b) * swarMask b K := by
  unfold swarMask
  rw [pow2_eq b (by nlinarith), pow2_eq (2 * b) (by nlinarith),
    pow2_eq ((K + 1) * (2 * b)) hKb, pow2_eq (K * (2 * b)) (by nlinarith)]
  rw [geom_div (2 * b) (K + 1) (by omega), geom_div (2 * b) K (by omega)]
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_mul, Nat.pow_zero]
  have hsum : ∑ j ∈ Finset.range K, 2 ^ ((j + 1) * (2 * b)) =
      2 ^ (2 * b) * ∑ j ∈ Finset.range K, 2 ^ (j * (2 * b)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm (2 ^ (2 * b))]
  rw [hsum, Nat.add_comm _ 1, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]

lemma two_mul_lt_two_pow_two_mul (b : Nat) (hb : 1 ≤ b) : 2 * b < 2 ^ (2 * b) := by
  induction b with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < n + 1)) with rfl | hn
    · norm_num
    · have ih' := ih hn
      have : 2 ^ (2 * (n + 1)) = 4 * 2 ^ (2 * n) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]; ring
      omega

lemma land_two_pow_sub_one (x b : Nat) : x &&& (2 ^ b - 1) = x % 2 ^ b := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  simp [Bool.and_comm]

lemma swarStep_spec (b K x : Nat) (hb : 1 ≤ b) (hKb : K * (2 * b) < 2 ^ 25)
    (hx : x < 2 ^ (K * (2 * b)))
    (hblk : ∀ j < 2 * K, (x / 2 ^ (j * b)) % 2 ^ b ≤ b) :
    swarStep b K x < 2 ^ (K * (2 * b)) ∧
      (∀ j < K, (swarStep b K x / 2 ^ (j * (2 * b))) % 2 ^ (2 * b) ≤ 2 * b) ∧
      blockSum (2 * b) K (swarStep b K x) = blockSum b (2 * K) x := by
  induction K generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    simp [swarStep, swarMask, blockSum]
  | succ k ih =>
    let B := 2 * b
    let x₀ := x % 2 ^ B
    let x₁ := x / 2 ^ B
    have hkb : k * (2 * b) < 2 ^ 25 := by nlinarith
    have hx₁ : x₁ < 2 ^ (k * B) := by
      dsimp only [x₁, B]
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (2 * b))]
      simpa [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm (2 ^ (2 * b))] using hx
    have hblk₁ : ∀ j < 2 * k, (x₁ / 2 ^ (j * b)) % 2 ^ b ≤ b := by
      intro j hj
      have hdiv : x₁ / 2 ^ (j * b) = x / 2 ^ ((j + 2) * b) := by
        dsimp only [x₁, B]
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_mul]
        congr 2; omega
      rw [hdiv]
      exact hblk (j + 2) (by omega)
    obtain ⟨ih_lt, ih_blk, ih_sum⟩ := ih x₁ hkb hx₁ hblk₁
    have hA : 2 ^ b - 1 < 2 ^ B := by
      dsimp only [B]
      have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by norm_num)
      have hlt : 2 ^ b < 2 ^ (2 * b) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have hm := swarMask_succ b k hb hKb
    have hL : x &&& swarMask b (k + 1) = x₀ % 2 ^ b + 2 ^ B * (x₁ &&& swarMask b k) := by
      dsimp only [x₀, x₁, B]
      rw [hm, land_split _ _ _ _ hA, land_two_pow_sub_one,
        Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (by omega))]
    have hR : (x >>> b) &&& swarMask b (k + 1) = x₀ / 2 ^ b + 2 ^ B * ((x₁ >>> b) &&& swarMask b k) := by
      dsimp only [x₀, x₁, B]
      rw [hm, land_split _ _ _ _ hA, land_two_pow_sub_one]
      have hmod : (x >>> b) % 2 ^ (2 * b) % 2 ^ b = x % 2 ^ (2 * b) / 2 ^ b := by
        rw [Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), mod_two_mul_div]
      have hdiv : (x >>> b) / 2 ^ (2 * b) = (x / 2 ^ (2 * b)) >>> b := by
        simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ b) (2 ^ (2 * b))]
      rw [hmod, hdiv]
    have hstep : swarStep b (k + 1) x = (x₀ % 2 ^ b + x₀ / 2 ^ b) + 2 ^ B * swarStep b k x₁ := by
      simp only [swarStep]
      rw [hL, hR]
      ring
    have hc0_1 : x₀ % 2 ^ b ≤ b := by
      have h0 := hblk 0 (by omega)
      simp only [Nat.zero_mul, Nat.pow_zero, Nat.div_one] at h0
      dsimp only [x₀, B]
      have hmod : x % 2 ^ (2 * b) % 2 ^ b = x % 2 ^ b :=
        Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (show b ≤ 2 * b by omega))
      rw [hmod]
      exact h0
    have hc0_2 : x₀ / 2 ^ b ≤ b := by
      have h1 := hblk 1 (by omega)
      simp only [Nat.one_mul] at h1
      dsimp only [x₀, B]
      rw [← mod_two_mul_div]; exact h1
    have hc0_le : x₀ % 2 ^ b + x₀ / 2 ^ b ≤ B := by dsimp only [B]; omega
    have hc0_lt : x₀ % 2 ^ b + x₀ / 2 ^ b < 2 ^ B :=
      lt_of_le_of_lt hc0_le (two_mul_lt_two_pow_two_mul b hb)
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep]
      have hpow : 2 ^ ((k + 1) * B) = 2 ^ B * 2 ^ (k * B) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
      rw [hpow]
      nlinarith
    · intro j hj
      rw [hstep]
      cases j with
      | zero =>
        simp only [Nat.zero_mul, Nat.pow_zero, Nat.div_one]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0_lt]
        exact hc0_le
      | succ j' =>
        have hdiv : ((x₀ % 2 ^ b + x₀ / 2 ^ b) + 2 ^ B * swarStep b k x₁) / 2 ^ ((j' + 1) * B) =
            swarStep b k x₁ / 2 ^ (j' * B) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm (2 ^ (j' * B)) (2 ^ B),
            ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos B), Nat.div_eq_of_lt hc0_lt, Nat.zero_add]
        rw [hdiv]
        exact ih_blk j' (by omega)
    · rw [hstep, blockSum_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0_lt,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos B), Nat.div_eq_of_lt hc0_lt, Nat.zero_add,
        ih_sum, blockSum_two_mul_succ]

lemma mod_two_pow_sub_one_eq_blockSum (w K x : Nat) (hw : 1 ≤ w) (hx : x < 2 ^ (K * w))
    (hsum : blockSum w K x < 2 ^ w - 1) :
    x % (2 ^ w - 1) = blockSum w K x := by
  have hw2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  induction K generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0; simp [blockSum]
  | succ k ih =>
    let x₀ := x % 2 ^ w
    let x₁ := x / 2 ^ w
    have hx₁ : x₁ < 2 ^ (k * w) := by
      dsimp only [x₁]
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)]
      simpa [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm (2 ^ w)] using hx
    have hsum' := hsum
    rw [blockSum_succ] at hsum'
    have hsum₁ : blockSum w k x₁ < 2 ^ w - 1 := by
      dsimp only [x₁]; omega
    have ih' := ih x₁ hx₁ hsum₁
    have hdecomp : x = (2 ^ w - 1) * x₁ + (x₀ + x₁) := by
      have hmd : x = x₀ + 2 ^ w * x₁ := (Nat.mod_add_div x (2 ^ w)).symm
      calc x = x₀ + ((2 ^ w - 1) + 1) * x₁ := by rw [Nat.sub_add_cancel (by omega)]; exact hmd
        _ = (2 ^ w - 1) * x₁ + (x₀ + x₁) := by ring
    calc x % (2 ^ w - 1)
        = ((2 ^ w - 1) * x₁ + (x₀ + x₁)) % (2 ^ w - 1) := by rw [← hdecomp]
      _ = (x₀ + x₁) % (2 ^ w - 1) := Nat.mul_add_mod _ _ _
      _ = (x₀ + x₁ % (2 ^ w - 1)) % (2 ^ w - 1) := (Nat.add_mod_mod x₀ x₁ (2 ^ w - 1)).symm
      _ = (x₀ + blockSum w k x₁) % (2 ^ w - 1) := by rw [ih']
      _ = blockSum w (k + 1) x % (2 ^ w - 1) := by rw [blockSum_succ]
      _ = blockSum w (k + 1) x := Nat.mod_eq_of_lt hsum

def pop32 (x : Nat) : Nat :=
  (swarStep 16 32794 (swarStep 8 65588 (swarStep 4 131176 (swarStep 2 262352 (swarStep 1 524704 x))))) % (pow2 32 - 1)

lemma pop32_gen_eq_blockSum (K x : Nat) (hK : 32 * K < 2 ^ 25) (hx : x < 2 ^ (32 * K)) :
    (swarStep 16 K (swarStep 8 (2 * K) (swarStep 4 (4 * K) (swarStep 2 (8 * K) (swarStep 1 (16 * K) x))))) % (2 ^ 32 - 1) =
      blockSum 1 (32 * K) x := by
  let x1 := swarStep 1 (16 * K) x
  let x2 := swarStep 2 (8 * K) x1
  let x4 := swarStep 4 (4 * K) x2
  let x8 := swarStep 8 (2 * K) x4
  let x16 := swarStep 16 K x8
  have hx0 : x < 2 ^ ((16 * K) * (2 * 1)) := by
    rw [show (16 * K) * (2 * 1) = 32 * K by ring]; exact hx
  have hblk0 : ∀ j < 2 * (16 * K), (x / 2 ^ (j * 1)) % 2 ^ 1 ≤ 1 := fun j _ => by
    have : (x / 2 ^ (j * 1)) % 2 ^ 1 < 2 := Nat.mod_lt _ (by norm_num)
    omega
  obtain ⟨h1_lt, h1_blk, h1_sum⟩ := swarStep_spec 1 (16 * K) x (by norm_num) (by omega) hx0 hblk0
  have h1_lt' : x1 < 2 ^ ((8 * K) * (2 * 2)) := by
    rw [show (8 * K) * (2 * 2) = (16 * K) * (2 * 1) by ring]; exact h1_lt
  have h1_blk' : ∀ j < 2 * (8 * K), (x1 / 2 ^ (j * 2)) % 2 ^ 2 ≤ 2 := by
    intro j hj; exact h1_blk j (by omega)
  obtain ⟨h2_lt, h2_blk, h2_sum⟩ := swarStep_spec 2 (8 * K) x1 (by norm_num) (by omega) h1_lt' h1_blk'
  have h2_lt' : x2 < 2 ^ ((4 * K) * (2 * 4)) := by
    rw [show (4 * K) * (2 * 4) = (8 * K) * (2 * 2) by ring]; exact h2_lt
  have h2_blk' : ∀ j < 2 * (4 * K), (x2 / 2 ^ (j * 4)) % 2 ^ 4 ≤ 4 := by
    intro j hj; exact h2_blk j (by omega)
  obtain ⟨h4_lt, h4_blk, h4_sum⟩ := swarStep_spec 4 (4 * K) x2 (by norm_num) (by omega) h2_lt' h2_blk'
  have h4_lt' : x4 < 2 ^ ((2 * K) * (2 * 8)) := by
    rw [show (2 * K) * (2 * 8) = (4 * K) * (2 * 4) by ring]; exact h4_lt
  have h4_blk' : ∀ j < 2 * (2 * K), (x4 / 2 ^ (j * 8)) % 2 ^ 8 ≤ 8 := by
    intro j hj; exact h4_blk j (by omega)
  obtain ⟨h8_lt, h8_blk, h8_sum⟩ := swarStep_spec 8 (2 * K) x4 (by norm_num) (by omega) h4_lt' h4_blk'
  have h8_lt' : x8 < 2 ^ (K * (2 * 16)) := by
    rw [show K * (2 * 16) = (2 * K) * (2 * 8) by ring]; exact h8_lt
  have h8_blk' : ∀ j < 2 * K, (x8 / 2 ^ (j * 16)) % 2 ^ 16 ≤ 16 := by
    intro j hj; exact h8_blk j (by omega)
  obtain ⟨h16_lt, _, h16_sum⟩ := swarStep_spec 16 K x8 (by norm_num) (by omega) h8_lt' h8_blk'
  have h16_lt' : x16 < 2 ^ (K * 32) := by
    rw [show K * 32 = K * (2 * 16) by ring]; exact h16_lt
  have hsum_eq : blockSum 32 K x16 = blockSum 1 (32 * K) x := by
    change blockSum (2 * 16) K x16 = _
    rw [h16_sum]
    change blockSum (2 * 8) (2 * K) x8 = _
    rw [h8_sum]
    rw [show 2 * (2 * K) = 4 * K by ring]
    change blockSum (2 * 4) (4 * K) x4 = _
    rw [h4_sum]
    rw [show 2 * (4 * K) = 8 * K by ring]
    change blockSum (2 * 2) (8 * K) x2 = _
    rw [h2_sum]
    rw [show 2 * (8 * K) = 16 * K by ring]
    change blockSum (2 * 1) (16 * K) x1 = _
    rw [h1_sum]
    rw [show 2 * (16 * K) = 32 * K by ring]
  have hsum_lt : blockSum 32 K x16 < 2 ^ 32 - 1 := by
    rw [hsum_eq]
    unfold blockSum
    have hle : ∑ j ∈ Finset.range (32 * K), (x / 2 ^ (j * 1)) % 2 ^ 1 ≤ ∑ _j ∈ Finset.range (32 * K), 1 := by
      apply Finset.sum_le_sum
      intro j _
      have : (x / 2 ^ (j * 1)) % 2 ^ 1 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hle
    have hle' : (∑ j ∈ Finset.range (32 * K), (x / 2 ^ (j * 1)) % 2 ^ 1) ≤ 32 * K := by
      simpa only [Nat.mul_one] using hle
    omega
  change x16 % (2 ^ 32 - 1) = blockSum 1 (32 * K) x
  rw [mod_two_pow_sub_one_eq_blockSum 32 K x16 (by norm_num) h16_lt' hsum_lt, hsum_eq]

lemma pop32_eq_blockSum (x : Nat) (hx : x < 2 ^ W) :
    pop32 x = blockSum 1 W x := by
  have hW : W = 32 * 32794 := by unfold W; norm_num
  rw [hW] at hx ⊢
  unfold pop32
  rw [pow2_eq 32 (by norm_num)]
  rw [show (65588 : Nat) = 2 * 32794 by norm_num, show (131176 : Nat) = 4 * 32794 by norm_num,
    show (262352 : Nat) = 8 * 32794 by norm_num, show (524704 : Nat) = 16 * 32794 by norm_num]
  exact pop32_gen_eq_blockSum 32794 x (by norm_num) hx

lemma pop32_primeMask_eq_count (p : Nat) (hp : p ≤ N_bound) :
    pop32 (primeMask &&& (2 ^ p - 1)) = Nat.count Nat.Prime p := by
  let x := primeMask &&& (2 ^ p - 1)
  have hx_lt_p : x < 2 ^ p := by
    have : x ≤ 2 ^ p - 1 := Nat.and_le_right
    have : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hx_lt_W : x < 2 ^ W := lt_of_lt_of_le hx_lt_p (Nat.pow_le_pow_right (by norm_num) (by unfold N_bound W at *; omega))
  rw [pop32_eq_blockSum x hx_lt_W]
  unfold blockSum
  have h1 : ∀ j ∈ Finset.range W, (x / 2 ^ (j * 1)) % 2 ^ 1 = if x.testBit j then 1 else 0 := by
    intro j _
    simp only [Nat.mul_one, Nat.pow_one, Nat.testBit_eq_decide_div_mod_eq]
    have hmod : (x / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmod) with h0 | h1
    · have : (x / 2 ^ j) % 2 = 0 := by omega
      simp [this]
    · simp [h1]
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ j ∈ Finset.range W, (if x.testBit j then (1 : Nat) else 0) =
      if j < p then (if Nat.Prime j then 1 else 0) else 0 := by
    intro j _
    have htb : x.testBit j = (primeMask.testBit j && decide (j < p)) := by
      dsimp only [x]
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    rw [htb]
    by_cases hjp : j < p
    · have hjN : j < N_bound := lt_of_lt_of_le hjp hp
      simp [hjp, primeMask_testBit_iff j hjN]
    · simp [hjp]
  rw [Finset.sum_congr rfl h2]
  have hpW : p ≤ W := by unfold N_bound W at *; omega
  rw [← Finset.sum_filter]
  have hsub : Finset.filter (fun j => j < p) (Finset.range W) = Finset.range p := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hsub, Nat.count_eq_card_filter_range, Finset.card_eq_sum_ones, Finset.sum_filter]

lemma prime_start (p i : Nat) (hpN : p < N_bound)
    (hc : pop32 (primeMask &&& (2 ^ p - 1)) = i) (hp : primeMask.testBit p = true) :
    Nat.count Nat.Prime p = i ∧ Nat.nth Nat.Prime i = p := by
  have hcnt : Nat.count Nat.Prime p = i := by
    rw [← pop32_primeMask_eq_count p (Nat.le_of_lt hpN), hc]
  have hpr : Nat.Prime p := (primeMask_testBit_iff p hpN).mp hp
  exact ⟨hcnt, hcnt ▸ Nat.nth_count hpr⟩

lemma count_eq_of_not_prime_between {p q : Nat} (hpq : p ≤ q)
    (hnone : ∀ x, p ≤ x → x < q → ¬ Nat.Prime x) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p := by
  induction q with
  | zero =>
    have : p = 0 := by omega
    subst this; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · rfl
    · have hm : p ≤ m := Nat.le_of_lt_succ hlt
      have hnp : ¬ Nat.Prime m := hnone m hm (Nat.lt_succ_self m)
      rw [Nat.count_succ, if_neg hnp, Nat.add_zero]
      exact ih hm (fun x hx1 hx2 => hnone x hx1 (Nat.lt_succ_of_lt hx2))

lemma prime_step (p q k : Nat) (hpq : p < q) (hq : q < N_bound)
    (hc : Nat.count Nat.Prime p = k) (hp : primeMask.testBit p = true)
    (hqt : primeMask.testBit q = true)
    (hgap : (primeMask >>> (p + 1)) % 2 ^ (q - p - 1) = 0) :
    Nat.count Nat.Prime q = k + 1 ∧ Nat.nth Nat.Prime (k + 1) = q := by
  have hp_prime : Nat.Prime p := (primeMask_testBit_iff p (lt_trans hpq hq)).mp hp
  have hq_prime : Nat.Prime q := (primeMask_testBit_iff q hq).mp hqt
  have hnone : ∀ x, p + 1 ≤ x → x < q → ¬ Nat.Prime x := by
    intro x hx1 hx2 hxp
    have htb : primeMask.testBit x = true := (primeMask_testBit_iff x (lt_trans hx2 hq)).mpr hxp
    have hr : x - (p + 1) < q - p - 1 := by omega
    have hmod_tb : ((primeMask >>> (p + 1)) % 2 ^ (q - p - 1)).testBit (x - (p + 1)) = false := by
      rw [hgap]; simp
    rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, Nat.testBit_shiftRight] at hmod_tb
    have hadd : p + 1 + (x - (p + 1)) = x := by omega
    rw [hadd, htb] at hmod_tb
    cases hmod_tb
  have hcnt_succ : Nat.count Nat.Prime (p + 1) = k + 1 := by
    rw [Nat.count_succ, if_pos hp_prime, hc]
  have hcnt_q : Nat.count Nat.Prime q = k + 1 := by
    rw [count_eq_of_not_prime_between (by omega) hnone, hcnt_succ]
  exact ⟨hcnt_q, hcnt_q ▸ Nat.nth_count hq_prime⟩

def checkStart (p i : Nat) : Bool :=
  (pop32 (primeMask &&& (pow2 p - 1)) == i) && primeMask.testBit p

def checkStep (p q : Nat) : Bool :=
  primeMask.testBit q && ((primeMask >>> (p + 1)) % pow2 (q - p - 1) == 0)

def checkChain (p : Nat) : List Nat → Bool
  | [] => true
  | q :: qs => decide (p < q) && checkStep p q && checkChain q qs

def checkWitness : Nat × Nat × List Nat → Bool
  | (_, _, []) => false
  | (n, i, p0 :: qs) => decide (qs.length + 1 = n) && checkStart p0 i && checkChain p0 qs

lemma sum_chain (k p : Nat) (ps : List Nat)
    (hp_cnt : Nat.count Nat.Prime p = k)
    (hp_tb : primeMask.testBit p = true)
    (hp_N : p < N_bound)
    (hps_N : ∀ q ∈ ps, q < N_bound)
    (hchk : checkChain p ps = true) :
    (∑ j ∈ Finset.range (ps.length + 1), Nat.nth Nat.Prime (k + j)) = (p :: ps).sum := by
  induction ps generalizing k p with
  | nil =>
    have hp_pr : Nat.Prime p := (primeMask_testBit_iff p hp_N).mp hp_tb
    have hnth : Nat.nth Nat.Prime k = p := hp_cnt ▸ Nat.nth_count hp_pr
    simp [hnth]
  | cons q qs ih =>
    unfold checkChain at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hpq, hstep⟩, hrest⟩
    unfold checkStep at hstep
    simp only [Bool.and_eq_true, beq_iff_eq] at hstep
    rcases hstep with ⟨hq_tb, hgap⟩
    have hq_N : q < N_bound := hps_N q (List.mem_cons_self ..)
    have hqs_N : ∀ r ∈ qs, r < N_bound := fun r hr => hps_N r (List.mem_cons_of_mem q hr)
    rw [pow2_eq (q - p - 1) (by unfold N_bound at hq_N; omega)] at hgap
    obtain ⟨hq_cnt, _⟩ := prime_step p q k hpq hq_N hp_cnt hp_tb hq_tb hgap
    have ih' := ih (k + 1) q hq_cnt hq_tb hq_N hqs_N hrest
    have hp_pr : Nat.Prime p := (primeMask_testBit_iff p hp_N).mp hp_tb
    have hnth : Nat.nth Nat.Prime k = p := hp_cnt ▸ Nat.nth_count hp_pr
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [Nat.add_zero, hnth]
    have hshift : (∑ x ∈ Finset.range (qs.length + 1), Nat.nth Nat.Prime (k + (x + 1))) =
        ∑ x ∈ Finset.range (qs.length + 1), Nat.nth Nat.Prime ((k + 1) + x) := by
      apply Finset.sum_congr rfl
      intro x _
      exact congrArg (Nat.nth Nat.Prime) (by omega)
    rw [hshift, ih']
    simp only [List.sum_cons]
    omega

lemma consecSum_of_witness (n i : Nat) (ps : List Nat)
    (hps_N : ∀ p ∈ ps, p < N_bound)
    (hw : checkWitness (n, i, ps) = true) :
    OMA.S_oeis_a339185.consecSum i n = ps.sum := by
  cases ps with
  | nil => simp [checkWitness] at hw
  | cons p0 qs =>
    unfold checkWitness at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    rcases hw with ⟨⟨hlen, hstart⟩, hchain⟩
    unfold checkStart at hstart
    simp only [Bool.and_eq_true, beq_iff_eq] at hstart
    rcases hstart with ⟨hpop, hp0_tb⟩
    have hp0_N : p0 < N_bound := hps_N p0 (List.mem_cons_self ..)
    rw [pow2_eq p0 (by unfold N_bound at hp0_N; omega)] at hpop
    have hqs_N : ∀ q ∈ qs, q < N_bound := fun q hq => hps_N q (List.mem_cons_of_mem p0 hq)
    obtain ⟨hcnt, _⟩ := prime_start p0 i hp0_N hpop hp0_tb
    unfold OMA.S_oeis_a339185.consecSum
    rw [← hlen]
    exact sum_chain i p0 qs hcnt hp0_tb hp0_N hqs_N hchain

lemma pf_len_mul_prime {p m : Nat} (hp : Nat.Prime p) (hm : m ≠ 0) :
    (p * m).primeFactorsList.length = m.primeFactorsList.length + 1 := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hperm := Nat.perm_primeFactorsList_mul hp0 hm
  rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp]
  simp [Nat.add_comm]

def allWitnesses : List (Nat × Nat × List Nat) :=
  [(3, 32, [137, 139, 149]),
   (4, 2, [5, 7, 11, 13]),
   (5, 12, [41, 43, 47, 53, 59]),
   (6, 28, [109, 113, 127, 131, 137, 139]),
   (7, 582, [4253, 4259, 4261, 4271, 4273, 4283, 4289]),
   (8, 103, [569, 571, 577, 587, 593, 599, 601, 607]),
   (9, 2573, [23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131]),
   (10, 141, [821, 823, 827, 829, 839, 853, 857, 859, 863, 877]),
   (11, 34292, [405863, 405869, 405871, 405893, 405901, 405917, 405947, 405949, 405959, 405967, 405989]),
   (12, 1120, [9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133]),
   (13, 82072, [1049173, 1049177, 1049183, 1049201, 1049219, 1049227, 1049239, 1049263, 1049281, 1049297, 1049333, 1049339, 1049387]),
   (14, 7218, [73009, 73013, 73019, 73037, 73039, 73043, 73061, 73063, 73079, 73091, 73121, 73127, 73133, 73141])]

set_option maxRecDepth 65536 in
lemma allWitnesses_ok : allWitnesses.all checkWitness = true := by rfl

lemma case_3 : ∃ i : Nat, (OMA.S_oeis_a339185.consecSum i 3).primeFactorsList.length = 3 := by
  refine ⟨32, ?_⟩
  have hmem : (3, 32, [137, 139, 149]) ∈ allWitnesses := by simp [allWitnesses]
  have hchk := List.all_eq_true.mp allWitnesses_ok (3, 32, [137, 139, 149]) hmem
  have hsum : OMA.S_oeis_a339185.consecSum 32 3 = 425 := by
    rw [consecSum_of_witness 3 32 [137, 139, 149] (by unfold N_bound; decide) hchk]
    norm_num
  have hfac : (425 : Nat) = 5 * (5 * (17 * (1))) := by norm_num
  rw [hsum, hfac]
  rw [pf_len_mul_prime (by decide : Nat.Prime 5) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 5) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 17) (by norm_num)]
  simp [Nat.primeFactorsList_one]

lemma case_4 : ∃ i : Nat, (OMA.S_oeis_a339185.consecSum i 4).primeFactorsList.length = 4 := by
  refine ⟨2, ?_⟩
  have hmem : (4, 2, [5, 7, 11, 13]) ∈ allWitnesses := by simp [allWitnesses]
  have hchk := List.all_eq_true.mp allWitnesses_ok (4, 2, [5, 7, 11, 13]) hmem
  have hsum : OMA.S_oeis_a339185.consecSum 2 4 = 36 := by
    rw [consecSum_of_witness 4 2 [5, 7, 11, 13] (by unfold N_bound; decide) hchk]
    norm_num
  have hfac : (36 : Nat) = 2 * (2 * (3 * (3 * (1)))) := by norm_num
  rw [hsum, hfac]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  simp [Nat.primeFactorsList_one]

lemma case_5 : ∃ i : Nat, (OMA.S_oeis_a339185.consecSum i 5).primeFactorsList.length = 5 := by
  refine ⟨12, ?_⟩
  have hmem : (5, 12, [41, 43, 47, 53, 59]) ∈ allWitnesses := by simp [allWitnesses]
  have hchk := List.all_eq_true.mp allWitnesses_ok (5, 12, [41, 43, 47, 53, 59]) hmem
  have hsum : OMA.S_oeis_a339185.consecSum 12 5 = 243 := by
    rw [consecSum_of_witness 5 12 [41, 43, 47, 53, 59] (by unfold N_bound; decide) hchk]
    norm_num
  have hfac : (243 : Nat) = 3 * (3 * (3 * (3 * (3 * (1))))) := by norm_num
  rw [hsum, hfac]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  simp [Nat.primeFactorsList_one]

lemma case_6 : ∃ i : Nat, (OMA.S_oeis_a339185.consecSum i 6).primeFactorsList.length = 6 := by
  refine ⟨28, ?_⟩
  have hmem : (6, 28, [109, 113, 127, 131, 137, 139]) ∈ allWitnesses := by simp [allWitnesses]
  have hchk := List.all_eq_true.mp allWitnesses_ok (6, 28, [109, 113, 127, 131, 137, 139]) hmem
  have hsum : OMA.S_oeis_a339185.consecSum 28 6 = 756 := by
    rw [consecSum_of_witness 6 28 [109, 113, 127, 131, 137, 139] (by unfold N_bound; decide) hchk]
    norm_num
  have hfac : (756 : Nat) = 2 * (2 * (3 * (3 * (3 * (7 * (1)))))) := by norm_num
  rw [hsum, hfac]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 7) (by norm_num)]
  simp [Nat.primeFactorsList_one]

lemma case_7 : ∃ i : Nat, (OMA.S_oeis_a339185.consecSum i 7).primeFactorsList.length = 7 := by
  refine ⟨582, ?_⟩
  have hmem : (7, 582, [4253, 4259, 4261, 4271, 4273, 4283, 4289]) ∈ allWitnesses := by simp [allWitnesses]
  have hchk := List.all_eq_true.mp allWitnesses_ok (7, 582, [4253, 4259, 4261, 4271, 4273, 4283, 4289]) hmem
  have hsum : OMA.S_oeis_a339185.consecSum 582 7 = 29889 := by
    rw [consecSum_of_witness 7 582 [4253, 4259, 4261, 4271, 4273, 4283, 4289] (by unfold N_bound; decide) hchk]
    norm_num
  have hfac : (29889 : Nat) = 3 * (3 * (3 * (3 * (3 * (3 * (41 * (1))))))) := by norm_num
  rw [hsum, hfac]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 41) (by norm_num)]
  simp [Nat.primeFactorsList_one]

lemma case_8 : ∃ i : Nat, (OMA.S_oeis_a339185.consecSum i 8).primeFactorsList.length = 8 := by
  refine ⟨103, ?_⟩
  have hmem : (8, 103, [569, 571, 577, 587, 593, 599, 601, 607]) ∈ allWitnesses := by simp [allWitnesses]
  have hchk := List.all_eq_true.mp allWitnesses_ok (8, 103, [569, 571, 577, 587, 593, 599, 601, 607]) hmem
  have hsum : OMA.S_oeis_a339185.consecSum 103 8 = 4704 := by
    rw [consecSum_of_witness 8 103 [569, 571, 577, 587, 593, 599, 601, 607] (by unfold N_bound; decide) hchk]
    norm_num
  have hfac : (4704 : Nat) = 2 * (2 * (2 * (2 * (2 * (3 * (7 * (7 * (1)))))))) := by norm_num
  rw [hsum, hfac]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 7) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 7) (by norm_num)]
  simp [Nat.primeFactorsList_one]

lemma case_9 : ∃ i : Nat, (OMA.S_oeis_a339185.consecSum i 9).primeFactorsList.length = 9 := by
  refine ⟨2573, ?_⟩
  have hmem : (9, 2573, [23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131]) ∈ allWitnesses := by simp [allWitnesses]
  have hchk := List.all_eq_true.mp allWitnesses_ok (9, 2573, [23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131]) hmem
  have hsum : OMA.S_oeis_a339185.consecSum 2573 9 = 207765 := by
    rw [consecSum_of_witness 9 2573 [23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131] (by unfold N_bound; decide) hchk]
    norm_num
  have hfac : (207765 : Nat) = 3 * (3 * (3 * (3 * (3 * (3 * (3 * (5 * (19 * (1))))))))) := by norm_num
  rw [hsum, hfac]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 5) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 19) (by norm_num)]
  simp [Nat.primeFactorsList_one]

lemma case_10 : ∃ i : Nat, (OMA.S_oeis_a339185.consecSum i 10).primeFactorsList.length = 10 := by
  refine ⟨141, ?_⟩
  have hmem : (10, 141, [821, 823, 827, 829, 839, 853, 857, 859, 863, 877]) ∈ allWitnesses := by simp [allWitnesses]
  have hchk := List.all_eq_true.mp allWitnesses_ok (10, 141, [821, 823, 827, 829, 839, 853, 857, 859, 863, 877]) hmem
  have hsum : OMA.S_oeis_a339185.consecSum 141 10 = 8448 := by
    rw [consecSum_of_witness 10 141 [821, 823, 827, 829, 839, 853, 857, 859, 863, 877] (by unfold N_bound; decide) hchk]
    norm_num
  have hfac : (8448 : Nat) = 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (3 * (11 * (1)))))))))) := by norm_num
  rw [hsum, hfac]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 11) (by norm_num)]
  simp [Nat.primeFactorsList_one]

lemma case_11 : ∃ i : Nat, (OMA.S_oeis_a339185.consecSum i 11).primeFactorsList.length = 11 := by
  refine ⟨34292, ?_⟩
  have hmem : (11, 34292, [405863, 405869, 405871, 405893, 405901, 405917, 405947, 405949, 405959, 405967, 405989]) ∈ allWitnesses := by simp [allWitnesses]
  have hchk := List.all_eq_true.mp allWitnesses_ok (11, 34292, [405863, 405869, 405871, 405893, 405901, 405917, 405947, 405949, 405959, 405967, 405989]) hmem
  have hsum : OMA.S_oeis_a339185.consecSum 34292 11 = 4465125 := by
    rw [consecSum_of_witness 11 34292 [405863, 405869, 405871, 405893, 405901, 405917, 405947, 405949, 405959, 405967, 405989] (by unfold N_bound; decide) hchk]
    norm_num
  have hfac : (4465125 : Nat) = 3 * (3 * (3 * (3 * (3 * (3 * (5 * (5 * (5 * (7 * (7 * (1))))))))))) := by norm_num
  rw [hsum, hfac]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 5) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 5) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 5) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 7) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 7) (by norm_num)]
  simp [Nat.primeFactorsList_one]

lemma case_12 : ∃ i : Nat, (OMA.S_oeis_a339185.consecSum i 12).primeFactorsList.length = 12 := by
  refine ⟨1120, ?_⟩
  have hmem : (12, 1120, [9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133]) ∈ allWitnesses := by simp [allWitnesses]
  have hchk := List.all_eq_true.mp allWitnesses_ok (12, 1120, [9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133]) hmem
  have hsum : OMA.S_oeis_a339185.consecSum 1120 12 = 108864 := by
    rw [consecSum_of_witness 12 1120 [9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133] (by unfold N_bound; decide) hchk]
    norm_num
  have hfac : (108864 : Nat) = 2 * (2 * (2 * (2 * (2 * (2 * (3 * (3 * (3 * (3 * (3 * (7 * (1)))))))))))) := by norm_num
  rw [hsum, hfac]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 7) (by norm_num)]
  simp [Nat.primeFactorsList_one]

lemma case_13 : ∃ i : Nat, (OMA.S_oeis_a339185.consecSum i 13).primeFactorsList.length = 13 := by
  refine ⟨82072, ?_⟩
  have hmem : (13, 82072, [1049173, 1049177, 1049183, 1049201, 1049219, 1049227, 1049239, 1049263, 1049281, 1049297, 1049333, 1049339, 1049387]) ∈ allWitnesses := by simp [allWitnesses]
  have hchk := List.all_eq_true.mp allWitnesses_ok (13, 82072, [1049173, 1049177, 1049183, 1049201, 1049219, 1049227, 1049239, 1049263, 1049281, 1049297, 1049333, 1049339, 1049387]) hmem
  have hsum : OMA.S_oeis_a339185.consecSum 82072 13 = 13640319 := by
    rw [consecSum_of_witness 13 82072 [1049173, 1049177, 1049183, 1049201, 1049219, 1049227, 1049239, 1049263, 1049281, 1049297, 1049333, 1049339, 1049387] (by unfold N_bound; decide) hchk]
    norm_num
  have hfac : (13640319 : Nat) = 3 * (3 * (3 * (3 * (3 * (3 * (3 * (3 * (3 * (3 * (3 * (7 * (11 * (1))))))))))))) := by norm_num
  rw [hsum, hfac]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 7) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 11) (by norm_num)]
  simp [Nat.primeFactorsList_one]

lemma case_14 : ∃ i : Nat, (OMA.S_oeis_a339185.consecSum i 14).primeFactorsList.length = 14 := by
  refine ⟨7218, ?_⟩
  have hmem : (14, 7218, [73009, 73013, 73019, 73037, 73039, 73043, 73061, 73063, 73079, 73091, 73121, 73127, 73133, 73141]) ∈ allWitnesses := by simp [allWitnesses]
  have hchk := List.all_eq_true.mp allWitnesses_ok (14, 7218, [73009, 73013, 73019, 73037, 73039, 73043, 73061, 73063, 73079, 73091, 73121, 73127, 73133, 73141]) hmem
  have hsum : OMA.S_oeis_a339185.consecSum 7218 14 = 1022976 := by
    rw [consecSum_of_witness 14 7218 [73009, 73013, 73019, 73037, 73039, 73043, 73061, 73063, 73079, 73091, 73121, 73127, 73133, 73141] (by unfold N_bound; decide) hchk]
    norm_num
  have hfac : (1022976 : Nat) = 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (3 * (3 * (3 * (37 * (1)))))))))))))) := by norm_num
  rw [hsum, hfac]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 2) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 3) (by norm_num)]
  rw [pf_len_mul_prime (by decide : Nat.Prime 37) (by norm_num)]
  simp [Nat.primeFactorsList_one]

end OMAH1

theorem OMA.solution : OMA.R_oeis_a339185_R1.H1 := by
  intro n hn1 hn2
  interval_cases n
  · exact OMAH1.case_3
  · exact OMAH1.case_4
  · exact OMAH1.case_5
  · exact OMAH1.case_6
  · exact OMAH1.case_7
  · exact OMAH1.case_8
  · exact OMAH1.case_9
  · exact OMAH1.case_10
  · exact OMAH1.case_11
  · exact OMAH1.case_12
  · exact OMAH1.case_13
  · exact OMAH1.case_14
