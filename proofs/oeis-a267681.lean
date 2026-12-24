import OMAStatements.S_oeis_a267681

open OMA.S_oeis_a267681

lemma pow4 (k : ℕ) : (4 : ℚ) ^ k = (2 ^ k : ℚ) ^ 2 * (5 ^ k : ℚ) ^ 0 := by
  calc _ = (((2 : ℚ) ^ 2) * (5 ^ 0)) ^ k := by norm_num
       _ = _ := by rw [mul_pow, pow_right_comm, pow_right_comm (5 : ℚ)]

lemma pow16 (k : ℕ) : (16 : ℚ) ^ k = (2 ^ k : ℚ) ^ 4 * (5 ^ k : ℚ) ^ 0 := by
  calc _ = (((2 : ℚ) ^ 4) * (5 ^ 0)) ^ k := by norm_num
       _ = _ := by rw [mul_pow, pow_right_comm, pow_right_comm (5 : ℚ)]

def blocks (w : List Bool) : ℕ → List Bool → List Bool
  | 0, tail => tail
  | k + 1, tail => w ++ blocks w k tail

lemma blocks_append (w : List Bool) (k : ℕ) (u v : List Bool) :
    blocks w k u ++ v = blocks w k (u ++ v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [blocks, List.append_assoc, ih]

def word0 (k : ℕ) : List Bool :=
  blocks [true, true] k ([true, false, true, false, true] ++ blocks [true, true] k [])

def word1 (k : ℕ) : List Bool :=
  blocks [true, true] k ([true, true, false, false, false, true, true] ++ blocks [true, true] k [])

lemma align1 (k : ℕ) (tail : List Bool) :
    blocks [true, true] (k + 2) tail =
      [true, true] ++ blocks [true, true] k ([true, true] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [true, true] ++ rest) ih

lemma align2 (k : ℕ) (tail : List Bool) :
    blocks [true, true] (k + 2) tail =
      [true, true, true, true] ++ blocks [true, true] k tail := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [true, true] ++ rest) ih

lemma scanBlock1 (k : ℕ) (tail : List Bool) :
    scan true true (blocks [true, true] k tail) =
      blocks [true, true] k (scan true true tail) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun rest => [true, true] ++ rest) ih

lemma align3 (k : ℕ) (tail : List Bool) :
    blocks [true, true] (k + 1) tail =
      [true, true] ++ blocks [true, true] k tail := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [true, true] ++ rest) ih

lemma phase0 (k : ℕ) :
    scan true true ((word0 k) ++ [true, true]) =
      word1 k := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [word0, word1, List.append_assoc, blocks_append, List.cons_append, List.nil_append]
      change scan true true (blocks [true, true] (k + 2) ([true, false, true, false, true] ++ blocks [true, true] (k + 2) ([true, true]))) = blocks [true, true] (k + 2) ([true, true, false, false, false, true, true] ++ blocks [true, true] (k + 2) [])
      conv => lhs; rw [align1]
      conv => lhs; rw [align2]
      conv => rhs; rw [align1]
      conv => rhs; rw [align1]
      simp only [List.cons_append, List.nil_append, scan, scanBlock1]
      <;> rfl

lemma phase1 (k : ℕ) :
    scan true true ((word1 k) ++ [true, true]) =
      word0 (k + 1) := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [word1, word0, List.append_assoc, blocks_append, List.cons_append, List.nil_append]
    change scan true true (blocks [true, true] (k + 1) ([true, true, false, false, false, true, true] ++ blocks [true, true] (k + 1) ([true, true]))) = blocks [true, true] (k + 2) ([true, false, true, false, true] ++ blocks [true, true] (k + 2) [])
    conv => lhs; rw [align3]
    conv => lhs; rw [align3]
    conv => rhs; rw [align1]
    conv => rhs; rw [align1]
    simp only [List.cons_append, List.nil_append, scan, scanBlock1]
    <;> rfl

lemma cycle (k : ℕ) :
    (row (2 * k + 2) = word0 k ∧ background (2 * k + 2) = true) ∧
    (row (2 * k + 3) = word1 k ∧ background (2 * k + 3) = true) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h0 : row (2 * (k + 1) + 2) = word0 (k+1) ∧ background (2 * (k + 1) + 2) = true := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega]
      exact ⟨by rw [row, ih.2.1, ih.2.2]; exact phase1 k, by rw [background, ih.2.2]; rfl⟩
    have h1 : row (2 * (k + 1) + 3) = word1 (k+1) ∧ background (2 * (k + 1) + 3) = true := by
      rw [show 2 * (k + 1) + 3 = (2 * (k + 1) + 2) + 1 by omega]
      exact ⟨by rw [row, h0.1, h0.2]; exact phase0 (k + 1), by rw [background, h0.2]; rfl⟩
    exact ⟨h0, h1⟩

def magnitude (w : List Bool) : ℚ := (2 : ℚ) ^ w.length

def encode (w : List Bool) : ℚ := (Nat.ofDigits 2 (w.map Bool.toNat).reverse : ℕ)

lemma magnitude_append (u v : List Bool) : magnitude (u ++ v) = magnitude u * magnitude v := by
  simp [magnitude, pow_add]

lemma encode_append (u v : List Bool) : encode (u ++ v) = encode u * magnitude v + encode v := by
  simp [encode, magnitude, Nat.ofDigits_append]
  ring

lemma run11 (k : ℕ) (tail : List Bool) :
    magnitude (blocks [true, true] k tail) = (4 : ℚ) ^ k * magnitude tail ∧
    encode (blocks [true, true] k tail) =
      1 * ((4 : ℚ) ^ k - 1) * magnitude tail + encode tail := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [blocks, magnitude_append, encode_append, ih.1, ih.2, pow_succ]
    have hm : magnitude [true, true] = 4 := by decide
    have he : encode [true, true] = 3 := by decide
    rw [hm, he]
    constructor <;> ring

lemma value0 (k : ℕ) : (a (2 * k + 2) : ℚ) = (-1) + (-10) * (4 : ℚ) ^ k + 32 * (16 : ℚ) ^ k := by
  change encode (row (2 * k + 2)) = _
  rw [(cycle k).1.1, word0]
  have e0 : encode [] = 0 := by decide
  have m0 : magnitude [] = 1 := by decide
  have e1 : encode [true, false, true, false, true] = 21 := by decide
  have m1 : magnitude [true, false, true, false, true] = 32 := by decide
  have z0 := fun tail => (run11 k tail).1
  have y0 := fun tail => (run11 k tail).2
  simp only [encode_append, magnitude_append, e0, m0, e1, m1, z0, y0]
  push_cast
  norm_num [pow_succ, pow_add, pow_mul]
  all_goals try simp only [pow4 k, pow16 k]
  all_goals ring

lemma value1 (k : ℕ) : (a (2 * k + 3) : ℚ) = (-1) + (-28) * (4 : ℚ) ^ k + 128 * (16 : ℚ) ^ k := by
  change encode (row (2 * k + 3)) = _
  rw [(cycle k).2.1, word1]
  have e0 : encode [] = 0 := by decide
  have m0 : magnitude [] = 1 := by decide
  have e1 : encode [true, true, false, false, false, true, true] = 99 := by decide
  have m1 : magnitude [true, true, false, false, false, true, true] = 128 := by decide
  have z0 := fun tail => (run11 k tail).1
  have y0 := fun tail => (run11 k tail).2
  simp only [encode_append, magnitude_append, e0, m0, e1, m1, z0, y0]
  push_cast
  norm_num [pow_succ, pow_add, pow_mul]
  all_goals try simp only [pow4 k, pow16 k]
  all_goals ring


lemma F (n : ℕ) (h : 1 ≤ n) : (a n : ℚ) = 2 * 4 ^ n - 3 * 2 ^ n + (-2) ^ n / 2 - 1 := by
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 1 ∨ n = 2 * k + 2 ∨ n = 2 * k + 3 := ⟨(n - 2) / 2, by omega⟩
  · norm_num [show a 1 = 0 by rfl]
  · rw [value0]; norm_num [pow_add, pow_mul]; ring
  · rw [value1]; norm_num [pow_add, pow_mul]; ring

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267681.main := by
  refine ⟨fun n hn => ?_, ?_, fun n => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    qify
    simp only [Nat.reduceSubDiff]
    rw [F (m + 5) (by omega), F (m + 4) (by omega), F (m + 2) (by omega), F (m + 1) (by omega)]
    ring
  · rw [show ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 4 * X) : ℚ⟦X⟧) = 1 - 5 * X ^ 1 + 20 * X ^ 3 - 16 * X ^ 4 by ring]
    ext n
    simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
      mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_C, coeff_one, coeff_mk]
    rcases Nat.lt_or_ge n 5 with hn | hn
    · interval_cases n <;> norm_num [F, show a 0 = 1 by rfl]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      simp
      rw [F (m + 5) (by omega), F (m + 4) (by omega), F (m + 2) (by omega), F (m + 1) (by omega)]
      ring
  · rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one]
    obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 0 ∨ n = 2 * k + 1 ∨ n = 2 * k + 2 := ⟨(n - 1) / 2, by omega⟩
    · norm_num [show a 0 = 1 by rfl]
    · rw [F (2 * k + 1) (by omega), show (2 * k + 1) % 2 = 1 by omega]
      norm_num [pow_add, pow_mul]
      ring
    · rw [F (2 * k + 2) (by omega), show (2 * k + 2) % 2 = 0 by omega]
      norm_num [pow_add, pow_mul]
      ring
