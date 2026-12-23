import OMAStatements.S_oeis_a267678

open OMA.S_oeis_a267678

def blocks (w : List Bool) : ℕ → List Bool → List Bool
  | 0, tail => tail
  | k + 1, tail => w ++ blocks w k tail

lemma blocks_append (w : List Bool) (k : ℕ) (u v : List Bool) :
    blocks w k u ++ v = blocks w k (u ++ v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [blocks, List.append_assoc, ih]

def word0 (k : ℕ) : List Bool :=
  blocks [true, true] k (blocks [true, false] k ([true, false, true, false, false]))

def word1 (k : ℕ) : List Bool :=
  [true] ++ blocks [true, true] k (blocks [true, false] k ([true, false, true, false, false, false]))

lemma align1 (k : ℕ) (tail : List Bool) :
    blocks [true, true] (k + 2) tail =
      [true, true, true] ++ blocks [true, true] k ([true] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [true, true] ++ rest) ih

lemma align2 (k : ℕ) (tail : List Bool) :
    blocks [true, false] (k + 2) tail =
      [true, false, true] ++ blocks [false, true] k ([false] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [true, false] ++ rest) ih

lemma align3 (k : ℕ) (tail : List Bool) :
    blocks [true, true] (k + 2) tail =
      [true, true] ++ blocks [true, true] k ([true, true] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [true, true] ++ rest) ih

lemma align4 (k : ℕ) (tail : List Bool) :
    blocks [true, false] (k + 2) tail =
      [true, false] ++ blocks [true, false] k ([true, false] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [true, false] ++ rest) ih

lemma scanBlock1 (k : ℕ) (tail : List Bool) :
    scan true true (blocks [true, true] k tail) =
      blocks [true, true] k (scan true true tail) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun rest => [true, true] ++ rest) ih

lemma scanBlock2 (k : ℕ) (tail : List Bool) :
    scan false true (blocks [false, true] k tail) =
      blocks [true, false] k (scan false true tail) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun rest => [true, false] ++ rest) ih

lemma align5 (k : ℕ) (tail : List Bool) :
    blocks [true, true] (k + 3) tail =
      [true, true, true] ++ blocks [true, true] k ([true, true, true] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [true, true] ++ rest) ih

lemma align6 (k : ℕ) (tail : List Bool) :
    blocks [true, false] (k + 3) tail =
      [true, false] ++ blocks [true, false] k ([true, false, true, false] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [true, false] ++ rest) ih

lemma phase0 (k : ℕ) :
    scan true true ((word0 k) ++ [true, true]) =
      word1 k := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [word0, word1, blocks_append, List.cons_append, List.nil_append]
      change scan true true (blocks [true, true] (k + 2) (blocks [true, false] (k + 2) ([true, false, true, false, false] ++ [true, true]))) = [true] ++ blocks [true, true] (k + 2) (blocks [true, false] (k + 2) ([true, false, true, false, false, false]))
      conv => lhs; rw [align1]
      conv => lhs; rw [align2]
      conv => rhs; rw [align3]
      conv => rhs; rw [align4]
      simp only [List.cons_append, List.nil_append, scan, scanBlock1, scanBlock2]
      <;> rfl

lemma phase1 (k : ℕ) :
    scan true true ((word1 k) ++ [true, true]) =
      word0 (k + 1) := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [word1, word0, blocks_append, List.cons_append, List.nil_append]
      change scan true true ([true] ++ blocks [true, true] (k + 2) (blocks [true, false] (k + 2) ([true, false, true, false, false, false] ++ [true, true]))) = blocks [true, true] (k + 3) (blocks [true, false] (k + 3) ([true, false, true, false, false]))
      conv => lhs; rw [align3]
      conv => lhs; rw [align2]
      conv => rhs; rw [align5]
      conv => rhs; rw [align6]
      simp only [List.cons_append, List.nil_append, scan, scanBlock1, scanBlock2]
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

lemma run10 (k : ℕ) (tail : List Bool) :
    magnitude (blocks [true, false] k tail) = (4 : ℚ) ^ k * magnitude tail ∧
    encode (blocks [true, false] k tail) =
      (2 / 3) * ((4 : ℚ) ^ k - 1) * magnitude tail + encode tail := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [blocks, magnitude_append, encode_append, ih.1, ih.2, pow_succ]
    have hm : magnitude [true, false] = 4 := by decide
    have he : encode [true, false] = 2 := by decide
    rw [hm, he]
    constructor <;> ring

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

lemma pow16sq (n : ℕ) : (16 : ℚ) ^ n = ((4 : ℚ) ^ n) ^ 2 := by
  calc (16 : ℚ) ^ n = ((4 : ℚ) ^ 2) ^ n := by norm_num
  _ = (4 : ℚ) ^ (2 * n) := by rw [pow_mul]
  _ = (4 : ℚ) ^ (n * 2) := by rw [Nat.mul_comm]
  _ = ((4 : ℚ) ^ n) ^ 2 := by rw [← pow_mul]

lemma value0 (k : ℕ) : (a (2 * k + 2) : ℚ) = (-4 / 3) + (-32 / 3) * (4 : ℚ) ^ k + 32 * (16 : ℚ) ^ k := by
  change encode (row (2 * k + 2)) = _
  rw [(cycle k).1.1, word0]
  have e0 : encode [] = 0 := by decide
  have m0 : magnitude [] = 1 := by decide
  have e1 : encode [true, false, true, false, false] = 20 := by decide
  have m1 : magnitude [true, false, true, false, false] = 32 := by decide
  have z0 := fun tail => (run10 k tail).1
  have y0 := fun tail => (run10 k tail).2
  have z1 := fun tail => (run11 k tail).1
  have y1 := fun tail => (run11 k tail).2
  simp only [e1, m1, z0, y0, y1]
  simp only [pow_succ, pow16sq]
  ring

lemma value1 (k : ℕ) : (a (2 * k + 3) : ℚ) = (-8 / 3) + (-64 / 3) * (4 : ℚ) ^ k + 128 * (16 : ℚ) ^ k := by
  change encode (row (2 * k + 3)) = _
  rw [(cycle k).2.1, word1]
  have e0 : encode [] = 0 := by decide
  have m0 : magnitude [] = 1 := by decide
  have e1 : encode [true] = 1 := by decide
  have m1 : magnitude [true] = 2 := by decide
  have e2 : encode [true, false, true, false, false, false] = 40 := by decide
  have m2 : magnitude [true, false, true, false, false, false] = 64 := by decide
  have z0 := fun tail => (run10 k tail).1
  have y0 := fun tail => (run10 k tail).2
  have z1 := fun tail => (run11 k tail).1
  have y1 := fun tail => (run11 k tail).2
  simp only [encode_append, e1, e2, m2, z0, y0, z1, y1]
  simp only [pow_succ, pow16sq]
  ring


lemma F (n : ℕ) (h : 1 < n) : (a n : ℚ) = 2 * (-3 + (-1) ^ n - 2 ^ (2 + n) + 3 * 4 ^ n) / 3 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 2 ∨ n = 2 * k + 3 := ⟨(n - 2) / 2, by omega⟩
  · rw [value0]; norm_num [pow_add, pow_mul]; ring
  · rw [value1]; norm_num [pow_add, pow_mul]; ring

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267678.main := by
  refine ⟨fun n hn => ?_, ?_, F, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    qify
    simp only [Nat.reduceSubDiff]
    rw [F (m + 6) (by omega), F (m + 5) (by omega), F (m + 4) (by omega), F (m + 3) (by omega), F (m + 2) (by omega)]
    ring
  · rw [show ((1 - X) * (1 + X) * (1 - 2 * X) * (1 - 4 * X) : ℚ⟦X⟧) = 1 - 6 * X ^ 1 + 7 * X ^ 2 + 6 * X ^ 3 - 8 * X ^ 4 by ring]
    ext n
    simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
      mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_C, coeff_one, coeff_mk]
    rcases Nat.lt_or_ge n 6 with hn | hn
    · interval_cases n <;> norm_num [F, show a 0 = 1 by rfl, show a 1 = 2 by rfl]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      simp
      rw [F (m + 6) (by omega), F (m + 5) (by omega), F (m + 4) (by omega), F (m + 3) (by omega), F (m + 2) (by omega)]
      ring
  · rw [(Int.floor_eq_iff (z := a n + 2 ^ (n % 2))).2 ⟨?_, ?_⟩]
    · push_cast; ring
    all_goals
      obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 2 ∨ n = 2 * k + 3 := ⟨(n - 2) / 2, by omega⟩
      all_goals norm_num [value0, value1, pow_add, pow_mul, Nat.add_mod]; linarith
