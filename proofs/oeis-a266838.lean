import OMAStatements.S_oeis_a266838

open OMA.S_oeis_a266838

lemma pow1000 (k : ℕ) : (1000 : ℚ) ^ k = (2 ^ k : ℚ) ^ 3 * (5 ^ k : ℚ) ^ 3 := by
  calc _ = (((2 : ℚ) ^ 3) * (5 ^ 3)) ^ k := by norm_num
       _ = _ := by rw [mul_pow, pow_right_comm, pow_right_comm (5 : ℚ)]

lemma pow10000 (k : ℕ) : (10000 : ℚ) ^ k = (2 ^ k : ℚ) ^ 4 * (5 ^ k : ℚ) ^ 4 := by
  calc _ = (((2 : ℚ) ^ 4) * (5 ^ 4)) ^ k := by norm_num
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
  blocks [false] k ([false, false, true, false, true, true, true, false, false] ++ blocks [false, false, false] k [])

def word1 (k : ℕ) : List Bool :=
  blocks [true] k ([true, true, true, false, false, false, false, true, false, true, true] ++ blocks [true, true, true] k [])

lemma align1 (k : ℕ) (tail : List Bool) :
    blocks [false] (k + 2) tail =
      [false, false] ++ blocks [false] k tail := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [false] ++ rest) ih

lemma align2 (k : ℕ) (tail : List Bool) :
    blocks [false, false, false] (k + 2) tail =
      [false, false, false, false] ++ blocks [false, false, false] k ([false, false] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [false, false, false] ++ rest) ih

lemma align3 (k : ℕ) (tail : List Bool) :
    blocks [true] (k + 2) tail =
      [true, true] ++ blocks [true] k tail := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [true] ++ rest) ih

lemma align4 (k : ℕ) (tail : List Bool) :
    blocks [true, true, true] (k + 2) tail =
      [true, true] ++ blocks [true, true, true] k ([true, true, true, true] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [true, true, true] ++ rest) ih

lemma scanBlock1 (k : ℕ) (tail : List Bool) :
    scan false false (blocks [false] k tail) =
      blocks [true] k (scan false false tail) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun rest => [true] ++ rest) ih

lemma scanBlock2 (k : ℕ) (tail : List Bool) :
    scan false false (blocks [false, false, false] k tail) =
      blocks [true, true, true] k (scan false false tail) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun rest => [true, true, true] ++ rest) ih

lemma align5 (k : ℕ) (tail : List Bool) :
    blocks [false] (k + 3) tail =
      [false, false] ++ blocks [false] k ([false] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [false] ++ rest) ih

lemma align6 (k : ℕ) (tail : List Bool) :
    blocks [false, false, false] (k + 3) tail =
      [false, false, false] ++ blocks [false, false, false] k ([false, false, false, false, false, false] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [false, false, false] ++ rest) ih

lemma scanBlock3 (k : ℕ) (tail : List Bool) :
    scan true true (blocks [true] k tail) =
      blocks [false] k (scan true true tail) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun rest => [false] ++ rest) ih

lemma scanBlock4 (k : ℕ) (tail : List Bool) :
    scan true true (blocks [true, true, true] k tail) =
      blocks [false, false, false] k (scan true true tail) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun rest => [false, false, false] ++ rest) ih

lemma phase0 (k : ℕ) :
    scan false false ((word0 k) ++ [false, false]) =
      word1 k := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [word0, word1, blocks_append, List.cons_append, List.nil_append]
      change scan false false (blocks [false] (k + 2) ([false, false, true, false, true, true, true, false, false] ++ blocks [false, false, false] (k + 2) ([false, false]))) = blocks [true] (k + 2) ([true, true, true, false, false, false, false, true, false, true, true] ++ blocks [true, true, true] (k + 2) [])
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
      change scan true true (blocks [true] (k + 2) ([true, true, true, false, false, false, false, true, false, true, true] ++ blocks [true, true, true] (k + 2) ([true, true]))) = blocks [false] (k + 3) ([false, false, true, false, true, true, true, false, false] ++ blocks [false, false, false] (k + 3) [])
      conv => lhs; rw [align3]
      conv => lhs; rw [align4]
      conv => rhs; rw [align5]
      conv => rhs; rw [align6]
      simp only [List.cons_append, List.nil_append, scan, scanBlock3, scanBlock4]
      <;> rfl

lemma cycle (k : ℕ) :
    (row (2 * k + 4) = word0 k ∧ background (2 * k + 4) = false) ∧
    (row (2 * k + 5) = word1 k ∧ background (2 * k + 5) = true) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h0 : row (2 * (k + 1) + 4) = word0 (k+1) ∧ background (2 * (k + 1) + 4) = false := by
      rw [show 2 * (k + 1) + 4 = (2 * k + 5) + 1 by omega]
      exact ⟨by rw [row, ih.2.1, ih.2.2]; exact phase1 k, by rw [background, ih.2.2]; rfl⟩
    have h1 : row (2 * (k + 1) + 5) = word1 (k+1) ∧ background (2 * (k + 1) + 5) = true := by
      rw [show 2 * (k + 1) + 5 = (2 * (k + 1) + 4) + 1 by omega]
      exact ⟨by rw [row, h0.1, h0.2]; exact phase0 (k + 1), by rw [background, h0.2]; rfl⟩
    exact ⟨h0, h1⟩

def magnitude (w : List Bool) : ℚ := (10 : ℚ) ^ w.length

def encode (w : List Bool) : ℚ := (Nat.ofDigits 10 (w.map Bool.toNat).reverse : ℕ)

lemma magnitude_append (u v : List Bool) : magnitude (u ++ v) = magnitude u * magnitude v := by
  simp [magnitude, pow_add]

lemma encode_append (u v : List Bool) : encode (u ++ v) = encode u * magnitude v + encode v := by
  simp [encode, magnitude, Nat.ofDigits_append]
  ring

lemma run0 (k : ℕ) (tail : List Bool) :
    magnitude (blocks [false] k tail) = (10 : ℚ) ^ k * magnitude tail ∧
    encode (blocks [false] k tail) =
      0 * ((10 : ℚ) ^ k - 1) * magnitude tail + encode tail := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [blocks, magnitude_append, encode_append, ih.1, ih.2, pow_succ]
    have hm : magnitude [false] = 10 := by decide
    have he : encode [false] = 0 := by decide
    rw [hm, he]
    constructor <;> ring

lemma run000 (k : ℕ) (tail : List Bool) :
    magnitude (blocks [false, false, false] k tail) = (1000 : ℚ) ^ k * magnitude tail ∧
    encode (blocks [false, false, false] k tail) =
      0 * ((1000 : ℚ) ^ k - 1) * magnitude tail + encode tail := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [blocks, magnitude_append, encode_append, ih.1, ih.2, pow_succ]
    have hm : magnitude [false, false, false] = 1000 := by decide
    have he : encode [false, false, false] = 0 := by decide
    rw [hm, he]
    constructor <;> ring

lemma run1 (k : ℕ) (tail : List Bool) :
    magnitude (blocks [true] k tail) = (10 : ℚ) ^ k * magnitude tail ∧
    encode (blocks [true] k tail) =
      (1 / 9) * ((10 : ℚ) ^ k - 1) * magnitude tail + encode tail := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [blocks, magnitude_append, encode_append, ih.1, ih.2, pow_succ]
    have hm : magnitude [true] = 10 := by decide
    have he : encode [true] = 1 := by decide
    rw [hm, he]
    constructor <;> ring

lemma run111 (k : ℕ) (tail : List Bool) :
    magnitude (blocks [true, true, true] k tail) = (1000 : ℚ) ^ k * magnitude tail ∧
    encode (blocks [true, true, true] k tail) =
      (1 / 9) * ((1000 : ℚ) ^ k - 1) * magnitude tail + encode tail := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [blocks, magnitude_append, encode_append, ih.1, ih.2, pow_succ]
    have hm : magnitude [true, true, true] = 1000 := by decide
    have he : encode [true, true, true] = 111 := by decide
    rw [hm, he]
    constructor <;> ring

lemma value0 (k : ℕ) : (a (2 * k + 4) : ℚ) = 1011100 * (1000 : ℚ) ^ k := by
  change encode (row (2 * k + 4)) = _
  rw [(cycle k).1.1, word0]
  have e0 : encode [] = 0 := by decide
  have m0 : magnitude [] = 1 := by decide
  have e1 : encode [false, false, true, false, true, true, true, false, false] = 1011100 := by decide
  have m1 : magnitude [false, false, true, false, true, true, true, false, false] = 1000000000 := by decide
  have z0 := fun tail => (run0 k tail).1
  have y0 := fun tail => (run0 k tail).2
  have z1 := fun tail => (run000 k tail).1
  have y1 := fun tail => (run000 k tail).2
  simp only [encode_append, magnitude_append, e0, m0, e1, m1, y0, z1, y1]
  have p10 : (10 : ℚ) ^ k = (2 ^ k : ℚ) ^ 1 * (5 ^ k : ℚ) ^ 1 := by
    calc _ = (((2 : ℚ) ^ 1) * (5 ^ 1)) ^ k := by norm_num
         _ = _ := by rw [mul_pow, pow_right_comm, pow_right_comm (5 : ℚ)]
  norm_num [pow_succ, pow_add, pow_mul]

lemma value1 (k : ℕ) : (a (2 * k + 5) : ℚ) = (-1 / 9) + (-11110100) * (1000 : ℚ) ^ k + (100000000000 / 9) * (10000 : ℚ) ^ k := by
  change encode (row (2 * k + 5)) = _
  rw [(cycle k).2.1, word1]
  have e0 : encode [] = 0 := by decide
  have m0 : magnitude [] = 1 := by decide
  have e1 : encode [true, true, true, false, false, false, false, true, false, true, true] = 11100001011 := by decide
  have m1 : magnitude [true, true, true, false, false, false, false, true, false, true, true] = 100000000000 := by decide
  have z0 := fun tail => (run1 k tail).1
  have y0 := fun tail => (run1 k tail).2
  have z1 := fun tail => (run111 k tail).1
  have y1 := fun tail => (run111 k tail).2
  simp only [encode_append, magnitude_append, e0, m0, e1, m1, y0, z1, y1]
  have p10 : (10 : ℚ) ^ k = (2 ^ k : ℚ) ^ 1 * (5 ^ k : ℚ) ^ 1 := by
    calc _ = (((2 : ℚ) ^ 1) * (5 ^ 1)) ^ k := by norm_num
         _ = _ := by rw [mul_pow, pow_right_comm, pow_right_comm (5 : ℚ)]
  norm_num [pow_succ, pow_add, pow_mul]
  all_goals try simp only [p10, pow1000 k, pow10000 k]
  all_goals ring


lemma initial0 : a 0 = 1 := by rfl
lemma initial1 : a 1 = 100 := by rfl
lemma initial2 : a 2 = 1010 := by rfl
lemma initial3 : a 3 = 1100001 := by rfl
lemma initial4 : a 4 = 1011100 := by rfl
lemma initial5 : a 5 = 11100001011 := by rfl
lemma initial6 : a 6 = 1011100000 := by rfl
lemma initial7 : a 7 = 111100001011111 := by rfl
lemma initial8 : a 8 = 1011100000000 := by rfl
lemma initial9 : a 9 = 1111100001011111111 := by rfl

lemma claim1 : ∀ n : ℕ, 9 < n → (a n : ℤ) = 11001 * (a (n - 2) : ℤ) - 10011000 * (a (n - 4) : ℤ) + 10000000 * (a (n - 6) : ℤ) := by
  intro n hn
  qify
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 10 ∨ n = 2 * k + 11 := ⟨(n - 10) / 2, by omega⟩
  · have := value0 k; have := value0 (k + 1); have := value0 (k + 2); have := value0 (k + 3)
    simp only [Nat.reduceSubDiff]; ring_nf at *; linarith
  · have := value1 k; have := value1 (k + 1); have := value1 (k + 2); have := value1 (k + 3)
    simp only [Nat.reduceSubDiff]; ring_nf at *; linarith

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266838.main := by
  refine ⟨claim1, ?_, ?_, ?_⟩
  · rw [show ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X) * (1 - 1000 * X ^ 2) : ℚ⟦X⟧) = 1 - 11001 * X ^ 2 + 10011000 * X ^ 4 - 10000000 * X ^ 6 by ring]
    ext n
    simp [mul_sub, mul_add, ← map_ofNat (C (R := ℚ)), coeff_C_mul, mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X, coeff_C]
    rcases Nat.lt_or_ge n 10 with hn | hn
    · interval_cases n <;> norm_num [initial0, initial1, initial2, initial3, initial4, initial5, initial6, initial7, initial8, initial9]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      have h := claim1 (m + 10) (by omega)
      simp only [Nat.reduceSubDiff, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte] at h ⊢
      qify at h
      linear_combination h
  · rintro n hn ⟨j, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have : ⌊((2 * k + 5 : ℕ) : ℚ) / 2⌋ = ((k + 2 : ℕ) : ℤ) := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [show 2 * (k + 2) + 1 = 2 * k + 5 by ring, value1, this, Int.toNat_natCast]
    norm_num [pow_add, pow_mul]
    ring
  · rintro n hn ⟨j, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    rw [show k + 2 + (k + 2) = 2 * k + 4 by ring, value0, show (2 * k + 4) / 2 = k + 2 by omega]
    ring
