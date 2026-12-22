import OMAStatements.S_oeis_a266609

open OMA.S_oeis_a266609

lemma pow100m (k : ℕ) : (100000000 : ℚ) ^ k = (2 ^ k : ℚ) ^ 8 * (5 ^ k : ℚ) ^ 8 := by
  calc _ = (((2 : ℚ) ^ 8) * (5 ^ 8)) ^ k := by norm_num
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
  blocks [false, false, false, false, false, false, false, false] k ([false, false, false, false, false, false, false, false, true])

def word1 (k : ℕ) : List Bool :=
  blocks [true, true, true, true, true, true, true, true] k ([true, true, true, true, true, true, true, true, false, false, false])

def word2 (k : ℕ) : List Bool :=
  blocks [false, false, false, false, false, false, false, false] k ([false, false, false, false, false, false, false, false, false, false, true, false, true])

def word3 (k : ℕ) : List Bool :=
  blocks [true, true, true, true, true, true, true, true] k ([true, true, true, true, true, true, true, true, true, true, false, false, true, false, false])

lemma align1 (k : ℕ) (tail : List Bool) :
    blocks [false, false, false, false, false, false, false, false] (k + 1) tail =
      [false, false] ++ blocks [false, false, false, false, false, false, false, false] k ([false, false, false, false, false, false] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [false, false, false, false, false, false, false, false] ++ rest) ih

lemma align2 (k : ℕ) (tail : List Bool) :
    blocks [true, true, true, true, true, true, true, true] (k + 1) tail =
      [true, true] ++ blocks [true, true, true, true, true, true, true, true] k ([true, true, true, true, true, true] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [true, true, true, true, true, true, true, true] ++ rest) ih

lemma scanBlock1 (k : ℕ) (tail : List Bool) :
    scan false false (blocks [false, false, false, false, false, false, false, false] k tail) =
      blocks [true, true, true, true, true, true, true, true] k (scan false false tail) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun rest => [true, true, true, true, true, true, true, true] ++ rest) ih

lemma scanBlock2 (k : ℕ) (tail : List Bool) :
    scan true true (blocks [true, true, true, true, true, true, true, true] k tail) =
      blocks [false, false, false, false, false, false, false, false] k (scan true true tail) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun rest => [false, false, false, false, false, false, false, false] ++ rest) ih

lemma align3 (k : ℕ) (tail : List Bool) :
    blocks [false, false, false, false, false, false, false, false] (k + 2) tail =
      [false, false] ++ blocks [false, false, false, false, false, false, false, false] k ([false, false, false, false, false, false, false, false, false, false, false, false, false, false] ++ tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun rest => [false, false, false, false, false, false, false, false] ++ rest) ih

lemma phase0 (k : ℕ) :
    scan false false ((word0 k) ++ [false, false]) =
      word1 k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [word0, word1, List.append_assoc, blocks_append, List.cons_append, List.nil_append]
    change scan false false (blocks [false, false, false, false, false, false, false, false] (k + 1) ([false, false, false, false, false, false, false, false, true] ++ [false, false])) = blocks [true, true, true, true, true, true, true, true] (k + 1) ([true, true, true, true, true, true, true, true, false, false, false])
    conv => lhs; rw [align1]
    conv => rhs; rw [align2]
    simp only [List.cons_append, List.nil_append, scan, scanBlock1]
    <;> rfl

lemma phase1 (k : ℕ) :
    scan true true ((word1 k) ++ [true, true]) =
      word2 k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [word1, word2, List.append_assoc, blocks_append, List.cons_append, List.nil_append]
    change scan true true (blocks [true, true, true, true, true, true, true, true] (k + 1) ([true, true, true, true, true, true, true, true, false, false, false] ++ [true, true])) = blocks [false, false, false, false, false, false, false, false] (k + 1) ([false, false, false, false, false, false, false, false, false, false, true, false, true])
    conv => lhs; rw [align2]
    conv => rhs; rw [align1]
    simp only [List.cons_append, List.nil_append, scan, scanBlock2]
    <;> rfl

lemma phase2 (k : ℕ) :
    scan false false ((word2 k) ++ [false, false]) =
      word3 k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [word2, word3, List.append_assoc, blocks_append, List.cons_append, List.nil_append]
    change scan false false (blocks [false, false, false, false, false, false, false, false] (k + 1) ([false, false, false, false, false, false, false, false, false, false, true, false, true] ++ [false, false])) = blocks [true, true, true, true, true, true, true, true] (k + 1) ([true, true, true, true, true, true, true, true, true, true, false, false, true, false, false])
    conv => lhs; rw [align1]
    conv => rhs; rw [align2]
    simp only [List.cons_append, List.nil_append, scan, scanBlock1]
    <;> rfl

lemma phase3 (k : ℕ) :
    scan true true ((word3 k) ++ [true, true]) =
      word0 (k + 1) := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [word3, word0, List.append_assoc, blocks_append, List.cons_append, List.nil_append]
    change scan true true (blocks [true, true, true, true, true, true, true, true] (k + 1) ([true, true, true, true, true, true, true, true, true, true, false, false, true, false, false] ++ [true, true])) = blocks [false, false, false, false, false, false, false, false] (k + 2) ([false, false, false, false, false, false, false, false, true])
    conv => lhs; rw [align2]
    conv => rhs; rw [align3]
    simp only [List.cons_append, List.nil_append, scan, scanBlock2]
    <;> rfl

lemma cycle (k : ℕ) :
    (row (4 * k + 4) = word0 k ∧ background (4 * k + 4) = false) ∧
    (row (4 * k + 5) = word1 k ∧ background (4 * k + 5) = true) ∧
    (row (4 * k + 6) = word2 k ∧ background (4 * k + 6) = false) ∧
    (row (4 * k + 7) = word3 k ∧ background (4 * k + 7) = true) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h0 : row (4 * (k + 1) + 4) = word0 (k+1) ∧ background (4 * (k + 1) + 4) = false := by
      rw [show 4 * (k + 1) + 4 = (4 * k + 7) + 1 by omega]
      exact ⟨by rw [row, ih.2.2.2.1, ih.2.2.2.2]; exact phase3 k, by rw [background, ih.2.2.2.2]; rfl⟩
    have h1 : row (4 * (k + 1) + 5) = word1 (k+1) ∧ background (4 * (k + 1) + 5) = true := by
      rw [show 4 * (k + 1) + 5 = (4 * (k + 1) + 4) + 1 by omega]
      exact ⟨by rw [row, h0.1, h0.2]; exact phase0 (k + 1), by rw [background, h0.2]; rfl⟩
    have h2 : row (4 * (k + 1) + 6) = word2 (k+1) ∧ background (4 * (k + 1) + 6) = false := by
      rw [show 4 * (k + 1) + 6 = (4 * (k + 1) + 5) + 1 by omega]
      exact ⟨by rw [row, h1.1, h1.2]; exact phase1 (k + 1), by rw [background, h1.2]; rfl⟩
    have h3 : row (4 * (k + 1) + 7) = word3 (k+1) ∧ background (4 * (k + 1) + 7) = true := by
      rw [show 4 * (k + 1) + 7 = (4 * (k + 1) + 6) + 1 by omega]
      exact ⟨by rw [row, h2.1, h2.2]; exact phase2 (k + 1), by rw [background, h2.2]; rfl⟩
    exact ⟨h0, h1, h2, h3⟩

def magnitude (w : List Bool) : ℚ := (10 : ℚ) ^ w.length

def encode (w : List Bool) : ℚ := (Nat.ofDigits 10 (w.map Bool.toNat).reverse : ℕ)

lemma magnitude_append (u v : List Bool) : magnitude (u ++ v) = magnitude u * magnitude v := by
  simp [magnitude, pow_add]

lemma encode_append (u v : List Bool) : encode (u ++ v) = encode u * magnitude v + encode v := by
  simp [encode, magnitude, Nat.ofDigits_append]
  ring

lemma run00000000 (k : ℕ) (tail : List Bool) :
    magnitude (blocks [false, false, false, false, false, false, false, false] k tail) = (100000000 : ℚ) ^ k * magnitude tail ∧
    encode (blocks [false, false, false, false, false, false, false, false] k tail) =
      0 * ((100000000 : ℚ) ^ k - 1) * magnitude tail + encode tail := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [blocks, magnitude_append, encode_append, ih.1, ih.2, pow_succ]
    have hm : magnitude [false, false, false, false, false, false, false, false] = 100000000 := by decide
    have he : encode [false, false, false, false, false, false, false, false] = 0 := by decide
    rw [hm, he]
    constructor <;> ring

lemma run11111111 (k : ℕ) (tail : List Bool) :
    magnitude (blocks [true, true, true, true, true, true, true, true] k tail) = (100000000 : ℚ) ^ k * magnitude tail ∧
    encode (blocks [true, true, true, true, true, true, true, true] k tail) =
      (1 / 9) * ((100000000 : ℚ) ^ k - 1) * magnitude tail + encode tail := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [blocks, magnitude_append, encode_append, ih.1, ih.2, pow_succ]
    have hm : magnitude [true, true, true, true, true, true, true, true] = 100000000 := by decide
    have he : encode [true, true, true, true, true, true, true, true] = 11111111 := by decide
    rw [hm, he]
    constructor <;> ring

lemma value0 (k : ℕ) : (a (4 * k + 4) : ℚ) = 1 := by
  change encode (row (4 * k + 4)) = _
  rw [(cycle k).1.1, word0]
  have e0 : encode [] = 0 := by decide
  have m0 : magnitude [] = 1 := by decide
  have e1 : encode [false, false, false, false, false, false, false, false, true] = 1 := by decide
  have m1 : magnitude [false, false, false, false, false, false, false, false, true] = 1000000000 := by decide
  have z0 := fun tail => (run00000000 k tail).1
  have y0 := fun tail => (run00000000 k tail).2
  simp only [encode_append, magnitude_append, e0, m0, e1, m1, z0, y0]
  push_cast
  norm_num [pow_succ, pow_add, pow_mul]
  all_goals try simp only [pow100m k]
  all_goals ring

lemma value1 (k : ℕ) : (a (4 * k + 5) : ℚ) = (-1000 / 9) + (100000000000 / 9) * (100000000 : ℚ) ^ k := by
  change encode (row (4 * k + 5)) = _
  rw [(cycle k).2.1.1, word1]
  have e0 : encode [] = 0 := by decide
  have m0 : magnitude [] = 1 := by decide
  have e1 : encode [true, true, true, true, true, true, true, true, false, false, false] = 11111111000 := by decide
  have m1 : magnitude [true, true, true, true, true, true, true, true, false, false, false] = 100000000000 := by decide
  have z0 := fun tail => (run11111111 k tail).1
  have y0 := fun tail => (run11111111 k tail).2
  simp only [encode_append, magnitude_append, e0, m0, e1, m1, z0, y0]
  push_cast
  norm_num [pow_succ, pow_add, pow_mul]
  all_goals try simp only [pow100m k]
  all_goals ring

lemma value2 (k : ℕ) : (a (4 * k + 6) : ℚ) = 101 := by
  change encode (row (4 * k + 6)) = _
  rw [(cycle k).2.2.1.1, word2]
  have e0 : encode [] = 0 := by decide
  have m0 : magnitude [] = 1 := by decide
  have e1 : encode [false, false, false, false, false, false, false, false, false, false, true, false, true] = 101 := by decide
  have m1 : magnitude [false, false, false, false, false, false, false, false, false, false, true, false, true] = 10000000000000 := by decide
  have z0 := fun tail => (run00000000 k tail).1
  have y0 := fun tail => (run00000000 k tail).2
  simp only [encode_append, magnitude_append, e0, m0, e1, m1, z0, y0]
  push_cast
  norm_num [pow_succ, pow_add, pow_mul]
  all_goals try simp only [pow100m k]
  all_goals ring

lemma value3 (k : ℕ) : (a (4 * k + 7) : ℚ) = (-99100 / 9) + (1000000000000000 / 9) * (100000000 : ℚ) ^ k := by
  change encode (row (4 * k + 7)) = _
  rw [(cycle k).2.2.2.1, word3]
  have e0 : encode [] = 0 := by decide
  have m0 : magnitude [] = 1 := by decide
  have e1 : encode [true, true, true, true, true, true, true, true, true, true, false, false, true, false, false] = 111111111100100 := by decide
  have m1 : magnitude [true, true, true, true, true, true, true, true, true, true, false, false, true, false, false] = 1000000000000000 := by decide
  have z0 := fun tail => (run11111111 k tail).1
  have y0 := fun tail => (run11111111 k tail).2
  simp only [encode_append, magnitude_append, e0, m0, e1, m1, z0, y0]
  push_cast
  norm_num [pow_succ, pow_add, pow_mul]
  all_goals try simp only [pow100m k]
  all_goals ring


lemma initial0 : a 0 = 1 := by rfl
lemma initial1 : a 1 = 0 := by rfl
lemma initial2 : a 2 = 101 := by rfl
lemma initial3 : a 3 = 1100100 := by rfl
lemma initial4 : a 4 = 1 := by rfl
lemma initial5 : a 5 = 11111111000 := by rfl
lemma A (k : ℕ) : (a (4 * k) : ℚ) = 1 ∧ (a (4 * k + 1) : ℚ) = 1000 * (100000000 ^ k - 1) / 9 ∧
    (a (4 * k + 2) : ℚ) = 101 ∧ (a (4 * k + 3) : ℚ) = (10000000 * 100000000 ^ k - 99100) / 9 := by
  rcases k with _ | k
  · norm_num [initial0, initial1, initial2, initial3]
  · rw [show 4 * (k + 1) = 4 * k + 4 by ring, value0, show 4 * k + 4 + 1 = 4 * k + 5 by ring, value1,
      show 4 * k + 4 + 2 = 4 * k + 6 by ring, value2, show 4 * k + 4 + 3 = 4 * k + 7 by ring, value3]
    exact ⟨rfl, by ring, rfl, by ring⟩

lemma claim1 : ∀ n : ℕ, 5 < n → (a n : ℤ) = 10000 * (a (n - 2) : ℤ) + (a (n - 4) : ℤ) - 10000 * (a (n - 6) : ℤ) := by
  intro n hn
  qify
  obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k, n = 4 * k + 6 ∨ n = 4 * k + 7 ∨ n = 4 * k + 8 ∨ n = 4 * k + 9 :=
    ⟨(n - 6) / 4, by omega⟩
  all_goals
    obtain ⟨_, _, _, _⟩ := A k; obtain ⟨_, _, _, _⟩ := A (k + 1); obtain ⟨_, _, _, _⟩ := A (k + 2)
    simp only [Nat.reduceSubDiff]
    ring_nf at *
    linarith

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266609.main := by
  refine ⟨claim1, ?_, fun n hn => ?_, fun n hn => ?_⟩
  · rw [show ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X) * (1 + X ^ 2) : ℚ⟦X⟧) = 1 - 10000 * X ^ 2 - X ^ 4 + 10000 * X ^ 6 by ring]
    ext n
    simp [mul_sub, mul_add, ← map_ofNat (C (R := ℚ)), coeff_C_mul, mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X, coeff_C]
    rcases Nat.lt_or_ge n 6 with hn | hn
    · interval_cases n <;> norm_num [initial0, initial1, initial2, initial3, initial4, initial5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have h := claim1 (m + 6) (by omega)
      simp only [Nat.reduceSubDiff, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte] at h ⊢
      qify at h
      linear_combination h
  · rw [(Int.floor_eq_iff (z := a n + 10675 * 0 ^ ((n + 1) % 4))).2 ⟨?_, ?_⟩]
    · push_cast; ring
    all_goals
      obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 4 * k + 1 ∨ n = 4 * k + 3 := by obtain ⟨j, rfl⟩ := hn; exact ⟨j / 2, by omega⟩
      all_goals norm_num [(A k).2.1, (A k).2.2.2, pow_add, pow_mul, Nat.add_mod]; linarith
  · obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 4 * k ∨ n = 4 * k + 2 := by obtain ⟨j, rfl⟩ := hn; exact ⟨j / 2, by omega⟩
    all_goals norm_num [(A k).1, (A k).2.2.1, Nat.add_mod]
