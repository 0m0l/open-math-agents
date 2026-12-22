import OMAReductions.R_oeis_a178307_R1_H1_R1

/-!
Digit weights of powers of 1 + 2^a (2^r - 1).
The calculation goes from high to low exponents. A negative coefficient
borrows a unit from the next block. In a block of width d its low part
is thus the complement of a small number in d bits. Short gaps are
handled by exact division. The exponents of all blocks remain symbolic.
The concatenation and Mersenne lemmas are due to @DevinWatson (A178307 R1).
-/

open OMA.R_oeis_a178307_R1.InfFam

/- A bounded digit sum for the small coefficients and the eight numerical
cases. This lets the kernel evaluate using only natural number arithmetic. -/
private def bitSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + bitSum k (n / 2)

private theorem bitSum_eq (k n : ℕ) (hn : n < 2 ^ k) :
    (Nat.digits 2 n).sum = bitSum k n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    decide
  | succ k ih =>
    rw [pow_succ] at hn
    have h := digits_sum_concat 1 (n % 2) (n / 2) (by omega)
    rw [pow_one, Nat.mod_add_div, ih (n / 2) (by omega)] at h
    rw [h, bitSum]
    have hbit : (Nat.digits 2 (n % 2)).sum = n % 2 := by
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with he | he <;> rw [he] <;> decide
    rw [hbit]

private theorem bitSum_cert {n k w : ℕ} (hn : n < 2 ^ k) (hw : bitSum k n = w) :
    (Nat.digits 2 n).sum = w := (bitSum_eq k n hn).trans hw

private theorem bitSum_even {n k : ℕ} (hn : n < 2 ^ k) (hw : bitSum k n % 2 = 0) :
    Even (Nat.digits 2 n).sum := by
  rw [Nat.even_iff, bitSum_eq k n hn]
  exact hw

private theorem complementary (d c : ℕ) (h : c < 2 ^ d) :
    (Nat.digits 2 (2 ^ d - 1 - c)).sum + (Nat.digits 2 c).sum = d := by
  induction d generalizing c with
  | zero =>
    have : c = 0 := by simpa using h
    subst c
    decide
  | succ d ih =>
    rw [pow_succ] at h ⊢
    have hc : c / 2 < 2 ^ d := by omega
    have he : 2 ^ d * 2 - 1 - c =
        (1 - c % 2) + 2 ^ 1 * (2 ^ d - 1 - c / 2) := by omega
    have he' : (Nat.digits 2 c).sum =
        (Nat.digits 2 (c % 2)).sum + (Nat.digits 2 (c / 2)).sum := by
      simpa only [pow_one, Nat.mod_add_div] using
        digits_sum_concat 1 (c % 2) (c / 2) (by omega)
    rw [he, digits_sum_concat 1 _ _ (by omega), he']
    have hv := ih _ hc
    rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with hz | hz <;>
      rw [hz] <;> norm_num [show (Nat.digits 2 1).sum = 1 by decide] <;> omega

private def Block (e : ℕ) (z : ℤ) (w : ℤ) : Prop :=
  ∃ n : ℕ, z = (2 : ℤ) ^ e * n ∧ ((Nat.digits 2 n).sum : ℤ) = w

private theorem bTop (e c v : ℕ) (hv : (Nat.digits 2 c).sum = v) :
    Block e ((c : ℤ) * 2 ^ e) v := ⟨c, mul_comm _ _, by rw [hv]⟩

private theorem bJoin {E : ℕ} {w z : ℤ} (h : Block E z w)
    (e : ℕ) (he : e ≤ E) (x : ℕ) (hx : x < 2 ^ (E-e)) :
    Block e ((x : ℤ) * 2 ^ e + z) ((Nat.digits 2 x).sum + w) := by
  obtain ⟨n, rfl, hn⟩ := h
  refine ⟨x + 2 ^ (E-e) * n, ?_, ?_⟩
  · have hp : (2 : ℤ)^E = 2^e * 2^(E-e) := by rw [← pow_add, Nat.add_sub_of_le he]
    push_cast
    rw [hp]
    ring
  · rw [digits_sum_concat _ _ _ hx, Nat.cast_add, hn]

private theorem bPos {E : ℕ} {w z : ℤ} (h : Block E z w)
    (e t c v : ℕ) (he : e+t ≤ E) (hc : c < 2 ^ t) (hv : (Nat.digits 2 c).sum = v) :
    Block e ((c : ℤ) * 2 ^ e + z) (v + w) := by
  rw [← hv]
  exact bJoin h e (by omega) c (hc.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem bNeg {E : ℕ} {w z : ℤ} (h : Block E z w)
    (e t c v : ℕ) (he : e+t ≤ E) (hc : c < 2 ^ t) (hv : (Nat.digits 2 c).sum = v) :
    Block e ((2 : ℤ)^E - (c+1 : ℤ) * 2 ^ e + z) ((E : ℤ)-e-v + w) := by
  have hc' : c < 2 ^ (E-e) := hc.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hd := complementary (E-e) c hc'
  have heq : (E : ℤ)-e-v = ((Nat.digits 2 (2 ^ (E-e) - 1 - c)).sum : ℤ) := by omega
  have hz : (2 : ℤ)^E - (c+1 : ℤ) * 2 ^ e =
      ((2 ^ (E-e) - 1 - c : ℕ) : ℤ) * 2 ^ e := by
    have hp : (2 : ℤ)^E = 2^e * 2^(E-e) := by rw [← pow_add, Nat.add_sub_of_le (by omega : e ≤ E)]
    rw [hp, Nat.cast_sub (by omega : c ≤ 2 ^ (E-e) - 1), Nat.cast_sub (by omega : 1 ≤ 2 ^ (E-e))]
    push_cast
    ring
  rw [hz, heq]
  exact bJoin h e (by omega) _ (by omega)

private theorem bShort {E : ℕ} {w z : ℤ} (h : Block E z w)
    (e t : ℕ) (c q : ℤ) (x v : ℕ) (he : e+t = E)
    (hx : x < 2 ^ t) (hc : c = x + q * 2 ^ t) (hv : (Nat.digits 2 x).sum = v) :
    Block e (c * 2 ^ e - q * 2 ^ E + z) (v + w) := by
  have heq : c * 2 ^ e - q * 2 ^ E = (x : ℤ) * 2 ^ e := by
    rw [hc, ← he, pow_add]
    ring
  rw [heq, ← hv]
  exact bJoin h e (by omega) x (by simpa [← he] using hx)

private theorem finish {z w : ℤ} (h : Block 0 z w)
    (n : ℕ) (he : z = n) (hw : Even w) : Even (Nat.digits 2 n).sum := by
  obtain ⟨m, hm, hv⟩ := h
  simp only [pow_zero, one_mul] at hm
  have : n = m := by omega
  rw [this, Nat.even_iff]
  rw [Int.even_iff] at hw
  omega


set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem cube_small (r a : ℕ) (_hr : 4 ≤ r) (_he : r % 2 = 0)
    (h : a = 3 ∧ r = 4) :
    Even (Nat.digits 2 ((1 + 2 ^ a * (2 ^ r - 1)) ^ 3)).sum := by
  have b9 := bTop (a + a + a + r + r + r) 0 0 (by decide)
  have b8 := bNeg b9 (a + a + a + r + r) 2 2 1 (by omega) (by decide) (by decide)
  have b7 := bPos b8 (a + a + r + r) 3 4 1 (by omega) (by decide) (by decide)
  have b6 := bShort b7 (a + a + a + r) 1 2 1 0 0 (by omega) (by decide) (by decide) (by decide)
  have b5 := bNeg b6 (a + a + r) 3 5 2 (by omega) (by decide) (by decide)
  have b4 := bPos b5 (a + a + a) 0 0 0 (by omega) (by decide) (by decide)
  have b3 := bShort b4 (a + r) 2 4 1 0 0 (by omega) (by decide) (by decide) (by decide)
  have b2 := bShort b3 (a + a) 1 2 1 0 0 (by omega) (by decide) (by decide) (by decide)
  have b1 := bNeg b2 a 2 2 1 (by omega) (by decide) (by decide)
  have b0 := bPos b1 0 1 1 1 (by omega) (by decide) (by decide)
  refine finish b0 _ ?_ ?_
  · have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, pow_add]
    ring
  · rw [Int.even_iff]
    omega

set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem cube_plusOne (r a : ℕ) (_hr : 4 ≤ r) (_he : r % 2 = 0)
    (h : a = r + 1) :
    Even (Nat.digits 2 ((1 + 2 ^ a * (2 ^ r - 1)) ^ 3)).sum := by
  have b9 := bTop (a + a + a + r + r + r) 0 0 (by decide)
  have b8 := bNeg b9 (a + a + a + r + r) 2 2 1 (by omega) (by decide) (by decide)
  have b7 := bPos b8 (a + a + a + r) 3 4 1 (by omega) (by decide) (by decide)
  have b6 := bShort b7 (a + a + r + r) 1 2 1 0 0 (by omega) (by decide) (by decide) (by decide)
  have b5 := bNeg b6 (a + a + a) 2 3 2 (by omega) (by decide) (by decide)
  have b4 := bShort b5 (a + a + r) 1 (-6) (-3) 0 0 (by omega) (by decide) (by decide) (by decide)
  have b3 := bPos b4 (a + a) 3 4 1 (by omega) (by decide) (by decide)
  have b2 := bShort b3 (a + r) 1 2 1 0 0 (by omega) (by decide) (by decide) (by decide)
  have b1 := bNeg b2 a 2 2 1 (by omega) (by decide) (by decide)
  have b0 := bPos b1 0 1 1 1 (by omega) (by decide) (by decide)
  refine finish b0 _ ?_ ?_
  · have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, pow_add]
    ring
  · rw [Int.even_iff]
    omega

set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem cube_intermediate (r a : ℕ) (_hr : 4 ≤ r) (_he : r % 2 = 0)
    (h : r + 3 ≤ a ∧ a < 2 * r) :
    Even (Nat.digits 2 ((1 + 2 ^ a * (2 ^ r - 1)) ^ 3)).sum := by
  have b9 := bTop (a + a + a + r + r + r) 0 0 (by decide)
  have b8 := bNeg b9 (a + a + a + r + r) 2 2 1 (by omega) (by decide) (by decide)
  have b7 := bPos b8 (a + a + a + r) 2 3 2 (by omega) (by decide) (by decide)
  have b6 := bPos b7 (a + a + r + r) 2 2 1 (by omega) (by decide) (by decide)
  have b5 := bNeg b6 (a + a + a) 1 1 1 (by omega) (by decide) (by decide)
  have b4 := bNeg b5 (a + a + r) 3 5 2 (by omega) (by decide) (by decide)
  have b3 := bPos b4 (a + a) 2 3 2 (by omega) (by decide) (by decide)
  have b2 := bPos b3 (a + r) 2 2 1 (by omega) (by decide) (by decide)
  have b1 := bNeg b2 a 2 2 1 (by omega) (by decide) (by decide)
  have b0 := bPos b1 0 1 1 1 (by omega) (by decide) (by decide)
  refine finish b0 _ ?_ ?_
  · have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, pow_add]
    ring
  · rw [Int.even_iff]
    omega

set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem cube_doublePlusOne (r a : ℕ) (_hr : 4 ≤ r) (_he : r % 2 = 0)
    (h : a = 2 * r + 1) :
    Even (Nat.digits 2 ((1 + 2 ^ a * (2 ^ r - 1)) ^ 3)).sum := by
  have b9 := bTop (a + a + a + r + r + r) 0 0 (by decide)
  have b8 := bNeg b9 (a + a + a + r + r) 2 2 1 (by omega) (by decide) (by decide)
  have b7 := bPos b8 (a + a + a + r) 2 3 2 (by omega) (by decide) (by decide)
  have b6 := bPos b7 (a + a + a) 0 0 0 (by omega) (by decide) (by decide)
  have b5 := bShort b6 (a + a + r + r) 1 2 1 0 0 (by omega) (by decide) (by decide) (by decide)
  have b4 := bNeg b5 (a + a + r) 3 5 2 (by omega) (by decide) (by decide)
  have b3 := bPos b4 (a + a) 2 3 2 (by omega) (by decide) (by decide)
  have b2 := bPos b3 (a + r) 2 2 1 (by omega) (by decide) (by decide)
  have b1 := bNeg b2 a 2 2 1 (by omega) (by decide) (by decide)
  have b0 := bPos b1 0 1 1 1 (by omega) (by decide) (by decide)
  refine finish b0 _ ?_ ?_
  · have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, pow_add]
    ring
  · rw [Int.even_iff]
    omega

set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem cube_large (r a : ℕ) (_hr : 4 ≤ r) (_he : r % 2 = 0)
    (h : 2 * r + 2 ≤ a) :
    Even (Nat.digits 2 ((1 + 2 ^ a * (2 ^ r - 1)) ^ 3)).sum := by
  have b9 := bTop (a + a + a + r + r + r) 0 0 (by decide)
  have b8 := bNeg b9 (a + a + a + r + r) 2 2 1 (by omega) (by decide) (by decide)
  have b7 := bPos b8 (a + a + a + r) 2 2 1 (by omega) (by decide) (by decide)
  have b6 := bNeg b7 (a + a + a) 0 0 0 (by omega) (by decide) (by decide)
  have b5 := bPos b6 (a + a + r + r) 2 2 1 (by omega) (by decide) (by decide)
  have b4 := bNeg b5 (a + a + r) 3 5 2 (by omega) (by decide) (by decide)
  have b3 := bPos b4 (a + a) 2 3 2 (by omega) (by decide) (by decide)
  have b2 := bPos b3 (a + r) 2 2 1 (by omega) (by decide) (by decide)
  have b1 := bNeg b2 a 2 2 1 (by omega) (by decide) (by decide)
  have b0 := bPos b1 0 1 1 1 (by omega) (by decide) (by decide)
  refine finish b0 _ ?_ ?_
  · have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, pow_add]
    ring
  · rw [Int.even_iff]
    omega

set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem cube_half (r a : ℕ) (_hr : 4 ≤ r) (_he : r % 2 = 0)
    (h : 3 ≤ a ∧ a % 2 = 1 ∧ 2 * a = r) :
    Even (Nat.digits 2 ((1 + 2 ^ a * (2 ^ r - 1)) ^ 3)).sum := by
  have b9 := bTop (a + a + a + r + r + r) 0 0 (by decide)
  have b8 := bNeg b9 (a + a + a + r + r) 2 2 1 (by omega) (by decide) (by decide)
  have b7 := bPos b8 (a + a + r + r) 2 3 2 (by omega) (by decide) (by decide)
  have b6 := bPos b7 (a + a + a + r) 2 2 1 (by omega) (by decide) (by decide)
  have b5 := bNeg b6 (a + a + r) 3 5 2 (by omega) (by decide) (by decide)
  have b4 := bPos b5 (a + a + a) 2 2 1 (by omega) (by decide) (by decide)
  have b3 := bShort b4 (a + r) 0 3 3 0 0 (by omega) (by decide) (by decide) (by decide)
  have b2 := bPos b3 (a + a) 2 2 1 (by omega) (by decide) (by decide)
  have b1 := bNeg b2 a 2 2 1 (by omega) (by decide) (by decide)
  have b0 := bPos b1 0 1 1 1 (by omega) (by decide) (by decide)
  refine finish b0 _ ?_ ?_
  · have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, pow_add]
    ring
  · rw [Int.even_iff]
    omega

set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem cube_minusOne (r a : ℕ) (_hr : 4 ≤ r) (_he : r % 2 = 0)
    (h : 5 ≤ a ∧ a + 1 = r) :
    Even (Nat.digits 2 ((1 + 2 ^ a * (2 ^ r - 1)) ^ 3)).sum := by
  have b9 := bTop (a + a + a + r + r + r) 0 0 (by decide)
  have b8 := bNeg b9 (a + a + a + r + r) 2 2 1 (by omega) (by decide) (by decide)
  have b7 := bPos b8 (a + a + r + r) 3 4 1 (by omega) (by decide) (by decide)
  have b6 := bShort b7 (a + a + a + r) 1 2 1 0 0 (by omega) (by decide) (by decide) (by decide)
  have b5 := bNeg b6 (a + a + r) 3 6 2 (by omega) (by decide) (by decide)
  have b4 := bNeg b5 (a + a + a) 0 0 0 (by omega) (by decide) (by decide)
  have b3 := bPos b4 (a + r) 3 4 1 (by omega) (by decide) (by decide)
  have b2 := bShort b3 (a + a) 1 2 1 0 0 (by omega) (by decide) (by decide) (by decide)
  have b1 := bNeg b2 a 2 2 1 (by omega) (by decide) (by decide)
  have b0 := bPos b1 0 1 1 1 (by omega) (by decide) (by decide)
  refine finish b0 _ ?_ ?_
  · have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, pow_add]
    ring
  · rw [Int.even_iff]
    omega

set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem cube_belowHalf (r a : ℕ) (_hr : 4 ≤ r) (_he : r % 2 = 0)
    (h : 3 ≤ a ∧ a % 2 = 1 ∧ 2 * a < r) :
    Even (Nat.digits 2 ((1 + 2 ^ a * (2 ^ r - 1)) ^ 3)).sum := by
  have b9 := bTop (a + a + a + r + r + r) 0 0 (by decide)
  have b8 := bNeg b9 (a + a + a + r + r) 2 2 1 (by omega) (by decide) (by decide)
  have b7 := bPos b8 (a + a + r + r) 2 3 2 (by omega) (by decide) (by decide)
  have b6 := bPos b7 (a + a + a + r) 2 2 1 (by omega) (by decide) (by decide)
  have b5 := bNeg b6 (a + a + r) 3 5 2 (by omega) (by decide) (by decide)
  have b4 := bPos b5 (a + r) 2 2 1 (by omega) (by decide) (by decide)
  have b3 := bNeg b4 (a + a + a) 0 0 0 (by omega) (by decide) (by decide)
  have b2 := bPos b3 (a + a) 2 2 1 (by omega) (by decide) (by decide)
  have b1 := bNeg b2 a 2 2 1 (by omega) (by decide) (by decide)
  have b0 := bPos b1 0 1 1 1 (by omega) (by decide) (by decide)
  refine finish b0 _ ?_ ?_
  · have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, pow_add]
    ring
  · rw [Int.even_iff]
    omega

set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem cube_aboveHalf (r a : ℕ) (_hr : 4 ≤ r) (_he : r % 2 = 0)
    (h : a % 2 = 1 ∧ r < 2 * a ∧ a + 3 ≤ r) :
    Even (Nat.digits 2 ((1 + 2 ^ a * (2 ^ r - 1)) ^ 3)).sum := by
  have b9 := bTop (a + a + a + r + r + r) 0 0 (by decide)
  have b8 := bNeg b9 (a + a + a + r + r) 2 2 1 (by omega) (by decide) (by decide)
  have b7 := bPos b8 (a + a + r + r) 2 3 2 (by omega) (by decide) (by decide)
  have b6 := bPos b7 (a + a + a + r) 2 2 1 (by omega) (by decide) (by decide)
  have b5 := bNeg b6 (a + a + r) 3 6 2 (by omega) (by decide) (by decide)
  have b4 := bNeg b5 (a + a + a) 0 0 0 (by omega) (by decide) (by decide)
  have b3 := bPos b4 (a + r) 2 3 2 (by omega) (by decide) (by decide)
  have b2 := bPos b3 (a + a) 2 2 1 (by omega) (by decide) (by decide)
  have b1 := bNeg b2 a 2 2 1 (by omega) (by decide) (by decide)
  have b0 := bPos b1 0 1 1 1 (by omega) (by decide) (by decide)
  refine finish b0 _ ?_ ?_
  · have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, pow_add]
    ring
  · rw [Int.even_iff]
    omega

set_option maxHeartbeats 700000 in
set_option maxRecDepth 3500 in
private theorem power4 (r a : ℕ) (_hr : 12 ≤ r) (_he : r % 2 = 0)
    (h : a = r + 2) :
    Even (Nat.digits 2 ((1 + 2 ^ a * (2 ^ r - 1)) ^ 4)).sum := by
  have b8 := bTop (8 * r) 255 8 (bitSum_cert (k := 11) (by decide) (by decide))
  have b7 := bNeg b8 (7 * r) 10 1023 10 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b6 := bPos b7 (6 * r) 11 1791 10 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b5 := bNeg b6 (5 * r) 11 1791 10 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b4 := bPos b5 (4 * r) 11 1119 7 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b3 := bNeg b4 (3 * r) 9 447 8 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b2 := bPos b3 (2 * r) 7 111 6 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b1 := bNeg b2 r 4 15 4 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b0 := bPos b1 0 1 1 1 (by omega) (by decide) (by decide)
  refine finish b0 _ ?_ ?_
  · have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rw [h]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp,
      Nat.cast_one, Nat.cast_ofNat, pow_add, pow_mul']
    ring
  · rw [Int.even_iff]
    omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3500 in
private theorem power9 (r a : ℕ) (_hr : 12 ≤ r) (_he : r % 2 = 0)
    (h : a = 2 * r) :
    Even (Nat.digits 2 ((1 + 2 ^ a * (2 ^ r - 1)) ^ 9)).sum := by
  have b26 := bTop (27 * r) 0 0 (by decide)
  have b25 := bNeg b26 (26 * r) 4 8 1 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b24 := bPos b25 (25 * r) 6 35 3 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b23 := bNeg b24 (24 * r) 7 74 3 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b22 := bPos b23 (23 * r) 6 54 4 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b21 := bPos b22 (22 * r) 7 125 6 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b20 := bNeg b21 (21 * r) 9 383 8 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b19 := bPos b20 (20 * r) 9 342 5 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b18 := bPos b19 (19 * r) 9 260 2 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b17 := bNeg b18 (18 * r) 10 924 6 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b16 := bPos b17 (17 * r) 10 684 5 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b15 := bPos b16 (16 * r) 10 512 1 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b14 := bNeg b15 (15 * r) 11 1301 5 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b13 := bPos b14 (14 * r) 10 594 4 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b12 := bPos b13 (13 * r) 10 755 7 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b11 := bNeg b12 (12 * r) 11 1049 4 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b10 := bPos b11 (11 * r) 7 126 6 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b9 := bPos b10 (10 * r) 10 629 6 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b8 := bNeg b9 (9 * r) 9 420 4 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b7 := bNeg b8 (8 * r) 7 125 6 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b6 := bPos b7 (7 * r) 8 251 7 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b5 := bNeg b6 (6 * r) 6 48 2 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b4 := bNeg b5 (5 * r) 7 71 4 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b3 := bPos b4 (4 * r) 6 36 2 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b2 := bPos b3 (3 * r) 4 8 1 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b1 := bNeg b2 (2 * r) 4 8 1 (by omega) (by decide) (bitSum_cert (k := 11) (by decide) (by decide))
  have b0 := bPos b1 0 1 1 1 (by omega) (by decide) (by decide)
  refine finish b0 _ ?_ ?_
  · have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rw [h]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, pow_mul']
    ring
  · rw [Int.even_iff]
    omega

/- Sharpness. For r = 10 and a = 20 even the ninth power has odd weight. -/
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3500 in
private theorem sharp (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 9) :
    Odd (Nat.digits 2 ((1 + 2 ^ 20 * (2 ^ 10 - 1)) ^ m)).sum := by
  have h : ∀ n : ℕ, n < 2 ^ 270 → bitSum 270 n % 2 = 1 → Odd (Nat.digits 2 n).sum := by
    intro n hn hw
    rw [Nat.odd_iff, bitSum_eq 270 n hn]
    exact hw
  interval_cases m <;> apply h <;> decide +kernel

/- For every even run length from four onwards, some power at most ten
has even binary weight. The exponent ten is needed for r = 10 and a = 20. -/
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem OMA.solution : OMA.R_oeis_a178307_R1_H1_R1.H1 := by
  intro r a hr heven ha
  have he := Nat.even_iff.mp heven
  by_cases h : a = 1
  · subst a
    refine ⟨3, by decide, by decide, ?_⟩
    have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hbase : 1 + 2 ^ 1 * (2 ^ r - 1) = 2 ^ (r + 1) - 1 := by
      rw [pow_one, pow_succ]
      omega
    rw [hbase]
    simpa only [pow_zero, one_mul] using mersenne_shifted_cube_even 0 (r + 1) (by omega)
  by_cases hs : a ≤ r ∧ a % 2 = 0
  · refine ⟨2, by decide, by decide, ?_⟩
    have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hq : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have hmul := Nat.mul_le_mul_left (2 ^ a) hp
    have hbase : 1 + 2 ^ a * (2 ^ r - 1) = 2 ^ (r + a) - (2 ^ a - 1) := by
      rw [pow_add, Nat.mul_sub_left_distrib, mul_comm (2 ^ r)]
      omega
    rw [hbase]
    simpa only [pow_zero, one_mul] using mersenne_sub_mersenne_square_even 0 a (r + a) ha
      (by omega) (Nat.even_iff.mpr (by omega))
  by_cases hc : a = 3 ∧ r = 4
  · exact ⟨3, by decide, by decide, cube_small r a hr he hc⟩
  by_cases hc : a = r + 1
  · exact ⟨3, by decide, by decide, cube_plusOne r a hr he hc⟩
  by_cases hc : r + 3 ≤ a ∧ a < 2 * r
  · exact ⟨3, by decide, by decide, cube_intermediate r a hr he hc⟩
  by_cases hc : a = 2 * r + 1
  · exact ⟨3, by decide, by decide, cube_doublePlusOne r a hr he hc⟩
  by_cases hc : 2 * r + 2 ≤ a
  · exact ⟨3, by decide, by decide, cube_large r a hr he hc⟩
  by_cases hc : 3 ≤ a ∧ a % 2 = 1 ∧ 2 * a = r
  · exact ⟨3, by decide, by decide, cube_half r a hr he hc⟩
  by_cases hc : 5 ≤ a ∧ a + 1 = r
  · exact ⟨3, by decide, by decide, cube_minusOne r a hr he hc⟩
  by_cases hc : 3 ≤ a ∧ a % 2 = 1 ∧ 2 * a < r
  · exact ⟨3, by decide, by decide, cube_belowHalf r a hr he hc⟩
  by_cases hc : a % 2 = 1 ∧ r < 2 * a ∧ a + 3 ≤ r
  · exact ⟨3, by decide, by decide, cube_aboveHalf r a hr he hc⟩
  have hex : a = r + 2 ∨ a = 2 * r := by omega
  by_cases ht : 12 ≤ r
  · rcases hex with h4 | h9
    · exact ⟨4, by decide, by decide, power4 r a ht he h4⟩
    · exact ⟨9, by decide, by decide, power9 r a ht he h9⟩
  have hr' : r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 10 := by omega
  clear * - hr' hex
  rcases hr' with rfl | rfl | rfl | rfl <;> rcases hex with rfl | rfl
  · exact ⟨4, by decide, by decide,
      bitSum_even (k := 40) (by decide) (by decide)⟩
  · exact ⟨7, by decide, by decide,
      bitSum_even (k := 84) (by decide) (by decide)⟩
  · exact ⟨4, by decide, by decide,
      bitSum_even (k := 56) (by decide) (by decide)⟩
  · exact ⟨7, by decide, by decide,
      bitSum_even (k := 128) (by decide) (by decide)⟩
  · exact ⟨4, by decide, by decide,
      bitSum_even (k := 72) (by decide) (by decide)⟩
  · exact ⟨9, by decide, by decide,
      bitSum_even (k := 216) (by decide) (by decide)⟩
  · exact ⟨4, by decide, by decide,
      bitSum_even (k := 88) (by decide) (by decide)⟩
  · exact ⟨10, by decide, by decide,
      bitSum_even (k := 300) (by decide) (by decide)⟩
