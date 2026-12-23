import OMAReductions.R_oeis_a390762_R1

/-!
# Proof of oeis-a390762.R1.H1 (Ramanujan 54 universal diagonal quaternary quadratic forms)

Classifies all ordered triples `(1 <= b <= c <= d)` whose diagonal quaternary form
`w^2 + b*x^2 + c*y^2 + d*z^2` represents `0..15` (the 54 Ramanujan-Dickson forms), and proves
universality for every form via Legendre's three-squares theorem (reused from `oeis-a267534`)
and ternary quadratic form reduction for determinants 3, 5, 6, and 10.
-/

namespace OMA.P_oeis_a390762_R1_H1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55a72854940287fdd4c1bee50bea9218c53c2f10/proofs/oeis-a267534.lean (via LTS Wiki)
namespace ThreeSquares

/-- Squares of integers are 0, 1 or 4 modulo 8. -/
theorem sq_mod_eight (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
      x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

/-- The square of an integer is 0 mod 4 if the integer is even and 1 mod 4 otherwise. -/
theorem sq_mod_four (x : ℤ) : (x % 2 = 0 ∧ x ^ 2 % 4 = 0) ∨ (x % 2 = 1 ∧ x ^ 2 % 4 = 1) := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h
  · left; refine ⟨by omega, ?_⟩; simp [pow_two, Int.mul_emod, h]
  · right; refine ⟨by omega, ?_⟩; simp [pow_two, Int.mul_emod, h]
  · left; refine ⟨by omega, ?_⟩; simp [pow_two, Int.mul_emod, h]
  · right; refine ⟨by omega, ?_⟩; simp [pow_two, Int.mul_emod, h]

/-- If a sum of three squares is divisible by 4 then all three numbers are even. -/
theorem even_of_sum_three_sq_mod_four (x y z : ℤ) (h : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0) :
    x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 := by
  rcases sq_mod_four x with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
  rcases sq_mod_four y with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;>
  rcases sq_mod_four z with ⟨hz, hz'⟩ | ⟨hz, hz'⟩ <;>
  omega

theorem not_sum_three_sq_of_form (a b : ℕ) (x y z : ℤ) :
    x ^ 2 + y ^ 2 + z ^ 2 ≠ ((4 ^ a * (8 * b + 7) : ℕ) : ℤ) := by
  induction a generalizing x y z with
  | zero =>
    intro h
    push_cast at h
    rcases sq_mod_eight x with hx | hx | hx <;>
    rcases sq_mod_eight y with hy | hy | hy <;>
    rcases sq_mod_eight z with hz | hz | hz <;>
    omega
  | succ a ih =>
    intro h
    have h4 : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := by
      rw [h]; push_cast
      have : (4 : ℤ) ^ (a + 1) * (8 * (b : ℤ) + 7) = 4 * (4 ^ a * (8 * (b : ℤ) + 7)) := by ring
      rw [this]; omega
    obtain ⟨hx, hy, hz⟩ := even_of_sum_three_sq_mod_four x y z h4
    obtain ⟨x', rfl⟩ : ∃ x', x = 2 * x' := ⟨x / 2, by omega⟩
    obtain ⟨y', rfl⟩ : ∃ y', y = 2 * y' := ⟨y / 2, by omega⟩
    obtain ⟨z', rfl⟩ : ∃ z', z = 2 * z' := ⟨z / 2, by omega⟩
    apply ih x' y' z'
    push_cast at h ⊢
    have h' : (4 : ℤ) ^ (a + 1) * (8 * (b : ℤ) + 7) = 4 * (4 ^ a * (8 * (b : ℤ) + 7)) := by ring
    rw [h'] at h
    linarith

theorem sum_three_sq_four_mul (n : ℤ) :
    (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n) → ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 4 * n := by
  rintro ⟨x, y, z, rfl⟩
  exact ⟨2 * x, 2 * y, 2 * z, by ring⟩

theorem exists_form_decomp (n : ℕ) (hn : 0 < n) : ∃ a m : ℕ, n = 4 ^ a * m ∧ m % 4 ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n % 4 = 0
    · obtain ⟨a, m, hk, hm⟩ := ih (n / 4) (by omega) (by omega)
      refine ⟨a + 1, m, ?_, hm⟩
      rw [pow_succ, mul_assoc, mul_comm 4 m, ← mul_assoc, ← hk]
      omega
    · exact ⟨0, n, by simp, h⟩

end ThreeSquares

/-! ## B_Forms -/

namespace ThreeSquares

/-! Binary forms A x^2 + 2 B x y + C y^2 and their reduction. -/

/-- Value of the binary form at the vector (p, r). -/
def bA (A B C p r : ℤ) : ℤ := A * p ^ 2 + 2 * B * p * r + C * r ^ 2

/-- Value of the associated bilinear form at (p, r), (q, s). -/
def bB (A B C p q r s : ℤ) : ℤ := A * p * q + B * (p * s + q * r) + C * r * s

/-- The binary form is properly equivalent to a reduced one. -/
def BRed (A B C : ℤ) : Prop :=
  ∃ p q r s : ℤ, p * s - q * r = 1 ∧ 0 < bA A B C p r ∧
    -bA A B C p r ≤ 2 * bB A B C p q r s ∧
    2 * bB A B C p q r s ≤ bA A B C p r ∧ bA A B C p r ≤ bA A B C q s

theorem BRed.comp {A B C A1 B1 C1 : ℤ} (p q r s : ℤ) (hd : p * s - q * r = 1)
    (hA : A1 = bA A B C p r) (hB : B1 = bB A B C p q r s) (hC : C1 = bA A B C q s)
    (h : BRed A1 B1 C1) : BRed A B C := by
  obtain ⟨p', q', r', s', hd', h1, h2, h3, h4⟩ := h
  have eA : bA A1 B1 C1 p' r' = bA A B C (p * p' + q * r') (r * p' + s * r') := by
    subst hA hB hC; simp only [bA, bB]; ring
  have eB : bB A1 B1 C1 p' q' r' s' =
      bB A B C (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') := by
    subst hA hB hC; simp only [bA, bB]; ring
  have eC : bA A1 B1 C1 q' s' = bA A B C (p * q' + q * s') (r * q' + s * s') := by
    subst hA hB hC; simp only [bA, bB]; ring
  rw [eA] at h1 h2 h3 h4
  rw [eB] at h2 h3
  rw [eC] at h4
  refine ⟨_, _, _, _, ?_, h1, h2, h3, h4⟩
  have e : (p * p' + q * r') * (r * q' + s * s') - (p * q' + q * s') * (r * p' + s * r') =
      (p * s - q * r) * (p' * s' - q' * r') := by ring
  rw [e, hd, hd']; norm_num

theorem round_exists (a b : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, -a ≤ 2 * (b - k * a) ∧ 2 * (b - k * a) ≤ a := by
  have h1 := Int.emod_nonneg (2 * b + a) (show 2 * a ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (2 * b + a) (show 0 < 2 * a by omega)
  have h3 := Int.emod_add_mul_ediv (2 * b + a) (2 * a)
  refine ⟨(2 * b + a) / (2 * a), ?_, ?_⟩ <;> nlinarith

theorem bred : ∀ n : ℕ, ∀ A B C : ℤ, A ≤ n → 0 < A → 0 < A * C - B ^ 2 → BRed A B C := by
  intro n
  induction n with
  | zero =>
    intro A B C h1 h2 _
    exfalso
    omega
  | succ n ih =>
    intro A B C hn hA hD
    obtain ⟨k, hk1, hk2⟩ := round_exists A B hA
    obtain ⟨B1, hB1⟩ : ∃ B1, B1 = B - k * A := ⟨_, rfl⟩
    obtain ⟨C1, hC1⟩ : ∃ C1, C1 = A * k ^ 2 - 2 * B * k + C := ⟨_, rfl⟩
    rw [← hB1] at hk1 hk2
    have hD1 : A * C1 - B1 ^ 2 = A * C - B ^ 2 := by subst hB1 hC1; ring
    have key : BRed A B1 C1 := by
      by_cases hc : A ≤ C1
      · have e1 : bA A B1 C1 1 0 = A := by simp only [bA]; ring
        have e2 : bB A B1 C1 1 0 0 1 = B1 := by simp only [bB]; ring
        have e3 : bA A B1 C1 0 1 = C1 := by simp only [bA]; ring
        refine ⟨1, 0, 0, 1, by ring, ?_, ?_, ?_, ?_⟩
        · rw [e1]; exact hA
        · rw [e1, e2]; exact hk1
        · rw [e1, e2]; exact hk2
        · rw [e1, e3]; exact hc
      · have hC1pos : 0 < C1 := by
          by_contra h
          rw [not_lt] at h
          nlinarith [mul_nonneg hA.le (neg_nonneg.mpr h), sq_nonneg B1]
        have hD2 : 0 < C1 * A - (-B1) ^ 2 := by
          have : C1 * A - (-B1) ^ 2 = A * C1 - B1 ^ 2 := by ring
          linarith
        have h := ih C1 (-B1) A (by omega) hC1pos hD2
        refine BRed.comp 0 (-1) 1 0 (by ring) ?_ ?_ ?_ h <;> simp only [bA, bB] <;> ring
    refine BRed.comp 1 (-k) 0 1 (by ring) ?_ ?_ ?_ key
    · simp only [bA]; ring
    · simp only [bB]; rw [hB1]; ring
    · simp only [bA]; rw [hC1]; ring

theorem bred_bound (A B C : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∧ 0 < bA A B C p r ∧
      -bA A B C p r ≤ 2 * bB A B C p q r s ∧
      2 * bB A B C p q r s ≤ bA A B C p r ∧ bA A B C p r ≤ bA A B C q s ∧
      bA A B C p r * bA A B C q s - bB A B C p q r s ^ 2 = A * C - B ^ 2 := by
  obtain ⟨p, q, r, s, hd, h⟩ := bred A.toNat A B C (Int.self_le_toNat A) hA hD
  refine ⟨p, q, r, s, hd, h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  have e : bA A B C p r * bA A B C q s - bB A B C p q r s ^ 2 =
      (A * C - B ^ 2) * (p * s - q * r) ^ 2 := by simp only [bA, bB]; ring
  rw [e, hd]; ring

theorem aux_bound (A B C D : ℤ) (hpos : 0 < A) (hl : -A ≤ 2 * B) (hu : 2 * B ≤ A)
    (hle : A ≤ C) (hdet : A * C - B ^ 2 = D) : 3 * A ^ 2 ≤ 4 * D := by
  have e1 : 0 ≤ (A - 2 * B) * (A + 2 * B) := mul_nonneg (by linarith) (by linarith)
  have e2 : A * A ≤ A * C := mul_le_mul_of_nonneg_left hle hpos.le
  nlinarith

theorem aux_lt (a c22 c12 A : ℤ) (hge : 2 ≤ a) (hminor : c22 * a - c12 ^ 2 = A)
    (hpos : 0 < A) (hbound : 3 * A ^ 2 ≤ 4 * a) (hk1 : -a ≤ 2 * c12) (hk2 : 2 * c12 ≤ a) :
    c22 < a := by
  by_contra h
  rw [not_lt] at h
  have e0 : 0 ≤ (a - 2 * c12) * (a + 2 * c12) := mul_nonneg (by linarith) (by linarith)
  have e2 : a * a ≤ c22 * a := mul_le_mul_of_nonneg_right h (by linarith)
  have e3 : 3 * a ^ 2 ≤ 4 * A := by nlinarith
  have e3' : 2 * a ≤ a * a := mul_le_mul_of_nonneg_right hge (by linarith)
  have e4 : 3 * a ≤ 2 * A := by nlinarith
  have e5 : 9 * A ^ 2 ≤ 8 * A := by linarith
  have e6 : 0 ≤ A * (A - 1) := mul_nonneg hpos.le (by linarith)
  nlinarith

/-! Ternary forms. -/

/-- The ternary quadratic form with the given coefficients. -/
def tform (a11 a12 a13 a22 a23 a33 x y z : ℤ) : ℤ :=
  a11 * x ^ 2 + a22 * y ^ 2 + a33 * z ^ 2 + 2 * a12 * x * y + 2 * a13 * x * z + 2 * a23 * y * z

/-- The function is a sum of three squares of integer linear forms. -/
def IsSum3 (f : ℤ → ℤ → ℤ → ℤ) : Prop :=
  ∃ u11 u12 u13 u21 u22 u23 u31 u32 u33 : ℤ, ∀ x y z : ℤ,
    f x y z = (u11 * x + u12 * y + u13 * z) ^ 2 + (u21 * x + u22 * y + u23 * z) ^ 2 +
      (u31 * x + u32 * y + u33 * z) ^ 2

theorem IsSum3.of_subst {f g : ℤ → ℤ → ℤ → ℤ} (m11 m12 m13 m21 m22 m23 m31 m32 m33 : ℤ)
    (hfg : ∀ x y z : ℤ, f x y z = g (m11 * x + m12 * y + m13 * z)
      (m21 * x + m22 * y + m23 * z) (m31 * x + m32 * y + m33 * z))
    (h : IsSum3 g) : IsSum3 f := by
  obtain ⟨u11, u12, u13, u21, u22, u23, u31, u32, u33, hu⟩ := h
  refine ⟨u11 * m11 + u12 * m21 + u13 * m31, u11 * m12 + u12 * m22 + u13 * m32,
    u11 * m13 + u12 * m23 + u13 * m33, u21 * m11 + u22 * m21 + u23 * m31,
    u21 * m12 + u22 * m22 + u23 * m32, u21 * m13 + u22 * m23 + u23 * m33,
    u31 * m11 + u32 * m21 + u33 * m31, u31 * m12 + u32 * m22 + u33 * m32,
    u31 * m13 + u32 * m23 + u33 * m33, ?_⟩
  intro x y z
  rw [hfg, hu]
  ring

/-- The case of leading coefficient one. -/
theorem tern_one (a12 a13 a22 a23 a33 : ℤ) (h2 : 0 < a22 - a12 ^ 2)
    (h3 : a22 * a33 + 2 * a12 * a13 * a23 - a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
    IsSum3 (tform 1 a12 a13 a22 a23 a33) := by
  have hD : (a22 - a12 ^ 2) * (a33 - a13 ^ 2) - (a23 - a12 * a13) ^ 2 = 1 := by
    linear_combination h3
  obtain ⟨p, q, r, s, hd, hpos, hl, hu, hle, hdet⟩ :=
    bred_bound (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) h2 (by rw [hD]; norm_num)
  rw [hD] at hdet
  obtain ⟨A', hA'⟩ : ∃ A', A' = bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p r :=
    ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ :
      ∃ B', B' = bB (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p q r s := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) q s :=
    ⟨_, rfl⟩
  rw [← hA'] at hpos hl hu hdet hle
  rw [← hB'] at hl hu hdet
  rw [← hC'] at hle hdet
  have hA1 : A' = 1 := by nlinarith
  subst hA1
  have hB0 : B' = 0 := by omega
  subst hB0
  have hC1 : C' = 1 := by linarith
  subst hC1
  simp only [bA, bB] at hA' hB' hC'
  refine ⟨1, a12, a13, 0, s, -q, 0, -r, p, ?_⟩
  intro x y z
  simp only [tform]
  linear_combination
    (-((a22 - a12 ^ 2) * y ^ 2 + 2 * (a23 - a12 * a13) * y * z + (a33 - a13 ^ 2) * z ^ 2) *
      (p * s - q * r + 1)) * hd - (s * y - q * z) ^ 2 * hA' -
      2 * (s * y - q * z) * (-r * y + p * z) * hB' - (-r * y + p * z) ^ 2 * hC'

theorem tern : ∀ n : ℕ, ∀ a11 a12 a13 a22 a23 a33 : ℤ, a11 ≤ n → 0 < a11 →
    0 < a11 * a22 - a12 ^ 2 →
    a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1 →
    IsSum3 (tform a11 a12 a13 a22 a23 a33) := by
  intro n
  induction n with
  | zero =>
    intro a11 a12 a13 a22 a23 a33 h0 h1 _ _
    exfalso
    omega
  | succ n ih =>
    intro a11 a12 a13 a22 a23 a33 hn h1 h2 h3
    by_cases hone : a11 = 1
    · subst hone
      exact tern_one a12 a13 a22 a23 a33 (by linarith) (by linarith)
    have hge : 2 ≤ a11 := by omega
    have hD : (a11 * a22 - a12 ^ 2) * (a11 * a33 - a13 ^ 2) - (a11 * a23 - a12 * a13) ^ 2 =
        a11 := by linear_combination a11 * h3
    obtain ⟨p, q, r, s, hd, hpos, hl, hu, hle, hdet⟩ :=
      bred_bound (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) h2
        (by rw [hD]; exact h1)
    rw [hD] at hdet
    obtain ⟨b12, hb12⟩ : ∃ b12, b12 = a12 * p + a13 * r := ⟨_, rfl⟩
    obtain ⟨b13, hb13⟩ : ∃ b13, b13 = a12 * q + a13 * s := ⟨_, rfl⟩
    obtain ⟨b22, hb22⟩ : ∃ b22, b22 = a22 * p ^ 2 + 2 * a23 * p * r + a33 * r ^ 2 := ⟨_, rfl⟩
    obtain ⟨b23, hb23⟩ : ∃ b23, b23 = a22 * p * q + a23 * (p * s + q * r) + a33 * r * s :=
      ⟨_, rfl⟩
    obtain ⟨b33, hb33⟩ : ∃ b33, b33 = a22 * q ^ 2 + 2 * a23 * q * s + a33 * s ^ 2 := ⟨_, rfl⟩
    obtain ⟨k, hk1, hk2⟩ := round_exists a11 b12 h1
    obtain ⟨c12, hc12⟩ : ∃ c12, c12 = b12 - k * a11 := ⟨_, rfl⟩
    obtain ⟨c22, hc22⟩ : ∃ c22, c22 = b22 - 2 * k * b12 + k ^ 2 * a11 := ⟨_, rfl⟩
    obtain ⟨c23, hc23⟩ : ∃ c23, c23 = b23 - k * b13 := ⟨_, rfl⟩
    rw [← hc12] at hk1 hk2
    obtain ⟨A', hA'⟩ :
        ∃ A', A' = bA (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) p r :=
      ⟨_, rfl⟩
    obtain ⟨B', hB'⟩ : ∃ B', B' =
        bB (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) p q r s :=
      ⟨_, rfl⟩
    obtain ⟨C', hC'⟩ :
        ∃ C', C' = bA (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) q s :=
      ⟨_, rfl⟩
    rw [← hA'] at hpos hl hu hdet hle
    rw [← hB'] at hl hu hdet
    rw [← hC'] at hle hdet
    have hbound : 3 * A' ^ 2 ≤ 4 * a11 := aux_bound A' B' C' a11 hpos hl hu hle hdet
    have hminor : c22 * a11 - c12 ^ 2 = A' := by
      rw [hA']; subst hc12 hc22 hb12 hb22; simp only [bA]; ring
    have hc22pos : 0 < c22 := by
      by_contra h
      rw [not_lt] at h
      have e1 := mul_nonneg h1.le (neg_nonneg.mpr h)
      have e2 := sq_nonneg c12
      clear ih hdet hD hb12 hb13 hb22 hb23 hb33 hc12 hc22 hc23 hA' hB' hC'
      nlinarith
    have hlt : c22 < a11 := aux_lt a11 c22 c12 A' hge hminor hpos hbound hk1 hk2
    have hdet3 : c22 * a11 * b33 + 2 * c12 * c23 * b13 - c22 * b13 ^ 2 - a11 * c23 ^ 2 -
        b33 * c12 ^ 2 = 1 := by
      have e : c22 * a11 * b33 + 2 * c12 * c23 * b13 - c22 * b13 ^ 2 - a11 * c23 ^ 2 -
          b33 * c12 ^ 2 =
          (a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 -
            a33 * a12 ^ 2) * (p * s - q * r) ^ 2 := by
        subst hc12 hc22 hc23 hb12 hb13 hb22 hb23 hb33; ring
      rw [e, h3, hd]; norm_num
    have hIH := ih c22 c12 c23 a11 b13 b33 (by omega) hc22pos (by rw [hminor]; exact hpos) hdet3
    refine IsSum3.of_subst 0 s (-q) 1 (k * s) (-(k * q)) 0 (-r) p ?_ hIH
    intro x y z
    subst hc12 hc22 hc23 hb12 hb13 hb22 hb23 hb33
    simp only [tform]
    linear_combination
      (-(a22 * y ^ 2 + a33 * z ^ 2 + 2 * a23 * y * z) * (p * s - q * r + 1) -
        2 * a12 * x * y - 2 * a13 * x * z) * hd

theorem forms_main (a11 a12 a13 a22 a23 a33 : ℤ) (h1 : 0 < a11) (h2 : 0 < a11 * a22 - a12 ^ 2)
    (h3 : a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
    ∃ u11 u12 u13 u21 u22 u23 u31 u32 u33 : ℤ, ∀ x y z : ℤ,
      a11 * x ^ 2 + a22 * y ^ 2 + a33 * z ^ 2 + 2 * a12 * x * y + 2 * a13 * x * z + 2 * a23 * y * z =
        (u11 * x + u12 * y + u13 * z) ^ 2 + (u21 * x + u22 * y + u23 * z) ^ 2 + (u31 * x + u32 * y + u33 * z) ^ 2 :=
  tern a11.toNat a11 a12 a13 a22 a23 a33 (Int.self_le_toNat a11) h1 h2 h3

end ThreeSquares

/-! ## C_Arith -/

namespace ThreeSquares

open scoped NumberTheorySymbols

/-- If the Jacobi symbol of `-d` at a prime `p` is one, then `-d` is a square mod `p`. -/
lemma exists_sq_of_jacobi (p d : ℕ) (hp : p.Prime) (h : J(-(d : ℤ) | p) = 1) :
    ∃ b : ℤ, (p : ℤ) ∣ b ^ 2 + d := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  have h0 : ((-(d : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [(legendreSym.eq_zero_iff p _).mpr h0] at h
    exact absurd h (by norm_num)
  obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff p h0).mp h
  refine ⟨(x.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hx ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination -hx

/-- Splitting off the sign. -/
lemma jacobi_neg (p d : ℕ) : J(-(d : ℤ) | p) = J(-1 | p) * J((d : ℤ) | p) := by
  rw [← jacobiSym.mul_left, neg_one_mul]

/-- First reciprocity computation: `p` and `d` both `1` mod `4`, `p = -1` mod `d`. -/
lemma jacobi_case_one (p d : ℕ) (hp4 : p % 4 = 1) (hd4 : d % 4 = 1) (hdvd : d ∣ p + 1) :
    J(-(d : ℤ) | p) = 1 := by
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have h1 : J(-1 | p) = 1 := by
    rw [jacobiSym.at_neg_one hpodd, ZMod.χ₄_nat_one_mod_four hp4]
  have h2 : J((d : ℤ) | p) = J((p : ℤ) | d) :=
    jacobiSym.quadratic_reciprocity_one_mod_four hd4 hpodd
  have h3 : J((p : ℤ) | d) = J(-1 | d) := by
    apply jacobiSym.mod_left'
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
    have e : (p : ℤ) - -1 = ((p + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    exact Int.natCast_dvd_natCast.mpr hdvd
  have h4 : J(-1 | d) = 1 := by
    rw [jacobiSym.at_neg_one hdodd, ZMod.χ₄_nat_one_mod_four hd4]
  rw [jacobi_neg, h1, h2, h3, h4]; rfl

/-- If `2 p = -1` mod `d` and `d` is `1` or `3` mod `8`, then `p` has Jacobi symbol one at `d`. -/
lemma jacobi_p_d (p d : ℕ) (hd8 : d % 8 = 1 ∨ d % 8 = 3) (hdvd : d ∣ 2 * p + 1) :
    J((p : ℤ) | d) = 1 := by
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have h3 : J(2 * (p : ℤ) | d) = J(-1 | d) := by
    apply jacobiSym.mod_left'
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
    have e : 2 * (p : ℤ) - -1 = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    exact Int.natCast_dvd_natCast.mpr hdvd
  rw [jacobiSym.mul_left, jacobiSym.at_two hdodd, jacobiSym.at_neg_one hdodd,
    ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h3
  rcases hd8 with h | h
  · have h2 : d % 2 = 1 := by omega
    have h4 : d % 4 = 1 := by omega
    simpa [h, h2, h4] using h3
  · have h2 : d % 2 = 1 := by omega
    have h4 : d % 4 = 3 := by omega
    simpa [h, h2, h4] using h3

/-- Second reciprocity computation. -/
lemma jacobi_case_two (p d : ℕ)
    (hres : (p % 4 = 1 ∧ (d % 8 = 1 ∨ d % 8 = 3)) ∨ (p % 4 = 3 ∧ d % 8 = 3))
    (hdvd : d ∣ 2 * p + 1) : J(-(d : ℤ) | p) = 1 := by
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hpd : J((p : ℤ) | d) = 1 := jacobi_p_d p d (by omega) hdvd
  rw [jacobi_neg, jacobiSym.at_neg_one hpodd]
  rcases hres with ⟨hp4, -⟩ | ⟨hp4, hd8⟩
  · rw [ZMod.χ₄_nat_one_mod_four hp4,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hdodd, hpd]; rfl
  · have hd4 : d % 4 = 3 := by omega
    rw [ZMod.χ₄_nat_three_mod_four hp4,
      jacobiSym.quadratic_reciprocity_three_mod_four hd4 hp4, hpd]; rfl

/-- Dirichlet in the shape we need. -/
lemma exists_prime_in_progression (N r : ℕ) (hN : 0 < N) (hr : r.Coprime (4 * N))
    (hlt : r < 4 * N) : ∃ p j : ℕ, p.Prime ∧ p = 4 * N * j + r := by
  obtain ⟨p, -, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * N) (a := r) (by omega) hr
  refine ⟨p, p / (4 * N), hp, ?_⟩
  have h1 := Nat.div_add_mod p (4 * N)
  have h2 : p % (4 * N) = r := by
    have : p % (4 * N) = r % (4 * N) := hmod
    rw [this, Nat.mod_eq_of_lt hlt]
  rw [h2] at h1
  exact h1.symm

/-- Coprimality from a linear relation. -/
lemma coprime_four_mul (N r a b : ℕ) (hodd : r % 2 = 1) (h : a * r + 1 = b * N) :
    r.Coprime (4 * N) := by
  apply Nat.Coprime.mul_right
  · have : Nat.Coprime r (2 ^ 2) :=
      Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd))
    simpa using this
  · have hg1 : Nat.gcd r N ∣ a * r := Dvd.dvd.mul_left (Nat.gcd_dvd_left r N) a
    have hg2 : Nat.gcd r N ∣ a * r + 1 := by
      rw [h]; exact Dvd.dvd.mul_left (Nat.gcd_dvd_right r N) b
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hg1).mp hg2)

/-- Lifting a root mod an odd `p` to a root mod `2 p`. -/
lemma lift_two (p d : ℕ) (hp2 : p % 2 = 1) (hd : d % 2 = 1) (b0 : ℤ)
    (h : (p : ℤ) ∣ b0 ^ 2 + d) : ∃ b : ℤ, (2 * p : ℤ) ∣ b ^ 2 + d := by
  obtain ⟨b, hb2, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (p : ℤ) ∣ b ^ 2 + d := by
    rcases Int.emod_two_eq_zero_or_one b0 with h0 | h1
    · refine ⟨b0 + p, by omega, ?_⟩
      have : (b0 + p) ^ 2 + (d : ℤ) = (b0 ^ 2 + d) + p * (2 * b0 + p) := by ring
      rw [this]
      exact dvd_add h (dvd_mul_right _ _)
    · exact ⟨b0, h1, h⟩
  refine ⟨b, ?_⟩
  have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
    have : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp2)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  apply hcop.mul_dvd _ hb
  obtain ⟨k, hk⟩ : ∃ k : ℤ, b = 2 * k + 1 := ⟨b / 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (d : ℤ) = 2 * m + 1 := ⟨(d : ℤ) / 2, by omega⟩
  exact ⟨2 * k ^ 2 + 2 * k + m + 1, by rw [hk, hm]; ring⟩

/-- The odd case, uniformly in the auxiliary data. -/
lemma arith_odd (N r c : ℕ) (hN : 2 ≤ N) (hrel : 2 * r + 1 = c * N) (hc : c % 2 = 1)
    (hres : (r % 4 = 1 ∧ (c % 8 = 1 ∨ c % 8 = 3)) ∨ (r % 4 = 3 ∧ c % 8 = 3))
    (hlt : r < 4 * N) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * N - 1 ∧ (d * N - 1) ∣ b ^ 2 + d := by
  have hcop : r.Coprime (4 * N) := coprime_four_mul N r 2 c (by omega) hrel
  obtain ⟨p, j, hp, hpeq⟩ := exists_prime_in_progression N r (by omega) hcop hlt
  have hp4 : p % 4 = r % 4 := by
    rw [hpeq, mul_assoc, Nat.mul_add_mod]
  have hdN : (8 * j + c) * N = 2 * p + 1 := by
    rw [hpeq]; linear_combination -hrel
  have hd8 : (8 * j + c) % 8 = c % 8 := by rw [Nat.mul_add_mod]
  have hjac : J(-((8 * j + c : ℕ) : ℤ) | p) = 1 :=
    jacobi_case_two p (8 * j + c) (by omega) ⟨N, hdN.symm⟩
  obtain ⟨b0, hb0⟩ := exists_sq_of_jacobi p (8 * j + c) hp hjac
  obtain ⟨b, hb⟩ := lift_two p (8 * j + c) (by omega) (by omega) b0 hb0
  have hdN' : (((8 * j + c : ℕ) : ℤ)) * N - 1 = 2 * p := by
    have : (((8 * j + c) * N : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hdN]
    push_cast at this ⊢
    linarith
  refine ⟨((8 * j + c : ℕ) : ℤ), b, ?_, ?_, ?_⟩
  · have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  · rw [hdN']
    have := hp.pos
    positivity
  · rw [hdN']; exact hb

/-- The case `N = 2` mod `4`. -/
lemma arith_even (N : ℕ) (hN : N % 4 = 2) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * N - 1 ∧ (d * N - 1) ∣ b ^ 2 + d := by
  obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
  have hcop : r.Coprime (4 * (r + 1)) := coprime_four_mul (r + 1) r 1 1 (by omega) (by ring)
  obtain ⟨p, j, hp, hpeq⟩ := exists_prime_in_progression (r + 1) r (by omega) hcop (by omega)
  have hp4 : p % 4 = 1 := by
    rw [hpeq, mul_assoc, Nat.mul_add_mod]; omega
  have hdN : (4 * j + 1) * (r + 1) = p + 1 := by
    rw [hpeq]; ring
  have hjac : J(-((4 * j + 1 : ℕ) : ℤ) | p) = 1 :=
    jacobi_case_one p (4 * j + 1) hp4 (by omega) ⟨r + 1, hdN.symm⟩
  obtain ⟨b, hb⟩ := exists_sq_of_jacobi p (4 * j + 1) hp hjac
  have hdN' : (((4 * j + 1 : ℕ) : ℤ)) * ((r + 1 : ℕ) : ℤ) - 1 = p := by
    have : (((4 * j + 1) * (r + 1) : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hdN]
    push_cast at this ⊢
    linarith
  refine ⟨((4 * j + 1 : ℕ) : ℤ), b, ?_, ?_, ?_⟩
  · have : 0 < 4 * j + 1 := by omega
    exact_mod_cast this
  · rw [hdN']
    exact_mod_cast hp.pos
  · rw [hdN']; exact hb

theorem arith_main (n : ℤ) (hn : 2 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * n - 1 ∧ (d * n - 1) ∣ b ^ 2 + d := by
  lift n to ℕ using by omega
  have hN : 2 ≤ n := by exact_mod_cast hn
  have hcases : n % 4 = 2 ∨ n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 := by omega
  rcases hcases with h | h | h | h
  · exact arith_even n h
  · exact arith_odd n ((3 * n - 1) / 2) 3 hN (by omega) (by omega) (by omega) (by omega)
  · exact arith_odd n ((n - 1) / 2) 1 hN (by omega) (by omega) (by omega) (by omega)
  · exact arith_odd n ((3 * n - 1) / 2) 3 hN (by omega) (by omega) (by omega) (by omega)

end ThreeSquares

/-! ## D_Main -/

namespace ThreeSquares


/-- A nonnegative integer that is not divisible by 4 and not 7 mod 8 is a sum of three squares. -/
theorem sum_three_sq_of_good (n : ℤ) (hn : 0 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  rcases lt_or_ge n 2 with hlt | hge
  · have h1 : n = 1 := by omega
    exact ⟨1, 0, 0, by rw [h1]; norm_num⟩
  · obtain ⟨d, b, hd, hdn, a11, ha11⟩ := arith_main n hge h4 h8
    have hpos : 0 < a11 := by
      have hb : 0 < b ^ 2 + d := by positivity
      rw [ha11] at hb
      by_contra hneg
      have : (d * n - 1) * a11 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdn.le (not_lt.mp hneg)
      linarith
    obtain ⟨u11, u12, u13, u21, u22, u23, u31, u32, u33, hU⟩ :=
      forms_main a11 b 1 (d * n - 1) 0 n hpos
        (by
          have e : a11 * (d * n - 1) - b ^ 2 = d := by linear_combination (-1 : ℤ) * ha11
          rw [e]; exact hd) (by linear_combination (-n) * ha11)
    refine ⟨u13, u23, u33, ?_⟩
    have := hU 0 0 1
    linear_combination -this

/-- Legendre's three-squares theorem. -/
theorem sum_three_squares_iff (n : ℕ) :
    (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) ↔ ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) := by
  constructor
  · rintro ⟨x, y, z, h⟩ ⟨a, b, rfl⟩
    exact not_sum_three_sq_of_form a b x y z h
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, 0, 0, by norm_num⟩
    · obtain ⟨a, m, rfl, hm4⟩ := exists_form_decomp n hn
      have hm8 : m % 8 ≠ 7 := by
        intro h7
        exact h ⟨a, m / 8, by congr 1; omega⟩
      have hm : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ) :=
        sum_three_sq_of_good m (by positivity) (by omega) (by omega)
      clear h hn
      induction a with
      | zero => simpa using hm
      | succ a ih =>
        have := sum_three_sq_four_mul _ ih
        have e : ((4 ^ (a + 1) * m : ℕ) : ℤ) = 4 * ((4 ^ a * m : ℕ) : ℤ) := by
          push_cast; ring
        rw [e]
        exact this


end ThreeSquares

namespace Ramanujan54

open ThreeSquares
open scoped NumberTheorySymbols

private def IsForm (q f : ℤ → ℤ → ℤ → ℤ) : Prop :=
  ∃ u11 u12 u13 u21 u22 u23 u31 u32 u33 : ℤ, ∀ x y z : ℤ,
    f x y z = q (u11 * x + u12 * y + u13 * z)
                (u21 * x + u22 * y + u23 * z)
                (u31 * x + u32 * y + u33 * z)

private theorem IsForm.of_subst {q f g : ℤ → ℤ → ℤ → ℤ}
    (m11 m12 m13 m21 m22 m23 m31 m32 m33 : ℤ)
    (hfg : ∀ x y z : ℤ, f x y z = g (m11 * x + m12 * y + m13 * z)
      (m21 * x + m22 * y + m23 * z) (m31 * x + m32 * y + m33 * z))
    (h : IsForm q g) : IsForm q f := by
  obtain ⟨u11, u12, u13, u21, u22, u23, u31, u32, u33, hu⟩ := h
  refine ⟨u11 * m11 + u12 * m21 + u13 * m31, u11 * m12 + u12 * m22 + u13 * m32,
    u11 * m13 + u12 * m23 + u13 * m33, u21 * m11 + u22 * m21 + u23 * m31,
    u21 * m12 + u22 * m22 + u23 * m32, u21 * m13 + u22 * m23 + u23 * m33,
    u31 * m11 + u32 * m21 + u33 * m31, u31 * m12 + u32 * m22 + u33 * m32,
    u31 * m13 + u32 * m23 + u33 * m33, ?_⟩
  intro x y z
  rw [hfg, hu]
  congr 1 <;> ring

private def det3 (a11 a12 a13 a22 a23 a33 : ℤ) : ℤ :=
  a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2

private def adjForm (a11 a12 a13 a22 a23 a33 x y z : ℤ) : ℤ :=
  (a22 * a33 - a23 ^ 2) * x ^ 2 +
  (a11 * a33 - a13 ^ 2) * y ^ 2 +
  (a11 * a22 - a12 ^ 2) * z ^ 2 +
  2 * (a13 * a23 - a12 * a33) * x * y +
  2 * (a12 * a23 - a13 * a22) * x * z +
  2 * (a12 * a13 - a11 * a23) * y * z

private theorem adjForm_mul_adj22 (a11 a12 a13 a22 a23 a33 x y z : ℤ) :
    (a11 * a33 - a13 ^ 2) * adjForm a11 a12 a13 a22 a23 a33 x y z -
      ((a13 * a23 - a12 * a33) * x + (a11 * a33 - a13 ^ 2) * y + (a12 * a13 - a11 * a23) * z) ^ 2 =
      det3 a11 a12 a13 a22 a23 a33 * (a33 * x ^ 2 - 2 * a13 * x * z + a11 * z ^ 2) := by
  simp only [adjForm, det3]; ring

private theorem adjForm_mul_adj33 (a11 a12 a13 a22 a23 a33 x y z : ℤ) :
    (a11 * a22 - a12 ^ 2) * adjForm a11 a12 a13 a22 a23 a33 x y z -
      ((a12 * a23 - a13 * a22) * x + (a12 * a13 - a11 * a23) * y + (a11 * a22 - a12 ^ 2) * z) ^ 2 =
      det3 a11 a12 a13 a22 a23 a33 * (a22 * x ^ 2 - 2 * a12 * x * y + a11 * y ^ 2) := by
  simp only [adjForm, det3]; ring

private theorem tform_step_eq (a11 a12 a13 a22 a23 a33 p q r s k x y z : ℤ)
    (hd : p * s - q * r = 1) :
    let b12 := a12 * p + a13 * r
    let b13 := a12 * q + a13 * s
    let b22 := a22 * p ^ 2 + 2 * a23 * p * r + a33 * r ^ 2
    let b23 := a22 * p * q + a23 * (p * s + q * r) + a33 * r * s
    let b33 := a22 * q ^ 2 + 2 * a23 * q * s + a33 * s ^ 2
    let c12 := b12 - k * a11
    let c22 := b22 - 2 * k * b12 + k ^ 2 * a11
    let c23 := b23 - k * b13
    tform a11 a12 a13 a22 a23 a33 x y z =
      tform c22 c12 c23 a11 b13 b33 (s * y - q * z) (x + k * s * y - k * q * z) (-r * y + p * z) := by
  dsimp only [tform]
  linear_combination
    (-(a22 * y ^ 2 + 2 * a23 * y * z + a33 * z ^ 2) * (p * s - q * r + 1) -
      2 * x * (a12 * y + a13 * z)) * hd

private theorem adjForm_step_eq (a11 a12 a13 a22 a23 a33 p q r s k x y z : ℤ)
    (hd : p * s - q * r = 1) :
    let b12 := a12 * p + a13 * r
    let b13 := a12 * q + a13 * s
    let b22 := a22 * p ^ 2 + 2 * a23 * p * r + a33 * r ^ 2
    let b23 := a22 * p * q + a23 * (p * s + q * r) + a33 * r * s
    let b33 := a22 * q ^ 2 + 2 * a23 * q * s + a33 * s ^ 2
    let c12 := b12 - k * a11
    let c22 := b22 - 2 * k * b12 + k ^ 2 * a11
    let c23 := b23 - k * b13
    adjForm a11 a12 a13 a22 a23 a33 x y z =
      adjForm c22 c12 c23 a11 b13 b33 (-k * x + p * y + r * z) x (q * y + s * z) := by
  intro b12 b13 b22 b23 b33 c12 c22 c23
  have h : adjForm c22 c12 c23 a11 b13 b33 (-k * x + p * y + r * z) x (q * y + s * z) =
      (p * s - q * r) ^ 2 * adjForm a11 a12 a13 a22 a23 a33 x y z := by
    dsimp only [b12, b13, b22, b23, b33, c12, c22, c23, adjForm]; ring
  rw [h, hd]; ring

private theorem tform_one_eq (a12 a13 a22 a23 a33 p q r s x y z : ℤ)
    (hd : p * s - q * r = 1) :
    let A' := bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p r
    let B' := bB (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p q r s
    let C' := bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) q s
    tform 1 a12 a13 a22 a23 a33 x y z =
      tform 1 0 0 A' B' C' (x + a12 * y + a13 * z) (s * y - q * z) (-r * y + p * z) := by
  dsimp only [tform, bA, bB]
  linear_combination
    (-((a22 - a12 ^ 2) * y ^ 2 + 2 * (a23 - a12 * a13) * y * z + (a33 - a13 ^ 2) * z ^ 2) *
      (p * s - q * r + 1)) * hd

private theorem adjForm_one_eq (a12 a13 a22 a23 a33 p q r s x y z : ℤ)
    (hd : p * s - q * r = 1) :
    let A' := bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p r
    let B' := bB (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p q r s
    let C' := bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) q s
    adjForm 1 a12 a13 a22 a23 a33 x y z =
      adjForm 1 0 0 A' B' C' x (-(a12 * p + a13 * r) * x + p * y + r * z)
        (-(a12 * q + a13 * s) * x + q * y + s * z) := by
  intro A' B' C'
  have h : adjForm 1 0 0 A' B' C' x (-(a12 * p + a13 * r) * x + p * y + r * z)
      (-(a12 * q + a13 * s) * x + q * y + s * z) =
      (p * s - q * r) ^ 2 * adjForm 1 a12 a13 a22 a23 a33 x y z := by
    dsimp only [A', B', C', adjForm, bA, bB]; ring
  rw [h, hd]; ring

private theorem det3_step_eq (a11 a12 a13 a22 a23 a33 p q r s k : ℤ)
    (hd : p * s - q * r = 1) :
    let b12 := a12 * p + a13 * r
    let b13 := a12 * q + a13 * s
    let b22 := a22 * p ^ 2 + 2 * a23 * p * r + a33 * r ^ 2
    let b23 := a22 * p * q + a23 * (p * s + q * r) + a33 * r * s
    let b33 := a22 * q ^ 2 + 2 * a23 * q * s + a33 * s ^ 2
    let c12 := b12 - k * a11
    let c22 := b22 - 2 * k * b12 + k ^ 2 * a11
    let c23 := b23 - k * b13
    det3 c22 c12 c23 a11 b13 b33 = det3 a11 a12 a13 a22 a23 a33 := by
  dsimp only [det3]
  have e : (a22 * p ^ 2 + 2 * a23 * p * r + a33 * r ^ 2 - 2 * k * (a12 * p + a13 * r) + k ^ 2 * a11) *
      a11 * (a22 * q ^ 2 + 2 * a23 * q * s + a33 * s ^ 2) +
      2 * (a12 * p + a13 * r - k * a11) * (a22 * p * q + a23 * (p * s + q * r) + a33 * r * s -
        k * (a12 * q + a13 * s)) * (a12 * q + a13 * s) -
      (a22 * p ^ 2 + 2 * a23 * p * r + a33 * r ^ 2 - 2 * k * (a12 * p + a13 * r) + k ^ 2 * a11) *
        (a12 * q + a13 * s) ^ 2 -
      a11 * (a22 * p * q + a23 * (p * s + q * r) + a33 * r * s - k * (a12 * q + a13 * s)) ^ 2 -
      (a22 * q ^ 2 + 2 * a23 * q * s + a33 * s ^ 2) * (a12 * p + a13 * r - k * a11) ^ 2 =
      (a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2) *
        (p * s - q * r) ^ 2 := by ring
  rw [e, hd]; ring

private theorem aux_lt_of_cube (D a c22 c12 A : ℤ) (hpos_a : 0 < a)
    (hcub : 64 * D < 27 * a ^ 3)
    (hminor : c22 * a - c12 ^ 2 = A) (hpos : 0 < A) (hbound : 3 * A ^ 2 ≤ 4 * (a * D))
    (hk1 : -a ≤ 2 * c12) (hk2 : 2 * c12 ≤ a) : c22 < a := by
  by_contra h
  rw [not_lt] at h
  have e0 : 0 ≤ (a - 2 * c12) * (a + 2 * c12) := mul_nonneg (by linarith) (by linarith)
  have e2 : a * a ≤ c22 * a := mul_le_mul_of_nonneg_right h hpos_a.le
  have e3 : 3 * a ^ 2 ≤ 4 * A := by nlinarith
  have e4 : 9 * a ^ 4 ≤ 16 * A ^ 2 := by nlinarith
  have e5 : 27 * a ^ 4 ≤ 64 * a * D := by nlinarith
  nlinarith

-- =========================================================================
-- Determinant 3: x^2 + y^2 + 3 z^2
-- =========================================================================

private def q113 (x y z : ℤ) : ℤ := x ^ 2 + y ^ 2 + 3 * z ^ 2

private theorem form_122_no_5mod8 (x y z : ℤ) :
    (x ^ 2 + 2 * y ^ 2 + 2 * y * z + 2 * z ^ 2) % 8 ≠ 5 := by
  have hx := sq_mod_eight x
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  have hz : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  have h2 : (2 * (y ^ 2 + y * z + z ^ 2)) % 8 = 0 ∨
      (2 * (y ^ 2 + y * z + z ^ 2)) % 8 = 2 ∨
      (2 * (y ^ 2 + y * z + z ^ 2)) % 8 = 6 := by
    have h4 : (y ^ 2 + y * z + z ^ 2) % 4 = 0 ∨ (y ^ 2 + y * z + z ^ 2) % 4 = 1 ∨
        (y ^ 2 + y * z + z ^ 2) % 4 = 3 := by
      rcases hy with hy | hy | hy | hy <;> rcases hz with hz | hz | hz | hz <;>
        simp [pow_two, Int.add_emod, Int.mul_emod, hy, hz]
    omega
  have heq : x ^ 2 + 2 * y ^ 2 + 2 * y * z + 2 * z ^ 2 = x ^ 2 + 2 * (y ^ 2 + y * z + z ^ 2) := by ring
  rw [heq]
  rcases hx with hx | hx | hx <;> rcases h2 with h2 | h2 | h2 <;> omega

private theorem tern_one_det3 (a12 a13 a22 a23 a33 : ℤ)
    (h2 : 0 < a22 - a12 ^ 2) (h3 : det3 1 a12 a13 a22 a23 a33 = 3)
    (h5 : ∃ x y z : ℤ, tform 1 a12 a13 a22 a23 a33 x y z % 8 = 5) :
    IsForm q113 (tform 1 a12 a13 a22 a23 a33) := by
  have hD : (a22 - a12 ^ 2) * (a33 - a13 ^ 2) - (a23 - a12 * a13) ^ 2 = 3 := by
    simp only [det3] at h3; linear_combination h3
  obtain ⟨p, q, r, s, hd, hpos, hl, hu, hle, hdet⟩ :=
    bred_bound (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) h2 (by rw [hD]; norm_num)
  rw [hD] at hdet
  set A' := bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p r
  set B' := bB (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p q r s
  set C' := bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) q s
  have hA_sq : 3 * A' ^ 2 ≤ 12 := aux_bound A' B' C' 3 hpos hl hu hle hdet
  have hA_le : A' ≤ 2 := by nlinarith
  have hA_cases : A' = 1 ∨ A' = 2 := by omega
  rcases hA_cases with hA1 | hA2
  · have hB0 : B' = 0 := by omega
    have hC3 : C' = 3 := by nlinarith
    refine ⟨1, a12, a13, 0, s, -q, 0, -r, p, ?_⟩
    intro x y z
    rw [tform_one_eq a12 a13 a22 a23 a33 p q r s x y z hd]
    change tform 1 0 0 A' B' C' _ _ _ = q113 _ _ _
    rw [hA1, hB0, hC3]; simp only [tform, q113]; ring
  · exfalso
    have hB_cases : B' = -1 ∨ B' = 0 ∨ B' = 1 := by omega
    rcases hB_cases with hBm | hB0 | hBp
    · have hC2 : C' = 2 := by nlinarith
      obtain ⟨x, y, z, hmod⟩ := h5
      rw [tform_one_eq a12 a13 a22 a23 a33 p q r s x y z hd] at hmod
      change tform 1 0 0 A' B' C' _ _ _ % 8 = 5 at hmod
      rw [hA2, hBm, hC2] at hmod
      have heq : tform 1 0 0 2 (-1) 2 (x + a12 * y + a13 * z) (s * y - q * z) (-r * y + p * z) =
          (x + a12 * y + a13 * z) ^ 2 + 2 * (s * y - q * z) ^ 2 +
            2 * (s * y - q * z) * (-(-r * y + p * z)) + 2 * (-(-r * y + p * z)) ^ 2 := by
        simp only [tform]; ring
      rw [heq] at hmod
      exact form_122_no_5mod8 _ _ _ hmod
    · rw [hA2, hB0] at hdet; omega
    · have hC2 : C' = 2 := by nlinarith
      obtain ⟨x, y, z, hmod⟩ := h5
      rw [tform_one_eq a12 a13 a22 a23 a33 p q r s x y z hd] at hmod
      change tform 1 0 0 A' B' C' _ _ _ % 8 = 5 at hmod
      rw [hA2, hBp, hC2] at hmod
      have heq : tform 1 0 0 2 1 2 (x + a12 * y + a13 * z) (s * y - q * z) (-r * y + p * z) =
          (x + a12 * y + a13 * z) ^ 2 + 2 * (s * y - q * z) ^ 2 +
            2 * (s * y - q * z) * (-r * y + p * z) + 2 * (-r * y + p * z) ^ 2 := by
        simp only [tform]; ring
      rw [heq] at hmod
      exact form_122_no_5mod8 _ _ _ hmod

private theorem tern_det3 : ∀ n : ℕ, ∀ a11 a12 a13 a22 a23 a33 : ℤ,
    a11 ≤ n → 0 < a11 → 0 < a11 * a22 - a12 ^ 2 → det3 a11 a12 a13 a22 a23 a33 = 3 →
    (∃ x y z : ℤ, tform a11 a12 a13 a22 a23 a33 x y z % 8 = 5) →
    IsForm q113 (tform a11 a12 a13 a22 a23 a33) := by
  intro n
  induction n with
  | zero => intro a11 _ _ _ _ _ h0 h1 _ _ _; exfalso; omega
  | succ n ih =>
    intro a11 a12 a13 a22 a23 a33 hn h1 h2 h3 h5
    by_cases hone : a11 = 1
    · subst hone; exact tern_one_det3 a12 a13 a22 a23 a33 (by linarith) h3 h5
    have hge : 2 ≤ a11 := by omega
    have hD : (a11 * a22 - a12 ^ 2) * (a11 * a33 - a13 ^ 2) - (a11 * a23 - a12 * a13) ^ 2 =
        a11 * 3 := by simp only [det3] at h3; linear_combination a11 * h3
    obtain ⟨p, q, r, s, hd, hpos, hl, hu, hle, hdet⟩ :=
      bred_bound (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) h2
        (by rw [hD]; positivity)
    rw [hD] at hdet
    set b12 := a12 * p + a13 * r
    set b13 := a12 * q + a13 * s
    set b22 := a22 * p ^ 2 + 2 * a23 * p * r + a33 * r ^ 2
    set b23 := a22 * p * q + a23 * (p * s + q * r) + a33 * r * s
    set b33 := a22 * q ^ 2 + 2 * a23 * q * s + a33 * s ^ 2
    obtain ⟨k, hk1, hk2⟩ := round_exists a11 b12 h1
    set c12 := b12 - k * a11
    set c22 := b22 - 2 * k * b12 + k ^ 2 * a11
    set c23 := b23 - k * b13
    set A' := bA (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) p r
    set B' := bB (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) p q r s
    set C' := bA (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) q s
    have hbound : 3 * A' ^ 2 ≤ 4 * (a11 * 3) := aux_bound A' B' C' (a11 * 3) hpos hl hu hle hdet
    have hminor : c22 * a11 - c12 ^ 2 = A' := by
      simp only [c22, c12, b22, b12, A', bA]; ring
    have hc22pos : 0 < c22 := by
      by_contra h; rw [not_lt] at h
      nlinarith [mul_nonneg h1.le (neg_nonneg.mpr h), sq_nonneg c12]
    have hlt : c22 < a11 :=
      aux_lt_of_cube 3 a11 c22 c12 A' h1
        (by have hsq : 4 ≤ a11 ^ 2 := by nlinarith
            nlinarith) hminor hpos hbound hk1 hk2
    have hdet3 : det3 c22 c12 c23 a11 b13 b33 = 3 := by
      rw [det3_step_eq a11 a12 a13 a22 a23 a33 p q r s k hd, h3]
    have h5' : ∃ x y z : ℤ, tform c22 c12 c23 a11 b13 b33 x y z % 8 = 5 := by
      obtain ⟨x, y, z, hx⟩ := h5
      rw [tform_step_eq a11 a12 a13 a22 a23 a33 p q r s k x y z hd] at hx
      exact ⟨_, _, _, hx⟩
    have hIH := ih c22 c12 c23 a11 b13 b33 (by omega) hc22pos (by rw [hminor]; exact hpos) hdet3 h5'
    exact IsForm.of_subst 0 s (-q) 1 (k * s) (-(k * q)) 0 (-r) p
      (fun x y z => by rw [tform_step_eq a11 a12 a13 a22 a23 a33 p q r s k x y z hd]; congr 1 <;> ring) hIH

-- =========================================================================
-- Determinant 5: x^2 + 2 y^2 + 2 y z + 3 z^2  (gives 2 m = u^2 + 2 v^2 + 5 w^2)
-- =========================================================================

private def q123_d5 (x y z : ℤ) : ℤ := x ^ 2 + 2 * y ^ 2 + 2 * y * z + 3 * z ^ 2

private theorem form_115_no_3mod8 (x y z : ℤ) :
    (x ^ 2 + y ^ 2 + 5 * z ^ 2) % 8 ≠ 3 := by
  rcases sq_mod_eight x with hx | hx | hx <;>
  rcases sq_mod_eight y with hy | hy | hy <;>
  rcases sq_mod_eight z with hz | hz | hz <;> omega

private theorem tern_one_det5 (a12 a13 a22 a23 a33 : ℤ)
    (h2 : 0 < a22 - a12 ^ 2) (h3 : det3 1 a12 a13 a22 a23 a33 = 5)
    (h3m8 : ∃ x y z : ℤ, tform 1 a12 a13 a22 a23 a33 x y z % 8 = 3) :
    IsForm q123_d5 (tform 1 a12 a13 a22 a23 a33) := by
  have hD : (a22 - a12 ^ 2) * (a33 - a13 ^ 2) - (a23 - a12 * a13) ^ 2 = 5 := by
    simp only [det3] at h3; linear_combination h3
  obtain ⟨p, q, r, s, hd, hpos, hl, hu, hle, hdet⟩ :=
    bred_bound (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) h2 (by rw [hD]; norm_num)
  rw [hD] at hdet
  set A' := bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p r
  set B' := bB (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p q r s
  set C' := bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) q s
  have hA_sq : 3 * A' ^ 2 ≤ 20 := aux_bound A' B' C' 5 hpos hl hu hle hdet
  have hA_le : A' ≤ 2 := by nlinarith
  have hA_cases : A' = 1 ∨ A' = 2 := by omega
  rcases hA_cases with hA1 | hA2
  · exfalso
    have hB0 : B' = 0 := by omega
    have hC5 : C' = 5 := by nlinarith
    obtain ⟨x, y, z, hmod⟩ := h3m8
    rw [tform_one_eq a12 a13 a22 a23 a33 p q r s x y z hd] at hmod
    change tform 1 0 0 A' B' C' _ _ _ % 8 = 3 at hmod
    rw [hA1, hB0, hC5] at hmod
    have heq : tform 1 0 0 1 0 5 (x + a12 * y + a13 * z) (s * y - q * z) (-r * y + p * z) =
        (x + a12 * y + a13 * z) ^ 2 + (s * y - q * z) ^ 2 + 5 * (-r * y + p * z) ^ 2 := by
      simp only [tform]; ring
    rw [heq] at hmod
    exact form_115_no_3mod8 _ _ _ hmod
  · have hB_cases : B' = -1 ∨ B' = 0 ∨ B' = 1 := by omega
    rcases hB_cases with hBm | hB0 | hBp
    · have hC3 : C' = 3 := by nlinarith
      refine ⟨1, a12, a13, 0, s, -q, 0, r, -p, ?_⟩
      intro x y z
      rw [tform_one_eq a12 a13 a22 a23 a33 p q r s x y z hd]
      change tform 1 0 0 A' B' C' _ _ _ = q123_d5 _ _ _
      rw [hA2, hBm, hC3]; simp only [tform, q123_d5]; ring
    · rw [hA2, hB0] at hdet; omega
    · have hC3 : C' = 3 := by nlinarith
      refine ⟨1, a12, a13, 0, s, -q, 0, -r, p, ?_⟩
      intro x y z
      rw [tform_one_eq a12 a13 a22 a23 a33 p q r s x y z hd]
      change tform 1 0 0 A' B' C' _ _ _ = q123_d5 _ _ _
      rw [hA2, hBp, hC3]; simp only [tform, q123_d5]; ring

private theorem tern_det5 : ∀ n : ℕ, ∀ a11 a12 a13 a22 a23 a33 : ℤ,
    a11 ≤ n → 0 < a11 → 0 < a11 * a22 - a12 ^ 2 → det3 a11 a12 a13 a22 a23 a33 = 5 →
    (∃ x y z : ℤ, tform a11 a12 a13 a22 a23 a33 x y z % 8 = 3) →
    IsForm q123_d5 (tform a11 a12 a13 a22 a23 a33) := by
  intro n
  induction n with
  | zero => intro a11 _ _ _ _ _ h0 h1 _ _ _; exfalso; omega
  | succ n ih =>
    intro a11 a12 a13 a22 a23 a33 hn h1 h2 h3 h3m8
    by_cases hone : a11 = 1
    · subst hone; exact tern_one_det5 a12 a13 a22 a23 a33 (by linarith) h3 h3m8
    have hD : (a11 * a22 - a12 ^ 2) * (a11 * a33 - a13 ^ 2) - (a11 * a23 - a12 * a13) ^ 2 =
        a11 * 5 := by simp only [det3] at h3; linear_combination a11 * h3
    obtain ⟨p, q, r, s, hd, hpos, hl, hu, hle, hdet⟩ :=
      bred_bound (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) h2
        (by rw [hD]; positivity)
    rw [hD] at hdet
    set b12 := a12 * p + a13 * r
    set b13 := a12 * q + a13 * s
    set b22 := a22 * p ^ 2 + 2 * a23 * p * r + a33 * r ^ 2
    set b23 := a22 * p * q + a23 * (p * s + q * r) + a33 * r * s
    set b33 := a22 * q ^ 2 + 2 * a23 * q * s + a33 * s ^ 2
    obtain ⟨k, hk1, hk2⟩ := round_exists a11 b12 h1
    set c12 := b12 - k * a11
    set c22 := b22 - 2 * k * b12 + k ^ 2 * a11
    set c23 := b23 - k * b13
    set A' := bA (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) p r
    set B' := bB (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) p q r s
    set C' := bA (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) q s
    have hbound : 3 * A' ^ 2 ≤ 4 * (a11 * 5) := aux_bound A' B' C' (a11 * 5) hpos hl hu hle hdet
    have hminor : c22 * a11 - c12 ^ 2 = A' := by
      simp only [c22, c12, b22, b12, A', bA]; ring
    have hc22pos : 0 < c22 := by
      by_contra h; rw [not_lt] at h
      nlinarith [mul_nonneg h1.le (neg_nonneg.mpr h), sq_nonneg c12]
    have hlt : c22 < a11 := by
      by_cases h2a : a11 = 2
      · subst h2a
        have hA_le : A' ≤ 3 := by nlinarith
        by_cases hA3 : A' = 3
        · exfalso
          have hB_cases : B' = -1 ∨ B' = 0 ∨ B' = 1 := by omega
          rcases hB_cases with hB | hB | hB <;> (rw [hA3, hB] at hdet; omega)
        · have hc12 : c12 = -1 ∨ c12 = 0 ∨ c12 = 1 := by omega
          rcases hc12 with h | h | h <;> (rw [h] at hminor; omega)
      · exact aux_lt_of_cube 5 a11 c22 c12 A' h1
          (by have h3a : 3 ≤ a11 := by omega
              have hsq : 9 ≤ a11 ^ 2 := by nlinarith
              nlinarith) hminor hpos hbound hk1 hk2
    have hdet3 : det3 c22 c12 c23 a11 b13 b33 = 5 := by
      rw [det3_step_eq a11 a12 a13 a22 a23 a33 p q r s k hd, h3]
    have h3m8' : ∃ x y z : ℤ, tform c22 c12 c23 a11 b13 b33 x y z % 8 = 3 := by
      obtain ⟨x, y, z, hx⟩ := h3m8
      rw [tform_step_eq a11 a12 a13 a22 a23 a33 p q r s k x y z hd] at hx
      exact ⟨_, _, _, hx⟩
    have hIH := ih c22 c12 c23 a11 b13 b33 (by omega) hc22pos (by rw [hminor]; exact hpos) hdet3 h3m8'
    exact IsForm.of_subst 0 s (-q) 1 (k * s) (-(k * q)) 0 (-r) p
      (fun x y z => by rw [tform_step_eq a11 a12 a13 a22 a23 a33 p q r s k x y z hd]; congr 1 <;> ring) hIH

-- =========================================================================
-- Determinant 6: x^2 + 2 y^2 + 3 z^2  (unique class with adjForm mod 3 = 2)
-- =========================================================================

private def q123 (x y z : ℤ) : ℤ := x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2

private theorem sq_mod_three (u : ℤ) : u ^ 2 % 3 = 0 ∨ u ^ 2 % 3 = 1 := by
  have h : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [pow_two, Int.mul_emod, h]

private theorem no_adj_mod3_eq2_of_adj22_eq4 (a11 a12 a13 a22 a23 a33 : ℤ)
    (hd : det3 a11 a12 a13 a22 a23 a33 = 6) (hC : a11 * a33 - a13 ^ 2 = 4)
    (x y z : ℤ) : adjForm a11 a12 a13 a22 a23 a33 x y z % 3 ≠ 2 := by
  have hid := adjForm_mul_adj22 a11 a12 a13 a22 a23 a33 x y z
  rw [hd, hC] at hid
  set L := (a13 * a23 - a12 * a33) * x + 4 * y + (a12 * a13 - a11 * a23) * z
  have hsq := sq_mod_three L
  have hmod : (4 * adjForm a11 a12 a13 a22 a23 a33 x y z - L ^ 2) % 3 = 0 := by
    have : 4 * adjForm a11 a12 a13 a22 a23 a33 x y z - L ^ 2 =
        3 * (2 * (a33 * x ^ 2 - 2 * a13 * x * z + a11 * z ^ 2)) := by linear_combination hid
    rw [this]; omega
  rcases hsq with h | h <;> omega

private theorem tern_one_det6 (a12 a13 a22 a23 a33 : ℤ)
    (h2 : 0 < a22 - a12 ^ 2) (h3 : det3 1 a12 a13 a22 a23 a33 = 6)
    (hadj : ∃ x y z : ℤ, adjForm 1 a12 a13 a22 a23 a33 x y z % 3 = 2) :
    IsForm q123 (tform 1 a12 a13 a22 a23 a33) := by
  have hD : (a22 - a12 ^ 2) * (a33 - a13 ^ 2) - (a23 - a12 * a13) ^ 2 = 6 := by
    simp only [det3] at h3; linear_combination h3
  obtain ⟨p, q, r, s, hd, hpos, hl, hu, hle, hdet⟩ :=
    bred_bound (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) h2 (by rw [hD]; norm_num)
  rw [hD] at hdet
  set A' := bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p r
  set B' := bB (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p q r s
  set C' := bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) q s
  have hA_sq : 3 * A' ^ 2 ≤ 24 := aux_bound A' B' C' 6 hpos hl hu hle hdet
  have hA_le : A' ≤ 2 := by nlinarith
  have hA_cases : A' = 1 ∨ A' = 2 := by omega
  rcases hA_cases with hA1 | hA2
  · exfalso
    have hB0 : B' = 0 := by omega
    have hC6 : C' = 6 := by nlinarith
    obtain ⟨x, y, z, hmod⟩ := hadj
    rw [adjForm_one_eq a12 a13 a22 a23 a33 p q r s x y z hd] at hmod
    change adjForm 1 0 0 A' B' C' _ _ _ % 3 = 2 at hmod
    rw [hA1, hB0, hC6] at hmod
    simp only [adjForm] at hmod
    have hsq := sq_mod_three (-(a12 * q + a13 * s) * x + q * y + s * z)
    rcases hsq with h | h <;> omega
  · have hB_cases : B' = -1 ∨ B' = 0 ∨ B' = 1 := by omega
    rcases hB_cases with hBm | hB0 | hBp
    · rw [hA2, hBm] at hdet; omega
    · have hC3 : C' = 3 := by nlinarith
      refine ⟨1, a12, a13, 0, s, -q, 0, -r, p, ?_⟩
      intro x y z
      rw [tform_one_eq a12 a13 a22 a23 a33 p q r s x y z hd]
      change tform 1 0 0 A' B' C' _ _ _ = q123 _ _ _
      rw [hA2, hB0, hC3]; simp only [tform, q123]; ring
    · rw [hA2, hBp] at hdet; omega

private theorem tern_det6 : ∀ n : ℕ, ∀ a11 a12 a13 a22 a23 a33 : ℤ,
    a11 ≤ n → 0 < a11 → 0 < a11 * a22 - a12 ^ 2 → det3 a11 a12 a13 a22 a23 a33 = 6 →
    (∃ x y z : ℤ, adjForm a11 a12 a13 a22 a23 a33 x y z % 3 = 2) →
    IsForm q123 (tform a11 a12 a13 a22 a23 a33) := by
  intro n
  induction n with
  | zero => intro a11 _ _ _ _ _ h0 h1 _ _ _; exfalso; omega
  | succ n ih =>
    intro a11 a12 a13 a22 a23 a33 hn h1 h2 h3 hadj
    by_cases hone : a11 = 1
    · subst hone; exact tern_one_det6 a12 a13 a22 a23 a33 (by linarith) h3 hadj
    have hD : (a11 * a22 - a12 ^ 2) * (a11 * a33 - a13 ^ 2) - (a11 * a23 - a12 * a13) ^ 2 =
        a11 * 6 := by simp only [det3] at h3; linear_combination a11 * h3
    obtain ⟨p, q, r, s, hd, hpos, hl, hu, hle, hdet⟩ :=
      bred_bound (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) h2
        (by rw [hD]; positivity)
    rw [hD] at hdet
    set b12 := a12 * p + a13 * r
    set b13 := a12 * q + a13 * s
    set b22 := a22 * p ^ 2 + 2 * a23 * p * r + a33 * r ^ 2
    set b23 := a22 * p * q + a23 * (p * s + q * r) + a33 * r * s
    set b33 := a22 * q ^ 2 + 2 * a23 * q * s + a33 * s ^ 2
    obtain ⟨k, hk1, hk2⟩ := round_exists a11 b12 h1
    set c12 := b12 - k * a11
    set c22 := b22 - 2 * k * b12 + k ^ 2 * a11
    set c23 := b23 - k * b13
    set A' := bA (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) p r
    set B' := bB (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) p q r s
    set C' := bA (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) q s
    have hbound : 3 * A' ^ 2 ≤ 4 * (a11 * 6) := aux_bound A' B' C' (a11 * 6) hpos hl hu hle hdet
    have hminor : c22 * a11 - c12 ^ 2 = A' := by
      simp only [c22, c12, b22, b12, A', bA]; ring
    have hCminor : a11 * b33 - b13 ^ 2 = C' := by
      simp only [b33, b13, C', bA]; ring
    have hc22pos : 0 < c22 := by
      by_contra h; rw [not_lt] at h
      nlinarith [mul_nonneg h1.le (neg_nonneg.mpr h), sq_nonneg c12]
    have hdet3 : det3 c22 c12 c23 a11 b13 b33 = 6 := by
      rw [det3_step_eq a11 a12 a13 a22 a23 a33 p q r s k hd, h3]
    have hadj' : ∃ x y z : ℤ, adjForm c22 c12 c23 a11 b13 b33 x y z % 3 = 2 := by
      obtain ⟨x, y, z, hx⟩ := hadj
      rw [adjForm_step_eq a11 a12 a13 a22 a23 a33 p q r s k x y z hd] at hx
      exact ⟨_, _, _, hx⟩
    have hlt : c22 < a11 := by
      by_cases h2a : a11 = 2
      · subst h2a
        have hA_le : A' ≤ 4 := by nlinarith
        by_cases hA_big : 3 ≤ A'
        · exfalso
          have hC4 : C' = 4 := by
            have hA34 : A' = 3 ∨ A' = 4 := by omega
            rcases hA34 with hA3 | hA4
            · have hB_c : B' = -1 ∨ B' = 0 ∨ B' = 1 := by omega
              rcases hB_c with hB | hB | hB <;> (rw [hA3, hB] at hdet; omega)
            · have hB_c : B' = -2 ∨ B' = -1 ∨ B' = 0 ∨ B' = 1 ∨ B' = 2 := by omega
              rcases hB_c with hB | hB | hB | hB | hB <;> (rw [hA4, hB] at hdet; rw [hA4] at hle; omega)
          -- In (c22, c12, c23, 2, b13, b33), swap x <-> y gives (2, c12, b13, c22, c23, b33) with a11*b33 - b13^2 = C' = 4!
          obtain ⟨x, y, z, hx⟩ := hadj'
          have hswap_det : det3 2 c12 b13 c22 c23 b33 = 6 := by
            simp only [det3] at hdet3 ⊢; linear_combination hdet3
          have hswap_adj : adjForm 2 c12 b13 c22 c23 b33 y x z = adjForm c22 c12 c23 2 b13 b33 x y z := by
            simp only [adjForm]; ring
          exact no_adj_mod3_eq2_of_adj22_eq4 2 c12 b13 c22 c23 b33 hswap_det (by rw [hCminor, hC4]) y x z
            (by rw [hswap_adj]; exact hx)
        · have hc12 : c12 = -1 ∨ c12 = 0 ∨ c12 = 1 := by omega
          rcases hc12 with h | h | h <;> (rw [h] at hminor; omega)
      · exact aux_lt_of_cube 6 a11 c22 c12 A' h1
          (by have h3a : 3 ≤ a11 := by omega
              have hsq : 9 ≤ a11 ^ 2 := by nlinarith
              nlinarith) hminor hpos hbound hk1 hk2
    have hIH := ih c22 c12 c23 a11 b13 b33 (by omega) hc22pos (by rw [hminor]; exact hpos) hdet3 hadj'
    exact IsForm.of_subst 0 s (-q) 1 (k * s) (-(k * q)) 0 (-r) p
      (fun x y z => by rw [tform_step_eq a11 a12 a13 a22 a23 a33 p q r s k x y z hd]; congr 1 <;> ring) hIH

-- =========================================================================
-- Determinant 10: x^2 + 2 y^2 + 5 z^2  (unique non-even class with adjForm mod 5 = 2)
-- =========================================================================

private def q125 (x y z : ℤ) : ℤ := x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2

private theorem sq_mod_five (u : ℤ) : u ^ 2 % 5 = 0 ∨ u ^ 2 % 5 = 1 ∨ u ^ 2 % 5 = 4 := by
  have h : u % 5 = 0 ∨ u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

private theorem no_adj_mod5_eq2_of_adj33_eq4 (a11 a12 a13 a22 a23 a33 : ℤ)
    (hd : det3 a11 a12 a13 a22 a23 a33 = 10) (hA : a11 * a22 - a12 ^ 2 = 4)
    (x y z : ℤ) : adjForm a11 a12 a13 a22 a23 a33 x y z % 5 ≠ 2 := by
  have hid := adjForm_mul_adj33 a11 a12 a13 a22 a23 a33 x y z
  rw [hd, hA] at hid
  set L := (a12 * a23 - a13 * a22) * x + (a12 * a13 - a11 * a23) * y + 4 * z
  have hsq := sq_mod_five L
  have hmod : (4 * adjForm a11 a12 a13 a22 a23 a33 x y z - L ^ 2) % 5 = 0 := by
    have : 4 * adjForm a11 a12 a13 a22 a23 a33 x y z - L ^ 2 =
        5 * (2 * (a22 * x ^ 2 - 2 * a12 * x * y + a11 * y ^ 2)) := by linear_combination hid
    rw [this]; omega
  rcases hsq with h | h | h <;> omega

private theorem tern_one_det10 (a12 a13 a22 a23 a33 : ℤ)
    (h2 : 0 < a22 - a12 ^ 2) (h3 : det3 1 a12 a13 a22 a23 a33 = 10)
    (hadj : ∃ x y z : ℤ, adjForm 1 a12 a13 a22 a23 a33 x y z % 5 = 2) :
    IsForm q125 (tform 1 a12 a13 a22 a23 a33) := by
  have hD : (a22 - a12 ^ 2) * (a33 - a13 ^ 2) - (a23 - a12 * a13) ^ 2 = 10 := by
    simp only [det3] at h3; linear_combination h3
  obtain ⟨p, q, r, s, hd, hpos, hl, hu, hle, hdet⟩ :=
    bred_bound (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) h2 (by rw [hD]; norm_num)
  rw [hD] at hdet
  set A' := bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p r
  set B' := bB (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) p q r s
  set C' := bA (a22 - a12 ^ 2) (a23 - a12 * a13) (a33 - a13 ^ 2) q s
  have hA_sq : 3 * A' ^ 2 ≤ 40 := aux_bound A' B' C' 10 hpos hl hu hle hdet
  have hA_le : A' ≤ 3 := by nlinarith
  have hA_cases : A' = 1 ∨ A' = 2 ∨ A' = 3 := by omega
  rcases hA_cases with hA1 | hA2 | hA3
  · exfalso
    have hB0 : B' = 0 := by omega
    have hC10 : C' = 10 := by nlinarith
    obtain ⟨x, y, z, hmod⟩ := hadj
    rw [adjForm_one_eq a12 a13 a22 a23 a33 p q r s x y z hd] at hmod
    change adjForm 1 0 0 A' B' C' _ _ _ % 5 = 2 at hmod
    rw [hA1, hB0, hC10] at hmod
    simp only [adjForm] at hmod
    have hsq := sq_mod_five (-(a12 * q + a13 * s) * x + q * y + s * z)
    rcases hsq with h | h | h <;> omega
  · have hB_cases : B' = -1 ∨ B' = 0 ∨ B' = 1 := by omega
    rcases hB_cases with hBm | hB0 | hBp
    · rw [hA2, hBm] at hdet; omega
    · have hC5 : C' = 5 := by nlinarith
      refine ⟨1, a12, a13, 0, s, -q, 0, -r, p, ?_⟩
      intro x y z
      rw [tform_one_eq a12 a13 a22 a23 a33 p q r s x y z hd]
      change tform 1 0 0 A' B' C' _ _ _ = q125 _ _ _
      rw [hA2, hB0, hC5]; simp only [tform, q125]; ring
    · rw [hA2, hBp] at hdet; omega
  · exfalso
    have hB_cases : B' = -1 ∨ B' = 0 ∨ B' = 1 := by omega
    rcases hB_cases with hB | hB | hB <;> (rw [hA3, hB] at hdet; omega)

private theorem tern_det10 : ∀ n : ℕ, ∀ a11 a12 a13 a22 a23 a33 : ℤ,
    a11 ≤ n → 0 < a11 → 0 < a11 * a22 - a12 ^ 2 → det3 a11 a12 a13 a22 a23 a33 = 10 →
    (∃ x y z : ℤ, tform a11 a12 a13 a22 a23 a33 x y z % 2 = 1) →
    (∃ x y z : ℤ, adjForm a11 a12 a13 a22 a23 a33 x y z % 5 = 2) →
    IsForm q125 (tform a11 a12 a13 a22 a23 a33) := by
  intro n
  induction n with
  | zero => intro a11 _ _ _ _ _ h0 h1 _ _ _ _; exfalso; omega
  | succ n ih =>
    intro a11 a12 a13 a22 a23 a33 hn h1 h2 h3 hodd hadj
    by_cases hone : a11 = 1
    · subst hone; exact tern_one_det10 a12 a13 a22 a23 a33 (by linarith) h3 hadj
    have hD : (a11 * a22 - a12 ^ 2) * (a11 * a33 - a13 ^ 2) - (a11 * a23 - a12 * a13) ^ 2 =
        a11 * 10 := by simp only [det3] at h3; linear_combination a11 * h3
    obtain ⟨p, q, r, s, hd, hpos, hl, hu, hle, hdet⟩ :=
      bred_bound (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) h2
        (by rw [hD]; positivity)
    rw [hD] at hdet
    set b12 := a12 * p + a13 * r
    set b13 := a12 * q + a13 * s
    set b22 := a22 * p ^ 2 + 2 * a23 * p * r + a33 * r ^ 2
    set b23 := a22 * p * q + a23 * (p * s + q * r) + a33 * r * s
    set b33 := a22 * q ^ 2 + 2 * a23 * q * s + a33 * s ^ 2
    obtain ⟨k, hk1, hk2⟩ := round_exists a11 b12 h1
    set c12 := b12 - k * a11
    set c22 := b22 - 2 * k * b12 + k ^ 2 * a11
    set c23 := b23 - k * b13
    set A' := bA (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) p r
    set B' := bB (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) p q r s
    set C' := bA (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) q s
    have hbound : 3 * A' ^ 2 ≤ 4 * (a11 * 10) := aux_bound A' B' C' (a11 * 10) hpos hl hu hle hdet
    have hminor : c22 * a11 - c12 ^ 2 = A' := by
      simp only [c22, c12, b22, b12, A', bA]; ring
    have hCminor : a11 * b33 - b13 ^ 2 = C' := by
      simp only [b33, b13, C', bA]; ring
    have hc22pos : 0 < c22 := by
      by_contra h; rw [not_lt] at h
      nlinarith [mul_nonneg h1.le (neg_nonneg.mpr h), sq_nonneg c12]
    have hdet3 : det3 c22 c12 c23 a11 b13 b33 = 10 := by
      rw [det3_step_eq a11 a12 a13 a22 a23 a33 p q r s k hd, h3]
    have hodd' : ∃ x y z : ℤ, tform c22 c12 c23 a11 b13 b33 x y z % 2 = 1 := by
      obtain ⟨x, y, z, hx⟩ := hodd
      rw [tform_step_eq a11 a12 a13 a22 a23 a33 p q r s k x y z hd] at hx
      exact ⟨_, _, _, hx⟩
    have hadj' : ∃ x y z : ℤ, adjForm c22 c12 c23 a11 b13 b33 x y z % 5 = 2 := by
      obtain ⟨x, y, z, hx⟩ := hadj
      rw [adjForm_step_eq a11 a12 a13 a22 a23 a33 p q r s k x y z hd] at hx
      exact ⟨_, _, _, hx⟩
    have hlt : c22 < a11 := by
      by_cases h2a : a11 = 2
      · subst h2a
        have hA_le : A' ≤ 5 := by nlinarith
        by_cases hA_big : 3 ≤ A'
        · exfalso
          have hA345 : A' = 3 ∨ A' = 4 ∨ A' = 5 := by omega
          rcases hA345 with hA3 | hA4 | hA5
          · -- A' = 3 -> B' = ±1, C' = 7 -> c22 = 2, b33 even -> all diagonal entries even!
            have hB_c : B' = -1 ∨ B' = 0 ∨ B' = 1 := by omega
            have hC7 : C' = 7 := by rcases hB_c with hB | hB | hB <;> (rw [hA3, hB] at hdet; omega)
            have hc22_even : c22 % 2 = 0 := by
              rw [hA3] at hminor
              rcases sq_mod_four c12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
            have hb33_even : b33 % 2 = 0 := by
              rw [hC7] at hCminor
              rcases sq_mod_four b13 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
            obtain ⟨x, y, z, hx⟩ := hodd'
            simp only [tform] at hx
            have h2 : c22 * x ^ 2 + 2 * y ^ 2 + b33 * z ^ 2 + 2 * c12 * x * y + 2 * c23 * x * z +
                2 * b13 * y * z = 2 * ((c22 / 2) * x ^ 2 + y ^ 2 + (b33 / 2) * z ^ 2 +
                c12 * x * y + c23 * x * z + b13 * y * z) := by
              have hc2 : 2 * (c22 / 2) = c22 := by omega
              have hb2 : 2 * (b33 / 2) = b33 := by omega
              linear_combination -x ^ 2 * hc2 - z ^ 2 * hb2
            rw [h2] at hx
            omega
          · -- A' = 4 -> adj33 = 4 -> adjForm mod 5 != 2!
            obtain ⟨x, y, z, hx⟩ := hadj'
            exact no_adj_mod5_eq2_of_adj33_eq4 c22 c12 c23 2 b13 b33 hdet3
              (by rw [hminor, hA4]) x y z hx
          · -- A' = 5 -> B' in [-2..2], 5 * C' = 20 + B'^2 -> B'=0, C'=4 < 5 = A', contradiction!
            have hB_c : B' = -2 ∨ B' = -1 ∨ B' = 0 ∨ B' = 1 ∨ B' = 2 := by omega
            rcases hB_c with hB | hB | hB | hB | hB <;> (rw [hA5, hB] at hdet; rw [hA5] at hle; omega)
        · have hc12 : c12 = -1 ∨ c12 = 0 ∨ c12 = 1 := by omega
          rcases hc12 with h | h | h <;> (rw [h] at hminor; omega)
      · exact aux_lt_of_cube 10 a11 c22 c12 A' h1
          (by have h3a : 3 ≤ a11 := by omega
              have hsq : 9 ≤ a11 ^ 2 := by nlinarith
              nlinarith) hminor hpos hbound hk1 hk2
    have hIH := ih c22 c12 c23 a11 b13 b33 (by omega) hc22pos (by rw [hminor]; exact hpos) hdet3 hodd' hadj'
    exact IsForm.of_subst 0 s (-q) 1 (k * s) (-(k * q)) 0 (-r) p
      (fun x y z => by rw [tform_step_eq a11 a12 a13 a22 a23 a33 p q r s k x y z hd]; congr 1 <;> ring) hIH

-- =========================================================================
-- Dirichlet prime helper + Jacobi symbol proofs for D = 3, 5, 6, 10
-- =========================================================================

private lemma exists_prime_in_ap (M r : ℕ) (hM : 0 < M) (hr : r.Coprime M) (hlt : r < M) :
    ∃ p j : ℕ, p.Prime ∧ p = M * j + r := by
  obtain ⟨p, -, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 0 (q := M) (a := r) (by omega) hr
  refine ⟨p, p / M, hp, ?_⟩
  have h1 := Nat.div_add_mod p M
  have h2 : p % M = r := by
    have : p % M = r % M := hmod
    rw [this, Nat.mod_eq_of_lt hlt]
  rw [h2] at h1
  exact h1.symm

private theorem coprime_of_linear_mul (M r D a : ℕ)
    (hrel : r + D = a) (hcopD : r.Coprime D)
    (hM_dvd : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ a ∨ p ∣ D) :
    r.Coprime M := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set q := (Nat.gcd r M).minFac
  have hqp : q.Prime := Nat.minFac_prime hne
  have hqr : q ∣ r := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left r M)
  have hqM : q ∣ M := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right r M)
  rcases hM_dvd q hqp hqM with hqa | hqD
  · have hqD' : q ∣ D := by
      have : q ∣ r + D := hrel ▸ hqa
      exact (Nat.dvd_add_right hqr).mp this
    have := Nat.dvd_gcd hqr hqD'
    rw [hcopD.gcd_eq_one] at this
    exact hqp.not_dvd_one this
  · have := Nat.dvd_gcd hqr hqD
    rw [hcopD.gcd_eq_one] at this
    exact hqp.not_dvd_one this

-- 1) D = 3: x^2 + y^2 + 3 z^2 = n for all n >= 1 with n % 3 != 0
private theorem rep_1_1_3 (n : ℕ) (hn3 : n % 3 ≠ 0) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = (n : ℤ) := by
  rcases lt_or_ge n 2 with hlt | hge
  · have h1 : n = 1 := by omega
    exact ⟨1, 0, 0, by rw [h1]; norm_num⟩
  have hcop3 : (4 * n - 3).Coprime 3 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hmod : (4 * n - 3) % 3 = n % 3 := by omega
    have : Nat.gcd (4 * n - 3) 3 = Nat.gcd ((4 * n - 3) % 3) 3 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [this, hmod]
    have : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  have hcop : (4 * n - 3).Coprime (48 * n) := by
    apply coprime_of_linear_mul (48 * n) (4 * n - 3) 3 (4 * n) (by omega) hcop3
    intro q hqp hq
    rcases hqp.dvd_mul.mp hq with h48 | hn
    · have h48' : q ∣ 2 ^ 4 * 3 := h48
      rcases hqp.dvd_mul.mp h48' with h2 | h3
      · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2)
        subst hq2; left; exact dvd_mul_of_dvd_left (by decide) n
      · have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by decide : Nat.Prime 3)).mp h3
        subst hq3; right; exact dvd_refl 3
    · left; exact dvd_mul_of_dvd_right hn 4
  obtain ⟨p, j, hp, hpeq⟩ := exists_prime_in_ap (48 * n) (4 * n - 3) (by omega) hcop (by omega)
  set d := 48 * j + 4
  set d0 := 12 * j + 1
  have hp_mul : 48 * n * j = 8 * (6 * n * j) := by ring
  have hdn : d * n = p + 3 := by
    have h3 : 3 ≤ 4 * n := by omega
    have h1 : 48 * n * j + (4 * n - 3) + 3 = 48 * n * j + 4 * n := by omega
    rw [hpeq, h1]; dsimp only [d]; ring
  have hp4 : p % 4 = 1 := by omega
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hd04 : d0 % 4 = 1 := by omega
  have hd0odd : Odd d0 := Nat.odd_iff.mpr (by omega)
  have hjac : J(-(d : ℤ) | p) = 1 := by
    have hd_eq : (-(d : ℤ)) = (-1 : ℤ) * ((2 : ℤ) * ((2 : ℤ) * (d0 : ℤ))) := by
      dsimp only [d, d0]; push_cast; ring
    rw [hd_eq, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.at_neg_one hpodd, ZMod.χ₄_nat_one_mod_four hp4,
      jacobiSym.at_two hpodd, ZMod.χ₈_nat_eq_if_mod_eight]
    have h2 : J((d0 : ℤ) | p) = J((p : ℤ) | d0) :=
      jacobiSym.quadratic_reciprocity_one_mod_four hd04 hpodd
    have h3 : J((p : ℤ) | d0) = J(-3 | d0) := by
      apply jacobiSym.mod_left'
      refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
      have e : (p : ℤ) - -3 = 4 * (n : ℤ) * (d0 : ℤ) := by
        have hdnZ : ((d * n : ℕ) : ℤ) = ((p + 3 : ℕ) : ℤ) := by rw [hdn]
        dsimp only [d, d0] at hdnZ ⊢; push_cast at hdnZ ⊢; linarith
      rw [e]; exact dvd_mul_left _ _
    have h4 : J(-3 | d0) = 1 := by
      have : (-3 : ℤ) = (-1 : ℤ) * ((3 : ℕ) : ℤ) := by norm_num
      rw [this, jacobiSym.mul_left, jacobiSym.at_neg_one hd0odd, ZMod.χ₄_nat_one_mod_four hd04,
        ← jacobiSym.quadratic_reciprocity_one_mod_four hd04 (by decide : Odd 3)]
      have hmod3 : J((d0 : ℤ) | 3) = J(1 | 3) := by
        apply jacobiSym.mod_left'
        dsimp only [d0]; push_cast; omega
      rw [hmod3, jacobiSym.one_left]; norm_num
    have hp2 : p % 2 = 1 := by omega
    rw [h2, h3, h4]
    have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
    rcases hp8 with h8 | h8 <;> simp [hp2, h8]
  obtain ⟨b, a11, ha11⟩ := exists_sq_of_jacobi p d hp hjac
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have ha11_pos : 0 < a11 := by
    have hb : (0 : ℤ) < b ^ 2 + (d : ℤ) := by positivity
    rw [ha11] at hb
    by_contra hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp_pos.le (not_lt.mp hneg)]
  have hdnZ : (d : ℤ) * (n : ℤ) - 3 = (p : ℤ) := by
    have : ((d * n : ℕ) : ℤ) = ((p + 3 : ℕ) : ℤ) := by rw [hdn]
    push_cast at this; linarith
  have hminor : a11 * (p : ℤ) - b ^ 2 = (d : ℤ) := by linear_combination -ha11
  have hdet : det3 a11 b 1 (p : ℤ) 0 (n : ℤ) = 3 := by
    simp only [det3]
    linear_combination (n : ℤ) * hminor + hdnZ
  have h5m8 : ∃ x y z : ℤ, tform a11 b 1 (p : ℤ) 0 (n : ℤ) x y z % 8 = 5 := by
    by_cases he : n % 2 = 0
    · refine ⟨0, 1, 0, ?_⟩
      simp only [tform]
      have : (p : ℤ) % 8 = 5 := by
        have : p % 8 = 5 := by omega
        exact_mod_cast this
      simpa using this
    · refine ⟨0, 1, 2, ?_⟩
      simp only [tform]
      have : ((p : ℤ) + 4 * (n : ℤ)) % 8 = 5 := by
        have : (p + 4 * n) % 8 = 5 := by omega
        exact_mod_cast this
      have heq : a11 * 0 ^ 2 + (p : ℤ) * 1 ^ 2 + (n : ℤ) * 2 ^ 2 + 2 * b * 0 * 1 +
          2 * 1 * 0 * 2 + 2 * 0 * 1 * 2 = (p : ℤ) + 4 * (n : ℤ) := by ring
      rw [heq]; exact this
  obtain ⟨u11, u12, u13, u21, u22, u23, u31, u32, u33, hU⟩ :=
    tern_det3 a11.toNat a11 b 1 (p : ℤ) 0 (n : ℤ) (Int.self_le_toNat a11) ha11_pos
      (by rw [hminor]; positivity) hdet h5m8
  refine ⟨u13, u23, u33, ?_⟩
  have h001 := hU 0 0 1
  simp only [tform, q113] at h001
  linear_combination -h001

-- 2) D = 5: x^2 + 2 y^2 + 2 y z + 3 z^2 = m for all m >= 1 with m % 5 != 0
--    Gives 2 m = (2 y + z)^2 + 2 x^2 + 5 z^2!
private theorem rep_1_2_5_even (m : ℕ) (hm5 : m % 5 ≠ 0) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = (2 * m : ℤ) := by
  rcases lt_or_ge m 2 with hlt | hge
  · have h1 : m = 1 := by omega
    exact ⟨0, 1, 0, by rw [h1]; norm_num⟩
  have hcop5 : (8 * m - 5).Coprime 5 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hmod : (8 * m - 5) % 5 = (3 * (m % 5)) % 5 := by omega
    have : Nat.gcd (8 * m - 5) 5 = Nat.gcd ((8 * m - 5) % 5) 5 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [this, hmod]
    have : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have hcop : (8 * m - 5).Coprime (160 * m) := by
    apply coprime_of_linear_mul (160 * m) (8 * m - 5) 5 (8 * m) (by omega) hcop5
    intro q hqp hq
    rcases hqp.dvd_mul.mp hq with h160 | hm
    · have h160' : q ∣ 2 ^ 5 * 5 := h160
      rcases hqp.dvd_mul.mp h160' with h2 | h5
      · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2)
        subst hq2; left; exact dvd_mul_of_dvd_left (by decide) m
      · have hq5 : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by decide : Nat.Prime 5)).mp h5
        subst hq5; right; exact dvd_refl 5
    · left; exact dvd_mul_of_dvd_right hm 8
  obtain ⟨p, j, hp, hpeq⟩ := exists_prime_in_ap (160 * m) (8 * m - 5) (by omega) hcop (by omega)
  set d := 160 * j + 8
  set d0 := 20 * j + 1
  have hp_mul : 160 * m * j = 8 * (20 * m * j) := by ring
  have hdm : d * m = p + 5 := by
    have h5 : 5 ≤ 8 * m := by omega
    have h1 : 160 * m * j + (8 * m - 5) + 5 = 160 * m * j + 8 * m := by omega
    rw [hpeq, h1]; dsimp only [d]; ring
  have hp8 : p % 8 = 3 := by omega
  have hp4 : p % 4 = 3 := by omega
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hd04 : d0 % 4 = 1 := by omega
  have hd0odd : Odd d0 := Nat.odd_iff.mpr (by omega)
  have hjac : J(-(d : ℤ) | p) = 1 := by
    have hd_eq : (-(d : ℤ)) = (-1 : ℤ) * ((2 : ℤ) * ((2 : ℤ) * ((2 : ℤ) * (d0 : ℤ)))) := by
      dsimp only [d, d0]; push_cast; ring
    rw [hd_eq, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.at_neg_one hpodd, ZMod.χ₄_nat_three_mod_four hp4,
      jacobiSym.at_two hpodd, ZMod.χ₈_nat_eq_if_mod_eight]
    have h2 : J((d0 : ℤ) | p) = J((p : ℤ) | d0) :=
      jacobiSym.quadratic_reciprocity_one_mod_four hd04 hpodd
    have h3 : J((p : ℤ) | d0) = J(-5 | d0) := by
      apply jacobiSym.mod_left'
      refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
      have e : (p : ℤ) - -5 = 8 * (m : ℤ) * (d0 : ℤ) := by
        have hdmZ : ((d * m : ℕ) : ℤ) = ((p + 5 : ℕ) : ℤ) := by rw [hdm]
        dsimp only [d, d0] at hdmZ ⊢; push_cast at hdmZ ⊢; linarith
      rw [e]; exact dvd_mul_left _ _
    have h4 : J(-5 | d0) = 1 := by
      have : (-5 : ℤ) = (-1 : ℤ) * ((5 : ℕ) : ℤ) := by norm_num
      rw [this, jacobiSym.mul_left, jacobiSym.at_neg_one hd0odd, ZMod.χ₄_nat_one_mod_four hd04,
        ← jacobiSym.quadratic_reciprocity_one_mod_four hd04 (by decide : Odd 5)]
      have hmod5 : J((d0 : ℤ) | 5) = J(1 | 5) := by
        apply jacobiSym.mod_left'
        dsimp only [d0]; push_cast; omega
      rw [hmod5, jacobiSym.one_left]; norm_num
    have hp2 : p % 2 = 1 := by omega
    rw [h2, h3, h4]
    simp [hp2, hp8]
  obtain ⟨b, a11, ha11⟩ := exists_sq_of_jacobi p d hp hjac
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have ha11_pos : 0 < a11 := by
    have hb : (0 : ℤ) < b ^ 2 + (d : ℤ) := by positivity
    rw [ha11] at hb
    by_contra hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp_pos.le (not_lt.mp hneg)]
  have hdmZ : (d : ℤ) * (m : ℤ) - 5 = (p : ℤ) := by
    have : ((d * m : ℕ) : ℤ) = ((p + 5 : ℕ) : ℤ) := by rw [hdm]
    push_cast at this; linarith
  have hminor : a11 * (p : ℤ) - b ^ 2 = (d : ℤ) := by linear_combination -ha11
  have hdet : det3 a11 b 1 (p : ℤ) 0 (m : ℤ) = 5 := by
    simp only [det3]; linear_combination (m : ℤ) * hminor + hdmZ
  have h3m8 : ∃ x y z : ℤ, tform a11 b 1 (p : ℤ) 0 (m : ℤ) x y z % 8 = 3 := by
    refine ⟨0, 1, 0, ?_⟩
    simp only [tform]
    have : (p : ℤ) % 8 = 3 := by exact_mod_cast hp8
    simpa using this
  obtain ⟨u11, u12, u13, u21, u22, u23, u31, u32, u33, hU⟩ :=
    tern_det5 a11.toNat a11 b 1 (p : ℤ) 0 (m : ℤ) (Int.self_le_toNat a11) ha11_pos
      (by rw [hminor]; positivity) hdet h3m8
  refine ⟨2 * u23 + u33, u13, u33, ?_⟩
  have h001 := hU 0 0 1
  simp only [tform, q123_d5] at h001
  linear_combination (-2 : ℤ) * h001

-- 3) D = 10: x^2 + 2 y^2 + 5 z^2 = n for all odd n >= 1 with n % 5 != 0
private theorem rep_1_2_5_odd (n : ℕ) (hn2 : n % 2 = 1) (hn5 : n % 5 ≠ 0) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = (n : ℤ) := by
  rcases lt_or_ge n 7 with hlt | hge
  · have hcases : n = 1 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨1, 0, 0, by norm_num⟩
    · exact ⟨1, 1, 0, by norm_num⟩
  have hcop10 : (7 * n - 10).Coprime 10 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hmod : (7 * n - 10) % 10 = (7 * (n % 10)) % 10 := by omega
    have : Nat.gcd (7 * n - 10) 10 = Nat.gcd ((7 * n - 10) % 10) 10 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [this, hmod]
    have : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have hcop : (7 * n - 10).Coprime (40 * n) := by
    apply coprime_of_linear_mul (40 * n) (7 * n - 10) 10 (7 * n) (by omega) hcop10
    intro q hqp hq
    rcases hqp.dvd_mul.mp hq with h40 | hn
    · have h40' : q ∣ 2 ^ 3 * 5 := h40
      rcases hqp.dvd_mul.mp h40' with h2 | h5
      · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2)
        subst hq2; right; decide
      · have hq5 : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by decide : Nat.Prime 5)).mp h5
        subst hq5; right; decide
    · left; exact dvd_mul_of_dvd_right hn 7
  obtain ⟨p, j, hp, hpeq⟩ := exists_prime_in_ap (40 * n) (7 * n - 10) (by omega) hcop (by omega)
  set d := 40 * j + 7
  have hp_mul : 40 * n * j = 8 * (5 * n * j) := by ring
  have hdn : d * n = p + 10 := by
    have h10 : 10 ≤ 7 * n := by omega
    have h1 : 40 * n * j + (7 * n - 10) + 10 = 40 * n * j + 7 * n := by omega
    rw [hpeq, h1]; dsimp only [d]; ring
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hd8 : d % 8 = 7 := by omega
  have hd4 : d % 4 = 3 := by omega
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hjac : J(-(d : ℤ) | p) = 1 := by
    rw [jacobi_neg, jacobiSym.at_neg_one hpodd]
    have hpd : J((p : ℤ) | d) = 1 := by
      have hmod : J((p : ℤ) | d) = J(-10 | d) := by
        apply jacobiSym.mod_left'
        refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
        have e : (p : ℤ) - -10 = (d : ℤ) * (n : ℤ) := by
          have hdnZ : ((d * n : ℕ) : ℤ) = ((p + 10 : ℕ) : ℤ) := by rw [hdn]
          push_cast at hdnZ ⊢; linarith
        rw [e]; exact dvd_mul_right _ _
      rw [hmod]
      have : (-10 : ℤ) = (-1 : ℤ) * ((2 : ℤ) * ((5 : ℕ) : ℤ)) := by norm_num
      rw [this, jacobiSym.mul_left, jacobiSym.mul_left,
        jacobiSym.at_neg_one hdodd, ZMod.χ₄_nat_three_mod_four hd4,
        jacobiSym.at_two hdodd, ZMod.χ₈_nat_eq_if_mod_eight,
        jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5 % 4 = 1) hdodd]
      have hmod5 : J((d : ℤ) | 5) = J(2 | 5) := by
        apply jacobiSym.mod_left'
        dsimp only [d]; push_cast; omega
      have hd2 : d % 2 = 1 := by omega
      rw [hmod5, jacobiSym.at_two (by decide : Odd 5), ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hd2, hd8]
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hp4 | hp4
    · rw [ZMod.χ₄_nat_one_mod_four hp4,
        ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hdodd, hpd]; rfl
    · rw [ZMod.χ₄_nat_three_mod_four hp4,
        jacobiSym.quadratic_reciprocity_three_mod_four hd4 hp4, hpd]; rfl
  obtain ⟨b, a11, ha11⟩ := exists_sq_of_jacobi p d hp hjac
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have ha11_pos : 0 < a11 := by
    have hb : (0 : ℤ) < b ^ 2 + (d : ℤ) := by positivity
    rw [ha11] at hb
    by_contra hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp_pos.le (not_lt.mp hneg)]
  have hdnZ : (d : ℤ) * (n : ℤ) - 10 = (p : ℤ) := by
    have : ((d * n : ℕ) : ℤ) = ((p + 10 : ℕ) : ℤ) := by rw [hdn]
    push_cast at this; linarith
  have hminor : a11 * (p : ℤ) - b ^ 2 = (d : ℤ) := by linear_combination -ha11
  have hdet : det3 a11 b 1 (p : ℤ) 0 (n : ℤ) = 10 := by
    simp only [det3]; linear_combination (n : ℤ) * hminor + hdnZ
  have hodd_rep : ∃ x y z : ℤ, tform a11 b 1 (p : ℤ) 0 (n : ℤ) x y z % 2 = 1 := by
    refine ⟨0, 0, 1, ?_⟩
    simp only [tform]
    have : (n : ℤ) % 2 = 1 := by exact_mod_cast hn2
    simpa using this
  have hadj_rep : ∃ x y z : ℤ, adjForm a11 b 1 (p : ℤ) 0 (n : ℤ) x y z % 5 = 2 := by
    refine ⟨0, 0, 1, ?_⟩
    simp only [adjForm]
    have heq : (p * (n : ℤ) - 0 ^ 2) * 0 ^ 2 + (a11 * (n : ℤ) - 1 ^ 2) * 0 ^ 2 +
        (a11 * p - b ^ 2) * 1 ^ 2 + 2 * (1 * 0 - b * (n : ℤ)) * 0 * 0 +
        2 * (b * 0 - 1 * p) * 0 * 1 + 2 * (b * 1 - a11 * 0) * 0 * 1 = (d : ℤ) := by
      linear_combination hminor
    rw [heq]
    dsimp only [d]; push_cast; omega
  obtain ⟨u11, u12, u13, u21, u22, u23, u31, u32, u33, hU⟩ :=
    tern_det10 a11.toNat a11 b 1 (p : ℤ) 0 (n : ℤ) (Int.self_le_toNat a11) ha11_pos
      (by rw [hminor]; positivity) hdet hodd_rep hadj_rep
  refine ⟨u13, u23, u33, ?_⟩
  have h001 := hU 0 0 1
  simp only [tform, q125] at h001
  linear_combination -h001

private theorem rep_1_2_5 (n : ℕ) (hn5 : n % 5 ≠ 0) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = (n : ℤ) := by
  by_cases he : n % 2 = 0
  · obtain ⟨x, y, z, h⟩ := rep_1_2_5_even (n / 2) (by omega)
    refine ⟨x, y, z, ?_⟩
    have hn : (2 : ℤ) * ((n / 2 : ℕ) : ℤ) = (n : ℤ) := by
      exact_mod_cast (show 2 * (n / 2) = n by omega)
    linarith
  · exact rep_1_2_5_odd n (by omega) hn5

-- 4) D = 6: x^2 + 2 y^2 + 3 z^2 = n for all odd n >= 1
private theorem rep_1_2_3_odd_cop3 (n : ℕ) (hn2 : n % 2 = 1) (hn3 : n % 3 ≠ 0) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = (n : ℤ) := by
  rcases lt_or_ge n 5 with hlt | hge
  · have h1 : n = 1 := by omega
    exact ⟨1, 0, 0, by rw [h1]; norm_num⟩
  set c := if n % 4 = 1 then 11 else 5
  have hc_ge : 5 ≤ c := by dsimp only [c]; split_ifs <;> omega
  have hc_mod3 : c % 3 = 2 := by dsimp only [c]; split_ifs <;> omega
  have hcop6 : (c * n - 6).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hmod : (c * n - 6) % 6 = (c * (n % 6)) % 6 := by
      dsimp only [c]; split_ifs <;> omega
    have : Nat.gcd (c * n - 6) 6 = Nat.gcd ((c * n - 6) % 6) 6 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [this, hmod]
    have h6 : n % 6 = 1 ∨ n % 6 = 5 := by omega
    dsimp only [c]
    split_ifs <;> rcases h6 with h | h <;> rw [h] <;> decide
  have hcop : (c * n - 6).Coprime (24 * n) := by
    apply coprime_of_linear_mul (24 * n) (c * n - 6) 6 (c * n)
      (Nat.sub_add_cancel (by nlinarith : 6 ≤ c * n)) hcop6
    intro q hqp hq
    rcases hqp.dvd_mul.mp hq with h24 | hn
    · have h24' : q ∣ 2 ^ 3 * 3 := h24
      rcases hqp.dvd_mul.mp h24' with h2 | h3
      · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2)
        subst hq2; right; decide
      · have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by decide : Nat.Prime 3)).mp h3
        subst hq3; right; decide
    · left; exact dvd_mul_of_dvd_right hn c
  obtain ⟨p, j, hp, hpeq⟩ := exists_prime_in_ap (24 * n) (c * n - 6) (by omega) hcop (by
    have hcn_lt : c * n < 24 * n := by
      have : c < 24 := by dsimp only [c]; split_ifs <;> omega
      nlinarith
    omega)
  set d := 24 * j + c
  have hp_mul : 24 * n * j = 4 * (6 * n * j) := by ring
  have hdn : d * n = p + 6 := by
    have h6 : 6 ≤ c * n := by nlinarith
    have h1 : 24 * n * j + (c * n - 6) + 6 = 24 * n * j + c * n := by omega
    rw [hpeq, h1]; dsimp only [d]; ring
  have hp4 : p % 4 = 1 := by
    dsimp only [c] at hpeq
    split_ifs at hpeq with h4 <;> omega
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd d := Nat.odd_iff.mpr (by dsimp only [d, c]; split_ifs <;> omega)
  have hjac : J(-(d : ℤ) | p) = 1 := by
    rw [jacobi_neg, jacobiSym.at_neg_one hpodd, ZMod.χ₄_nat_one_mod_four hp4,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hdodd]
    have hmod : J((p : ℤ) | d) = J(-6 | d) := by
      apply jacobiSym.mod_left'
      refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
      have e : (p : ℤ) - -6 = (d : ℤ) * (n : ℤ) := by
        have hdnZ : ((d * n : ℕ) : ℤ) = ((p + 6 : ℕ) : ℤ) := by rw [hdn]
        push_cast at hdnZ ⊢; linarith
      rw [e]; exact dvd_mul_right _ _
    rw [hmod]
    have : (-6 : ℤ) = (-1 : ℤ) * ((2 : ℤ) * ((3 : ℕ) : ℤ)) := by norm_num
    rw [this, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.at_neg_one hdodd, jacobiSym.at_two hdodd, ZMod.χ₈_nat_eq_if_mod_eight]
    have hmod3 : J((d : ℤ) | 3) = J(2 | 3) := by
      apply jacobiSym.mod_left'
      have : d % 3 = 2 := by dsimp only [d]; omega
      exact_mod_cast this
    by_cases h4 : n % 4 = 1
    · have hd8 : d % 8 = 3 := by dsimp only [d, c]; simp [h4]; omega
      have hd4 : d % 4 = 3 := by dsimp only [d, c]; simp [h4]; omega
      have hd2 : d % 2 = 1 := by dsimp only [d, c]; simp [h4]; omega
      rw [ZMod.χ₄_nat_three_mod_four hd4,
        jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 3 % 4 = 3) hd4, hmod3,
        jacobiSym.at_two (by decide : Odd 3), ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hd2, hd8]
    · have hd8 : d % 8 = 5 := by dsimp only [d, c]; simp [h4]; omega
      have hd4 : d % 4 = 1 := by dsimp only [d, c]; simp [h4]; omega
      have hd2 : d % 2 = 1 := by dsimp only [d, c]; simp [h4]; omega
      rw [ZMod.χ₄_nat_one_mod_four hd4,
        ← jacobiSym.quadratic_reciprocity_one_mod_four hd4 (by decide : Odd 3), hmod3,
        jacobiSym.at_two (by decide : Odd 3), ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hd2, hd8]
  obtain ⟨b, a11, ha11⟩ := exists_sq_of_jacobi p d hp hjac
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have ha11_pos : 0 < a11 := by
    have hb : (0 : ℤ) < b ^ 2 + (d : ℤ) := by positivity
    rw [ha11] at hb
    by_contra hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp_pos.le (not_lt.mp hneg)]
  have hdnZ : (d : ℤ) * (n : ℤ) - 6 = (p : ℤ) := by
    have : ((d * n : ℕ) : ℤ) = ((p + 6 : ℕ) : ℤ) := by rw [hdn]
    push_cast at this; linarith
  have hminor : a11 * (p : ℤ) - b ^ 2 = (d : ℤ) := by linear_combination -ha11
  have hdet : det3 a11 b 1 (p : ℤ) 0 (n : ℤ) = 6 := by
    simp only [det3]; linear_combination (n : ℤ) * hminor + hdnZ
  have hadj_rep : ∃ x y z : ℤ, adjForm a11 b 1 (p : ℤ) 0 (n : ℤ) x y z % 3 = 2 := by
    refine ⟨0, 0, 1, ?_⟩
    simp only [adjForm]
    have heq : (p * (n : ℤ) - 0 ^ 2) * 0 ^ 2 + (a11 * (n : ℤ) - 1 ^ 2) * 0 ^ 2 +
        (a11 * p - b ^ 2) * 1 ^ 2 + 2 * (1 * 0 - b * (n : ℤ)) * 0 * 0 +
        2 * (b * 0 - 1 * p) * 0 * 1 + 2 * (b * 1 - a11 * 0) * 0 * 1 = (d : ℤ) := by
      linear_combination hminor
    rw [heq]
    have : d % 3 = 2 := by dsimp only [d]; omega
    exact_mod_cast this
  obtain ⟨u11, u12, u13, u21, u22, u23, u31, u32, u33, hU⟩ :=
    tern_det6 a11.toNat a11 b 1 (p : ℤ) 0 (n : ℤ) (Int.self_le_toNat a11) ha11_pos
      (by rw [hminor]; positivity) hdet hadj_rep
  refine ⟨u13, u23, u33, ?_⟩
  have h001 := hU 0 0 1
  simp only [tform, q123] at h001
  linear_combination -h001

-- =========================================================================
-- Corollaries of Legendre's three-squares theorem
-- =========================================================================

private def Rep4 (b c d n : ℕ) : Prop :=
  ∃ w x y z : ℕ, n = w ^ 2 + b * x ^ 2 + c * y ^ 2 + d * z ^ 2

private theorem rep4_of_int {b c d n : ℕ} (w x y z : ℤ)
    (h : w ^ 2 + (b : ℤ) * x ^ 2 + (c : ℤ) * y ^ 2 + (d : ℤ) * z ^ 2 = (n : ℤ)) :
    Rep4 b c d n := by
  refine ⟨w.natAbs, x.natAbs, y.natAbs, z.natAbs, ?_⟩
  have hZ : ((w.natAbs ^ 2 + b * x.natAbs ^ 2 + c * y.natAbs ^ 2 + d * z.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
    push_cast
    simpa only [sq_abs] using h
  exact_mod_cast hZ.symm

private theorem rep_1_1_2 (n : ℕ) (h : ¬ ∃ a b : ℕ, n = 4 ^ a * (16 * b + 14)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = (n : ℤ) := by
  have h2 : ¬ ∃ a b : ℕ, 2 * n = 4 ^ a * (8 * b + 7) := by
    rintro ⟨a, b, hab⟩
    cases a with
    | zero => simp at hab; omega
    | succ a =>
      apply h ⟨a, b, ?_⟩
      have : 4 ^ (a + 1) * (8 * b + 7) = 2 * (4 ^ a * (16 * b + 14)) := by ring
      omega
  obtain ⟨u, v, w, huvw⟩ := (sum_three_squares_iff (2 * n)).mpr h2
  have hpar : (u % 2 = v % 2 ∧ w % 2 = 0) ∨ (u % 2 = w % 2 ∧ v % 2 = 0) ∨
      (v % 2 = w % 2 ∧ u % 2 = 0) := by
    have hu := sq_mod_four u; have hv := sq_mod_four v; have hw := sq_mod_four w
    rcases hu with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hv with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hw with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have combine : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (2 * n : ℤ) →
      a % 2 = b % 2 → c % 2 = 0 → ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = (n : ℤ) := by
    intro a b c hsum hab hc
    refine ⟨(a + b) / 2, (a - b) / 2, c / 2, ?_⟩
    have h1 : 2 * ((a + b) / 2) = a + b := by omega
    have h2 : 2 * ((a - b) / 2) = a - b := by omega
    have h3 : 2 * (c / 2) = c := by omega
    have h4 : (2 * ((a + b) / 2)) ^ 2 + (2 * ((a - b) / 2)) ^ 2 + 2 * (2 * (c / 2)) ^ 2 = 4 * (n : ℤ) := by
      rw [h1, h2, h3]; linear_combination 2 * hsum
    linarith
  rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact combine u v w (by push_cast at huvw; exact huvw) h1 h2
  · exact combine u w v (by push_cast at huvw; linarith) h1 h2
  · exact combine v w u (by push_cast at huvw; linarith) h1 h2

private theorem rep_1_2_3_odd (n : ℕ) (hn2 : n % 2 = 1) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = (n : ℤ) := by
  by_cases h3 : n % 3 = 0
  · have hn_eq : 3 * (n / 3) = n := by omega
    have hdiv_odd : (n / 3) % 2 = 1 := by omega
    have hnot : ¬ ∃ a b : ℕ, n / 3 = 4 ^ a * (16 * b + 14) := by
      rintro ⟨a, b, hab⟩
      cases a with
      | zero => simp at hab; omega
      | succ a =>
        have : 4 ^ (a + 1) * (16 * b + 14) = 2 * (2 * 4 ^ a * (16 * b + 14)) := by ring
        omega
    obtain ⟨a, c, b, habc⟩ := rep_1_1_2 (n / 3) hnot
    refine ⟨a + 2 * b, a - b, c, ?_⟩
    have hn : (3 : ℤ) * ((n / 3 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hn_eq
    linear_combination 3 * habc + hn
  · exact rep_1_2_3_odd_cop3 n hn2 h3

private theorem rep_1_2_2 (n : ℕ) (h : ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 = (n : ℤ) := by
  obtain ⟨u, v, w, huvw⟩ := (sum_three_squares_iff n).mpr h
  have combine : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) → b % 2 = c % 2 →
      ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 = (n : ℤ) := by
    intro a b c hsum hbc
    refine ⟨a, (b + c) / 2, (b - c) / 2, ?_⟩
    have h1 : 2 * ((b + c) / 2) = b + c := by omega
    have h2 : 2 * ((b - c) / 2) = b - c := by omega
    have h3 : 2 * a ^ 2 + (2 * ((b + c) / 2)) ^ 2 + (2 * ((b - c) / 2)) ^ 2 = 2 * (n : ℤ) := by
      rw [h1, h2]; linear_combination 2 * hsum
    linarith
  have hpar : v % 2 = w % 2 ∨ u % 2 = w % 2 ∨ u % 2 = v % 2 := by omega
  rcases hpar with h1 | h1 | h1
  · exact combine u v w huvw h1
  · exact combine v u w (by linarith) h1
  · exact combine w u v (by linarith) h1

private theorem rep_1_2_4_odd (n : ℕ) (hn : n % 2 = 1) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 = (n : ℤ) := by
  have hnot : ¬ ∃ a b : ℕ, n = 4 ^ a * (16 * b + 14) := by
    rintro ⟨a, b, hab⟩
    cases a with
    | zero => simp at hab; omega
    | succ a =>
      have : 4 ^ (a + 1) * (16 * b + 14) = 2 * (2 * 4 ^ a * (16 * b + 14)) := by ring
      omega
  obtain ⟨a, b, c, habc⟩ := rep_1_1_2 n hnot
  rcases sq_mod_four a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases sq_mod_four b with ⟨hb, _⟩ | ⟨hb, _⟩
  · omega
  · refine ⟨b, c, a / 2, ?_⟩
    have h2a : 2 * (a / 2) = a := by omega
    have hsq : a ^ 2 = 4 * (a / 2) ^ 2 := by linear_combination -(a + 2 * (a / 2)) * h2a
    linarith
  · refine ⟨a, c, b / 2, ?_⟩
    have h2b : 2 * (b / 2) = b := by omega
    have hsq : b ^ 2 = 4 * (b / 2) ^ 2 := by linear_combination -(b + 2 * (b / 2)) * h2b
    linarith
  · omega

-- =========================================================================
-- Universality of all 54 Ramanujan diagonal quaternary forms
-- =========================================================================

private theorem rep4_scale4 {b c d n : ℕ} (a : ℕ) (h : Rep4 b c d n) :
    Rep4 b c d (4 ^ a * n) := by
  obtain ⟨w, x, y, z, rfl⟩ := h
  refine ⟨2 ^ a * w, 2 ^ a * x, 2 ^ a * y, 2 ^ a * z, ?_⟩
  have h4 : (4 : ℕ) ^ a = (2 ^ a) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4]; ring

private theorem univ_1_1_1 (d : ℕ) (hd : d ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ)) (n : ℕ) :
    Rep4 1 1 d n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, 0, 0, by simp⟩
  obtain ⟨a, m, rfl, hm4⟩ := exists_form_decomp n hn
  apply rep4_scale4 a
  by_cases hm8 : m % 8 ≠ 7
  · obtain ⟨w, x, y, h⟩ := sum_three_sq_of_good m (by positivity) (by omega) (by omega)
    exact rep4_of_int w x y 0 (by simpa using h)
  have hm7 : m % 8 = 7 := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, x, y, h⟩ := sum_three_sq_of_good (m - 1 : ℕ) (by positivity) (by omega) (by omega)
    exact rep4_of_int w x y 1 (by push_cast [show 1 ≤ m by omega] at h ⊢; linarith)
  · obtain ⟨w, x, y, h⟩ := sum_three_sq_of_good (m - 2 : ℕ) (by positivity) (by omega) (by omega)
    exact rep4_of_int w x y 1 (by push_cast [show 2 ≤ m by omega] at h ⊢; linarith)
  · by_cases hm12 : m < 12
    · have : m = 7 := by omega
      subst this; exact ⟨2, 0, 0, 1, by norm_num⟩
    · obtain ⟨w, x, y, h⟩ := sum_three_sq_of_good (m - 12 : ℕ) (by positivity) (by omega) (by omega)
      exact rep4_of_int w x y 2 (by push_cast [show 12 ≤ m by omega] at h ⊢; linarith)
  · obtain ⟨w, x, y, h⟩ := sum_three_sq_of_good (m - 4 : ℕ) (by positivity) (by omega) (by omega)
    exact rep4_of_int w x y 1 (by push_cast [show 4 ≤ m by omega] at h ⊢; linarith)
  · obtain ⟨w, x, y, h⟩ := sum_three_sq_of_good (m - 5 : ℕ) (by positivity) (by omega) (by omega)
    exact rep4_of_int w x y 1 (by push_cast [show 5 ≤ m by omega] at h ⊢; linarith)
  · obtain ⟨w, x, y, h⟩ := sum_three_sq_of_good (m - 6 : ℕ) (by positivity) (by omega) (by omega)
    exact rep4_of_int w x y 1 (by push_cast [show 6 ≤ m by omega] at h ⊢; linarith)
  · by_cases hm28 : m < 28
    · have : m = 7 ∨ m = 15 ∨ m = 23 := by omega
      rcases this with rfl | rfl | rfl
      · exact ⟨0, 0, 0, 1, by norm_num⟩
      · exact ⟨2, 2, 0, 1, by norm_num⟩
      · exact ⟨4, 0, 0, 1, by norm_num⟩
    · obtain ⟨w, x, y, h⟩ := sum_three_sq_of_good (m - 28 : ℕ) (by positivity) (by omega) (by omega)
      exact rep4_of_int w x y 2 (by push_cast [show 28 ≤ m by omega] at h ⊢; linarith)

private theorem univ_1_2_2 (d : ℕ) (hd : d ∈ ([2, 3, 4, 5, 6, 7] : List ℕ)) (n : ℕ) :
    Rep4 2 2 d n := by
  obtain ⟨w, x, y, z, h⟩ := univ_1_1_1 d (by simp_all) n
  have h3 : ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = ((w ^ 2 + 1 * x ^ 2 + 1 * y ^ 2 : ℕ) : ℤ) :=
    ⟨w, x, y, by push_cast; ring⟩
  have hnot : ¬ ∃ a b : ℕ, w ^ 2 + 1 * x ^ 2 + 1 * y ^ 2 = 4 ^ a * (8 * b + 7) :=
    (sum_three_squares_iff _).mp h3
  obtain ⟨u, v, t, huvt⟩ := rep_1_2_2 _ hnot
  have hZ : (n : ℤ) = (w : ℤ) ^ 2 + 1 * (x : ℤ) ^ 2 + 1 * (y : ℤ) ^ 2 + (d : ℤ) * (z : ℤ) ^ 2 := by
    exact_mod_cast h
  exact rep4_of_int u v t z (by push_cast at huvt ⊢; linarith)

private theorem not_form16 {k : ℕ} (hk4 : k % 4 ≠ 0) (hk16 : k % 16 ≠ 14) :
    ¬ ∃ a b : ℕ, k = 4 ^ a * (16 * b + 14) := by
  rintro ⟨a, b, hab⟩
  cases a with
  | zero => simp at hab; omega
  | succ a =>
    have : 4 ^ (a + 1) * (16 * b + 14) = 4 * (4 ^ a * (16 * b + 14)) := by ring
    omega

private theorem univ_1_1_2 (d : ℕ) (hd : d ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] : List ℕ))
    (n : ℕ) : Rep4 1 2 d n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, 0, 0, by simp⟩
  obtain ⟨a, m, rfl, hm4⟩ := exists_form_decomp n hn
  apply rep4_scale4 a
  by_cases hm16 : m % 16 ≠ 14
  · obtain ⟨w, x, y, h⟩ := rep_1_1_2 m (not_form16 hm4 hm16)
    exact rep4_of_int w x y 0 (by simpa using h)
  have hm14 : m % 16 = 14 := by omega
  have hd_bounds : 2 ≤ d ∧ d ≤ 14 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
  by_cases hd_mod : d % 4 ≠ 2
  · have hge : d ≤ m := by omega
    obtain ⟨w, x, y, h⟩ := rep_1_1_2 (m - d) (not_form16 (by omega) (by omega))
    exact rep4_of_int w x y 1 (by push_cast [hge] at h ⊢; linarith)
  have hd_cases : d = 2 ∨ d = 6 ∨ d = 10 ∨ d = 14 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
  rcases hd_cases with rfl | rfl | rfl | rfl
  · obtain ⟨w, x, y, h⟩ := rep_1_1_2 (m - 8) (not_form16 (by omega) (by omega))
    exact rep4_of_int w x y 2 (by push_cast [show 8 ≤ m by omega] at h ⊢; linarith)
  · by_cases hm24 : m < 24
    · have : m = 14 := by omega
      subst this; exact ⟨2, 2, 0, 1, by norm_num⟩
    · obtain ⟨w, x, y, h⟩ := rep_1_1_2 (m - 24) (not_form16 (by omega) (by omega))
      exact rep4_of_int w x y 2 (by push_cast [show 24 ≤ m by omega] at h ⊢; linarith)
  · by_cases hm40 : m < 40
    · have : m = 14 ∨ m = 30 := by omega
      rcases this with rfl | rfl
      · exact ⟨2, 0, 0, 1, by norm_num⟩
      · exact ⟨4, 2, 0, 1, by norm_num⟩
    · obtain ⟨w, x, y, h⟩ := rep_1_1_2 (m - 40) (not_form16 (by omega) (by omega))
      exact rep4_of_int w x y 2 (by push_cast [show 40 ≤ m by omega] at h ⊢; linarith)
  · by_cases hm56 : m < 56
    · have : m = 14 ∨ m = 30 ∨ m = 46 := by omega
      rcases this with rfl | rfl | rfl
      · exact ⟨0, 0, 0, 1, by norm_num⟩
      · exact ⟨4, 0, 0, 1, by norm_num⟩
      · exact ⟨4, 4, 0, 1, by norm_num⟩
    · obtain ⟨w, x, y, h⟩ := rep_1_1_2 (m - 56) (not_form16 (by omega) (by omega))
      exact rep4_of_int w x y 2 (by push_cast [show 56 ≤ m by omega] at h ⊢; linarith)

private theorem univ_1_2_4 (d : ℕ) (hd : d ∈ ([4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] : List ℕ))
    (h16 : ∀ k : Fin 16, Rep4 2 4 d k.val) (n : ℕ) : Rep4 2 4 d n := by
  by_cases hn_odd : n % 2 = 1
  · obtain ⟨w, x, y, h⟩ := rep_1_2_4_odd n hn_odd
    exact rep4_of_int w x y 0 (by simpa using h)
  by_cases hd_odd : d % 2 = 1
  · by_cases hlt : n < 16
    · exact h16 ⟨n, hlt⟩
    · have hge : d ≤ n := by
        have : d ≤ 14 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
        omega
      obtain ⟨w, x, y, h⟩ := rep_1_2_4_odd (n - d) (by omega)
      exact rep4_of_int w x y 1 (by push_cast [hge] at h ⊢; linarith)
  · have he_mem : d / 2 ∈ ([2, 3, 4, 5, 6, 7] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢; omega
    obtain ⟨w, x, y, z, hm⟩ := univ_1_2_2 (d / 2) he_mem (n / 2)
    refine ⟨2 * x, w, y, z, ?_⟩
    have hn_eq : n = 2 * (n / 2) := by omega
    have hd_eq : d = 2 * (d / 2) := by omega
    rw [hn_eq, hd_eq, hm]; ring

private theorem univ_1_2_5 (d : ℕ) (hd : d ∈ ([6, 7, 8, 9, 10] : List ℕ))
    (h16 : ∀ k : Fin 16, Rep4 2 5 d k.val) (n : ℕ) : Rep4 2 5 d n := by
  by_cases hd10 : d = 10
  · subst hd10
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, 0, 0, 0, by simp⟩
      by_cases h5 : n % 5 = 0
      · obtain ⟨w, x, y, z, hm⟩ := ih (n / 5) (by omega)
        refine ⟨5 * y, 5 * z, w, x, ?_⟩
        have hn_eq : n = 5 * (n / 5) := by omega
        rw [hn_eq, hm]; ring
      · obtain ⟨w, x, y, h⟩ := rep_1_2_5 n h5
        exact rep4_of_int w x y 0 (by simpa using h)
  · by_cases h5 : n % 5 ≠ 0
    · obtain ⟨w, x, y, h⟩ := rep_1_2_5 n h5
      exact rep4_of_int w x y 0 (by simpa using h)
    · by_cases hlt : n < 16
      · exact h16 ⟨n, hlt⟩
      · have hd5 : d % 5 ≠ 0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
        have hge : d ≤ n := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
        obtain ⟨w, x, y, h⟩ := rep_1_2_5 (n - d) (by omega)
        exact rep4_of_int w x y 1 (by push_cast [hge] at h ⊢; linarith)

private theorem rep4_1256_small (k : Fin 16) : Rep4 2 5 6 k.val := by
  fin_cases k
  · exact ⟨0, 0, 0, 0, by decide⟩
  · exact ⟨1, 0, 0, 0, by decide⟩
  · exact ⟨0, 1, 0, 0, by decide⟩
  · exact ⟨1, 1, 0, 0, by decide⟩
  · exact ⟨2, 0, 0, 0, by decide⟩
  · exact ⟨0, 0, 1, 0, by decide⟩
  · exact ⟨1, 0, 1, 0, by decide⟩
  · exact ⟨0, 1, 1, 0, by decide⟩
  · exact ⟨1, 1, 1, 0, by decide⟩
  · exact ⟨3, 0, 0, 0, by decide⟩
  · exact ⟨2, 0, 0, 1, by decide⟩
  · exact ⟨3, 1, 0, 0, by decide⟩
  · exact ⟨2, 2, 0, 0, by decide⟩
  · exact ⟨0, 1, 1, 1, by decide⟩
  · exact ⟨1, 1, 1, 1, by decide⟩
  · exact ⟨3, 0, 0, 1, by decide⟩

private theorem rep4_1246_small (k : Fin 16) : Rep4 2 4 6 k.val := by
  fin_cases k
  · exact ⟨0, 0, 0, 0, by decide⟩
  · exact ⟨1, 0, 0, 0, by decide⟩
  · exact ⟨0, 1, 0, 0, by decide⟩
  · exact ⟨1, 1, 0, 0, by decide⟩
  · exact ⟨2, 0, 0, 0, by decide⟩
  · exact ⟨1, 0, 1, 0, by decide⟩
  · exact ⟨0, 0, 0, 1, by decide⟩
  · exact ⟨1, 0, 0, 1, by decide⟩
  · exact ⟨0, 2, 0, 0, by decide⟩
  · exact ⟨3, 0, 0, 0, by decide⟩
  · exact ⟨2, 0, 0, 1, by decide⟩
  · exact ⟨3, 1, 0, 0, by decide⟩
  · exact ⟨2, 2, 0, 0, by decide⟩
  · exact ⟨3, 0, 1, 0, by decide⟩
  · exact ⟨2, 0, 1, 1, by decide⟩
  · exact ⟨3, 0, 0, 1, by decide⟩

private theorem univ_1_2_3 (d : ℕ) (hd : d ∈ ([3, 4, 5, 6, 7, 8, 9, 10] : List ℕ))
    (h16 : ∀ k : Fin 16, Rep4 2 3 d k.val) (n : ℕ) : Rep4 2 3 d n := by
  by_cases hn_odd : n % 2 = 1
  · obtain ⟨w, x, y, h⟩ := rep_1_2_3_odd n hn_odd
    exact rep4_of_int w x y 0 (by simpa using h)
  by_cases hd_odd : d % 2 = 1
  · by_cases hlt : n < 16
    · exact h16 ⟨n, hlt⟩
    · have hge : d ≤ n := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
      obtain ⟨w, x, y, h⟩ := rep_1_2_3_odd (n - d) (by omega)
      exact rep4_of_int w x y 1 (by push_cast [hge] at h ⊢; linarith)
  have hd_even : d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 10 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
  rcases hd_even with rfl | rfl | rfl | rfl
  · obtain ⟨w, x, y, z, hm⟩ := univ_1_2_2 6 (by decide) (n / 2)
    refine ⟨2 * x, w, 2 * z, y, ?_⟩
    have hn_eq : n = 2 * (n / 2) := by omega
    rw [hn_eq, hm]; ring
  · clear hn_odd hd_odd
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, 0, 0, 0, by simp⟩
      by_cases he : n % 2 = 0
      · obtain ⟨w, x, y, z, hm⟩ := ih (n / 2) (by omega)
        refine ⟨2 * x, w, 2 * z, y, ?_⟩
        have hn_eq : n = 2 * (n / 2) := by omega
        rw [hn_eq, hm]; ring
      · obtain ⟨w, x, y, h⟩ := rep_1_2_3_odd n (by omega)
        exact rep4_of_int w x y 0 (by simpa using h)
  · obtain ⟨w, x, y, z, hm⟩ := univ_1_2_4 6 (by decide) rep4_1246_small (n / 2)
    refine ⟨2 * x, w, 2 * z, y, ?_⟩
    have hn_eq : n = 2 * (n / 2) := by omega
    rw [hn_eq, hm]; ring
  · obtain ⟨w, x, y, z, hm⟩ := univ_1_2_5 6 (by decide) rep4_1256_small (n / 2)
    refine ⟨2 * x, w, 2 * z, y, ?_⟩
    have hn_eq : n = 2 * (n / 2) := by omega
    rw [hn_eq, hm]; ring

private theorem rep4_1233_small (k : Fin 16) : Rep4 2 3 3 k.val := by
  fin_cases k
  · exact ⟨0, 0, 0, 0, by decide⟩
  · exact ⟨1, 0, 0, 0, by decide⟩
  · exact ⟨0, 1, 0, 0, by decide⟩
  · exact ⟨1, 1, 0, 0, by decide⟩
  · exact ⟨2, 0, 0, 0, by decide⟩
  · exact ⟨0, 1, 1, 0, by decide⟩
  · exact ⟨1, 1, 1, 0, by decide⟩
  · exact ⟨2, 0, 1, 0, by decide⟩
  · exact ⟨0, 1, 1, 1, by decide⟩
  · exact ⟨3, 0, 0, 0, by decide⟩
  · exact ⟨2, 0, 1, 1, by decide⟩
  · exact ⟨0, 2, 1, 0, by decide⟩
  · exact ⟨2, 2, 0, 0, by decide⟩
  · exact ⟨1, 0, 2, 0, by decide⟩
  · exact ⟨0, 1, 2, 0, by decide⟩
  · exact ⟨0, 0, 2, 1, by decide⟩

private theorem univ_1_1_3 (d : ℕ) (hd : d ∈ ([3, 4, 5, 6] : List ℕ))
    (h16 : ∀ k : Fin 16, Rep4 1 3 d k.val) (n : ℕ) : Rep4 1 3 d n := by
  by_cases hd3 : d = 3
  · subst hd3
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, 0, 0, 0, by simp⟩
      by_cases h3 : n % 3 = 0
      · obtain ⟨w, x, y, z, hm⟩ := ih (n / 3) (by omega)
        refine ⟨3 * y, 3 * z, w, x, ?_⟩
        have hn_eq : n = 3 * (n / 3) := by omega
        rw [hn_eq, hm]; ring
      · obtain ⟨w, x, y, h⟩ := rep_1_1_3 n h3
        exact rep4_of_int w x y 0 (by simpa using h)
  · by_cases hd6 : d = 6
    · subst hd6
      by_cases h3 : n % 3 = 0
      · obtain ⟨w, x, y, z, hm⟩ := univ_1_2_3 3 (by decide) rep4_1233_small (n / 3)
        refine ⟨3 * y, 3 * z, w, x, ?_⟩
        have hn_eq : n = 3 * (n / 3) := by omega
        rw [hn_eq, hm]; ring
      · obtain ⟨w, x, y, h⟩ := rep_1_1_3 n h3
        exact rep4_of_int w x y 0 (by simpa using h)
    · by_cases h3 : n % 3 ≠ 0
      · obtain ⟨w, x, y, h⟩ := rep_1_1_3 n h3
        exact rep4_of_int w x y 0 (by simpa using h)
      · by_cases hlt : n < 16
        · exact h16 ⟨n, hlt⟩
        · have hd_mod : d % 3 ≠ 0 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
          have hge : d ≤ n := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
          obtain ⟨w, x, y, h⟩ := rep_1_1_3 (n - d) (by omega)
          exact rep4_of_int w x y 1 (by push_cast [hge] at h ⊢; linarith)

-- =========================================================================
-- Finite classification of ordered triples (1 <= b <= c <= d) representing Fin 16
-- =========================================================================

private def isRep4Small (b c d n : ℕ) : Bool :=
  (List.range 4).any fun w =>
    (List.range 4).any fun x =>
      (List.range 4).any fun y =>
        (List.range 4).any fun z =>
          decide (n = w ^ 2 + b * x ^ 2 + c * y ^ 2 + d * z ^ 2)

private def isRep3Small (b c n : ℕ) : Bool :=
  (List.range 4).any fun w =>
    (List.range 4).any fun x =>
      (List.range 4).any fun y =>
        decide (n = w ^ 2 + b * x ^ 2 + c * y ^ 2)

private def inRamanujan54 (b c d : ℕ) : Bool :=
  (b == 1 && c == 1 && decide (d ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ))) ||
  (b == 1 && c == 2 && decide (d ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] : List ℕ))) ||
  (b == 1 && c == 3 && decide (d ∈ ([3, 4, 5, 6] : List ℕ))) ||
  (b == 2 && c == 2 && decide (d ∈ ([2, 3, 4, 5, 6, 7] : List ℕ))) ||
  (b == 2 && c == 3 && decide (d ∈ ([3, 4, 5, 6, 7, 8, 9, 10] : List ℕ))) ||
  (b == 2 && c == 4 && decide (d ∈ ([4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] : List ℕ))) ||
  (b == 2 && c == 5 && decide (d ∈ ([6, 7, 8, 9, 10] : List ℕ)))

private theorem no_ternary_covers_16 :
    ∀ b : Fin 3, ∀ c : Fin 6, 1 ≤ b.val → b.val ≤ c.val →
      ∃ n : Fin 16, isRep3Small b.val c.val n.val = false := by
  decide +kernel

private theorem box_classified :
    ∀ b : Fin 3, ∀ c : Fin 6, ∀ d : Fin 16,
      1 ≤ b.val → b.val ≤ c.val → c.val ≤ d.val →
      (∀ n : Fin 16, isRep4Small b.val c.val d.val n.val = true) →
      inRamanujan54 b.val c.val d.val = true := by
  decide +kernel

private theorem rep4_implies_small {b c d n : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hn : n < 16) (h : Rep4 b c d n) : isRep4Small b c d n = true := by
  obtain ⟨w, x, y, z, heq⟩ := h
  have hw : w < 4 := by nlinarith
  have hx : x < 4 := by nlinarith
  have hy : y < 4 := by nlinarith
  have hz : z < 4 := by nlinarith
  simp only [isRep4Small, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨w, hw, x, hx, y, hy, z, hz, heq⟩

private theorem ordered_universal {b c d : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h16 : ∀ k : Fin 16, Rep4 b c d k.val) (n : ℕ) : Rep4 b c d n := by
  have hb2 : b ≤ 2 := by
    by_contra h
    obtain ⟨w, x, y, z, h2⟩ := h16 ⟨2, by decide⟩
    simp only at h2
    have hx : x = 0 := by nlinarith
    have hy : y = 0 := by nlinarith
    have hz : z = 0 := by nlinarith
    subst hx hy hz
    have hw : w < 2 := by nlinarith
    interval_cases w <;> omega
  have hc5 : c ≤ 5 := by
    by_contra h
    obtain ⟨w, x, y, z, heq⟩ := h16 ⟨5, by decide⟩
    simp only at heq
    have hy : y = 0 := by nlinarith
    have hz : z = 0 := by nlinarith
    subst hy hz
    have hw : w < 3 := by nlinarith
    have hx : x < 3 := by nlinarith
    have hb_eq : b = 1 ∨ b = 2 := by omega
    rcases hb_eq with rfl | rfl
    · obtain ⟨w3, x3, y3, z3, heq3⟩ := h16 ⟨3, by decide⟩
      simp only at heq3
      have hy3 : y3 = 0 := by nlinarith
      have hz3 : z3 = 0 := by nlinarith
      subst hy3 hz3
      have hw3 : w3 < 2 := by nlinarith
      have hx3 : x3 < 2 := by nlinarith
      interval_cases w3 <;> interval_cases x3 <;> omega
    · interval_cases w <;> interval_cases x <;> omega
  have hd15 : d ≤ 15 := by
    by_contra h
    obtain ⟨k, hk⟩ := no_ternary_covers_16 ⟨b, by omega⟩ ⟨c, by omega⟩ hb hbc
    obtain ⟨w, x, y, z, heq⟩ := h16 k
    have hz : z = 0 := by nlinarith [k.isLt]
    subst hz
    have hw : w < 4 := by nlinarith [k.isLt]
    have hx : x < 4 := by nlinarith [k.isLt]
    have hy : y < 4 := by nlinarith [k.isLt]
    have ht : isRep3Small b c k.val = true := by
      simp only [isRep3Small, List.any_eq_true, List.mem_range, decide_eq_true_eq]
      exact ⟨w, hw, x, hx, y, hy, by simpa using heq⟩
    rw [ht] at hk; cases hk
  have hc1 : 1 ≤ c := by omega
  have hd1 : 1 ≤ d := by omega
  have hmem := box_classified ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩ hb hbc hcd
    (fun k => rep4_implies_small hb hc1 hd1 k.isLt (h16 k))
  simp only [inRamanujan54, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmem
  rcases hmem with (((((⟨⟨rfl, rfl⟩, hd⟩ | ⟨⟨rfl, rfl⟩, hd⟩) | ⟨⟨rfl, rfl⟩, hd⟩) |
    ⟨⟨rfl, rfl⟩, hd⟩) | ⟨⟨rfl, rfl⟩, hd⟩) | ⟨⟨rfl, rfl⟩, hd⟩) | ⟨⟨rfl, rfl⟩, hd⟩
  · exact univ_1_1_1 d hd n
  · exact univ_1_1_2 d hd n
  · exact univ_1_1_3 d hd h16 n
  · exact univ_1_2_2 d hd n
  · exact univ_1_2_3 d hd h16 n
  · exact univ_1_2_4 d hd h16 n
  · exact univ_1_2_5 d hd h16 n

private theorem rep4_swap_bc {b c d n : ℕ} (h : Rep4 b c d n) : Rep4 c b d n := by
  obtain ⟨w, x, y, z, heq⟩ := h; exact ⟨w, y, x, z, by linarith⟩

private theorem rep4_swap_cd {b c d n : ℕ} (h : Rep4 b c d n) : Rep4 b d c n := by
  obtain ⟨w, x, y, z, heq⟩ := h; exact ⟨w, x, z, y, by linarith⟩

theorem universal_all {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h16 : ∀ k : Fin 16, Rep4 b c d k.val) (n : ℕ) : Rep4 b c d n := by
  rcases le_total b c with hbc | hcb
  · rcases le_total c d with hcd | hdc
    · exact ordered_universal hb hbc hcd h16 n
    · rcases le_total b d with hbd | hdb
      · exact rep4_swap_cd (ordered_universal hb hbd hdc (fun k => rep4_swap_cd (h16 k)) n)
      · exact rep4_swap_cd (rep4_swap_bc (ordered_universal hd hdb hbc
          (fun k => rep4_swap_bc (rep4_swap_cd (h16 k))) n))
  · rcases le_total b d with hbd | hdb
    · exact rep4_swap_bc (ordered_universal hc hcb hbd (fun k => rep4_swap_bc (h16 k)) n)
    · rcases le_total c d with hcd | hdc
      · exact rep4_swap_bc (rep4_swap_cd (ordered_universal hc hcd hdb
          (fun k => rep4_swap_cd (rep4_swap_bc (h16 k))) n))
      · exact rep4_swap_cd (rep4_swap_bc (rep4_swap_cd (ordered_universal hd hdc hcb
          (fun k => rep4_swap_cd (rep4_swap_bc (rep4_swap_cd (h16 k)))) n)))

end Ramanujan54

end OMA.P_oeis_a390762_R1_H1

open OMA.P_oeis_a390762_R1_H1.Ramanujan54 in
theorem OMA.solution : OMA.R_oeis_a390762_R1.H1 := by
  intro b c d hb hc hd h16 n
  exact universal_all hb hc hd h16 n
