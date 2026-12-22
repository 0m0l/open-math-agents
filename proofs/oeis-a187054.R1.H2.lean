import OMAReductions.R_oeis_a187054_R1
import Mathlib

/-!
The three-square existence argument uses Nathanson's form reduction from the merged proof
oeis-a267534.
A reflection with denominator three converts two squares to three nonzero squares
except at square multiples of two and five. Lagrange's theorem and Euler's
four-square identity give the required representations in those cases.
-/

namespace A187054Legendre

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

/-! ## The auxiliary prime and its congruence -/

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

set_option maxHeartbeats 400000 in
/-- Legendre's three-square theorem in the residue class 1 modulo 4. -/
theorem sum_three_sq_mod_four_one (n : ℕ) (hn : 2 ≤ n) (h4 : n % 4 = 1) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) := by
  obtain ⟨d, b, hd, hdn, a11, ha11⟩ :=
    arith_odd n ((3 * n - 1) / 2) 3 hn (by omega) (by decide)
      (by omega) (by omega)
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

end A187054Legendre

namespace A187054Pair

private def PositiveSquares (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = x ^ 2 + y ^ 2 + z ^ 2

private theorem positive_of_int {n : ℕ} {x y z : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2) : PositiveSquares n := by
  refine ⟨x.natAbs, y.natAbs, z.natAbs, Int.natAbs_pos.mpr hx, Int.natAbs_pos.mpr hy,
    Int.natAbs_pos.mpr hz, ?_⟩
  zify
  simpa [sq_abs] using h

private theorem two_squares_of_not_positive {n : ℕ} (hge : 2 ≤ n) (h4 : n % 4 = 1)
    (hn : ¬ PositiveSquares n) : ∃ x y : ℤ, (n : ℤ) = x ^ 2 + y ^ 2 := by
  obtain ⟨x, y, z, h⟩ :=
    A187054Legendre.sum_three_sq_mod_four_one n hge h4
  by_cases hx : x = 0
  · exact ⟨y, z, by simpa [hx] using h.symm⟩
  by_cases hy : y = 0
  · exact ⟨x, z, by simpa [hy] using h.symm⟩
  by_cases hz : z = 0
  · exact ⟨x, y, by simpa [hz] using h.symm⟩
  exact (hn (positive_of_int hx hy hz h.symm)).elim

private theorem signed_sum_div_three {n : ℕ} {x y : ℤ}
    (h : (n : ℤ) = x ^ 2 + y ^ 2) (h3 : n % 3 ≠ 1) :
    3 ∣ x + y ∨ 3 ∣ x - y := by
  have he := ((Int.mod_modEq x 3).pow 2).add ((Int.mod_modEq y 3).pow 2)
  change ((x % 3) ^ 2 + (y % 3) ^ 2) % 3 = (x ^ 2 + y ^ 2) % 3 at he
  have hres : ((x % 3) ^ 2 + (y % 3) ^ 2) % 3 ≠ 1 := by
    rw [he, ← h]
    omega
  have hx0 := Int.emod_nonneg x (by decide : (3 : ℤ) ≠ 0)
  have hy0 := Int.emod_nonneg y (by decide : (3 : ℤ) ≠ 0)
  have hx3 := Int.emod_lt x (by decide : (3 : ℤ) ≠ 0)
  have hy3 := Int.emod_lt y (by decide : (3 : ℤ) ≠ 0)
  interval_cases hx : x % 3 <;> interval_cases hy : y % 3 <;>
    norm_num [hx, hy] at hres <;> omega

/-- Reflect the triple (x, y, 0) in the plane orthogonal to (1, 1, 1).
A zero coordinate forces the original squared length to be twice or five times a square. -/
private theorem reflect_two_squares {n : ℕ} {x y : ℤ}
    (h : (n : ℤ) = x ^ 2 + y ^ 2) (h3 : n % 3 ≠ 1) :
    PositiveSquares n ∨ (∃ k : ℕ, n = 2 * k ^ 2) ∨ (∃ k : ℕ, n = 5 * k ^ 2) := by
  suffices sign_fixed : ∀ v : ℤ, (n : ℤ) = x ^ 2 + v ^ 2 → 3 ∣ x + v →
      PositiveSquares n ∨ (∃ k : ℕ, n = 2 * k ^ 2) ∨ (∃ k : ℕ, n = 5 * k ^ 2) by
    rcases signed_sum_div_three h h3 with hs | hs
    · exact sign_fixed y h hs
    · exact sign_fixed (-y) (by simpa using h) (by simpa only [sub_eq_add_neg] using hs)
  intro v hv hdiv
  have square_multiple {c : ℕ} {a : ℤ} (he : (n : ℤ) = (c : ℤ) * a ^ 2) :
      ∃ k : ℕ, n = c * k ^ 2 := by
    refine ⟨a.natAbs, ?_⟩
    zify
    simpa [sq_abs] using he
  by_cases hsum : x + v = 0
  · right
    left
    exact square_multiple (a := v) (by
      push_cast
      linear_combination hv + (x - v) * hsum)
  by_cases hx : x = 2 * v
  · right
    right
    exact square_multiple (a := v) (by
      push_cast
      linear_combination hv + (x + 2 * v) * hx)
  by_cases hy : v = 2 * x
  · right
    right
    exact square_multiple (a := x) (by
      push_cast
      linear_combination hv + (v + 2 * x) * hy)
  obtain ⟨t, ht⟩ := hdiv
  exact Or.inl (positive_of_int (x := x - 2*t) (y := v - 2*t) (z := -2*t)
    (by omega) (by omega) (by omega) (by linear_combination hv + (4*t) * ht))

private theorem scale_positive {n : ℕ} (k : ℕ) (hk : 0 < k) (h : PositiveSquares n) :
    PositiveSquares (k ^ 2 * n) := by
  obtain ⟨x, y, z, hx, hy, hz, he⟩ := h
  refine ⟨k*x, k*y, k*z, Nat.mul_pos hk hx, Nat.mul_pos hk hy, Nat.mul_pos hk hz, ?_⟩
  rw [he]
  ring

private theorem prime_four_squares {p : ℕ} (hp : p.Prime) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p := by
  have not_square (x : ℕ) : x ^ 2 ≠ p := by
    intro he
    have hdiv : x ∣ p := ⟨x, by simpa only [pow_two] using he.symm⟩
    rcases (Nat.dvd_prime hp).mp hdiv with h | h
    · have hge := hp.two_le
      simp [h] at he
      omega
    · have hge := hp.two_le
      have hlt : x < x * x := lt_mul_of_one_lt_right (by omega) (by omega)
      rw [pow_two] at he
      omega
  obtain ⟨a, b, c, d, he⟩ := Nat.sum_four_squares p
  have hpair : (0 < a ∧ 0 < b) ∨ (0 < a ∧ 0 < c) ∨ (0 < a ∧ 0 < d) ∨
      (0 < b ∧ 0 < c) ∨ (0 < b ∧ 0 < d) ∨ (0 < c ∧ 0 < d) := by
    by_contra h
    by_cases ha : 0 < a
    · have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      have hd : d = 0 := by omega
      exact not_square a (by simpa [hb, hc, hd] using he)
    by_cases hb : 0 < b
    · have ha' : a = 0 := by omega
      have hc : c = 0 := by omega
      have hd : d = 0 := by omega
      exact not_square b (by simpa [ha', hc, hd] using he)
    by_cases hc : 0 < c
    · have ha' : a = 0 := by omega
      have hb' : b = 0 := by omega
      have hd : d = 0 := by omega
      exact not_square c (by simpa [ha', hb', hd] using he)
    have ha' : a = 0 := by omega
    have hb' : b = 0 := by omega
    have hc' : c = 0 := by omega
    exact not_square d (by simpa [ha', hb', hc'] using he)
  rcases hpair with ⟨ha,hb⟩ | ⟨ha,hc⟩ | ⟨ha,hd⟩ | ⟨hb,hc⟩ | ⟨hb,hd⟩ | ⟨hc,hd⟩
  · exact ⟨a, b, c, d, ha, hb, he⟩
  · exact ⟨a, c, b, d, ha, hc, by linarith only [he]⟩
  · exact ⟨a, d, b, c, ha, hd, by linarith only [he]⟩
  · exact ⟨b, c, a, d, hb, hc, by linarith only [he]⟩
  · exact ⟨b, d, a, c, hb, hd, by linarith only [he]⟩
  · exact ⟨c, d, a, b, hc, hd, by linarith only [he]⟩

/-- Two columns of the integral quaternion rotation have squared length p².
The diagonal entries are odd, and the third entry of the second column is positive.
Suitable signed combinations of the columns give three nonzero coordinates. -/
private theorem representations_at_prime_square {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1) :
    PositiveSquares (2 * p ^ 2) ∧ PositiveSquares (5 * p ^ 2) := by
  obtain ⟨a, b, c, d, ha, hb, h⟩ := prime_four_squares hp
  have hsum : (p : ℤ) = (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 + (d : ℤ)^2 := by
    exact_mod_cast h.symm
  let u₁ : ℤ := (a : ℤ)^2 + (b : ℤ)^2 - (c : ℤ)^2 - (d : ℤ)^2
  let u₂ : ℤ := 2 * ((b : ℤ)*c + (a : ℤ)*d)
  let u₃ : ℤ := 2 * ((b : ℤ)*d - (a : ℤ)*c)
  let v₁ : ℤ := 2 * ((b : ℤ)*c - (a : ℤ)*d)
  let v₂ : ℤ := (a : ℤ)^2 - (b : ℤ)^2 + (c : ℤ)^2 - (d : ℤ)^2
  let v₃ : ℤ := 2 * ((c : ℤ)*d + (a : ℤ)*b)
  have hu : u₁^2 + u₂^2 + u₃^2 = (p : ℤ)^2 := by
    rw [hsum]
    dsimp [u₁, u₂, u₃]
    ring
  have hv : v₁^2 + v₂^2 + v₃^2 = (p : ℤ)^2 := by
    rw [hsum]
    dsimp [v₁, v₂, v₃]
    ring
  have huv : u₁*v₁ + u₂*v₂ + u₃*v₃ = 0 := by dsimp [u₁, u₂, u₃, v₁, v₂, v₃]; ring
  have hu₁ : u₁ % 2 = 1 := by dsimp [u₁]; omega
  have hv₂ : v₂ % 2 = 1 := by dsimp [v₂]; omega
  have hu₂ : u₂ % 2 = 0 := by dsimp [u₂]; omega
  have hv₁ : v₁ % 2 = 0 := by dsimp [v₁]; omega
  have hv₃ : 0 < v₃ := by dsimp [v₃]; positivity
  have combine (r s : ℤ) (n : ℕ) (hn : (n : ℤ) = r^2 + s^2)
      (h₁ : r*u₁ + s*v₁ ≠ 0) (h₂ : r*u₂ + s*v₂ ≠ 0) (h₃ : r*u₃ + s*v₃ ≠ 0) :
      PositiveSquares (n * p ^ 2) := by
    refine positive_of_int h₁ h₂ h₃ ?_
    push_cast
    rw [hn]
    linear_combination -r^2 * hu - s^2 * hv - (2*r*s) * huv
  constructor
  · by_cases hplus : u₃ + v₃ = 0
    · exact combine 1 (-1) 2 (by decide) (by omega) (by omega) (by omega)
    · exact combine 1 1 2 (by decide) (by omega) (by omega) (by simpa using hplus)
  · by_cases hcancel : u₃ + 2*v₃ = 0 ∨ u₃ - 2*v₃ = 0
    · by_cases hfirst : 2*u₁ + v₁ = 0
      · exact combine (-2) 1 5 (by decide) (by omega) (by omega) (by omega)
      · exact combine 2 1 5 (by decide) (by omega) (by omega) (by omega)
    · by_cases hsecond : u₂ + 2*v₂ = 0
      · exact combine 1 (-2) 5 (by decide) (by omega) (by omega) (by omega)
      · exact combine 1 2 5 (by decide) (by omega) (by omega) (by omega)

private theorem representations_at_odd_square {k : ℕ} (hk : 1 < k) (hodd : k % 2 = 1) :
    PositiveSquares (2 * k ^ 2) ∧ PositiveSquares (5 * k ^ 2) := by
  obtain ⟨p, hp, q, hq⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have hpOdd := hp.eq_two_or_odd.resolve_left (by rintro rfl; omega)
  have hqPos : 0 < q := by
    by_contra! h
    have hq0 : q = 0 := by omega
    simp [hq0] at hq
    omega
  have hscale (c : ℕ) : c * k ^ 2 = q ^ 2 * (c * p ^ 2) := by rw [hq]; ring
  obtain ⟨h₂, h₅⟩ := representations_at_prime_square hp hpOdd
  exact ⟨by rw [hscale]; exact scale_positive q hqPos h₂,
    by rw [hscale]; exact scale_positive q hqPos h₅⟩

private theorem square_mod_four (a : ℕ) : a ^ 2 % 4 = a % 2 := by
  rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd a (by decide : 2 ∣ 4)]
  have h := Nat.mod_lt a (by decide : 0 < 4)
  interval_cases a % 4 <;> decide

private theorem five_square_mod_four (a : ℕ) : (5 * a ^ 2) % 4 = a % 2 := by
  rw [Nat.mul_mod, show 5 % 4 = 1 by decide, one_mul, Nat.mod_mod, square_mod_four]

private theorem paired {m : ℕ} (hm : 5 < m) (hm4 : m % 4 = 1) :
    PositiveSquares m ∨ PositiveSquares (2 * m) := by
  by_cases hp : PositiveSquares m
  · exact Or.inl hp
  obtain ⟨x, y, he⟩ := two_squares_of_not_positive (by omega) hm4 hp
  by_cases h3 : m % 3 = 1
  · have hdouble : ((2 * m : ℕ) : ℤ) = (x + y) ^ 2 + (x - y) ^ 2 := by
      push_cast
      linear_combination 2 * he
    rcases reflect_two_squares hdouble (by omega) with hr | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr hr
    · have hmk : m = k ^ 2 := by omega
      have hkodd : k % 2 = 1 := by rwa [hmk, square_mod_four] at hm4
      have hkgt : 1 < k := by
        by_contra! h
        interval_cases k <;> norm_num at hmk <;> omega
      right
      rw [hmk]
      exact (representations_at_odd_square hkgt hkodd).1
    · have hk4 := congrArg (· % 4) hk
      rw [five_square_mod_four] at hk4
      omega
  · rcases reflect_two_squares he h3 with hr | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl hr
    · omega
    · have hkodd : k % 2 = 1 := by rwa [hk, five_square_mod_four] at hm4
      have hkgt : 1 < k := by
        by_contra! h
        interval_cases k <;> norm_num at hk <;> omega
      left
      rw [hk]
      exact (representations_at_odd_square hkgt hkodd).2

end A187054Pair

theorem OMA.solution : OMA.R_oeis_a187054_R1.H2 := by
  intro m hm hm4
  exact A187054Pair.paired (by omega) hm4
